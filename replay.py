#!/usr/bin/env python3
"""Offline source-only replay of the three Erdős–Gyárfás #617 cases."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Sources"
AUDIT_SRC = ROOT / "ReplayChecks"
AUDITS = {
    "AuditR9": ("R9WorkMain", "EG617R9Work.erdos617_r9", 9),
    "AuditR10": ("R10Main", "EG617R10.erdos617_r10", 10),
    "AuditR11": ("LeanR11Complete", "EG617R11.eg617_r11", 11),
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest_check(modules):
    manifest = {}
    for line in (ROOT / "MANIFEST.sha256").read_text().splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        if not m:
            raise SystemExit(f"Malformed manifest line: {line!r}")
        sha, name = m.groups()
        if name.startswith("/") or ".." in Path(name).parts or name in manifest:
            raise SystemExit(f"Unsafe or duplicate manifest path: {name}")
        p = ROOT / name
        if not p.is_file() or p.is_symlink() or digest(p) != sha:
            raise SystemExit(f"Manifest mismatch: {name}")
        manifest[name] = sha
    lean_files = {f"Sources/{m}.lean" for m in modules}
    audit_files = {f"ReplayChecks/{m}.lean" for m in AUDITS}
    expected = lean_files | audit_files | {"README.md", "PROVENANCE.md", "PROOF_SKETCH_EN.md", "lean-toolchain",
                             "modules.txt", "replay.py", ".gitignore"}
    if (set(manifest) != expected
            or {str(p.relative_to(ROOT)) for p in SRC.rglob("*.lean")} != lean_files
            or {str(p.relative_to(ROOT)) for p in AUDIT_SRC.rglob("*.lean")} != audit_files):
        raise SystemExit("Manifest and exact source inventory disagree")
    return len(manifest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, help="retain output in a new or empty directory")
    parser.add_argument("--jobs", type=int, default=1, choices=[1, 2],
                        help="parallel compiler processes; use 1 to minimize memory")
    parser.add_argument("--fresh-kernel", action="store_true", help="recheck all imports as well")
    args = parser.parse_args()
    modules = (ROOT / "modules.txt").read_text().splitlines()
    if (not modules or len(set(modules)) != len(modules)
            or any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m) for m in modules)):
        raise SystemExit("Invalid module manifest")
    manifest_count = manifest_check(modules)
    print(f"Manifest: {manifest_count}/{manifest_count} entries verified", flush=True)
    if not {module for module, _, _ in AUDITS.values()} <= set(modules):
        raise SystemExit("Missing final proof modules")

    default = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    lean = Path(os.environ.get("LEAN_BIN", str(default))).expanduser().resolve()
    check = lean.with_name("leanchecker")
    if not lean.is_file() or not check.is_file():
        raise SystemExit("Install Lean 4.36.0 or set LEAN_BIN to the absolute path of its lean executable (not the elan proxy).")
    # Ignore ambient paths and old .olean files; the only nonlocal imports
    # are resolved by the selected Lean distribution itself.
    env = dict(os.environ)
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    version = subprocess.check_output([str(lean), "--version"], env=env, text=True).strip()
    if not re.match(r"Lean \(version 4\.36\.0,", version):
        raise SystemExit(f"Expected Lean 4.36.0, found {version}")
    print(version, flush=True)

    if args.build_dir:
        out = args.build_dir.resolve()
        if out == ROOT or ROOT in out.parents and out != ROOT / "_replay":
            raise SystemExit("Use ./_replay (or a new/empty directory outside the repository)")
        out.mkdir(parents=True, exist_ok=True)
        if any(out.iterdir()):
            raise SystemExit(f"Build directory must be empty: {out}")
        context = nullcontext(str(out))
    else:
        context = tempfile.TemporaryDirectory(prefix="erdos617-r9-r11-")
    names = set(modules)
    local_deps = {}
    preceding = set()
    for mod in modules:
        deps = set()
        for line in (SRC / f"{mod}.lean").read_text().splitlines():
            m = re.match(r"^\s*(?:(?:public|meta)\s+)?import\s+([^/]+)", line)
            if m:
                deps.update(m[1].split("--", 1)[0].split())
        if not deps <= (names | {"Std", "Lean"}) or not deps & names <= preceding:
            raise SystemExit(f"Unsupported import or dependency order in {mod}: {sorted(deps - preceding)}")
        local_deps[mod] = deps & names
        preceding.add(mod)

    with context as build:
        print(f"Fresh object directory: {build}", flush=True)
        env.update(LEAN_PATH=build, TMPDIR=build,
                   LEAN_SYSROOT=str(lean.parent.parent),
                   PATH=str(lean.parent) + os.pathsep + env.get("PATH", ""))

        def compile_one(mod, src_root=SRC):
            src = src_root / f"{mod}.lean"
            obj = Path(build) / f"{mod}.olean"
            print(f"BUILD {mod}", flush=True)
            cp = subprocess.run([str(lean), "-j1", f"--root={src_root}", "-DwarningAsError=true",
                                 "-o", str(obj), str(src)], env=env, cwd=build, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if cp.returncode or not obj.is_file():
                raise SystemExit(f"{mod} failed (exit {cp.returncode}):\n{cp.stdout}")
            for line in cp.stdout.splitlines():
                if "depends on axioms:" in line:
                    m = re.search(r"depends on axioms: \[(.*?)\]", line)
                    if not m or not set(m[1].split(", ")).issubset(STANDARD):
                        raise SystemExit(f"Unexpected axiom output in {mod}: {line}")
            return cp.stdout

        done = set()
        pending = list(modules)
        running = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or running:
                for mod in list(pending):
                    if len(running) >= args.jobs:
                        break
                    if local_deps[mod] <= done:
                        pending.remove(mod)
                        running[pool.submit(compile_one, mod)] = mod
                if not running:
                    raise SystemExit("Unresolved module dependencies")
                completed, _ = wait(running, return_when=FIRST_COMPLETED)
                for f in completed:
                    mod = running.pop(f)
                    f.result()
                    done.add(mod)
                    print(f"PASS {len(done)}/{len(modules)+len(AUDITS)} {mod}", flush=True)
        for audit, (mod, decl, r) in AUDITS.items():
            expected_text = (
                f"import {mod}\n\n#check ({decl} : EG617.P {r})\n"
                f"#print axioms {decl}\n"
            )
            if (AUDIT_SRC / f"{audit}.lean").read_text() != expected_text:
                raise SystemExit(f"Unexpected audit contents for {audit}")
            log = compile_one(audit, AUDIT_SRC)
            print(log, end="", flush=True)
            lines = log.splitlines()
            if lines.count(f"{decl} : EG617.P {r}") != 1:
                raise SystemExit(f"Missing proof type for {decl}")
            opts = [f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]",
                    f"'{decl}' does not depend on any axioms"]
            if sum(lines.count(report) for report in opts) != 1:
                raise SystemExit(f"Missing or unexpected exact axiom report for {decl}")
            done.add(audit)
            print(f"PASS {len(done)}/{len(modules)+len(AUDITS)} {audit}", flush=True)

        for mod, _, _ in AUDITS.values():
            mode = ["--fresh"] if args.fresh_kernel else []
            print(f"CHECK {'--fresh ' if mode else ''}{mod}", flush=True)
            subprocess.run([str(check), *mode, mod], env=env, cwd=build, check=True)
            scope = "all imported declarations" if mode else "final theorem module"
            print(f"PASS leanchecker {mod} ({scope})", flush=True)
        print(f"PASS: all three cases (r=9,10,11); {len(modules)} proof modules and "
              f"{len(AUDITS)} audits from an empty object directory.", flush=True)


if __name__ == "__main__":
    main()
