# Erdős–Gyárfás #617 in Lean: nine, ten and eleven colours

We are studying fixed cases of the [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/617) and which proof methods carry over to other parameters. This repository verifies three previously known mathematical results. It does not claim a new fixed-case result or a proof for arbitrary numbers of colours.

For each r in {9, 10, 11}, every r-colouring of the edges of the complete graph on r²+1 vertices contains a set of r+1 vertices in which at least one colour is missing. In the formal statement `EG617.P r`, symmetry identifies the two orientations of each edge; diagonal entries are ignored.

| Colours | Vertices | Lean declaration |
| ---: | ---: | --- |
| 9 | 82 | `EG617R9Work.erdos617_r9 : EG617.P 9` |
| 10 | 101 | `EG617R10.erdos617_r10 : EG617.P 10` |
| 11 | 122 | `EG617R11.eg617_r11 : EG617.P 11` |

The joint replay entry point is [replay.py](replay.py). It builds the shared proof graph once, then checks each theorem in its own lightweight Lean file ([9](ReplayChecks/AuditR9.lean), [10](ReplayChecks/AuditR10.lean), [11](ReplayChecks/AuditR11.lean)). The Lean statement is in [Sources/Erdos617_R13_R16_Etap1.lean](Sources/Erdos617_R13_R16_Etap1.lean). There are no additional hypotheses and no externally supplied satisfiability or enumeration certificates. Any finite computations used by these proofs are checked by Lean's kernel as part of the proof.

See the [English proof sketch](PROOF_SKETCH_EN.md) for the common reduction, the three case arguments and a suggested reading order.

## Offline replay

Install Lean 4.36.0 (see [lean-toolchain](lean-toolchain)) and Python 3, then run from the project directory:

~~~sh
python3 replay.py
~~~

The script verifies the SHA-256 manifest and starts with an empty object directory. It uses only sources from this repository and the Lean standard distribution (no Mathlib, dependency download, network access or reused build objects). The three serial audit files check the exact theorem types and axiom dependencies without loading all three final imports in one process. The script then independently rechecks the three final theorem modules with the toolchain's `leanchecker`. It builds serially by default. Allow time for the finite arithmetic checks; the log identifies the active module.

If your Lean is installed outside elan's usual directory, set `LEAN_BIN=/absolute/path/to/lean`. The `leanchecker` executable is taken from the same directory. To retain fresh build objects and logs in the terminal, invoke `python3 replay.py --build-dir ./_replay`; that directory must be new or empty. The stronger optional `--fresh-kernel` mode causes `leanchecker` to recheck all imports separately for each final theorem module and is significantly more expensive. A successful ordinary replay does not claim that optional run has finished.

## Mathematical sources and attribution

- Problem: Paul Erdős and András Gyárfás, [*Split and balanced colorings of complete graphs*](https://doi.org/10.1016/S0012-365X(98)00323-9), Discrete Mathematics 200 (1999), 79–86.
- Nine colours: Robert Sneiderman, [*The Nine-Color Case of an Erdős–Gyárfás Balanced-Coloring Problem*](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/fixed-r9-2026-07-21) (release commit `040a7a1`; [paper source](https://github.com/Robby955/erdos-617-fixed-cases/blob/fixed-r9-2026-07-21/r9/main.tex)). The Lean formalization uses a local proof route, including a cross-pivot contradiction for the high cases and a separate regularity argument. It does not ship Sneiderman's source, text or data.
- Ten and eleven colours: [the mathematical proofs and computational artifacts in the Terpstra Research repository](https://github.com/terpstra-research/erdos-617-r10-r11/tree/b0810a0ac878b0fd52c954125db4e98be919081d). Their computational artifacts are not Lean or LRAT certificates. This package credits the known results and uses its own Lean graph reductions and in-kernel finite arguments; it does not redistribute or depend on their artifacts.

This AI-assisted formalization project is maintained by [Ewelina Lubaś](https://github.com/ewelinalubas). For the proof architecture and the scope of source reuse, see [PROVENANCE.md](PROVENANCE.md).
