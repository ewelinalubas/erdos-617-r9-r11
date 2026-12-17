# Proof sketch: Erdős–Gyárfás #617 for nine, ten and eleven colours

This is a reading guide to the Lean proofs, not a substitute for them. The three fixed cases were already known mathematically. The proofs verified here establish the exact same colouring statement for $r=9,10,11$; they do not prove the conjecture for arbitrary $r$.

## The statement and the common reduction

For $r\in\{9,10,11\}$, every $r$-colouring of the edges of $K_{r^2+1}$ has $r+1$ vertices on which at least one colour is absent. In [the original Lean definition](Sources/Erdos617_R13_R16_Etap1.lean) the statement is:

~~~lean
def P (r : Nat) : Prop :=
  ∀ c : Fin (r*r+1) → Fin (r*r+1) → Fin r,
  (∀ x y, c x y = c y x) →
  ∃ (s : Fin (r+1) → Fin (r*r+1)) (i : Fin r),
    (∀ x y, s x = s y → x = y) ∧
    ∀ x y, x ≠ y → c (s x) (s y) ≠ i
~~~

The three declarations are:

| Colours | Vertices | Declaration |
|---:|---:|---|
| 9 | 82 | [`EG617R9Work.erdos617_r9 : EG617.P 9`](Sources/R9WorkMain.lean) |
| 10 | 101 | [`EG617R10.erdos617_r10 : EG617.P 10`](Sources/R10Main.lean) |
| 11 | 122 | [`EG617R11.eg617_r11 : EG617.P 11`](Sources/LeanR11Complete.lean) |

By `EG617.iff_no_balanced`, it suffices to rule out a *balanced* colouring: one in which every $r+1$-set sees every colour. The graph $G_i$ of each individual colour then has independence number at most $r$. Some colour has at most $r(r^2+1)/2$ ordinary edges, by averaging. This is $369,505,671$, respectively. Lean counts ordered adjacent pairs, so `edges2` is twice the ordinary edge count.

Every colour graph also satisfies an upper edge bound on each induced set. For $n=qr+t$, $0\le t<r$, put
$$
D_r$n$=\binom n2-$r-1$\left$r\binom q2+qt\right$.
$$
Each of the other $r-1$ colours must contribute at least $r\binom q2+qt$ edges on that set, by the Turán bound for a graph of independence number at most $r$. Subtracting these contributions gives $e(G_i[U])\le D_r(|U|)$. The Lean predicate `Tur` keeps the associated inequality for every nonnegative integer choice of the partition parameter, not only the optimizing $q$. In particular it passes to induced subsets.

For $r=10,11$ there is a further common step. In the least frequent colour choose a **maximum-cardinality packing** of disjoint $K_r$'s. If it has $p$ cliques, the leftover set $R$ has $r(r-p)+1$ vertices and no $K_r$. Removing the cliques spends at least $p\binom r2$ ordinary edges. The local edge accounting in [`R1011FDComplete`](Sources/R1011FDComplete.lean) gives $p\ge6$; then the balanced-colouring packing argument `dv_bound_of_six` in [`R1011Shared`](Sources/R1011Shared.lean) gives $\alpha(R)\le r-p$. The latter is a theorem about the packing in the actual colouring, not a property asserted of an arbitrary graph. The $r=9$ proof uses a different final packing argument.

## Nine colours

**The 26-vertex bound.** Work in an induced subgraph of a colour graph on 26 vertices, with independence number at most 3 and no $K_9$. Suppose it has at most 120 edges. There is a vertex of degree 9, and at **every** such vertex the proof uses its actual nine neighbours as a shell and its sixteen non-neighbours as a core. The graph examined on the core is the *complement* of the colour graph. The graph-to-incidence theorem `mapTerminal26At` in [`R9MappedTerminal`](Sources/R9MappedTerminal.lean) establishes the lower bound of 56 edges in that complement and the structural restrictions used below.

- At **56** core edges, [`R9M56Complete`](Sources/R9M56Complete.lean) transfers the true shell contact degrees to a finite list of sorted profiles. The profiles that survive the arithmetic tests are excluded by graph arguments on their supports.
- At **57**, [`R9M57Assembly`](Sources/R9M57Assembly.lean) connects the true indexed shell to five checked finite cases. After the finite comparisons, the only shapes to handle are two-hub configurations with four, five or six leaves, with prescribed contact weights. [`R9M57QuickComplete`](Sources/R9M57QuickComplete.lean) combines the finite checks and the graph exclusions. In particular, the fast check is used only after proving that the true shell passes through its sound transport map.
- If every degree-nine pivot has **at least 58** complement edges in its core, [`R9UpperMain`](Sources/R9UpperMain.lean) and [`R9UpperFinish`](Sources/R9UpperFinish.lean) compare the partitions from different pivots. They produce three disjoint $K_8$'s and two exceptional vertices. Each exceptional vertex has at least six neighbours in two of the cliques, using the full degree-excess budget of six for the two exceptional vertices together. For one exceptional vertex, there are two missed vertices in each of two cliques and no neighbours in the third clique. The cross-pivot constraints give at least $8\cdot2=16$ edges from the third clique to those four missed vertices, whereas the exterior degree bounds give at most $4\cdot2=8$.

Thus [`R9TerminalAssembly`](Sources/R9TerminalAssembly.lean) proves at least 121 ordinary edges for the 26-vertex family. [`R9Bridge37`](Sources/R9Bridge37.lean) carries this to at least 192 edges for the corresponding 37-vertex family with independence number at most 4.

**The whole colour graph.** In the least frequent colour the average degree is at most 9. If every degree is at least 9, the graph is 9-regular. [`R9Regular`](Sources/R9Regular.lean) excludes this case by clique packing and construction of an independent set; it does not use a formal assumption of Brooks' theorem. Take a vertex of minimum degree $d\le8$. On deleting its closed neighbourhood and then $j$ disjoint $K_9$'s, the working set has size $81-d-9j$, independence number at most $8-j$, and ordered edge budget at most $738-d(d+1)-72j$. To force the next clique, [`R9Packing`](Sources/R9Packing.lean) compares that budget with lower bounds transported to the same induced graph. For $0\le j<5$, this uses a verified floor recurrence and the 45 strict comparisons for $0\le d\le8$; for $j=5,6,7$ it uses the small independence-number cases. After eight deletions a nonempty graph would have independence number zero.

Reading order: [graph to shell](Sources/R9MappedTerminal.lean) → [56](Sources/R9M56Complete.lean), [57](Sources/R9M57QuickComplete.lean), [higher cores](Sources/R9UpperMain.lean) → [26 and 37](Sources/R9TerminalAssembly.lean), [bridge](Sources/R9Bridge37.lean) → [regular case](Sources/R9Regular.lean), [floor checks](Sources/R9PackingTableRows.lean), [packing](Sources/R9Packing.lean) → [theorem](Sources/R9WorkMain.lean).

## Ten colours

For the common maximum packing, $p=7,8,9,10$ would give remainder orders $31,21,11,1$, with independence numbers at most $3,2,1,0$. The first two violate the small-order bounds for $K_{10}$-free graphs with hereditary `Tur`; the last two are elementary. Thus $p=6$. The remaining graph has 41 vertices, independence number at most 4, no $K_{10}$, and at most $505-6\binom{10}{2}=235$ edges.

The 41-vertex argument first rules out near copies of $K_{10}$ with at most two missing edges. The auxiliary [`R10GB19`](Sources/R10GB19.lean) works in a triangle-free complement on 19 vertices: under its density and independence hypotheses, it finds a ten-set with at most two complement edges. Together these steps give small antineighbourhood bounds inside the 41-vertex graph. The minimum degree is 10 or 11. Counting disjoint missing pairs in the closed neighbourhood of a minimum-degree vertex rules out degree 10. For degree 11 the edge charge is tight. The equality conditions give a base $K_9$ and a three-vertex tail; the 29-vertex child outside the closed neighbourhood is 10-regular.

The same shape can be taken at each vertex of the base clique. The distinct tails are pairwise disjoint and anticomplete to one another. Each vertex outside the base and the tails has the same positive number of neighbours in every tail, and each tail sends 24 edges to that leftover set. These are actual graph identities established by [`R10HHTerminal`](Sources/R10HHTerminal.lean); they are not extra assumptions of the 41-vertex result. [`R10HHTriples`](Sources/R10HHTriples.lean) reduces to three or four tail classes. There are at least sixteen leftover vertices that have exactly one neighbour in each tail. With four classes, one such vertex extends a transversal to an independent five-set. With three classes, any missing pair among those vertices extends a transversal to an independent five-set, so those vertices would instead form a clique of forbidden size. The graph proof, including the small finite $2\times2$ matrix check, does not use an external graph classification.

Reading order: [packing and FD](Sources/R1011FDComplete.lean) → [near-clique exclusion](Sources/R10Near.lean), [19-vertex lemma](Sources/R10GB19.lean) → [centres and missing pairs](Sources/R10HHCenter.lean), [matching charge](Sources/R10HHMatching.lean), [shape](Sources/R10HHShape.lean), [all centres](Sources/R10HHAllCenters.lean) → [triples](Sources/R10HHTriples.lean), [41-vertex terminal](Sources/R10HHTerminal.lean) → [colouring reduction](Sources/R10FinalGlue.lean), [theorem](Sources/R10Main.lean).

## Eleven colours

The common packing step leaves just two cases. Both inherit `Tur` and have no $K_{11}$.

| Order | Independence number | Ordinary edge budget |
|---:|---:|---:|
| 45 | 4 | 286 |
| 56 | 5 | 341 |

**Order 45.** The proof first obtains the stronger inherited condition `K2_11`: each eleven-set has at least three missing edges. The minimum degree is 11 or 12. At degree 11 the 33 non-neighbours of the centre form a regular child with independence number at most 3. A clique in the child forces at least 72 edges across its cut, whereas the contact bounds permit at most 36. At degree 12, counting three disjoint missing pairs inside the closed neighbourhood gives a 32-vertex child with independence number at most 3, at most 181 edges, and inherited `K2_11` and `Tur`.

The 32-vertex child has an actual $K_{10}$, denoted by $B$. For each of the 22 outside vertices $x$, record $a=d_G(x)-11$ and $d=d_B(x)$, and sort the actual vertices by decreasing $d$. If $L$ is total degree excess above 11, and $h$ its portion on $B$, then $0\le h\le L\le10$, $\sum a=L-h$, $\sum d=20+h$, and each $d\le7$. The graph proves $(10-d)(d-2-a)_+\le h$, as well as four filters:

1. The sum of the $j$ largest contacts is at most $D_{11}(10+j)-45$, by applying the edge cap to the corresponding prefix together with $B$.
2. After deleting any one outside vertex, the three largest remaining contacts sum to at least 10. The remaining 21 vertices contain an independent triple, which must collectively meet every vertex of $B$.
3. If $d>a$, the actual outside antineighbourhood of $x$ has more than ten vertices and cannot be a clique. A missing pair in it gives an independent triple with $x$, so $d$ plus the two largest remaining contacts is at least 10.
4. The actual antineighbourhood has $m=10+d-a$ vertices. A pair of contacts with sum below $10-d$ must give an edge, because otherwise the two endpoints and $x$ would form an independent triple with too little contact to $B$. Apply `Tur` to this real set and `K2_11` to a real eleven-vertex suffix when $m\ge11$. The sorted top $m$ contacts after deletion of $x$ dominate those real contacts coordinatewise. This yields an upper bound on the number of forced edges and the requirement of at least three eligible missing pairs on the last eleven positions. The numerical top $m$ list is **not** assumed to be a realised antineighbourhood.

[`LeanR11GraphProfile`](Sources/LeanR11GraphProfile.lean) proves that the true graph yields exactly the required `Profile`. The finite argument in [`Small617R11Contact`](Sources/Small617R11Contact.lean) enumerates the nonincreasing contact lists and proves this enumeration complete. For each list it lower-bounds the required total excess by finding the least allowed excess for each coordinate. The budget-transfer lemma allows all $L\le10$ to be checked using $L=10$ and the eleven possible values of $h$. [`Small617R11Complete`](Sources/Small617R11Complete.lean) assembles the checked tickets; [`LeanR11ExcludeG32`](Sources/LeanR11ExcludeG32.lean) applies them to the true graph.

**Order 56.** Here [`LeanR56Min`](Sources/LeanR56Min.lean) shows the remainder is a minimal obstruction to the inequality $|U|\le11\alpha(U)$: every proper induced subset satisfies it. This bounds what can be left after removing the closed neighbourhoods of independent vertices. [`LeanR56Degree11`](Sources/LeanR56Degree11.lean) excludes degree 11 at a minimum-degree centre by the tight local shape and comparison with a second centre. It remains to rule out minimum degree 12.

At a degree-12 centre the closed neighbourhood has 13 vertices and its 43-vertex child has at least 238 edges. Thus the closed neighbourhood can remove at most 206 ordered edges. A maximum matching of missing edges inside the closed neighbourhood has size three: three disjoint missing pairs exist, while four would require at least 212 ordered edges. The small remaining slack forces the complementary contacts of each pair into the other seven vertices to be one-sided. An exchange of matching edges activates all three pairs. The seven remaining vertices together with the three passive endpoints form an actual $K_{10}$ containing the centre, all of degree at most 13.

Such cliques, when distinct as vertex sets, are disjoint: if they overlap, a missing edge between the two exclusive parts has too small a union of closed neighbourhoods. The total degree excess above 12 is at most 10, so at least 46 vertices have degree 12, and the cliques covering them number exactly five. There is a degree-13 vertex $z$ among the six vertices left over. For each clique retain the degree-12 vertices not adjacent to $z$. After removing at most four higher-degree vertices in the cliques altogether, any $k$ retained classes have at least $7k-4$ vertices, strictly more than $6(k-1)$. The graph of edges *between* these classes has maximum degree at most 3. [`GUTransversal`](Sources/GUTransversal.lean) proves the independent-transversal criterion used with these inequalities. In outline, build a partial transversal while minimizing successive sets of neighbours in it. If extension is impossible, the nonempty sets of blockers grow until their class union cannot fit inside the union of the relevant open neighbourhoods. An independent transversal here, together with $z$, is an independent six-set, a contradiction.

Reading order: [common remainder reduction](Sources/R1011FDComplete.lean) → [45-vertex split](Sources/LeanR11Outer.lean), [33-vertex child](Sources/LeanR11G33.lean), [32-vertex graph transfer](Sources/LeanR11GraphProfile.lean) and [tickets](Sources/Small617R11Complete.lean) → [56-vertex minimality](Sources/LeanR56Min.lean), [degree 11](Sources/LeanR56Degree11.lean), [43-vertex floor](Sources/LeanR56Floor43Close.lean), [degree-12 setup](Sources/LeanR56T2Setup.lean) and [stability](Sources/LeanR56T2Stability.lean), [transversal application](Sources/GU56Apply.lean) → [theorem](Sources/LeanR11Complete.lean).

## What the finite checks establish

The enumerated objects are numerical recurrence states, contact profiles or small shell data, not a catalogue of edge-colourings. Each use in a proof has two parts: a Lean theorem mapping a hypothetical graph to the checked domain, and a Lean theorem using the result of the check to exclude or bound that graph. No graph-realizability claim is needed for an overestimate used in a necessary condition. The repository needs neither an external SAT solver nor a downloaded list of models. See [the README](README.md) for the offline replay and per-theorem axiom checks.

## Attribution

The problem is due to Paul Erdős and András Gyárfás, [*Split and balanced colorings of complete graphs*](https://doi.org/10.1016%2FS0012-365X%2898%2900323-9), Discrete Mathematics 200 (1999), 79–86. The nine-colour result is due to Robert Sneiderman, [*The Nine-Color Case of an Erdős–Gyárfás Balanced-Coloring Problem*](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/fixed-r9-2026-07-21). The ten- and eleven-colour results are credited to the [Terpstra Research project](https://github.com/terpstra-research/erdos-617-r10-r11/tree/b0810a0ac878b0fd52c954125db4e98be919081d), directed by Adam Lee Terpstra and described there as developed with OpenAI Codex. The Lean routes here are not replays of those external computations. See [PROVENANCE.md](PROVENANCE.md) for source reuse within this formalization.

