import LeanR11Initial
import Erdos617_R13_R16_Etap38

/-! A direct proof of the order-21 K2 cap-two obstruction used in II §4.2.
Only the inherited TUR inequality, triangle-freeness of the complement
and double counting are needed. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot EG617R15Sharp
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {V : Type} [DecidableEq V] (G : Graph V)

def K2_11 (S : List V) : Prop :=
  ∀ T : List V, T.Nodup → T ⊆ S → T.length = 11 → G.edges2 T ≤ 104

omit [DecidableEq V] in
theorem k2_11_mono {S T : List V} (h : K2_11 G S) (sub : T ⊆ S) : K2_11 G T :=
  fun U hn hU hL => h U hn (List.Subset.trans hU sub) hL

omit [DecidableEq V] in
theorem tur11_mono {S T : List V} (h : Tur G 11 S) (sub : T ⊆ S) : Tur G 11 T :=
  fun U hn hU k => h U hn (List.Subset.trans hU sub) k

theorem noK11_of_k2_11 {S : List V} (h : K2_11 G S) : NoK11 G S := by
  intro T hT cl tl
  have cap := h T cl.1 hT tl
  have e := clique_edge_formula G cl
  rw [tl] at e
  omega

private theorem k11_of_opp_ind {R A : List V} (nc : NoK11 G R) (sub : A ⊆ R)
    (hi : (opposite G).Ind A) : A.length ≤ 10 := by
  by_cases short : A.length ≤ 10
  · exact short
  · let Q := A.take 11
    have qsub : Q <+ A := List.take_sublist ..
    have qlen : Q.length=11 := by simp [Q,List.length_take,Nat.min_eq_left (show 11≤A.length by omega)]
    have qcl : Clique G Q := by
      refine ⟨qsub.nodup hi.1,?_⟩
      intro x hx y hy hxy
      have hh := hi.2 x (qsub.subset hx) y (qsub.subset hy)
      simpa [opposite,hxy] using hh
    exact False.elim (nc Q (fun _ hx => sub (qsub.subset hx)) qcl qlen)

private theorem opp_tf_of_two {S : List V} (hB : G.Bound S 2) : TriangleFreeOn (opposite G) S := by
  intro x hx y hy z hz hxy hxz hyz
  have fromOpp (p q : V) (h : (opposite G).adj p q = true) : p ≠ q ∧ G.adj p q = false := by
    simpa [opposite] using h
  obtain ⟨hxyn,hxy0⟩ := fromOpp x y hxy
  obtain ⟨hxzn,hxz0⟩ := fromOpp x z hxz
  obtain ⟨hyzn,hyz0⟩ := fromOpp y z hyz
  have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
  have ht := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
  simp at ht

omit [DecidableEq V] in
private theorem nonneighbor_length {S T : List V} (hn : T.Nodup) (sub : T⊆S) (x : V)
    (hnbr : ∀ t∈T,G.adj x t=false) : T.length+G.deg S x≤S.length := by
  have hs : T ⊆ S.filter (fun y => !(G.adj x y)) :=
    fun y hy => List.mem_filter.mpr ⟨sub hy,by simp [hnbr y hy]⟩
  have hl := hn.length_le_of_subset hs
  have hf := (List.filter_append_perm (G.adj x) S).length_eq
  simp only [List.length_append] at hf
  change G.deg S x+(S.filter (fun y => !(G.adj x y))).length=S.length at hf
  omega

private theorem z_contacts_three {S A : List V} {z : V}
    (k : K2_11 G S) (aS : A ⊆ S) (zS : z∈S) (za : z∉A) (al : A.length=10)
    (an : (opposite G).Ind A) : 3≤(opposite G).deg A z := by
  let L := opposite G
  have nodup : (z::A).Nodup := List.nodup_cons.mpr ⟨za,an.1⟩
  have hsub : z::A⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ zS) (fun ha => aS ha)
  have c := k (z::A) nodup hsub (by simp [al])
  have ce := complement_edges G nodup
  have edgeEq := L.removed_vertex (z::A) A z (List.Perm.refl _)
  have ae : L.edges2 A=0 := edges2_ind L an
  have dz : L.deg (z::A) z=L.deg A z := by simp [Graph.deg,L.loopless]
  rw [ae,dz] at edgeEq
  simp only [List.length_cons,al] at ce
  change G.edges2 (z::A)+L.edges2 (z::A)=(11:Int)*10 at ce
  change 3≤L.deg A z
  omega

omit [DecidableEq V] in
private theorem contacted_small_degree {S A B : List V} {z a : V}
    (sL : S.length=21) (tf : TriangleFreeOn G S) (aI : G.Ind A)
    (aS : A⊆S) (bS : B⊆S) (bN : B.Nodup) (zS : z∈S)
    (dis : ∀ a∈A,∀ b∈B,a≠b) (aL : A.length=10)
    (aA : a∈A) (za : G.adj z a=true) (zb : 3≤G.deg B z) : G.deg S a ≤ 8 := by
  let T := B.filter (G.adj z)
  have tB : T⊆B := (List.filter_sublist ..).subset
  have nd : (A++T).Nodup := List.nodup_append.mpr
    ⟨aI.1,(List.filter_sublist ..).nodup bN,fun x hx y hy => dis x hx y (tB hy)⟩
  have sub : A++T ⊆ S := List.append_subset.mpr ⟨aS,List.Subset.trans tB bS⟩
  have anti : ∀ u∈A++T,G.adj a u=false := by
    intro u hu
    rcases List.mem_append.mp hu with aa | tt
    · exact aI.2 a aA u aa
    · cases h : G.adj a u
      · rfl
      · exact False.elim (tf z zS a (aS aA) u (bS (tB tt)) za (List.mem_filter.mp tt).2 h)
  have h := nonneighbor_length G nd sub a anti
  rw [List.length_append,aL,sL] at h
  change 10+G.deg B z+G.deg S a≤21 at h
  omega

/-- K2 with independence at most two and hereditary TUR has no 21-point graph. -/
theorem no21_of_k2_two {S : List V} (hn : S.Nodup) (sL : S.length=21)
    (hB : G.Bound S 2) (k : K2_11 G S) (tur : Tur G 11 S) : False := by
  let L := opposite G
  have no := noK11_of_k2_11 G k
  have tf := opp_tf_of_two G hB
  have e := tur S hn (fun _ hx => hx) 1
  have comp := complement_edges G hn
  rw [sL] at e comp
  change G.edges2 S≤220 at e
  change G.edges2 S+L.edges2 S=(21:Int)*20 at comp
  have el : 200≤L.edges2 S := by omega
  have upper (x : V) (hx : x∈S) : L.deg S x≤10 :=
    k11_of_opp_ind G no (List.filter_sublist ..).subset (trianglefree_neighbor_ind L hn tf hx)
  let H := S.filter (fun x => decide (L.deg S x=10))
  let D := S.filter (fun x => !decide (L.deg S x=10))
  have hs : H⊆S := (List.filter_sublist ..).subset
  have ds : D⊆S := (List.filter_sublist ..).subset
  have hN : H.Nodup := (List.filter_sublist ..).nodup hn
  have hp : H++D ~ S := List.filter_append_perm _ _
  have hP := hp.length_eq
  rw [List.length_append,sL] at hP
  have hCross := L.cross_perm_left hp S
  rw [L.cross_append_left] at hCross
  change L.cross H S+L.cross D S=L.edges2 S at hCross
  have high := L.cross_le_of_deg H S 10 (fun x hx => upper x (hs hx))
  have low := L.cross_le_of_deg D S 9 (fun x hx => by
    have h := upper x (ds hx)
    have hneq : ¬ L.deg S x=10 := by
      simpa using (List.mem_filter.mp hx).2
    omega)
  have hMany : 11≤H.length := by omega
  have pair : ∃ x∈H,∃ y∈H,L.adj x y=true := by
    apply Classical.byContradiction
    intro absent
    have all : L.Ind H := ⟨hN,fun x hx y hy => by
      cases h : L.adj x y
      · rfl
      · exact False.elim (absent ⟨x,hx,y,hy,h⟩)⟩
    have q := k11_of_opp_ind G no hs all
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := pair
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have aS : A⊆S := (List.filter_sublist ..).subset
  have bS : B⊆S := (List.filter_sublist ..).subset
  have aI := trianglefree_neighbor_ind L hn tf (hs hx)
  have bI := trianglefree_neighbor_ind L hn tf (hs hy)
  have al : A.length=10 := by
    change L.deg S x=10
    simpa using (List.mem_filter.mp hx).2
  have bl : B.length=10 := by
    change L.deg S y=10
    simpa using (List.mem_filter.mp hy).2
  have ab : ∀ a∈A,∀ b∈B,a≠b := by
    intro a ha b hb eq
    subst b
    have q := tf x (hs hx) y (hs hy) a (aS ha) hxy (List.mem_filter.mp ha).2
    rw [(List.mem_filter.mp hb).2] at q
    contradiction
  have abN := List.nodup_append.mpr ⟨aI.1,bI.1,ab⟩
  have abS := List.append_subset.mpr ⟨aS,bS⟩
  let T := diff S (A++B)
  have tl := diff_len hn abN abS
  change T.length+(A++B).length=S.length at tl
  rw [List.length_append,al,bl,sL] at tl
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<T.length)
  obtain ⟨zS,zAB⟩ := mem_diff.mp hz
  have zA := z_contacts_three G k aS zS (fun h => zAB (List.mem_append_left _ h)) al aI
  have zB := z_contacts_three G k bS zS (fun h => zAB (List.mem_append_right _ h)) bl bI
  let AA := A.filter (L.adj z)
  let BB := B.filter (L.adj z)
  let U := AA++BB
  have aaA : AA⊆A := (List.filter_sublist ..).subset
  have bbB : BB⊆B := (List.filter_sublist ..).subset
  have un : U.Nodup := List.nodup_append.mpr
    ⟨(List.filter_sublist ..).nodup aI.1,(List.filter_sublist ..).nodup bI.1,
      fun a ha b hb => ab a (aaA ha) b (bbB hb)⟩
  have uS : U⊆S := List.append_subset.mpr ⟨List.Subset.trans aaA aS,List.Subset.trans bbB bS⟩
  have uL : 6≤U.length := by
    change 6 ≤ (AA++BB).length
    rw [List.length_append]
    change 3≤AA.length at zA
    change 3≤BB.length at zB
    omega
  have cost : ∀ u∈U,L.deg S u≤8 := by
    intro u hu
    rcases List.mem_append.mp hu with aa | bb
    · exact contacted_small_degree L sL tf aI aS bS bI.1 zS ab al
        (aaA aa) (List.mem_filter.mp aa).2 zB
    · exact contacted_small_degree L sL tf bI bS aS aI.1 zS
        (fun b hb a ha => (ab a ha b hb).symm) bl (bbB bb) (List.mem_filter.mp bb).2 zA
  let W := diff S U
  have wp := diff_perm hn un uS
  have wl := wp.length_eq
  simp only [List.length_append] at wl
  change W.length+U.length=S.length at wl
  rw [sL] at wl
  have cross := L.cross_perm_left wp S
  rw [L.cross_append_left] at cross
  change L.cross W S+L.cross U S=L.edges2 S at cross
  have lu := L.cross_le_of_deg U S 8 cost
  have lw := L.cross_le_of_deg W S 10 (fun x hx => upper x (diff_sub hx))
  omega

/-- The hereditary form of II §4.2, obtained by truncating a larger list. -/
theorem capTwo20_of_k2 {S T : List V} (tS : T⊆S) (tn : T.Nodup)
    (hB : G.Bound T 2) (k : K2_11 G S) (tur : Tur G 11 S) : T.length≤20 := by
  by_cases short : T.length≤20
  · exact short
  · let A := T.take 21
    have sub : A<+T := List.take_sublist ..
    have aS := List.Subset.trans sub.subset tS
    exact False.elim (no21_of_k2_two G (sub.nodup tn)
      (by simp [A,List.length_take,Nat.min_eq_left (show 21≤T.length by omega)])
      (G.bound_mono hB sub.subset) (k2_11_mono G k aS) (tur11_mono G tur aS))

/-- Weaker hereditary cap, without K2: 22 vertices force a 10-regular
triangle-free complement, and the already verified order-2k+2 lemma
supplies a forbidden 11-clique. -/
theorem no22_two {S : List V} (hn : S.Nodup) (sL : S.length=22)
    (hB : G.Bound S 2) (no : NoK11 G S) (tur : Tur G 11 S) : False := by
  let L := opposite G
  have tf := opp_tf_of_two G hB
  have upper (x : V) (hx : x∈S) : L.deg S x≤10 :=
    k11_of_opp_ind G no (List.filter_sublist ..).subset (trianglefree_neighbor_ind L hn tf hx)
  have he := tur S hn (fun _ hx => hx) 2
  have compl := complement_edges G hn
  rw [sL] at he compl
  change G.edges2 S≤242 at he
  change G.edges2 S+L.edges2 S=(22:Int)*21 at compl
  have lo : 220≤L.edges2 S := by omega
  have reg (x : V) (hx : x∈S) : L.deg S x=10 := by
    let T := S.erase x
    have ts : T⊆S := List.erase_sublist.subset
    have tl : T.length=21 := by simp [T,List.length_erase_of_mem hx,sL]
    have cut := L.cross_le_of_deg T S 10 (fun y hy => upper y (ts hy))
    rw [tl] at cut
    have eq := L.cross_perm_left (List.perm_cons_erase hx).symm S
    rw [L.cross_cons] at eq
    change (L.deg S x : Int)+L.cross T S=L.edges2 S at eq
    have up := upper x hx
    omega
  obtain ⟨I,hIS,hI,hIL⟩ :=
    EG617Higher.trianglefree_regular_plus_two 10 (by decide) L hn sL tf reg
  have tooSmall := k11_of_opp_ind G no hIS hI
  omega

theorem capTwo21_of_noK11 {S : List V} (hn : S.Nodup)
    (hB : G.Bound S 2) (no : NoK11 G S) (tur : Tur G 11 S) : S.length≤21 := by
  by_cases small : S.length≤21
  · exact small
  · let T := S.take 22
    have sub : T<+S := List.take_sublist ..
    exact False.elim (no22_two G (sub.nodup hn)
      (by simp [T,List.length_take,Nat.min_eq_left (show 22≤S.length by omega)])
      (G.bound_mono hB sub.subset) (noK11_mono G no sub.subset) (tur11_mono G tur sub.subset))

/-- The order-34 cap-three obstruction used in II §4.1.
All closed-neighbourhood residues have at most 21 vertices, forcing
minimum degree at least 12, whereas TUR permits at most 402 oriented edges. -/
theorem no34_three {S : List V} (hn : S.Nodup) (sL : S.length=34)
    (hB : G.Bound S 3) (no : NoK11 G S) (tur : Tur G 11 S) : False := by
  have min (x : V) (hx : x∈S) : 12≤G.deg S x := by
    let A := G.outside S [x]
    have aS : A⊆S := (List.filter_sublist ..).subset
    have an : A.Nodup := (List.filter_sublist ..).nodup hn
    have ab : G.Bound A 2 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
    have small := capTwo21_of_noK11 G an ab (noK11_mono G no aS) (tur11_mono G tur aS)
    have size := (G.closed_perm S x).length_eq
    rw [List.length_append,G.closed_length hn hx,sL] at size
    change G.deg S x+1+A.length=34 at size
    omega
  have edges := G.cross_ge_of_deg S S 12 min
  have upper := tur S hn (fun _ hx => hx) 3
  rw [sL] at edges upper
  change 408≤G.edges2 S at edges
  change G.edges2 S≤402 at upper
  omega

theorem capThree33_of_noK11 {S : List V} (hn : S.Nodup)
    (hB : G.Bound S 3) (no : NoK11 G S) (tur : Tur G 11 S) : S.length≤33 := by
  by_cases small : S.length≤33
  · exact small
  · let T := S.take 34
    have sub : T<+S := List.take_sublist ..
    exact False.elim (no34_three G (sub.nodup hn)
      (by simp [T,List.length_take,Nat.min_eq_left (show 34≤S.length by omega)])
      (G.bound_mono hB sub.subset) (noK11_mono G no sub.subset) (tur11_mono G tur sub.subset))

end EG617R11

#print axioms EG617R11.no21_of_k2_two
#print axioms EG617R11.capTwo20_of_k2

#print axioms EG617R11.capTwo21_of_noK11
#print axioms EG617R11.capThree33_of_noK11
