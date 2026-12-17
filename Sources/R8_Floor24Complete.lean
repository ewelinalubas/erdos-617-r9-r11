import R8_Floor24NoCore50
/-
  r = 8: the sharp local 24-vertex floor, without an external graph
  catalogue or LRAT certificates. Compare the target inequality r8-p324
  in Robert Sneiderman, r7-r8/main.tex.
-/

namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light
set_option maxHeartbeats 3000000

section
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem deletion_core_cover_exchange {W A B : List V} {z : V} (P : V→Bool)
    (hn : W.Nodup) (hp : z::(A++B)~W)
    (hA : A.length=7) (hB : B.length=7) (hiA : L.Ind A) (hiB : L.Ind B)
    (hd : L.deg A z=1)
    (E : List (V × V)) (hEl : E.length≤1)
    (hcross : ∀ a∈A,∀ b∈B,L.adj a b=(!(L.adj z a && L.adj z b) && !E.contains (a,b)))
    (hD7 : (W.filter (fun v => !P v)).length=7)
    (hCn : (W.filter P).length=8) (hCe : 10≤L.edges2 (W.filter P))
    (hUn : ∀ x∈W,∀ y∈W,P x=false → P y=false → L.adj x y=false) :
    ∃ T : List V, T⊆W ∧ T.Nodup ∧ T.length=8 ∧ L.edges2 T≤4 ∧
      7≤(T.filter P).length := by
  have hn' := hp.symm.nodup hn
  obtain ⟨hz,hnAB⟩ := List.nodup_cons.mp hn'
  obtain ⟨_,hBn,hab⟩ := List.nodup_append.mp hnAB
  have hzA : z∉A := fun h => hz (List.mem_append_left _ h)
  have hzB : z∉B := fun h => hz (List.mem_append_right _ h)
  have haW : A⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbW : B⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzW : z∈W := hp.subset (List.mem_cons_self ..)
  have hF : (A.filter (L.adj z)).length=1 := hd
  obtain ⟨p,hpF⟩ := List.length_eq_one_iff.mp hF
  have hpA' : p∈A.filter (L.adj z) := by simp [hpF]
  obtain ⟨hpA,hzp⟩ := List.mem_filter.mp hpA'
  have hpW := haW hpA
  have hpB : p∉B := fun h => hab p hpA p h rfl
  have lone (a : V) (ha : a∈A) (hne : a≠p) : L.adj z a=false := by
    cases h : L.adj z a with
    | false => rfl
    | true =>
      have hh : a∈A.filter (L.adj z) := List.mem_filter.mpr ⟨ha,h⟩
      exact False.elim (hne (by simpa [hpF] using hh))
  let T0 := z::A
  have hT0 : T0⊆W := fun _ hv => (List.mem_cons.mp hv).elim
    (fun h => h ▸ hzW) (fun h => haW h)
  have hT0n : T0.Nodup := List.nodup_cons.mpr ⟨hzA,hiA.1⟩
  have hT0l : T0.length=8 := by simp [T0,hA]
  have hT0e : L.edges2 T0=2 := by rw [show T0=z::A from rfl,attached_to_ind L hiA,hd]; decide
  by_cases h0 : 7≤(T0.filter P).length
  · exact ⟨T0,hT0,hT0n,hT0l,by omega,h0⟩
  let U := T0.filter (fun v => !P v)
  have huLen := (List.filter_append_perm P T0).length_eq
  rw [List.length_append,hT0l] at huLen
  change (T0.filter P).length+U.length=8 at huLen
  have hUn' : U.Nodup := (List.filter_sublist ..).nodup hT0n
  have h2u : 2≤U.length := by omega
  have hRegular : ∃ a∈A,a≠p ∧ P a=false := by
    apply Classical.byContradiction
    intro hno
    have hUP : U⊆[z,p] := by
      intro u hu
      obtain ⟨huT,hPu⟩ := List.mem_filter.mp hu
      rcases List.mem_cons.mp huT with h|h
      · simp [h]
      · by_cases h' : u=p
        · simp [h']
        · have hf : P u=false := by simpa using hPu
          exact False.elim (hno ⟨u,h,h',hf⟩)
    by_cases hzU : z∈U
    · have hnotp : p∉U := by
        intro hh
        have h1 : P z=false := by simpa using (List.mem_filter.mp hzU).2
        have h2 : P p=false := by simpa using (List.mem_filter.mp hh).2
        have h := hUn z hzW p hpW h1 h2
        rw [hzp] at h
        contradiction
      have hs : U⊆[z] := by
        intro u hu
        have h := hUP hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        exact h.elim id (fun e => False.elim (hnotp (e ▸ hu)))
      have hh := hUn'.length_le_of_subset hs
      simp at hh
      omega
    · have hs : U⊆[p] := by
        intro u hu
        have h := hUP hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        exact h.elim (fun e => False.elim (hzU (e ▸ hu))) id
      have hh := hUn'.length_le_of_subset hs
      simp at hh
      omega
  obtain ⟨a,ha,hne,hPa⟩ := hRegular
  have hBP : ∀ b∈B,P b=true := by
    intro b hb
    cases h : P b with
    | true => rfl
    | false =>
      have hLost {u v : V} (hu : u∈A) (hun : u≠p) (hv : v∈B)
          (hPu : P u=false) (hPv : P v=false) : (u,v)∈E := by
        have hbad' := hUn u (haW hu) v (hbW hv) hPu hPv
        rw [hcross u hu v hv,lone u hu hun] at hbad'
        simpa [List.contains_eq_mem] using hbad'
      have habE := hLost ha hne hb hPa h
      have uniq {u v : V} (hh : (u,v)∈E) : u=a ∧ v=b := by
        have hnE : 0<E.length := List.length_pos_iff_exists_mem.mpr ⟨_,habE⟩
        obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp (show E.length=1 by omega)
        have h1 : (a,b)=t := by simpa [ht] using habE
        have h2 : (u,v)=t := by simpa [ht] using hh
        exact Prod.mk.inj (h2.trans h1.symm)
      let D := W.filter (fun v => !P v)
      have hdsmall : D⊆[z,p,a,b] := by
        intro u hu
        obtain ⟨huW,hu'⟩ := List.mem_filter.mp hu
        have hPu : P u=false := by simpa using hu'
        rcases List.mem_cons.mp (hp.symm.subset huW) with hu|hu
        · simp [hu]
        · rcases List.mem_append.mp hu with hu|hu
          · by_cases hUp : u=p
            · simp [hUp]
            · have hh := uniq (hLost hu hUp hb hPu h)
              simp [hh.1]
          · have hh := uniq (hLost ha hne hu hPa hPu)
            simp [hh.2]
      have hDn : D.Nodup := (List.filter_sublist ..).nodup hn
      have hx := hDn.length_le_of_subset hdsmall
      change D.length=7 at hD7
      simp at hx
      omega
  have cover7 (x : V) : 7≤((x::B).filter P).length := by
    have hh : (B.filter P).length=B.length := List.length_filter_eq_length_iff.mpr hBP
    cases h : P x <;> simp [h,hh,hB]
  have hT1 : z::B⊆W := fun _ hv => (List.mem_cons.mp hv).elim
    (fun h => h ▸ hzW) (fun h => hbW h)
  have hT2 : p::B⊆W := fun _ hv => (List.mem_cons.mp hv).elim
    (fun h => h ▸ hpW) (fun h => hbW h)
  let q := L.deg B z
  have hq : q≤7 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq hB)
  have hqP : L.deg B p≤7-q := by
    have hF' := filter_len_mono (L.adj p) (fun v => !L.adj z v) B (fun v hv h => by
      rw [hcross p hpA v hv,hzp] at h
      cases h' : L.adj z v <;> simp [h'] at h ⊢)
    change L.deg B p≤(B.filter (fun v => !L.adj z v)).length at hF'
    have hlen := (List.filter_append_perm (L.adj z) B).length_eq
    rw [List.length_append,hB] at hlen
    change q+(B.filter (fun v => !L.adj z v)).length=7 at hlen
    omega
  have hT1e : L.edges2 (z::B)=2*(q:Int) := attached_to_ind L hiB
  have hT2e : L.edges2 (p::B)≤2*((7-q : Nat):Int) := by
    rw [attached_to_ind L hiB]
    omega
  by_cases hl : q≤2
  · exact ⟨z::B,hT1,List.nodup_cons.mpr ⟨hzB,hBn⟩,by simp [hB],by omega,cover7 z⟩
  by_cases hh : L.deg B p≤2
  · exact ⟨p::B,hT2,List.nodup_cons.mpr ⟨hpB,hBn⟩,by simp [hB],
      by rw [attached_to_ind L hiB]; omega,cover7 p⟩
  let C := W.filter P
  have hcN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hbC : B⊆C := fun _ hv => List.mem_filter.mpr ⟨hbW hv,hBP _ hv⟩
  let X := C.filter (fun v => !B.contains v)
  have hxp : X++B~C := Graph.subset_perm C B hcN hBn hbC
  have hxL := hxp.length_eq
  change C.length=8 at hCn
  rw [List.length_append,hB,hCn] at hxL
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp (show X.length=1 by omega)
  have htp : t::B~C := by simpa [ht] using hxp
  have htCases : t=z ∨ t=p := by
    by_cases htz : t=z
    · exact Or.inl htz
    by_cases htp' : t=p
    · exact Or.inr htp'
    have hnpZ : P z=false := by
      cases h : P z with
      | false => rfl
      | true =>
        have hzC : z∈C := List.mem_filter.mpr ⟨hzW,h⟩
        rcases List.mem_cons.mp (htp.symm.subset hzC) with h'|h'
        · exact False.elim (htz h'.symm)
        · exact False.elim (hzB h')
    have hnpP : P p=false := by
      cases h : P p with
      | false => rfl
      | true =>
        have hpC' : p∈C := List.mem_filter.mpr ⟨hpW,h⟩
        rcases List.mem_cons.mp (htp.symm.subset hpC') with h'|h'
        · exact False.elim (htp' h'.symm)
        · exact False.elim (hpB h')
    have hm := hUn z hzW p hpW hnpZ hnpP
    rw [hzp] at hm
    contradiction
  have he := L.edges2_perm htp
  change 10≤L.edges2 C at hCe
  rcases htCases with rfl|rfl
  · rw [attached_to_ind L hiB] at he
    omega
  · rw [attached_to_ind L hiB] at he
    omega

omit [DecidableEq V] in
theorem two_two_ind_structure {W A B I : List V} {z : V}
    (hPerm : z::(A++B)~W)
    (hp : L.deg A z=2) (hq : L.deg B z=2)
    (hcross : ∀ a∈A,∀ b∈B,L.adj a b= !(L.adj z a && L.adj z b))
    (hIW : I⊆W) (hi : L.Ind I) : I⊆z::A ∨ I⊆z::B ∨ I.length≤4 := by
  let P := A.filter (L.adj z)
  let Q := B.filter (L.adj z)
  have hP : P.length=2 := hp
  have hQ : Q.length=2 := hq
  have hParts (u : V) (hu : u∈I) : u=z ∨ u∈A ∨ u∈B := by
    have hh := hPerm.symm.subset (hIW hu)
    simpa using hh
  have crossForce (a : V) (ha : a∈A) (haI : a∈I) (b : V) (hb : b∈B) (hbI : b∈I) :
      L.adj z a=true ∧ L.adj z b=true := by
    have h := hi.2 a haI b hbI
    rw [hcross a ha b hb] at h
    cases haa : L.adj z a <;> cases hbb : L.adj z b <;> simp [haa,hbb] at h ⊢
  by_cases haI : ∃ a∈I,a∈A
  · obtain ⟨a,ha,haA⟩ := haI
    by_cases hbI : ∃ b∈I,b∈B
    · obtain ⟨b,hb,hbB⟩ := hbI
      have hzI : z∉I := by
        intro hz
        have h := hi.2 z hz a ha
        rw [(crossForce a haA ha b hbB hb).1] at h
        contradiction
      have hSub : I⊆P++Q := by
        intro u hu
        rcases hParts u hu with h|h|h
        · exact False.elim (hzI (h ▸ hu))
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h,(crossForce u h hu b hbB hb).1⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h,(crossForce a haA ha u h hu).2⟩)
      have hh := hi.1.length_le_of_subset hSub
      rw [List.length_append,hP,hQ] at hh
      exact Or.inr (Or.inr hh)
    · exact Or.inl (fun u hu => (hParts u hu).elim
        (fun h => List.mem_cons.mpr (Or.inl h))
        (fun h => h.elim (fun h => List.mem_cons_of_mem _ h) (fun h => False.elim (hbI ⟨u,hu,h⟩))))
  · exact Or.inr (Or.inl (fun u hu => (hParts u hu).elim
      (fun h => List.mem_cons.mpr (Or.inl h))
      (fun h => h.elim (fun h => False.elim (haI ⟨u,hu,h⟩)) (fun h => List.mem_cons_of_mem _ h))))

omit [DecidableEq V] in
def exclusiveRow (W : List V) (a b c : V) : List V :=
  W.filter (fun v => L.adj a v && !L.adj b v && !L.adj c v)

omit [DecidableEq V] in
theorem triangle_exclusive_ledger (W : List V) (a b c : V)
    (hCov : ∀ w∈W,L.adj a w=true ∨ L.adj b w=true ∨ L.adj c w=true) :
    2*(W.length:Int) ≤ L.cross [a,b,c] W +
      ((exclusiveRow L W a b c).length : Int) +
      ((exclusiveRow L W b a c).length : Int) +
      ((exclusiveRow L W c a b).length : Int) := by
  induction W with
  | nil => simp [L.cross_nil_right,exclusiveRow]
  | cons w W ih =>
    have h := ih (fun u hu => hCov u (List.mem_cons_of_mem _ hu))
    have hh := hCov w (List.mem_cons_self ..)
    simp only [L.cross_cons,L.cross_nil_left,List.length_cons,Int.natCast_add] at h ⊢
    simp only [Graph.deg,exclusiveRow] at h ⊢
    cases ha : L.adj a w <;> cases hb : L.adj b w <;> cases hc : L.adj c w <;>
      simp [ha,hb,hc] at hh ⊢ <;> omega

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem one_side_singleton_shell_caps {S W N : List (Fin 65)}
    (hWS : W⊆S) (hNS : N⊆S) (hWn : W.Nodup)
    (hDis : ∀ a∈N,a∉W)
    (h3 : (colorGraph c hs i).Bound S 3)
    (h2 : (colorGraph c hs i).Bound W 2)
    {A B : List (Fin 65)} {z : Fin 65}
    (hp : z::(A++B)~W) (hA : A.length=7) (hB : B.length=7)
    (hiA : (complement G).Ind A) (hiB : (complement G).Ind B)
    (hpA : (complement G).deg A z=1) :
    (∀ a∈N,(colorGraph c hs i).deg W a≤6) ∧
    EG617R7Light.TriangleFreeOn (complement G) N := by
  let L := G
  let M := complement L
  have ht := trianglefree_complement_of_bound_two L h2
  let T := z::A
  have hAn : T.Nodup := (List.nodup_cons.mp (hp.symm.nodup hWn)).elim
    (fun h hn => List.nodup_cons.mpr ⟨fun h' => h (List.mem_append_left _ h'),(List.nodup_append.mp hn).1⟩)
  have hT : T.length=8 := by simp [T,hA]
  have hTW : T⊆W := by
    intro u hu
    apply hp.subset
    rcases List.mem_cons.mp hu with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hTA : T++B~W := hp
  have hBW : B⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzW : z∈W := hTW (List.mem_cons_self ..)
  have hBz : (z::B).Nodup := by
    obtain ⟨h,n⟩ := List.nodup_cons.mp (hp.symm.nodup hWn)
    exact List.nodup_cons.mpr ⟨fun hz => h (List.mem_append_right _ hz),(List.nodup_append.mp n).2.1⟩
  have hF : (A.filter (M.adj z)).length=1 := hpA
  obtain ⟨p,hpF⟩ := List.length_eq_one_iff.mp hF
  have hpA' : p∈A.filter (M.adj z) := by simp [hpF]
  obtain ⟨hpIn,hzp⟩ := List.mem_filter.mp hpA'
  have hpW : p∈W := hTW (List.mem_cons_of_mem _ hpIn)
  have hBp : (p::B).Nodup := by
    have hh := (List.nodup_append.mp (List.nodup_cons.mp (hp.symm.nodup hWn)).2).2.2
    exact List.nodup_cons.mpr ⟨fun hb => hh p hpIn p hb rfl,hiB.1⟩
  let q := M.deg B z
  have hqP : M.deg B p+q≤7 := by
    let Q := B.filter (M.adj z)
    have hQn : Q.Nodup := (List.filter_sublist ..).nodup hiB.1
    have hh := nonneigh_count M hQn (List.filter_sublist ..).subset
      (fun b hb => ht z hzW p hpW b (hBW (List.mem_filter.mp hb).1) hzp (List.mem_filter.mp hb).2)
    change q+M.deg B p≤B.length at hh
    omega
  have hRowsA (u : Fin 65) (hu : u∈N) : L.deg T u≤2 := by
    have h := eight_set_row_cap hs hb i T hAn hT (fun h' => hDis u hu (hTW h'))
    have hE := attached_to_ind M hiA (z:=z)
    change M.edges2 T=2*(M.deg A z : Int) at hE
    rw [hpA] at hE
    change 2*(L.deg T u : Int)≤2+M.edges2 T at h
    omega
  have hRowsB (u : Fin 65) (hu : u∈N) : L.deg B u≤4 := by
    have hzBn : u∉z::B := fun h => hDis u hu ((List.mem_cons.mp h).elim
      (fun h' => h' ▸ hzW) (fun h' => hBW h'))
    have hpBn : u∉p::B := fun h => hDis u hu ((List.mem_cons.mp h).elim
      (fun h' => h' ▸ hpW) (fun h' => hBW h'))
    have h1 := eight_set_row_cap hs hb i (z::B) hBz (by simp [hB]) hzBn
    have h2 := eight_set_row_cap hs hb i (p::B) hBp (by simp [hB]) hpBn
    change 2*(L.deg (z::B) u : Int)≤2+M.edges2 (z::B) at h1
    change 2*(L.deg (p::B) u : Int)≤2+M.edges2 (p::B) at h2
    rw [attached_to_ind M hiB] at h1 h2
    have hd1 : L.deg B u≤L.deg (z::B) u := ((List.sublist_cons_self ..).filter _).length_le
    have hd2 : L.deg B u≤L.deg (p::B) u := ((List.sublist_cons_self ..).filter _).length_le
    change 2*(L.deg (z::B) u : Int)≤2+2*(q:Int) at h1
    omega
  constructor
  · intro u hu
    have hh := (hTA.filter (L.adj u)).length_eq
    change L.deg (T++B) u=L.deg W u at hh
    rw [L.deg_append] at hh
    have huA := hRowsA u hu
    have huB := hRowsB u hu
    change L.deg W u≤6
    omega
  · apply trianglefree_of_no_clique_three M
    intro J hJN hj hJl
    have hJS : J⊆S := fun _ h => hNS (hJN h)
    obtain ⟨hU,hUc⟩ := shell_outside_budget L S T J
      (fun _ h => hWS (hTW h)) hJS (fun u hu huJ => hDis u (hJN huJ) (hTW hu))
      (ind_of_complement_clique L hj) h3
    rw [hJl] at hU
    let U := L.outside T J
    have hUl : U.length=0 := by
      apply Nat.eq_zero_of_not_pos
      intro hh
      obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp hh
      have h := hU [u] (by simpa using hu) (L.ind_single u)
      simp at h
    have hCap := L.cross_le_of_deg J T 2 (fun u hu => hRowsA u (hJN hu))
    rw [hJl] at hCap
    change (T.length : Int)≤(U.length : Int)+L.cross J T at hUc
    omega


include hb in
theorem deletion_nonedge_rows_at_least_nine (S W : List (Fin 65))
    (hWS : W⊆S) (hWn : W.Nodup) (hWL : W.length=15)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆W → Clique G Q → Q.length=8 → False)
    {A B : List (Fin 65)} {z : Fin 65}
    (hp : z::(A++B)~W) (hA : A.length=7) (hB : B.length=7)
    (hiA : (complement G).Ind A) (hiB : (complement G).Ind B)
    (hdA : (complement G).deg A z=1)
    (E : List (Fin 65 × Fin 65)) (hEl : E.length≤1)
    (hcross : ∀ a∈A,∀ b∈B,(complement G).adj a b=
        (!((complement G).adj z a && (complement G).adj z b) && !E.contains (a,b)))
    {a b : Fin 65} (ha : a∈S) (hb' : b∈S)
    (haW : a∉W) (hbW : b∉W) (hab : (complement (colorGraph c hs i)).adj a b=true) :
    9≤(colorGraph c hs i).cross [a,b] W := by
  let L := G
  let M := complement L
  let U := L.outside W [a,b]
  let P := fun u => L.adj a u || L.adj b u
  change M.adj a b=true at hab
  obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp hab
  have hJ : [a,b]⊆S := by simpa using And.intro ha hb'
  have hSub : ∀ w∈W,w∉[a,b] := by
    intro w hw
    simp [show w≠a from fun h => haW (h ▸ hw),show w≠b from fun h => hbW (h ▸ hw)]
  obtain ⟨hU,hUc⟩ := shell_outside_budget L S W [a,b] hWS hJ hSub (ind_pair L hne hno) h3
  have hUW : U⊆W := fun _ h => (L.outside_mem.mp h).1
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hWn
  have huLen := bound_one_implies_at_most_seven L hUn hU
    (fun Q hQ => hNo Q (fun _ hv => hUW (hQ hv)))
  change (W.length : Int)≤(U.length : Int)+L.cross [a,b] W at hUc
  have hCross : L.cross [a,b] W=(L.deg W a : Int)+L.deg W b := by
    simp [L.cross_cons,L.cross_nil_left]
  change 9≤L.cross [a,b] W
  apply Classical.byContradiction
  intro hlow
  have hUlen : U.length=7 := by omega
  have hE : L.deg W a+L.deg W b=8 := by omega
  have ⟨hCL,hCE⟩ := floor23_cover_dense hs hb i W hWn hWL haW hbW hne hno hE hUlen
  have hUncovered (u : Fin 65) (hu : u∈W) (v : Fin 65) (hv : v∈W)
      (hPu : P u=false) (hPv : P v=false) : M.adj u v=false := by
    by_cases h : M.adj u v=false
    · exact h
    have ht : M.adj u v=true := by cases he : M.adj u v <;> simp_all
    obtain ⟨hnuv,hL⟩ := (complement_true_iff L u v).mp ht
    have hUmem (w : Fin 65) (hw : w∈W) (hP : P w=false) : w∈U := by
      have hh : L.adj a w=false ∧ L.adj b w=false := by
        simpa [P,Bool.or_eq_false_iff] using hP
      apply L.outside_mem.mpr
      exact ⟨hw,hSub w hw,by simpa using hh⟩
    have hp : [u,v]⊆U := by simpa using And.intro (hUmem u hu hPu) (hUmem v hv hPv)
    have hlen := hU [u,v] hp (ind_pair L hnuv hL)
    simp at hlen
  have hUeq : U=W.filter (fun v => !P v) := by
    unfold U Graph.outside
    apply List.filter_congr
    intro w hw
    have hh := hSub w hw
    simp [P,hh]
  rw [hUeq] at hUlen
  obtain ⟨T,hTW,hTn,hT,hTE,hTP⟩ :=
    deletion_core_cover_exchange M P hWn hp hA hB hiA hiB hdA E hEl hcross hUlen hCL hCE hUncovered
  have hh := small_cover_overlap hs hb i T hTn hT
    (fun h => haW (hTW h)) (fun h => hbW (hTW h)) hTE
  change (T.filter P).length≤6 at hh
  omega

include hb in
theorem no_singleton_core49 {S N W : List (Fin 65)}
    (hWS : W⊆S) (hNS : N⊆S) (hWn : W.Nodup) (hWL : W.length=15)
    (hNn : N.Nodup) (hNL : N.length=8) (hDis : ∀ a∈N,a∉W)
    (h3 : (colorGraph c hs i).Bound S 3) (h2 : (colorGraph c hs i).Bound W 2)
    (hNo : ∀ Q : List (Fin 65),Q⊆W → Clique G Q → Q.length=8 → False)
    (hdeg : ∀ a∈N,(complement G).deg N a≤(colorGraph c hs i).deg W a)
    (hlo : 14≤(complement G).edges2 N) (hhi : (complement G).edges2 N≤26)
    (hBudget : 2*(colorGraph c hs i).cross N W≤(complement G).edges2 N+26)
    {A B : List (Fin 65)} {z : Fin 65}
    (hp : z::(A++B)~W) (hA : A.length=7) (hB : B.length=7)
    (hiA : (complement G).Ind A) (hiB : (complement G).Ind B)
    (hdA : (complement G).deg A z=1)
    (E : List (Fin 65 × Fin 65)) (hEl : E.length≤1)
    (hcross : ∀ a∈A,∀ b∈B,(complement G).adj a b=
        (!((complement G).adj z a && (complement G).adj z b) && !E.contains (a,b))) : False := by
  let L := G
  let M := complement L
  let f := (M.edges2 N/2).toNat
  have hfE := M.edges2_even N
  change 14≤M.edges2 N at hlo
  change M.edges2 N≤26 at hhi
  have hE : M.edges2 N=2*(f:Int) := by dsimp [f]; omega
  have hBudget' : (N.map (L.deg W)).sum≤f+14 := by
    change 2*L.cross N W≤M.edges2 N+26 at hBudget
    have hh : L.cross N W=((N.map (L.deg W)).sum : Int) := sumOn_natCast_local _ _
    omega
  obtain ⟨h6,ht⟩ := one_side_singleton_shell_caps hs hb i hWS hNS hWn hDis h3 h2 hp hA hB hiA hiB hdA
  have h9 (a : Fin 65) (ha : a∈N) (b : Fin 65) (hb' : b∈N) (hab : M.adj a b=true) :
      9≤L.deg W a+L.deg W b := by
    have hh := deletion_nonedge_rows_at_least_nine hs hb i S W hWS hWn hWL h3 hNo
      hp hA hB hiA hiB hdA E hEl hcross (hNS ha) (hNS hb') (hDis a ha) (hDis b hb') hab
    change 9≤L.cross [a,b] W at hh
    simp [L.cross_cons,L.cross_nil_left] at hh
    omega
  exact no_clean50_shell_arithmetic M N hNn hNL ht (L.deg W) hdeg h6 h9
    (by omega) (by omega) hE hBudget'

include hb in
theorem two_two_exclusive_row_bound {S W N A B : List (Fin 65)} {z u v w : Fin 65}
    (hWS : W⊆S) (hNS : N⊆S) (hWn : W.Nodup)
    (h3 : (colorGraph c hs i).Bound S 3) (hDis : ∀ x∈N,x∉W)
    (hp : z::(A++B)~W) (hA : A.length=7) (hB : B.length=7)
    (hiA : (complement G).Ind A) (hiB : (complement G).Ind B)
    (hdA : (complement G).deg A z=2) (hdB : (complement G).deg B z=2)
    (hcross : ∀ a∈A,∀ b∈B,(complement G).adj a b= !((complement G).adj z a && (complement G).adj z b))
    (hu : u∈N) (hv : v∈N) (hw : w∈N) (hvw : (complement G).adj v w=true) :
    (exclusiveRow G W u v w).length≤4 := by
  let L := G
  let M := complement L
  let I := exclusiveRow L W u v w
  have hIW : I⊆W := (List.filter_sublist ..).subset
  have hIn : I.Nodup := (List.filter_sublist ..).nodup hWn
  obtain ⟨hU,_⟩ := nonedge_rows_cover L S N W hNS hWS hDis h3 hv hw hvw
  have hIU : I⊆L.outside W [v,w] := by
    intro x hx
    obtain ⟨hxW,hx'⟩ := List.mem_filter.mp hx
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hx'
    have h3' := (Bool.and_eq_true_iff.mp h1).2
    have hvx : L.adj v x=false := by simpa using h3'
    have hwx : L.adj w x=false := by simpa using h2
    apply L.outside_mem.mpr
    exact ⟨hxW,by simp [show x≠v from fun h => hDis v hv (h ▸ hxW),
        show x≠w from fun h => hDis w hw (h ▸ hxW)],by simpa using And.intro hvx hwx⟩
  have hI : M.Ind I := by
    refine ⟨hIn,?_⟩
    intro a ha b hb'
    cases h : M.adj a b
    · rfl
    · obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp h
      have hlen := hU [a,b] (by simpa using And.intro (hIU ha) (hIU hb'))
        (ind_pair L hne hno)
      simp at hlen
  have sparse (R : List (Fin 65)) (hR : R.length=7) (hrI : M.Ind R) (hRn : (z::R).Nodup)
      (hRz : M.deg R z=2) (hRW : z::R⊆W) (hIR : I⊆z::R) : I.length≤4 := by
    have hcap := eight_set_row_cap hs hb i (z::R) hRn (by simp [hR]) (fun h => hDis u hu (hRW h))
    change 2*(L.deg (z::R) u : Int)≤2+M.edges2 (z::R) at hcap
    rw [attached_to_ind M hrI,hRz] at hcap
    have hsub : I⊆(z::R).filter (L.adj u) := by
      intro x hx
      have hx' := (List.mem_filter.mp hx).2
      have hu' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx').1).1
      exact List.mem_filter.mpr ⟨hIR hx,hu'⟩
    have hl := hIn.length_le_of_subset hsub
    change I.length≤L.deg (z::R) u at hl
    omega
  have hN := hp.symm.nodup hWn
  obtain ⟨hzAB,hnAB⟩ := List.nodup_cons.mp hN
  obtain ⟨hAn,hBn,_⟩ := List.nodup_append.mp hnAB
  change I.length≤4
  rcases two_two_ind_structure M hp hdA hdB hcross hIW hI with h|h|h
  · exact sparse A hA hiA (List.nodup_cons.mpr ⟨fun h => hzAB (List.mem_append_left _ h),hAn⟩)
      hdA (fun x hx => hp.subset (List.mem_cons.mpr ((List.mem_cons.mp hx).imp id
        (fun h => List.mem_append_left _ h)))) h
  · exact sparse B hB hiB (List.nodup_cons.mpr ⟨fun h => hzAB (List.mem_append_right _ h),hBn⟩)
      hdB (fun x hx => hp.subset (List.mem_cons.mpr ((List.mem_cons.mp hx).imp id
        (fun h => List.mem_append_right _ h)))) h
  · exact h

include hb in
theorem no_two_two_core49 {S N W : List (Fin 65)}
    (hWS : W⊆S) (hNS : N⊆S) (hWn : W.Nodup) (hWL : W.length=15)
    (hNn : N.Nodup) (hNL : N.length=8) (hDis : ∀ a∈N,a∉W)
    (h3 : (colorGraph c hs i).Bound S 3) (h2 : (colorGraph c hs i).Bound W 2)
    (hM6 : (complement G).Bound N 6)
    (hNo : ∀ Q : List (Fin 65),Q⊆W → Clique G Q → Q.length=8 → False)
    (hdeg : ∀ a∈N,(complement G).deg N a≤(colorGraph c hs i).deg W a)
    (hBudget : 2*(colorGraph c hs i).cross N W≤(complement G).edges2 N+26)
    {A B : List (Fin 65)} {z : Fin 65}
    (hp : z::(A++B)~W) (hA : A.length=7) (hB : B.length=7)
    (hiA : (complement G).Ind A) (hiB : (complement G).Ind B)
    (hdA : (complement G).deg A z=2) (hdB : (complement G).deg B z=2)
    (hcross : ∀ a∈A,∀ b∈B,(complement G).adj a b= !((complement G).adj z a && (complement G).adj z b)) : False := by
  let L := G
  let M := complement L
  change 2*L.cross N W≤M.edges2 N+26 at hBudget
  have ht : EG617R7Light.TriangleFreeOn M N := by
    apply trianglefree_of_no_clique_three M
    intro J hJN hj hJl
    have hJS : J⊆S := fun _ h => hNS (hJN h)
    obtain ⟨hU,_⟩ := shell_outside_budget L S W J hWS hJS
      (fun u hu huJ => hDis u (hJN huJ) hu) (ind_of_complement_clique L hj) h3
    rw [hJl] at hU
    let U := L.outside W J
    have hUl : U=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      have hh := hU [u] (by simpa using hu) (L.ind_single u)
      simp at hh
    have hCap := M.cross_le_of_deg J J 2 (fun u hu => by
      have hh := M.deg_lt_size hu
      omega)
    rw [hJl] at hCap
    change M.edges2 J≤6 at hCap
    have hJbudget := subset_cross_budget L N W J M hNn hj.1 hJN hdeg
    have h16 : L.cross J W≤16 := by omega
    obtain ⟨a,J',rfl⟩ := List.exists_cons_of_length_pos (show 0<J.length by omega)
    obtain ⟨b,K,rfl⟩ := List.exists_cons_of_length_pos (show 0<J'.length by
      simp only [List.length_cons] at hJl
      omega)
    obtain ⟨d,T,rfl⟩ := List.exists_cons_of_length_pos (show 0<K.length by
      simp only [List.length_cons] at hJl
      omega)
    have hT : T=[] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at hJl
      omega
    subst T
    have haN := hJN (List.mem_cons_self ..)
    have hbN := hJN (by simp : b∈[a,b,d])
    have hdN := hJN (by simp : d∈[a,b,d])
    have hNod := List.nodup_cons.mp hj.1
    have hNod' := List.nodup_cons.mp hNod.2
    have habNE : a≠b := fun h => hNod.1 (h ▸ List.mem_cons_self ..)
    have hadNE : a≠d := fun h => hNod.1 (h ▸ (by simp : d∈[b,d]))
    have hbdNE : b≠d := fun h => hNod'.1 (h ▸ List.mem_cons_self ..)
    have hab := hj.2 a (by simp) b (by simp) habNE
    have had := hj.2 a (by simp) d (by simp) hadNE
    have hbd := hj.2 b (by simp) d (by simp) hbdNE
    have hc (v : Fin 65) (hv : v∈W) :
        L.adj a v=true ∨ L.adj b v=true ∨ L.adj d v=true := by
      cases h1 : L.adj a v
      · cases h2 : L.adj b v
        · cases h3' : L.adj d v
          · have hvU : v∈U := L.outside_mem.mpr
              ⟨hv,by simp [show v≠a from fun h => hDis a haN (h ▸ hv),
                show v≠b from fun h => hDis b hbN (h ▸ hv),
                show v≠d from fun h => hDis d hdN (h ▸ hv)],by simp [h1,h2,h3']⟩
            rw [hUl] at hvU
            exact False.elim (List.not_mem_nil hvU)
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have e1 := two_two_exclusive_row_bound hs hb i hWS hNS hWn h3 hDis
      hp hA hB hiA hiB hdA hdB hcross haN hbN hdN hbd
    have e2 := two_two_exclusive_row_bound hs hb i hWS hNS hWn h3 hDis
      hp hA hB hiA hiB hdA hdB hcross hbN haN hdN had
    have e3 := two_two_exclusive_row_bound hs hb i hWS hNS hWn h3 hDis
      hp hA hB hiA hiB hdA hdB hcross hdN haN hbN hab
    have hh := triangle_exclusive_ledger L W a b d hc
    rw [hWL] at hh
    change (exclusiveRow L W a b d).length≤4 at e1
    change (exclusiveRow L W b a d).length≤4 at e2
    change (exclusiveRow L W d a b).length≤4 at e3
    omega
  obtain ⟨a,ha,b,hb',d,hd,e,he',hJn,hab,hde⟩ :=
    disjoint_edges_of_trianglefree_shell M hNn hNL hM6 ht
  let J := [a,b,d,e]
  have hJN : J⊆N := by simpa [J] using And.intro ha (And.intro hb' (And.intro hd he'))
  have hCap := edge4_le_of_two_edges M ht ha hb' hd he' hab hde
  have hD := subset_cross_budget L N W J M hNn hJn hJN hdeg
  have hSum := L.cross_append_left [a,b] [d,e] W
  change L.cross J W=L.cross [a,b] W+L.cross [d,e] W at hSum
  have hSpl : (complement G).edges2 W=100 ∨
      ∃ (A B : List (Fin 65)) (z : Fin 65), let M := complement G
         (z::(A++B))~W ∧ A.length=7 ∧ B.length=7 ∧ M.Ind A ∧ M.Ind B ∧
         M.deg A z=2 ∧ M.deg B z=2 ∧
         (∀ a∈A,∀ b∈B,M.adj a b= !(M.adj z a && M.adj z b)) :=
    Or.inr ⟨A,B,z,hp,hA,hB,hiA,hiB,hdA,hdB,hcross⟩
  have h9 := clean_core_nonedge_rows_at_least_nine hs hb i S W hWS hWn hWL h3 h2 hNo
    hSpl (hNS ha) (hNS hb') (hDis a ha) (hDis b hb') hab
  have h9' := clean_core_nonedge_rows_at_least_nine hs hb i S W hWS hWn hWL h3 h2 hNo
    hSpl (hNS hd) (hNS he') (hDis d hd) (hDis e he') hde
  change 9≤L.cross [a,b] W at h9
  change 9≤L.cross [d,e] W at h9'
  change M.edges2 J≤8 at hCap
  omega

include hb in
theorem colour_floor3_24_sharp (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=24)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False) :
    212≤(colorGraph c hs i).edges2 S := by
  let L := G
  let M := complement L
  apply Classical.byContradiction
  intro hNot
  have heven := L.edges2_even S
  change ¬212≤L.edges2 S at hNot
  have he : L.edges2 S≤210 := by omega
  obtain ⟨x,hx,h8,hWL,h2,hWe,hNlo,hNhi,hDeg,hBudget⟩ :=
    floor24_only_core49 hs hb i S hn hS h3 hNo he
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hnN : N.Nodup := (List.filter_sublist ..).nodup hn
  have hnW : W.Nodup := (List.filter_sublist ..).nodup hn
  have hD (u : Fin 65) (hu : u∈N) : u∉W := by
    intro huw
    have h := (L.outside_mem.mp huw).2.2 x (by simp)
    rw [(List.mem_filter.mp hu).2] at h
    contradiction
  have hNoW : ∀ Q : List (Fin 65),Q⊆W → Clique L Q → Q.length=8 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv))
  have hM6 := no_eight_clique_bounds_neigh_complement L hx hNo
  change M.edges2 W=98 at hWe
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,_,_,_,hcross,hCases⟩ :=
    dense15_two_templates M hnW hWL (trianglefree_complement_of_bound_two L h2)
      (complement_bound7_of_no8 L hNoW) (show 98≤M.edges2 W by omega)
  let E := lostEdges M A B z
  rcases hCases with ⟨hleft|hright,hEl⟩|⟨hdA,hdB,hEn⟩
  · exact no_singleton_core49 hs hb i hWS hNS hnW hWL hnN h8 hD h3 h2 hNoW
      hDeg hNlo hNhi hBudget hp hA hB hiA hiB hleft E hEl hcross
  · let E' := E.map Prod.swap
    have hE'l : E'.length≤1 := by simpa [E'] using hEl
    have hp' : z::(B++A)~W := (List.Perm.cons _ List.perm_append_comm).trans hp
    have hcross' (b : Fin 65) (hb' : b∈B) (a : Fin 65) (ha : a∈A) :
        M.adj b a=(!(M.adj z b && M.adj z a) && !E'.contains (b,a)) := by
      have hh : E'.contains (b,a)=E.contains (a,b) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem,List.contains_iff_mem]
        constructor
        · intro hu
          obtain ⟨u,hu,hh⟩ := List.mem_map.mp hu
          have hh' : u=(a,b) := by
            have hh' := congrArg Prod.swap hh
            simpa using hh'
          exact hh' ▸ hu
        · intro h
          exact List.mem_map.mpr ⟨(a,b),h,rfl⟩
      rw [M.symm b a,Bool.and_comm (M.adj z b) (M.adj z a),hh]
      exact hcross a ha b hb'
    exact no_singleton_core49 hs hb i hWS hNS hnW hWL hnN h8 hD h3 h2 hNoW
      hDeg hNlo hNhi hBudget hp' hB hA hiB hiA hright E' hE'l hcross'
  · have hc (a : Fin 65) (ha : a∈A) (b : Fin 65) (hb' : b∈B) :
        M.adj a b= !(M.adj z a && M.adj z b) := by
      have hh := hcross a ha b hb'
      change M.adj a b=(!(M.adj z a && M.adj z b) && !E.contains (a,b)) at hh
      change E=[] at hEn
      simpa [hEn] using hh
    exact no_two_two_core49 hs hb i hWS hNS hnW hWL hnN h8 hD h3 h2 hM6 hNoW
      hDeg hBudget hp hA hB hiA hiB hdA hdB hc

end Colour
#print axioms colour_floor3_24_sharp
#print axioms no_singleton_core49
#print axioms no_two_two_core49
#print axioms one_side_singleton_shell_caps
#print axioms deletion_nonedge_rows_at_least_nine
#print axioms deletion_core_cover_exchange
end EG617R8Terminal

