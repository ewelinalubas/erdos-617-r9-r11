import LeanR56ChildFloors

/-! R56's sharp degree-eleven center geometry. This is the saturation
argument of R1011FDComplete with external payment r, not r-1.
The latter remains appropriate for the order-43 child only. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617SmallShared hiding Tur
open EG617R12Parent EG617R15Sharp
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section FDShape
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

def r56_FDOneCore (L : Graph V) (r : Nat) (R C F : List V) (a b c d : V) : Prop :=
  [a,b,c,d].Nodup ∧ [a,b,c,d]⊆C ∧ L.adj a b=false ∧ L.adj c d=false ∧
  L.adj a c=false ∧ L.adj b d=false ∧ L.adj a d=true ∧ L.adj b c=true ∧
  L.cross [a,b] F=(r : Int) ∧ L.cross [c,d] F=(r : Int) ∧ L.cross [a,c] F=(r : Int) ∧ L.cross [b,d] F=(r : Int) ∧
  L.outside C [a,b]=[] ∧ L.outside C [c,d]=[] ∧ L.outside C [a,c]=[] ∧ L.outside C [b,d]=[] ∧
  (∀ x∈diff C [a,b,c,d],L.deg R x=r) ∧ Clique L (diff C [a,b,c,d])

theorem r56_fdonecore_exists (hr : 10≤r) {R C F : List V} (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=r+1)
    {q : Nat} (hFL : F.length=q+r)
    (hmin : ∀ x∈C,r≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q)
    (hEQ : L.edges2 R-L.edges2 F=(r : Int)*(r+1)+4*(r : Int)-8) :
    ∃ a b c d, r56_FDOneCore L r R C F a b c d := by
  have build {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
      (hab : L.adj a b=false) (hcd : L.adj c d=false)
      (hac : L.adj a c=false) (hbd : L.adj b d=false) : r56_FDOneCore L r R C F a b c d := by
    obtain ⟨hc,_,hF1,hF2,hC1,hC2,hWdeg,hW⟩ :=
      fd_two_pairs_saturated_general L hR hCF (by omega) hFL (by rw [hCL]; simpa using hmin) hN hU hab hcd hout (by
          have hf : ((r+1 : Nat) : Int)*(((r+1 : Nat) : Int)-1)=(r : Int)*(r+1) := by
            simp only [Int.natCast_succ]; grind
          simpa only [hCL,hf] using hEQ)
    have hP : [a,c,b,d]~[a,b,c,d] := (List.Perm.swap b c [d]).cons a
    obtain ⟨_,_,hF3,hF4,hC3,hC4,_⟩ :=
      fd_two_pairs_saturated_general L hR hCF (by omega) hFL (by rw [hCL]; simpa using hmin) (hP.nodup_iff.mpr hN)
        (fun _ hz=>hU (hP.subset hz)) hac hbd hout (by
          have hf : ((r+1 : Nat) : Int)*(((r+1 : Nat) : Int)-1)=(r : Int)*(r+1) := by
            simp only [Int.natCast_succ]; grind
          simpa only [hCL,hf] using hEQ)
    have hbc := fd13_matrix_other_edges L hac hbd hc
    have hh : C.length-1=r := by omega
    rw [hh] at hWdeg
    exact ⟨hN,hU,hab,hcd,hac,hbd,hbc.1,hbc.2,hF1,hF2,hF3,hF4,hC1,hC2,hC3,hC4,hWdeg,hW⟩
  have hh := fd_two_pairs_saturated_general L hR hCF (by omega) hFL (by rw [hCL]; simpa using hmin) hN hU hab hcd hout (by
          have hf : ((r+1 : Nat) : Int)*(((r+1 : Nat) : Int)-1)=(r : Int)*(r+1) := by
            simp only [Int.natCast_succ]; grind
          simpa only [hCL,hf] using hEQ)
  rcases hh.2.1 with h|h
  · exact ⟨a,b,c,d,build hN hU hab hcd h.1 h.2⟩
  · have hp : [a,b,d,c]~[a,b,c,d] := ((List.Perm.swap c d []).cons b).cons a
    exact ⟨a,b,d,c,build (hp.nodup_iff.mpr hN) (fun _ hx=>hU (hp.subset hx)) hab
      ((L.symm d c).trans hcd) h.1 h.2⟩

theorem r56_fdonecore_external_sums {R C F : List V} {a b c d : V}
    (h : r56_FDOneCore L r R C F a b c d) :
    L.deg F a=L.deg F d ∧ L.deg F b=L.deg F c ∧ L.deg F a+L.deg F b=(r : Int) := by
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := h
  simp only [L.cross_cons,L.cross_nil_left,Int.add_zero] at h1 h2 h3 h4
  omega

theorem r56_no_short_F_degree_general {R C F : List V} (hR : R.Nodup) (hp : C++F~R)
    {q : Nat} (hlen : F.length=q+r) {x y : V} (hx : x∈C) (hy : y∈C)
    (hhi : (L.outside R [x,y]).length≤q) :
    r≤L.deg F x+L.deg F y := by
  have hn := List.nodup_append.mp (hp.nodup_iff.mpr hR)
  have hdis : ∀ z∈F,z∉[x,y] := by
    intro z hz hmem
    rcases (show z=x ∨ z=y by simpa using hmem) with rfl|rfl
    · exact hn.2.2 z hx z hz rfl
    · exact hn.2.2 z hy z hz rfl
  have hFR : F⊆R := fun _ hz=>hp.subset (List.mem_append_right _ hz)
  have h := outside_charge_general L (U:=[]) (I:=[x,y]) (by simpa using hn.2.1)
    (by simpa using hFR) hdis hhi
  simp only [Graph.outside,List.filter_nil,List.length_nil,Int.natCast_zero,Int.add_zero,
    Graph.cross_cons,Graph.cross_nil_left] at h
  omega

end FDShape



section FDShapeMore
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem r56_fdonecore_swap {R C F : List V} {a b c d : V} (h : r56_FDOneCore L r R C F a b c d) :
    r56_FDOneCore L r R C F b a d c := by
  obtain ⟨hn,hs,hab,hcd,hac,hbd,had,hbc,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
  have hp : [b,a,d,c]~[a,b,c,d] := (List.Perm.swap a b []).append (List.Perm.swap c d [])
  have hW : diff C [b,a,d,c]=diff C [a,b,c,d] := by
    unfold diff
    apply List.filter_congr
    intro x _
    simp only [List.contains_eq_mem]
    simp only [hp.mem_iff]
  have hp1 : [b,a]~[a,b] := List.Perm.swap ..
  have hp2 : [d,c]~[c,d] := List.Perm.swap ..
  have ho1 : L.outside C [b,a]=L.outside C [a,b] := outside_pair_symm L C b a
  have ho2 : L.outside C [d,c]=L.outside C [c,d] := outside_pair_symm L C d c
  refine ⟨hp.nodup_iff.mpr hn,fun _ hz=>hs (hp.subset hz),(L.symm b a).trans hab,(L.symm d c).trans hcd,
    hbd,hac,hbc,had,?_,?_,h4,h3,ho1.trans h5,ho2.trans h6,h8,h7,?_,?_⟩
  · rw [L.cross_perm_left hp1,h1]
  · rw [L.cross_perm_left hp2,h2]
  · rw [hW]; exact h9
  · rw [hW]; exact h10

theorem r56_fdone_w_degree (hr : 10≤r) {R C F : List V} {a b c d : V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) (h : r56_FDOneCore L r R C F a b c d) :
    let U := [a,b,c,d]
    let W := diff C U
    ∀ x∈W, L.deg F x + L.deg U x =4 ∧ 2≤L.deg U x := by
  let U := [a,b,c,d]
  let W := diff C U
  obtain ⟨hU,hUC,_,_,_,_,_,_,_,_,_,_,h12,h34,_,_,hWd,hWc⟩:=h
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hWP : W++U~C := diff_perm hNC hU hUC
  have hWL := hWP.length_eq
  rw [List.length_append] at hWL
  change W.length+4=C.length at hWL
  have hW9 : W.length=r-3 := by omega
  change ∀ x∈W, L.deg F x + L.deg U x =4 ∧ 2≤L.deg U x
  intro x hx
  have hWx : L.deg W x=W.length-1 := clique_deg_eq L hWc hx
  have hCut := deg_cut_two L hCF x
  have hCW := deg_cut_two L hWP x
  have hR12 := hWd x hx
  have hxC : x∈C := (mem_diff.mp hx).1
  have hxU : x∉U := (mem_diff.mp hx).2
  have hv (p q : V) (hp : p∈U) (hq : q∈U) (he : L.outside C [p,q]=[]) :
      1≤L.deg [p,q] x := by
    by_cases h : L.deg [p,q] x=0
    · exfalso
      have hh : x∈L.outside C [p,q] := L.outside_mem.mpr ⟨hxC,
        (fun hx=>hxU ((show [p,q]⊆U by simp [hp,hq]) hx)),
        fun z hz=>(L.symm z x).trans (deg_zero L h hz)⟩
      rw [he] at hh
      exact List.not_mem_nil hh
    · omega
  have ha := hv a b (by simp [U]) (by simp [U]) h12
  have hb := hv c d (by simp [U]) (by simp [U]) h34
  have hD := L.deg_append [a,b] [c,d] x
  change L.deg U x=L.deg [a,b] x+L.deg [c,d] x at hD
  omega

theorem r56_fdone_w_gap (hr : 10≤r) {R C F : List V} {a b c d : V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) (h : r56_FDOneCore L r R C F a b c d) (hCE : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1)) :
    ∃ x∈diff C [a,b,c,d],∃ y∈[a,b,c,d],L.adj x y=false := by
  let U := [a,b,c,d]
  let W := diff C U
  have hUC : U⊆C := h.2.1
  have hUn : U.Nodup := h.1
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hWP : W++U~C := diff_perm hNC hUn hUC
  have hWL := hWP.length_eq
  rw [List.length_append] at hWL
  change W.length+4=C.length at hWL
  have hW9 : W.length=r-3 := by omega
  have hWcl : Clique L W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hWc⟩:=h
    exact hWc
  apply Classical.byContradiction
  intro hNo
  have hAll (x : V) (hx : x∈W) (y : V) (hy : y∈U) : L.adj x y=true := by
    cases he : L.adj x y
    · exact False.elim (hNo ⟨x,hx,y,hy,he⟩)
    · rfl
  have hDegree (x : V) (hx : x∈W) : 4≤L.deg U x := by
    have hs : U⊆U.filter (L.adj x) := fun y hy=>List.mem_filter.mpr ⟨hy,hAll x hx y hy⟩
    exact hUn.length_le_of_subset hs
  have hLow := L.cross_ge_of_deg W U 4 hDegree
  rw [hW9] at hLow
  have hw := clique_edge_formula L hWcl
  rw [hW9] at hw
  have hUE := L.cross_nonneg U U
  change 0≤L.edges2 U at hUE
  have he := edges2_partition L hWP
  have hc : ((r-3 : Nat) : Int)=(r : Int)-3 := by omega
  rw [hc] at hw hLow
  have halg : ((r : Int)-3)*((r : Int)-3-1)+8*((r : Int)-3) =
      (r : Int)*(r+1)-2*((r : Int)-1)+2*(r : Int)-14 := by grind
  omega

end FDShapeMore




section FDShapeExact
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem r56_fdone_core_min_external (_hr : 10≤r) {R C F : List V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) (hmin : ∀ x∈C,r≤L.deg R x)
    {x y z : V} (hx : x∈C) (hy : y∈C) (hz : z∈C)
    (hne : y≠z) (hxy : x≠y) (hxz : x≠z)
    (hf1 : L.adj x y=false) (hf2 : L.adj x z=false) : 2≤L.deg F x := by
  let O := L.outside C [x]
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hh := deg_cut_two L hCF x
  have hSub : [y,z]⊆O := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl
    · exact L.outside_mem.mpr ⟨hy,by simp [Ne.symm hxy],by simpa using hf1⟩
    · exact L.outside_mem.mpr ⟨hz,by simp [Ne.symm hxz],by simpa using hf2⟩
  have hnB : [y,z].Nodup := by simp [hne]
  have hLo := hnB.length_le_of_subset hSub
  have hLen := (L.closed_perm C x).length_eq
  simp only [List.length_append,L.closed_length hNC hx,hCL] at hLen
  change L.deg C x+1+O.length=r+1 at hLen
  change 2≤O.length at hLo
  have hlo := hmin x hx
  omega

theorem r56_fdone_shape_oriented_core (hr : 10≤r) {R C F : List V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) {q : Nat} (hFL : F.length=q+r) (hCE : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1))
    {a b c d : V} (h : r56_FDOneCore L r R C F a b c d)
    (hOrder : L.deg F b≤L.deg F a) (hmin : ∀ x∈C,r≤L.deg R x)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.deg F a=r-2 ∧ L.deg F d=r-2 ∧ L.deg F b=2 ∧ L.deg F c=2 ∧
    ∀ x∈diff C [a,b,c,d], L.adj x b=true ∧ L.adj x c=true ∧
      ((L.adj x a=true ∧ L.adj x d=true ∧ L.deg F x=0) ∨
       (L.adj x a=false ∧ L.adj x d=false ∧ L.deg F x=2)) := by
  let U := [a,b,c,d]
  let W := diff C U
  have hSum := r56_fdonecore_external_sums L h
  have hWdeg (x : V) (hx : x∈W) := r56_fdone_w_degree L hr hCF hn hCL h x hx
  obtain ⟨z,hz,w,hw,hzw⟩:=r56_fdone_w_gap L hr hCF hn hCL h hCE
  obtain ⟨hnU,hUC,hab,hcd,hac,hbd,had,hbc,_,_,_,_,_,_,_,_,hWr,hWc⟩:=h
  have hDistinct := hnU
  simp at hDistinct
  have haC : a∈C := hUC (by simp)
  have hbC : b∈C := hUC (by simp)
  have hcC : c∈C := hUC (by simp)
  have hdC : d∈C := hUC (by simp)
  have hWC : W⊆C := diff_sub
  have gw (x : V) (hx : x∈W) (y : V) (hy : y∈U) (he : L.adj x y=false) :
      r≤L.deg F x+L.deg F y := by
    have hne : x≠y := fun e=>(mem_diff.mp hx).2 (e ▸ hy)
    exact r56_no_short_F_degree_general L hn hCF hFL (hWC hx) (hUC hy) (hout x (hWC hx) y (hUC hy) hne he)
  have hzwDeg := gw z hz w hw hzw
  have hzDeg := hWdeg z hz
  change L.deg F z+L.deg U z=4 ∧ 2≤L.deg U z at hzDeg
  have wHi : r-2≤L.deg F w := by omega
  have hdb : 2≤L.deg F b := r56_fdone_core_min_external L hr hCF hn hCL hmin hbC haC hdC
    (by grind) (by grind) (by grind) ((L.symm b a).trans hab) hbd
  have ha9 : L.deg F a=r-2 := by
    have wMem : w=a ∨ w=b ∨ w=c ∨ w=d := by simpa [U] using hw
    rcases wMem with rfl|rfl|rfl|rfl <;> omega
  have hd9 : L.deg F d=r-2 := by omega
  have hb2 : L.deg F b=2 := by omega
  have hc2 : L.deg F c=2 := by omega
  refine ⟨ha9,hd9,hb2,hc2,?_⟩
  intro x hx
  have hh := hWdeg x hx
  change L.deg F x+L.deg U x=4 ∧ 2≤L.deg U x at hh
  have xb : L.adj x b=true := by
    cases he : L.adj x b
    · have hq := gw x hx b (by simp [U]) he
      omega
    · rfl
  have xc : L.adj x c=true := by
    cases he : L.adj x c
    · have hq := gw x hx c (by simp [U]) he
      omega
    · rfl
  refine ⟨xb,xc,?_⟩
  cases hxa : L.adj x a <;> cases hxd : L.adj x d
  · have hdu : L.deg U x=2 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    exact Or.inr ⟨rfl,rfl,by omega⟩
  · have hdu : L.deg U x=3 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    have hq := gw x hx a (by simp [U]) hxa
    omega
  · have hdu : L.deg U x=3 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    have hq := gw x hx d (by simp [U]) hxd
    omega
  · have hdu : L.deg U x=4 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    exact Or.inl ⟨rfl,rfl,by omega⟩

end FDShapeExact


section FDShapeClosure
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

def r56_FDOneShape (L : Graph V) (r : Nat) (R C F X B P : List V) : Prop :=
  X++B~C ∧ X.length=2 ∧ B.length=r-1 ∧ Clique L X ∧ Clique L B ∧
  P⊆B ∧ P.Nodup ∧ 5≤P.length ∧
  (∀ x∈X,∀ y∈B,L.adj x y=false ↔ y∈P) ∧
  (∀ x∈X,L.deg F x=r-2 ∧ L.deg R x=2*r-2-P.length) ∧
  (∀ y∈B,L.deg R y=r ∧ L.deg F y=if y∈P then 2 else 0)

theorem r56_fdone_shape_oriented (hr : 10≤r) {R C F : List V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) {q : Nat} (hFL : F.length=q+r) (hCE : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1))
    {a b c d : V} (h : r56_FDOneCore L r R C F a b c d)
    (hOrder : L.deg F b≤L.deg F a) (hmin : ∀ x∈C,r≤L.deg R x)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    ∃ X B P, r56_FDOneShape L r R C F X B P := by
  let U := [a,b,c,d]
  let W := diff C U
  let X := [a,d]
  let Y := [b,c]
  let B := Y++W
  let P := B.filter fun y=> !L.adj a y
  have ⟨haF,hdF,hbF,hcF,hProfile⟩:=r56_fdone_shape_oriented_core L hr hCF hn hCL hFL hCE h hOrder hmin hout
  obtain ⟨hnU,hUC,hab,hcd,hac,hbd,had,hbc,_,_,_,_,_,_,_,_,hWr,hWc⟩:=h
  have hDist := hnU
  simp at hDist
  have hab' : b≠a := by grind
  have had' : a≠d := by grind
  have had' : a≠d := by grind
  have hbc' : b≠c := by grind
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hCW : W++U~C := diff_perm hNC hnU hUC
  have hWU : U~X++Y := by
    refine (List.perm_ext_iff_of_nodup hnU ?_).mpr (fun x=>by simp [X,Y]; grind)
    simp [X,Y]; grind
  have hXB : X++B~C := by
    change X++(Y++W)~C
    rw [←List.append_assoc]
    exact (hWU.symm.append_right W).trans (List.perm_append_comm.trans hCW)
  have hBlen := hXB.length_eq
  rw [List.length_append] at hBlen
  change 2+B.length=C.length at hBlen
  have hB11 : B.length=r-1 := by omega
  have hXnB := List.nodup_append.mp (hXB.nodup_iff.mpr hNC)
  have hPsub : P⊆B := (List.filter_sublist ..).subset
  have hPn : P.Nodup := (List.filter_sublist ..).nodup hXnB.2.1
  have hXcl : Clique L X := by
    refine ⟨hXnB.1,?_⟩
    intro x hx y hy hne
    simp [X] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact False.elim (hne rfl)
    · exact had
    · exact (L.symm _ _).trans had
    · exact False.elim (hne rfl)
  have hBcl : Clique L B := by
    refine ⟨hXnB.2.1,?_⟩
    intro x hx y hy hne
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · simp [Y] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact False.elim (hne rfl)
      · exact hbc
      · exact (L.symm _ _).trans hbc
      · exact False.elim (hne rfl)
    · simp [Y] at hx
      rcases hx with rfl|rfl
      · exact (L.symm _ _).trans (hProfile _ hy).1
      · exact (L.symm _ _).trans (hProfile _ hy).2.1
    · simp [Y] at hy
      rcases hy with rfl|rfl
      · exact (hProfile _ hx).1
      · exact (hProfile _ hx).2.1
    · exact hWc.2 x hx y hy hne
  have hLink (x : V) (hx : x∈X) (y : V) (hy : y∈B) : L.adj x y=false ↔ y∈P := by
    have he (y : V) (hy : y∈B) : L.adj a y=L.adj d y := by
      rcases List.mem_append.mp hy with hy|hy
      · simp [Y] at hy
        rcases hy with rfl|rfl
        · exact hab.trans ((L.symm _ _).trans hbd).symm
        · exact hac.trans ((L.symm _ _).trans hcd).symm
      · rcases (hProfile _ hy).2.2 with ⟨hA,hD,_⟩|⟨hA,hD,_⟩
        · exact ((L.symm _ _).trans hA).trans ((L.symm _ _).trans hD).symm
        · exact ((L.symm _ _).trans hA).trans ((L.symm _ _).trans hD).symm
    have hP : y∈P ↔ L.adj a y=false := by simp [P,hy]
    simp [X] at hx
    rcases hx with rfl|rfl
    · exact hP.symm
    · rw [←he y hy]
      exact hP.symm
  have hDegXB (x : V) (hx : x∈X) : L.deg B x+P.length=B.length := by
    have eq : B.filter (fun y=> !L.adj x y)=P := by
      apply List.filter_congr
      intro y hy
      have ha := hLink x hx y hy
      have ha' := hLink a (by simp [X]) y hy
      cases h1 : L.adj x y <;> cases h2 : L.adj a y <;> simp_all [P]
    have hpar := (List.filter_append_perm (L.adj x) B).length_eq
    rw [List.length_append,eq] at hpar
    exact hpar
  have hXdeg (x : V) (hx : x∈X) : L.deg F x=r-2 ∧ L.deg R x=2*r-2-P.length := by
    have hXF : L.deg F x=r-2 := by
      simp [X] at hx
      rcases hx with rfl|rfl
      · exact haF
      · exact hdF
    have h1 := deg_cut_two L hXB x
    have h2 := deg_cut_two L hCF x
    have h3 := clique_deg_eq L hXcl hx
    change L.deg X x=1 at h3
    have h4 := hDegXB x hx
    exact ⟨hXF,by omega⟩
  have hBdeg (y : V) (hy : y∈B) : L.deg R y=r ∧ L.deg F y=if y∈P then 2 else 0 := by
    have hF : L.deg F y=if y∈P then 2 else 0 := by
      rcases List.mem_append.mp hy with hy'|hy'
      · simp [Y] at hy'
        rcases hy' with rfl|rfl
        · have hbP := (hLink a (by simp [X]) y hy).mp hab
          simp [hbP,hbF]
        · have hcP := (hLink a (by simp [X]) y hy).mp hac
          simp [hcP,hcF]
      · rcases (hProfile _ hy').2.2 with ⟨hA,_,hF⟩|⟨hA,_,hF⟩
        · have hnP : y∉P := fun hP=>by rw [←hLink a (by simp [X]) y hy,L.symm] at hP; rw [hA] at hP; contradiction
          simp [hnP,hF]
        · have hP := (hLink a (by simp [X]) y hy).mp ((L.symm _ _).trans hA)
          simp [hP,hF]
    have hX : L.deg X y=if y∈P then 0 else 2 := by
      have ha := hLink a (by simp [X]) y hy
      have hd := hLink d (by simp [X]) y hy
      by_cases hp : y∈P
      · have haa := (L.symm y a).trans (ha.mpr hp)
        have hdd := (L.symm y d).trans (hd.mpr hp)
        simp [Graph.deg,X,hp,haa,hdd]
      · have haa : L.adj y a=true := by
          cases he : L.adj y a
          · exact False.elim (hp (ha.mp ((L.symm _ _).trans he)))
          · rfl
        have hdd : L.adj y d=true := by
          cases he : L.adj y d
          · exact False.elim (hp (hd.mp ((L.symm _ _).trans he)))
          · rfl
        simp [Graph.deg,X,hp,haa,hdd]
    have h1 := deg_cut_two L hXB y
    have h2 := deg_cut_two L hCF y
    have h3 := clique_deg_eq L hBcl hy
    rw [hB11] at h3
    refine ⟨?_,hF⟩
    by_cases hp : y∈P <;> simp [hp] at hF hX <;> omega
  have hP6 : 5≤P.length := by
    have he := edges2_partition L hXB
    have hXeq := clique_edge_formula L hXcl
    have hBeq := clique_edge_formula L hBcl
    change L.edges2 X=2*1 at hXeq
    rw [hB11] at hBeq
    have hXa := hDegXB a (by simp [X])
    have hXd := hDegXB d (by simp [X])
    have hCr : L.cross X B=(L.deg B a : Int)+L.deg B d := by simp [X,L.cross_cons,L.cross_nil_left]
    rw [hB11] at hXa hXd
    have hbI : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
    rw [hbI] at hBeq
    have halg : ((r : Int)-1)*((r : Int)-1-1)+2+4*((r : Int)-1)=(r : Int)*(r+1) := by grind
    omega
  exact ⟨X,B,P,hXB,rfl,hB11,hXcl,hBcl,hPsub,hPn,hP6,hLink,hXdeg,hBdeg⟩

end FDShapeClosure




end EG617R11
#print axioms EG617R11.r56_fdonecore_exists
#print axioms EG617R11.r56_fdone_shape_oriented

