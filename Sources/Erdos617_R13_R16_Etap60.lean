import Erdos617_R13_R16_Etap59
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617Critical
open EG617R12Local EG617Higher
set_option maxHeartbeats 0

section Shape
variable {V : Type} [DecidableEq V] (L : Graph V)

/-- The local conclusion (26), formulated using the original graph and its
closed neighbourhood. The attachment cap is the number of neighbours, not
the number of gaps. -/
structure CentreShape (L : Graph V) (R : List V) (v : V) (B X : List V) : Prop where
  split : B++X~L.closed R v
  baseClique : Clique L B
  highClique : Clique L X
  baseSize : B.length=11
  highSize : X.length=3
  centreInBase : v∈B
  baseDegree : ∀ b∈B,L.deg R b=13
  uniform : ∀ b∈B,(∀ x∈X,L.adj x b=true) ∨ (∀ x∈X,L.adj x b=false)
  maxAttachment : ∀ x∈X,L.deg B x≤3
  highExternalDegree : ∀ x∈X,L.deg (L.outside R [v]) x=10
  outsideSeparation : ∀ x∈X,∀ z∈L.outside R [v],L.adj x z=true →
    ∀ b∈B,L.adj b z=false

omit [DecidableEq V] in
theorem clique_append_full {A B : List V} (ha : Clique L A) (hb : Clique L B)
    (hn : (A++B).Nodup) (hc : ∀ x∈A,∀ y∈B,L.adj x y=true) :
    Clique L (A++B) := by
  refine ⟨hn,?_⟩
  intro x hx y hy hne
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
  · exact ha.2 x hx y hy hne
  · exact hc x hx y hy
  · exact (L.symm _ _).trans (hc y hy x hx)
  · exact hb.2 x hx y hy hne

theorem build_centre_shape {R U W P Q : List V} {v : V} (hn : R.Nodup) (hv : v∈R)
    (hCL : (L.closed R v).length=14) (hFL : (L.outside R [v]).length=35)
    (hWU : W++U~L.closed R v) (hPQ : P++Q~U)
    (hPL : P.length=3) (hQL : Q.length=3)
    (hW : Clique L W) (hP : Clique L P) (hQ : Clique L Q)
    (hAnt : ∀ p∈P,∀ q∈Q,L.adj p q=false)
    (hmin : ∀ x∈L.closed R v,13≤L.deg R x) (hWdeg : ∀ x∈W,L.deg R x=13)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3)
    (hPdeg : ∀ p∈P,L.deg (L.outside R [v]) p=10)
    (hQdeg : ∀ q∈Q,L.deg (L.outside R [v]) q=3)
    (hout : ∀ x∈L.closed R v,∀ y∈L.closed R v,x≠y →
      L.adj x y=false → (L.outside R [x,y]).length≤22)
    (hcap : L.edges2 (L.closed R v)≤138) :
    CentreShape L R v (W++Q) P := by
  let C := L.closed R v
  let F := L.outside R [v]
  let B := W++Q
  let X := P
  have hCF : C++F~R := L.closed_perm R v
  have hCN := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hFn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).2.1
  have hdis := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).2.2
  have hFS : F⊆R := fun _ hz => hCF.subset (List.mem_append_right _ hz)
  have hsplit : B++X~C := by
    change (W++Q)++P~C
    rw [List.append_assoc]
    exact ((List.perm_append_comm.trans hPQ : Q++P~U).append_left W).trans hWU
  have hnBX := List.nodup_append.mp (hsplit.nodup_iff.mpr hCN)
  have hBC : B⊆C := fun _ hb => hsplit.subset (List.mem_append_left _ hb)
  have hXC : X⊆C := fun _ hx => hsplit.subset (List.mem_append_right _ hx)
  have hUL : U.length=6 := by have hh := hPQ.length_eq; simp [hPL,hQL] at hh; omega
  have hWL : W.length=8 := by have hh := hWU.length_eq; simp [hCL,hUL] at hh; omega
  have hBL : B.length=11 := by simp [B,hWL,hQL]
  have hQU : Q⊆U := fun _ hq => hPQ.subset (List.mem_append_right _ hq)
  have ⟨hQreg,hQW⟩ := low_shore_complete_to_W L hn hCF hWU hUL hWL hmin hQU hUdeg hQdeg
  have hBU : Clique L B := clique_append_full L hW hQ hnBX.1
    (fun w hw q hq => (L.symm _ _).trans (hQW q hq w hw))
  have hreg : ∀ x∈B,L.deg R x=13 := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hWdeg x hx
    · exact hQreg x hx
  have huni : ∀ b∈B,(∀ x∈X,L.adj x b=true) ∨ (∀ x∈X,L.adj x b=false) := by
    intro b hb
    rcases List.mem_append.mp hb with hw|hq
    · exact W_high_contacts_uniform L hn hCF hFL hWU hPQ hQL hWL hW hWdeg hPdeg hQW hout b hw
    · exact Or.inr (fun x hx=>hAnt x hx b hq)
  have hsame (x y : V) (hx : x∈X) (hy : y∈X) : L.deg B x=L.deg B y := by
    unfold Graph.deg
    congr 1
    apply List.filter_congr
    intro b hb
    rcases huni b hb with h|h
    · rw [h x hx,h y hy]
    · rw [h x hx,h y hy]
  have hEdges := edges2_partition L hsplit
  rw [EG617Critical.clique_edges2 L hBU,EG617Critical.clique_edges2 L hP,hBL,hPL] at hEdges
  have hAtt : ∀ x∈X,L.deg B x≤3 := by
    intro x hx
    have hh := L.cross_ge_of_deg X B (L.deg B x) (fun y hy => Nat.le_of_eq (hsame x y hx hy))
    rw [L.cross_sym X B] at hh
    rw [show X.length=3 from hPL] at hh
    change L.edges2 C≤138 at hcap
    omega
  have hvC : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  have center_adj (b : V) (hb : b∈C) (hbn : b≠v) : L.adj v b=true := by
    simpa [hbn] using (List.mem_filter.mp hb).2
  have hvB : v∈B := by
    rcases List.mem_append.mp (hsplit.symm.subset hvC) with h|h
    · exact h
    · exfalso
      have hvNB : v∉B := fun hz => hnBX.2.2 v hz v h rfl
      have he : B.filter (L.adj v)=B := by
        apply List.filter_eq_self.mpr
        intro b hb
        exact center_adj b (hBC hb) (fun he => hvNB (he ▸ hb))
      have hlast := hAtt v h
      change (B.filter (L.adj v)).length≤3 at hlast
      rw [he,hBL] at hlast
      omega
  refine ⟨hsplit,hBU,hP,hBL,hPL,hvB,hreg,huni,hAtt,hPdeg,?_⟩
  intro x hx z hz hxz b hb
  by_cases hab : L.adj x b=false
  · have hno : ∀ a∈X,L.adj a b=false := by
      rcases huni b hb with h|h
      · exact Bool.noConfusion (hab.symm.trans (h x hx))
      · exact h
    have hX0 : L.deg X b=0 := by
      unfold Graph.deg
      have hh : X.filter (L.adj b)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        rw [L.symm b a,hno a ha]
        decide
      rw [hh]
      rfl
    have hne : x≠b := fun he => hnBX.2.2 b hb x hx he.symm
    have h13 := degree_above_pair L hn hCF hFL (hXC hx) (hBC hb) (hout _ (hXC hx) _ (hBC hb) hne hab)
    have hbd : L.deg F b=3 := by
      have hh := deg_cut_two L hCF b
      have hh' := deg_cut_two L hsplit b
      have hc := clique_deg_eq L hBU hb
      have h13' := hreg b hb
      have h10 := hPdeg x hx
      omega
    have hsum : L.cross [x,b] F=13 := by
      rw [L.cross_cons,L.cross_cons,L.cross_nil_left,hbd]
      have h10 : L.deg F x=10 := hPdeg x hx
      rw [h10]
      decide
    exact tight_pair_no_shared L hFn hFS hFL hne
      (fun hf=>hdis x (hXC hx) x hf rfl) (fun hf=>hdis b (hBC hb) b hf rfl)
      (hout _ (hXC hx) _ (hBC hb) hne hab) hsum z hz hxz
  · have hAll : ∀ a∈X,L.adj a b=true := by
      rcases huni b hb with h|h
      · exact h
      · exact False.elim (hab (h x hx))
    have hbx : X.filter (L.adj b)=X := by
      apply List.filter_eq_self.mpr
      exact fun a ha => (L.symm _ _).trans (hAll a ha)
    have hbd : L.deg X b=3 := by
      change (X.filter (L.adj b)).length=3
      rw [hbx,hPL]
    have hb0 : L.deg F b=0 := by
      have hh := deg_cut_two L hCF b
      have hh' := deg_cut_two L hsplit b
      have hc := clique_deg_eq L hBU hb
      have h13 := hreg b hb
      omega
    exact deg_zero_adj L hb0 hz

end Shape
#print axioms build_centre_shape

section R49Case
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r49_shape_at_each_centre {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hR : R.length=49) (hBnd : (colorGraph c hs i).Bound R 4)
    (hK : NoRed12 G R) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=13)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) :
    ∃ B X : List (Fin 145), CentreShape G R v B X := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hnC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hCL : C.length=14 := by
    change (L.closed R v).length=14
    rw [L.closed_length hn hv]
    exact congrArg (·+1) hvdeg
  have hFL : F.length=35 := by
    have hh := hCF.length_eq
    simp [hCL,hR] at hh
    omega
  have hCR : C⊆R := fun _ hz => hCF.subset (List.mem_append_left _ hz)
  obtain ⟨_,hmin,_,hout⟩ := r49_reduce_centres hs hb i hn hR hBnd hK
  have hhMin (x : Fin 145) (hx : x∈C) : 13≤L.deg R x:=hmin x (hCR hx)
  have hhOut (x : Fin 145) (hx : x∈C) (y : Fin 145) (hy : y∈C) :
      x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22 := hout x (hCR hx) y (hCR hy)
  obtain ⟨hRE,hFE,_⟩ := r49_all_centres_saturate hs hb i hn hR hBnd hK hv hvdeg g35
  have hEQ : L.edges2 R-L.edges2 F=242 := by
    change L.edges2 R=680 at hRE
    change L.edges2 F=438 at hFE
    omega
  obtain ⟨a,b,d,e,f,g,hN,hU,h1,h2,h3⟩ := r49_centre_matching hs hb i hn hK hv hvdeg
  let U := [a,b,d,e,f,g]
  let W := diff C U
  have hWU : W++U~C := diff_perm hnC hN hU
  have hCap := color_tur_cap_general hs hb i hnC 1
  rw [hCL] at hCap
  change L.edges2 C≤138 at hCap
  obtain ⟨hUdeg,hW,hWdeg,hCross,P,Q,hPQ,hPL,hQL,hP,hQ,hAnt⟩ :=
    saturated_six_bipartite L hn hCF hCL hFL hhMin hN hU
      (opp_split L h1).2 (opp_split L h2).2 (opp_split L h3).2 hhOut hEQ
  have hnPQ := List.nodup_append.mp (hPQ.nodup_iff.mpr hN)
  have hPQcut (p : Fin 145) (hp : p∈P) (q : Fin 145) (hq : q∈Q) :
      L.cross [p,q] F=13 ∧ (L.outside C [p,q]).length=0 :=
    hCross p (hPQ.subset (List.mem_append_left _ hp)) q (hPQ.subset (List.mem_append_right _ hq))
      (hnPQ.2.2 _ hp _ hq) (hAnt p hp q hq)
  rcases six_high_low L hn hCF hFL hCL hWU hPQ hPL hQL hW hhMin hWdeg hUdeg hPQcut hhOut hCap
      with ⟨hPh,hQl,_⟩|⟨hQh,hPl,_⟩
  · exact ⟨W++Q,P,build_centre_shape L hn hv hCL hFL hWU hPQ hPL hQL hW hP hQ hAnt
      hhMin hWdeg hUdeg hPh hQl hhOut hCap⟩
  · have hQP : Q++P~U := List.perm_append_comm.trans hPQ
    exact ⟨W++P,Q,build_centre_shape L hn hv hCL hFL hWU hQP hQL hPL hW hQ hP
      (fun q hq p hp => (L.symm _ _).trans (hAnt p hp q hq)) hhMin hWdeg hUdeg hQh hPl hhOut hCap⟩

end R49Case
#print axioms r49_shape_at_each_centre


section FixedBase
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem clique_subset_closed {R B : List V} (hB : Clique L B) (hBR : B⊆R) {v : V} (hv : v∈B) :
    B⊆L.closed R v := by
  intro x hx
  refine List.mem_filter.mpr ⟨hBR hx,?_⟩
  by_cases he : x=v
  · simp [he]
  · have hh := hB.2 v hv x hx (Ne.symm he)
    simp [hh]

theorem fixed_base {R B B' X' : List V} {v : V}
    (hB : Clique L B) (hBL : B.length=11) (hBR : B⊆R) (hv : v∈B)
    (hS : CentreShape L R v B' X') :
    B~B' := by
  have hBC := clique_subset_closed L hB hBR hv
  have no (x : V) (hx : x∈B) : x∉X' := by
    intro hx'
    have hdeg := deg_mono L (x:=x) hB.1 hBC
    rw [clique_deg_eq L hB hx,hBL] at hdeg
    have hc := deg_cut_two L hS.split x
    have hd := hS.maxAttachment x hx'
    have hhigh := L.deg_lt_size hx'
    rw [hS.highSize] at hhigh
    omega
  have hBB : B⊆B' := fun x hx => (List.mem_append.mp (hS.split.symm.subset (hBC hx))).resolve_right (no x hx)
  apply (List.perm_ext_iff_of_nodup hB.1 hS.baseClique.1).mpr
  intro x
  constructor
  · exact fun hz => hBB hz
  · intro hx
    by_cases h : x∈B
    · exact h
    · have hsub : x::B⊆B' := fun y hy => (List.mem_cons.mp hy).elim (fun he => he.symm ▸ hx) (fun hz => hBB hz)
      have hlen := (List.nodup_cons.mpr ⟨h,hB.1⟩).length_le_of_subset hsub
      simp only [List.length_cons,hBL,hS.baseSize] at hlen
      omega

def tailAt (L : Graph V) (R B : List V) (b : V) : List V := diff (L.closed R b) B

theorem canonical_base_shape {R B B' X' : List V} {v : V} (hn : R.Nodup)
    (hB : Clique L B) (hBL : B.length=11) (hBR : B⊆R) (hv : v∈B)
    (hS : CentreShape L R v B' X') : CentreShape L R v B (tailAt L R B v) := by
  let C := L.closed R v
  let X := tailAt L R B v
  have hBC := clique_subset_closed L hB hBR hv
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hp := fixed_base L hB hBL hBR hv hS
  have hsplit : B++X~C := (List.perm_append_comm : B++X~X++B).trans (diff_perm hCN hB.1 hBC)
  have hNX : X.Nodup := diff_nodup hCN
  have hXp : X~X' :=
    (List.perm_append_left_iff B').mp ((hp.append_right X).symm.trans (hsplit.trans hS.split.symm))
  have hCliqueX : Clique L X :=
    ⟨hNX,fun a ha b hb hne => hS.highClique.2 a (hXp.subset ha) b (hXp.subset hb) hne⟩
  refine ⟨hsplit,hB,hCliqueX,hBL,hXp.length_eq.trans hS.highSize,hv,
    fun z hz => hS.baseDegree _ (hp.subset hz),?_,?_,?_,?_⟩
  · intro b hb
    rcases hS.uniform _ (hp.subset hb) with h|h
    · exact Or.inl (fun x hx=>h x (hXp.subset hx))
    · exact Or.inr (fun x hx=>h x (hXp.subset hx))
  · intro x hx
    have hh := hS.maxAttachment x (hXp.subset hx)
    have hdeg := (hp.filter (L.adj x)).length_eq
    change L.deg B x=L.deg B' x at hdeg
    omega
  · exact fun x hx => hS.highExternalDegree x (hXp.subset hx)
  · exact fun x hx z hz he b hb=>hS.outsideSeparation x (hXp.subset hx) z hz he b (hp.subset hb)

end FixedBase
#print axioms canonical_base_shape


section Tails
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem mem_tailAt {R B : List V} {b x : V} (hb : b∈B) :
    x∈tailAt L R B b ↔ x∈R ∧ x∉B ∧ L.adj b x=true := by
  constructor
  · intro hx
    obtain ⟨hc,hnx⟩ := mem_diff.mp hx
    obtain ⟨hR,he⟩ := List.mem_filter.mp hc
    exact ⟨hR,hnx,by simpa [show x≠b from fun h => hnx (h.symm ▸ hb)] using he⟩
  · rintro ⟨hR,hB,he⟩
    exact mem_diff.mpr ⟨List.mem_filter.mpr ⟨hR,by simp [he]⟩,hB⟩

theorem tailAt_subset_of_meet {R B : List V} {b d : V} (hb : b∈B) (hd : d∈B)
    (hS : CentreShape L R b B (tailAt L R B b))
    {x : V} (hxb : x∈tailAt L R B b) (hxd : x∈tailAt L R B d) :
    tailAt L R B b⊆tailAt L R B d := by
  have he := (mem_tailAt L hd).mp hxd
  have hall : ∀ y∈tailAt L R B b,L.adj y d=true := by
    rcases hS.uniform d hd with hh|hh
    · exact hh
    · exact Bool.noConfusion ((hh x hxb).symm.trans ((L.symm _ _).trans he.2.2))
  intro y hy
  have hy' := (mem_tailAt L hb).mp hy
  exact (mem_tailAt L hd).mpr ⟨hy'.1,hy'.2.1,(L.symm _ _).trans (hall y hy)⟩

theorem tailAt_eq_of_membership {R B : List V} {b d : V}
    (h : ∀ x, x∈tailAt L R B b ↔ x∈tailAt L R B d) :
    tailAt L R B b=tailAt L R B d := by
  simp only [tailAt,diff,Graph.closed,List.filter_filter]
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  have hh := h x
  simp only [tailAt,diff,Graph.closed,List.filter_filter,List.mem_filter,hx,true_and] at hh
  exact hh

theorem tailAt_eq_of_meet {R B : List V} {b d : V} (hb : b∈B) (hd : d∈B)
    (hS : CentreShape L R b B (tailAt L R B b))
    (hT : CentreShape L R d B (tailAt L R B d))
    {x : V} (hx : x∈tailAt L R B b) (hy : x∈tailAt L R B d) :
    tailAt L R B b=tailAt L R B d := by
  have h1 := tailAt_subset_of_meet L hb hd hS hx hy
  have h2 := tailAt_subset_of_meet L hd hb hT hy hx
  exact tailAt_eq_of_membership L (fun _ => ⟨fun h=>h1 h,fun h=>h2 h⟩)

theorem distinct_tails_anticomplete {R B : List V} {b d : V}
    (hb : b∈B) (hd : d∈B)
    (hS : CentreShape L R b B (tailAt L R B b))
    (hT : CentreShape L R d B (tailAt L R B d))
    (hne : tailAt L R B b≠tailAt L R B d) :
    (∀ x∈tailAt L R B b,x∉tailAt L R B d) ∧
      ∀ x∈tailAt L R B b,∀ y∈tailAt L R B d,L.adj x y=false := by
  have hdis : ∀ x∈tailAt L R B b,x∉tailAt L R B d :=
    fun x hx hy => hne (tailAt_eq_of_meet L hb hd hS hT hx hy)
  refine ⟨hdis,?_⟩
  intro x hx y hy
  obtain ⟨hyR,hynB,hdAdj⟩ := (mem_tailAt L hd).mp hy
  have heny : y≠b := fun he => hynB (he.symm ▸ hb)
  have he : L.adj b y=false := by
    cases he : L.adj b y
    · rfl
    · exact False.elim (hdis y ((mem_tailAt L hb).mpr ⟨hyR,hynB,he⟩) hy)
  have hyout : y∈L.outside R [b] := by
    exact L.outside_mem.mpr ⟨hyR,by simpa using heny,by simpa using he⟩
  cases hxy : L.adj x y
  · rfl
  · exact Bool.noConfusion (hdAdj.symm.trans (hS.outsideSeparation x hx y hyout hxy d hd))

end Tails
#print axioms distinct_tails_anticomplete


section Counting
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem bounded_fibres {A J : Type} [DecidableEq J] (f : A → J)
    (xs : List A) (keys : List J) (b : Nat)
    (hCover : ∀ x∈xs,f x∈keys)
    (hFibre : ∀ j∈keys,(xs.filter (fun x=>decide (f x=j))).length≤b) :
    xs.length≤b*keys.length := by
  induction keys generalizing xs with
  | nil =>
    have h : xs=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => List.not_mem_nil (hCover x hx))
    simp [h]
  | cons j keys ih =>
    let p : A → Bool := fun x => decide (f x=j)
    let rest := xs.filter (fun x => !p x)
    have hRest : ∀ x∈rest,f x∈keys := by
      intro x hx
      obtain ⟨hxS,hneq⟩ := List.mem_filter.mp hx
      have hh := List.mem_cons.mp (hCover x hxS)
      rcases hh with hh|hh
      · simp [p,hh] at hneq
      · exact hh
    have hRestB : ∀ k∈keys,(rest.filter (fun x=>decide (f x=k))).length≤b := by
      intro k hk
      have hm := (((List.filter_sublist ..) : rest<+xs).filter
        (fun x=>decide (f x=k))).length_le
      exact Nat.le_trans hm (hFibre k (by simp [hk]))
    have hsz := (List.filter_append_perm p xs).length_eq
    simp only [List.length_append] at hsz
    change (xs.filter p).length+rest.length=xs.length at hsz
    have hj : (xs.filter p).length≤b := hFibre j (by simp)
    have hz := ih rest hRest hRestB
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

omit [DecidableEq V] in
theorem independent_transversal (Ts : List (List V)) (good : V → Prop)
    (hn : Ts.Nodup) (hPick : ∀ T∈Ts,∃ x∈T,good x)
    (hBetween : ∀ A∈Ts,∀ B∈Ts,A≠B → ∀ x∈A,∀ y∈B,x≠y ∧ L.adj x y=false) :
    ∃ I : List V, I.length=Ts.length ∧ L.Ind I ∧ ∀ x∈I,∃ T∈Ts,x∈T ∧ good x := by
  induction Ts with
  | nil => exact ⟨[],rfl,L.ind_nil,by simp⟩
  | cons A Ts ih =>
    obtain ⟨hA,hT⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,hgood⟩ := hPick A (by simp)
    obtain ⟨I,hIL,hI,hProof⟩ := ih hT (fun T hT => hPick T (by simp [hT]))
      (fun A hA B hB => hBetween A (by simp [hA]) B (by simp [hB]))
    have hRel (x : V) (hx : x∈I) : a≠x ∧ L.adj a x=false := by
      obtain ⟨T,hT,hxT,_⟩ := hProof x hx
      exact hBetween A (by simp) T (by simp [hT]) (fun he=>hA (he.symm ▸ hT)) a ha x hxT
    have hInd := L.ind_cons hI (fun haI => (hRel a haI).1 rfl) (fun x hx => (hRel x hx).2)
    refine ⟨a::I,by simp [hIL],hInd,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨A,by simp,ha,hgood⟩
    · obtain ⟨T,hT,hxT,hg⟩ := hProof x hx
      exact ⟨T,by simp [hT],hxT,hg⟩

def uniqueKeys {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | x::xs => if x∈xs then uniqueKeys xs else x::uniqueKeys xs

theorem mem_uniqueKeys {A : Type} [DecidableEq A] {x : A} {xs : List A} :
    x∈uniqueKeys xs ↔ x∈xs := by
  induction xs with
  | nil => simp [uniqueKeys]
  | cons y ys ih =>
    by_cases h : y∈ys
    · simp [uniqueKeys,h,ih]
      exact fun he => he ▸ h
    · simp [uniqueKeys,h,ih]

theorem uniqueKeys_nodup {A : Type} [DecidableEq A] (xs : List A) :
    (uniqueKeys xs).Nodup := by
  induction xs with
  | nil => simp [uniqueKeys]
  | cons x xs ih =>
    by_cases h : x∈xs <;> simp [uniqueKeys,h,ih,mem_uniqueKeys]

def tailClasses (L : Graph V) (R B : List V) : List (List V) :=
  uniqueKeys (B.map (tailAt L R B))

theorem mem_tailClasses {R B T : List V} :
    T∈tailClasses L R B ↔ ∃ b∈B,tailAt L R B b=T := by
  rw [tailClasses,mem_uniqueKeys,List.mem_map]

theorem class_sizes {R B : List V} (hB : Clique L B)
    (hShapes : ∀ b∈B,CentreShape L R b B (tailAt L R B b)) :
    ∀ T∈tailClasses L R B,(B.filter (fun b=>decide (tailAt L R B b=T))).length≤3 := by
  intro T ht
  obtain ⟨b,hb,rfl⟩ := (mem_tailClasses L).mp ht
  have hh := (hShapes b hb).highSize
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(tailAt L R B b).length)
  have hsub : B.filter (fun y=>decide (tailAt L R B y=tailAt L R B b))⊆B.filter (L.adj x) := by
    intro y hy
    obtain ⟨hyB,hTail⟩ := List.mem_filter.mp hy
    have hEq := of_decide_eq_true hTail
    have hxTail : x∈tailAt L R B y := hEq ▸ hx
    exact List.mem_filter.mpr ⟨hyB,(L.symm _ _).trans ((mem_tailAt L hyB).mp hxTail).2.2⟩
  have hl := ((List.filter_sublist ..).nodup hB.1).length_le_of_subset hsub
  exact Nat.le_trans hl ((hShapes b hb).maxAttachment _ hx)

theorem exactly_four_classes {R B : List V} (hb : L.Bound R 4)
    (hB : Clique L B) (hBL : B.length=11)
    (hShapes : ∀ b∈B,CentreShape L R b B (tailAt L R B b)) :
    (tailClasses L R B).length=4 := by
  let Ts := tailClasses L R B
  have hLow := bounded_fibres (tailAt L R B) B Ts 3
    (fun x hx => (mem_tailClasses L).mpr ⟨x,hx,rfl⟩)
    (class_sizes L hB hShapes)
  rw [hBL] at hLow
  have htN : Ts.Nodup := uniqueKeys_nodup _
  obtain ⟨I,hIL,hI,hproof⟩ := independent_transversal L Ts (·∈R) htN
    (fun T ht => by
      obtain ⟨b,hb,rfl⟩ := (mem_tailClasses L).mp ht
      have hl := (hShapes b hb).highSize
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(tailAt L R B b).length)
      exact ⟨x,hx,((mem_tailAt L hb).mp hx).1⟩)
    (fun A hA B' hB' hne => by
       obtain ⟨a,ha,rfl⟩ := (mem_tailClasses L).mp hA
       obtain ⟨b,hb,rfl⟩ := (mem_tailClasses L).mp hB'
       have hp := distinct_tails_anticomplete L ha hb (hShapes a ha) (hShapes b hb) (Ne.symm (Ne.symm hne))
       exact fun x hx y hy => ⟨fun he => hp.1 _ hx (he.symm ▸ hy),hp.2 x hx y hy⟩)
  have hIbig := hb I (fun x hx => by obtain ⟨_,_,_,hr⟩ := hproof x hx; exact hr) hI
  change Ts.length=4
  omega

end Counting
#print axioms exactly_four_classes


section R49End
open EG617R12Local EG617R12G35 EG617Higher
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem leftover_sees_tail {V : Type} [DecidableEq V] (L : Graph V)
    {R B : List V} (hBnd : L.Bound R 4)
    (hShapes : ∀ b∈B,CentreShape L R b B (tailAt L R B b))
    (hFour : (tailClasses L R B).length=4) {z : V}
    (hz : z∈R) (hnz : z∉(tailClasses L R B).flatten) :
    ∃ T∈tailClasses L R B,∀ x∈T,L.adj z x=true := by
  apply Classical.byContradiction
  intro hNo
  let Ts := tailClasses L R B
  have hn : Ts.Nodup := uniqueKeys_nodup _
  have hPick : ∀ T∈Ts,∃ x∈T,L.adj z x=false := by
    intro T ht
    apply Classical.byContradiction
    intro h
    apply hNo
    refine ⟨T,ht,?_⟩
    intro x hx
    cases he : L.adj z x
    · exact False.elim (h ⟨x,hx,he⟩)
    · rfl
  have hBetween : ∀ A∈Ts,∀ D∈Ts,A≠D → ∀ x∈A,∀ y∈D,x≠y ∧ L.adj x y=false := by
    intro A hA D hD hne x hx y hy
    obtain ⟨b,hb,rfl⟩ := (mem_tailClasses L).mp hA
    obtain ⟨d,hd,rfl⟩ := (mem_tailClasses L).mp hD
    have hh := distinct_tails_anticomplete L hb hd (hShapes b hb) (hShapes d hd) hne
    exact ⟨fun he => hh.1 _ hx (he.symm ▸ hy),hh.2 _ hx _ hy⟩
  obtain ⟨I,hIL,hInd,hProof⟩ := independent_transversal L Ts (fun x=>L.adj z x=false) hn hPick hBetween
  have hzI : z∉I := by
    intro h
    obtain ⟨T,hT,hzT,_⟩ := hProof z h
    exact hnz (List.mem_flatten_of_mem hT hzT)
  have hI := L.ind_cons hInd hzI (fun x hx=>by obtain ⟨_,_,_,he⟩ := hProof x hx; exact he)
  have hsub : z::I⊆R := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hz
    · obtain ⟨T,hT,hxT,_⟩ := hProof x hx
      obtain ⟨b,hb,rfl⟩ := (mem_tailClasses L).mp hT
      exact ((mem_tailAt L hb).mp hxT).1
  have hh := hBnd _ hsub hI
  change Ts.length=4 at hFour
  simp [hIL,hFour] at hh

theorem flatten_len_three {A : Type} (Ts : List (List A))
    (hs : ∀ T∈Ts,T.length=3) : Ts.flatten.length=3*Ts.length := by
  induction Ts with
  | nil => simp
  | cons T Ts ih =>
    have hT := hs T (by simp)
    have hRest := ih (fun A hA => hs A (by simp [hA]))
    simp [hT,hRest,Nat.mul_add]
    omega

include hb in
theorem r49_excluded_using_g35 {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=49)
    (hBnd : (colorGraph c hs i).Bound R 4) (hK : NoRed12 G R)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) : False := by
  let L := G
  obtain ⟨hK2,hmin,⟨v,hv,hvdeg⟩,_⟩ := r49_reduce_centres hs hb i hn hR hBnd hK
  obtain ⟨B,X,hS⟩ := r49_shape_at_each_centre hs hb i hn hR hBnd hK hv hvdeg g35
  have hBR : B⊆R := fun _ h => (List.mem_filter.mp (hS.split.subset (List.mem_append_left _ h))).1
  have hShapes (b : Fin 145) (hbB : b∈B) : CentreShape L R b B (tailAt L R B b) := by
    obtain ⟨D,Y,hT⟩ := r49_shape_at_each_centre hs hb i hn hR hBnd hK (hBR hbB) (hS.baseDegree b hbB) g35
    exact canonical_base_shape L hn hS.baseClique hS.baseSize hBR hbB hT
  let Ts := tailClasses L R B
  have hFour : Ts.length=4 := exactly_four_classes L hBnd hS.baseClique hS.baseSize hShapes
  have hTL (T : List (Fin 145)) (ht : T∈Ts) : T.length=3 := by
    obtain ⟨b,hb,rfl⟩ := (mem_tailClasses L).mp ht
    exact (hShapes b hb).highSize
  have hUF : Ts.flatten.length=12 := by rw [flatten_len_three Ts hTL,hFour]
  let A := B++Ts.flatten
  let Z := R.filter (fun x => !A.contains x)
  let W := R.filter A.contains
  have hp : W++Z~R := List.filter_append_perm A.contains R
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWS : W⊆A := fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have hWCap := hWn.length_le_of_subset hWS
  have hAL : A.length=23 := by simp [A,hS.baseSize,hUF]
  have hZlo : 26≤Z.length := by
    have hm := hp.length_eq
    simp only [List.length_append,hR] at hm
    omega
  have hZDegree (z : Fin 145) (hz : z∈Z) : 15≤L.deg R z := by
    obtain ⟨hzR,hnz⟩ := List.mem_filter.mp hz
    have hzA : z∉A := by simpa using hnz
    have hznB : z∉B := fun h => hzA (List.mem_append_left _ h)
    have hznT : z∉Ts.flatten := fun h => hzA (List.mem_append_right _ h)
    obtain ⟨T,hT,hall⟩ := leftover_sees_tail L hBnd hShapes hFour hzR hznT
    obtain ⟨b,hbB,rfl⟩ := (mem_tailClasses L).mp hT
    let C := L.closed R b
    let F := L.outside R [b]
    have hbR := hBR hbB
    have hclP : C++F~R := L.closed_perm R b
    have hNL := List.nodup_append.mp (hclP.nodup_iff.mpr hn)
    have hFSub : F⊆R := fun _ hx => (L.outside_mem.mp hx).1
    have hcL : C.length=14 := (L.closed_length hn hbR).trans (congrArg (·+1) (hS.baseDegree b hbB))
    have hFL : F.length=35 := by
      have hh := hclP.length_eq
      simp only [List.length_append,hcL,hR] at hh
      omega
    have hTail := hShapes b hbB
    have htC : tailAt L R B b⊆C := diff_sub
    have htN := hTail.highClique.1
    have hzC : z∉C := fun hc => hznT (List.mem_flatten_of_mem hT (mem_diff.mpr ⟨hc,hznB⟩))
    have hzF : z∈F := by
      apply L.outside_mem.mpr
      refine ⟨hzR,?_,?_⟩
      · intro he
        exact hznB (List.mem_singleton.mp he ▸ hbB)
      · intro w hw
        obtain rfl := List.mem_singleton.mp hw
        cases hh : L.adj w z
        · rfl
        · exact False.elim (hzC (List.mem_filter.mpr ⟨hzR,by simp [hh]⟩))
    have hFbound : L.Bound F 3 := L.outside_bound hBnd (L.ind_single b) (by simpa using hbR)
    have hfd := k2_bound_three_min_degree hs hb i hNL.2.1 (k2_mono hK2 hFSub) hFbound hzF
    change F.length≤L.deg F z+23 at hfd
    have hCdeg : 3≤L.deg C z := by
      have ht' : tailAt L R B b⊆C.filter (L.adj z) := fun x hx => List.mem_filter.mpr ⟨htC hx,hall x hx⟩
      have hf := htN.length_le_of_subset ht'
      change (tailAt L R B b).length≤L.deg C z at hf
      rw [hTail.highSize] at hf
      exact hf
    have hr := deg_cut_two L hclP z
    omega
  have hzCut := L.cross_ge_of_deg Z R 15 hZDegree
  have hwCut := L.cross_ge_of_deg W R 13 (fun x hx => hmin x (List.mem_filter.mp hx).1)
  have hSum := L.cross_perm_left hp R
  rw [L.cross_append_left] at hSum
  change L.cross W R+L.cross Z R=L.edges2 R at hSum
  have hlen := hp.length_eq
  simp only [List.length_append,hR] at hlen
  have hHi := color_tur_cap_general hs hb i hn 4
  rw [hR] at hHi
  change L.edges2 R≤680 at hHi
  omega

end R49End
#print axioms r49_excluded_using_g35

end EG617R12Parent
