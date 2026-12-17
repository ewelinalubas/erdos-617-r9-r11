import R9M56Leaves

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W T : List V}

theorem distinctShellTriangle (G : Graph V) {u v z : V}
    (uv : (complement G).adj u v=true) (uz : (complement G).adj u z=true)
    (vz : (complement G).adj v z=true) : G.Ind [u,v,z] := by
  obtain ⟨uvn,uv0⟩ := (complement_true_iff G _ _).mp uv
  obtain ⟨uzn,uz0⟩ := (complement_true_iff G _ _).mp uz
  obtain ⟨vzn,vz0⟩ := (complement_true_iff G _ _).mp vz
  exact G.ind_cons (ind_pair G vzn vz0) (by simp [uvn,uzn])
    (fun a zA=>by
      rcases List.mem_cons.mp zA with rfl|e
      · exact uv0
      · have : a=z := by simpa using e
        subst a
        exact uz0)

theorem supportTwoHubs (C : TerminalIncidence G N W) (p : T~N)
    (dis : ∀ a∈N,a∉W) {k : Nat}
    (comp : ∀ a∈T,∀ b∈T,(complement G).adj a b=true →
      partnerCompatible (G.deg W a) (G.deg W b)=true)
    (shape : T.map (G.deg W)=[6,6]++List.replicate k 2++List.replicate (7-k) 0)
    (k45 : k=4 ∨ k=5)
    (en : (complement G).edges2 N=2*(2*(k:Int)+1)) : False := by
  let F := complement G
  let q := G.deg W
  let H := T.filter (fun a => decide (q a=6))
  let J := T.filter (fun a => decide (q a=2))
  let U := T.filter (fun a => decide (0<q a))
  have HL : H.length=2 := by
    have e := mapFilterSize T q (fun k=>decide (k=6))
    change H.length=_ at e
    change T.map q=_ at shape
    rw [shape] at e
    rcases k45 with rfl|rfl <;> exact e
  have JL : J.length=k := by
    have e := mapFilterSize T q (fun k=>decide (k=2))
    change J.length=_ at e
    change T.map q=_ at shape
    rw [shape] at e
    rcases k45 with rfl|rfl <;> exact e
  have Hn : H.Nodup := (List.filter_sublist ..).nodup (p.nodup_iff.mpr C.shellNodup)
  have Jn : J.Nodup := (List.filter_sublist ..).nodup (p.nodup_iff.mpr C.shellNodup)
  have Un : U.Nodup := (List.filter_sublist ..).nodup (p.nodup_iff.mpr C.shellNodup)
  have Hq (a : V) (ha : a∈H) : q a=6 := of_decide_eq_true (List.mem_filter.mp ha).2
  have Jq (a : V) (ha : a∈J) : q a=2 := of_decide_eq_true (List.mem_filter.mp ha).2
  have Hd (a : V) (ha : a∈H) (b : V) (hb : b∈J) : a≠b := by
    intro e
    subst b
    have x := Hq _ ha
    have y := Jq _ hb
    omega
  have qvals (a : V) (h : a∈T) : q a=6 ∨ q a=2 ∨ q a=0 := by
    have m : q a∈T.map q := List.mem_map.mpr ⟨a,h,rfl⟩
    change T.map q=_ at shape
    rw [shape] at m
    rcases k45 with rfl|rfl <;> simpa using m
  have perm : H++J~U := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨Hn,Jn,Hd⟩) Un).mpr
    intro a
    simp only [H,J,U,List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (⟨t,e⟩|⟨t,e⟩) <;> exact ⟨t,by omega⟩
    · rintro ⟨t,req⟩
      rcases qvals a t with e|e|e
      · exact Or.inl ⟨t,e⟩
      · exact Or.inr ⟨t,e⟩
      · omega
  have FJ : F.Ind J := by
    refine ⟨Jn,?_⟩
    intro a aa b bb
    cases e : F.adj a b
    · rfl
    · have h := comp a (List.mem_filter.mp aa).1 b (List.mem_filter.mp bb).1 e
      change partnerCompatible (q a) (q b)=true at h
      rw [Jq a aa,Jq b bb] at h
      have impossible : partnerCompatible 2 2=false := by decide
      rw [impossible] at h
      contradiction
  have whole : F.edges2 T=F.edges2 U := by
    apply edgesSupported
    intro a ha b hb e
    have Z := comp a ha b hb e
    unfold partnerCompatible at Z
    have pp := of_decide_eq_true Z
    exact ⟨decide_eq_true pp.1,decide_eq_true pp.2.1⟩
  have E := F.edges2_perm perm
  have N0 := F.edges2_perm p
  change F.edges2 N=2*(2*(k:Int)+1) at en
  rw [cross_split,edges2_ind F FJ,←whole,N0,en] at E
  have UB := F.cross_self_bound H
  rw [HL] at UB
  have UX := F.cross_le_of_deg H J J.length (fun a _=>List.length_filter_le _ _)
  rw [HL,JL] at UX
  have HH : F.edges2 H=2 := by omega
  have HJ : F.cross H J=(H.length:Int)*J.length := by rw [HL,JL]; omega
  have allHJ := crossFull F H J HJ
  obtain ⟨u,v,hh⟩ : ∃ u v, H=[u,v] := by
    rcases H with _|⟨a,_|⟨b,_|⟨c,X⟩⟩⟩ <;> simp_all
  have edgeUV : F.adj u v=true := by
    cases ee : F.adj u v
    · have rev : F.adj v u=false := (F.symm _ _).trans ee
      rw [hh] at HH
      have eq : F.edges2 [u,v]=0 := crossZero F [u,v] [u,v] (by
        intro a ha b hb
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · exact F.loopless _
        · exact ee
        · exact rev
        · exact F.loopless _)
      omega
    · rfl
  have uH : u∈H := by rw [hh]; simp
  have vH : v∈H := by rw [hh]; simp
  let seen (w : V) := H.any (fun a=>G.adj a w)
  let W₀ := W.filter (fun a=>!(seen a))
  have W₀W : W₀⊆W := (List.filter_sublist ..).subset
  have cnt := count_dominated_le_cross G W H
  change (W.filter seen).length≤G.cross H W at cnt
  have hsum : G.cross H W=12 := by
    rw [hh,G.cross_cons,G.cross_cons,G.cross_nil_left]
    change (q u:Int)+((q v:Int)+0) = _
    rw [Hq u uH,Hq v vH]
    omega
  have sz := (List.filter_append_perm seen W).length_eq
  rw [List.length_append,C.coreSize] at sz
  change (W.filter seen).length+W₀.length=16 at sz
  have W4 : 4≤W₀.length := by omega
  have ally (w : V) (hw : w∈W₀) (a : V) (ha : a∈J) : G.adj w a=true := by
    obtain ⟨wW,ws⟩ := List.mem_filter.mp hw
    have good : ¬seen w=true := by simpa using ws
    have gu : G.adj u w=false := by
      cases h : G.adj u w
      · rfl
      · exact False.elim (good (List.any_eq_true.mpr ⟨u,uH,h⟩))
    have gv : G.adj v w=false := by
      cases h : G.adj v w
      · rfl
      · exact False.elim (good (List.any_eq_true.mpr ⟨v,vH,h⟩))
    have aT : a∈T := (List.mem_filter.mp ha).1
    have hUT : u∈T := (List.mem_filter.mp uH).1
    have hVT : v∈T := (List.mem_filter.mp vH).1
    have sub : [u,v,a]⊆N := by
      simpa using (And.intro (p.subset hUT) (And.intro (p.subset hVT) (p.subset aT)))
    have ind : G.Ind [u,v,a] := distinctShellTriangle G edgeUV
      (allHJ u uH a ha) (allHJ v vH a ha)
    have empty := C.rowTripleCover [u,v,a] sub ind (by simp)
    cases e : G.adj w a
    · have ga : G.adj a w=false := (G.symm _ _).trans e
      have ww : w∉[u,v,a] := by
        intro ww
        have h : w∈N := sub ww
        exact dis w h wW
      have nn (z : V) (hz : z∈[u,v,a]) : G.adj z w=false := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
        rcases hz with rfl|rfl|rfl
        · exact gu
        · exact gv
        · exact ga
      have mm : w∈G.outside W [u,v,a] := G.outside_mem.mpr ⟨wW,ww,nn⟩
      rw [empty] at mm
      exact False.elim (List.not_mem_nil mm)
    · rfl
  have wdeg (w : V) (hw : w∈W₀) : k≤G.deg J w := by
    have sub : J⊆J.filter (G.adj w) := fun _ h=>List.mem_filter.mpr ⟨h,ally w hw _ h⟩
    have D := Jn.length_le_of_subset sub
    rw [JL] at D
    exact D
  have gained := G.cross_ge_of_deg W₀ J k wdeg
  have loss := G.cross_le_of_deg J W 2 (fun a aJ=>Nat.le_of_eq (Jq a aJ))
  rw [JL] at loss
  have permW : W₀++(W.filter seen)~W :=
    List.perm_append_comm.trans (List.filter_append_perm seen W)
  have pp := G.cross_perm_left permW J
  rw [G.cross_append_left,G.cross_sym W J] at pp
  have pos := G.cross_nonneg (W.filter seen) J
  rcases k45 with rfl|rfl <;> omega

end EG617R9Work
#print axioms EG617R9Work.supportTwoHubs
