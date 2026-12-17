
import Erdos617_R13_R16_Etap31
namespace EG617R15Last
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish EG617Higher
open EG617R14F55 EG617R14F41 EG617R14F27 EG617R15 EG617R15Small EG617R15Large EG617R15End EG617R15Sharp EG617Regular6
section Cover
variable {V : Type} [DecidableEq V] (L : Graph V)

def GapPair (S : List V) : Prop :=
  ∃ a b c d : V, [a,b,c,d].Nodup ∧ [a,b,c,d]⊆S ∧
    L.adj a b=true ∧ L.adj c d=true

def GapTriple (S : List V) : Prop :=
  ∃ a b c d e f : V, [a,b,c,d,e,f].Nodup ∧ [a,b,c,d,e,f]⊆S ∧
    L.adj a b=true ∧ L.adj c d=true ∧ L.adj e f=true

def GapTriPair (S : List V) : Prop :=
  ∃ a b c d e : V, [a,b,c,d,e].Nodup ∧ [a,b,c,d,e]⊆S ∧
    L.adj a b=true ∧ L.adj a c=true ∧ L.adj b c=true ∧ L.adj d e=true

def Covered (S R : List V) : Prop :=
  ∀ x∈S, ∀ y∈S, L.adj x y=true → x∈R ∨ y∈R

theorem ind_diff_covered {S R : List V} (hn : S.Nodup) (h : Covered L S R) :
    L.Ind (diff S R) := by
  refine ⟨diff_nodup hn,?_⟩
  intro x hx y hy
  cases hh : L.adj x y
  · rfl
  · rcases h x (mem_diff.mp hx).1 y (mem_diff.mp hy).1 hh with h|h
    · exact False.elim ((mem_diff.mp hx).2 h)
    · exact False.elim ((mem_diff.mp hy).2 h)

theorem support_edges_small {S R : List V} (hn : S.Nodup) (hr : R.Nodup) (hRS : R⊆S)
    (h : ∀ x∈S, ∀ y∈S, L.adj x y=true → x∈R ∧ y∈R) :
    L.edges2 S≤(R.length : Int)*((R.length : Int)-1) := by
  let T := diff S R
  have hp := diff_perm hn hr hRS
  have hTS : T⊆S := diff_sub
  have h0 := cross_zero_of_no_edges L (A:=T) (B:=T) (fun x hx y hy => by
    cases he : L.adj x y
    · rfl
    · exact False.elim ((mem_diff.mp hx).2 (h x (hTS hx) y (hTS hy) he).1))
  have h1 := cross_zero_of_no_edges L (A:=T) (B:=R) (fun x hx y hy => by
    cases he : L.adj x y
    · rfl
    · exact False.elim ((mem_diff.mp hx).2 (h x (hTS hx) y (hRS hy) he).1))
  have he := edges2_partition L hp
  change L.edges2 S=L.cross T T+L.edges2 R+2*L.cross T R at he
  rw [h0,h1] at he
  have hR := L.cross_self_bound R
  change L.edges2 R≤_ at hR
  omega

theorem cover_one_of_no_pair {S : List V} (hn : S.Nodup) (hL : 2≤S.length)
    (ht : TriangleFreeOn L S) (hNo : ¬ GapPair L S) :
    ∃ x∈S, Covered L S [x] := by
  by_cases hh : ∃ x∈S, L.Ind (S.erase x)
  · obtain ⟨x,hx,hI⟩ := hh
    refine ⟨x,hx,?_⟩
    intro a ha b hb he
    by_cases h : a=x ∨ b=x
    · simpa using h
    · have ha' : a≠x := fun e => h (Or.inl e)
      have hb' : b≠x := fun e => h (Or.inr e)
      have he' := hI.2 a ((List.mem_erase_of_ne ha').mpr ha)
        b ((List.mem_erase_of_ne hb').mpr hb)
      rw [he] at he'
      contradiction
  · exfalso
    exact hNo (disjoint_or_star L hn hL (fun x hx hI => hh ⟨x,hx,hI⟩) ht)

theorem cover_two_of_no_triple {S : List V} (hn : S.Nodup) (hL : 4≤S.length)
    (hedges : 28≤L.edges2 S) (hNo : ¬ GapTriple L S) (hNoT : ¬ GapTriPair L S) :
    ∃ a∈S, ∃ b∈S, a≠b ∧ Covered L S [a,b] := by
  classical
  by_cases hp : GapPair L S
  · obtain ⟨a,b,c,d,hn4,h4,hab,hcd⟩ := hp
    let R := [a,b,c,d]
    have hnR : R.Nodup := hn4
    have hRS : R⊆S := h4
    have hh4 : a∈S ∧ b∈S ∧ c∈S ∧ d∈S := by simpa using h4
    have nne : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by simp at hn4; grind
    let T := diff S R
    have hTS : T⊆S := diff_sub
    have hT (z : V) (hz : z∈T) : z≠a ∧ z≠b ∧ z≠c ∧ z≠d := by
      have hh := (mem_diff.mp hz).2
      simpa [R] using hh
    have outside_ind : ∀ x∈T,∀ y∈T,L.adj x y=false := by
      intro x hx y hy
      cases hxy : L.adj x y
      · rfl
      · exfalso
        have hne : x≠y := fun e => by subst y; rw [L.loopless] at hxy; contradiction
        have hx' := hT x hx
        have hy' := hT y hy
        apply hNo
        refine ⟨a,b,c,d,x,y,?_,by simpa using And.intro hh4.1 (And.intro hh4.2.1
          (And.intro hh4.2.2.1 (And.intro hh4.2.2.2 (And.intro (hTS hx) (hTS hy))))),hab,hcd,hxy⟩
        simp
        grind
    have one_side {a b c d : V} (hn' : [a,b,c,d].Nodup) (hab' : L.adj a b=true)
        (hcd' : L.adj c d=true) (hs : [a,b,c,d]⊆S)
        (hq : ∀ z∈T,z≠a ∧ z≠b ∧ z≠c ∧ z≠d) :
        (∀ z∈T,L.adj a z=false) ∨ (∀ z∈T,L.adj b z=false) := by
      apply Classical.byContradiction
      intro hno
      have hA : ∃ z∈T,L.adj a z=true := by
        apply Classical.byContradiction
        intro h
        apply hno
        left
        intro z hz
        cases he : L.adj a z
        · rfl
        · exact False.elim (h ⟨z,hz,he⟩)
      have hB : ∃ z∈T,L.adj b z=true := by
        apply Classical.byContradiction
        intro h
        apply hno
        right
        intro z hz
        cases he : L.adj b z
        · rfl
        · exact False.elim (h ⟨z,hz,he⟩)
      obtain ⟨x,hx,hax⟩ := hA
      obtain ⟨y,hy,hby⟩ := hB
      have hx' := hq x hx
      have hy' := hq y hy
      have hs' : a∈S ∧ b∈S ∧ c∈S ∧ d∈S := by simpa using hs
      by_cases he : x=y
      · subst y
        apply hNoT
        refine ⟨a,b,x,c,d,?_,by simpa using And.intro hs'.1 (And.intro hs'.2.1
          (And.intro (hTS hx) (And.intro hs'.2.2.1 hs'.2.2.2))),hab',hax,hby,hcd'⟩
        simp at hn' ⊢
        grind
      · apply hNo
        refine ⟨a,x,b,y,c,d,?_,by simpa using And.intro hs'.1 (And.intro (hTS hx)
          (And.intro hs'.2.1 (And.intro (hTS hy) (And.intro hs'.2.2.1 hs'.2.2.2)))),hax,hby,hcd'⟩
        simp at hn' ⊢
        grind
    have hleft := one_side hn4 hab hcd h4 hT
    have hright := one_side (show [c,d,a,b].Nodup from by simp at hn4 ⊢; grind)
      hcd hab (by simpa using And.intro hh4.2.2.1 (And.intro hh4.2.2.2 (And.intro hh4.1 hh4.2.1)))
      (fun z hz => by have h := hT z hz; grind)
    -- If b and d have no exterior neighbours, a and c form a cover
    -- unless b,d are joined. In that case the exterior neighbours of
    -- a and c cannot be distinct.
    have finish {a b c d : V} (hn' : [a,b,c,d].Nodup)
        (hRmem : ∀ z, z∈R ↔ z∈[a,b,c,d])
        (hs : [a,b,c,d]⊆S) (hab' : L.adj a b=true) (hcd' : L.adj c d=true)
        (hb0 : ∀ z∈T,L.adj b z=false) (hd0 : ∀ z∈T,L.adj d z=false) :
        ∃ a∈S, ∃ b∈S, a≠b ∧ Covered L S [a,b] := by
      have hs' : a∈S ∧ b∈S ∧ c∈S ∧ d∈S := by simpa using hs
      have hne' : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by simp at hn'; grind
      have ht' (z : V) (hz : z∈T) : z≠a ∧ z≠b ∧ z≠c ∧ z≠d := by
        have hh : z∉[a,b,c,d] := fun h => (mem_diff.mp hz).2 ((hRmem z).mpr h)
        simpa using hh
      have loc (z : V) (hz : z∈S) : z=a ∨ z=b ∨ z=c ∨ z=d ∨ z∈T := by
        by_cases h : z∈R
        · have hh := (hRmem z).mp h
          simp at hh
          grind
        · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_diff.mpr ⟨hz,h⟩))))
      by_cases hbd : L.adj b d=false
      · refine ⟨a,hs'.1,c,hs'.2.2.1,hne'.2.1,?_⟩
        intro u hu w hw he
        have h₁ := loc u hu
        have h₂ := loc w hw
        apply Classical.byContradiction
        intro hno
        have huac : u≠a ∧ u≠c := by
          exact ⟨fun h => hno (Or.inl (by simp [h])),fun h => hno (Or.inl (by simp [h]))⟩
        have hwac : w≠a ∧ w≠c := by
          exact ⟨fun h => hno (Or.inr (by simp [h])),fun h => hno (Or.inr (by simp [h]))⟩
        have hu' : u=b ∨ u=d ∨ u∈T := by grind
        have hw' : w=b ∨ w=d ∨ w∈T := by grind
        rcases hu' with rfl|rfl|hu' <;> rcases hw' with rfl|rfl|hw'
        · rw [L.loopless] at he; contradiction
        · rw [hbd] at he; contradiction
        · rw [hb0 _ hw'] at he; contradiction
        · rw [(L.symm _ _).trans hbd] at he; contradiction
        · rw [L.loopless] at he; contradiction
        · rw [hd0 _ hw'] at he; contradiction
        · rw [(L.symm _ _).trans (hb0 _ hu')] at he; contradiction
        · rw [(L.symm _ _).trans (hd0 _ hu')] at he; contradiction
        · rw [outside_ind _ hu' _ hw'] at he; contradiction
      · have hbdf : L.adj b d=true := by cases h : L.adj b d <;> simp_all
        by_cases hA : ∃ z∈T,L.adj a z=true
        · obtain ⟨u,hu,hau⟩ := hA
          by_cases hC : ∃ z∈T,L.adj c z=true
          · obtain ⟨w,hw,hcw⟩ := hC
            have unique {z} (hz : z∈T) (hcz : L.adj c z=true) : z=u := by
              by_cases he : z=u
              · exact he
              · exfalso
                have hu' := ht' u hu
                have hz' := ht' z hz
                apply hNo
                refine ⟨a,u,c,z,b,d,?_,by simpa using And.intro hs'.1 (And.intro (hTS hu)
                  (And.intro hs'.2.2.1 (And.intro (hTS hz) (And.intro hs'.2.1 hs'.2.2.2)))),hau,hcz,hbdf⟩
                simp at hn' ⊢
                grind
            have hwu := unique hw hcw
            have uniqueA {z} (hz : z∈T) (haz : L.adj a z=true) : z=u := by
              by_cases he : z=u
              · exact he
              · exfalso
                have hu' := ht' u hu
                have hz' := ht' z hz
                apply hNo
                refine ⟨a,z,c,u,b,d,?_,by simpa using And.intro hs'.1 (And.intro (hTS hz)
                  (And.intro hs'.2.2.1 (And.intro (hTS hu) (And.intro hs'.2.1 hs'.2.2.2)))),haz,hwu ▸ hcw,hbdf⟩
                simp at hn' ⊢
                grind
            let K := u::R
            have hKn : K.Nodup := List.nodup_cons.mpr ⟨(mem_diff.mp hu).2,hnR⟩
            have hKS : K⊆S := fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hTS hu) (fun h => hRS h)
            have kill : ∀ z∈S,z∉K → ∀ w∈S,L.adj z w=false := by
              intro z hz hzk w hw
              have hzT : z∈T := mem_diff.mpr ⟨hz,fun h => hzk (List.mem_cons.mpr (Or.inr h))⟩
              have hzu : z≠u := fun h => hzk (List.mem_cons.mpr (Or.inl h))
              have hza : L.adj a z=false := by
                cases h : L.adj a z
                · rfl
                · exact False.elim (hzu (uniqueA hzT h))
              have hzc : L.adj c z=false := by
                cases h : L.adj c z
                · rfl
                · exact False.elim (hzu (unique hzT h))
              rcases loc w hw with rfl|rfl|rfl|rfl|hw
              · exact (L.symm _ _).trans hza
              · exact (L.symm _ _).trans (hb0 _ hzT)
              · exact (L.symm _ _).trans hzc
              · exact (L.symm _ _).trans (hd0 _ hzT)
              · exact outside_ind _ hzT _ hw
            have hh := support_edges_small L hn hKn hKS (fun x hx y hy he => by
              refine ⟨?_,?_⟩
              · apply Classical.byContradiction; intro h; have h' := kill x hx h y hy; rw [h'] at he; contradiction
              · apply Classical.byContradiction; intro h; have h' := kill y hy h x hx; rw [L.symm] at h'; rw [h'] at he; contradiction)
            have hKL : K.length=5 := by simp [K,R]
            rw [hKL] at hh
            omega
          · -- c and d have no outside neighbours. The triangle b,c,d
            -- would be disjoint from a,u, so b,c,d has a one-point cover.
            have hbc : L.adj b c=false ∨ L.adj c d=false := by
              apply Classical.byContradiction
              intro h
              have h1 : L.adj b c=true := by cases he : L.adj b c <;> simp_all
              have hu' := ht' u hu
              apply hNoT
              refine ⟨b,c,d,a,u,?_,by simpa using And.intro hs'.2.1 (And.intro hs'.2.2.1
                (And.intro hs'.2.2.2 (And.intro hs'.1 (hTS hu)))),h1,hbdf,hcd',hau⟩
              simp at hn' ⊢
              grind
            have hbc0 : L.adj b c=false := hbc.resolve_right (by rw [hcd']; decide)
            refine ⟨a,hs'.1,d,hs'.2.2.2,hne'.2.2.1,?_⟩
            intro z hz w hw he
            apply Classical.byContradiction
            intro hno
            have hz' : z=b ∨ z=c ∨ z∈T := by
              have hh := loc z hz
              simp at hno
              grind
            have hw' : w=b ∨ w=c ∨ w∈T := by
              have hh := loc w hw
              simp at hno
              grind
            have hc0 (z : V) (hz : z∈T) : L.adj c z=false := by
              cases hh : L.adj c z
              · rfl
              · exact False.elim (hC ⟨z,hz,hh⟩)
            rcases hz' with rfl|rfl|hz' <;> rcases hw' with rfl|rfl|hw'
            · rw [L.loopless] at he; contradiction
            · rw [hbc0] at he; contradiction
            · rw [hb0 _ hw'] at he; contradiction
            · rw [(L.symm _ _).trans hbc0] at he; contradiction
            · rw [L.loopless] at he; contradiction
            · rw [hc0 _ hw'] at he; contradiction
            · rw [(L.symm _ _).trans (hb0 _ hz')] at he; contradiction
            · rw [(L.symm _ _).trans (hc0 _ hz')] at he; contradiction
            · rw [outside_ind _ hz' _ hw'] at he; contradiction
        · by_cases hC : ∃ z∈T,L.adj c z=true
          · obtain ⟨u,hu,hcu⟩ := hC
            have had0 : L.adj a d=false := by
              cases hh : L.adj a d
              · rfl
              · exfalso
                have hu' := ht' u hu
                apply hNoT
                refine ⟨a,b,d,c,u,?_,by simpa using And.intro hs'.1 (And.intro hs'.2.1
                  (And.intro hs'.2.2.2 (And.intro hs'.2.2.1 (hTS hu)))),hab',hh,hbdf,hcu⟩
                simp at hn' ⊢
                grind
            refine ⟨c,hs'.2.2.1,b,hs'.2.1,Ne.symm hne'.2.2.2.1,?_⟩
            intro z hz w hw he
            apply Classical.byContradiction
            intro hno
            have hz' : z=a ∨ z=d ∨ z∈T := by
              have hh := loc z hz
              simp at hno
              grind
            have hw' : w=a ∨ w=d ∨ w∈T := by
              have hh := loc w hw
              simp at hno
              grind
            have ha0 (z : V) (hz : z∈T) : L.adj a z=false := by
              cases hh : L.adj a z
              · rfl
              · exact False.elim (hA ⟨z,hz,hh⟩)
            rcases hz' with rfl|rfl|hz' <;> rcases hw' with rfl|rfl|hw'
            · rw [L.loopless] at he; contradiction
            · rw [had0] at he; contradiction
            · rw [ha0 _ hw'] at he; contradiction
            · rw [(L.symm _ _).trans had0] at he; contradiction
            · rw [L.loopless] at he; contradiction
            · rw [hd0 _ hw'] at he; contradiction
            · rw [(L.symm _ _).trans (ha0 _ hz')] at he; contradiction
            · rw [(L.symm _ _).trans (hd0 _ hz')] at he; contradiction
            · rw [outside_ind _ hz' _ hw'] at he; contradiction
          · have kill : ∀ z∈T, ∀ w∈S, L.adj z w=false := by
              intro z hz w hw
              have ha0 : L.adj a z=false := by
                cases hh : L.adj a z
                · rfl
                · exact False.elim (hA ⟨z,hz,hh⟩)
              have hc0 : L.adj c z=false := by
                cases hh : L.adj c z
                · rfl
                · exact False.elim (hC ⟨z,hz,hh⟩)
              rcases loc w hw with rfl|rfl|rfl|rfl|hw
              · exact (L.symm _ _).trans ha0
              · exact (L.symm _ _).trans (hb0 _ hz)
              · exact (L.symm _ _).trans hc0
              · exact (L.symm _ _).trans (hd0 _ hz)
              · exact outside_ind _ hz _ hw
            have hh := support_edges_small L hn hnR hRS (fun x hx y hy he => by
              refine ⟨?_,?_⟩
              · apply Classical.byContradiction; intro h; have h' := kill x (mem_diff.mpr ⟨hx,h⟩) y hy; rw [h'] at he; contradiction
              · apply Classical.byContradiction; intro h; have h' := kill y (mem_diff.mpr ⟨hy,h⟩) x hx; rw [L.symm] at h'; rw [h'] at he; contradiction)
            change L.edges2 S≤12 at hh
            omega
    rcases hleft with hl|hl <;> rcases hright with hr|hr
    · exact finish (a:=b) (b:=a) (c:=d) (d:=c) (by simp at hn4 ⊢; grind)
        (by intro z; simp [R]; grind) (by simpa using And.intro hh4.2.1 (And.intro hh4.1 (And.intro hh4.2.2.2 hh4.2.2.1)))
        ((L.symm _ _).trans hab) ((L.symm _ _).trans hcd) hl hr
    · exact finish (a:=b) (b:=a) (c:=c) (d:=d) (by simp at hn4 ⊢; grind)
        (by intro z; simp [R]; grind) (by simpa using And.intro hh4.2.1 (And.intro hh4.1 (And.intro hh4.2.2.1 hh4.2.2.2)))
        ((L.symm _ _).trans hab) hcd hl hr
    · exact finish (a:=a) (b:=b) (c:=d) (d:=c) (by simp at hn4 ⊢; grind)
        (by intro z; simp [R]; grind) (by simpa using And.intro hh4.1 (And.intro hh4.2.1 (And.intro hh4.2.2.2 hh4.2.2.1)))
        hab ((L.symm _ _).trans hcd) hl hr
    · exact finish hn4 (by intro z; rfl) h4 hab hcd hl hr
  · have ht : TriangleFreeOn L S := by
      intro a ha b hb c hc hab hac hbc
      exfalso
      let R := [a,b,c]
      have hne : a≠b ∧ a≠c ∧ b≠c := by
        refine ⟨?_,?_,?_⟩
        · intro e; subst b; rw [L.loopless] at hab; contradiction
        · intro e; subst c; rw [L.loopless] at hac; contradiction
        · intro e; subst c; rw [L.loopless] at hbc; contradiction
      have hnR : R.Nodup := by simp [R,hne.1,hne.2.1,hne.2.2]
      have hRS : R⊆S := by simpa [R] using And.intro ha (And.intro hb hc)
      have kill : ∀ x∈S,x∉R → ∀ y∈S,L.adj x y=false := by
        intro x hx hxR y hy
        cases hxy : L.adj x y
        · rfl
        · exfalso
          have hx' : x≠a ∧ x≠b ∧ x≠c := by simpa [R] using hxR
          by_cases hyR : y∈R
          · simp [R] at hyR
            apply hp
            rcases hyR with hyR|hyR|hyR
            · subst y
              exact ⟨x,a,b,c,by simp [hx'.1,hx'.2.1,hx'.2.2,hne.1,hne.2.1,hne.2.2],
                by simpa using And.intro hx (And.intro ha (And.intro hb hc)),hxy,hbc⟩
            · subst y
              exact ⟨x,b,a,c,by simp [hx'.1,hx'.2.1,hx'.2.2,Ne.symm hne.1,hne.2.1,hne.2.2],
                by simpa using And.intro hx (And.intro hb (And.intro ha hc)),hxy,hac⟩
            · subst y
              exact ⟨x,c,a,b,by simp [hx'.1,hx'.2.1,hx'.2.2,hne.1,Ne.symm hne.2.1,Ne.symm hne.2.2],
                by simpa using And.intro hx (And.intro hc (And.intro ha hb)),hxy,hab⟩
          · have hy' : y≠a ∧ y≠b ∧ y≠c := by simpa [R] using hyR
            have hne' : x≠y := fun h => by subst y; rw [L.loopless] at hxy; contradiction
            exact hp ⟨x,y,a,b,by simp [hne',hx'.1,hx'.2.1,hy'.1,hy'.2.1,hne.1],
              by simpa using And.intro hx (And.intro hy (And.intro ha hb)),hxy,hab⟩
      have hh := support_edges_small L hn hnR hRS (fun x hx y hy he => by
        refine ⟨?_,?_⟩
        · apply Classical.byContradiction
          intro h; have h' := kill x hx h y hy; rw [h'] at he; contradiction
        · apply Classical.byContradiction
          intro h; have h' := kill y hy h x hx; rw [L.symm] at h'; rw [h'] at he; contradiction)
      change L.edges2 S≤6 at hh
      omega
    obtain ⟨a,ha,hA⟩ := cover_one_of_no_pair L hn (by omega) ht hp
    have hp' : 0<(S.erase a).length := by rw [List.length_erase_of_mem ha]; omega
    obtain ⟨b,hb⟩ := List.length_pos_iff_exists_mem.mp hp'
    exact ⟨a,ha,b,List.erase_sublist.subset hb,fun he => hn.not_mem_erase (he ▸ hb),
      fun x hx y hy he => by have h := hA _ hx _ hy he; simp at h ⊢; grind⟩

end Cover

section Local
open EG617H66
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem cross_slack_mono {R A B : List V} (hAn : A.Nodup) (hBn : B.Nodup)
    (hAB : A⊆B) {d : Nat} (hD : ∀ x∈B,d≤L.deg R x) :
    L.cross A R-(A.length : Int)*d ≤ L.cross B R-(B.length : Int)*d := by
  let T := diff B A
  have hp := diff_perm hBn hAn hAB
  have hL := diff_len hBn hAn hAB
  change T.length+A.length=B.length at hL
  have hlen : (B.length : Int)=T.length+(A.length : Int) := by omega
  have h := L.cross_perm_left hp R
  rw [Graph.cross_append_left] at h
  change L.cross T R+L.cross A R=L.cross B R at h
  have he := L.cross_ge_of_deg T R d (fun x hx => hD x (mem_diff.mp hx).1)
  change (T.length : Int)*(d : Int)≤L.cross T R at he
  change L.cross A R-(A.length : Int)*(d : Int)≤L.cross B R-(B.length : Int)*(d : Int)
  rw [hlen,Int.add_mul]
  omega

theorem find_nonadj {P U : List V} (hn : P.Nodup) (hu : U.Nodup) (hUP : U⊆P)
    {x : V} (hd : L.deg P x+U.length<P.length) :
    ∃ z∈P,z∉U ∧ L.adj x z=false := by
  let T := diff P U
  have hTN : T.Nodup := diff_nodup hn
  have hL := diff_len hn hu hUP
  change T.length+U.length=P.length at hL
  apply Classical.byContradiction
  intro hno
  have hsub : T⊆P.filter (L.adj x) := by
    intro z hz
    obtain ⟨hzP,hzU⟩ := mem_diff.mp hz
    apply List.mem_filter.mpr
    refine ⟨hzP,?_⟩
    cases he : L.adj x z
    · exact False.elim (hno ⟨z,hzP,hzU,he⟩)
    · rfl
  have hh := hTN.length_le_of_subset hsub
  change T.length≤L.deg P x at hh
  omega

theorem slack_pair_bound {S C Z P U : List V} (hn : C.Nodup) (hp : C++Z~S)
    (hCL : C.length=16)
    (hD : ∀ z∈C,15≤L.deg S z) (hE : L.edges2 S-L.edges2 Z≤290)
    (hU : U.Nodup) (hUC : U⊆C) (hP : P.Nodup) (hPC : P⊆diff C U)
    (hgood : 290≤240+2*L.cross U Z+L.edges2 U-(U.length : Int)*((U.length : Int)-1)+2) :
    L.cross P S≤15*(P.length : Int)+1 := by
  have hh := cut_slack_exact L hp hn hU hUC
  change _ = 2*(L.cross (diff C U) S-((diff C U).length : Int)*((C.length : Int)-1))+
    (((diff C U).length : Int)*((diff C U).length-1)-L.edges2 (diff C U)) at hh
  rw [hCL] at hh
  have hm := L.cross_self_bound (diff C U)
  change L.edges2 (diff C U)≤_ at hm
  have hm' := cross_slack_mono L hP (diff_nodup hn) hPC (d:=15)
    (fun z hz => hD z (mem_diff.mp hz).1)
  omega

end Local

section GoodClique
open EG617H66
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
local notation "G" => colorGraph c hs i

def SplitCentre (L : Graph (Fin 226)) (S : List (Fin 226)) (v : Fin 226) : Prop :=
  ∃ A B : List (Fin 226), Clique L A ∧ Clique L B ∧ A.length=14 ∧ B.length=14 ∧ A++B~L.outside S [v]

include hb in
theorem f44_non_split_good14 {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=44) (hE : (colorGraph c hs i).edges2 S≤680)
    (hD : ∀ x∈S,15≤(colorGraph c hs i).deg S x) {v : Fin 226} (hv : v∈S) (hvd : (colorGraph c hs i).deg S v=15)
    (hNo : ¬SplitCentre G S v) :
    ∃ P : List (Fin 226), Clique G P ∧ P⊆S ∧ P.length=14 ∧ v∈P ∧ (colorGraph c hs i).cross P S≤211 := by
  let C := (colorGraph c hs i).closed S v
  let Z := (colorGraph c hs i).outside S [v]
  let L := opposite G
  have hp : C++Z~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hCL : C.length=16 := by rw [show C=(colorGraph c hs i).closed S v from rfl,(colorGraph c hs i).closed_length hn hv,hvd]
  have hZL : Z.length=28 := by
    have hh := hp.length_eq
    simp only [List.length_append,hCL,hL] at hh
    omega
  have hDC : ∀ z∈C,15≤(colorGraph c hs i).deg S z := fun z hz => hD z (hCS hz)
  have no15 : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
  have hZ := f44_regular_dichotomy hs hb i hc hn hSH hB hL hE hD hv hvd
  have ⟨hZlow,hNo3,hNoT⟩ := hZ.resolve_left hNo
  have hu := color_tur_cap_general hs hb i hCN 1
  change (colorGraph c hs i).edges2 C≤_ at hu
  rw [hCL] at hu
  have hcomp := complement_edges G hCN
  change (colorGraph c hs i).edges2 C+L.edges2 C=_ at hcomp
  rw [hCL] at hcomp
  have hNo3' : ¬GapTriple L C := by
    rintro ⟨a,b,d,e,f,g,hN,hS,he1,he2,he3⟩
    obtain ⟨hne1,h01⟩ := opp_split G he1
    obtain ⟨hne2,h02⟩ := opp_split G he2
    obtain ⟨hne3,h03⟩ := opp_split G he3
    exact hNo3 [a,b] [d,e] [f,g] hN hS (ind_pair G hne1 h01)
      (ind_pair G hne2 h02) (ind_pair G hne3 h03) rfl rfl rfl
  have hNoT' : ¬GapTriPair L C := by
    rintro ⟨a,b,d,e,f,hN,hS,he1,he2,he3,he4⟩
    obtain ⟨hne1,h01⟩ := opp_split G he1
    obtain ⟨hne2,h02⟩ := opp_split G he2
    obtain ⟨hne3,h03⟩ := opp_split G he3
    obtain ⟨hne4,h04⟩ := opp_split G he4
    exact hNoT [a,b,d] [e,f] hN hS (ind_triple G hne1 hne2 hne3 h01 h02 h03)
      (ind_pair G hne4 h04) rfl rfl
  obtain ⟨x,hx,y,hy,hxy,hCov⟩ := cover_two_of_no_triple L hCN (by omega) (by omega) hNo3' hNoT'
  let P := diff C [x,y]
  have hI : ([x,y] : List (Fin 226)).Nodup := by simp [hxy]
  have hIC : [x,y]⊆C := by simpa using And.intro hx hy
  have hP : Clique G P := red_clique_of_opposite G (ind_diff_covered L hCN hCov)
  have hPC : P⊆C := diff_sub
  have hPS : P⊆S := fun _ hz => hCS (hPC hz)
  have hPL : P.length=14 := by
    have h := diff_len hCN hI hIC
    change P.length+2=C.length at h
    omega
  have hxP : x∉P := fun h => (mem_diff.mp h).2 (by simp)
  have hyP : y∉P := fun h => (mem_diff.mp h).2 (by simp)
  have hvC : v∈C := by simp [C,Graph.closed,hv]
  have hvP : v∈P := by
    apply mem_diff.mpr
    refine ⟨hvC,?_⟩
    intro hh
    simp at hh
    have hStar {a b : Fin 226} (hab : a≠b) (ha : a=v) (hb : b∈C)
        (hcover : Covered L C [a,b]) : False := by
      subst a
      let U := C.erase b
      have hUC : U⊆C := List.erase_sublist.subset
      have hUn : U.Nodup := List.erase_sublist.nodup hCN
      have hUL : U.length=15 := by change (C.erase b).length=15; rw [List.length_erase_of_mem hb,hCL]
      have hUi : L.Ind U := by
        refine ⟨hUn,?_⟩
        intro z hz w hw
        cases he : L.adj z w
        · rfl
        · exfalso
          have hg := hcover z (hUC hz) w (hUC hw) he
          have hz' : z≠b := fun h => hCN.not_mem_erase (h ▸ hz)
          have hw' : w≠b := fun h => hCN.not_mem_erase (h ▸ hw)
  
          obtain ⟨hne,h0⟩ := opp_split G he
          have hg' : z=v ∨ w=v := by simpa [hz',hw'] using hg
          have adj {q : Fin 226} (hq : q∈C) (hneq : q≠v) : (colorGraph c hs i).adj v q=true := by
            have hh := (List.mem_filter.mp hq).2
            simpa [Graph.closed,hneq] using hh
          rcases hg' with hzv|hwv
          · have h := adj (hUC hw) (fun e => hne (hzv.trans e.symm))
            rw [← hzv] at h
            rw [h] at h0
            contradiction
          · have h := ((colorGraph c hs i).symm _ _).trans (adj (hUC hz) (fun e => hne (e.trans hwv.symm)))
            rw [← hwv] at h
            rw [h] at h0
            contradiction
      exact no15 U (fun _ hz => hCS (hUC hz)) (red_clique_of_opposite G hUi) hUL
    rcases hh with hh|hh
    · exact hStar hxy hh.symm hy hCov
    · exact hStar (Ne.symm hxy) hh.symm hx (fun z hz w hw he => by
        have h := hCov z hz w hw he
        simp at h ⊢
        grind)
  have hCut : (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 Z≤290 := by
    change 390≤(colorGraph c hs i).edges2 Z at hZlow
    omega
  have hxe := ext_clique14_H91 hs hb i hc hP hPL (fun _ hz => hSH (hPS hz)) (hSH (hCS hx)) hxP
  have hye := ext_clique14_H91 hs hb i hc hP hPL (fun _ hz => hSH (hPS hz)) (hSH (hCS hy)) hyP
  have hxyE : (colorGraph c hs i).deg P x+(colorGraph c hs i).deg P y≤15 := by
    have ht := edges2_partition G (List.perm_append_comm.trans (diff_perm hCN hI hIC))
    change (colorGraph c hs i).edges2 C=(colorGraph c hs i).edges2 [x,y]+(colorGraph c hs i).edges2 P+
      2*(colorGraph c hs i).cross [x,y] P at ht
    rw [clique_edges14 G hP hPL] at ht
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at ht
    have hpos := (colorGraph c hs i).cross_nonneg [x,y] [x,y]
    change 0≤(colorGraph c hs i).edges2 [x,y] at hpos
    omega
  have pairBound (u w : Fin 226) (huP : u∈P) (hwP : w∈P) (huw : u≠w) :
      (colorGraph c hs i).deg S u+(colorGraph c hs i).deg S w≤31 := by
    have choose {x y : Fin 226} (hxe : (colorGraph c hs i).deg P x≤11) (hye : (colorGraph c hs i).deg P y≤7) :
        ∃ a∈P,∃ b∈P,a≠b ∧ a≠u ∧ a≠w ∧ b≠u ∧ b≠w ∧ (colorGraph c hs i).adj x a=false ∧ (colorGraph c hs i).adj y b=false := by
      have hU : [u,w]⊆P := by simpa using And.intro huP hwP
      obtain ⟨a,ha,haU,ha0⟩ := find_nonadj G hP.1 (by simp [huw]) hU (x:=x) (by simp; omega)
      have ha' : a≠u ∧ a≠w := by simpa using haU
      have hV : [u,w,a]⊆P := by simpa using And.intro huP (And.intro hwP ha)
      obtain ⟨b,hb,hbV,hb0⟩ := find_nonadj G hP.1 (by simp [huw,Ne.symm ha'.1,Ne.symm ha'.2])
        hV (x:=y) (by simp; omega)
      have hb' : b≠u ∧ b≠w ∧ b≠a := by simpa using hbV
      exact ⟨a,ha,b,hb,Ne.symm hb'.2.2,ha'.1,ha'.2,hb'.1,hb'.2.1,ha0,hb0⟩
    obtain ⟨a,ha,b,hb,hab,hau,haw,hbu,hbw,hxa,hyb⟩ :
        ∃ a∈P,∃ b∈P,a≠b ∧ a≠u ∧ a≠w ∧ b≠u ∧ b≠w ∧ (colorGraph c hs i).adj x a=false ∧ (colorGraph c hs i).adj y b=false := by
      by_cases h : (colorGraph c hs i).deg P y≤7
      · exact choose hxe h
      · obtain ⟨b,hb,a,ha,hab,hbu,hbw,hau,haw,hyb,hxa⟩ := choose hye (show (colorGraph c hs i).deg P x≤7 by omega)
        exact ⟨a,ha,b,hb,Ne.symm hab,hau,haw,hbu,hbw,hxa,hyb⟩
    have hnx : x≠a ∧ x≠b := ⟨fun h => hxP (h ▸ ha),fun h => hxP (h ▸ hb)⟩
    have hny : y≠a ∧ y≠b := ⟨fun h => hyP (h ▸ ha),fun h => hyP (h ▸ hb)⟩
    have hS : [x,a,y,b]⊆C := by simpa using And.intro hx (And.intro (hPC ha) (And.intro hy (hPC hb)))
    have hn' : ([x,a,y,b] : List (Fin 226)).Nodup := by simp [hxy,hab,hnx.1,hnx.2,Ne.symm hny.1,hny.2]
    have xp : [x,a]⊆C := by simpa using And.intro hx (hPC ha)
    have yp : [y,b]⊆C := by simpa using And.intro hy (hPC hb)
    have hxa' := cut_dom15 G hn hp hB no15 (ind_pair G hnx.1 hxa) xp (Or.inl rfl) hZL
    have hyb' := cut_dom15 G hn hp hB no15 (ind_pair G hny.2 hyb) yp (Or.inl rfl) hZL
    change 14≤(colorGraph c hs i).cross [x,a] Z at hxa'
    change 14≤(colorGraph c hs i).cross [y,b] Z at hyb'
    have hsum := (colorGraph c hs i).cross_append_left [x,a] [y,b] Z
    change (colorGraph c hs i).cross [x,a,y,b] Z=_ at hsum
    have hr : [u,w].Nodup := by simp [huw]
    have haway : ∀ z∈[u,w],z∉[x,a,y,b] := by
      intro z hz
      have hxu : x≠u := fun h => hxP (h ▸ huP)
      have hxw : x≠w := fun h => hxP (h ▸ hwP)
      have hyu : y≠u := fun h => hyP (h ▸ huP)
      have hyw : y≠w := fun h => hyP (h ▸ hwP)
      simp at hz ⊢
      grind
    have hPab := hP.2 _ ha _ hb hab
    have hq : 4≤(colorGraph c hs i).edges2 [x,a,y,b] ∨ ((colorGraph c hs i).adj x y=false ∧ (colorGraph c hs i).adj y a=false) := by
      have hax := ((colorGraph c hs i).symm _ _).trans hxa
      have hby := ((colorGraph c hs i).symm _ _).trans hyb
      have hPba := ((colorGraph c hs i).symm _ _).trans hPab
      cases h1 : (colorGraph c hs i).adj x y <;> cases h2 : (colorGraph c hs i).adj x b <;> cases h3 : (colorGraph c hs i).adj y a
      all_goals
        have hyx := ((colorGraph c hs i).symm y x).trans h1
        have hbx := ((colorGraph c hs i).symm b x).trans h2
        have hay := ((colorGraph c hs i).symm a y).trans h3
        simp [Graph.edges2,Graph.cross,Graph.deg,(colorGraph c hs i).loopless,hxa,hax,hyb,hby,hPab,hPba,h1,h2,h3,hyx,hbx,hay]
    have hbound : (colorGraph c hs i).cross [u,w] S≤31 := by
      rcases hq with hq|⟨hxy0,hya⟩
      · have ht := slack_pair_bound G hCN hp hCL hDC hCut hn' hS hr
          (show [u,w]⊆diff C [x,a,y,b] from fun z hz =>
            mem_diff.mpr ⟨(show [u,w]⊆C from by simpa using And.intro (hPC huP) (hPC hwP)) hz,haway z hz⟩)
          (by simp only [List.length_cons,List.length_nil]; omega)
        simpa using ht
      · have hI' := ind_triple G hxy hnx.1 hny.1 hxy0 hxa hya
        have hU : [x,y,a]⊆C := by simpa using And.intro hx (And.intro hy (hPC ha))
        have hz := cut_dom15 G hn hp hB no15 hI' hU (Or.inr rfl) hZL
        change 28≤(colorGraph c hs i).cross [x,y,a] Z at hz
        have ht := slack_pair_bound G hCN hp hCL hDC hCut hI'.1 hU hr
          (show [u,w]⊆diff C [x,y,a] from fun z hz =>
            mem_diff.mpr ⟨(show [u,w]⊆C from by simpa using And.intro (hPC huP) (hPC hwP)) hz,
              fun h => haway z hz (by simp at h ⊢; grind)⟩)
          (by rw [edges2_ind G hI']; simp only [List.length_cons,List.length_nil]; omega)
        simpa using ht
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hbound
    omega
  have heP : (colorGraph c hs i).cross P S≤211 := by
    by_cases h : ∃ w∈P,16≤(colorGraph c hs i).deg S w
    · obtain ⟨w,hw,hwd⟩ := h
      have hPn := hP.1
      have he := (colorGraph c hs i).cross_le_of_deg (P.erase w) S 15 (fun u hu => by
        have huP := List.erase_sublist.subset hu
        have huw : u≠w := fun he => hPn.not_mem_erase (he ▸ hu)
        have hh := pairBound u w huP hw huw
        omega)
      have hwmax : (colorGraph c hs i).deg S w≤16 := by
        have hne : 0<(P.erase w).length := by rw [List.length_erase_of_mem hw,hPL]; decide
        obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp hne
        have huP := List.erase_sublist.subset hu
        have huw : u≠w := fun he => hPn.not_mem_erase (he ▸ hu)
        have hh := pairBound u w huP hw huw
        have huD := hDC u (hPC huP)
        omega
      rw [List.length_erase_of_mem hw,hPL] at he
      have hm := (colorGraph c hs i).cross_perm_left (List.perm_cons_erase hw) S
      rw [Graph.cross_cons] at hm
      omega
    · have he := (colorGraph c hs i).cross_le_of_deg P S 15 (fun w hw => by
        have hh : ¬16≤(colorGraph c hs i).deg S w := fun hd => h ⟨w,hw,hd⟩
        omega)
      rw [hPL] at he
      omega
  exact ⟨P,hP,hPS,hPL,hvP,heP⟩

include hb in
theorem f44_two_cliques {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=44) (hE : (colorGraph c hs i).edges2 S≤680)
    (hD : ∀ x∈S,15≤(colorGraph c hs i).deg S x) :
    ∃ P R : List (Fin 226), Clique G P ∧ Clique G R ∧ P⊆S ∧ R⊆S ∧
      P.length=14 ∧ R.length=14 ∧ (∀ x∈P,x∉R) := by
  by_cases h : ∃ v∈S,(colorGraph c hs i).deg S v=15 ∧ SplitCentre G S v
  · obtain ⟨v,hv,hd,A,B,hA,hBc,hAL,hBL,hab⟩ := h
    have hAB : A++B⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp (hab.mem_iff.mp hz)).1
    have hABn := hab.nodup_iff.mpr ((List.filter_sublist ..).nodup hn)
    exact ⟨A,B,hA,hBc,fun _ hz => hAB (List.mem_append.mpr (Or.inl hz)),
      fun _ hz => hAB (List.mem_append.mpr (Or.inr hz)),hAL,hBL,
      fun z hz₁ hz₂ => (List.nodup_append.mp hABn).2.2 z hz₁ z hz₂ rfl⟩
  have someRegular {T : List (Fin 226)} (hTn : T.Nodup) (hTS : T⊆S) (hTL : 21≤T.length) :
      ∃ v∈T,(colorGraph c hs i).deg S v=15 := by
    apply Classical.byContradiction
    intro hno
    have hd : ∀ w∈T,16≤(colorGraph c hs i).deg S w := fun w hw => by
      have h := hD w (hTS hw)
      have hh : (colorGraph c hs i).deg S w≠15 := fun e => hno ⟨w,hw,e⟩
      omega
    have hh := spend_of_excess G hn (show (colorGraph c hs i).edges2 S≤(15:Int)*S.length+20 by omega) hD hTn hTS
    change (colorGraph c hs i).cross T S≤15*(T.length : Int)+20 at hh
    have he := (colorGraph c hs i).cross_ge_of_deg T S 16 hd
    omega
  obtain ⟨v,hv,hvd⟩ := someRegular hn (fun _ hx => hx) (by omega)
  obtain ⟨P,hP,hPS,hPL,hvP,heP⟩ := f44_non_split_good14 hs hb i hc hn hSH hB hL hE hD
    hv hvd (fun h' => h ⟨v,hv,hvd,h'⟩)
  let T := diff S P
  have hTL := diff_len hn hP.1 hPS
  change T.length+P.length=S.length at hTL
  have hTL' : 21≤T.length := by omega
  obtain ⟨w,hw,hwd⟩ := someRegular (diff_nodup hn) (show T⊆S from diff_sub) hTL'
  obtain ⟨hwS,hwP⟩ := mem_diff.mp hw
  obtain ⟨R,hR,hRS,hRL,hwR,_⟩ := f44_non_split_good14 hs hb i hc hn hSH hB hL hE hD
    hwS hwd (fun h' => h ⟨w,hwS,hwd,h'⟩)
  have heq : ¬P~R := fun h => hwP (h.mem_iff.mpr hwR)
  refine ⟨P,R,hP,hR,hPS,hRS,hPL,hRL,?_⟩
  intro z hzP hzR
  apply heq
  have he' := (colorGraph c hs i).cross_perm_left (List.perm_cons_erase hzP) S
  rw [Graph.cross_cons] at he'
  have hf := (colorGraph c hs i).cross_ge_of_deg (P.erase z) S 15 (fun x hx => hD x (hPS (List.erase_sublist.subset hx)))
  rw [List.length_erase_of_mem hzP,hPL] at hf
  exact clique14_shared_low_forces_perm hs hb i hc hSH hP hR hPS hRS hPL hRL
    hzP hzR (by omega)

include hb in
theorem f44_nonedges_hit_clique {S P R : List (Fin 226)}
    (hB : (colorGraph c hs i).Bound S 3)
    (hP : Clique G P) (hR : Clique G R) (hPS : P⊆S) (hRS : R⊆S)
    (hPL : P.length=14) (hRL : R.length=14) (hPR : ∀ w∈P,w∉R)
    {x y : Fin 226} (hx : x∈S) (hy : y∈S) (hne : x≠y)
    (hxP : x∉P) (hyP : y∉P) (hxR : x∉R) (hyR : y∉R) (hxy : (colorGraph c hs i).adj x y=false) :
    11≤(colorGraph c hs i).deg P x+(colorGraph c hs i).deg P y ∨ 11≤(colorGraph c hs i).deg R x+(colorGraph c hs i).deg R y := by
  let A := (colorGraph c hs i).outside P [x,y]
  let B := (colorGraph c hs i).outside R [x,y]
  apply Classical.byContradiction
  intro hNo
  have pLow : (colorGraph c hs i).deg P x+(colorGraph c hs i).deg P y≤10 := by
    by_cases h : 11≤(colorGraph c hs i).deg P x+(colorGraph c hs i).deg P y
    · exact False.elim (hNo (Or.inl h))
    · omega
  have rLow : (colorGraph c hs i).deg R x+(colorGraph c hs i).deg R y≤10 := by
    by_cases h : 11≤(colorGraph c hs i).deg R x+(colorGraph c hs i).deg R y
    · exact False.elim (hNo (Or.inr h))
    · omega
  have low {Q : List (Fin 226)} (hQL : Q.length=14) (hxQ : x∉Q) (hyQ : y∉Q)
      (hd : (colorGraph c hs i).deg Q x+(colorGraph c hs i).deg Q y≤10) : 4≤((colorGraph c hs i).outside Q [x,y]).length := by
    have hh := outside_shore_lower G (K:=Q) (I:=[x,y]) (fun z hz h' => by
      simp at h'
      rcases h' with rfl|rfl
      · exact hxQ hz
      · exact hyQ hz)
    rw [hQL] at hh
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hh
    omega
  have hAL : 4≤A.length := low hPL hxP hyP pLow
  have hBL : 4≤B.length := low hRL hxR hyR rLow
  have hn := List.nodup_append.mpr ⟨hP.1,hR.1,fun x hx y hy h => hPR x hx (h ▸ hy)⟩
  have hu := color_tur_cap_general hs hb i hn 1
  have hlen : (P++R).length=28 := by simp [hPL,hRL]
  rw [hlen] at hu
  have hh := edges2_partition G (List.Perm.refl (P++R))
  rw [clique_edges14 G hP hPL,clique_edges14 G hR hRL] at hh
  have hcap : (colorGraph c hs i).cross P R≤14 := by omega
  have hAn : A.Nodup := (List.filter_sublist ..).nodup hP.1
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hR.1
  have hAP : A⊆P := (List.filter_sublist ..).subset
  have hBR : B⊆R := (List.filter_sublist ..).subset
  have hgap : ∃ a∈A,∃ b∈B,(colorGraph c hs i).adj a b=false := by
    apply Classical.byContradiction
    intro hno
    have hlo := (colorGraph c hs i).cross_ge_of_deg A B 4 (fun a ha => by
      have hf : B.filter ((colorGraph c hs i).adj a)=B := List.filter_eq_self.mpr (fun b hb => by
        cases hh : (colorGraph c hs i).adj a b
        · exact False.elim (hno ⟨a,ha,b,hb,hh⟩)
        · rfl)
      change 4≤(B.filter ((colorGraph c hs i).adj a)).length
      simpa only [hf] using hBL)
    have h1 := cross_slack_mono G (R:=B) hAn hP.1 hAP (d:=0) (fun _ _ => Nat.zero_le _)
    have h2 := cross_slack_mono G (R:=P) hBn hR.1 hBR (d:=0) (fun _ _ => Nat.zero_le _)
    have he1 : (colorGraph c hs i).cross A B≤(colorGraph c hs i).cross P B := by simpa using h1
    have he2 : (colorGraph c hs i).cross B P≤(colorGraph c hs i).cross R P := by simpa using h2
    rw [(colorGraph c hs i).cross_sym B P,(colorGraph c hs i).cross_sym R P] at he2
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := hgap
  have hae := (colorGraph c hs i).outside_mem.mp ha
  have hbe := (colorGraph c hs i).outside_mem.mp hb
  have hneab : a≠b := fun h => hPR a (hAP ha) (h ▸ hBR hb)
  have hind := (colorGraph c hs i).ind_append (ind_pair G hne hxy) (ind_pair G hneab hab)
    (by intro w hw h; simp at h; rcases h with rfl|rfl
        · exact hae.2.1 hw
        · exact hbe.2.1 hw)
    (by intro w hw z hz; simp at hz; rcases hz with rfl|rfl
        · exact hae.2.2 w hw
        · exact hbe.2.2 w hw)
  have he := hB ([x,y]++[a,b]) (by simpa using And.intro hx (And.intro hy
    (And.intro (hPS (hAP ha)) (hRS (hBR hb))))) hind
  simp at he

include hb in
theorem f44_good14_external {H S P : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=44)
    (hD : ∀ z∈S,15≤(colorGraph c hs i).deg S z)
    (hP : Clique G P) (hPS : P⊆S) (hPL : P.length=14) (he : (colorGraph c hs i).cross P S≤211)
    {x : Fin 226} (hx : x∈S) (hxP : x∉P) :
    ((colorGraph c hs i).deg P x : Int)≤((colorGraph c hs i).deg S x : Int)-13 := by
  let T := (colorGraph c hs i).outside P [x]
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hP.1
  have hTP : T⊆P := (List.filter_sublist ..).subset
  have hxD := ext_clique14_H91 hs hb i hc hP hPL (fun _ hz => hSH (hPS hz)) (hSH hx) hxP
  have ht := one_candidates G hxP
  change T.length+(colorGraph c hs i).deg P x=P.length at ht
  have hreg : ∃ y∈T,(colorGraph c hs i).deg S y=15 := by
    apply Classical.byContradiction
    intro hno
    have hu : ∀ z∈T,16≤(colorGraph c hs i).deg S z := fun z hz => by
      have hh := hD z (hPS (hTP hz))
      have hh' : (colorGraph c hs i).deg S z≠15 := fun h => hno ⟨z,hz,h⟩
      omega
    have hcross := (colorGraph c hs i).cross_ge_of_deg T S 16 hu
    have hs' := cross_slack_mono G (R:=S) hTn hP.1 hTP (d:=15)
      (fun z hz => hD z (hPS hz))
    omega
  obtain ⟨y,hy,hyd⟩ := hreg
  obtain ⟨hyP,hyx,hy0⟩ := (colorGraph c hs i).outside_mem.mp hy
  have hne : x≠y := fun e => hxP (e ▸ hyP)
  have no15 : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
  have hh := bound_common15 G hn hB no15 hx (hPS hyP) hne (hy0 x (by simp))
  have hsub : P.filter ((colorGraph c hs i).adj x)⊆S.filter (fun z => (colorGraph c hs i).adj x z && (colorGraph c hs i).adj y z) := by
    intro z hz
    obtain ⟨hzP,hxz⟩ := List.mem_filter.mp hz
    have hyz : y≠z := by intro h; subst z; have hf := hy0 x (by simp); rw [hf] at hxz; contradiction
    exact List.mem_filter.mpr ⟨hPS hzP,by simp [hxz,hP.2 _ hyP _ hzP hyz]⟩
  have hdeg := ((List.filter_sublist ..).nodup hP.1).length_le_of_subset hsub
  change (colorGraph c hs i).deg P x≤_ at hdeg
  omega

end GoodClique
#print axioms cover_two_of_no_triple
#print axioms f44_non_split_good14
#print axioms f44_two_cliques
#print axioms f44_nonedges_hit_clique
#print axioms f44_good14_external
end EG617R15Last
