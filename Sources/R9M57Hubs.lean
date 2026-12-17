import R9M57RowCovers

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W : List V}

/-- One or two distinct actual hub rows. The remaining support is on
two-point leaf rows, each giving an eight-cover with either hub. -/
theorem no57Hubs (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    (level : (complement G).edges2 W=114)
    (u v : V) (un : u∈N) (vn : v∈N)
    (u6 : G.deg W u=6) (v6 : G.deg W v=6)
    (leaves : List V) (someLeaf : leaves≠[]) (ln : leaves⊆N)
    (L2 : ∀ a∈leaves,G.deg W a=2)
    (ue : ∀ a∈leaves,(complement G).adj u a=true)
    (ve : ∀ a∈leaves,(complement G).adj v a=true)
    (onlyPos : ∀ a∈N,0<G.deg W a → a=u ∨ a=v ∨ a∈leaves) : False := by
  let F := complement G
  let P := RowSet G W u
  let Q := RowSet G W v
  have P6 : P.length=6 := u6
  have Q6 : Q.length=6 := v6
  have Pn : P.Nodup := (List.filter_sublist ..).nodup C.coreNodup
  have Qn : Q.Nodup := (List.filter_sublist ..).nodup C.coreNodup
  have PW : P⊆W := (List.filter_sublist ..).subset
  have QW : Q⊆W := (List.filter_sublist ..).subset
  have supports (w : V) (ww : w∈W) (hd : 7≤F.deg W w) :
      w∈P ∨ w∈Q ∨ ∃ a∈leaves,w∈RowSet G W a := by
    have e := C.col w ww
    have p : 0<(N.filter (G.adj w)).length := by
      change 0<G.deg N w
      change F.deg W w≤G.deg N w+6 at e
      omega
    obtain ⟨a,ma⟩ := List.length_pos_iff_exists_mem.mp p
    have en := List.mem_filter.mp ma
    have ad : G.adj a w=true := (G.symm _ _).trans en.2
    have aq : 0<G.deg W a := List.length_pos_iff_exists_mem.mpr ⟨w,List.mem_filter.mpr ⟨ww,ad⟩⟩
    have row : w∈RowSet G W a := List.mem_filter.mpr ⟨ww,ad⟩
    rcases onlyPos a en.1 aq with rfl|rfl|L
    · exact Or.inl row
    · exact Or.inr (Or.inl row)
    · exact Or.inr (Or.inr ⟨a,L,row⟩)
  have coversU (a : V) (al : a∈leaves) :
      (P++RowSet G W a).Nodup ∧ (P++RowSet G W a)⊆W ∧ Covers F W (P++RowSet G W a) :=
    row8Cover C dis un (ln al) (ue a al) (by rw [u6,L2 a al])
  have coversV (a : V) (al : a∈leaves) :
      (Q++RowSet G W a).Nodup ∧ (Q++RowSet G W a)⊆W ∧ Covers F W (Q++RowSet G W a) :=
    row8Cover C dis vn (ln al) (ve a al) (by rw [v6,L2 a al])
  by_cases equal : P~Q
  · apply no57SameHub F W P C.coreNodup C.coreSize P6 Pn PW C.coreTriangle C.coreAlpha C.coreMaxDeg level
    intro w wR hd
    obtain ⟨ww,wp⟩ := (residueIn W P w).mp wR
    have wq : w∉Q := fun h=>wp (equal.symm.subset h)
    rcases (supports w ww hd).resolve_left wp |>.resolve_left wq with ⟨a,al,wr⟩
    obtain ⟨nd,sub,cov⟩ := coversU a al
    exact ⟨RowSet G W a,cover2FromRows nd sub (L2 a al) C.coreNodup cov,wr⟩
  · obtain ⟨a,al⟩ := List.exists_mem_of_ne_nil leaves someLeaf
    let J := RowSet G W a
    let S₁ := P++J
    let S₂ := Q++J
    have J2 : J.length=2 := L2 a al
    obtain ⟨Un,Uw,uc⟩ := coversU a al
    obtain ⟨Vn,Vw,vc⟩ := coversV a al
    have Jn : J.Nodup := (List.nodup_append.mp Un).2.1
    have different : ∃ w∈S₁,w∉S₂ := by
      apply Classical.byContradiction
      intro none
      have sub : P⊆Q := by
        intro x hx
        have s : x∈S₁ := List.mem_append_left _ hx
        have t : x∈S₂ := Classical.byContradiction fun n=>none ⟨x,s,n⟩
        rcases List.mem_append.mp t with p|q
        · exact p
        · exact False.elim ((List.nodup_append.mp Un).2.2 x hx x q rfl)
      exact equal (subsetPermOfSameSize Pn Qn sub (P6.trans Q6.symm))
    have U8 : S₁.length=8 := by simp [S₁,P6,J2]
    have V8 : S₂.length=8 := by simp [S₂,Q6,J2]
    let I := S₁.filter (fun x=>S₂.contains x)
    let Z := W.filter (fun x=>!(S₁.contains x || S₂.contains x))
    have II (x : V) : x∈I ↔ x∈S₁ ∧ x∈S₂ := by simp [I]
    have ZZ (x : V) : x∈Z ↔ x∈W ∧ x∉S₁ ∧ x∉S₂ := by simp [Z]
    obtain ⟨i7,z7,rect,degree⟩ := cover57Geometry F W S₁ S₂ C.coreNodup C.coreSize
      Un Vn U8 V8 Uw Vw uc vc C.coreMaxDeg C.coreTriangle level J Jn J2
      (fun _ x=>List.mem_append_right _ x) (fun _ x=>List.mem_append_right _ x) different
    have Z7 : Z.length=7 := z7
    have J_I : J⊆I := fun _ h=>(II _).mpr ⟨List.mem_append_right _ h,List.mem_append_right _ h⟩
    have each (b : V) (bl : b∈leaves) : RowSet G W b~J := by
      obtain ⟨nd,sub,cov⟩ := coversU b bl
      let K := RowSet G W b
      have I_PK : I⊆P++K := by
        intro x xi
        apply Classical.byContradiction
        intro out
        have ZK : Z⊆K := by
          intro z zz
          have bw := (ZZ z).mp zz
          have xw := Uw ((II x).mp xi).1
          have H := (cov x xw z bw.1 (rect x xi z zz)).resolve_left out
          exact (List.mem_append.mp H).resolve_left (fun h=>bw.2.1 (List.mem_append_left _ h))
        have B := ((List.filter_sublist ..).nodup C.coreNodup : Z.Nodup).length_le_of_subset ZK
        have K2 : K.length=2 := L2 b bl
        change Z.length≤K.length at B
        rw [Z7,K2] at B
        omega
      have JK : J⊆K := by
        intro x h
        have e := I_PK (J_I h)
        have no : x∉P := fun a=>(List.nodup_append.mp Un).2.2 x a x h rfl
        exact (List.mem_append.mp e).resolve_left no
      exact (subsetPermOfSameSize Jn (List.nodup_append.mp nd).2.1 JK
        (J2.trans (L2 b bl).symm)).symm
    obtain ⟨w,wZ⟩ := List.length_pos_iff_exists_mem.mp (by rw [Z7]; decide : 0<Z.length)
    obtain ⟨ww,noS₁,noS₂⟩ := (ZZ w).mp wZ
    have wp : w∉P := fun h=>noS₁ (List.mem_append_left _ h)
    have wq : w∉Q := fun h=>noS₂ (List.mem_append_left _ h)
    obtain ⟨b,bl,bw⟩ := (supports w ww (degree w wZ)).resolve_left wp |>.resolve_left wq
    exact noS₁ (List.mem_append_right _ ((each b bl).subset bw))

end EG617R9Work
#print axioms EG617R9Work.no57Hubs
