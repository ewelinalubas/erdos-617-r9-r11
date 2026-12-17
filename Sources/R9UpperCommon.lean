import R9MappedTerminal

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def weight (G : Graph V) (S : List V) (x : V) : Nat := G.deg S x - 9
def charge (w : V → Nat) (T : List V) : Nat := (T.map w).sum
def part (Q A : List V) : List V := Q.filter (fun x => A.contains x)
def rest (Q A : List V) : List V := Q.filter (fun x => !A.contains x)

theorem part_mem {Q A : List V} {x : V} : x∈part Q A ↔ x∈Q ∧ x∈A := by simp [part]
theorem rest_mem {Q A : List V} {x : V} : x∈rest Q A ↔ x∈Q ∧ x∉A := by simp [rest]

theorem part_rest (Q A : List V) : part Q A ++ rest Q A ~ Q :=
  List.filter_append_perm .. 

theorem charge_le {w : V → Nat} {U T : List V} (un : U.Nodup) (tn : T.Nodup)
    (sub : U⊆T) : charge w U≤charge w T := by
  have E := ((Graph.subset_perm T U tn un sub).map w).sum_nat
  rw [List.map_append,List.sum_append_nat] at E
  unfold charge
  omega
  
theorem point_charge {w : V → Nat} {T : List V} (tn : T.Nodup) {x : V}
    (hx : x∈T) : w x≤charge w T := by
  have a := charge_le (w:=w) (U:=[x]) (by simp) tn (by simpa using hx)
  simpa [charge] using a

theorem charge_append (w : V → Nat) (X Y : List V) :
    charge w (X++Y)=charge w X+charge w Y := by simp [charge]

theorem charge_lb {w : V → Nat} (T : List V) (k : Nat) (h : ∀ x∈T,k≤w x) :
    T.length*k≤charge w T := by
  induction T with
  | nil => simp [charge]
  | cons a T ih =>
    have H := h a (by simp)
    have I := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.length_cons,Nat.succ_mul,charge,List.map_cons,List.sum_cons] at *
    omega

theorem choose_miss (G : Graph V) {S Q : List V} {x : V}
    (no9 : ∀ T : List V,T⊆S → Clique G T → T.length=9 → False)
    (qS : Q⊆S) (q8 : Q.length=8) (qc : Clique G Q) (hx : x∈S) (xn : x∉Q) :
    ∃ z∈Q,G.adj x z=false := by
  apply Classical.byContradiction
  intro err
  have all (z : V) (hz : z∈Q) : G.adj x z=true := by
    cases t : G.adj x z
    · exact False.elim (err ⟨z,hz,t⟩)
    · rfl
  apply no9 (x::Q) (fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hx) (fun h=>qS h)) _
    (by simp [q8])
  refine ⟨List.nodup_cons.mpr ⟨xn,qc.1⟩,?_⟩
  intro u hu v hv ne
  rcases List.mem_cons.mp hu with rfl|uQ <;> rcases List.mem_cons.mp hv with rfl|vQ
  · exact False.elim (ne rfl)
  · exact all _ vQ
  · exact (G.symm _ _).trans (all _ uQ)
  · exact qc.2 _ uQ _ vQ ne

theorem degree_mono (G : Graph V) {A B : List V} (an : A.Nodup) (sub : A⊆B) (v : V) :
    G.deg A v≤G.deg B v :=
  ((List.filter_sublist ..).nodup an).length_le_of_subset
    (fun _ hz=>List.mem_filter.mpr ⟨sub (List.mem_filter.mp hz).1,(List.mem_filter.mp hz).2⟩)

theorem clique_deg_upper (G : Graph V) {Q : List V} (qc : Clique G Q) {v : V} (hv : v∈Q) :
    G.deg Q v + 1 = Q.length := by
  have eq := List.perm_cons_erase hv
  have nd : (v::Q.erase v).Nodup := eq.nodup_iff.mp qc.1
  have all (w : V) (hw : w∈Q.erase v) : G.adj v w=true :=
    qc.2 v hv w (List.erase_sublist.subset hw) (fun e=>(List.nodup_cons.mp nd).1 (e.symm ▸ hw))
  have ee := (eq.filter (G.adj v)).length_eq
  simp only [List.filter_cons,G.loopless,Bool.false_eq_true,ite_false,List.filter_eq_self.mpr all] at ee
  change G.deg Q v = (Q.erase v).length at ee
  rw [ee,List.length_erase_of_mem hv]
  have p := List.length_pos_of_mem hv
  omega


theorem upper_charge_budget (G : Graph V) {S : List V}
    (size : S.length=26) (cap : G.edges2 S≤240) (minD : ∀ a∈S,9≤G.deg S a) :
    charge (weight G S) S≤6 := by
  have B (T : List V) (ts : T⊆S) :
      G.cross T S=9*(T.length:Int)+(charge (weight G S) T:Int) := by
    induction T with
    | nil => simp [G.cross_nil_left,charge]
    | cons a T ih =>
      rw [G.cross_cons,ih (fun u hu=>ts (by simp [hu]))]
      have h := minD a (ts (by simp))
      simp only [List.length_cons,charge,List.map_cons,List.sum_cons,Int.natCast_succ,
        Int.natCast_add,weight]
      omega
  have val := B S (fun _ z=>z)
  change G.edges2 S=9*(S.length:Int)+(charge (weight G S) S:Int) at val
  rw [size] at val
  omega

theorem exterior_capacity (G : Graph V) {S A T : List V}
    (aS : A⊆S) (tS : T⊆S) (tn : T.Nodup) (ac : Clique G A) (a8 : A.length=8)
    (dis : ∀ x∈T,x∉A) {v : V} (vA : v∈A) :
    G.deg T v≤2+weight G S v := by
  have sub : A++T⊆S := fun u hu=>(List.mem_append.mp hu).elim (fun h=>aS h) (fun h=>tS h)
  have nd : (A++T).Nodup := List.nodup_append.mpr ⟨ac.1,tn,fun x hx y hy d=>dis y hy (d ▸ hx)⟩
  have deg := degree_mono G nd sub v
  rw [G.deg_append] at deg
  have dA := clique_deg_upper G ac vA
  rw [a8] at dA
  unfold weight
  omega

theorem clique_reassign_cost (G : Graph V) {S A Q : List V}
    (aS : A⊆S) (qS : Q⊆S) (ac : Clique G A) (qc : Clique G Q)
    (a8 : A.length=8) (q8 : Q.length=8) {v : V} (vA : v∈A) (vQ : v∈Q) :
    6≤(part Q A).length+weight G S v := by
  let T := rest Q A
  have ts : T⊆S := fun u hu=>qS (rest_mem.mp hu).1
  have tn : T.Nodup := (List.filter_sublist ..).nodup qc.1
  have dis (u : V) (hu : u∈T) : u∉A := (rest_mem.mp hu).2
  have ext := exterior_capacity G aS ts tn ac a8 dis vA
  have all (u : V) (hu : u∈T) : G.adj v u=true :=
    qc.2 v vQ u (rest_mem.mp hu).1 (fun e=>dis u hu (e ▸ vA))
  have dl : G.deg T v=T.length := by
    unfold Graph.deg
    rw [List.filter_eq_self.mpr all]
  rw [dl] at ext
  have cnt := (part_rest Q A).length_eq
  rw [List.length_append,q8] at cnt
  change _+T.length=8 at cnt
  omega

theorem receiver_neighbours (G : Graph V) {Q A : List V} (qc : Clique G Q)
    {v : V} (vQ : v∈Q) (vA : v∉A) : (part Q A).length≤G.deg A v := by
  have sub : part Q A ⊆ A.filter (G.adj v) := by
    intro u hu
    obtain ⟨uq,ua⟩ := part_mem.mp hu
    exact List.mem_filter.mpr ⟨ua,qc.2 v vQ u uq (fun d=>vA (d.symm ▸ ua))⟩
  exact ((List.filter_sublist ..).nodup qc.1).length_le_of_subset sub

theorem light_cannot_switch (G : Graph V) {S A B Q : List V} {v : V}
    (aS : A⊆S) (bS : B⊆S) (_qS : Q⊆S) (ac : Clique G A) (bc : B.Nodup)
    (qc : Clique G Q) (a8 : A.length=8) (vA : v∈A) (vQ : v∈Q)
    (dis : ∀ x∈B,x∉A) (large : 6≤(part Q B).length) : 4≤weight G S v := by
  have N := receiver_neighbours G qc vQ (fun h=>dis v h vA)
  have ext := exterior_capacity G aS bS bc ac a8 dis vA
  omega

end EG617R9Upper

