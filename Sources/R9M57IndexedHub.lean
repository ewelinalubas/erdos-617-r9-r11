import R9M57IncidenceDual
import R9M56Complete
import R9M57Hubs

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

private theorem hub57Weights (k : Fin 3) (a : Fin 9) :
    weight9 (hub57Q (k.val+4)) a =
      if a.val<2 then 6 else if a.val<2+(k.val+4) then 2 else 0 := by
  have H : ∀ k : Fin 3, ∀ a : Fin 9, weight9 (hub57Q (k.val+4)) a =
      if a.val<2 then 6 else if a.val<2+(k.val+4) then 2 else 0 := by decide +kernel
  exact H k a

private theorem hub57EdgesYes (k : Fin 3) (a : Fin 9) :
    2≤a.val → a.val<2+(k.val+4) →
      edge9 (hub57Edges (k.val+4)) 0 a=true ∧ edge9 (hub57Edges (k.val+4)) 1 a=true := by
  have H : ∀ k : Fin 3, ∀ a : Fin 9, 2≤a.val → a.val<2+(k.val+4) →
      edge9 (hub57Edges (k.val+4)) 0 a=true ∧ edge9 (hub57Edges (k.val+4)) 1 a=true := by
    decide +kernel
  exact H k a

variable {V : Type} [DecidableEq V] {G : Graph V} {N W T : List V}

theorem excludeIndexedHub57 (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    (level : (complement G).edges2 W=114) (tp : T~N) (n9 : T.length=9) (k : Fin 3)
    (data : (T.map (G.deg W),indexedEdges9 (complement G) T n9)=
      (hub57Q (k.val+4),hub57Edges (k.val+4))) : False := by
  let F := complement G
  let point := at9 T n9
  let u := point 0
  let v := point 1
  let L := verts9.filter (fun a=>decide (2≤a.val ∧ a.val<2+(k.val+4)))
  let leaves := L.map point
  have qu := congrArg Prod.fst data
  have Eu := congrArg Prod.snd data
  change T.map (G.deg W)=hub57Q (k.val+4) at qu
  change indexedEdges9 F T n9=hub57Edges (k.val+4) at Eu
  have Wt (a : Fin 9) : G.deg W (point a) =
      if a.val<2 then 6 else if a.val<2+(k.val+4) then 2 else 0 := by
    have H := weightAt9 T n9 (G.deg W) a
    rw [qu,hub57Weights] at H
    exact H.symm
  have un : u∈N := tp.subset (at9_mem T n9 0)
  have vn : v∈N := tp.subset (at9_mem T n9 1)
  have u6 : G.deg W u=6 := by simpa [u] using Wt 0
  have v6 : G.deg W v=6 := by simpa [v] using Wt 1
  have Ldef (a : Fin 9) : a∈L ↔ 2≤a.val ∧ a.val<2+(k.val+4) := by
    simp [L,verts9]
  have some : leaves≠[] := by
    intro eq
    have two : (2:Fin 9)∈L := (Ldef 2).mpr ⟨by decide,by omega⟩
    have T : point 2∈leaves := List.mem_map.mpr ⟨2,two,rfl⟩
    rw [eq] at T
    exact List.not_mem_nil T
  have sub : leaves⊆N := fun _ h=>by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact tp.subset (at9_mem T n9 a)
  have leaf2 (a : V) (al : a∈leaves) : G.deg W a=2 := by
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp al
    obtain ⟨l,r⟩ := (Ldef b).mp h
    have X := Wt b
    rw [ite_eq_right (by omega : ¬b.val<2),ite_eq_left r] at X
    exact X
  have edges (a : V) (al : a∈leaves) : F.adj u a=true ∧ F.adj v a=true := by
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp al
    obtain ⟨l,r⟩ := (Ldef b).mp h
    have M := hub57EdgesYes k b l r
    have U := indexedEdge9 F T n9 0 b
    have V := indexedEdge9 F T n9 1 b
    rw [Eu] at U V
    exact ⟨U.symm.trans M.1,V.symm.trans M.2⟩
  have support (x : V) (xn : x∈N) (nz : 0<G.deg W x) : x=u ∨ x=v ∨ x∈leaves := by
    have ht : x∈T := tp.symm.subset xn
    rw [←mapAt9 T n9] at ht
    obtain ⟨a,h,eq⟩ := List.mem_map.mp ht
    subst x
    have H := Wt a
    by_cases sm : a.val<2
    · have h : a.val=0 ∨ a.val=1 := by omega
      rcases h with z|o
      · exact Or.inl (congrArg point (Fin.ext z))
      · exact Or.inr (Or.inl (congrArg point (Fin.ext o)))
    · have inB : a.val<2+(k.val+4) := by
        by_cases no : a.val<2+(k.val+4)
        · exact no
        · rw [ite_eq_right sm,ite_eq_right no] at H
          change 0<G.deg W (point a) at nz
          rw [H] at nz
          omega
      exact Or.inr (Or.inr (List.mem_map.mpr ⟨a,(Ldef a).mpr ⟨by omega,inB⟩,rfl⟩))
  exact no57Hubs C dis level u v un vn u6 v6 leaves some sub leaf2
    (fun a al=>(edges a al).1) (fun a al=>(edges a al).2) support

end EG617R9Work
#print axioms EG617R9Work.excludeIndexedHub57
