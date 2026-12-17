import R9IndexedShell
import R9M57SameHub
import R9M56Hub

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

private theorem incidencePairSum (es : List E9)
    (ord : ∀ p∈es,p.1.val<p.2.val) :
    sumOn (fun a=>(Int.ofNat ((es.filter (incident9 a)).length))) verts9=2*es.length := by
  let pass (a : Fin 9) (p : E9) := incident9 a p
  have E : sumOn (fun a=>((es.filter (pass a)).length:Int)) verts9=
      sumOn (fun p=>sumOn (fun a=>if pass a p then (1:Int) else 0) verts9) es := by
    have H := sumOn_eq_of_mem
      (fun a=>((es.filter (pass a)).length:Int))
      (fun a=>sumOn (fun p=>if pass a p then (1:Int) else 0) es) verts9
      (fun a _=>(sumOn_mark (pass a) es).symm)
    exact H.trans (sumOn_comm (fun a p=>if pass a p then (1:Int) else 0) verts9 es)
  change sumOn (fun a=>((es.filter (pass a)).length:Int)) verts9=_
  rw [E]
  have two (p : E9) (hp : p∈es) :
      sumOn (fun a=>if pass a p then (1:Int) else 0) verts9=2 := by
    change sumOn (fun a=>mark (pass a p)) verts9=2
    rw [sumOn_mark]
    have pn : p.1≠p.2 := by
      intro eq
      have h := ord p hp
      rw [eq] at h
      omega
    have nd : (verts9.filter (fun a=>pass a p)).Nodup :=
      (List.filter_sublist ..).nodup (List.nodup_finRange 9)
    have pair : (verts9.filter (fun a=>pass a p))~[p.1,p.2] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp [pn])).mpr
      intro a
      simp [pass,incident9,verts9]
    rw [pair.length_eq]
    rfl
  rw [sumOn_eq_of_mem _ (fun _=>2) es two]
  have hh (l : List E9) : sumOn (fun _=>2) l=2*(l.length:Int) := by
    induction l with
    | nil => simp [sumOn]
    | cons a t ih =>
      change 2+sumOn (fun _=>2) t=2*((t.length+1:Nat):Int)
      rw [ih]
      omega
  exact hh es

theorem indexedEdgeCount (F : Graph V) (T : List V) (n9 : T.length=9) :
    F.edges2 T=2*((indexedEdges9 F T n9).length:Int) := by
  let es := indexedEdges9 F T n9
  have S := incidencePairSum es (fun p m=>(memAllEdges9 _ _).mp (List.mem_filter.mp m).1)
  have L := sumOn_eq_of_mem (fun a=>(F.deg T (at9 T n9 a):Int))
    (fun a=>((es.filter (incident9 a)).length:Int)) verts9
    (fun a _=>by rw [degreeAt9 F T n9 a])
  have A : F.edges2 T=sumOn (fun a=>(F.deg T (at9 T n9 a):Int)) verts9 := by
    change sumOn (fun a=>(F.deg T a:Int)) T=_
    calc
      _ = sumOn (fun a=>(F.deg T a:Int)) (verts9.map (at9 T n9)) :=
        congrArg (sumOn (fun a=>(F.deg T a:Int))) (mapAt9 T n9).symm
      _ = _ := by simp [sumOn,List.map_map,Function.comp_def]
  exact A.trans (L.trans S)

theorem powers9_complete {Z X : List (Fin 9)} (sb : Z.Sublist X) : Z∈powers9 X := by
  induction sb with
  | slnil => simp [powers9]
  | @cons l r a s ih => exact List.mem_append_left _ ih
  | @cons_cons l r a s ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨l,ih,rfl⟩)

theorem actualColumnOK57 {G : Graph V} {N W T : List V} (C : TerminalIncidence G N W)
    (tp : T~N) (dis : ∀ a∈N,a∉W) (n9 : T.length=9) {f : Nat} (fen : (complement G).edges2 N=2*(f:Int))
    (w : V) (wW : w∈W) :
    let q := T.map (G.deg W)
    let es := indexedEdges9 (complement G) T n9
    let col := verts9.filter (fun a=>G.adj w (at9 T n9 a))
    col∈powers9 (posRows9 q) ∧ columnOK9 f (triList9 es) col=true := by
  let q := T.map (G.deg W)
  let es := indexedEdges9 (complement G) T n9
  let col := verts9.filter (fun a=>G.adj w (at9 T n9 a))
  have sub : col.Sublist (posRows9 q) := by
    apply filterSubOfImp
    intro a _ h
    change decide (0<weight9 q a)=true
    rw [weightAt9 T n9 (G.deg W) a]
    have P := (G.symm _ _).trans h
    have H : 0<G.deg W (at9 T n9 a) := List.length_pos_iff_exists_mem.mpr
      ⟨w,List.mem_filter.mpr ⟨wW,P⟩⟩
    exact decide_eq_true H
  have len : col.length=G.deg N w := by
    have P := ((tp.filter (G.adj w))).length_eq
    change G.deg T w=G.deg N w at P
    rw [←P]
    unfold Graph.deg
    rw [←mapAt9 T n9,List.filter_map,List.length_map]
    rfl
  have colcap := C.colAtMost w wW
  rw [fen,←len] at colcap
  have lc : col.length≤f-6 := by omega
  refine ⟨powers9_complete sub,?_⟩
  simp only [columnOK9,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨lc,?_⟩
  intro p hp
  obtain ⟨⟨a,b⟩,ab,p'⟩ := List.mem_flatMap.mp hp
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp p'
  subst p
  have Eab : (complement G).adj (at9 T n9 a) (at9 T n9 b)=true := (List.mem_filter.mp ab).2
  obtain ⟨hd0,hd1⟩ := List.mem_filter.mp hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hd1
  obtain ⟨⟨_,hAd⟩,hBd⟩ := hd1
  have eAd := (indexedEdge9 (complement G) T n9 a d).symm.trans hAd
  have eBd := (indexedEdge9 (complement G) T n9 b d).symm.trans hBd
  apply Classical.byContradiction
  intro absent
  let J := [at9 T n9 a,at9 T n9 b,at9 T n9 d]
  have JN : J⊆N := by
    simpa [J] using (And.intro (tp.subset (at9_mem T n9 a))
      (And.intro (tp.subset (at9_mem T n9 b)) (tp.subset (at9_mem T n9 d))))
  have ind : G.Ind J := distinctShellTriangle G Eab eAd eBd
  have X := C.rowTripleCover J JN ind rfl
  have outside : ∀ x∈J,G.adj x w=false := by
    intro x h
    have k (t : Fin 9) (m : t∉col) : G.adj (at9 T n9 t) w=false := by
      cases h : G.adj (at9 T n9 t) w
      · rfl
      · exact False.elim (m (List.mem_filter.mpr ⟨List.mem_finRange t,(G.symm _ _).trans h⟩))
    simp only [J,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact k a (fun h=>absent (Or.inl h))
    · exact k b (fun h=>absent (Or.inr (Or.inl h)))
    · exact k d (fun h=>absent (Or.inr (Or.inr h)))
  have out : w∉J := by
    intro h
    exact dis w (JN h) wW
  have H : w∈G.outside W J := G.outside_mem.mpr ⟨wW,out,outside⟩
  rw [X] at H
  exact List.not_mem_nil H

end EG617R9Work
#print axioms EG617R9Work.indexedEdgeCount
#print axioms EG617R9Work.actualColumnOK57

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W T : List V}

theorem indexedCrossByWeight (T : List V) (n9 : T.length=9) (W : List V)
    (G : Graph V) (U : List (Fin 9)) :
    G.cross (U.map (at9 T n9)) W=((U.map (weight9 (T.map (G.deg W)))).sum:Int) := by
  induction U with
  | nil => simp [G.cross_nil_left]
  | cons a t ih =>
    rw [List.map_cons,G.cross_cons,ih,List.map_cons,List.sum_cons,Int.natCast_add,weightAt9]

theorem actual57_notRejected (C : TerminalIncidence G N W) (tp : T~N)
    (dis : ∀ a∈N,a∉W) (n9 : T.length=9) {f : Nat} (fen : (complement G).edges2 N=2*(f:Int)) :
    rejectsShell57 f (T.map (G.deg W)) (indexedEdges9 (complement G) T n9)=false := by
  let q := T.map (G.deg W)
  let es := indexedEdges9 (complement G) T n9
  change rejectsShell57 f q es=false
  cases h : rejectsShell57 f q es
  · rfl
  · unfold rejectsShell57 at h
    split at h
    · contradiction
    · rename_i d hd
      let U := dualSlice d.mask
      let Other := verts9.filter (fun a=>!U.contains a)
      let tris := triList9 es
      have hh := Bool.and_eq_true_iff.mp h
      have numerical : q.sum<16*d.lower+(U.map (weight9 q)).sum := of_decide_eq_true hh.2
      have all := List.all_eq_true.mp hh.1
      have dcol (w : V) (wW : w∈W) : d.lower≤G.deg (Other.map (at9 T n9)) w := by
        let col := verts9.filter (fun a=>G.adj w (at9 T n9 a))
        have AA : col∈powers9 (posRows9 q) ∧ columnOK9 f tris col=true :=
          actualColumnOK57 C tp dis n9 fen w wW
        have dd := all col AA.1
        change (!columnOK9 f tris col || decide (d.lower≤(col.filter (fun a=>decide (a∉U))).length))=true at dd
        rw [AA.2] at dd
        have low : d.lower≤(col.filter (fun a=>decide (a∉U))).length := by simpa using dd
        have eq : G.deg (Other.map (at9 T n9)) w=(col.filter (fun a=>decide (a∉U))).length := by
          unfold Graph.deg
          rw [List.filter_map,List.length_map]
          unfold Other col
          rw [List.filter_filter,List.filter_filter]
          apply congrArg List.length
          apply List.filter_congr
          intro a _
          by_cases aa : a∈U <;> simp [aa]
        rwa [eq]
      have recv := G.cross_ge_of_deg W (Other.map (at9 T n9)) d.lower dcol
      rw [C.coreSize,G.cross_sym] at recv
      have Uself : verts9.filter (fun x=>U.contains x)=U := by
        unfold U dualSlice
        apply List.filter_congr
        intro a _
        simp [verts9]
      have perm : U++Other~verts9 := by
        have P := List.filter_append_perm (fun x=>U.contains x) verts9
        rw [Uself] at P
        exact P
      have P := G.cross_perm_left (perm.map (at9 T n9)) W
      rw [List.map_append,G.cross_append_left,mapAt9 T n9,indexedCrossByWeight T n9 W G U] at P
      have total : G.cross T W=(q.sum:Int) := sumOn_natCast_local _ _
      change ((U.map (weight9 q)).sum:Int)+G.cross (Other.map (at9 T n9)) W=G.cross T W at P
      rw [total] at P
      omega

theorem actualShell57 (C : TerminalIncidence G N W) (tp : T~N)
    (dis : ∀ a∈N,a∉W) (n9 : T.length=9) {f : Nat}
    (loc : T.map (G.deg W)∈(boundedProfiles 9 (f+12) 16).filter (scalarM56 f))
    (fen : (complement G).edges2 N=2*(f:Int)) :
    (T.map (G.deg W),indexedEdges9 (complement G) T n9)∈finalShell57 f := by
  let q := T.map (G.deg W)
  let F := complement G
  let es := indexedEdges9 F T n9
  have P₁ := indexedSublistOfCompatible F T n9 (G.deg W) (fun a ha b hb e=>
    colDegreeCompatibility C dis (tp.subset ha) (tp.subset hb) e)
  have Pe := indexedEdgeCount F T n9
  rw [F.edges2_perm tp] at Pe
  change F.edges2 N=2*(f:Int) at fen
  change F.edges2 N=2*(es.length:Int) at Pe
  have len : es.length=f := by omega
  have P₂ := pickEdges_complete P₁
  change es∈pickEdges es.length (possible9 q) at P₂
  rw [len] at P₂
  have caps : passesShell9 q es=true := by
    unfold passesShell9
    apply List.all_eq_true.mpr
    intro a _
    have D : F.deg T (at9 T n9 a)≤G.deg W (at9 T n9 a) := by
      have E : F.deg T (at9 T n9 a)=F.deg N (at9 T n9 a) := (tp.filter _).length_eq
      rw [E]
      exact C.row _ (tp.subset (at9_mem T n9 _))
    exact decide_eq_true (by rwa [degreeAt9 F T n9 a,weightAt9])
  refine List.mem_filter.mpr ⟨?_,by
    change (!rejectsShell57 f (T.map (G.deg W)) (indexedEdges9 (complement G) T n9))=true
    rw [actual57_notRejected C tp dis n9 fen]
    rfl⟩
  apply List.mem_flatMap.mpr
  exact ⟨q,loc,List.mem_map.mpr ⟨es,List.mem_filter.mpr ⟨P₂,caps⟩,rfl⟩⟩

end EG617R9Work
#print axioms EG617R9Work.actual57_notRejected
#print axioms EG617R9Work.actualShell57
