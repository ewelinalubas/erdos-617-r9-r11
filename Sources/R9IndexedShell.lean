import R9ScalarGeneral
import R9M57ShellData

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def at9 (T : List V) (n9 : T.length=9) (a : Fin 9) : V :=
  T[a.val]'(by rw [n9]; exact a.isLt)

theorem at9_mem (T : List V) (n9 : T.length=9) (a : Fin 9) : at9 T n9 a∈T :=
  List.mem_of_getElem (i:=a.val) (by rfl)

theorem at9_inj (T : List V) (n9 : T.length=9) (nd : T.Nodup)
    {a b : Fin 9} (h : at9 T n9 a=at9 T n9 b) : a=b :=
  Fin.ext (nd.getElem_inj.mp h)

theorem mapAt9 (T : List V) (n9 : T.length=9) : verts9.map (at9 T n9)=T := by
  apply List.ext_getElem
  · simp [verts9,n9]
  · intro i h1 h2
    simp [verts9,at9]

theorem weightAt9 (T : List V) (n9 : T.length=9) (q : V→Nat) (a : Fin 9) :
    weight9 (T.map q) a=q (at9 T n9 a) := by
  unfold weight9 at9
  rw [List.getElem?_map]
  have z : a.val<T.length := by omega
  rw [List.getElem?_eq_getElem z]
  rfl

theorem memAllEdges9 (a b : Fin 9) : (a,b)∈allEdges9 ↔ a.val<b.val := by
  constructor
  · intro h
    obtain ⟨x,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨y,ym,eq⟩ := List.mem_map.mp m
    cases eq
    exact of_decide_eq_true (List.mem_filter.mp ym).2
  · intro ab
    exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨List.mem_finRange b,decide_eq_true ab⟩,rfl⟩⟩

theorem allEdges9_nd : allEdges9.Nodup := by decide +kernel

def indexedEdges9 (F : Graph V) (T : List V) (n9 : T.length=9) : List E9 :=
  allEdges9.filter (fun p=>F.adj (at9 T n9 p.1) (at9 T n9 p.2))

theorem indexedEdge9 (F : Graph V) (T : List V) (n9 : T.length=9) (a b : Fin 9) :
    edge9 (indexedEdges9 F T n9) a b=F.adj (at9 T n9 a) (at9 T n9 b) := by
  apply Bool.eq_iff_iff.mpr
  unfold edge9 indexedEdges9
  simp only [decide_eq_true_eq,List.mem_filter,memAllEdges9]
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact h
    · exact (F.symm _ _).trans h
  · intro E
    have ne : a≠b := by
      intro eq
      subst b
      exact Bool.false_ne_true ((F.loopless _).symm.trans E)
    have nn : a.val≠b.val := fun e=>ne (Fin.ext e)
    by_cases h : a.val<b.val
    · exact Or.inl ⟨h,E⟩
    · exact Or.inr ⟨by omega,(F.symm _ _).trans E⟩

private theorem nodupMapOn {A B : Type} (f : A→B) {T : List A} (nd : T.Nodup)
    (inj : ∀ a∈T,∀ b∈T,f a=f b → a=b) : (T.map f).Nodup := by
  induction T with
  | nil => simp
  | cons a t ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih nt (fun b hb c hc=>inj b (List.mem_cons_of_mem _ hb)
      c (List.mem_cons_of_mem _ hc))⟩
    intro x
    obtain ⟨b,hb,ab⟩ := List.mem_map.mp x
    have eq := inj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) ab
    exact na (eq ▸ hb)

def mate9 (a : Fin 9) (e : E9) : Fin 9 := if a=e.1 then e.2 else e.1

theorem incidentMap (F : Graph V) (T : List V) (n9 : T.length=9) (a : Fin 9) :
    ((indexedEdges9 F T n9).filter (incident9 a)).map (mate9 a) ~
      verts9.filter (fun b=>F.adj (at9 T n9 a) (at9 T n9 b)) := by
  let es := indexedEdges9 F T n9
  let star := es.filter (incident9 a)
  have ss : star⊆allEdges9 := fun _ h=>(List.mem_filter.mp (List.mem_filter.mp h).1).1
  have orient (p : E9) (hp : p∈star) :
      p.1.val<p.2.val ∧ (a=p.1 ∨ a=p.2) :=
    ⟨(memAllEdges9 _ _).mp (ss hp),of_decide_eq_true (List.mem_filter.mp hp).2⟩
  have nd : star.Nodup := ((List.filter_sublist ..).trans (List.filter_sublist ..)).nodup allEdges9_nd
  have nij (p : E9) (hp : p∈star) (q : E9) (hq : q∈star) (eq : mate9 a p=mate9 a q) :
      p=q := by
    rcases p with ⟨x,y⟩
    rcases q with ⟨s,t⟩
    obtain ⟨ord,m⟩ := orient (x,y) hp
    obtain ⟨ord',n⟩ := orient (s,t) hq
    change x.val<y.val at ord
    change s.val<t.val at ord'
    change a=x ∨ a=y at m
    change a=s ∨ a=t at n
    rcases m with e|e <;> rcases n with f|f
    · have h1 : mate9 a (x,y)=y := ite_eq_left e
      have h2 : mate9 a (s,t)=t := ite_eq_left f
      rw [h1,h2] at eq
      exact Prod.ext (e.symm.trans f) eq
    · have ne : a≠s := by intro h; rw [←f,←h] at ord'; omega
      have h1 : mate9 a (x,y)=y := ite_eq_left e
      have h2 : mate9 a (s,t)=s := ite_eq_right ne
      rw [h1,h2] at eq
      rw [←eq,←f,e] at ord'
      omega
    · have ne : a≠x := by intro h; rw [←e,←h] at ord; omega
      have h1 : mate9 a (x,y)=x := ite_eq_right ne
      have h2 : mate9 a (s,t)=t := ite_eq_left f
      rw [h1,h2] at eq
      rw [eq,←e,f] at ord
      omega
    · have ne1 : a≠x := by intro h; rw [←e,←h] at ord; omega
      have ne2 : a≠s := by intro h; rw [←f,←h] at ord'; omega
      have h1 : mate9 a (x,y)=x := ite_eq_right ne1
      have h2 : mate9 a (s,t)=s := ite_eq_right ne2
      rw [h1,h2] at eq
      exact Prod.ext eq (e.symm.trans f)
  apply (List.perm_ext_iff_of_nodup (nodupMapOn (mate9 a) nd nij)
    ((List.filter_sublist ..).nodup (List.nodup_finRange _))).mpr
  intro b
  constructor
  · intro hb
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hb
    have pe := (List.mem_filter.mp hp).1
    have ⟨ord,O⟩ := orient p hp
    have N : p.1≠p.2 := fun w=>by rw [w] at ord; omega
    have hi : F.adj (at9 T n9 p.1) (at9 T n9 p.2)=true := (List.mem_filter.mp pe).2
    refine List.mem_filter.mpr ⟨List.mem_finRange b,?_⟩
    rcases O with A|B
    · rw [show mate9 a p=p.2 by simp [mate9,A]] at eq
      rw [A,←eq]
      exact hi
    · have ne : a≠p.1 := fun e=>N (e.symm.trans B)
      rw [show mate9 a p=p.1 by simp [mate9,ne]] at eq
      rw [B,←eq]
      exact (F.symm _ _).trans hi
  · intro hb
    have H := (List.mem_filter.mp hb).2
    have E : edge9 es a b=true := (indexedEdge9 _ _ _ _ _).trans H
    rcases of_decide_eq_true E with x|x
    · exact List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨x,decide_eq_true (Or.inl rfl)⟩,
        by simp [mate9]⟩
    · have ho := (memAllEdges9 _ _).mp (List.mem_filter.mp x).1
      have ne : a≠b := by intro e; subst b; omega
      exact List.mem_map.mpr ⟨(b,a),List.mem_filter.mpr ⟨x,decide_eq_true (Or.inr rfl)⟩,
        by simp [mate9,ne]⟩

theorem degreeAt9 (F : Graph V) (T : List V) (n9 : T.length=9) (a : Fin 9) :
    ((indexedEdges9 F T n9).filter (incident9 a)).length=F.deg T (at9 T n9 a) := by
  have H := (incidentMap F T n9 a).length_eq
  rw [List.length_map] at H
  let p := F.adj (at9 T n9 a)
  have E := congrArg (fun L : List V=>(L.filter p).length) (mapAt9 T n9)
  change ((verts9.map (at9 T n9)).filter p).length=(T.filter p).length at E
  rw [List.filter_map,List.length_map] at E
  exact H.trans E

theorem filterSubOfImp {A : Type} (L : List A) {p q : A→Bool}
    (imp : ∀ a∈L,p a=true → q a=true) : (L.filter p).Sublist (L.filter q) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have H := ih (fun a ha=>imp a (List.mem_cons_of_mem _ ha))
    cases hp : p a <;> cases hq : q a
    · simpa [List.filter_cons,hp,hq] using H
    · simpa [List.filter_cons,hp,hq] using H.cons a
    · have X := imp a (by simp) hp
      rw [hq] at X
      contradiction
    · simpa [List.filter_cons,hp,hq] using H.cons_cons a

theorem indexedSublistOfCompatible (F : Graph V) (T : List V) (n9 : T.length=9)
    (q : V→Nat)
    (compat : ∀ a∈T,∀ b∈T,F.adj a b=true → partnerCompatible (q a) (q b)=true) :
    (indexedEdges9 F T n9).Sublist (possible9 (T.map q)) := by
  apply filterSubOfImp
  intro e _ h
  change partnerCompatible (weight9 (T.map q) e.1) (weight9 (T.map q) e.2)=true
  rw [weightAt9 T n9 q e.1,weightAt9 T n9 q e.2]
  exact compat _ (at9_mem T n9 _) _ (at9_mem T n9 _) h

end EG617R9Work
#print axioms EG617R9Work.indexedEdge9
#print axioms EG617R9Work.degreeAt9
