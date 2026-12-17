import Erdos617_R13_R16_Etap40
namespace EG617R12Triples
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

def Ind3 (S T : List V) : Prop := T⊆S ∧ L.Ind T ∧ T.length=3

theorem independent_family_empty {S : List V} (hB : L.Bound S 3) (hne : S≠[])
    (hAvoid : ∀ x∈S,∃ U : List V, Ind3 L S U ∧ x∉U) :
    ∃ A B C : List V, Ind3 L S A ∧ Ind3 L S B ∧ Ind3 L S C ∧
      ∀ z∈A, z∈B → z∉C := by
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by
    by_cases h : 0<S.length
    · exact h
    · exact False.elim (hne (List.length_eq_zero_iff.mp (by omega))))
  obtain ⟨T,ht,_⟩ := hAvoid v hv
  obtain ⟨a,b,c,hT⟩ : ∃ a b c, T=[a,b,c] := by
    have h := ht.2.2
    cases T with
    | nil => simp at h
    | cons a t =>
      cases t with
      | nil => simp at h
      | cons b t =>
        have ht : t.length=1 := by simp at h; omega
        obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp ht
        exact ⟨a,b,c,by rw [hc]⟩
  subst T
  have haS := ht.1 (by simp : a∈[a,b,c])
  have hbS := ht.1 (by simp : b∈[a,b,c])
  have hcS := ht.1 (by simp : c∈[a,b,c])
  obtain ⟨A,hA,hAa⟩ := hAvoid a haS
  obtain ⟨B,hBc,hBb⟩ := hAvoid b hbS
  obtain ⟨C,hC,hCc⟩ := hAvoid c hcS
  by_cases hab : ∃ z, z∈[a,b,c] ∧ z∈A ∧ z∈B
  · by_cases hac : ∃ z, z∈[a,b,c] ∧ z∈A ∧ z∈C
    · by_cases hbc : ∃ z, z∈[a,b,c] ∧ z∈B ∧ z∈C
      · by_cases habc : ∃ z, z∈A ∧ z∈B ∧ z∈C
        · exfalso
          obtain ⟨x,hxT,hxA,hxB⟩ := hab
          have hx : x=c := by simp at hxT; grind
          obtain ⟨y,hyT,hyA,hyC⟩ := hac
          have hy : y=b := by simp at hyT; grind
          obtain ⟨z,hzT,hzB,hzC⟩ := hbc
          have hz : z=a := by simp at hzT; grind
          obtain ⟨d,hdA,hdB,hdC⟩ := habc
          have hne : d∉[a,b,c] := by simp; grind
          have h1 : L.adj d a=false := hBc.2.1.2 d hdB a (hz ▸ hzB)
          have h2 : L.adj d b=false := hA.2.1.2 d hdA b (hy ▸ hyA)
          have h3 : L.adj d c=false := hA.2.1.2 d hdA c (hx ▸ hxA)
          have h4 := L.ind_cons ht.2.1 hne (fun w hw => by
            simp at hw
            rcases hw with rfl|rfl|rfl <;> assumption)
          have hsub : d::[a,b,c]⊆S := fun _ hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hA.1 hdA) (fun u => ht.1 u)
          have hh := hB _ hsub h4
          simp at hh
        · exact ⟨A,B,C,hA,hBc,hC,fun z hz hzb hzc => habc ⟨z,hz,hzb,hzc⟩⟩
      · exact ⟨[a,b,c],B,C,ht,hBc,hC,fun z hz hzb hzc => hbc ⟨z,hz,hzb,hzc⟩⟩
    · exact ⟨[a,b,c],A,C,ht,hA,hC,fun z hz hza hzc => hac ⟨z,hz,hza,hzc⟩⟩
  · exact ⟨[a,b,c],A,B,ht,hA,hBc,fun z hz hza hzb => hab ⟨z,hz,hza,hzb⟩⟩

end Generic
#print axioms independent_family_empty
end EG617R12Triples

namespace EG617R12MaskCheck
open List EG617R12Profiles
set_option maxHeartbeats 0

def triples (shape : Bool) : List (List Nat) :=
  if shape then [[0,1,2],[1,2,3],[0,2,4],[0,1,5]] else [[0,1,2],[3,4,5]]

def select : Nat → List Nat → List (List Nat × List Nat)
  | 0, xs => [([],xs)]
  | n+1, xs =>
    xs.eraseDups.flatMap fun x => (select n (xs.erase x)).map fun (a,b) => (x::a,b)

def masks : List Nat := List.range 64

def weight6 (u : Nat) : Nat := ((List.range 6).filter u.testBit).length

def minimum6 (xs : List Nat) : Nat := xs.foldl Nat.min 6

def pairAny (T : List Nat) (ok : Nat → Nat → Bool) : Bool :=
  match T with
  | [] => false
  | a::r => r.any (ok a) || pairAny r ok

def maskNeeds (ts : List (List Nat)) (coverage : List Nat → Int) (u : Nat) : Int :=
  ts.foldl (fun w t =>
    let hits := t.filter u.testBit
    let missed := t.filter (fun i => !u.testBit i)
    if hits.length=1 then max w (11-coverage missed) else w) 0

def maskFilter (L h : Nat) (ds U Z : List Nat) (shape : Bool) : Bool := Id.run do
  if U.length != 6 || Z.length != 18 then return false
  if U.sum < 22 || h < Z.sum then return false
  let a := fun x => stronger 11 h L x ds
  let minsum := (ds.map a).sum
  if L-h < minsum then return false
  let slack := L-h-minsum
  let coverage := fun T =>
    let ct : Nat := (T.map (fun i => U[i]!)).sum
    let f := (T.filter (fun i => decide (2+a U[i]!+slack < U[i]!))).length
    (ct : Int) - ((f-1 : Nat) : Int)*(11-h : Nat)
  let ts := triples shape
  if !(ts.all (fun t => decide (11≤coverage t))) then return false
  let eU := if shape then 4 else ts.foldl (fun e t =>
    max e (((List.range 6).filter (fun j => !t.contains j)).map (fun v =>
      if pairAny t (fun i j => decide (11≤coverage [i,j,v])) then 1 else 2)).sum) 0
  let E : Int := 72+(U.map a).sum+slack-(U.sum : Int)-2*(eU : Int)
  let ms := (masks.filter (fun j => ts.all (fun t => t.any j.testBit))).map
    (fun j => (j, weight6 j, maskNeeds ts coverage j))
  let options := fun d : Nat => ms.filter (fun z => decide (z.2.2≤(d : Int)))
  let best := fun d => minimum6 ((options d).map (fun z => z.2.1))
  let W := (Z.map best).sum
  if E < (W : Int) then return false
  for i in List.range 6 do
    let maxdu := if shape && i<3 then 1 else 3
    let howMany := 12+a U[i]!-(U[i]!+maxdu)
    if 18 < howMany then return false
    let pen := Z.map (fun z =>
      minimum6 (((options z).filter (fun o => o.1.testBit i)).map (fun o => o.2.1)) - best z)
    let cheap := ((pen.mergeSort (fun a b => decide (a≤b))).take howMany).sum
    if E < (W : Int)+cheap then return false
  return true

def survivingWithMask (L h : Nat) (H : List Nat) : Bool :=
  let ds := values 8 H
  (select 6 ds).any (fun (U,Z) => maskFilter L h ds U Z false || maskFilter L h ds U Z true)

def countWithMask (L : Nat) : Nat :=
  ((List.range (L+1)).map fun h =>
    (((histories 24 (22+h) 8).filter (survives 11 8 L h)).filter (survivingWithMask L h)).length).sum


end EG617R12MaskCheck
