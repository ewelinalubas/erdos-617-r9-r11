import LeanR11ChildContact
import R1011FDComplete

/-! Card II §7: the actual degree-twelve child inherits the needed bound.
The generic matching and charge lemmas are imported unchanged. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

theorem r45_center12_child {S : List V} (hn : S.Nodup) (sL : S.length=45)
    (hB : G.Bound S 4) (k : K2_11 G S) (tur : Tur G 11 S)
    (hE : G.edges2 S≤572) {v : V} (hv : v∈S) (degree : G.deg S v=12)
    (hmin : ∀ x∈S,G.deg S v≤G.deg S x) :
    let F := G.outside S [v]
    F.Nodup ∧ F.length=32 ∧ G.Bound F 3 ∧ K2_11 G F ∧ Tur G 11 F ∧ G.edges2 F≤362 := by
  let C := G.closed S v
  let F := G.outside S [v]
  have no := noK11_of_k2_11 G k
  have cf := G.closed_perm S v
  change C++F~S at cf
  obtain ⟨cn,fn,_⟩ := List.nodup_append.mp (cf.nodup_iff.mpr hn)
  have cS : C⊆S := (List.filter_sublist ..).subset
  have fS : F⊆S := (List.filter_sublist ..).subset
  have cl : C.length=13 := by
    change (G.closed S v).length=13
    rw [G.closed_length hn hv,degree]
  have fl : F.length=32 := by
    have hh := cf.length_eq
    rw [List.length_append,cl,sL] at hh
    omega
  have vc : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  have iso (x : V) (hx : x∈C) : (opposite G).adj v x=false := by
    by_cases h : v=x
    · simp [h,(opposite G).loopless]
    · have h' : x≠v := Ne.symm h
      have hh := (List.mem_filter.mp hx).2
      have ha : G.adj v x=true := by simpa [h'] using hh
      simp [opposite,h,ha]
  have cb : (opposite G).Bound C 10 := fun A aC hi =>
    clique_len_le10 G no (List.Subset.trans aC cS) (red_clique_of_opposite G hi)
  have ce := tur C cn cS 1
  have opp := complement_edges G cn
  rw [cl] at ce opp
  change G.edges2 C≤116 at ce
  change G.edges2 C+(opposite G).edges2 C=(13:Int)*12 at opp
  have oppLo : 4*((11:Int)-1)≤(opposite G).edges2 C := by omega
  obtain ⟨a,b,c,d,e,f,un,uc,ab,cd,ef⟩ :=
    EG617SmallShared.matching3_of_r_plus_two (opposite G) (r0:=11) (by decide)
      cn cl cb vc iso oppLo
  have mh (x : V) (hx : x∈C) : C.length-1≤G.deg S x := by
    rw [cl]
    change 12≤G.deg S x
    simpa only [degree] using hmin x (cS hx)
  have outsideCap (x : V) (hx : x∈C) (y : V) (hy : y∈C)
      (xy : x≠y) (notAdj : G.adj x y=false) : (G.outside S [x,y]).length≤20 := by
    let T := G.outside S [x,y]
    have ts : T⊆S := (List.filter_sublist ..).subset
    have tn : T.Nodup := (List.filter_sublist ..).nodup hn
    have tb : G.Bound T 2 := G.outside_bound hB (ind_pair G xy notAdj) (by simp [cS hx,cS hy])
    exact capTwo20_of_k2 G ts tn tb k tur
  have charge := EG617SmallShared.fd_three_pairs_charge_general G hn cf (by omega) mh un uc
    (opp_split G ab).2 (opp_split G cd).2 (opp_split G ef).2 outsideCap
  rw [cl,fl] at charge
  have fB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have fe : G.edges2 F≤362 := by omega
  exact ⟨fn,fl,fB,k2_11_mono G k fS,tur11_mono G tur fS,fe⟩

end EG617R11

#print axioms EG617R11.r45_center12_child
