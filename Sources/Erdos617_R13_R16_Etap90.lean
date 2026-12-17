import Erdos617_R13_R16_Etap89
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617Higher
set_option maxHeartbeats 0

section FDInduction
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem fd_progress {R : List (Fin 145)} (hn : R.Nodup) (hne : R≠[]) (hK : NoRed12 G R) :
    FDProgress G R := by
  let L := G
  obtain ⟨v,hv,hm⟩:=Graph.argmin_list (L.deg R) R hne
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hCL : C.length=L.deg R v+1 := L.closed_length hn hv
  have hCS : C⊆R := (List.filter_sublist ..).subset
  have hCn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hK' : NoRed12 L C := fun T hs' ht hl=>hK T (fun _ hz=>hCS (hs' hz)) ht hl
  have hD (x : Fin 145) (hx : x∈R) : C.length-1≤L.deg R x := by have h:=hm x hx; omega
  by_cases h : C.length≤11 ∨ 16≤C.length
  · exact fd_move_single hs i hv (fd_closed_easy hs hb i hCF hCn (by change 0<C.length; omega) (fun x hx=>hD x (hCS hx)) h)
  · have hq : C.length=12 ∨ C.length=13 ∨ C.length=14 ∨ C.length=15 := by omega
    rcases hq with h12|h13|h14|h15
    · have hMin (x : Fin 145) (hx : x∈R) : 11≤L.deg R x := by have h:=hD x hx; omega
      rcases fd_q12 hs i hn hCF h12 (fun x hx=>hMin x (hCS hx)) hK' with he|hShort
      · change 152≤L.edges2 R-L.edges2 F at he
        exact fd_move_single hs i hv (by change 42*(C.length : Int)-352≤L.edges2 R-L.edges2 F; omega)
      · exact fd_move_short hs hb i hn hCS hShort (d:=11) (Or.inl ⟨by decide,by decide⟩) hMin
    · have hvD : L.deg R v=12 := by omega
      exact fd_move_deg12 hs hb i hn hv hvD (fun x hx=>by have h:=hD x hx; change 12≤L.deg R x; omega) hK
    · have hvD : L.deg R v=13 := by omega
      have hMin (x : Fin 145) (hx : x∈R) : 13≤L.deg R x := by have h:=hD x hx; omega
      have h1 := fd_q14 hs hb i hn hv hvD hMin hK
      change 236≤L.edges2 R-L.edges2 F ∨ ShortPair L R C 25 at h1
      rcases h1 with he|hShort
      · exact fd_move_single hs i hv (by change 42*(C.length : Int)-352≤L.edges2 R-L.edges2 F; omega)
      · exact fd_move_short hs hb i hn hCS hShort (d:=13) (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩))) hMin
    · have hvD : L.deg R v=14 := by omega
      have hMin (x : Fin 145) (hx : x∈R) : 14≤L.deg R x := by have h:=hD x hx; omega
      have h1 := fd_q15 hs hb i hn hv hvD hMin hK
      change 278≤L.edges2 R-L.edges2 F ∨ ShortPair L R C 27 at h1
      rcases h1 with he|hShort
      · exact fd_move_single hs i hv (by change 42*(C.length : Int)-352≤L.edges2 R-L.edges2 F; omega)
      · exact fd_move_short hs hb i hn hCS hShort (d:=14) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide⟩))) hMin

include hb in
theorem fd_no_clique (R : List (Fin 145)) (b : Nat) (hn : R.Nodup)
    (hK : NoRed12 G R) (hBnd : (colorGraph c hs i).Bound R b) :
    0≤(colorGraph c hs i).edges2 R-42*(R.length : Int)+352*(b : Int) := by
  let L := G
  by_cases h : R=[]
  · subst R
    simp [Graph.edges2,Graph.cross]
    omega
  · obtain ⟨I,hIS,hI,hIlen,hProg⟩ := fd_progress hs hb i hn h hK
    let F := L.outside R I
    have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
    have hFS : F⊆R := fun _ hz=>(L.outside_mem.mp hz).1
    have hFb : L.Bound F (b-I.length) := L.outside_bound hBnd hI hIS
    have hFK : NoRed12 L F := fun T hT=>hK T (fun _ hx=>hFS (hT hx))
    have hIB := hBnd I hIS hI
    obtain ⟨v,hv⟩:=List.length_pos_iff_exists_mem.mp hIlen
    have hFnlt : F.length<R.length := L.outside_strict hv hIS
    have he := fd_no_clique F (b-I.length) hFn hFK hFb
    change 0≤L.edges2 F-42*(F.length : Int)+352*((b-I.length : Nat) : Int) at he
    change 42*((R.length : Int)-F.length)-352*(I.length : Int)≤L.edges2 R-L.edges2 F at hProg
    change 0≤L.edges2 R-42*(R.length : Int)+352*(b : Int)
    omega
termination_by R.length
decreasing_by exact hFnlt

end FDInduction

theorem erdos617_r12_of_sharp35
    (g35 : ∀ (c : Fin 145 → Fin 145 → Fin 12) (hs : ∀ x y,c x y=c y x),
      EG617.Balanced 12 c → ∀ i : Fin 12, ∀ S : List (Fin 145),
      S.Nodup → S.length=35 → K2 (colorGraph c hs i) S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) : EG617.P 12 := by
  exact erdos617_r12_of_fd_and_sharp35 (fun _ hs hb i=>fd_no_clique hs hb i) g35

#print axioms fd_no_clique
#print axioms erdos617_r12_of_sharp35
end EG617R12Parent
