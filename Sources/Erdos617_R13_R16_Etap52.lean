import Erdos617_R13_R16_Etap51

namespace EG617R12MaskCheck
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12Local EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Rank EG617R12Triples
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem k11_threshold_count_pos {budget h : Nat} {H : List Nat}
    (hh : h≤budget) (hl : H.length=9) (hn : H.sum=24) (hw : weight 8 H=22+h)
    (hs : survives 11 8 budget h H=true) (ht : survivingThreshold budget h H=true) :
    0<countThreshold budget := by
  have hhist : H∈histories 24 (22+h) 8 := histories_complete (j:=8) hl hn hw
  have hmem : H∈(((histories 24 (22+h) 8).filter (survives 11 8 budget h)).filter (survivingThreshold budget h)) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hhist,hs⟩,ht⟩
  have hpos := List.length_pos_of_mem hmem
  have hx := List.mem_range.mpr (by omega : h<budget+1)
  have he := elem_le_sum (List.mem_map_of_mem hx
    : (((histories 24 (22+h) 8).filter (survives 11 8 budget h)).filter
        (survivingThreshold budget h)).length ∈
      (List.range (budget+1)).map (fun h =>
        (((histories 24 (22+h) 8).filter (survives 11 8 budget h)).filter
          (survivingThreshold budget h)).length))
  change _≤countThreshold budget at he
  omega

section Certificate
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem g35_if_finite_checks {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hBnd : (colorGraph c hs i).Bound S 3) (hK : K2 G S)
    (code10 : ∀ h≤16,count 10 9 16 h=0) (code11 : countThreshold 16=0) :
    438≤(colorGraph c hs i).edges2 S := by
  let L := G
  apply Classical.byContradiction
  intro hnB
  have hEven := L.edges2_even S
  have he : L.edges2 S≤420+16 := by change ¬438≤L.edges2 S at hnB; omega
  obtain ⟨B,h,H,O,hBS,hB,hmax,hh,_,hk,hLen,hSum,hW,hSur,hOP,hval,hH,hlo,hcap⟩ :=
    g35_surviving_histogram_witness hs hb i hn hS hK hBnd (budget:=16) (by decide) he
  rcases hk with h10|h11
  · have hl : H.length=10 := by simpa [h10] using hLen
    have hn' : H.sum=25 := by simpa [h10] using hSum
    have hw : weight 9 H=30+h := by simpa [h10] using hW
    have hx : survives 10 9 16 h H=false := @count_excludes 10 9 16 h H (code10 h hh) hl hn' hw
    rw [h10] at hSur
    change survives 10 9 16 h H=true at hSur
    exact Bool.noConfusion (hx.symm.trans hSur)
  · have hl : H.length=9 := by simpa [h11] using hLen
    have hn' : H.sum=24 := by simpa [h11] using hSum
    have hw : weight 8 H=22+h := by simpa [h11] using hW
    have hy : survives 11 8 16 h H=true := by simpa [h11] using hSur
    have hval' : O.map (L.deg B)=values 8 H := by simpa [h11] using hval
    have hsum : ((O.map (L.deg B)).sum : Int)=22+h := by
      have hh' := g35_profile_accounting hs hb i hn hS hK hBnd hB hBS
      change 0≤L.cross B S-12*(B.length : Int) ∧
        L.cross B S-12*(B.length : Int)≤L.edges2 S-420 ∧
        L.cross (diff S B) B=(B.length : Int)*(13-(B.length : Int))+(L.cross B S-12*(B.length : Int)) ∧ _ at hh'
      have hc := hh'.2.2.1
      rw [h11] at hc
      change L.cross (diff S B) B=22+(L.cross B S-132) at hc
      change (h : Int)=L.cross B S-12*(B.length : Int) at hH
      rw [h11] at hH
      change (h : Int)=L.cross B S-132 at hH
      rw [cross_contact_sum L O B,L.cross_perm_left hOP B,hc,← hH]
    have ht := k11_surviving_threshold hs hb i hn hS hBnd hK hB hBS hmax h11 hOP 16 h H
      (by simpa [h11] using hH) hval' hsum (by simpa [h11] using hlo) hcap
    exact (Nat.ne_of_gt (k11_threshold_count_pos hh hl hn' hw hy ht)) code11

end Certificate

def thresholdBin (L h : Nat) : Nat :=
  (((histories 24 (22+h) 8).filter (survives 11 8 L h)).filter (survivingThreshold L h)).length

theorem countThreshold_eq_bins (L : Nat) :
    countThreshold L = ((List.range (L+1)).map (thresholdBin L)).sum := rfl

theorem threshold_zero_of_each {L : Nat} (h : ∀ k≤L,thresholdBin L k=0) :
    countThreshold L=0 := by
  rw [countThreshold_eq_bins]
  have hw : (List.range (L+1)).map (thresholdBin L)=(List.range (L+1)).map (fun _=>0) := by
    apply List.map_congr_left
    intro k hk
    exact h k (by have := List.mem_range.mp hk; omega)
  rw [hw]
  generalize List.range (L+1) = R
  induction R with
  | nil => rfl
  | cons _ R ih => simp [ih]

#print axioms g35_if_finite_checks


end EG617R12MaskCheck
