import Erdos617_R13_R16_Etap87
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617Higher EG617R14F41 EG617R14F27 EG617R15Sharp
set_option maxHeartbeats 0

section FD13Finish
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem fd13_pair_no_shared {R F : List V} (hFn : F.Nodup) (hFS : F⊆R) {q : Nat} (hFL : F.length=q+11)
    {x y : V} (hne : x≠y) (hx : x∉F) (hy : y∉F)
    (hOut : (L.outside R [x,y]).length≤q) (hT : L.cross [x,y] F=11) :
    ∀ z∈F, L.adj x z=true → L.adj y z=false := by
  intro z hz hzx
  cases hzy : L.adj y z
  · rfl
  · exfalso
    have hc := EG617R12Masks.covered_overlap L hFn (F:=[x,y]) (P:=[x,y]) (Z:=[z])
      (by simp [hne]) (fun _ hx => hx) (by simp) (by simpa using hz)
      (by
        intro w hw a ha
        obtain rfl := List.mem_singleton.mp hw
        rcases (show a=x ∨ a=y by simpa using ha) with rfl|rfl
        · exact (L.symm _ _).trans hzx
        · exact (L.symm _ _).trans hzy)
    have hdis : ∀ a∈F,a∉[x,y] := by
      intro a ha h
      rcases (show a=x ∨ a=y by simpa using h) with rfl|rfl
      · exact hx ha
      · exact hy ha
    have he : L.outside F [x,y] = F.filter (fun z => !([x,y].any (fun w => L.adj w z))) := by
      unfold Graph.outside
      apply List.filter_congr
      intro a ha
      simp [hdis a ha]
    have hpart := (List.filter_append_perm (fun z => [x,y].any (fun w => L.adj w z)) F).length_eq
    simp only [List.length_append,← he,hFL] at hpart
    change (touch L [x,y] F).length+(L.outside F [x,y]).length=q+11 at hpart
    have hlo := outside_length_mono L (I:=[x,y]) hFn hFS
    change ((touch L [x,y] F).length : Int)+1≤L.cross [x,y] F at hc
    omega


theorem fd13_cross_block {R C F X B P : List V} (h : FD13Shape L R C F X B P) :
    L.cross X B=2*(11-(P.length : Int)) := by
  obtain ⟨_,hXL,hBL,hXc,hBc,hPB,hPn,_,hLink,_,_⟩:=h
  have hdeg (x : V) (hx : x∈X) : L.deg B x=B.length-P.length := by
    have eq : B.filter (fun y=> !L.adj x y)=B.filter P.contains := by
      apply List.filter_congr
      intro y hy
      have hh := hLink x hx y hy
      cases he : L.adj x y <;> simp [he] at hh ⊢
      · exact hh
      · exact hh
    have hlen : (B.filter P.contains).length=P.length := by
      have hp := List.perm_ext_iff_of_nodup (show (B.filter P.contains).Nodup from (List.filter_sublist ..).nodup hBc.1) hPn
      exact (hp.mpr (by intro x; simp; exact fun h=>hPB h)).length_eq
    have hpart := (List.filter_append_perm (L.adj x) B).length_eq
    rw [List.length_append,eq,hlen] at hpart
    change L.deg B x+P.length=B.length at hpart
    omega
  have h1 := L.cross_ge_of_deg X B (B.length-P.length) (fun x hx=>Nat.le_of_eq (hdeg x hx).symm)
  have h2 := L.cross_le_of_deg X B (B.length-P.length) (fun x hx=>Nat.le_of_eq (hdeg x hx))
  have hh := hPn.length_le_of_subset hPB
  rw [hXL] at h1 h2
  omega

end FD13Finish
#print axioms fd13_pair_no_shared
#print axioms fd13_cross_block
end EG617R12Parent
