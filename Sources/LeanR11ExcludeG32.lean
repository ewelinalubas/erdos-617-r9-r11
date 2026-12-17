import LeanR11Outer
import LeanR11GraphProfile
import Small617R11Complete

/-! The G32 case, from the actual child graph to the kernel-checked
finite exclusion. The outer corollary isolates the remaining R56 case. -/
namespace EG617R11
set_option autoImplicit false

theorem excludesG32 : ExcludesG32 := by
  intro G T hn tl hB k tur hE
  obtain ⟨L,h,rows,hl,he,hh,p⟩ := profile_of_g32 G hn tl hB k tur hE
  exact EG617Small.R11Contact.ii_no_profile hl he hh p

theorem eg617_r11_of_R56 (h56 : ExcludesR56) : EG617.P 11 :=
  eg617_r11_of_G32_and_R56 excludesG32 h56

end EG617R11

#check EG617R11.eg617_r11_of_R56
#print axioms EG617R11.excludesG32
#print axioms EG617R11.eg617_r11_of_R56

