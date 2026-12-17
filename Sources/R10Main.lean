import R10FinalGlue
import R1011FDComplete

namespace EG617R10
open List EG617Core EG617Local EG617SmallShared
set_option autoImplicit false

theorem r10_full_order_fd : R10_FD_entry := by
  intro G R Q
  dsimp only
  intro ht hb hp hm
  exact EG617SmallShared.fd_s4_10_11 G (Or.inl rfl) (List.nodup_finRange _) ht hb hp hm

/-- The unrestricted symmetric 10-edge-colouring case, on K₁₀₁. -/
theorem erdos617_r10 : EG617.P 10 :=
  erdos617_r10_of_FD r10_full_order_fd

end EG617R10
#print axioms EG617R10.r10_full_order_fd
#print axioms EG617R10.erdos617_r10
