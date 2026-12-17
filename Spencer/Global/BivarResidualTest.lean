module

public import Spencer.Global.BivarResidual
public import Spencer.Global.BivarFast

@[expose] public section

namespace Spencer.Global.Bivar

set_option Elab.async false

set_option maxHeartbeats 30000000 in
theorem r_check₁ : bcheck 0 1 2 rNum = true := by
  refine bcheck_of_parts _ _ _ _ _ rfl ?_
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem r_check₂ : bcheck 1 2 2 rNum = true := by
  refine bcheck_of_parts _ _ _ _ _ rfl ?_
  decide +kernel

theorem eval_rCalc_pos (u z : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 < eval rCalc u z := by
  rw [r_calc]
  exact bcheck_halves _ r_check₁ r_check₂ u z hu hu' hz hz'

end Spencer.Global.Bivar
