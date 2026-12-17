module

public import Spencer.Global.BivarMarginData
public import Spencer.Global.BivarCalculus
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Derivatives of Gu's polynomial after the affine change of variable

The common denominator and the interval length stay symbolic. No expansion
of the 32 integer coefficients is needed.
-/

noncomputable section
namespace Spencer.Global.Bivar
open Margin

theorem dpc (t : ℝ) : HasDerivAt pc (1 / (b - a)) t :=
  ((hasDerivAt_id' t).sub_const a).div_const (b - a)

theorem dp (t : ℝ) : HasDerivAt p (p' t) t := by
  unfold p p'
  convert ((hasDerivAt_ueval pnum (pc t)).comp t (dpc t)).div_const PD using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem ddp (t : ℝ) : HasDerivAt p' (p'' t) t := by
  unfold p' p''
  convert ((hasDerivAt_ueval (ud pnum) (pc t)).comp t (dpc t)).div_const
    (PD * (b - a)) using 1
  all_goals first | rfl | simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring

end Spencer.Global.Bivar
