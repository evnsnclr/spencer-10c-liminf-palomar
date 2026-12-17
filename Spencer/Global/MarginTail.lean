module

public import Spencer.Global.MarginData
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gu's piecewise margin function

The polynomial is continued past `b` by a decaying elementary function.
At the join the derivative jumps down. We select the smooth polynomial
majorant there, without assuming differentiability of the piecewise
function at the join.
-/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.MarginData
open Margin

variable (m : MarginData)

def tail (t : ℝ) := m.p b / b * t * Real.exp ((b ^ 2 - t ^ 2) / 2)
def tail' (t : ℝ) := m.p b / b * (1 - t ^ 2) * Real.exp ((b ^ 2 - t ^ 2) / 2)
def tail'' (t : ℝ) := (t ^ 2 - 3) * m.tail t
def phi (t : ℝ) := if t ≤ b then m.p t else m.tail t
def dphi (t : ℝ) := if t ≤ b then m.p' t else m.tail' t
def ddphi (t : ℝ) := if t ≤ b then m.p'' t else m.tail'' t
def psi (t : ℝ) := -t * m.dphi t - 2 * m.phi t

theorem a_pos : 0 < a := by norm_num [a]
theorem b_pos : 0 < b := by norm_num [b]
theorem a_mid : a < 1.8 := by norm_num [a]
theorem mid_b : (1.8 : ℝ) < b := by norm_num [b]
theorem a_b : a < b := a_mid.trans mid_b

theorem pb_pos : 0 < m.p b :=
  (Real.exp_pos _).trans_le (m.majorizes b ⟨mid_b.le, le_rfl⟩)

theorem tail_at : m.tail b = m.p b := by
  simp [tail, b_pos.ne']

theorem tail'_at : m.tail' b = (1 / b - b) * m.p b := by
  have hb := b_pos.ne'
  simp only [tail', sub_self, zero_div, Real.exp_zero, mul_one]
  field_simp

theorem d_exp (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp ((b ^ 2 - u ^ 2) / 2))
      (Real.exp ((b ^ 2 - t ^ 2) / 2) * (-t)) t := by
  have h : HasDerivAt (fun u : ℝ => (b ^ 2 - u ^ 2) / 2) (-t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_sub (b ^ 2)).div_const 2 using 1
    all_goals first | rfl | ring
  exact h.exp

theorem d_tail (t : ℝ) : HasDerivAt m.tail (m.tail' t) t := by
  unfold tail tail'
  convert (((hasDerivAt_id' t).const_mul (m.p b / b)).fun_mul (d_exp t)) using 1
  all_goals first | rfl | ring

theorem dd_tail (t : ℝ) : HasDerivAt m.tail' (m.tail'' t) t := by
  unfold tail' tail'' tail
  convert ((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul (m.p b / b)).fun_mul (d_exp t)
    using 1
  all_goals first | rfl | simp only [Pi.pow_apply]; ring

theorem tail_pos {t : ℝ} (ht : b ≤ t) : 0 < m.tail t :=
  mul_pos (mul_pos (div_pos m.pb_pos b_pos) (b_pos.trans_le ht)) (Real.exp_pos _)

theorem tail'_neg {t : ℝ} (ht : b ≤ t) : m.tail' t < 0 := by
  have hs : 1 - t ^ 2 < 0 := by nlinarith [mid_b.trans_le ht]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (div_pos m.pb_pos b_pos) hs) (Real.exp_pos _)

theorem tail''_pos {t : ℝ} (ht : b ≤ t) : 0 < m.tail'' t := by
  apply mul_pos _ (m.tail_pos ht)
  nlinarith [mid_b.trans_le ht]

theorem tail_ode (t : ℝ) : -t * m.tail' t - 2 * m.tail t = m.tail'' t := by
  unfold tail' tail'' tail
  ring

theorem continuous_p : Continuous m.p :=
  continuous_iff_continuousAt.mpr fun t => (m.dp t).continuousAt

theorem continuous_tail : Continuous m.tail :=
  continuous_iff_continuousAt.mpr fun t => (m.d_tail t).continuousAt

theorem continuous_phi : Continuous m.phi :=
  Continuous.if_le m.continuous_p m.continuous_tail continuous_id continuous_const
    (fun t (h : t = b) => h ▸ m.tail_at.symm)

theorem anti_p : AntitoneOn m.p (Icc a b) := by
  refine (strictAntiOn_of_deriv_neg (convex_Icc a b) m.continuous_p.continuousOn ?_).antitoneOn
  intro t ht
  rw [(m.dp t).deriv]
  exact m.decreasing t (interior_subset ht)

theorem anti_tail : AntitoneOn m.tail (Ici b) := by
  refine (strictAntiOn_of_deriv_neg (convex_Ici b) m.continuous_tail.continuousOn ?_).antitoneOn
  intro t ht
  rw [(m.d_tail t).deriv]
  exact m.tail'_neg (interior_subset ht)
