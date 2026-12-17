module

public import Spencer.Asymptotic.Tilt
public import Spencer.Asymptotic.Scale25
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A one-sided entropy price by integration on a triangular slice
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal
namespace Spencer.Asymptotic.SectionPrice

open Rotation Weak Tilt UpperTaylor Spencer.Asymptotic.Normal

def tiny : ℝ≥0 := 1/2000000000000
def tail (r x : ℝ) := exp 9 * exp (-scale*(x-r)^2)
def core (y x : ℝ) := qa ((x/radius)^2) * qb (Price25.s y)
def center (y : ℝ) := (Icc (-edge y) (edge y)).indicator (core y)
def total (y x : ℝ) := center y x + tail (edge y) x + tail (-edge y) x

theorem tiny_pos : 0 < tiny := by unfold tiny; positivity

theorem tail_eq (r x : ℝ) :
    tail r x = (exp 9 * (peak tiny)⁻¹) * gaussianPDFReal r tiny x := by
  rw [density_formula,mul_assoc,← mul_assoc (peak tiny)⁻¹,
    inv_mul_cancel₀ (peak_pos tiny_pos).ne',one_mul]
  unfold tail scale
  congr 2
  norm_num [tiny]
  ring

theorem tail_integrable (r : ℝ) : Integrable (tail r) := by
  have he : tail r = fun x => exp 9 * (peak tiny)⁻¹ * gaussianPDFReal r tiny x :=
    funext (tail_eq _)
  rw [he]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem tail_integral (r : ℝ) : (∫ x, tail r x) ≤ 1/20 := by
  have hp : (peak tiny)⁻¹ ≤ 1/500000 := by
    rw [peak,inv_inv,Real.sqrt_le_iff]
    norm_num [tiny]
    linarith [Real.pi_lt_four]
  have ht : exp 9 ≤ 3^9 := by
    have he := Real.exp_nat_mul (1 : ℝ) 9
    simp only [Nat.cast_ofNat, mul_one] at he
    rw [he]
    exact pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 9
  simp_rw [tail_eq]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ tiny_pos.ne',mul_one]
  exact (mul_le_mul ht hp (inv_pos.mpr (peak_pos tiny_pos)).le (by norm_num)).trans (by norm_num)

theorem core_continuous (y : ℝ) : Continuous (core y) := by
  unfold core qa
  fun_prop

theorem center_integrable (y : ℝ) : Integrable (center y) :=
  ((core_continuous y).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem center_integral (y : ℝ) : (∫ x, center y x) ≤ 119/6 := by
  have hc := core_continuous y
  have hp := edge_nn y
  have hs := intervalIntegral.integral_comp_neg (a := 0) (b := edge y) (core y)
  have he (x : ℝ) : core y (-x) = core y x := by simp [core,neg_div]
  simp only [he,neg_zero] at hs
  rw [center,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hp),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),← hs]
  let z := min |y| radius / radius
  have hz : 0 ≤ z := div_nonneg (le_min (abs_nonneg _) radius_pos.le) radius_pos.le
  have hu : z ≤ 1 := (div_le_iff₀ radius_pos).mpr (by rw [one_mul]; exact min_le_right _ _)
  have hed : edge y / radius = 1-z := by rw [edge,sub_div,div_self radius_pos.ne']
  have hi : (∫ x in (0:ℝ)..edge y, core y x) = radius * primitive (1-z) * qb (z^2) := by
    unfold core
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_div (fun x => qa (x^2)) radius_pos.ne',
      smul_eq_mul,zero_div,hed,UpperTaylor.integral,scaled]
  rw [hi,mul_assoc]
  have h := Scale25.bound hz hu
  unfold radius
  linarith

theorem total_integrable (y : ℝ) : Integrable (total y) :=
  ((center_integrable _).add (tail_integrable _)).add (tail_integrable _)

theorem total_integral (y : ℝ) : (∫ x, total y x) ≤ 20 := by
  have hi : Integrable (fun x => center y x + tail (edge y) x) :=
    (center_integrable _).add (tail_integrable _)
  unfold total
  rw [integral_add hi (tail_integrable _),integral_add (center_integrable _) (tail_integrable _)]
  linarith [center_integral y,tail_integral (edge y),tail_integral (-edge y)]

theorem center_bound {x y : ℝ} (h : |x| ≤ edge y) :
    exp (reward (x,y)) ≤ center y x := by
  have hx := h.trans (edge_le _)
  have h₁ := qa_upper (sq_nonneg (x/radius)) (by
    rw [Price25.s_normalized radius_sq hx]
    exact (Price25.s_range x).2)
  have h₂ := qb_upper (Price25.s_range y).1 (Price25.s_range y).2
  rw [center,indicator_of_mem (show x ∈ Icc (-edge y) (edge y) from abs_le.mp h),core]
  simp only [reward,excess,max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero,← Price25.s_normalized radius_sq hx,Real.exp_add]
  exact mul_le_mul h₁ h₂ (exp_pos _).le ((exp_pos _).le.trans h₁)

theorem major (x y : ℝ) : exp (reward (x,y)) ≤ total y x := by
  have h1 : 0 < tail (edge y) x := mul_pos (exp_pos _) (exp_pos _)
  have h2 : 0 < tail (-edge y) x := mul_pos (exp_pos _) (exp_pos _)
  unfold total
  by_cases hx : |x| ≤ edge y
  · exact (center_bound hx).trans ((le_add_of_nonneg_right h1.le).trans
      (le_add_of_nonneg_right h2.le))
  have hx' : x ∉ Icc (-edge y) (edge y) := fun h => hx (abs_le.mpr h)
  rw [center, indicator_of_notMem hx',zero_add]
  refine (exp_le_exp.mpr (reward_le x y)).trans ?_
  rw [excess,max_eq_left (by linarith),sub_eq_add_neg,Real.exp_add,← neg_mul]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right h2.le
  · rw [abs_of_nonpos hp,show (-x-edge y)^2 = (x- -edge y)^2 by ring]
    exact le_add_of_nonneg_left h1.le

theorem section_bound (y : ℝ) :
    Integrable (fun x => exp (reward (x,y))) ∧
      (∫ x, exp (reward (x,y))) ≤ 20 := by
  have hm : Continuous (fun x => exp (reward (x,y))) :=
    (Tilt.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))).rexp
  have hi := (total_integrable y).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall fun x => major x y)
  exact ⟨hi,(integral_mono hi (total_integrable y) (fun x => major x y)).trans (total_integral y)⟩

theorem product_bound (Q : Single) :
    Integrable (fun z => exp (reward z)) (volume.prod (Q.val : Measure ℝ)) ∧
      (∫ z, exp (reward z) ∂(volume.prod (Q.val : Measure ℝ))) ≤ 20 := by
  have hm : StronglyMeasurable (fun z => exp (reward z)) :=
    Tilt.continuous.rexp.stronglyMeasurable
  have hj : Integrable (fun y => ∫ x, exp (reward (x,y))) Q.val :=
    (integrable_const (20:ℝ)).mono_nonneg hm.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun _ => integral_nonneg fun _ => (exp_pos _).le)
      (Eventually.of_forall fun y => (section_bound y).2)
  have hi : Integrable (fun z => exp (reward z)) (volume.prod (Q.val : Measure ℝ)) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact ⟨Eventually.of_forall fun y => (section_bound y).1,hj⟩
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  exact (integral_mono hj (integrable_const 20) (fun y => (section_bound y).2)).trans_eq
    (by simp)

end Spencer.Asymptotic.SectionPrice
