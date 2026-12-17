module

public import Spencer.Asymptotic.Price25
public import Spencer.Asymptotic.Residual

@[expose] public section

/-!
# Penalizing the conditional support after smoothing one input
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace Spencer.Asymptotic.Tilt

open Rotation Weak Noise Moments Price25 Variational Spencer.Asymptotic.Normal

def radius : ℝ := 5/3
def variance : ℝ≥0 := 1/100000000000000000
def scale : ℝ := 1000000000000

def edge (y : ℝ) := radius - min |y| radius
def excess (x y : ℝ) := max (|x| - edge y) 0
def baseline (x y : ℝ) := 7/2*(9/25)*x^2 + 5*(9/25)*y^2
def reward (z : Plane) :=
  7/2*s z.1 + 5*s z.2 - scale * (excess z.1 z.2)^2

theorem radius_pos : 0 < radius := by unfold radius; norm_num
theorem radius_sq : radius^2 = 25/9 := by unfold radius; norm_num
theorem variance_pos : 0 < variance := by unfold variance; positivity
theorem scale_pos : 0 < scale := by unfold scale; norm_num
theorem edge_nn (y : ℝ) : 0 ≤ edge y := sub_nonneg.mpr (min_le_right _ _)
theorem edge_le (y : ℝ) : edge y ≤ radius :=
  sub_le_self _ (le_min (abs_nonneg _) radius_pos.le)

theorem scaled (y : ℝ) :
    s y = (min |y| radius / radius)^2 := by
  rcases le_total |y| radius with h|h
  · rw [min_eq_left h,div_pow,sq_abs,s_eq radius_sq h,radius_sq]
    ring
  have hk := pow_le_pow_left₀ radius_pos.le h 2
  rw [sq_abs,radius_sq] at hk
  rw [min_eq_right h,div_self radius_pos.ne',one_pow,s,min_eq_right (by linarith)]

theorem excess_bound {x y : ℝ} (h : |x|+|y| ≤ radius) (a : ℝ) :
    (excess a y)^2 ≤ (a-x)^2 := by
  have he : excess a y ≤ |a-x| := by
    have hh := (le_abs_self (|a| - |x|)).trans (abs_abs_sub_abs_le_abs_sub a x)
    unfold excess edge
    exact max_le (by linarith [min_le_left |y| radius]) (abs_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) he 2).trans_eq (sq_abs _)

theorem scaled_shift {x : ℝ} (hx : |x| ≤ radius) (a : ℝ) :
    7/2*((9/25)*x^2 - s a) ≤ 5*|a-x| := by
  by_cases ha : |a| ≤ radius
  · rw [s_eq radius_sq ha]
    have h : |x| - |a| ≤ |a-x| := by
      rw [abs_sub_comm a x]
      exact (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x a)
    have hk := mul_le_mul_of_nonneg_right h (add_nonneg (abs_nonneg x) (abs_nonneg a))
    have hl := mul_le_mul_of_nonneg_left (add_le_add hx ha) (abs_nonneg (a-x))
    unfold radius at hl
    nlinarith [sq_abs x,sq_abs a,abs_nonneg (a-x)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ radius_pos.le (le_of_not_ge ha) 2
  rw [sq_abs,radius_sq] at h1 h2
  rw [s,min_eq_right (by linarith)]
  linarith [abs_nonneg (a-x)]

theorem continuous : Continuous reward := by
  unfold reward s excess edge
  fun_prop

theorem even (x y : ℝ) : reward (-x,y) = reward (x,y) := by
  simp [reward,s,excess]

theorem shift {x y : ℝ} (h : |x|+|y| ≤ radius) (a : ℝ) :
    baseline x y - 1/10000 - 2*scale*(a-x)^2 ≤ reward (a,y) := by
  have hs := scaled_shift (show |x| ≤ radius by linarith [abs_nonneg y]) a
  have he := mul_le_mul_of_nonneg_left (excess_bound h a) scale_pos.le
  have hb : 5*|a-x| ≤ 1/10000 + scale*(a-x)^2 := by
    unfold scale
    nlinarith [sq_abs (a-x),sq_nonneg (1000000*|a-x| - 1/400000)]
  simp only [reward,baseline]
  rw [s_eq radius_sq (show |y| ≤ radius by linarith [abs_nonneg x])]
  linarith

theorem reward_le (x y : ℝ) : reward (x,y) ≤ 9 - scale*(excess x y)^2 := by
  simp only [reward]
  linarith [(s_range x).2,(s_range y).2]

theorem abs_reward (z : Plane) : ‖reward z‖ ≤ 9 + scale*z.1^2 := by
  have hg : excess z.1 z.2 ≤ |z.1| :=
    max_le (sub_le_self _ (edge_nn _)) (abs_nonneg _)
  have hk := pow_le_pow_left₀ (le_max_right _ _) hg 2
  rw [sq_abs] at hk
  change (excess z.1 z.2)^2 ≤ z.1^2 at hk
  rw [Real.norm_eq_abs,abs_le]
  unfold reward
  have hs := scale_pos
  constructor <;> nlinarith [(s_range z.1).1,(s_range z.2).1,
    (s_range z.1).2,(s_range z.2).2,mul_le_mul_of_nonneg_left hk hs.le,
    mul_nonneg hs.le (sq_nonneg (excess z.1 z.2))]

theorem integrable {J : Measure Plane} [IsFiniteMeasure J]
    (hi : Integrable (fun z => z.1^2) J) : Integrable reward J :=
  ((integrable_const (9:ℝ)).add (hi.const_mul scale)).mono'
    continuous.aestronglyMeasurable (Eventually.of_forall abs_reward)

theorem integrable_section {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hi : Integrable (fun x => x^2) μ) (y : ℝ) :
    Integrable (fun x => reward (x,y)) μ :=
  ((integrable_const (9:ℝ)).add (hi.const_mul scale)).mono'
    (continuous.comp (continuous_id.prodMk (continuous_const (y := y)))).aestronglyMeasurable
    (Eventually.of_forall (fun x => abs_reward (x,y)))

theorem gaussian {x y : ℝ} (h : |x|+|y| ≤ radius) :
    baseline x y - 1/5000 ≤ ∫ a, reward (a,y) ∂gaussianReal x variance := by
  obtain ⟨hi,he⟩ := Residual.gaussian_shift variance x x
  have hk := integral_mono ((integrable_const (baseline x y - 1/10000)).sub
    (hi.const_mul (2*scale))) (integrable_section (square_integrable x variance) y) (shift h)
  simp only [Pi.sub_apply] at hk
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,he] at hk
  have hv : (variance:ℝ) = 1/100000000000000000 := by norm_num [variance]
  rw [hv,scale] at hk
  linarith

theorem kernel {x y : ℝ} (h : |x|+|y| ≤ radius) :
    baseline x y - 1/5000 ≤ ∫ a, reward (a,y) ∂noise variance x := by
  have he : (∫ a, reward (a,y) ∂gaussianReal (-x) variance) =
      ∫ a, reward (a,y) ∂gaussianReal x variance := by
    have hc : Continuous (fun a => reward (a,y)) :=
      continuous.comp (continuous_id.prodMk (continuous_const (y := y)))
    rw [← gaussianReal_map_neg,integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable]
    simp only [even]
  rw [Noise.apply,integral_smul_measure,integral_add_measure
    (integrable_section (square_integrable _ _) _) (integrable_section (square_integrable _ _) _),
    smul_eq_mul,he]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  linarith [gaussian h]

end Spencer.Asymptotic.Tilt
