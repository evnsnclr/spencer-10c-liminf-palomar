module

public import Spencer.Asymptotic.Expectation
public import Spencer.Asymptotic.Reduction

@[expose] public section

/-!
# Entropy-power contraction for signed Gaussian smoothing

All hypotheses of the compact variational reduction are verified
for every positive smoothing variance.
-/

noncomputable section

open MeasureTheory Real
open scoped NNReal
namespace Spencer.Asymptotic.Power

open Rotation Weak Noise Directional Differential Blur Moments Expectation Gibbs Rate
open Spencer.Asymptotic.Frame

variable {v : ℝ≥0} {P Q R : Single} {d : ℝ} {J : Measure Jacobian.Plane}

def power (v : ℝ≥0) (μ : Single) :=
  exp (2*(entropy v μ - reference))/(1+v)

theorem power_pos (v : ℝ≥0) (μ : Single) : 0 < power v μ := by
  unfold power
  positivity

theorem log_power (v : ℝ≥0) (μ : Single) :
    log (power v μ) = 2*(entropy v μ - reference) - log (1+v) := by
  rw [power,Real.log_div (exp_pos _).ne' (by positivity),Real.log_exp]

theorem power_eq (h : power v P = power v Q) : entropy v P = entropy v Q := by
  have he := congrArg log h
  rw [log_power,log_power] at he
  linarith

theorem power_le (v : ℝ≥0) (h : entropy v Q ≤ entropy v P) : power v Q ≤ power v P := by
  apply (Real.log_le_log_iff (power_pos _ _) (power_pos _ _)).mp
  rw [log_power,log_power]
  linarith

theorem continuous_power (hv : 0 < v) : Continuous (power v) := by
  unfold power
  exact (continuous_const.mul ((continuous_entropy hv).sub continuous_const)).rexp.div_const _

theorem law (hv : 0 < v) (μ : Single) :
    Law (pdf v μ) (energy μ + v) (entropy v μ) := by
  refine ⟨pdf_density hv μ, (smooth_integrable hv μ).mp (smooth_square v μ), ?_,
    (smooth_integrable hv μ).mp (log_integrable hv μ), ?_⟩
  · rw [← smooth_integral hv μ (fun x => x^2),smooth_mean]
  · rw [← smooth_integral hv μ (fun x => log (pdf v μ x)),entropy,neg_neg]

theorem variance_pos (hv : 0 < v) (μ : Single) : 0 < energy μ + v :=
  add_pos_of_nonneg_of_pos (Escape.energy_nonneg μ) (by positivity)

theorem normalized (hv : 0 < v) (μ : Single) : 0 < power v μ ∧ power v μ ≤ 1 := by
  have hg := gaussian_bound (law hv μ) (variance_pos hv μ)
  have h := Real.log_le_log (variance_pos hv μ) (add_le_add_left (moment μ).2 (v:ℝ))
  refine ⟨power_pos _ _, ?_⟩
  rw [← Real.log_le_log_iff (power_pos _ _) zero_lt_one, log_power, Real.log_one]
  change log (energy μ + ↑v) ≤ _ at h
  linarith

theorem power_energy (hv : 0 < v) (μ : Single) (hq : Quadratic (pdf v μ)) :
    energy μ ≤ power v μ := by
  have hg := gaussian_lower (law hv μ) (variance_pos hv μ) hq
  have hE : energy μ ≤ 1 := (moment μ).2
  rw [power,le_div_iff₀ (by positivity)]
  refine le_trans (b := energy μ + v) ?_ ?_
  · nlinarith [mul_nonneg (sub_nonneg.mpr hE) (NNReal.coe_nonneg v)]
  · rw [← Real.log_le_log_iff (variance_pos hv μ) (exp_pos _),Real.log_exp]
    linarith

def ratio (v : ℝ≥0) (P Q : Single) :=
  exp (entropy v Q - entropy v P)

theorem average (v : ℝ≥0) (P Q : Single) :
    (power v P + power v Q)/2 = a (ratio v P Q)*power v P := by
  have h : ratio v P Q ^ 2 * power v P = power v Q := by
    unfold ratio power
    rw [← mul_div_assoc,← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  unfold a
  linear_combination -(1/2) * h

theorem ordered [IsProbabilityMeasure J] (hv : 0 < v)
    (h : Marginals v P Q R J) (hb : Budget v P Q J d)
    (he : entropy v Q ≤ entropy v P) :
    PowerLower (power v P) (power v Q) (power v R) d := by
  let t := ratio v P Q
  have ht : 0 < t := exp_pos _
  have hu : t ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr he)
  have hl : log t = entropy v Q - entropy v P := Real.log_exp _
  have ha := a_pos t
  have hp := power_pos v P
  have hc := Expectation.comparison hv h hb ht hu
  unfold score b correction at hc
  rw [hl] at hc
  have ht' : t^2 = 2 * a t - 1 := by unfold a; ring
  rw [ht'] at hc
  unfold PowerLower
  dsimp only
  rw [max_eq_left (power_le v he),average]
  change a t * power v P * exp (-(power v P)*d/(a t*power v P)) ≤ _
  rw [show -(power v P)*d/(a t*power v P) = -d / a t by field_simp]
  rw [← Real.log_le_log_iff (by positivity) (power_pos v R),
    Real.log_mul (mul_pos ha hp).ne' (exp_pos _).ne',
    Real.log_mul ha.ne' hp.ne',Real.log_exp,log_power,log_power]
  rw [← le_sub_iff_add_le', div_le_iff₀ ha]
  linarith

theorem contraction [IsProbabilityMeasure J] (hv : 0 < v)
    (h : Marginals v P Q R J) (hb : Budget v P Q J d) :
    PowerLower (power v P) (power v Q) (power v R) d := by
  rcases le_total (entropy v Q) (entropy v P) with he|he
  · exact ordered hv h hb he
  · have := (Measure.isProbabilityMeasure_map_iff (μ := J) measurable_swap.aemeasurable).mpr
      inferInstance
    have hk := ordered hv h.swap hb.swap he
    unfold PowerLower at hk ⊢
    simpa only [add_comm (power v Q),max_comm (power v Q)] using hk

theorem contractive (hv : 0 < v) : Reduction.Contractive (power v) := by
  refine ⟨normalized hv,continuous_power hv,?_,?_⟩
  · intro ν d _ hd
    exact contraction hv (smoothed_marginals v ν) (smoothed_budget v hd)
  · intro ν hj h1 h2
    exact power_energy hv _ (rigidity hv (smoothed_marginals v ν)
      (smoothed_independent v hj) (power_eq h1) (power_eq h2))

/-- Unconditional estimate on the actual shuffled Hadamard sign law. -/
theorem local_rate (hv : 0 < v) (μ : Single) {r : ℝ}
    (hr : r < B (1-power v μ)) :
    Above Empirical.P Uniform.depthFilter Uniform.speed r μ :=
  Reduction.local_power (contractive hv) μ r hr

end Spencer.Asymptotic.Power
