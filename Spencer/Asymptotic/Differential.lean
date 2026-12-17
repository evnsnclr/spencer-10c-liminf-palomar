module

public import Spencer.Asymptotic.Blur
public import Spencer.Asymptotic.Moments
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Entropy and continuity after smoothing

The entropy offset p(log K - log p) is nonnegative for K = peak v.
For each a > 0, truncating that offset at K exp(-a y²) loses at most
a times the second moment. Uniform approximation and dominated
convergence then suffice, even if the weak input loses energy.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology
namespace Spencer.Asymptotic.Differential

open Spencer.Asymptotic.Normal Rotation Weak Noise Blur Moments

variable {v : ℝ≥0} {a : ℝ}

def entropy (v : ℝ≥0) (μ : Single) :=
  -(∫ y, log (pdf v μ y) ∂smooth v μ)

def offset (v : ℝ≥0) (μ : Single) (y : ℝ) :=
  pdf v μ y * (log (peak v) - log (pdf v μ y))

def bound (v : ℝ≥0) (a y : ℝ) := peak v * exp (-a*y^2)

def clipped (v : ℝ≥0) (a : ℝ) (μ : Single) (y : ℝ) :=
  min (offset v μ y) (bound v a y)

theorem offset_nonneg (hv : 0 < v) (μ : Single) (y : ℝ) : 0 ≤ offset v μ y :=
  mul_nonneg (pdf_pos hv μ y).le (sub_nonneg.mpr (Real.log_le_log (pdf_pos hv μ y)
    (pdf_le hv μ y)))

theorem bound_pos (hv : 0 < v) (a y : ℝ) : 0 < bound v a y :=
  mul_pos (peak_pos hv) (exp_pos _)

theorem bound_integrable (v : ℝ≥0) (ha : 0 < a) : Integrable (bound v a) :=
  (integrable_exp_neg_mul_sq ha).const_mul _

theorem offset_upper (hv : 0 < v) (a : ℝ) (μ : Single) (y : ℝ) :
    offset v μ y ≤ pdf v μ y * (a*y^2) + bound v a y := by
  have hp := pdf_pos hv μ y
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (log (peak v) - a*y^2 - log (pdf v μ y))) hp.le
  rw [Real.exp_sub,Real.exp_sub,Real.exp_log (peak_pos hv), Real.exp_log hp,
    mul_div_cancel₀ _ hp.ne', div_eq_mul_inv,← Real.exp_neg,← neg_mul] at h
  unfold offset bound
  linarith

theorem offset_continuous (hv : 0 < v) (μ : Single) : Continuous (offset v μ) :=
  (pdf_continuous hv μ).mul
    (continuous_const.sub ((pdf_continuous hv μ).log fun x => (pdf_pos hv μ x).ne'))

theorem offset_weak (hv : 0 < v) (y : ℝ) :
    Continuous (fun μ => offset v μ y) :=
  (pdf_weak hv y).mul
    (continuous_const.sub ((pdf_weak hv y).log fun μ => (pdf_pos hv μ y).ne'))

theorem clipped_continuous (hv : 0 < v) (a : ℝ) (μ : Single) : Continuous (clipped v a μ) :=
  (offset_continuous hv μ).min (show Continuous (bound v a) by unfold bound; fun_prop)

theorem clipped_weak (hv : 0 < v) (a y : ℝ) :
    Continuous (fun μ => clipped v a μ y) :=
  (offset_weak hv y).min continuous_const

theorem clipped_bound (hv : 0 < v) (a : ℝ) (μ : Single) (y : ℝ) :
    ‖clipped v a μ y‖ ≤ bound v a y := by
  unfold clipped
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (offset_nonneg hv μ y) (bound_pos hv a y).le)]
  exact min_le_right _ _

theorem clipped_integrable (hv : 0 < v) (ha : 0 < a) (μ : Single) :
    Integrable (clipped v a μ) :=
  (bound_integrable v ha).mono' (clipped_continuous hv a μ).aestronglyMeasurable
    (Eventually.of_forall (clipped_bound hv a μ))

theorem clipped_integral_continuous (hv : 0 < v) (ha : 0 < a) :
    Continuous (fun μ => ∫ y, clipped v a μ y) :=
  continuous_of_dominated (fun μ => (clipped_continuous hv a μ).aestronglyMeasurable)
    (fun μ => Eventually.of_forall (clipped_bound hv a μ)) (bound_integrable v ha)
    (Eventually.of_forall (clipped_weak hv a))

theorem offset_integrable (hv : 0 < v) (μ : Single) : Integrable (offset v μ) := by
  have hi := (smooth_integrable hv μ).mp ((smooth_square v μ).const_mul 1)
  exact (hi.add (bound_integrable v zero_lt_one)).mono_nonneg
    (offset_continuous hv μ).aestronglyMeasurable
    (Eventually.of_forall (offset_nonneg hv μ)) (Eventually.of_forall (offset_upper hv 1 μ))

theorem log_integrable (hv : 0 < v) (μ : Single) :
    Integrable (fun y => log (pdf v μ y)) (smooth v μ) := by
  have h : Integrable (fun y => log (peak v) - log (pdf v μ y)) (smooth v μ) :=
    (smooth_integrable hv μ).mpr (offset_integrable hv μ)
  simpa [Pi.sub_def] using (integrable_const (log (peak v))).sub h

theorem offset_integral (hv : 0 < v) (μ : Single) :
    (∫ y, offset v μ y) = log (peak v) + entropy v μ := by
  unfold offset entropy
  rw [← smooth_integral hv μ (fun y => log (peak v) - log (pdf v μ y)),
    integral_sub (integrable_const _) (log_integrable hv μ)]
  simp [sub_eq_add_neg]

theorem clipped_error (hv : 0 < v) (ha : 0 < a) (μ : Single) :
    |(∫ y, offset v μ y) - ∫ y, clipped v a μ y| ≤ a * (1+v) := by
  have hi := (smooth_integrable hv μ).mp ((smooth_square v μ).const_mul a)
  rw [← integral_sub (offset_integrable hv μ) (clipped_integrable hv ha μ),
    abs_of_nonneg (integral_nonneg (fun y => sub_nonneg.mpr (min_le_left _ _)))]
  have h (y : ℝ) :
      offset v μ y - clipped v a μ y ≤ pdf v μ y * (a*y^2) := by
    rw [sub_le_iff_le_add,clipped,add_min]
    refine le_min (le_add_of_nonneg_left ?_) (offset_upper hv a μ y)
    exact mul_nonneg (pdf_pos hv μ y).le (mul_nonneg ha.le (sq_nonneg _))
  refine le_trans (integral_mono ((offset_integrable hv μ).sub
    (clipped_integrable hv ha μ)) hi h) ?_
  rw [← smooth_integral hv μ (fun y => a*y^2),integral_const_mul,smooth_mean]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (moment μ).2 _) ha.le

theorem continuous_offset_integral (hv : 0 < v) :
    Continuous (fun μ => ∫ y, offset v μ y) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,hball⟩ := Metric.mem_uniformity_dist.mp hu
  have hp : 0 < 1 + (v : ℝ) := by positivity
  let a := ε / 2 / (1+(v:ℝ))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨_,clipped_integral_continuous hv ha,fun μ => hball ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (clipped_error hv ha μ) ?_
  unfold a
  rw [div_mul_cancel₀ _ hp.ne']
  linarith

theorem continuous_entropy (hv : 0 < v) : Continuous (entropy v) := by
  have h := (continuous_offset_integral hv).sub (continuous_const (y := log (peak v)))
  simpa only [Pi.sub_def,offset_integral hv,add_sub_cancel_left] using h

end Spencer.Asymptotic.Differential
