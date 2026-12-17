module

public import Spencer.Asymptotic.Noise
public import Spencer.Asymptotic.Processing

@[expose] public section

/-!
# Second moments after smoothing
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal
namespace Spencer.Asymptotic.Moments

open Spencer.Asymptotic.Normal Rotation Weak Noise

theorem noise_square (v : ℝ≥0) (x : ℝ) :
    Integrable (fun y => y^2) (noise v x) := by
  rw [Noise.apply]
  exact ((square_integrable _ _).add_measure (square_integrable _ _)).smul_measure
    (by simp)

theorem noise_mean (v : ℝ≥0) (x : ℝ) :
    (∫ y, y^2 ∂noise v x) = x^2+v := by
  rw [Noise.apply,integral_smul_measure,
    integral_add_measure (square_integrable _ _) (square_integrable _ _),
    square_integral,square_integral,smul_eq_mul]
  simp
  ring

theorem smooth_square (v : ℝ≥0) (μ : Single) :
    Integrable (fun y => y^2) (smooth v μ) := by
  rw [smooth,Measure.integrable_comp_iff (continuous_sq.aestronglyMeasurable)]
  refine ⟨Eventually.of_forall (noise_square v), ?_⟩
  have h (x : ℝ) : ‖x^2‖ = x^2 := by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  simp only [h,noise_mean]
  exact (moment μ).1.add (integrable_const _)

theorem smooth_mean (v : ℝ≥0) (μ : Single) :
    (∫ y, y^2 ∂smooth v μ) = energy μ + v := by
  rw [smooth,Processing.integrate (smooth_square v μ)]
  simp only [noise_mean]
  rw [integral_add (moment μ).1 (integrable_const _)]
  simp [energy]

end Spencer.Asymptotic.Moments
