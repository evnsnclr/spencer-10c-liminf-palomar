module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Gaussian identities used by entropy smoothing

The parameter v is the variance. The two normalized projections of a
pair of independent Gaussians of variance v have the same variance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace Spencer.Asymptotic.Normal

variable {v : ℝ≥0}

def peak (v : ℝ≥0) := (√(2 * π * v))⁻¹

theorem peak_pos (hv : 0 < v) : 0 < peak v := by unfold peak; positivity

theorem density_formula (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x = peak v * exp (-(x-m)^2 / (2 * v)) := rfl

theorem density_continuous (v : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ => gaussianPDFReal p.1 v p.2) := by
  simp only [density_formula]
  exact continuous_const.mul (((continuous_snd.sub continuous_fst).pow 2).neg.div_const _).rexp

theorem density_le (hv : 0 < v) (m y : ℝ) :
    gaussianPDFReal m v y ≤ peak v := by
  rw [density_formula]
  apply mul_le_of_le_one_right (peak_pos hv).le
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

theorem log_density (hv : 0 < v) (m y : ℝ) :
    log (gaussianPDFReal m v y) = log (peak v) - (y-m)^2/(2*v) := by
  rw [density_formula,log_mul (peak_pos hv).ne' (exp_pos _).ne',log_exp,neg_div]
  ring

theorem log_standard (y : ℝ) :
    log (gaussianPDFReal 0 1 y) = log (peak 1) - y^2/2 := by
  simpa using log_density (v := 1) zero_lt_one 0 y

theorem square_mem (m : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ => x) 2 (gaussianReal m v) :=
  memLp_id_gaussianReal' _ (by norm_num)

theorem square_integrable (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal m v) := (square_mem m v).integrable_sq

theorem square_integral (m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, x^2 ∂gaussianReal m v) = m^2 + v := by
  have h := variance_eq_sub (square_mem m v)
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at h
  simp only [Pi.pow_apply] at h
  linarith

theorem variance_scale (v : ℝ≥0) :
    (v+v) / (.mk ((√2)^2) (sq_nonneg _)) = v := by
  ext
  simp [NNReal.coe_div, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem rotated_sum (x y : ℝ) (v : ℝ≥0) :
    ((gaussianReal x v).prod (gaussianReal y v)).map
      (fun z => (z.1+z.2)/√2) = gaussianReal ((x+y)/√2) v := by
  have hs := congrArg (fun μ : Measure ℝ => μ.map (· / √2))
    (gaussianReal_conv_gaussianReal (m₁ := x) (m₂ := y) (v₁ := v) (v₂ := v))
  simp only [Measure.conv, Measure.map_map (by fun_prop : Measurable (fun z : ℝ => z / √2))
    (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1+z.2)),gaussianReal_map_div_const,
    variance_scale, Function.comp_def] at hs
  exact hs

theorem rotated_sub (x y : ℝ) (v : ℝ≥0) :
    ((gaussianReal x v).prod (gaussianReal y v)).map
      (fun z => (z.1-z.2)/√2) = gaussianReal ((x-y)/√2) v := by
  have he : ((gaussianReal x v).prod (gaussianReal y v)).map
      (Prod.map id (fun z : ℝ => -z)) = (gaussianReal x v).prod (gaussianReal (-y) v) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg,Measure.map_id,gaussianReal_map_neg]
  rw [sub_eq_add_neg x,← rotated_sum,← he,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,sub_eq_add_neg]

end Spencer.Asymptotic.Normal
