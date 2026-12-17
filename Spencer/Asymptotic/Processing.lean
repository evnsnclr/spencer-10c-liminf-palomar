module

public import Spencer.Asymptotic.Approx
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Data processing in variational form

A common Markov kernel preserves every exponential-payoff upper bound.
This allows smoothing on both sides of the matching comparison without
using a density or finite entropy of the original matching.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction
namespace Spencer.Asymptotic.Processing

open Approx

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {μ ν : Measure E} {κ : Kernel E F}

theorem integrate {f : F → ℝ} (h : Integrable f (κ ∘ₘ μ)) :
    (∫ y, f y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at h ⊢
  rw [Kernel.integral_comp h,Kernel.const_apply]

theorem integrable_integral [IsSFiniteKernel κ] {f : F → ℝ}
    (h : Integrable f (κ ∘ₘ μ)) :
    Integrable (fun x => ∫ y, f y ∂κ x) μ := by
  rw [Measure.comp_eq_comp_const_apply] at h
  exact h.integral_comp

theorem jensen {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf : Integrable f μ) (he : Integrable (fun x => Real.exp (f x)) μ) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hf he

theorem exp_integrable [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ x, f x ≤ M) :
    Integrable (fun x => Real.exp (f x)) μ := by
  refine (integrable_const (Real.exp M)).mono_nonneg
    (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
  exact Eventually.of_forall fun x => Real.exp_le_exp.mpr (hb x)

variable [TopologicalSpace F] [BorelSpace F]

theorem exp_test (T : F →ᵇ ℝ) (π : Measure F) [IsFiniteMeasure π] :
    Integrable (fun z => Real.exp (T z)) π :=
  exp_integrable T.continuous.measurable
    (fun z => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact T.norm_coe_le_norm z))

theorem integrable_test (T : F →ᵇ ℝ) (π : Measure F) [IsFiniteMeasure π] :
    Integrable (fun z => T z) π :=
  (integrable_const ‖T‖).mono' T.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => T.norm_coe_le_norm z)

omit [BorelSpace F] in
theorem abs_mean (T : F →ᵇ ℝ) (π : Measure F) [IsProbabilityMeasure π] :
    |∫ z, T z ∂π| ≤ ‖T‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := π)
    (Eventually.of_forall fun z => T.norm_coe_le_norm z)
  simpa [Real.norm_eq_abs,measureReal_def] using h

theorem data [TopologicalSpace E] [BorelSpace E] [NormalSpace E]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular]
    (κ : Kernel E F) [IsMarkovKernel κ] {d : ℝ}
    (h : ∀ T : E →ᵇ ℝ, Expr μ ν T ≤ d) (T : F →ᵇ ℝ) :
    Expr (κ ∘ₘ μ) (κ ∘ₘ ν) T ≤ d := by
  let g (x : E) := ∫ z, T z ∂κ x
  have hg : Measurable g := T.continuous.stronglyMeasurable.integral_kernel.measurable
  have hb (x : E) : |g x| ≤ ‖T‖ := abs_mean T _
  have he := Approx.bounded h hg (norm_nonneg _) hb
  have h₁ := exp_integrable (μ := ν) hg (fun x => (le_abs_self _).trans (hb x))
  have h₂ := integrable_integral (exp_test T (κ ∘ₘ ν))
  have hle : (∫ x, Real.exp (g x) ∂ν) ≤ ∫ x, ∫ z, Real.exp (T z) ∂κ x ∂ν :=
    integral_mono h₁ h₂ (fun x => jensen (integrable_test T (κ x)) (exp_test T (κ x)))
  unfold Expr at he ⊢
  rw [integrate (integrable_test T (κ ∘ₘ μ)),integrate (exp_test T (κ ∘ₘ ν))]
  exact le_trans (sub_le_sub_left (sub_le_sub_right hle 1) _) he

theorem unbounded [TopologicalSpace E] [BorelSpace E] [NormalSpace E]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular]
    (κ : Kernel E F) [IsMarkovKernel κ] [NormalSpace F]
    [(κ ∘ₘ μ + κ ∘ₘ ν).WeaklyRegular] {d : ℝ}
    (h : ∀ T : E →ᵇ ℝ, Expr μ ν T ≤ d) {f : F → ℝ} (hf : Measurable f)
    (hi : Integrable f (κ ∘ₘ μ))
    (he : Integrable (fun x => Real.exp (f x)) (κ ∘ₘ ν)) :
    Expr (κ ∘ₘ μ) (κ ∘ₘ ν) f ≤ d :=
  Approx.comparison (data κ h) hf hi he

omit [BorelSpace F] [TopologicalSpace F] in
theorem parallel [SFinite μ] [SFinite ν] (κ : Kernel E F) [IsSFiniteKernel κ] :
    (κ ∥ₖ κ) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (κ ∘ₘ ν) := by
  rw [Measure.prod_comp_left,Measure.prod_comp_right,Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp,Kernel.id_comp,Kernel.comp_id]

end Spencer.Asymptotic.Processing
