module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Spencer.Asymptotic.Lottery

@[expose] public section

/-!
# Finite atomic laws and equal mixtures

The empirical law handles repeated observations with multiplicity.
Integration against an empirical probability is the uniform finite
mean, including for unbounded functions.
-/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal BoundedContinuousFunction
namespace Spencer.Asymptotic.Atomic

open Lottery

variable {E Ω : Type*} [MeasurableSpace E] [Fintype Ω] [Nonempty Ω]

def samples (v : Ω → E) : ProbabilityMeasure E :=
  ⟨(Fintype.card Ω : ℝ≥0∞)⁻¹ • (∑ ω, Measure.dirac (v ω)), by
    constructor
    have hp : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by positivity
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top _)]⟩

theorem integral_samples [MeasurableSingletonClass E] (v : Ω → E) (f : E → ℝ) :
    (∫ x, f x ∂(samples v)) = mean (fun ω => f (v ω)) := by
  change (∫ x, f x ∂((Fintype.card Ω : ℝ≥0∞)⁻¹ • ∑ ω, Measure.dirac (v ω))) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac,mean,div_eq_inv_mul]

def mix (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(2 : ℝ≥0∞)⁻¹ • ((μ : Measure E) + (ν : Measure E)), by
    constructor
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
      one_add_one_eq_two,smul_eq_mul,ENNReal.inv_mul_cancel (by norm_num) (by simp)]⟩

theorem integral_mix {μ ν : ProbabilityMeasure E} {f : E → ℝ}
    (h : Integrable f μ) (k : Integrable f ν) :
    (∫ x, f x ∂(mix μ ν)) = ((∫ x, f x ∂μ) + ∫ x, f x ∂ν) / 2 := by
  change (∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • ((μ : Measure E) + (ν : Measure E)))) = _
  rw [integral_smul_measure,integral_add_measure h k,smul_eq_mul]
  simp [div_eq_inv_mul]

variable [TopologicalSpace E] [BorelSpace E]

theorem integrable_bcf (f : E →ᵇ ℝ) (μ : ProbabilityMeasure E) :
    Integrable (fun x => f x) μ := f.integrable (μ : Measure E)

theorem continuous_mix :
    Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E => mix p.1 p.2) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  simp_rw [integral_mix (integrable_bcf f _) (integrable_bcf f _)]
  exact ((h.comp continuous_fst).add (h.comp continuous_snd)).div_const 2

theorem equal [HasOuterApproxClosed E] {μ ν : ProbabilityMeasure E}
    (h : ∀ f : E →ᵇ ℝ, (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure E) = (ν : Measure E)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure h

variable {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
  {g : E → F}

def push (hg : Continuous g) (μ : ProbabilityMeasure E) : ProbabilityMeasure F :=
  μ.map g

theorem integral_push (hg : Continuous g) (μ : ProbabilityMeasure E)
    {f : F → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(push hg μ)) = ∫ x, f (g x) ∂μ :=
  integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable

theorem continuous_push (hg : Continuous g) : Continuous (push hg) :=
  ProbabilityMeasure.continuous_map hg

theorem push_samples [MeasurableSingletonClass E] [MeasurableSingletonClass F]
    [HasOuterApproxClosed F] (hg : Continuous g) (v : Ω → E) :
    push hg (samples v) = samples (fun i => g (v i)) := by
  apply equal
  intro f
  rw [integral_push hg _ f.continuous,integral_samples,integral_samples]

end Spencer.Asymptotic.Atomic
