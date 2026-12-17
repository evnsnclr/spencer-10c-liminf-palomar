module

public import Spencer.Asymptotic.Tilt
public import Spencer.Asymptotic.Processing
public import Spencer.Asymptotic.Moments

@[expose] public section

/-!
# A one-sided data-processing bound

Only the coordinate charged with differential entropy receives
continuous noise. The original triangular support then bounds the
mean reward of the processed joint law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BoundedContinuousFunction
namespace Spencer.Asymptotic.OneSide

open Rotation Weak Noise Expectation Variational
open Tilt (reward baseline)

def Budget (J : Measure Plane) (P Q : Single) (d : ℝ) :=
  ∀ T : Plane →ᵇ ℝ, Approx.Expr J ((P.val : Measure ℝ).prod Q.val) T ≤ d

def kernel : Kernel Plane Plane := noise Tilt.variance ∥ₖ Kernel.id

instance : IsMarkovKernel kernel := by unfold kernel; infer_instance

def joint (J : Measure Plane) := kernel ∘ₘ J

instance (J : Measure Plane) [IsProbabilityMeasure J] : IsProbabilityMeasure (joint J) := by
  unfold joint
  infer_instance

variable {J : Measure Plane} {P Q : Single} {d : ℝ}

theorem product_law (P Q : Single) :
    kernel ∘ₘ ((P.val : Measure ℝ).prod (Q.val : Measure ℝ)) =
      (smooth Tilt.variance P).prod Q.val := by
  rw [smooth,Measure.prod_comp_left]
  rfl

theorem first_law (h : J.map Prod.fst = P.val) :
    (joint J).map Prod.fst = smooth Tilt.variance P := by
  rw [joint,smooth,← h, Measure.map_comp _ _ measurable_fst,
    ← Measure.deterministic_comp_eq_map measurable_fst, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  apply Measure.comp_congr
  refine Eventually.of_forall fun z => ?_
  rw [Kernel.map_apply _ measurable_fst,kernel,Kernel.parallelComp_apply,
    Measure.map_fst_prod, Kernel.comap_apply]
  simp

theorem reward_integrable (h : J.map Prod.fst = P.val) [IsProbabilityMeasure J] :
    Integrable reward (joint J) := by
  apply Tilt.integrable
  have hi := Moments.smooth_square Tilt.variance P
  rw [← first_law h] at hi
  exact (integrable_map_measure continuous_sq.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hi

theorem conditional (z : Plane) (h : |z.1| + |z.2| ≤ Tilt.radius) :
    baseline z.1 z.2 - 1/5000 ≤ ∫ a, reward a ∂kernel z := by
  rw [kernel,Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,
    integral_map measurable_prodMk_right.aemeasurable Tilt.continuous.aestronglyMeasurable]
  exact Tilt.kernel h

theorem square (J : Measure Plane) {f : Plane → ℝ} (hf : Measurable f)
    (h : J.map f = P.val) (he : energy P = 1) :
    Mean J (fun z => (f z)^2) 1 := by
  have hm : MeasurePreserving f J P.val := ⟨hf,h⟩
  refine ⟨hm.integrable_comp_of_integrable (moment P).1, ?_⟩
  rw [← he,energy,← h,integral_map hf.aemeasurable continuous_sq.aestronglyMeasurable]

theorem reward_mean [IsProbabilityMeasure J]
    (hP : J.map Prod.fst = P.val) (hQ : J.map Prod.snd = Q.val)
    (he : energy P = 1) (hf : energy Q = 1)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ Tilt.radius) :
    153/50 - 1/5000 ≤ ∫ z, reward z ∂joint J := by
  have hp := square J measurable_fst hP he
  have hq := square J measurable_snd hQ hf
  have h := ((hp.scale (7/2*(9/25))).add (hq.scale (5*(9/25)))).sub (constant (1/5000))
  rw [show (7:ℝ)/2*(9/25)*1+5*(9/25)*1 = 153/50 by norm_num] at h
  have hi := reward_integrable hP
  rw [joint,Processing.integrate hi,← h.value]
  exact integral_mono_ae h.integrable (Processing.integrable_integral hi) (ht.mono conditional)

theorem Budget.processed [IsProbabilityMeasure J] (h : Budget J P Q d)
    {T : Plane → ℝ} (hm : Measurable T) (hi : Integrable T (joint J))
    (he : Integrable (fun z => exp (T z)) ((smooth Tilt.variance P).prod Q.val)) :
    Approx.Expr (joint J) ((smooth Tilt.variance P).prod Q.val) T ≤ d := by
  rw [← product_law] at he ⊢
  exact Processing.unbounded (μ := J) (ν := ((P.val : Measure ℝ).prod Q.val))
    kernel h hm hi he

theorem Budget.swap (h : Budget J P Q d) : Budget (J.map Prod.swap) Q P d := by
  intro T
  let F : Plane →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => T z.swap) (T.continuous.comp continuous_swap) ‖T‖
    (fun z => T.norm_coe_le_norm z.swap)
  have he : Measurable (fun z => exp (T z)) := T.continuous.rexp.measurable
  have hs := Measure.prod_swap (μ := (P.val : Measure ℝ)) (ν := (Q.val : Measure ℝ))
  rw [← hs,Approx.Expr,
    integral_map measurable_swap.aemeasurable T.continuous.aestronglyMeasurable,
    integral_map measurable_swap.aemeasurable he.aestronglyMeasurable]
  exact h F

end Spencer.Asymptotic.OneSide
