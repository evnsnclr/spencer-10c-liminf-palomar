module

public import Spencer.Asymptotic.Noise
public import Spencer.Asymptotic.Jacobian
public import Spencer.Asymptotic.Processing
public import Spencer.Asymptotic.Variational

@[expose] public section

/-!
# Four marginal constraints after smoothing

The orientation of the two child laws can be chosen freely. This lets
the geometric comparison place its extra coordinate in the direction
of smaller marginal entropy.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Spencer.Asymptotic.Directional

open Rotation Weak Noise Jacobian

structure Marginals (v : ℝ≥0) (P Q R : Single) (J : Measure Plane) : Prop where
  first : J.map Prod.fst = smooth v P
  second : J.map Prod.snd = smooth v Q
  positive : J.map posLin = smooth v R
  negative : J.map negLin = smooth v R

def Budget (v : ℝ≥0) (P Q : Single) (J : Measure Plane) (d : ℝ) :=
  ∀ T : Plane → ℝ, Measurable T → Integrable T J →
    Integrable (fun z => exp (T z)) ((smooth v P).prod (smooth v Q)) →
    Approx.Expr J ((smooth v P).prod (smooth v Q)) T ≤ d

variable {v : ℝ≥0} {P Q R : Single} {J : Measure Plane} {d : ℝ}

theorem smooth_neg (v : ℝ≥0) (μ : Single) :
    (smooth v μ).map (fun x => -x) = smooth v μ := by
  rw [smooth,Measure.map_comp _ _ measurable_neg]
  exact Measure.comp_congr (Eventually.of_forall fun x => by
    rw [Kernel.map_apply _ measurable_neg,Noise.map_neg])

theorem Marginals.swap (h : Marginals v P Q R J) :
    Marginals v Q P R (J.map Prod.swap) := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h.second
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h.first
  · rw [Measure.map_map posLin.continuous.measurable measurable_swap]
    have he : posLin ∘ Prod.swap = (posLin : Plane → ℝ) := by
      funext z
      simp [posLin_apply,add_comm]
    rw [he,h.positive]
  · rw [Measure.map_map negLin.continuous.measurable measurable_swap]
    have he : negLin ∘ Prod.swap = (fun x : ℝ => -x) ∘ negLin := by
      funext z
      simp only [Function.comp_apply,negLin_apply,Prod.fst_swap,Prod.snd_swap]
      ring
    rw [he,← Measure.map_map measurable_neg negLin.continuous.measurable,
      h.negative,smooth_neg]

theorem Budget.swap (h : Budget v P Q J d) :
    Budget v Q P (J.map Prod.swap) d := by
  intro T hm hi he
  have hs := Measure.prod_swap (μ := smooth v P) (ν := smooth v Q)
  rw [← hs] at he ⊢
  have he' : Measurable (fun z => exp (T z)) := continuous_exp.measurable.comp hm
  unfold Approx.Expr
  rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_swap.aemeasurable he'.aestronglyMeasurable]
  exact h (T ∘ Prod.swap) (hm.comp measurable_swap)
    ((integrable_map_measure hm.aestronglyMeasurable measurable_swap.aemeasurable).mp hi)
    ((integrable_map_measure he'.aestronglyMeasurable
      measurable_swap.aemeasurable).mp he)

theorem smoothed_marginals (v : ℝ≥0) (ν : Pair) :
    Marginals v (first ν) (second ν) (parent ν) (joint v ν) := by
  refine ⟨first_law v ν,second_law v ν,?_,?_⟩
  · rw [show (posLin : Plane → ℝ) = fun z => (z.1+z.2)/√2 from funext posLin_apply]
    exact plus_law v ν
  · rw [show (negLin : Plane → ℝ) = fun z => (z.1-z.2)/√2 from funext negLin_apply]
    exact minus_law v ν

theorem smoothed_product (v : ℝ≥0) (ν : Pair) :
    (noise v ∥ₖ noise v) ∘ₘ (Variational.product ν : Measure Plane) =
      (smooth v (first ν)).prod (smooth v (second ν)) :=
  Processing.parallel (μ := ((first ν).val : Measure ℝ)) (ν := ((second ν).val : Measure ℝ)) _

theorem smoothed_budget (v : ℝ≥0) {ν : Pair} (hs : Variational.Supports ν d) :
    Budget v (first ν) (second ν) (joint v ν) d := by
  intro T hm hi he
  rw [← smoothed_product v ν] at he ⊢
  exact Processing.unbounded (μ := (ν.val : Measure Plane))
    (ν := (Variational.product ν : Measure Plane)) (noise v ∥ₖ noise v) hs hm hi he

theorem smoothed_independent (v : ℝ≥0) {ν : Pair}
    (hs : ν.val = Variational.product ν) :
    joint v ν = (smooth v (first ν)).prod (smooth v (second ν)) := by
  rw [joint,hs,smoothed_product]

end Spencer.Asymptotic.Directional
