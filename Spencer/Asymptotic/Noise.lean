module

public import Spencer.Asymptotic.Normal
public import Spencer.Asymptotic.Rotation
public import Mathlib.Probability.Kernel.Composition.Lemmas

@[expose] public section

/-!
# Symmetrization and Gaussian noise

The averaged law of the two absolute projections is used to define
the recursive parent. After independent symmetrization and smoothing,
either signed projection alone has the smoothed parent law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace Spencer.Asymptotic.Noise

open Spencer.Asymptotic.Normal Rotation Weak Atomic

def noise (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x => (2 : ℝ≥0∞)⁻¹ • (gaussianReal x v + gaussianReal (-x) v), by
    have hp : Measurable (fun x => gaussianReal x v) :=
      measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul]
    have h := (Measure.measurable_coe hs).comp hp
    exact measurable_const.mul (h.add (h.comp measurable_neg))⟩

theorem apply (v : ℝ≥0) (x : ℝ) :
    noise v x = (2 : ℝ≥0∞)⁻¹ • (gaussianReal x v + gaussianReal (-x) v) := rfl

instance (v : ℝ≥0) : IsMarkovKernel (noise v) := by
  constructor
  intro x
  constructor
  rw [apply,Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,
    one_add_one_eq_two,smul_eq_mul,ENNReal.inv_mul_cancel (by norm_num) (by simp)]

theorem neg (v : ℝ≥0) (x : ℝ) : noise v (-x) = noise v x := by
  rw [apply,apply,neg_neg,add_comm]

theorem abs_eq (v : ℝ≥0) (x : ℝ) : noise v |x| = noise v x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg]

theorem map_neg (v : ℝ≥0) (x : ℝ) :
    (noise v x).map (fun y => -y) = noise v x := by
  rw [apply,Measure.map_smul _ measurable_neg.aemeasurable,Measure.map_add _ _ measurable_neg,gaussianReal_map_neg,
    gaussianReal_map_neg,neg_neg,add_comm]

theorem positive_direction (v : ℝ≥0) (x y : ℝ) :
    ((noise v x).prod (noise v y)).map (fun z => (z.1+z.2)/√2) =
    (2 : ℝ≥0∞)⁻¹ • (noise v (plus (x,y)) + noise v (minus (x,y))) := by
  have hm : Measurable (fun z : ℝ × ℝ => (z.1+z.2)/√2) := by fun_prop
  simp only [plus,minus,abs_eq]
  simp only [apply,Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.add_prod,Measure.prod_add,Measure.map_smul _ hm.aemeasurable,
    Measure.map_add _ _ hm,rotated_sum]
  rw [show (-x+y)/√2 = -((x-y)/√2) by ring,show (-x+-y)/√2 = -((x+y)/√2) by ring,
    ← sub_eq_add_neg x y]
  simp only [smul_add]
  ac_rfl

theorem negative_direction (v : ℝ≥0) (x y : ℝ) :
    ((noise v x).prod (noise v y)).map (fun z => (z.1-z.2)/√2) =
    (2 : ℝ≥0∞)⁻¹ • (noise v (plus (x,y)) + noise v (minus (x,y))) := by
  rw [← positive_direction]
  have hm := Measure.map_prod_map (noise v x) (noise v y) measurable_id
    (measurable_neg : Measurable (fun y : ℝ => -y))
  rw [Measure.map_id,map_neg] at hm
  conv => rhs; rw [hm, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,sub_eq_add_neg]

def smooth (v : ℝ≥0) (μ : Single) : Measure ℝ :=
  noise v ∘ₘ (μ.val : Measure ℝ)

def joint (v : ℝ≥0) (ν : Pair) : Measure (ℝ × ℝ) :=
  (noise v ∥ₖ noise v) ∘ₘ (ν.val : Measure (ℝ × ℝ))

instance (v : ℝ≥0) (μ : Single) : IsProbabilityMeasure (smooth v μ) := by
  unfold smooth
  infer_instance

instance (v : ℝ≥0) (ν : Pair) : IsProbabilityMeasure (joint v ν) := by
  unfold joint
  infer_instance

theorem first_law (v : ℝ≥0) (ν : Pair) :
    (joint v ν).map Prod.fst = smooth v (first ν) := by
  change _ = noise v ∘ₘ (ν.val : Measure (ℝ × ℝ)).map Prod.fst
  rw [joint,Measure.map_comp _ _ measurable_fst,
    ← Measure.deterministic_comp_eq_map measurable_fst,Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  apply Measure.comp_congr
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Kernel.map_apply _ measurable_fst, Kernel.parallelComp_apply,
    Measure.map_fst_prod,Kernel.comap_apply]
  simp

theorem second_law (v : ℝ≥0) (ν : Pair) :
    (joint v ν).map Prod.snd = smooth v (second ν) := by
  change _ = noise v ∘ₘ (ν.val : Measure (ℝ × ℝ)).map Prod.snd
  rw [joint,Measure.map_comp _ _ measurable_snd,
    ← Measure.deterministic_comp_eq_map measurable_snd,Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  apply Measure.comp_congr
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Kernel.map_apply _ measurable_snd, Kernel.parallelComp_apply,
    Measure.map_snd_prod,Kernel.comap_apply]
  simp

theorem parent_law (v : ℝ≥0) (ν : Pair) (r : ℝ × ℝ → ℝ)
    (hr : Measurable r) (h : ∀ x y : ℝ,
      ((noise v x).prod (noise v y)).map r =
        (2 : ℝ≥0∞)⁻¹ • (noise v (plus (x,y)) + noise v (minus (x,y)))) :
    (joint v ν).map r = smooth v (parent ν) := by
  let ρ := (ν.val : Measure (ℝ × ℝ))
  change _ = noise v ∘ₘ ((2 : ℝ≥0∞)⁻¹ • (ρ.map plus + ρ.map minus))
  rw [joint,Measure.map_comp _ _ hr,Measure.comp_smul,Measure.comp_add]
  ext s hs
  rw [Measure.smul_apply,Measure.add_apply,
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  rw [lintegral_map (Kernel.measurable_coe _ hs) continuous_plus.measurable,
    lintegral_map (Kernel.measurable_coe _ hs) continuous_minus.measurable]
  have hp : Measurable (fun a => noise v (plus a) s) :=
    (Kernel.measurable_coe (noise v) hs).comp continuous_plus.measurable
  have hm : Measurable (fun a => noise v (minus a) s) :=
    (Kernel.measurable_coe (noise v) hs).comp continuous_minus.measurable
  have ha : Measurable (fun a => noise v (plus a) s + noise v (minus a) s) := hp.add hm
  rw [← lintegral_add_left hp,smul_eq_mul,← lintegral_const_mul _ ha]
  exact lintegral_congr fun z => by
    rw [Kernel.map_apply _ hr,Kernel.parallelComp_apply,h,Measure.smul_apply,Measure.add_apply]
    rfl

theorem plus_law (v : ℝ≥0) (ν : Pair) :
    (joint v ν).map (fun z => (z.1+z.2)/√2) = smooth v (parent ν) :=
  parent_law v ν _ (by fun_prop) (positive_direction v)

theorem minus_law (v : ℝ≥0) (ν : Pair) :
    (joint v ν).map (fun z => (z.1-z.2)/√2) = smooth v (parent ν) :=
  parent_law v ν _ (by fun_prop) (negative_direction v)

end Spencer.Asymptotic.Noise
