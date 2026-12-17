module

public import Spencer.Asymptotic.Geometric
public import Spencer.Asymptotic.Blur
public import Spencer.Asymptotic.Gibbs

@[expose] public section

/-!
# Exponential test from the geometric comparison

Its partition function is at most one. Equality of the expected
logarithmic test to zero against the reference product forces pointwise
equality by strict convexity and support.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal
namespace Spencer.Asymptotic.PartitionFunction

open Rotation Weak Noise Jacobian Blur Geometric

variable {v : ℝ≥0} {P Q R : Single} {t : ℝ}

def product (v : ℝ≥0) (P Q : Single) := (smooth v P).prod (smooth v Q)

def weight (v : ℝ≥0) (P Q : Single) (z : Plane) := pdf v P z.1 * pdf v Q z.2

def test (v : ℝ≥0) (P Q R : Single) (t : ℝ) (z : Plane) :=
  exponent t (pdf v R) (pdf v Q) z - (log (pdf v P z.1) + log (pdf v Q z.2))

theorem weight_pos (hv : 0 < v) (P Q : Single) (z : Plane) :
    0 < weight v P Q z :=
  mul_pos (pdf_pos hv _ _) (pdf_pos hv _ _)

theorem weight_continuous (hv : 0 < v) (P Q : Single) : Continuous (weight v P Q) :=
  ((pdf_continuous hv P).comp continuous_fst).mul ((pdf_continuous hv Q).comp continuous_snd)

theorem product_eq (hv : 0 < v) (P Q : Single) :
    product v P Q = volume.withDensity (fun z => ENNReal.ofReal (weight v P Q z)) := by
  rw [product,smooth_eq hv,smooth_eq hv,
    prod_withDensity (pdf_continuous hv P).measurable.ennreal_ofReal
      (pdf_continuous hv Q).measurable.ennreal_ofReal]
  simp only [weight,ENNReal.ofReal_mul (pdf_pos hv _ _).le]
  rfl

theorem product_dominates (hv : 0 < v) (P Q : Single) :
    volume ≪ product v P Q := by
  rw [product_eq hv]
  exact withDensity_absolutelyContinuous' (weight_continuous hv _ _).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (weight_pos hv P Q z)).ne')

theorem continuous_test (hv : 0 < v) (P Q R : Single) (t : ℝ) :
    Continuous (test v P Q R t) := by
  have h (μ : Single) := (pdf_continuous hv μ).log fun y => (pdf_pos hv μ y).ne'
  exact (((continuous_const.mul (((h R).comp posLin.continuous).add
    ((h R).comp negLin.continuous))).add (continuous_const.mul
      ((h Q).comp continuous_snd))).add continuous_const).sub
        (((h P).comp continuous_fst).add ((h Q).comp continuous_snd))

theorem cancel (hv : 0 < v) (P Q R : Single) (t : ℝ) (z : Plane) :
    weight v P Q z * exp (test v P Q R t z) =
      integrand t (pdf v R) (pdf v Q) z := by
  rw [test,Real.exp_sub,Real.exp_add,Real.exp_log (pdf_pos hv _ _),
    Real.exp_log (pdf_pos hv _ _)]
  exact mul_div_cancel₀ _ (weight_pos hv P Q z).ne'

theorem partition (hv : 0 < v) (P Q R : Single) (ht : 0 < t) (ht' : t ≤ 1) :
    Integrable (fun z => exp (test v P Q R t z)) (product v P Q) ∧
    (∫ z, exp (test v P Q R t z) ∂product v P Q) ≤ 1 := by
  have h := Geometric.bound (Gibbs.gaussian_density (u := 1) zero_lt_one)
    Normal.log_standard ht ht' (pdf_density hv R) (pdf_density hv Q)
  rw [Blur.integrable (weight_continuous hv _ _).measurable (weight_pos hv P Q)
    (product_eq hv P Q),Blur.integrate (weight_continuous hv _ _).measurable (weight_pos hv P Q)
    (product_eq hv P Q)]
  simp_rw [cancel hv]
  exact h

theorem strict {J : Measure Plane} [IsProbabilityMeasure J] (hj : volume ≪ J)
    {T : Plane → ℝ} (hc : Continuous T) (hi : Integrable T J)
    (he : Integrable (fun z => exp (T z)) J) (hm : (∫ z, T z ∂J) = 0)
    (hp : (∫ z, exp (T z) ∂J) ≤ 1) :
    ∀ z, T z = 0 := by
  have hn (z : Plane) : 0 ≤ exp (T z) - (T z + 1) :=
    sub_nonneg.mpr (Real.add_one_le_exp _)
  have hzero : (∫ z, exp (T z) - (T z + 1) ∂J) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    have ha : Integrable (fun z => T z + 1) J := hi.add (integrable_const _)
    rw [integral_sub he ha,integral_add hi (integrable_const _),hm]
    simpa using sub_nonpos.mpr hp
  have hae : T =ᵐ[J] (fun _ => 0) := by
    have heq := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn)
      (he.sub (hi.add (integrable_const _)))).mp hzero
    filter_upwards [heq] with z hz
    change exp (T z) - (T z + 1) = 0 at hz
    by_contra h
    exact (Real.add_one_lt_exp h).ne (sub_eq_zero.mp hz).symm
  exact congrFun (Measure.eq_of_ae_eq (hj.ae_eq hae) hc continuous_const)

end Spencer.Asymptotic.PartitionFunction
