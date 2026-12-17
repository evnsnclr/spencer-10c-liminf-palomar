module

public import Spencer.Asymptotic.OneSide
public import Spencer.Asymptotic.SectionPrice
public import Spencer.Asymptotic.Power

@[expose] public section

/-!
# Conditional entropy comparison on the triangular face

Only one child is charged with entropy. Subtract its smoothed
logarithmic density in an exponential test. The product integral
then reduces to the uniform estimate on triangular slices.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal
namespace Spencer.Asymptotic.ConditionalBound

open Rotation Weak Noise Variational Blur Differential
open Tilt (reward)
open OneSide (Budget)

local notation "v₀" => Tilt.variance

def test (P : Single) (z : Plane) :=
  reward z - log (pdf v₀ P z.1) - log 20

theorem continuous_test (P : Single) : Continuous (test P) :=
  (Tilt.continuous.sub (((pdf_continuous Tilt.variance_pos P).log
    fun x => (pdf_pos Tilt.variance_pos P x).ne').comp continuous_fst)).sub continuous_const

theorem product_eq (P Q : Single) :
    (smooth v₀ P).prod Q.val = (volume.prod (Q.val : Measure ℝ)).withDensity
      (fun z => ENNReal.ofReal (pdf v₀ P z.1)) := by
  rw [smooth_eq Tilt.variance_pos,
    prod_withDensity_left (pdf_continuous Tilt.variance_pos _).measurable.ennreal_ofReal]

theorem cancel (P : Single) (z : Plane) :
    pdf v₀ P z.1 * exp (test P z) = exp (reward z) / 20 := by
  rw [test,Real.exp_sub,Real.exp_sub,Real.exp_log (pdf_pos Tilt.variance_pos _ _),
    Real.exp_log (by norm_num),← mul_div_assoc,
    mul_div_cancel₀ _ (pdf_pos Tilt.variance_pos _ _).ne']

theorem product_test (P Q : Single) :
    Integrable (fun z => exp (test P z)) ((smooth v₀ P).prod Q.val) ∧
    (∫ z, exp (test P z) ∂((smooth v₀ P).prod Q.val)) ≤ 1 := by
  have hm : Measurable (fun z : Plane => pdf v₀ P z.1) :=
    (pdf_continuous Tilt.variance_pos P).measurable.comp measurable_fst
  have hp (z : Plane) := pdf_pos Tilt.variance_pos P z.1
  rw [Blur.integrable hm hp (product_eq P Q),Blur.integrate hm hp (product_eq P Q)]
  simp_rw [cancel]
  obtain ⟨hi,he⟩ := SectionPrice.product_bound Q
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ (by norm_num),one_mul]
  exact he

variable {J : Measure Plane} {P Q : Single} {d : ℝ}

theorem entropy_bound [IsProbabilityMeasure J] (hb : Budget J P Q d)
    (hP : J.map Prod.fst = P.val) (hQ : J.map Prod.snd = Q.val)
    (he : energy P = 1) (hf : energy Q = 1)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ Tilt.radius) :
    entropy v₀ P + 63/1000 ≤ d := by
  have hr := OneSide.reward_integrable hP
  have hlog := Expectation.projection Tilt.variance_pos measurable_fst (OneSide.first_law hP)
  have hs : Integrable (fun z => reward z - log (pdf v₀ P z.1)) (OneSide.joint J) :=
    hr.sub hlog.integrable
  have hi : Integrable (test P) (OneSide.joint J) := hs.sub (integrable_const _)
  obtain ⟨hk,hk'⟩ := product_test P Q
  have hl := hb.processed (continuous_test P).measurable hi hk
  have hx : (∫ z, test P z ∂OneSide.joint J) ≤ d := by
    unfold Approx.Expr at hl
    linarith
  unfold test at hx
  rw [integral_sub hs (integrable_const _),integral_sub hr hlog.integrable,
    hlog.value,integral_const,probReal_univ,one_smul] at hx
  have h₂ := OneSide.reward_mean hP hQ he hf ht
  have h₂₀ : log 20 = 2*log 2 + log 5 := by
    rw [show (20:ℝ) = 2^2*5 by norm_num,
      log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]

theorem both {ν : Pair} (hd : Supports ν d)
    (hP : energy (first ν) = 1) (hQ : energy (second ν) = 1)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1| + |z.2| ≤ Tilt.radius) :
    entropy v₀ (first ν) + 63/1000 ≤ d ∧ entropy v₀ (second ν) + 63/1000 ≤ d := by
  have h : Budget (ν.val : Measure Plane) (first ν) (second ν) d := hd
  have := (Measure.isProbabilityMeasure_map_iff (μ := (ν.val : Measure Plane))
    measurable_swap.aemeasurable).mpr inferInstance
  refine ⟨entropy_bound h rfl rfl hP hQ ht,entropy_bound h.swap ?_ ?_ hQ hP ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  · rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  · have hm : MeasurableSet {z : Plane | |z.1| + |z.2| ≤ Tilt.radius} :=
      measurableSet_le (continuous_fst.abs.add continuous_snd.abs).measurable measurable_const
    rw [ae_map_iff measurable_swap.aemeasurable hm]
    exact ht.mono fun z hz => by simpa [add_comm] using hz

end Spencer.Asymptotic.ConditionalBound
