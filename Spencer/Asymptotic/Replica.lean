module

public import Spencer.Asymptotic.ConditionalBound

@[expose] public section

/-!
# A quadratic conditional exponential moment

For T(x,y) charge half the entropy of the continuously smoothed
coordinate. By two independent copies y,z of the raw coordinate, it
suffices to integrate exp(T(x,y)+T(x,z)) over x and the product of
the raw laws. This keeps the triangular support of each raw slice.
-/

noncomputable section

open MeasureTheory Real Filter
namespace Spencer.Asymptotic.Replica

open Rotation Weak Noise Blur Differential OneSide Variational
local notation "v₀" => Tilt.variance

def weight (T : Plane → ℝ) (w : ℝ × Plane) :=
  exp (T (w.1,w.2.1) + T (w.1,w.2.2))

def density (Q : Single) (T : Plane → ℝ) (x : ℝ) :=
  ∫ y, exp (T (x,y)) ∂Q.val

variable {P Q : Single} {T U : Plane → ℝ} {A : ℝ}

theorem density_square (Q : Single) (T : Plane → ℝ) (x : ℝ) :
    (density Q T x)^2 = ∫ w, weight T (x,w) ∂((Q.val : Measure ℝ).prod Q.val) := by
  simp only [density,weight,exp_add]
  rw [integral_prod_mul (fun y => exp (T (x,y))) (fun y => exp (T (x,y))),sq]

theorem product_bound {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    {G : E × F → ℝ} {u : F → ℝ}
    (hm : StronglyMeasurable G) (hp : ∀ z, 0 < G z) (hu : Integrable u ν)
    (hi : ∀ y, Integrable (fun x => G (x,y)) μ)
    (he : ∀ y, (∫ x, G (x,y) ∂μ) ≤ u y) :
    Integrable G (μ.prod ν) ∧ (∫ z, G z ∂(μ.prod ν)) ≤ ∫ y, u y ∂ν := by
  have hj : Integrable (fun y => ∫ x, G (x,y) ∂μ) ν :=
    hu.mono_nonneg hm.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun _ => integral_nonneg fun _ => (hp _).le)
      (Eventually.of_forall he)
  have hk : Integrable G (μ.prod ν) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    simp only [Real.norm_eq_abs,abs_of_pos (hp _)]
    exact ⟨Eventually.of_forall hi,hj⟩
  refine ⟨hk,?_⟩
  rw [integral_prod_symm _ hk]
  exact integral_mono hj hu he

theorem square_bound (hT : Continuous T)
    (hu : Integrable U ((Q.val : Measure ℝ).prod Q.val))
    (hi : ∀ w, Integrable (fun x => weight T (x,w)))
    (he : ∀ w, (∫ x, weight T (x,w)) ≤ U w) :
    Integrable (fun x => (density Q T x)^2) ∧
      (∫ x, (density Q T x)^2) ≤ ∫ y, U y ∂((Q.val : Measure ℝ).prod Q.val) := by
  have hm : Continuous (weight T) := by unfold weight; fun_prop
  obtain ⟨hj,hk⟩ := product_bound hm.stronglyMeasurable (fun _ => exp_pos _) hu hi he
  simp_rw [density_square]
  rw [integral_prod _ hj] at hk
  exact ⟨hj.integral_prod_left,hk⟩

def test (P : Single) (T : Plane → ℝ) (A : ℝ) (z : Plane) :=
  T z - 1/2*log (pdf v₀ P z.1) - 1/2*log A

theorem continuous_test (P : Single) (A : ℝ) (hT : Continuous T) :
    Continuous (test P T A) :=
  (hT.sub (continuous_const.mul (((pdf_continuous Tilt.variance_pos P).log
    fun x => (pdf_pos Tilt.variance_pos P x).ne').comp continuous_fst))).sub continuous_const

def factor (P : Single) (A x : ℝ) :=
  pdf v₀ P x * exp (-(1/2*log (pdf v₀ P x)) - 1/2*log A)

theorem factor_sq (P : Single) (x : ℝ) (ha : 0 < A) :
    (factor P A x)^2 = pdf v₀ P x / A := by
  have hp := pdf_pos Tilt.variance_pos P x
  rw [factor,mul_pow,sq (exp _),← exp_add]
  rw [show -(1/2*log (pdf v₀ P x)) - 1/2*log A +
      (-(1/2*log (pdf v₀ P x)) - 1/2*log A) =
      -(log (pdf v₀ P x)) - log A by ring,exp_sub,exp_neg,exp_log ha,exp_log hp]
  field_simp

theorem half_bound (P : Single) (x b : ℝ) (ha : 0 < A) :
    factor P A x * b ≤ (pdf v₀ P x + b^2/A)/2 := by
  have h := factor_sq P x ha
  rw [eq_div_iff ha.ne'] at h
  rw [← h]
  field_simp
  nlinarith [sq_nonneg (A * factor P A x - b)]

theorem cancel (P : Single) (A : ℝ) (T : Plane → ℝ) (z : Plane) :
    pdf v₀ P z.1 * exp (test P T A z) = factor P A z.1 * exp (T z) := by
  unfold factor test
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem product_test (P : Single) (ha : 0 < A) (hT : Continuous T)
    {b : ℝ} (hb : ∀ z, T z ≤ b)
    (hi : Integrable (fun x => (density Q T x)^2))
    (he : (∫ x, (density Q T x)^2) ≤ A) :
    Integrable (fun z => exp (test P T A z)) ((smooth v₀ P).prod Q.val) ∧
    (∫ z, exp (test P T A z) ∂((smooth v₀ P).prod Q.val)) ≤ 1 := by
  have hm : Measurable (fun z : Plane => pdf v₀ P z.1) :=
    (pdf_continuous Tilt.variance_pos P).measurable.comp measurable_fst
  have hp (z : Plane) := pdf_pos Tilt.variance_pos P z.1
  rw [Blur.integrable hm hp (ConditionalBound.product_eq P Q),
    Blur.integrate hm hp (ConditionalBound.product_eq P Q)]
  simp_rw [cancel]
  let G (z : Plane) := factor P A z.1 * exp (T z)
  have hg : Continuous G := by
    have hc := (pdf_continuous Tilt.variance_pos P).log
      fun x => (pdf_pos Tilt.variance_pos P x).ne'
    have hd := pdf_continuous Tilt.variance_pos P
    exact ((hd.comp continuous_fst).mul (((continuous_const.mul
      (hc.comp continuous_fst)).neg.sub continuous_const).rexp)).mul hT.rexp
  have hpos (z : Plane) : 0 < G z :=
    mul_pos (mul_pos (hp z) (exp_pos _)) (exp_pos _)
  have hs (x : ℝ) : Integrable (fun y => G (x,y)) Q.val := by
    have hh : Integrable (fun y => exp (T (x,y))) Q.val :=
      (integrable_const (exp b)).mono_nonneg
        (by exact (show Continuous (fun y => exp (T (x,y))) by fun_prop).aestronglyMeasurable)
        (Eventually.of_forall fun _ => (exp_pos _).le)
        (Eventually.of_forall fun y => exp_le_exp.mpr (hb (x,y)))
    exact hh.const_mul (factor P A x)
  have hd := pdf_density Tilt.variance_pos P
  let u (x : ℝ) := (pdf v₀ P x + (density Q T x)^2/A)/2
  have hu : Integrable u := (hd.integrable.add (hi.div_const A)).div_const _
  have hl (x : ℝ) : (∫ y, G (x,y) ∂Q.val) ≤ u x := by
    change (∫ y, factor P A x * exp (T (x,y)) ∂Q.val) ≤ u x
    rw [integral_const_mul]
    exact half_bound P x (density Q T x) ha
  have hj : Integrable (fun x => ∫ y, G (x,y) ∂Q.val) :=
    hu.mono_nonneg hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun _ => integral_nonneg fun _ => (hpos _).le)
      (Eventually.of_forall hl)
  have hk : Integrable G (volume.prod (Q.val : Measure ℝ)) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    simp only [Real.norm_eq_abs,abs_of_pos (hpos _)]
    exact ⟨Eventually.of_forall hs,hj⟩
  refine ⟨hk,?_⟩
  change (∫ z, G z ∂(volume.prod (Q.val : Measure ℝ))) ≤ 1
  rw [integral_prod _ hk]
  apply (integral_mono hj hu hl).trans
  unfold u
  rw [integral_div,integral_add hd.integrable (hi.div_const _),integral_div,hd.total]
  linarith [(div_le_one ha).mpr he]

variable {J : Measure Plane} {d : ℝ}

theorem entropy_bound [IsProbabilityMeasure J] (hb : Budget J P Q d)
    (hP : J.map Prod.fst = P.val)
    (ha : 0 < A) (hT : Continuous T) {b : ℝ} (hT' : ∀ z, T z ≤ b)
    (hr : Integrable T (joint J))
    (hu : Integrable U ((Q.val : Measure ℝ).prod Q.val))
    (hm : (∫ y, U y ∂((Q.val : Measure ℝ).prod Q.val)) ≤ A)
    (hi : ∀ w, Integrable (fun x => weight T (x,w)))
    (he : ∀ w, (∫ x, weight T (x,w)) ≤ U w) :
    (∫ z, T z ∂joint J) + entropy v₀ P / 2 - log A / 2 ≤ d := by
  have hlog := (Expectation.projection Tilt.variance_pos measurable_fst (first_law hP)).scale (1/2)
  have hs : Integrable (fun z => T z - 1/2*log (pdf v₀ P z.1)) (joint J) :=
    hr.sub hlog.integrable
  have ht : Integrable (test P T A) (joint J) := hs.sub (integrable_const _)
  obtain ⟨hi',he'⟩ := square_bound hT hu hi he
  obtain ⟨hk,hk'⟩ := product_test P ha hT hT' hi' (he'.trans hm)
  have hl := hb.processed (continuous_test P A hT).measurable ht hk
  have hx : (∫ z, test P T A z ∂joint J) ≤ d := by
    unfold Approx.Expr at hl
    linarith
  unfold test at hx
  rw [integral_sub hs (integrable_const _),integral_sub hr hlog.integrable,
    hlog.value,integral_const,probReal_univ,one_smul] at hx
  linarith

end Spencer.Asymptotic.Replica
