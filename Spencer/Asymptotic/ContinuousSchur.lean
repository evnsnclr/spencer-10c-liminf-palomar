module

public import Spencer.Asymptotic.Replica

@[expose] public section

/-!
# A continuous Schur test for a symmetric exponential kernel

An integrated slice bound against a positive continuous weight
permits charging half the differential entropy of each child.
-/

noncomputable section
open MeasureTheory Real Filter

namespace Spencer.Asymptotic.ContinuousSchur

open Rotation Weak Variational Blur Differential Noise
open PartitionFunction (weight weight_pos weight_continuous product_eq)

local notation "v₀" => Tilt.variance

structure Bound (T : Plane → ℝ) (W : ℝ → ℝ) (A : ℝ) : Prop where
  continuous : Continuous T
  symmetric : ∀ x y, T (x,y) = T (y,x)
  regular : Continuous W
  positive : ∀ x, 0 < W x
  size : 0 < A
  integrable : ∀ y, Integrable (fun x => exp (T (x,y))*W x)
  strip : ∀ y, (∫ x, exp (T (x,y))*W x) ≤ A*W y

variable {T : Plane → ℝ} {W : ℝ → ℝ} {A : ℝ}

def term (T : Plane → ℝ) (W : ℝ → ℝ) (P : Single) (z : Plane) :=
  (pdf v₀ P z.2/W z.2)*(exp (T z)*W z.1)

theorem term_pos (h : Bound T W A) (P : Single) (z : Plane) :
    0 < term T W P z :=
  mul_pos (div_pos (pdf_pos Tilt.variance_pos _ _) (h.positive _))
    (mul_pos (exp_pos _) (h.positive _))

theorem term_continuous (h : Bound T W A) (P : Single) :
    Continuous (term T W P) :=
  (((pdf_continuous Tilt.variance_pos P).comp continuous_snd).div
    (h.regular.comp continuous_snd) (fun _ => (h.positive _).ne')).mul
      (h.continuous.rexp.mul (h.regular.comp continuous_fst))

theorem term_integral (h : Bound T W A) (P : Single) :
    Integrable (term T W P) ∧ (∫ z, term T W P z) ≤ A := by
  have hp := pdf_density Tilt.variance_pos P
  have hi (y : ℝ) : Integrable (fun x => term T W P (x,y)) :=
    (h.integrable y).const_mul (pdf v₀ P y/W y)
  have he (y : ℝ) : (∫ x, term T W P (x,y)) ≤ A*pdf v₀ P y := by
    have hw := h.positive y
    simp only [term]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.strip y)
      (div_nonneg (hp.positive y).le hw.le)).trans_eq (by field_simp)
  obtain ⟨hj,hk⟩ := Replica.product_bound (term_continuous h P).stronglyMeasurable
    (term_pos h P) (hp.integrable.const_mul A) hi he
  rw [integral_const_mul,hp.total,mul_one] at hk
  exact ⟨hj,hk⟩

theorem swap_integral (h : Bound T W A) (P : Single) :
    Integrable (fun z : Plane => term T W P z.swap) ∧ (∫ z : Plane, term T W P z.swap) ≤ A := by
  obtain ⟨hi,he⟩ := term_integral h P
  have hj : Integrable (term T W P) (volume.prod volume) := hi
  refine ⟨hj.swap,?_⟩
  change (∫ z, term T W P z.swap ∂(volume.prod volume)) ≤ A
  rw [integral_prod_swap]
  exact he

def test (T : Plane → ℝ) (A : ℝ) (P Q : Single) (z : Plane) :=
  T z - 1/2*(log (pdf v₀ P z.1)+log (pdf v₀ Q z.2)) - log A

theorem continuous_test (h : Bound T W A) (P Q : Single) :
    Continuous (test T A P Q) := by
  have he (R : Single) := (pdf_continuous Tilt.variance_pos R).log
    fun x => (pdf_pos Tilt.variance_pos R x).ne'
  exact (h.continuous.sub (continuous_const.mul (((he P).comp continuous_fst).add
    ((he Q).comp continuous_snd)))).sub continuous_const

theorem scalar {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (t : ℝ) :
    p*q*exp (t-1/2*(log p+log q)-log A) ≤
      (q/b*(exp t*a)+p/a*(exp t*b))/(2*A) := by
  let z := exp (1/2*(log p+log q))
  have hz : 0 < z := exp_pos _
  have he : z*z = p*q := by
    unfold z
    rw [← exp_add,show 1/2*(log p+log q)+1/2*(log p+log q) = log p+log q by ring,
      exp_add,exp_log hp,exp_log hq]
  have hk : 2*z ≤ q/b*a+p/a*b := by
    have hh := sq_nonneg (z - q/b*a)
    have hf : z*z = (q/b*a)*(p/a*b) := by rw [he]; field_simp
    apply le_of_mul_le_mul_left _ (mul_pos (div_pos hq hb) ha)
    nlinarith
  rw [exp_sub,exp_sub,exp_log hA,← he]
  change z*z*(exp t/z/A) ≤ _
  rw [show z*z*(exp t/z/A)=z*exp t/A by field_simp]
  rw [div_le_div_iff₀ hA (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg (exp_pos t).le hA.le)]

theorem pointwise (h : Bound T W A) (P Q : Single) (z : Plane) :
    weight v₀ P Q z * exp (test T A P Q z) ≤
      (term T W Q z+term T W P z.swap)/(2*A) := by
  simp only [PartitionFunction.weight,term,test,Prod.fst_swap,Prod.snd_swap]
  rw [show T z.swap = T z by exact h.symmetric _ _]
  exact scalar (pdf_pos Tilt.variance_pos P z.1) (pdf_pos Tilt.variance_pos Q z.2)
    (h.positive z.1) (h.positive z.2) h.size (T z)

theorem product_test (h : Bound T W A) (P Q : Single) :
    Integrable (fun z => exp (test T A P Q z)) ((smooth v₀ P).prod (smooth v₀ Q)) ∧
      (∫ z, exp (test T A P Q z) ∂((smooth v₀ P).prod (smooth v₀ Q))) ≤ 1 := by
  have hv := Tilt.variance_pos
  have hw := weight_continuous hv P Q
  have hp := weight_pos hv P Q
  have hh := product_eq hv P Q
  change Integrable (fun z => exp (test T A P Q z)) (PartitionFunction.product v₀ P Q) ∧
    (∫ z, exp (test T A P Q z) ∂PartitionFunction.product v₀ P Q) ≤ 1
  rw [Blur.integrable hw.measurable hp hh,Blur.integrate hw.measurable hp hh]
  obtain ⟨hi,he⟩ := term_integral h Q
  obtain ⟨hj,hf⟩ := swap_integral h P
  have hk : Integrable (fun z : Plane => term T W Q z+term T W P z.swap) := hi.add hj
  have ht := hk.div_const (2*A)
  have hc := hw.mul (continuous_test h P Q).rexp
  have hu := ht.mono_nonneg hc.aestronglyMeasurable
    (Eventually.of_forall fun z => (mul_pos (hp z) (exp_pos _)).le)
    (Eventually.of_forall (pointwise h P Q))
  refine ⟨hu,(integral_mono hu ht (pointwise h P Q)).trans ?_⟩
  rw [integral_div,integral_add hi hj,div_le_one (mul_pos zero_lt_two h.size)]
  linarith

theorem entropy_bound {ν : Pair} {d : ℝ} (hd : Supports ν d)
    (h : Bound T W A) (hi : Integrable T (joint v₀ ν)) :
    (∫ z, T z ∂joint v₀ ν) +
      (entropy v₀ (first ν)+entropy v₀ (second ν))/2-log A ≤ d := by
  have hv := Tilt.variance_pos
  have hx := Expectation.projection hv measurable_fst (first_law v₀ ν)
  have hy := Expectation.projection hv measurable_snd (second_law v₀ ν)
  have hl := (hx.add hy).scale (1/2)
  have h₀ : Integrable (fun z => T z - 1/2*(log (pdf v₀ (first ν) z.1)+
      log (pdf v₀ (second ν) z.2))) (joint v₀ ν) := hi.sub hl.integrable
  have h₁ : Integrable (test T A (first ν) (second ν)) (joint v₀ ν) :=
    h₀.sub (integrable_const _)
  obtain ⟨hk,hk'⟩ := product_test h (first ν) (second ν)
  have he := Directional.smoothed_budget v₀ hd _ (continuous_test h _ _).measurable h₁ hk
  have hh : (∫ z, test T A (first ν) (second ν) z ∂joint v₀ ν) ≤ d := by
    unfold Approx.Expr at he
    linarith
  unfold test at hh
  rw [integral_sub h₀ (integrable_const _),integral_sub hi hl.integrable,
    hl.value,integral_const,probReal_univ,one_smul] at hh
  linarith

end Spencer.Asymptotic.ContinuousSchur
