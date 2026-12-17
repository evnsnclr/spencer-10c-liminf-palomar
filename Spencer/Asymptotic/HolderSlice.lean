module

public import Spencer.Asymptotic.Chord

@[expose] public section

/-!
# Arbitrary integer conditional moments on two atoms

A power-m integral bound on every two-point mixture of the columns
of exp(T) permits charging 1/m of the smoothed entropy. Young's
inequality follows from Bernoulli's inequality on a positive ratio.
-/

noncomputable section

open MeasureTheory Real Filter
namespace Spencer.Asymptotic.HolderSlice

open Rotation Weak Variational Blur Differential
open Chord (blend left right)
open OneSide (Budget)
local notation "v₀" => Tilt.variance

def test (P : Single) (T : Plane → ℝ) (m : ℕ) (A : ℝ) (z : Plane) :=
  T z - (1/(m:ℝ))*log (pdf v₀ P z.1) - (1/(m:ℝ))*log A

def factor (m : ℕ) (p A : ℝ) := exp (-(1/(m:ℝ))*log p - (1/(m:ℝ))*log A)

def paid (P : Single) (T : Plane → ℝ) (m : ℕ) (A : ℝ) (z : Plane) :=
  pdf v₀ P z.1 * exp (test P T m A z)

variable {T : Plane → ℝ} {m : ℕ} {A r : ℝ} {P Q : Single}

theorem continuous_test (P : Single) (m : ℕ) (A : ℝ) (hT : Continuous T) :
    Continuous (test P T m A) :=
  (hT.sub (continuous_const.mul (((pdf_continuous Tilt.variance_pos P).log
    fun x => (pdf_pos Tilt.variance_pos P x).ne').comp continuous_fst))).sub continuous_const

theorem continuous_paid (P : Single) (m : ℕ) (A : ℝ) (hT : Continuous T) :
    Continuous (paid P T m A) :=
  ((pdf_continuous Tilt.variance_pos P).comp continuous_fst).mul
    (continuous_test P m A hT).rexp

theorem paid_pos (P : Single) (T : Plane → ℝ) (m : ℕ) (A : ℝ) (z : Plane) :
    0 < paid P T m A z :=
  mul_pos (pdf_pos Tilt.variance_pos P _) (exp_pos _)

theorem factor_pow {p : ℝ} (hp : 0 < p) (ha : 0 < A) (hm : 0 < m) :
    (factor m p A)^m = p⁻¹/A := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [factor,← exp_nat_mul]
  rw [show (m:ℝ)*(-(1/(m:ℝ))*log p - (1/(m:ℝ))*log A) =
    -log p-log A by field_simp,exp_sub,exp_neg,exp_log hp,exp_log ha]

theorem young {p z : ℝ} (hp : 0 < p) (ha : 0 < A) (hm : 0 < m) (hz : 0 ≤ z) :
    p * factor m p A * z ≤ (((m:ℝ)-1)*p+z^m/A)/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ factor m p A * z := mul_nonneg (exp_pos _).le hz
  have h := one_add_mul_le_pow (show -2 ≤ factor m p A * z-1 by linarith) m
  rw [show 1+(factor m p A * z-1) = factor m p A * z by ring,mul_pow,
    factor_pow hp ha hm] at h
  have hk := mul_le_mul_of_nonneg_left h hp.le
  rw [show p*(p⁻¹/A*z^m)=z^m/A by field_simp] at hk
  rw [le_div_iff₀ hm']
  linarith

variable {s : ℝ → ℝ}

def Moment (s : ℝ → ℝ) (T : Plane → ℝ) (m : ℕ) (r A : ℝ) :=
  ∀ y z, s y ≤ r → r < s z →
    Integrable (fun x => (blend s (fun w => exp (T w)) r y z x)^m) ∧
    (∫ x, (blend s (fun w => exp (T w)) r y z x)^m) ≤ A

theorem valid (P : Single) (hT : Continuous T) (ha : 0 < A) (hm : 0 < m)
    (h : Moment s T m r A) : Chord.Valid s (paid P T m A) r := by
  intro y z hy hz
  obtain ⟨hl,hr,_⟩ := Chord.weights hy hz
  let g (x : ℝ) := blend s (fun w => exp (T w)) r y z x
  have hpos (x : ℝ) : 0 ≤ g x :=
    add_nonneg (mul_nonneg hl.le (exp_pos _).le) (mul_nonneg hr (exp_pos _).le)
  let p := pdf v₀ P
  let u (x : ℝ) := (((m:ℝ)-1)*p x+(g x)^m/A)/(m:ℝ)
  obtain ⟨hi,he⟩ := h y z hy hz
  have hp := pdf_density Tilt.variance_pos P
  have hu : Integrable u :=
    ((hp.integrable.const_mul ((m:ℝ)-1)).add (hi.div_const A)).div_const _
  have hh (x t : ℝ) : paid P T m A (x,t) = p x * factor m (p x) A * exp (T (x,t)) := by
    simp only [p,paid,test,factor,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hk (x : ℝ) : blend s (paid P T m A) r y z x ≤ u x := by
    apply le_trans _ (young (pdf_pos Tilt.variance_pos P _) ha hm (hpos x))
    simp only [blend,g,hh,p]
    exact le_of_eq (by ring)
  have hc : Continuous (blend s (paid P T m A) r y z) := by
    have ht := continuous_paid P m A hT
    unfold blend
    fun_prop
  have hn (x : ℝ) : 0 ≤ blend s (paid P T m A) r y z x :=
    add_nonneg (mul_nonneg hl.le (paid_pos _ _ _ _ _).le)
      (mul_nonneg hr (paid_pos _ _ _ _ _).le)
  have hj := hu.mono_nonneg hc.aestronglyMeasurable (Eventually.of_forall hn)
    (Eventually.of_forall hk)
  refine ⟨hj,(integral_mono hj hu hk).trans ?_⟩
  unfold u p g
  rw [integral_div,integral_add (hp.integrable.const_mul _) (hi.div_const _),
    integral_const_mul,integral_div,hp.total,div_le_one (by exact_mod_cast hm)]
  linarith [(div_le_one ha).mpr he]

theorem product_test (P Q : Single) (hT : Continuous T) (ha : 0 < A) (hm : 0 < m)
    (h : Moment s T m r A) {a b : ℝ} (h₁ : s a < r) (h₂ : r < s b)
    (hi : Integrable s Q.val) (he : (∫ y, s y ∂Q.val) = r) :
    Integrable (fun z => exp (test P T m A z)) ((Noise.smooth v₀ P).prod Q.val) ∧
    (∫ z, exp (test P T m A z) ∂((Noise.smooth v₀ P).prod Q.val)) ≤ 1 := by
  have hme : Measurable (fun z : Plane => pdf v₀ P z.1) :=
    (pdf_continuous Tilt.variance_pos P).measurable.comp measurable_fst
  have hp (z : Plane) := pdf_pos Tilt.variance_pos P z.1
  rw [Blur.integrable hme hp (ConditionalBound.product_eq P Q),
    Blur.integrate hme hp (ConditionalBound.product_eq P Q)]
  exact Chord.product (continuous_paid P m A hT) (paid_pos P T m A)
    (valid P hT ha hm h) h₁ h₂ hi he

variable {J : Measure Plane} {d : ℝ}

theorem entropy_bound [IsProbabilityMeasure J] (hb : Budget J P Q d)
    (hP : J.map Prod.fst = P.val)
    (hT : Continuous T) (hr : Integrable T (OneSide.joint J))
    (ha : 0 < A) (hm : 0 < m)
    (h : Moment s T m r A) {a b : ℝ} (h₁ : s a < r) (h₂ : r < s b)
    (hi : Integrable s Q.val) (he : (∫ y, s y ∂Q.val) = r) :
    (∫ z, T z ∂OneSide.joint J) + entropy v₀ P / (m:ℝ) - log A / (m:ℝ) ≤ d := by
  have hlog := (Expectation.projection Tilt.variance_pos measurable_fst
    (OneSide.first_law hP)).scale (1/(m:ℝ))
  have hs : Integrable (fun z => T z - (1/(m:ℝ))*log (pdf v₀ P z.1)) (OneSide.joint J) :=
    hr.sub hlog.integrable
  have ht : Integrable (test P T m A) (OneSide.joint J) := hs.sub (integrable_const _)
  obtain ⟨hk,hk'⟩ := product_test P Q hT ha hm h h₁ h₂ hi he
  have hl := hb.processed (continuous_test P m A hT).measurable ht hk
  have hx : (∫ z, test P T m A z ∂OneSide.joint J) ≤ d := by
    unfold Approx.Expr at hl
    linarith
  unfold test at hx
  rw [integral_sub hs (integrable_const _),integral_sub hr hlog.integrable,
    hlog.value,integral_const,probReal_univ,one_smul] at hx
  convert hx using 1
  ring

end Spencer.Asymptotic.HolderSlice
