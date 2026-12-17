module

public import Spencer.Asymptotic.SectionPrice

@[expose] public section

/-!
# Integral on a soft triangular slice

A majorant on [-R,R] contributes its exact integral. The complement
contributes at most one tenth by comparing to two full Gaussian tails.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal
namespace Spencer.Asymptotic.SliceIntegral

open Tilt (scale scale_pos)
open SectionPrice (tiny tiny_pos)
open Spencer.Asymptotic.Normal
open UpperTaylor

def tail (r x : ℝ) := exp 10 * exp (-scale*(x-r)^2)

theorem tail_eq (r x : ℝ) :
    tail r x = (exp 10 * (peak tiny)⁻¹) * gaussianPDFReal r tiny x := by
  rw [density_formula,mul_assoc,← mul_assoc (peak tiny)⁻¹,
    inv_mul_cancel₀ (peak_pos tiny_pos).ne',one_mul]
  unfold tail scale
  congr 2
  norm_num [tiny]
  ring

theorem tail_integrable (r : ℝ) : Integrable (tail r) := by
  have he : tail r = fun x => exp 10 * (peak tiny)⁻¹ * gaussianPDFReal r tiny x :=
    funext (tail_eq _)
  rw [he]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem tail_integral (r : ℝ) : (∫ x, tail r x) ≤ 1/20 := by
  have hp : (peak tiny)⁻¹ ≤ 1/500000 := by
    rw [peak,inv_inv,Real.sqrt_le_iff]
    norm_num [tiny]
    linarith [Real.pi_lt_four]
  have ht : exp 10 ≤ (11/4)^10 := by
    have he := Real.exp_nat_mul (1 : ℝ) 10
    simp only [Nat.cast_ofNat, mul_one] at he
    rw [he]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 10
  simp_rw [tail_eq]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ tiny_pos.ne',mul_one]
  exact (mul_le_mul ht hp (inv_pos.mpr (peak_pos tiny_pos)).le (by norm_num)).trans (by norm_num)

def total (R : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (Icc (-R) R).indicator f x + tail R x + tail (-R) x

variable {R : ℝ} {f g : ℝ → ℝ}

theorem total_integrable (R : ℝ) (hf : Continuous f) : Integrable (total R f) :=
  ((hf.integrableOn_Icc.integrable_indicator measurableSet_Icc).add
    (tail_integrable _)).add (tail_integrable _)

theorem total_integral (hR : 0 ≤ R) (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x, total R f x) ≤ 2*(∫ x in (0:ℝ)..R, f x)+1/10 := by
  have hi : Integrable ((Icc (-R) R).indicator f) :=
    hf.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hj : Integrable (fun x => (Icc (-R) R).indicator f x + tail R x) :=
    hi.add (tail_integrable R)
  have hs := intervalIntegral.integral_comp_neg (a := 0) (b := R) f
  simp only [he,neg_zero] at hs
  unfold total
  rw [integral_add hj (tail_integrable _),integral_add hi (tail_integrable _),
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hR),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),← hs]
  linarith [tail_integral R,tail_integral (-R)]

def Penalty (R : ℝ) (g : ℝ → ℝ) :=
  ∀ x, g x ≤ 10 - scale*(max (|x|-R) 0)^2

theorem major (h₁ : ∀ x, |x| ≤ R → exp (g x) ≤ f x)
    (h₂ : Penalty R g) (x : ℝ) : exp (g x) ≤ total R f x := by
  have hpos : 0 < tail R x := mul_pos (exp_pos _) (exp_pos _)
  have hneg : 0 < tail (-R) x := mul_pos (exp_pos _) (exp_pos _)
  unfold total
  by_cases hx : |x| ≤ R
  · rw [indicator_of_mem (show x ∈ Icc (-R) R from abs_le.mp hx)]
    exact (h₁ x hx).trans ((le_add_of_nonneg_right hpos.le).trans (le_add_of_nonneg_right hneg.le))
  have hx' : x ∉ Icc (-R) R := fun h => hx (abs_le.mpr h)
  rw [indicator_of_notMem hx',zero_add]
  refine (exp_le_exp.mpr (h₂ x)).trans ?_
  rw [max_eq_left (by linarith),sub_eq_add_neg,Real.exp_add,← neg_mul]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right hneg.le
  · rw [abs_of_nonpos hp,show (-x-R)^2 = (x- -R)^2 by ring]
    exact le_add_of_nonneg_left hpos.le

theorem bound (hR : 0 ≤ R) (hf : Continuous f) (he : ∀ x, f (-x) = f x)
    (hg : Continuous g) (h₁ : ∀ x, |x| ≤ R → exp (g x) ≤ f x)
    (h₂ : Penalty R g) :
    Integrable (fun x => exp (g x)) ∧
      (∫ x, exp (g x)) ≤ 2*(∫ x in (0:ℝ)..R, f x)+1/10 := by
  have hi := (total_integrable R hf).mono_nonneg hg.rexp.aestronglyMeasurable
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall (major h₁ h₂))
  exact ⟨hi,(integral_mono hi (total_integrable R hf) (major h₁ h₂)).trans
    (total_integral hR hf he)⟩

theorem flat (hR : 0 ≤ R) (hg : Continuous g)
    (h₁ : ∀ x, |x| ≤ R → g x ≤ 0) (h₂ : Penalty R g) :
    Integrable (fun x => exp (g x)) ∧ (∫ x, exp (g x)) ≤ 2*R+1/10 := by
  have h := bound (f := fun _ => 1) hR continuous_const (fun _ => rfl) hg
    (fun x hx => exp_le_one_iff.mpr (h₁ x hx)) h₂
  simpa using h

theorem taylor {L c : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hR' : R ≤ L) (hg : Continuous g)
    (h₁ : ∀ x, |x| ≤ R → g x ≤ 7/2*(x/L)^2 + c)
    (h₂ : Penalty R g) :
    Integrable (fun x => exp (g x)) ∧
    (∫ x, exp (g x)) ≤ 2*L*(primitive (R/L)*exp c)+1/10 := by
  let f (x : ℝ) := qa ((x/L)^2) * exp c
  have hf : Continuous f := by unfold f qa; fun_prop
  have he (x : ℝ) : f (-x) = f x := by simp [f,neg_div]
  have hk (x : ℝ) (hx : |x| ≤ R) : exp (g x) ≤ f x := by
    have hh : |x/L| ≤ 1 := by
      rw [abs_div,abs_of_pos hL,div_le_iff₀ hL,one_mul]
      exact hx.trans hR'
    have hu : (x/L)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
    apply (exp_le_exp.mpr (h₁ x hx)).trans
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (qa_upper (sq_nonneg _) hu) (exp_pos _).le
  obtain ⟨hi,ha⟩ := bound hR hf he hg hk h₂
  unfold f at ha
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_div (fun x => qa (x^2)) hL.ne',
    smul_eq_mul,zero_div,UpperTaylor.integral] at ha
  exact ⟨hi,by linarith⟩

end Spencer.Asymptotic.SliceIntegral
