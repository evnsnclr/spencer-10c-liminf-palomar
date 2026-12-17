module

public import Spencer.Asymptotic.Radial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Divided integral comparison for two radial atoms
-/

noncomputable section

open MeasureTheory Real Set
namespace Spencer.Asymptotic.RadialIntegral

open Radial

def area (A t : ℝ) := ∫ x in (0:ℝ)..1-√t, exp (A*x^2)

def ratio (A B : ℝ) (n : ℕ) (t u : ℝ) :=
  ((area A t-area A u)*exp (B*t))/(u-t)^(n+1)

variable {A B t r u w : ℝ} {n : ℕ}

theorem area_nn (A : ℝ) (h : t ≤ 1) : 0 ≤ area A t := by
  have hs : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt h
  exact intervalIntegral.integral_nonneg (sub_nonneg.mpr hs) (fun _ _ => (exp_pos _).le)

theorem substitution (A t u : ℝ) :
    (√u-√t)*(∫ v in (0:ℝ)..1, exp (A*(point t u v)^2)) = area A t-area A u := by
  let f (x : ℝ) := exp (A*x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hi := intervalIntegral.smul_integral_comp_add_mul
    (a := (0:ℝ)) (b := 1) f (√u-√t) (1-√u)
  rw [smul_eq_mul,mul_zero,add_zero,mul_one,
    show 1-√u+(√u-√t) = 1-√t by ring] at hi
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (1-√u)) (hf.intervalIntegrable (μ := volume) (1-√u) (1-√t))
  unfold point area
  exact hi.trans (eq_sub_of_add_eq' hh)

theorem identity (ht : 0 ≤ t) (h : t < u) :
    (∫ v in (0:ℝ)..1, weight A B n t u v) = ratio A B n t u := by
  have hu := ht.trans_lt h
  have hp : 0 < √u+√t := by positivity
  have hs : u-t = (√u-√t)*(√u+√t) := by
    nlinarith [Real.sq_sqrt ht,Real.sq_sqrt hu.le]
  simp_rw [weight_eq ht h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_mul_const,ratio,← substitution,pow_succ]
  have he := sub_pos.mpr h
  field_simp
  rw [hs]
  ring

theorem ratio_bound (hA : 0 ≤ A) (hr : 0 ≤ r) (hu : u ≤ 1) (h : r < u)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    ratio A B n (w*r) u ≤ (1-w)*ratio A B n 0 u+w*ratio A B n r u := by
  have h₀ := hr.trans_lt h
  have h₁ := (mul_le_of_le_one_left hr hw').trans_lt h
  rw [← identity (mul_nonneg hw hr) h₁,← identity le_rfl h₀,← identity hr h]
  have hi (x : ℝ) := (Radial.continuous A B n x u).intervalIntegrable (μ := volume) (0:ℝ) 1
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi 0).const_mul _) ((hi r).const_mul _)]
  exact intervalIntegral.integral_mono_on zero_le_one (hi _) (((hi 0).const_mul _).add
    ((hi r).const_mul _)) fun _ hv => weight_bound hA hr hu h hv.1 hw hw'

end Spencer.Asymptotic.RadialIntegral
