module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rigidity of a product density under a forty-five degree rotation

This proof is pointwise. A continuous even log density whose product
is a rotation of another product satisfies the parallelogram equation.
Rational homogeneity then forces a quadratic polynomial, without
characteristic functions or a separate cancellation argument.
-/

noncomputable section
namespace Spencer.Asymptotic.Rigidity

def Parallelogram (F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, F (x+y) + F (x-y) = 2 * F x + 2 * F y

variable {F : ℝ → ℝ}

theorem Parallelogram.zero (h : Parallelogram F) : F 0 = 0 := by
  have h₀ := h 0 0
  simp only [add_zero, sub_zero] at h₀
  linarith

theorem Parallelogram.even (h : Parallelogram F) (x : ℝ) : F (-x) = F x := by
  have h₀ := h 0 x
  rw [zero_add,zero_sub,h.zero] at h₀
  linarith

theorem Parallelogram.nat (h : Parallelogram F) (x : ℝ) (n : ℕ) :
    F (n*x) = (n : ℝ)^2 * F x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.zero]
  | one => simp
  | more n ih ih' =>
    have k := h (((n+1 : ℕ) : ℝ)*x) x
    rw [show ((n+1 : ℕ) : ℝ)*x+x = ((n+2 : ℕ) : ℝ)*x by push_cast; ring,
      show ((n+1 : ℕ) : ℝ)*x-x = (n : ℝ)*x by push_cast; ring,ih,ih'] at k
    push_cast at *
    linarith

theorem Parallelogram.integer (h : Parallelogram F) (x : ℝ) (n : ℤ) :
    F (n*x) = (n : ℝ)^2 * F x := by
  cases n with
  | ofNat n => simpa using h.nat x n
  | negSucc n =>
    rw [Int.cast_negSucc,neg_mul,h.even,neg_sq]
    simpa using h.nat x (n+1)

theorem Parallelogram.rat (h : Parallelogram F) (r : ℚ) :
    F r = (r : ℝ)^2 * F 1 := by
  have hq : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have h₁ := h.nat r r.den
  rw [show (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) * 1 by
    rw [Rat.cast_def]; field_simp, h.integer] at h₁
  rw [Rat.cast_def] at h₁ ⊢
  field_simp at h₁ ⊢
  linarith

theorem Parallelogram.quadratic (h : Parallelogram F) (hc : Continuous F) (x : ℝ) :
    F x = x^2 * F 1 := by
  have he : F = fun y : ℝ => y^2 * F 1 :=
    Rat.denseRange_cast.equalizer hc ((continuous_id.pow 2).mul continuous_const)
      (funext h.rat)
  exact congrFun he x

theorem rotation_equation {p q r : ℝ → ℝ}
    (h : ∀ x y : ℝ, p x + q y =
      r ((x+y)/Real.sqrt 2) + r ((x-y)/Real.sqrt 2))
    (he : ∀ x, r (-x) = r x) :
    Parallelogram (fun z => r z - r 0) := by
  intro x y
  let s := Real.sqrt 2
  have hs : s ≠ 0 := by unfold s; positivity
  have hxy := h (x*s) (y*s)
  have hx := h (x*s) 0
  have hy := h 0 (y*s)
  have hz := h 0 0
  change p (x*s) + q (y*s) = r ((x*s+y*s)/s) + r ((x*s-y*s)/s) at hxy
  rw [← add_mul,← sub_mul,mul_div_cancel_right₀ _ hs,mul_div_cancel_right₀ _ hs] at hxy
  change p (x*s) + q 0 = r ((x*s+0)/s) + r ((x*s-0)/s) at hx
  change p 0 + q (y*s) = r ((0+y*s)/s) + r ((0-y*s)/s) at hy
  simp only [add_zero,sub_zero,zero_add,zero_sub,neg_div,he,
    mul_div_cancel_right₀ _ hs,zero_div] at hx hy hz
  linarith

theorem log_quadratic {p q r : ℝ → ℝ}
    (h : ∀ x y : ℝ, p x + q y =
      r ((x+y)/Real.sqrt 2) + r ((x-y)/Real.sqrt 2))
    (he : ∀ x, r (-x) = r x) (hc : Continuous r) (x : ℝ) :
    r x = r 0 + x^2 * (r 1-r 0) := by
  have k := (rotation_equation h he).quadratic (hc.sub continuous_const) x
  linarith

end Spencer.Asymptotic.Rigidity
