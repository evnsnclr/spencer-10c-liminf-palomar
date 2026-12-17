module

public import Spencer.Asymptotic.Atoms

@[expose] public section

/-!
# Reduction of a one-atom price to polynomial majorants
-/

noncomputable section
open Real MeasureTheory
namespace Spencer.Asymptotic.EndBound

open Atoms RadialIntegral

variable {A b M r : ℝ} {m : ℕ} {P Q : ℝ → ℝ}

theorem area_upper {u : ℝ} (hu : u ≤ 1)
    (hp : ∀ x, 0 ≤ x → x ≤ 1 → (∫ z in (0:ℝ)..x, exp (A*z^2)) ≤ P x) :
    area A u ≤ P (1-√u) := by
  have hs : √u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  exact hp _ (sub_nonneg.mpr hs) (sub_le_self _ (Real.sqrt_nonneg u))

theorem homogeneous (A b r : ℝ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    cost A b m r 0 u * u^m =
      area A 0 * (u-r)^m + area A u*((u-r+r*exp (b*u))^m-(u-r)^m) := by
  have h₁ : (center b r 0 u)^m*u^m = (u-r+r*exp (b*u))^m := by
    rw [← mul_pow]
    congr 1
    rw [center,Chord.left,Chord.right,sub_zero,sub_zero,mul_zero,exp_zero,mul_one]
    field_simp
  have h₂ : (Chord.left r 0 u * exp (b*0))^m*u^m = (u-r)^m := by
    rw [← mul_pow,mul_zero,exp_zero,mul_one,Chord.left,sub_zero,
      div_mul_cancel₀ _ hu.ne']
  unfold cost
  linarith only [congrArg (fun z => z*area A u) h₁,congrArg (fun z => z*(area A 0-area A u)) h₂]

theorem reduce (hr : 0 < r)
    (hp : ∀ x, 0 ≤ x → x ≤ 1 → (∫ z in (0:ℝ)..x, exp (A*z^2)) ≤ P x)
    (hq : ∀ x, 0 ≤ x → x ≤ 1 → exp (b*x) ≤ Q x)
    (h : ∀ y, √r ≤ y → y ≤ 1 →
      P 1*(y^2-r)^m+P (1-y)*((y^2-r+r*Q (y^2))^m-(y^2-r)^m) ≤ M*y^(2*m))
    {u : ℝ} (hu : r ≤ u) (hu' : u ≤ 1) :
    cost A b m r 0 u ≤ M := by
  have hu₀ := hr.trans_le hu
  have h₁ := area_upper (by norm_num : (0:ℝ) ≤ 1) hp
  rw [sqrt_zero,sub_zero] at h₁
  have h₂ := area_upper hu' hp
  have hk := h (√u) (sqrt_le_sqrt hu) (by simpa using sqrt_le_sqrt hu')
  rw [pow_mul,Real.sq_sqrt hu₀.le] at hk
  rw [← mul_le_mul_iff_left₀ (pow_pos hu₀ m),homogeneous A b r m hu₀]
  apply le_trans _ hk
  have h₃ := sub_nonneg.mpr hu
  have h₄ := le_add_of_nonneg_right (mul_nonneg hr.le (exp_pos (b*u)).le) (a := u-r)
  refine add_le_add (mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₃ m)) ?_
  exact mul_le_mul h₂ (sub_le_sub
    (pow_le_pow_left₀ (h₃.trans h₄) (add_le_add_right
      (mul_le_mul_of_nonneg_left (hq _ hu₀.le hu') hr.le) _) m) le_rfl)
    (sub_nonneg.mpr (pow_le_pow_left₀ h₃ h₄ m)) ((area_nn A hu').trans h₂)

end Spencer.Asymptotic.EndBound
