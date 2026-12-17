module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Elementary factorial estimates for random matching

All statements include cells of count zero. The loss in the upper
estimate is one factor of e(n+1) per possible right label.
-/

noncomputable section

open Real Finset
namespace Spencer.Asymptotic.Types

theorem tangent {x : ℝ} (hx : 0 < x) (y : ℝ) : y ≤ x * exp (y / x - 1) := by
  have h := Real.add_one_le_exp (y / x - 1)
  rw [sub_add_cancel] at h
  exact (div_le_iff₀' hx).mp h

theorem pow_step (m : ℕ) : (m : ℝ) ^ (m+1) * exp 1 ≤ (m+1 : ℝ) ^ (m+1) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m)
    (tangent (by positivity : 0 < (m+1 : ℝ)) m) (m+1)
  rw [mul_pow, ← Real.exp_nat_mul, show ((m+1 : ℕ) : ℝ) * (m / (m+1 : ℝ) - 1)
      = -1 by push_cast; field_simp; ring, Real.exp_neg] at h
  exact (le_div_iff₀ (exp_pos 1)).mp (by rwa [div_eq_mul_inv])

theorem shifted_pow_step (m : ℕ) : (m+1 : ℝ) ^ m ≤ (m : ℝ) ^ m * exp 1 := by
  by_cases hm : m = 0
  · simp [hm]
  have h := pow_le_pow_left₀ (by positivity) (tangent
    (by positivity : 0 < (m : ℝ)) (m+1)) m
  rw [mul_pow, ← Real.exp_nat_mul,
    show (m : ℝ) * ((m+1 : ℝ) / m - 1) = 1 by field_simp; ring] at h
  exact h

theorem factorial_upper_aux (m : ℕ) :
    (m.factorial : ℝ) * exp m ≤ (m+1 : ℝ) ^ (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
    calc
      _ = ((m.factorial : ℝ) * exp m) * (m+1 : ℝ) * exp 1 := by ring
      _ ≤ ((m+1 : ℝ) ^ (m+1)) * (m+1 : ℝ) * exp 1 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih (by positivity))
          (by positivity)
      _ = (m+1 : ℝ) ^ (m+1+1) * exp 1 := by rw [pow_succ _ (m+1)]
      _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one] using pow_step (m+1)

theorem factorial_upper {m n : ℕ} (h : m ≤ n) :
    (m.factorial : ℝ) ≤ (exp 1 * (n+1 : ℝ)) * exp (-m) * (m : ℝ) ^ m := by
  rw [Real.exp_neg]
  have k : (m+1 : ℝ) ≤ n+1 := by exact_mod_cast Nat.succ_le_succ h
  have a := (factorial_upper_aux m).trans (show (m+1 : ℝ) ^ (m+1)
      ≤ ((m : ℝ) ^ m * exp 1) * (n+1) by
    rw [pow_succ]
    exact mul_le_mul (shifted_pow_step m) k (by positivity) (by positivity))
  rw [show exp 1 * ((n : ℝ)+1) * (exp m)⁻¹ * (m : ℝ) ^ m =
    (m ^ m * exp 1) * ((n : ℝ)+1) / exp m by ring]
  exact (le_div_iff₀ (exp_pos m)).mpr a

theorem factorial_lower (m : ℕ) :
    exp (-(m : ℝ)) * (m : ℝ) ^ m ≤ m.factorial := by
  have h := (div_le_iff₀ (show (0 : ℝ) < m.factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp m (by positivity : 0 ≤ (m : ℝ)) m)
  rwa [Real.exp_neg, inv_mul_le_iff₀ (exp_pos m)]

theorem factorial_types {β : Type*} [Fintype β] (k : β → ℕ) {n : ℕ} (hk : ∑ j, k j = n) :
    (∏ j, ((k j).factorial : ℝ)) ≤
      (exp 1 * (n+1 : ℝ)) ^ Fintype.card β * exp (-n) * ∏ j, (k j : ℝ) ^ k j := by
  have hle (j : β) (_ : j ∈ univ) : k j ≤ n :=
    hk ▸ Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)
  calc
    _ ≤ ∏ j, ((exp 1 * (n+1 : ℝ)) * exp (-k j) * (k j : ℝ) ^ k j) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun j hj => factorial_upper (hle j hj))
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum,
        sum_neg_distrib, ← Nat.cast_sum, hk]

end Spencer.Asymptotic.Types
