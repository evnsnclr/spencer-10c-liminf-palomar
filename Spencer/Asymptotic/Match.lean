module

public import Spencer.Asymptotic.Permutation
public import Spencer.Asymptotic.Types
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

/-!
# A variational exponential estimate for a uniform permutation

For any positive length n and arbitrary finite right labels, test the
matched empirical pair against a real array. A single test already
gives an exponential bound with polynomial loss, without type counting,
and neither the number of left labels nor the range of the test enter
the prefactor.
-/

noncomputable section

open Real Finset
namespace Spencer.Asymptotic.Match

open Permutation Types

variable {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

def loss (n d : ℕ) : ℝ := (exp 1 * (n+1 : ℝ)) ^ d

theorem loss_pos (n d : ℕ) : 0 < loss n d := by
  unfold loss
  positivity

theorem loss_eq_exp (n d : ℕ) : loss n d = exp (d * (1 + log (n+1 : ℝ))) := by
  rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
  rfl

theorem word_bound (b f : Fin n → β) :
    (Fintype.card {π // word b π = f} : ℝ)
      ≤ loss n (Fintype.card β) * exp (-n) * ∏ i, (count b (f i) : ℝ) := by
  cases isEmpty_or_nonempty {π // word b π = f} with
  | inl h =>
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (loss_pos _ _).le (exp_pos _).le)
      (prod_nonneg (fun _ _ => by positivity))
  | inr h =>
    obtain ⟨⟨π, rfl⟩⟩ := h
    rw [weighted_prod]
    refine le_trans ?_ (factorial_types (count b) (sum_count b))
    exact_mod_cast fiber_card b (word b π)

theorem weighted_word (b f : Fin n → β) (W : Fin n → β → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    (∑ _π : {π // word b π = f}, ∏ i, W i (f i)) ≤
    loss n (Fintype.card β) * exp (-n) *
      ∏ i, ((count b (f i) : ℝ) * W i (f i)) := by
  rw [sum_const, card_univ, nsmul_eq_mul, prod_mul_distrib, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (word_bound b f) (prod_nonneg (fun _ _ => hW _ _))

theorem weighted_match_aux (b : Fin n → β) (W : Fin n → β → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    (∑ π : Equiv.Perm (Fin n), ∏ i, W i (b (π i))) ≤
      loss n (Fintype.card β) * exp (-n) * ∏ i, ∑ k, W i (b k) := by
  have hw := Fintype.sum_fiberwise' (word b) (fun f => ∏ i, W i (f i))
  change (∑ π, ∏ i, W i (word b π i)) ≤ _
  rw [← hw]
  have hs : (∏ i, ∑ k, W i (b k)) = ∏ i, ∑ j, (count b j : ℝ) * W i j :=
    prod_congr rfl fun i _ => (weighted_sum b (W i)).symm
  rw [hs, Fintype.prod_sum (κ := fun _ : Fin n => β), Finset.mul_sum]
  exact sum_le_sum (fun f _ => weighted_word b f W hW)

theorem row_prod (hn : 0 < n) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    exp (-n) * (∏ i, s i) ≤ n.factorial * exp (∑ i, (s i / n - 1)) := by
  have hr := (show ∏ i, s i ≤ ∏ i, (n : ℝ) * exp (s i / n - 1) from
    prod_le_prod₀ (fun _ _ => hs _) (fun _ _ => tangent (by positivity) _))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum] at hr
  refine (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factorial_lower _) (exp_pos _).le

theorem weighted_match (hn : 0 < n) (b : Fin n → β) (W : Fin n → β → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    (∑ π : Equiv.Perm (Fin n), ∏ i, W i (b (π i))) ≤
      loss n (Fintype.card β) * (n.factorial *
        exp (∑ i, ((∑ k, W i (b k)) / n - 1))) := by
  refine (weighted_match_aux b W hW).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (row_prod hn _ (fun i => sum_nonneg (fun _ _ => hW i _))) (loss_pos _ _).le

omit [Fintype β] [DecidableEq β] in
def score (b : Fin n → β) (φ : Fin n → β → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ((∑ i, φ i (b (π i))) - ∑ i, ((∑ k, exp (φ i (b k))) / n - 1)) / n

theorem moment (hn : 0 < n) (b : Fin n → β) (φ : Fin n → β → ℝ) :
    (∑ π : Equiv.Perm (Fin n), exp (n * score b φ π)) ≤
      n.factorial * loss n (Fintype.card β) := by
  have heq (π : Equiv.Perm (Fin n)) :
      exp (n * score b φ π) =
      (∏ i, exp (φ i (b (π i)))) /
        exp (∑ i, ((∑ k, exp (φ i (b k))) / n - 1)) := by
    unfold score
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Real.exp_sub, Real.exp_sum]
  simp_rw [heq]
  rw [← Finset.sum_div, div_le_iff₀ (exp_pos _), mul_comm (n.factorial : ℝ), mul_assoc]
  exact weighted_match hn b (fun i j => exp (φ i j)) (fun _ _ => (exp_pos _).le)

theorem deviation (hn : 0 < n) (b : Fin n → β) (φ : Fin n → β → ℝ)
    (E : Finset (Equiv.Perm (Fin n))) {r : ℝ}
    (hE : ∀ π ∈ E, r ≤ score b φ π) :
    (E.card : ℝ) / n.factorial ≤
      exp (Fintype.card β * (1 + log (n+1 : ℝ)) - n * r) := by
  have h : E.card * exp (n * r) ≤ (n.factorial : ℝ) * loss n (Fintype.card β) := by
    calc
      _ = ∑ _π ∈ E, exp (n * r) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ E, exp (n * score b φ π) := sum_le_sum
        (fun π hπ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hE π hπ) (Nat.cast_nonneg _)))
      _ ≤ ∑ π, exp (n * score b φ π) := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => (exp_pos _).le)
      _ ≤ _ := moment hn b φ
  rw [Real.exp_sub, ← loss_eq_exp, div_le_div_iff₀ (by positivity) (exp_pos _),
    mul_comm (loss _ _)]
  exact h

open Filter Asymptotics

theorem eventually_loss (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, d * (1 + log (n+1 : ℝ)) ≤ ε * n := by
  have h := (((isLittleO_const_id_atTop (1 : ℝ)).add
    Real.isLittleO_log_id_atTop).const_mul_left (d : ℝ)).bound (half_pos hε)
  have hk : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [hk.eventually h, eventually_ge_atTop 1] with n hn hn'
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  change ‖(d : ℝ) * (1 + log (n+1 : ℝ))‖ ≤ ε / 2 * ‖(n+1 : ℝ)‖ at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ))] at hn
  exact (le_abs_self _).trans (hn.trans (by nlinarith))

theorem uniform_deviation (β : Type*) [Fintype β] [DecidableEq β]
    {s r : ℝ} (hrs : r < s) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Fin n → β) (φ : Fin n → β → ℝ)
      (E : Finset (Equiv.Perm (Fin n))), (∀ π ∈ E, s ≤ score b φ π) →
      (E.card : ℝ) / n.factorial ≤ exp (-r * n) := by
  filter_upwards [eventually_loss (Fintype.card β) (sub_pos.mpr hrs),
    eventually_gt_atTop 0] with n hl hn b φ E hE
  refine (deviation hn b φ E hE).trans (Real.exp_le_exp.mpr ?_)
  linarith

end Spencer.Asymptotic.Match
