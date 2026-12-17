module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Spencer.Asymptotic.Gap81

/-!
# Large sign matrices have discrepancy above `√(81/50) √n`

The theorem unfolds `Spencer.Asymptotic.Gap81.strict_sign_liminf`, a strict
inequality for the liminf of the exact sign-matrix constant at each order.
This file does not import Challenge.
-/

@[expose] public section

open Filter

namespace Spencer10c

/-- There are `η > 0` and `N` such that every order `n ≥ N` has a sign matrix
all of whose signings leave a row sum above `(√(81/50) + η) √n` in absolute value. -/
theorem eventual_sign_lower_bound_sqrt_81_div_50 :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ A : Fin n → Fin n → ℝ, (∀ i j : Fin n, A i j = 1 ∨ A i j = -1) ∧
        ∀ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) →
          ∃ i : Fin n,
            (Real.sqrt (81 / 50) + η) * Real.sqrt n < |∑ j : Fin n, A i j * x j| := by
  obtain ⟨c, hc, hlim⟩ := exists_between Spencer.Asymptotic.Gap81.strict_sign_liminf
  have hb : IsBoundedUnder (· ≥ ·) atTop Spencer.Asymptotic.Limit.signThreshold :=
    ⟨0, show ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ Spencer.Asymptotic.Limit.signThreshold n from
      Eventually.of_forall fun n => (Spencer.Asymptotic.Limit.least n).1.1⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlim hb)
  refine ⟨c - Real.sqrt (81 / 50), sub_pos.mpr hc, N, fun n hn => ?_⟩
  obtain ⟨A, hA, hbeat⟩ :=
    (Spencer.Asymptotic.Limit.beats_iff ((Real.sqrt_nonneg _).trans hc.le)).mpr (hN n hn)
  refine ⟨fun i j => A i j, hA, fun x hx => ?_⟩
  simpa only [add_sub_cancel] using hbeat x hx

end Spencer10c
