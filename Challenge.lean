module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Large sign matrices have discrepancy above `√(81/50) √n`

For a real `n × n` matrix `A` write `disc A` for the least value of `‖A x‖_∞`
over signings `x ∈ {-1, 1}ⁿ`. Let `Sₙ` be the largest `disc A / √n` over
`n × n` matrices with entries `1` and `-1`.

The statement below says that for some `η > 0` and all sufficiently large `n`
there is an `n × n` sign matrix `A` with `disc A > (√(81/50) + η) √n`.
This is `liminf Sₙ > √(81/50) = 9/(5√2) ≈ 1.2728`. Since sign matrices have
entries in `[-1, 1]`, the same holds for the liminf of the corresponding
quantity `Dₙ` over matrices with entries in `[-1, 1]`, which appears in the
remarks on constant 10c of the optimization constants collection.

The statement uses only Mathlib notions. A matrix is a function
`Fin n → Fin n → ℝ`, a signing takes the values `1` and `-1`, and
`disc A > t` is written as: every signing has a row with absolute sum above `t`.
It says nothing about any single order and gives no value for `N`.
It does not change the lower bound on the constant 10c itself.
-/

@[expose] public section

namespace Spencer10c

/-- There are `η > 0` and `N` such that every order `n ≥ N` has a sign matrix
all of whose signings leave a row sum above `(√(81/50) + η) √n` in absolute value. -/
theorem eventual_sign_lower_bound_sqrt_81_div_50 :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ A : Fin n → Fin n → ℝ, (∀ i j : Fin n, A i j = 1 ∨ A i j = -1) ∧
        ∀ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) →
          ∃ i : Fin n,
            (Real.sqrt (81 / 50) + η) * Real.sqrt n < |∑ j : Fin n, A i j * x j| := by
  sorry

end Spencer10c
