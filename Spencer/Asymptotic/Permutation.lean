module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Fibers of a uniformly shuffled word

The map from permutations to words is studied for arbitrary finite
alphabets. A matching inducing a specified word gives an equivalence
on each label fiber. This yields the requisite upper bound even when
some labels have zero frequency.
-/

noncomputable section

open Finset
namespace Spencer.Asymptotic.Permutation

variable {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

def word (b : Fin n → β) (π : Equiv.Perm (Fin n)) : Fin n → β :=
  fun i => b (π i)

def count (b : Fin n → β) (j : β) : ℕ := Fintype.card {i // b i = j}

def restrict (b f : Fin n → β) (π : {σ // word b σ = f}) (j : β) :
    {i // f i = j} ≃ {i // b i = j} :=
  π.val.subtypeEquiv (fun i => by
    have hf : b (π.val i) = f i := congrFun π.property i
    rw [hf])

omit [Fintype β] [DecidableEq β] in
theorem restrict_injective (b f : Fin n → β) : Function.Injective (restrict b f) := by
  intro π σ h
  apply Subtype.ext
  refine Equiv.ext fun i => ?_
  have k := congrArg (fun g : {j // f j = f i} ≃ {j // b j = f i} =>
    (g ⟨i, rfl⟩).val) (congrFun h (f i))
  exact k

theorem fiber_card (b f : Fin n → β) :
    Fintype.card {π // word b π = f} ≤ ∏ j, (count b j).factorial := by
  cases isEmpty_or_nonempty {π // word b π = f} with
  | inl h =>
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  | inr h =>
    obtain ⟨π⟩ := h
    refine (Fintype.card_le_of_injective _ (restrict_injective b f)).trans_eq ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_equiv (restrict b f π j), Fintype.card_congr (restrict b f π j)]
    rfl

theorem sum_count (b : Fin n → β) : ∑ j, count b j = n := by
  simpa [count] using Fintype.sum_fiberwise' b (fun _ => (1 : ℕ))

theorem weighted_sum (b : Fin n → β) (W : β → ℝ) :
    ∑ j, (count b j : ℝ) * W j = ∑ i, W (b i) := by
  simpa [count] using Fintype.sum_fiberwise' b W

theorem weighted_prod (b : Fin n → β) (π : Equiv.Perm (Fin n)) :
    ∏ i, (count b (word b π i) : ℝ) = ∏ j, (count b j : ℝ) ^ count b j := by
  calc
    _ = ∏ i, (count b (b i) : ℝ) := Equiv.prod_comp π (fun i => (count b (b i) : ℝ))
    _ = _ := by
      simpa [count] using (Fintype.prod_fiberwise' b (fun j => (count b j : ℝ))).symm

end Spencer.Asymptotic.Permutation
