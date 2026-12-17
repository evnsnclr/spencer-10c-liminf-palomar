module

public import Spencer.Global.Rounding
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite product moments for independent binary variables

The formulas below allow zero probabilities. They are ring identities and require
only that each pair of weights sums to one.
-/
noncomputable section
open Finset
namespace Spencer.Global.Round.Total

variable {n : ℕ}

def law (w : Fin n → Bool → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∏ j, w j (ε j)

def avg (w g : Fin n → Bool → ℝ) (i : Fin n) : ℝ :=
  ∑ b, w i b * g i b

theorem law_sum {w : Fin n → Bool → ℝ} (hw : ∀ i, (∑ b, w i b) = 1) :
    (∑ ε, law w ε) = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ => Bool) w]
  simp only [hw, Finset.prod_const_one]

lemma avg_product (w g : Fin n → Bool → ℝ) :
    (∑ ε, law w ε * ∏ i, g i (ε i)) = ∏ i, avg w g i := by
  unfold law avg
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => Bool) (fun i b ↦ w i b * g i b)).symm

lemma avg_one {w : Fin n → Bool → ℝ} (hw : ∀ i, (∑ b, w i b) = 1)
    (g : Fin n → Bool → ℝ) (i : Fin n) :
    (∑ ε, law w ε * g i (ε i)) = avg w g i := by
  have h := avg_product w (fun j b ↦ if j=i then g j b else 1)
  have hi : ∀ j, avg w (fun k b ↦ if k=i then g k b else 1) j =
      if j=i then avg w g j else 1 := by
    intro j
    by_cases hji : j=i
    · simp [avg, hji]
    simp only [avg, if_neg hji, mul_one, hw]
  simp_rw [hi] at h
  simpa using h

lemma avg_two {w : Fin n → Bool → ℝ} (hw : ∀ i, (∑ b, w i b) = 1)
    (g : Fin n → Bool → ℝ) (i j : Fin n) :
    (∑ ε, law w ε * (g i (ε i) * g j (ε j))) =
      avg w g i * avg w g j +
      if j=i then avg w (fun k b ↦ (g k b)^2) j - (avg w g j)^2 else 0 := by
  by_cases hji : j=i
  · subst j
    have h := avg_one hw (fun k b ↦ (g k b)^2) i
    simp only [if_true, ← pow_two]
    rw [h]
    ring
  have h := avg_product w (fun k b ↦
    (if k=i then g k b else 1) * (if k=j then g k b else 1))
  have hi : ∀ k, avg w (fun r b ↦
      (if r=i then g r b else 1) * (if r=j then g r b else 1)) k =
      (if k=i then avg w g k else 1) * (if k=j then avg w g k else 1) := by
    intro k
    by_cases hki : k=i
    · subst k
      simp [avg,Ne.symm hji]
    by_cases hkj : k=j
    · subst k
      simp [avg,hji]
    simp only [avg,if_neg hki,if_neg hkj,mul_one,hw]
  simp_rw [hi,Finset.prod_mul_distrib] at h
  simpa [hji] using h

theorem avg_sum {w : Fin n → Bool → ℝ} (hw : ∀ i, (∑ b, w i b) = 1)
    (g : Fin n → Bool → ℝ) :
    (∑ ε, law w ε * ∑ i, g i (ε i)) = ∑ i, avg w g i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ avg_one hw g i

theorem avg_sq {w : Fin n → Bool → ℝ} (hw : ∀ i, (∑ b, w i b) = 1)
    (g : Fin n → Bool → ℝ) :
    (∑ ε, law w ε * (∑ i, g i (ε i)) ^ 2) =
      (∑ i, avg w g i)^2 +
      ∑ i, (avg w (fun j b ↦ (g j b)^2) i - (avg w g i)^2) := by
  calc
    _ = ∑ i, ∑ j, ∑ ε, law w ε * (g i (ε i) * g j (ε j)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ε _ ↦ by ring
    _ = _ := by
      simp_rw [avg_two hw g]
      simp [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, pow_two]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end Spencer.Global.Round.Total
