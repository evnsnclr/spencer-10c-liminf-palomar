module

public import Spencer.Global.ExcludedScalar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# The excluded-vertex estimate in Gu's weighted rounding argument

For a signed row of margin u, the weight of violating vertices is at most exp (-f u).
The estimate is independent of the number of rows and the coordinate budget.
-/
noncomputable section
open Set
namespace Spencer.Global.Round

variable {n : ℕ}

theorem mass_nonneg (x : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ε : Fin n → Bool) : 0 ≤ mass x ε :=
  mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun j _ ↦ Excluded.wt_nonneg (hx j) (ε j))

namespace Excluded

def slack (x a : ℝ) (b : Bool) := (1 - a * sign b) * |sign b - x|
def gain (x a : ℝ) (b : Bool) := wt x b * decay (slack x a b)

lemma slack_nonneg (x : ℝ) {a : ℝ} (ha : |a| ≤ 1) (b : Bool) : 0 ≤ slack x a b := by
  refine mul_nonneg ?_ (abs_nonneg _)
  cases b <;> norm_num [sign] <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]

lemma slack_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (a : ℝ) (b : Bool) :
    slack x a b = |sign b - x| - a * (sign b - x) := by
  cases b
  · simp only [slack, sign, Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_nonpos (show -1-x ≤ 0 by linarith [hx.1])]
    ring
  · simp only [slack, sign, ↓reduceIte]
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    ring

lemma gain_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (a : ℝ) (b : Bool) :
    0 ≤ gain x a b := mul_nonneg (wt_nonneg hx b) (decay_pos _).le

lemma sum_gain_le {x a : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1) :
    ∑ b, gain x a b ≤ 1 := by
  rw [Fintype.sum_bool]
  simp only [gain, wt, slack, sign, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
    sub_neg_eq_add]
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonpos (show -1-x ≤ 0 by linarith [hx.1]),
    show -(-1-x) = 1+x by ring]
  exact factor_le hx ha

lemma margin_slope {u : ℝ} (hu : 1.8 / alpha ≤ u) : 1.09 ≤ 2 * lam * u - mu := by
  have hpos : 0 < alpha := Real.sqrt_pos_of_pos (by norm_num [gamma])
  have hle : alpha ≤ 0.706 := Real.sqrt_le_iff.mpr (by norm_num [gamma])
  have hu' : 2.54 ≤ u := le_trans ((le_div_iff₀ hpos).mpr (by linarith)) hu
  unfold lam mu
  linarith

lemma decay_sum_le {u d : ℝ} (hu : 1.8 / alpha ≤ u)
    (s : Fin n → ℝ) (h0 : ∀ j, 0 ≤ s j) (hs : ∑ j, s j ≤ d-u) :
    Real.exp (-f d) ≤ Real.exp (-f u) * ∏ j, decay (s j) := by
  have hd : 0 ≤ d-u := le_trans (Finset.sum_nonneg fun j _ ↦ h0 j) hs
  have hs2 : ∑ j, s j ^ 2 ≤ (d-u)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ h0 j).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ h0 j) hs 2)
  have h1 := mul_le_mul_of_nonneg_left hs2 (by norm_num [lam] : 0 ≤ lam)
  have h2 := mul_le_mul_of_nonneg_right (margin_slope hu) hd
  unfold decay
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  unfold f
  nlinarith only [hs,h1,h2]

lemma violation_le (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (u : ℝ) (hu : 1.8 / alpha ≤ u)
    (ε : Fin n → Bool) (hv : u < ∑ j, a j * (sign (ε j) - x j)) :
    mass x ε ≤ Real.exp (-f u) * ∏ j, gain (x j) (a j) (ε j) := by
  let s : Fin n → ℝ := fun j ↦ slack (x j) (a j) (ε j)
  have h0 : ∀ j, 0 ≤ s j := fun j ↦ slack_nonneg (x j) (ha j) (ε j)
  have hs : ∑ j, s j ≤ dist x ε - u := by
    calc
      ∑ j, s j = ∑ j, (|sign (ε j) - x j| - a j * (sign (ε j) - x j)) :=
        Finset.sum_congr rfl fun j _ ↦ slack_eq (hx j) (a j) (ε j)
      _ ≤ dist x ε - u := by
        rw [Finset.sum_sub_distrib]
        exact sub_le_sub_left hv.le _
  have hw : 0 ≤ ∏ j, wt (x j) (ε j) := Finset.prod_nonneg fun j _ ↦ wt_nonneg (hx j) (ε j)
  refine (mul_le_mul_of_nonneg_right (decay_sum_le hu s h0 hs) hw).trans ?_
  unfold gain
  rw [Finset.prod_mul_distrib]
  dsimp [s]
  exact le_of_eq (mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _))

end Excluded
open Excluded

/-- A single signed row excludes at most its exponential margin budget in vertex mass. -/
theorem excluded_weight (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (u : ℝ) (hu : 1.8 / alpha ≤ u) :
    (∑ ε : Fin n → Bool, if u < ∑ j, a j * (sign (ε j) - x j) then mass x ε else 0)
      ≤ Real.exp (-f u) := by
  let g : Fin n → Bool → ℝ := fun j b ↦ gain (x j) (a j) b
  have hg : ∀ j b, 0 ≤ g j b := fun j b ↦ gain_nonneg (hx j) (a j) b
  have hs : ∑ ε : Fin n → Bool, ∏ j, g j (ε j) ≤ 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n ↦ Bool) g]
    exact Finset.prod_le_one₀ (fun j _ ↦ Finset.sum_nonneg fun b _ ↦ hg j b)
      (fun j _ ↦ sum_gain_le (hx j) (ha j))
  calc
    _ ≤ ∑ ε : Fin n → Bool, Real.exp (-f u) * ∏ j, g j (ε j) := by
      refine Finset.sum_le_sum ?_
      intro ε _
      split
      · exact violation_le x a hx ha u hu ε (by assumption)
      · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦ hg j (ε j))
    _ ≤ Real.exp (-f u) := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hs

end Spencer.Global.Round
