module

public import Spencer.Global.MarginData
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # From the polynomial lower estimate for the exponential to the rounding bound -/
noncomputable section
namespace Spencer.Global
open Finset Margin

theorem exp_sum25 (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ Finset.range 26, x^i / (i.factorial : ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx 26

theorem majorizes_of_taylor (p : ℝ → ℝ)
    (h : ∀ t ∈ Set.Icc (1.8 : ℝ) Margin.b, 1 < p t *
      (∑ i ∈ Finset.range 26, (Margin.Q t)^i / (i.factorial : ℝ))) :
    ∀ t ∈ Set.Icc (1.8 : ℝ) Margin.b, Real.exp (-Margin.Q t) ≤ p t := by
  intro t ht
  have hQ : 0 ≤ Q t := by
    unfold Q
    nlinarith [ht.1, sq_nonneg (t-1.8)]
  have hn : 0 ≤ ∑ i ∈ range 26, (Q t)^i / (i.factorial : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  have hp : 0 ≤ p t := by
    by_contra! hn'
    linarith only [h t ht,mul_nonpos_of_nonpos_of_nonneg hn'.le hn]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact (h t ht).le.trans (mul_le_mul_of_nonneg_left (exp_sum25 _ hQ) hp)

end Spencer.Global
