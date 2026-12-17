module

public import Spencer.Global.MarginCore
public import Spencer.Global.Rounding
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# From Gu's terminal barrier to the weighted-rounding hypotheses

The constant multiplying the square root of the dimension stays arbitrary.
-/

noncomputable section
namespace Spencer.Global.MarginData
open Finset Set Margin

variable {n : ℕ} (m : MarginData)

theorem sum_F_neg_iff {v : ℝ} (hv : 0 < v) (c : ℝ) (y : Fin n → ℝ) :
    (∑ i, m.F c v (y i)) < 0 ↔ (∑ i, m.P c v (y i)) < (n : ℝ) * v := by
  simp only [F, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_neg, div_lt_iff₀ hv]

theorem large_arg {t : ℝ} (ht : a ≤ t) (h : m.phi t < 1/2) : 1.8 < t := by
  by_contra! hle
  have hp := m.phi_anti (mem_Ici.mpr ht) (mem_Ici.mpr a_mid.le) hle
  exact h.not_ge (m.phi_mid.le.trans hp)

theorem both_large {v c : ℝ} {y : Fin n → ℝ}
    (ho : ∀ i, m.OK c v (y i)) (hs : (∑ i, m.P c v (y i)) < 1/2) (i : Fin n) :
    1.8 < (c - y i) / √v ∧ 1.8 < (c + y i) / √v := by
  have hi : m.P c v (y i) < 1/2 :=
    lt_of_le_of_lt (single_le_sum (f := fun j => m.P c v (y j))
      (fun j _ => (m.P_pos (ho j)).le) (mem_univ i)) hs
  have hl := (ho i).1
  have hr := (ho i).2.1
  exact ⟨m.large_arg hl ((le_add_of_nonneg_right (m.phi_pos hr).le).trans_lt hi),
    m.large_arg hr ((le_add_of_nonneg_left (m.phi_pos hl).le).trans_lt hi)⟩

theorem Q_scaled (u : ℝ) : Q (Round.alpha * u) = Round.f u := by
  have h : Round.alpha ^ 2 = 2 * Round.gamma :=
    Real.sq_sqrt (by norm_num [Round.gamma])
  rw [Q, mul_pow, h, Round.f, Round.lam, Round.mu, Round.gamma]
  ring

theorem arg_scaled (C d s : ℝ) (hs : 0 < s) :
    (C * √Round.gamma + √(Round.gamma / s) * d) / √(1 / (2 * s)) =
      Round.alpha * (C * √s + d) := by
  have hg : 0 ≤ Round.gamma := by norm_num [Round.gamma]
  have hsn := (Real.sqrt_pos.mpr hs).ne'
  rw [Real.sqrt_div hg, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
    Real.sqrt_one, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Round.alpha, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem arg_scaled_sub (C d s : ℝ) (hs : 0 < s) :
    (C * √Round.gamma - √(Round.gamma / s) * d) / √(1 / (2 * s)) =
      Round.alpha * (C * √s - d) := by
  simpa only [mul_neg, sub_eq_add_neg] using arg_scaled C (-d) s hs

/-- The two claims used by weighted rounding, for every positive dimension. -/
theorem rounding_endpoint (C : ℝ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ)
    (ho : ∀ i, m.OK (C * √Round.gamma) (1 / (2 * (n : ℝ)))
      (√(Round.gamma / (n : ℝ)) * ∑ j, A i j * x j))
    (hs : (∑ i, m.F (C * √Round.gamma) (1 / (2 * (n : ℝ)))
      (√(Round.gamma / (n : ℝ)) * ∑ j, A i j * x j)) < 0) :
    (∀ i, 1.8 < Round.alpha * (C * √(n : ℝ) - ∑ j, A i j * x j) ∧
      1.8 < Round.alpha * (C * √(n : ℝ) + ∑ j, A i j * x j)) ∧
    (∑ i, (Real.exp (-Round.f (C * √(n : ℝ) - ∑ j, A i j * x j)) +
      Real.exp (-Round.f (C * √(n : ℝ) + ∑ j, A i j * x j)))) < 1/2 := by
  let v := 1 / (2 * (n : ℝ))
  let y := fun i => √(Round.gamma / (n : ℝ)) * ∑ j, A i j * x j
  let c := C * √Round.gamma
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : 0 < v := by unfold v; positivity
  have hnv : (n : ℝ) * v = 1/2 := by unfold v; field_simp
  have hP := (m.sum_F_neg_iff hv c y).mp hs
  rw [hnv] at hP
  have hlarge := m.both_large (c := c) (v := v) (y := y) ho hP
  constructor
  · intro i
    simpa only [c, y, v, arg_scaled C _ _ hn', arg_scaled_sub C _ _ hn'] using hlarge i
  · refine lt_of_le_of_lt (sum_le_sum ?_) hP
    intro i _
    have h₁ := m.phi_majorizes (hlarge i).1.le
    have h₂ := m.phi_majorizes (hlarge i).2.le
    simp only [c, y, v, arg_scaled C _ _ hn', arg_scaled_sub C _ _ hn', Q_scaled] at h₁ h₂
    simp only [P, c, y, v, arg_scaled C _ _ hn', arg_scaled_sub C _ _ hn']
    exact add_le_add h₁ h₂

end Spencer.Global.MarginData
