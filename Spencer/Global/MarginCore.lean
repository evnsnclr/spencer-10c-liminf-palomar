module

public import Spencer.Global.MarginShape
public import Spencer.Global.Cap
public import Spencer.Global.Core
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The two-sided margin barrier

Gu uses the sum of the two one-sided costs. Positive resources permit
division by the square root, and the cutoff cost is exactly that sum.
-/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.MarginData
open Margin

variable (m : MarginData)

def P (c v y : ℝ) : ℝ :=
  m.phi ((c - y) / √v) + m.phi ((c + y) / √v)

def OK (c v y : ℝ) : Prop :=
  a ≤ (c - y) / √v ∧ a ≤ (c + y) / √v ∧ m.P c v y ≤ 1

def F (c v y : ℝ) : ℝ := m.P c v y / v - 1

def D (c v y : ℝ) : ℝ :=
  (m.psi ((c - y) / √v) + m.psi ((c + y) / √v)) / (2 * v ^ 2)

def W (c v y : ℝ) : ℝ :=
  (m.ddphi ((c - y) / √v) + m.ddphi ((c + y) / √v)) / v ^ 2

variable {c lo hi v w y : ℝ}

theorem P_pos (h : m.OK c v y) : 0 < m.P c v y :=
  add_pos (m.phi_pos h.1) (m.phi_pos h.2.1)

theorem D_pos (hv : 0 < v) (h : m.OK c v y) : 0 < m.D c v y :=
  div_pos (add_pos (m.phi_psi_pos h.1) (m.phi_psi_pos h.2.1)) (by positivity)

theorem gap {r t : ℝ} (ht : a ≤ t) (hr : m.phi t ≤ r) (hr' : r ≤ 1) :
    (1 - r) * m.ddphi t ≤ m.psi t := by
  rcases le_total 0 (m.ddphi t) with hp | hn
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hr 1) hp).trans (m.phi_residual ht)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') hn).trans
      (m.phi_psi_pos ht).le

theorem gap_total (h : m.OK c v y) :
    (1 - m.P c v y) * m.W c v y ≤ 2 * m.D c v y := by
  have left := m.gap h.1 (show m.phi ((c - y) / √v) ≤ m.P c v y from
      le_add_of_nonneg_right (m.phi_pos h.2.1).le) h.2.2
  have right := m.gap h.2.1 (show m.phi ((c + y) / √v) ≤ m.P c v y from
      le_add_of_nonneg_left (m.phi_pos h.1).le) h.2.2
  unfold W D
  rw [← mul_div_assoc, mul_add]
  exact (div_le_div_of_nonneg_right (add_le_add left right) (sq_nonneg v)).trans_eq
    (by ring)

theorem cap {θ : ℝ} (hv : 0 < v) (hθ : 0 < θ) (c : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y, m.OK c v y → ∀ T : ℝ, T ≤ θ →
      (¬(m.P c v y = 1) → T ≤ max 0 (m.W c v y)) →
      T ≤ 2 * m.D c v y + v * θ + κ * m.F c v y := by
  refine standardCaps (χ := m.P c v) hθ hv ?_
  intro y hy
  refine ⟨?_, (m.P_pos hy).le, hy.2.2, (m.D_pos hv hy).le, m.gap_total hy, id⟩
  unfold F
  field_simp
  ring

theorem arg_down {r : ℝ} (hv : 0 < v) (hw : 0 < w) (hwv : w ≤ v)
    (h : a ≤ r / √v) : r / √v ≤ r / √w := by
  have hr : 0 < r := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hv)).mp (a_pos.trans_le h)
  exact div_le_div_of_nonneg_left hr.le (Real.sqrt_pos.mpr hw) (Real.sqrt_le_sqrt hwv)

theorem down (hv : 0 < v) (hw : 0 < w) (hwv : w ≤ v) (h : m.OK c v y) :
    m.OK c w y := by
  have h₁ := arg_down hv hw hwv h.1
  have h₂ := arg_down hv hw hwv h.2.1
  refine ⟨h.1.trans h₁, h.2.1.trans h₂, le_trans ?_ h.2.2⟩
  exact add_le_add (m.phi_anti (mem_Ici.mpr h.1) (mem_Ici.mpr (h.1.trans h₁)) h₁)
    (m.phi_anti (mem_Ici.mpr h.2.1) (mem_Ici.mpr (h.2.1.trans h₂)) h₂)

theorem arg_strict (h : m.OK c v y) : a < (c - y) / √v ∧ a < (c + y) / √v := by
  have hl := m.phi_pos h.1
  have hr := m.phi_pos h.2.1
  have hs := h.2.2
  unfold P at hs
  constructor
  · refine h.1.lt_of_ne ?_
    intro e
    have hm := m.phi_start
    rw [e] at hm
    linarith
  · refine h.2.1.lt_of_ne ?_
    intro e
    have hm := m.phi_start
    rw [e] at hm
    linarith

end Spencer.Global.MarginData
