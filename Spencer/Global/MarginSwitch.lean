module

public import Spencer.Global.MarginEnd

@[expose] public section

/-!
# Switching between the moving barrier and the two-sided margin

The comparison polynomial need only be bounded on a compact interval.
The argument and the summation below are independent of its coefficients.
-/

noncomputable section
namespace Spencer.Global.MarginData
open Finset Set Margin

variable (m : MarginData) {c v T H β L y : ℝ}

theorem scaled_sq (hv : 0 < v) (y : ℝ) :
    v * (|y| / √v) ^ 2 = y ^ 2 := by
  rw [div_pow, Real.sq_sqrt hv.le, sq_abs, mul_div_cancel₀ _ hv.ne']

theorem scaled_range (hv : 0 < v) (hH : 0 ≤ H) (hy : y ^ 2 ≤ L)
    (hL : L ≤ v * H ^ 2) : |y| / √v ∈ Icc (0 : ℝ) H := by
  refine ⟨by positivity, le_of_sq_le_sq ?_ hH⟩
  apply le_of_mul_le_mul_left _ hv
  rw [scaled_sq hv]
  exact hy.trans hL

theorem P_abs (c v y : ℝ) : m.P c v |y| = m.P c v y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy]
    simp only [P, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem P_switch_bound (hv : 0 < v) (hT : T ≤ c / √v) (ht : T ≤ b)
    (ha : a ≤ T - H) (hx : |y| / √v ∈ Icc (0 : ℝ) H) :
    a ≤ (c - y) / √v ∧ a ≤ (c + y) / √v ∧
    m.P c v y ≤ m.p (T - |y| / √v) + m.p (min b (T + |y| / √v)) := by
  have hp := (Real.sqrt_pos.mpr hv).le
  have hl := ha.trans (sub_le_sub_left hx.2 T)
  have hr : a ≤ min b (T + |y| / √v) :=
    le_min a_b.le (by linarith only [hl, hx.1])
  have h₁ : T - |y| / √v ≤ (c - |y|) / √v := by
    rw [sub_div]
    gcongr
  have h₂ : min b (T + |y| / √v) ≤ (c + |y|) / √v := by
    rw [add_div]
    apply (min_le_right _ _).trans
    gcongr
  have low := hl.trans h₁
  refine ⟨low.trans (div_le_div_of_nonneg_right (sub_le_sub_left (le_abs_self y) _) hp),
    low.trans (div_le_div_of_nonneg_right ?_ hp), ?_⟩
  · linarith only [neg_abs_le y]
  · rw [← m.P_abs, P, ← m.phi_at ((sub_le_self T hx.1).trans ht),
      ← m.phi_at (min_le_left b (T + |y| / √v))]
    exact add_le_add (m.phi_anti (mem_Ici.mpr hl) (mem_Ici.mpr low) h₁)
      (m.phi_anti (mem_Ici.mpr hr) (mem_Ici.mpr (hr.trans h₂)) h₂)

/-- A compact comparison transfers every valid moving-barrier state to
the margin barrier at the same resource. Both scalar offsets, the switching
resource, the old polynomial and the new polynomial are parameters. -/
theorem transfer {n : ℕ} {h : ℝ → ℝ} (hv1 : v < 1) (hβ : 0 < β) (hβv : β < v)
    (hT : T ≤ c / √v) (ht : T ≤ b) (ha : a ≤ T - H)
    (hH : 0 ≤ H) (hpos : 0 < L) (hL : L ≤ v * H ^ 2)
    (hrange : ∀ z ∈ Icc (0 : ℝ) 1, h z ≤ 1)
    (hswitch : ∀ x ∈ Icc (0 : ℝ) H, m.p (T - x) + m.p (min b (T + x)) ≤
      β + (1 - β / v) * h (v * x ^ 2 / L))
    (y : Fin n → ℝ) (ho : ∀ i, y i ^ 2 ≤ L)
    (hs : (∑ i, h (y i ^ 2 / L)) < (n : ℝ) * v) :
    (∀ i, m.OK c v (y i)) ∧ (∑ i, m.F c v (y i)) < 0 := by
  have hv := hβ.trans hβv
  have hfac : 0 < 1 - β / v := sub_pos.mpr ((div_lt_one hv).mpr hβv)
  have hβ' : β < β / v := (lt_div_iff₀ hv).mpr (mul_lt_of_lt_one_right hβ hv1)
  have hp (i : Fin n) : a ≤ (c - y i) / √v ∧ a ≤ (c + y i) / √v ∧
      m.P c v (y i) ≤ β + (1 - β / v) * h (y i ^ 2 / L) := by
    have hx := scaled_range hv hH (ho i) hL
    obtain ⟨hl, hr, hP⟩ := m.P_switch_bound hv hT ht ha hx
    have hc := hswitch _ hx
    rw [scaled_sq hv] at hc
    exact ⟨hl, hr, hP.trans hc⟩
  constructor
  · intro i
    obtain ⟨hl, hr, hP⟩ := hp i
    refine ⟨hl, hr, hP.trans ?_⟩
    have hz := hrange (y i ^ 2 / L)
      ⟨div_nonneg (sq_nonneg _) hpos.le, (div_le_one hpos).mpr (ho i)⟩
    linarith only [hβ', mul_le_mul_of_nonneg_left hz hfac.le]
  · rw [m.sum_F_neg_iff hv]
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => (hp i).2.2)) ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    calc
      _ < (n : ℝ) * β + (1 - β / v) * ((n : ℝ) * v) := by gcongr
      _ = (n : ℝ) * v := by field_simp; ring

end Spencer.Global.MarginData
