module

public import Spencer.Global.MarginTail

@[expose] public section

/-!
# Global estimates and upper supports for the margin function
-/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.MarginData
open Margin

variable (m : MarginData)

theorem phi_at {t : ℝ} (ht : t ≤ b) : m.phi t = m.p t := if_pos ht

theorem phi_start : 1 < m.phi a := (m.phi_at a_b.le).symm ▸ m.start

theorem phi_mid : 1/2 < m.phi 1.8 := (m.phi_at mid_b.le).symm ▸ m.mid

theorem phi_pos {t : ℝ} (ht : a ≤ t) : 0 < m.phi t := by
  by_cases hu : t ≤ b
  · rw [m.phi_at hu]
    exact m.pb_pos.trans_le (m.anti_p ⟨ht, hu⟩ ⟨a_b.le, le_rfl⟩ hu)
  · rw [phi, if_neg hu]
    exact m.tail_pos (not_le.mp hu).le

theorem phi_anti : AntitoneOn m.phi (Ici a) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · rw [m.phi_at hyb, m.phi_at (hxy.trans hyb)]
    exact m.anti_p ⟨hx, hxy.trans hyb⟩ ⟨hy, hyb⟩ hxy
  rw [phi, if_neg hyb]
  have hby := (not_le.mp hyb).le
  by_cases hxb : x ≤ b
  · rw [m.phi_at hxb]
    calc
      m.tail y ≤ m.tail b := m.anti_tail (mem_Ici.mpr le_rfl) (mem_Ici.mpr hby) hby
      _ = m.p b := m.tail_at
      _ ≤ m.p x := m.anti_p ⟨hx, hxb⟩ ⟨a_b.le, le_rfl⟩ hxb
  · rw [phi, if_neg hxb]
    exact m.anti_tail (mem_Ici.mpr (not_le.mp hxb).le) (mem_Ici.mpr hby) hxy

theorem phi_psi_pos {t : ℝ} (ht : a ≤ t) : 0 < m.psi t := by
  by_cases hu : t ≤ b
  · simp only [psi, dphi, phi, if_pos hu]
    exact m.psi_pos t ⟨ht, hu⟩
  · simp only [psi, dphi, phi, if_neg hu, tail_ode]
    exact m.tail''_pos (not_le.mp hu).le

theorem phi_residual {t : ℝ} (ht : a ≤ t) :
    (1 - m.phi t) * m.ddphi t ≤ m.psi t := by
  by_cases hu : t ≤ b
  · simp only [psi, ddphi, dphi, phi, if_pos hu]
    exact m.residual t ⟨ht, hu⟩
  · simp only [psi, ddphi, dphi, phi, if_neg hu, tail_ode]
    have hbt := (not_le.mp hu).le
    nlinarith [mul_pos (m.tail_pos hbt) (m.tail''_pos hbt)]

theorem dQ (t : ℝ) : HasDerivAt Q (1.05 * t - 1/3) t := by
  unfold Q
  convert ((((hasDerivAt_id' t).pow 2).const_mul 0.525).fun_sub
    ((hasDerivAt_id' t).div_const 3)).sub_const 0.39 using 1
  all_goals first | rfl | ring

theorem tail_comparison (t : ℝ) :
    HasDerivAt (fun x => m.tail x * Real.exp (Q x))
      (m.p b / b * Real.exp ((b ^ 2 - t ^ 2) / 2) * Real.exp (Q t) *
        (1 - t / 3 + t ^ 2 / 20)) t := by
  convert (m.d_tail t).fun_mul (dQ t).exp using 1
  all_goals first | rfl | unfold tail' tail; ring

theorem tail_ratio_mono : Monotone (fun x => m.tail x * Real.exp (Q x)) := by
  refine monotone_of_hasDerivAt_nonneg m.tail_comparison ?_
  intro t
  have hq : 0 ≤ 1 - t / 3 + t ^ 2 / 20 := by nlinarith [sq_nonneg (3 * t - 10)]
  exact mul_nonneg
    (mul_pos (mul_pos (div_pos m.pb_pos b_pos) (Real.exp_pos _)) (Real.exp_pos _)).le hq

theorem phi_majorizes {t : ℝ} (ht : 1.8 ≤ t) : Real.exp (-Q t) ≤ m.phi t := by
  by_cases hu : t ≤ b
  · rw [m.phi_at hu]
    exact m.majorizes t ⟨ht, hu⟩
  rw [phi, if_neg hu, Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    1 = Real.exp (-Q b) * Real.exp (Q b) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ m.tail b * Real.exp (Q b) := by
      rw [m.tail_at]
      exact mul_le_mul_of_nonneg_right (m.majorizes b ⟨mid_b.le, le_rfl⟩) (Real.exp_pos _).le
    _ ≤ m.tail t * Real.exp (Q t) := m.tail_ratio_mono (not_le.mp hu).le

open SignType in
theorem majorant_at_join : ∀ᶠ t in 𝓝 b, m.phi t ≤ m.p t := by
  have hd : deriv (fun t => m.p t - m.tail t) b > 0 := by
    rw [((m.dp b).fun_sub (m.d_tail b)).deriv, m.tail'_at]
    exact sub_pos.mpr m.join
  have hz : m.p b - m.tail b = 0 := by rw [m.tail_at, sub_self]
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz] with t ht
  by_cases h : t ≤ b
  · exact (m.phi_at h).le
  rw [phi, if_neg h]
  have hs : sign (m.p t - m.tail t) = 1 := ht.trans (sign_pos (sub_pos.mpr (not_le.mp h)))
  exact (sub_pos.mp (sign_eq_one_iff.mp hs)).le

/-- A globally smooth upper support near each point.
Its value and its first two derivatives give the selected data. -/
theorem upper_support (x : ℝ) :
    ∃ g g' : ℝ → ℝ, g x = m.phi x ∧ g' x = m.dphi x ∧
      (∀ᶠ t in 𝓝 x, m.phi t ≤ g t) ∧ (∀ t, HasDerivAt g (g' t) t) ∧
      HasDerivAt g' (m.ddphi x) x := by
  by_cases h : x ≤ b
  · refine ⟨m.p, m.p', (m.phi_at h).symm, (if_pos h).symm, ?_, m.dp, ?_⟩
    · rcases h.eq_or_lt with he | hl
      · subst x
        exact m.majorant_at_join
      · filter_upwards [gt_mem_nhds hl] with t ht
        exact (m.phi_at (le_of_lt ht)).le
    · rw [ddphi, if_pos h]
      exact m.ddp x
  · refine ⟨m.tail, m.tail', (if_neg h).symm, (if_neg h).symm, ?_, m.d_tail, ?_⟩
    · filter_upwards [lt_mem_nhds (not_le.mp h)] with t ht
      rw [phi, if_neg (not_le.mpr ht)]
    · rw [ddphi, if_neg h]
      exact m.dd_tail x

end Spencer.Global.MarginData
