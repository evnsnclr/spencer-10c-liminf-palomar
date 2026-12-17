module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Scalar forms of the row bound in Gu's trace argument -/

open Set
noncomputable section
namespace Spencer.Global

/-- Gu's pointwise estimate works at every trace cutoff θ. -/
theorem standardCap {v θ T D W F χ K : ℝ} (hχ : χ = v + K * F)
    (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hD : 0 ≤ D) (hgap : (1 - χ) * W ≤ 2 * D)
    (hT : T ≤ θ) (hTW : χ ≠ 1 → T ≤ max 0 W) :
    T ≤ 2 * D + v * θ + θ * K * F := by
  have hleft : (1 - χ) * T ≤ 2 * D := by
    by_cases h : χ = 1
    · simp only [h, sub_self, zero_mul]
      positivity
    rcases le_max_iff.mp (hTW h) with ht | ht
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) ht) (by positivity)
    · exact le_trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h1)) hgap
  calc
    T = (1 - χ) * T + χ * T := by ring
    _ ≤ 2 * D + χ * θ := add_le_add hleft (mul_le_mul_of_nonneg_left hT h0)
    _ = 2 * D + v * θ + θ * K * F := by rw [hχ]; ring

/-- Lift a conventional row profile to the full cutoff condition for a barrier. -/
theorem standardCaps {v θ K : ℝ} {D W F χ : ℝ → ℝ} {ok fixed : ℝ → Prop}
    (hθ : 0 < θ) (hK : 0 < K)
    (rows : ∀ y, ok y → χ y = v + K * F y ∧ 0 ≤ χ y ∧ χ y ≤ 1 ∧
      0 ≤ D y ∧ (1 - χ y) * W y ≤ 2 * D y ∧ (fixed y → χ y = 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y, ok y → ∀ T : ℝ, T ≤ θ →
      (¬fixed y → T ≤ max 0 (W y)) → T ≤ 2 * D y + v * θ + κ * F y := by
  refine ⟨θ * K, mul_pos hθ hK, ?_⟩
  intro y hy T hT hTW
  obtain ⟨hc,h0,h1,hD,hg,hf⟩ := rows y hy
  exact standardCap hc h0 h1 hD hg hT (fun h ↦ hTW (fun h' ↦ h (hf h')))

end Spencer.Global
