module

public import Spencer.Global.Vertex
public import Spencer.Global.Margin
public import Spencer.Global.MarginEnd

@[expose] public section

/-! # Reduction of an all-orders bound to the switching inequalities -/

open Set Finset
noncomputable section
namespace Spencer.Global

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

theorem small_order (ha : ∀ i j, |A i j| ≤ 1) {C : ℝ}
    (hC : 0 ≤ C) (hn : (n:ℝ) ≤ C^2) : Good A (C * Real.sqrt n) := by
  refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  intro i
  calc
    _ ≤ ∑ j, |A i j * 1| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (1:ℝ) := sum_le_sum fun j _ => by simpa using ha i j
    _ = (n:ℝ) := by simp
    _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨hC,hn⟩) (Real.sqrt_nonneg _)

theorem MarginData.late (m : MarginData) (R : Profile)
    (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1) (C v : ℝ) (hv : 1 / (2 * (n:ℝ)) ≤ v)
    (x : Fin n → ℝ) (hx : x ∈ cube n) (hvx : R.value x = v)
    (ho : ∀ i, m.OK (C * Real.sqrt Round.gamma) v (row A x i))
    (hs : (∑ i, m.F (C * Real.sqrt Round.gamma) v (row A x i)) < 0) :
    Good A (C * Real.sqrt n) := by
  let s := 1 / (2 * (n:ℝ))
  have hpos : 0 < s := by unfold s; positivity
  let P := m.barrier (C * Real.sqrt Round.gamma) s v hpos
  obtain ⟨z,hz,hsz,hOK,hneg⟩ := descend R P A hn ha hpos
    ⟨x,hx,by rw [hvx]; exact ⟨hv,le_rfl⟩, by rw [hvx]; exact ho, by rw [hvx]; exact hs⟩
  obtain ⟨hm,hr⟩ := m.rounding_endpoint C hn A z hOK hneg
  exact Round.vertex R hn A ha z hz hsz _ hm hr

end Spencer.Global
