module

public import Spencer.Global.Moving
public import Spencer.Global.Descent

@[expose] public section

/-! # Reaching the switch with a moving barrier -/

open Finset Set
noncomputable section
namespace Spencer.Global.Moving

variable {n : ℕ}

/-- The resource at the origin is in the early interval for n ≥ 8. -/
theorem origin_value (R : Profile) (hn : 8 ≤ n) :
    R.value (0 : Fin n → ℝ) ∈ Icc (1/10 : ℝ) (71/200) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Profile.value, Pi.zero_apply, R.zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Set.mem_Icc, le_div_iff₀ hn0, div_le_iff₀ hn0]
  constructor <;> norm_num <;> linarith

/-- Start any early barrier at the origin and descend to v=1/10. -/
theorem descendEarly (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (hn : 8 ≤ n)
    (ha : ∀ i j, |A i j| ≤ 1) (P : Barrier (1/10) (71/200))
    (hinit : ∀ v ∈ Icc (1/10 : ℝ) (71/200), P.ok v 0 ∧ P.F v 0 < 0) :
    ∃ x ∈ cube n, R.value x = 1/10 ∧ (∀ i, P.ok (1/10) (row A x i)) ∧
      (∑ i, P.F (1/10) (row A x i)) < 0 := by
  have hn0 : 0 < n := by omega
  apply descend R P A hn0 ha (by norm_num)
  have hv := origin_value R hn
  obtain ⟨hOK,hF⟩ := hinit _ hv
  refine ⟨0, by intro j; simp, hv, ?_, ?_⟩
  · intro i
    simpa [row] using hOK
  · simp only [row, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hF

/-- Descent to the switching constraint for any moving profile on this interval. -/
theorem descendMoving (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (hn : 8 ≤ n)
    (ha : ∀ i j, |A i j| ≤ 1)
    {δ : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz : ℝ → ℝ → ℝ}
    (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds (1/10) (71/200) δ L Lp h hv hz hzz) :
    ∃ x ∈ cube n, R.value x = 1/10 ∧
      (∀ i, (row A x i)^2 ≤ L (1/10)) ∧
      (∑ i, h (1/10) ((row A x i)^2 / L (1/10))) < (n : ℝ) * (1/10) := by
  have hlo : (0 : ℝ) < 1/10 := by norm_num
  let P := barrier hlo le_rfl s m
  obtain ⟨x,hx,hu,ho,hF⟩ := descendEarly R A hn ha P
    (fun _ hu => initial hlo le_rfl s m hu)
  exact ⟨x,hx,hu,ho,mean hlo le_rfl s m _ _ hF⟩

end Spencer.Global.Moving
