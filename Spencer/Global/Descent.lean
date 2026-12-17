module

public import Spencer.Global.Frame

@[expose] public section

/-!
# A variational principle for square matrices

A feasible negative potential descends all the way to the lower
endpoint of the resource interval. The common multiplier may depend
on the spectral cutoff at the minimum.
-/

open Filter Set Topology Finset
noncomputable section
namespace Spencer.Global

variable {n : ℕ} {lo hi : ℝ}
  (R : Profile) (P : Barrier lo hi) (A : Matrix (Fin n) (Fin n) ℝ)

theorem Profile.cont_value : Continuous (R.value (n := n)) := by
  have hc := R.cont
  unfold value
  fun_prop

theorem cont_row (i : Fin n) : Continuous (fun x => row A x i) := by
  unfold row
  fun_prop

theorem descend (hn : 0 < n) (ha : ∀ i j, |A i j| ≤ 1) (hlo : 0 < lo)
    (h0 : ∃ x ∈ cube n, R.value x ∈ Icc lo hi ∧
      (∀ i, P.ok (R.value x) (row A x i)) ∧ (∑ i, P.F (R.value x) (row A x i)) < 0) :
    ∃ x ∈ cube n, R.value x = lo ∧ (∀ i, P.ok lo (row A x i)) ∧
      (∑ i, P.F lo (row A x i)) < 0 := by
  obtain ⟨z,hz,hv,ho,hs⟩ := h0
  obtain ⟨x,hx,hneg,hm⟩ := P.min_exists (cube n) R.value (row A)
    (cube_compact n) R.cont_value (cont_row A) ⟨z,⟨hz,hv,ho⟩,hs⟩
  have hvx := hlo.trans_le hx.2.1.1
  have he : R.value x = lo := by
    apply le_antisymm _ hx.2.1.1
    by_contra! ht
    apply P.no_min (cube n) R.value (row A) hn x hx hneg hm ht (R.grad x) (R.vec A x)
      (R.positive_budget x hn hx.1 hvx) (R.vec_budget A x hn hx.1 ha)
    intro w
    exact ⟨R.line x w, by ext; simp [Profile.line], R.line_cube x hx.1 w,
      R.line_value x hn hx.1 w, R.line_row A x w⟩
  exact ⟨x,hx.1,he,he ▸ hx.2.2,by unfold Barrier.obj at hneg; rwa [he] at hneg⟩

end Spencer.Global
