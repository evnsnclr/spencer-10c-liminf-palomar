module

public import Spencer.Global.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Trace obstruction for a barrier minimum

Gu's dimension argument admits a cutoff-dependent affine bound on
the contribution of each row. We use Bessel's inequality on the space
perpendicular to the resource gradient and all discarded rows.
-/

open Module Submodule Finset
noncomputable section
namespace Spencer.Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private theorem traceOn (K : Submodule ℝ E) (b : Fin n → E) (c : Fin n → ℝ)
    (ξ q : ℝ) (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, ‖b i‖ ^ 2 ≤ q)
    (h : ∀ w ∈ K, ξ * ‖w‖ ^ 2 ≤ ∑ i, c i * (inner ℝ (b i) w) ^ 2) :
    (finrank ℝ K : ℝ) * ξ ≤ (∑ i, c i) * q := by
  let e := stdOrthonormalBasis ℝ K
  let u : Fin (finrank ℝ K) → E := fun j => e j
  have ho : Orthonormal ℝ u := ⟨fun j => e.norm_eq_one j, fun _ _ hij => e.orthonormal.2 hij⟩
  calc
    (finrank ℝ K : ℝ) * ξ = ∑ j, ξ * ‖u j‖ ^ 2 := by simp [ho.1]
    _ ≤ ∑ j, ∑ i, c i * (inner ℝ (b i) (u j)) ^ 2 :=
      sum_le_sum fun j _ => h (u j) (e j).property
    _ = ∑ i, c i * ∑ j, (inner ℝ (b i) (u j)) ^ 2 := by
      rw [sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ (∑ i, c i) * q := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hc i)
      apply le_trans _ (hb i)
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (b i)] using
        (ho.sum_inner_products_le (s := univ) (b i))

/-- Bound the weighted Hessian trace after setting one linear functional
and a finite list of row functionals to zero. -/
private theorem traceCut (g : E) (b : Fin n → E) (W : Fin n → ℝ)
    (S : Finset (Fin n)) (ξ q : ℝ) (hξ : 0 < ξ)
    (hb : ∀ i, ‖b i‖ ^ 2 ≤ q)
    (h : ∀ w : E, inner ℝ g w = 0 → (∀ i ∈ S, inner ℝ (b i) w = 0) →
      ξ * ‖w‖ ^ 2 ≤ ∑ i, W i * (inner ℝ (b i) w) ^ 2) :
    ((finrank ℝ E : ℝ) - 1 - S.card) * ξ ≤
      (∑ i, if i ∈ S then 0 else max 0 (W i)) * q := by
  classical
  let u : Option S → E := fun o => o.elim g (fun i => b i)
  let K := Submodule.span ℝ (Set.range u)
  have hr : finrank ℝ K ≤ S.card + 1 := by
    simpa only [Set.finrank, K, Fintype.card_option, Fintype.card_coe] using
      (finrank_range_le_card (R := ℝ) u)
  have hr' : (finrank ℝ E : ℝ) - 1 - S.card ≤ (finrank ℝ Kᗮ : ℝ) := by
    have h1 : (finrank ℝ K : ℝ) + (finrank ℝ Kᗮ : ℝ) = (finrank ℝ E : ℝ) := by
      exact_mod_cast K.finrank_add_finrank_orthogonal
    have h2 : (finrank ℝ K : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hr
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right hr' hξ.le)
  refine traceOn Kᗮ b _ ξ q (fun i => ?_) hb ?_
  · split <;> simp
  intro w hw
  have hu (o : Option S) : inner ℝ (u o) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self o)) hw
  have he (i : Fin n) (hi : i ∈ S) : inner ℝ (b i) w = 0 := hu (some ⟨i,hi⟩)
  apply le_trans (h w (hu none) he)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [he i hi]
  · rw [if_neg hi]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The contradiction at a putative interior minimum. The elementary
rank estimate reserves one dimension for the resource gradient. -/
theorem Barrier.trace_obstruction {lo hi : ℝ} (P : Barrier lo hi)
    (hn : 0 < n) (v : ℝ) (hv : v ∈ Set.Icc lo hi) (y : Fin n → ℝ)
    (hy : ∀ i, P.ok v (y i)) (hF : (∑ i, P.F v (y i)) < 0)
    (g : E) (b : Fin n → E)
    (hq : 0 < (finrank ℝ E : ℝ) - 1 - n * v)
    (hb : ∀ i, ‖b i‖ ^ 2 ≤ (finrank ℝ E : ℝ) - 1 - n * v)
    (hess : ∀ w : E, inner ℝ g w = 0 → (∀ i, P.fixed v (y i) → inner ℝ (b i) w = 0) →
      (2 * ∑ i, P.D v (y i)) * ‖w‖ ^ 2 ≤ ∑ i, P.W v (y i) * (inner ℝ (b i) w) ^ 2) :
    False := by
  classical
  let q : ℝ := (finrank ℝ E : ℝ) - 1 - n * v
  let ξ := 2 * ∑ i, P.D v (y i)
  let θ := ξ / q
  have hξ : 0 < ξ := by
    apply mul_pos (by norm_num : (0:ℝ) < 2)
    exact sum_pos (fun i _ => P.pos hv (hy i)) ⟨⟨0,hn⟩, mem_univ _⟩
  have hθ : 0 < θ := div_pos hξ hq
  have hθq : θ * q = ξ := div_mul_cancel₀ ξ hq.ne'
  obtain ⟨κ, hκ, hcap⟩ := P.cap hv hθ
  let S := univ.filter fun i => P.fixed v (y i) ∨ θ ≤ P.W v (y i)
  let C := fun i => if i ∈ S then 0 else max 0 (P.W v (y i))
  let T := fun i => (if i ∈ S then θ else 0) + C i
  have hpoint (i : Fin n) : T i ≤ 2 * P.D v (y i) + v * θ + κ * P.F v (y i) := by
    apply hcap (y i) (hy i)
    · by_cases h : i ∈ S
      · simp [T,C,h]
      · have ht : ¬θ ≤ P.W v (y i) :=
          fun hh => h (mem_filter.mpr ⟨mem_univ _, Or.inr hh⟩)
        simpa [T,C,h] using (max_le hθ.le (not_le.mp ht).le)
    · intro ho
      by_cases h : i ∈ S
      · have hw := (mem_filter.mp h).2.resolve_left ho
        simpa [T,C,h] using hw.trans (le_max_right 0 _)
      · simp [T,C,h]
  have hcut : ((finrank ℝ E : ℝ) - 1 - S.card) * ξ ≤ (∑ i, C i) * q := by
    refine traceCut g b (fun i => P.W v (y i)) S ξ q hξ hb ?_
    intro w hg hw
    exact hess w hg fun i hi => hw i (mem_filter.mpr ⟨mem_univ _, Or.inl hi⟩)
  have hcut' : ((finrank ℝ E : ℝ) - 1 - S.card) * θ ≤ ∑ i, C i := by
    apply (mul_le_mul_iff_left₀ (show 0 < q from hq)).mp
    rw [mul_assoc, hθq]
    exact hcut
  have hsum : (∑ i, T i) = S.card * θ + ∑ i, C i := by
    simp [T, sum_add_distrib]
  have hupper := sum_le_sum (s := univ) fun i _ => hpoint i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hupper
  have hlast : ξ + v * ((n:ℝ) * θ) = ((finrank ℝ E : ℝ) - 1) * θ := by
    rw [← hθq]
    dsimp only [q]
    ring
  change (∑ i, T i) ≤ ξ + v * ((n:ℝ) * θ) + κ * (∑ i, P.F v (y i)) at hupper
  rw [hsum, hlast] at hupper
  linarith [mul_neg_of_pos_of_neg hκ hF]

end Spencer.Global
