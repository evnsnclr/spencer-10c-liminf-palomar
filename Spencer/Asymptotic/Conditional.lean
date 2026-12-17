module

public import Mathlib.Tactic.Choose
public import Spencer.Asymptotic.Match
public import Spencer.Asymptotic.Lottery

@[expose] public section

/-!
# Local permutation test criterion for the matching recurrence

The pair law is defined by two independent samples and a uniform
permutation. Arbitrary test arrays with a fixed right alphabet can
witness a lower bound on its conditional exponential rate.
-/

noncomputable section

open Filter Real
namespace Spencer.Asymptotic.Matching

open Lottery Rate Match

variable {ι X Y : Type*} {α : ι → Type*}
  {l : Filter ι} {n : ι → ℕ}

abbrev Space (Ω : Type*) (n : ℕ) := Ω × Ω × Equiv.Perm (Fin n)

variable (ρ : ∀ i, Space (α i) (n i) → X) (q : ∀ i, α i → Y)
  (f g : X → Y) [TopologicalSpace X]

def Witness (z : X) (d : ℝ) : Prop :=
  ∀ r : ℝ, r < d → ∃ s : ℝ, r < s ∧ ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
    ∃ β : Type, ∃ _ : Fintype β, ∀ i (x y : α i),
      ∃ (b : Fin (n i) → β) (φ : Fin (n i) → β → ℝ),
        ∀ π, ρ i (x,y,π) ∈ U → s ≤ score b φ π

theorem conditional [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (hn : Tendsto n l atTop)
    (hf : ∀ i x y π, f (ρ i (x,y,π)) = q i x)
    (hg : ∀ i x y π, g (ρ i (x,y,π)) = q i y)
    {z : X} {d : ℝ} (hw : Witness ρ z d) :
    Conditional (family ρ) (family q) l (fun i => (n i : ℝ)) f g z d := by
  classical
  intro ε hε
  obtain ⟨s,hs,U,hU,hz,β,hβ,h⟩ := hw (d-ε) (sub_lt_self d hε)
  refine ⟨U,hU,hz,?_⟩
  filter_upwards [hn.eventually (uniform_deviation β hs)] with i hi V W
  refine independent (ρ i) (q i) (q i) f g U V W (hf i) (hg i) ?_
  intro x y
  obtain ⟨b,φ,hφ⟩ := h i x y
  rw [hit_eq_card,Fintype.card_perm,Fintype.card_fin]
  exact hi b φ _ (fun π hπ => hφ π (Finset.mem_filter.mp hπ).2)

theorem lower_score {m : ℕ} (hm : 0 < m) {β : Type*}
  (b : Fin m → β) (φ : Fin m → β → ℝ) (T : Fin m → Fin m → ℝ)
  (δ : ℝ) (h : ∀ i j, φ i (b j) ≤ T i j ∧ T i j ≤ φ i (b j) + δ)
  (π : Equiv.Perm (Fin m)) :
  score id T π - δ ≤ score b φ π := by
  have h₁ : (∑ i, T i (π i)) ≤ (∑ i, φ i (b (π i))) + m*δ := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i (π i)).2)).trans_eq ?_
    simp [Finset.sum_add_distrib]
  have h₂ : (∑ i, ((∑ j, exp (φ i (b j))) / m - 1)) ≤
      ∑ i, ((∑ j, exp (T i j)) / m - 1) := by
    exact Finset.sum_le_sum fun i _ => sub_le_sub
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (h i j).1)
        (Nat.cast_nonneg _)) le_rfl
  simp only [score,id_eq]
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

def Test (A : X → ℝ) : Prop :=
  Continuous A ∧ ∀ δ : ℝ, 0 < δ → ∃ β : Type, ∃ _ : Fintype β, ∀ i (x y : α i),
    ∃ (b : Fin (n i) → β) (φ : Fin (n i) → β → ℝ),
      ∀ π, A (ρ i (x,y,π)) - δ ≤ score b φ π

theorem witness_of_tests {z : X} {d : ℝ}
    (h : ∀ t : ℝ, t < d → ∃ A, Test ρ A ∧ t < A z) : Witness ρ z d := by
  intro r hr
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨A,⟨hA,hT⟩,hAz⟩ := h s hs'
  obtain ⟨δ,hδ,hd⟩ := exists_between (sub_pos.mpr hAz)
  obtain ⟨β,hβ,ht⟩ := hT δ hδ
  refine ⟨s,hs,{x | s+δ < A x},isOpen_lt continuous_const hA,
    show s+δ < A z by linarith,β,hβ,?_⟩
  intro i x y
  obtain ⟨b,φ,hφ⟩ := ht i x y
  refine ⟨b,φ,fun π hπ => le_trans ?_ (hφ π)⟩
  exact (le_sub_iff_add_le.mpr (show s+δ < A (ρ i (x,y,π)) from hπ).le)

/-- Arbitrary input values can be quantized on the right alone.
A lower approximation suffices, so exponentiation incurs no error. -/
theorem test_of_table {L R : Type*} (T : L → R → ℝ) (hn : ∀ i, 0 < n i)
    (t : ∀ δ : ℝ, 0 < δ → ∃ β : Type, ∃ _ : Fintype β,
      ∃ (b : R → β) (φ : L → β → ℝ), ∀ l r,
        φ l (b r) ≤ T l r ∧ T l r ≤ φ l (b r) + δ)
    (left : ∀ i, α i → Fin (n i) → L) (right : ∀ i, α i → Fin (n i) → R)
    (A : X → ℝ) (hA : Continuous A)
    (he : ∀ i x y π, A (ρ i (x,y,π)) =
      score id (fun j k => T (left i x j) (right i y k)) π) :
    Test ρ A := by
  refine ⟨hA,?_⟩
  intro δ hδ
  obtain ⟨β,hβ,b,φ,h⟩ := t δ hδ
  refine ⟨β,hβ,fun i x y => ⟨fun k => b (right i y k),
    fun j => φ (left i x j),?_⟩⟩
  intro π
  rw [he]
  exact lower_score (hn i) _ _ _ _ (fun j k => h (left i x j) (right i y k)) π

/-- The finite right alphabet approximates a continuous test uniformly
on any two compact spaces. The cells need not be continuity sets. -/
theorem quantize {L : Type*} {R : Type} [TopologicalSpace L] [CompactSpace L]
    [TopologicalSpace R] [CompactSpace R] (T : L → R → ℝ)
    (hT : Continuous (fun p : L × R => T p.1 p.2)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ β : Type, ∃ _ : Fintype β, ∃ (b : R → β) (φ : L → β → ℝ), ∀ l r,
      φ l (b r) ≤ T l r ∧ T l r ≤ φ l (b r) + δ := by
  classical
  have hw (r : R) : ∃ W : Set R, IsOpen W ∧ r ∈ W ∧
      ∀ r' ∈ W, ∀ l, |T l r' - T l r| < δ/2 := by
    let U := {p : L × R | |T p.1 p.2 - T p.1 r| < δ/2}
    have hu : IsOpen U := isOpen_lt
      (hT.sub (hT.comp (continuous_fst.prodMk (continuous_const (y := r))))).abs
      continuous_const
    have hs : (Set.univ : Set L) ×ˢ ({r} : Set R) ⊆ U := by
      rintro ⟨l,r'⟩ ⟨_,hr'⟩
      obtain rfl : r' = r := hr'
      simpa [U] using (half_pos hδ)
    obtain ⟨V,W,_,hW,hV,hW',hVW⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hu hs
    exact ⟨W,hW,hW' (Set.mem_singleton r),fun r' hr' l =>
      hVW (show (l,r') ∈ V ×ˢ W from ⟨hV (Set.mem_univ _),hr'⟩)⟩
  choose W hW hr hosc using hw
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun r _ => Set.mem_iUnion.mpr ⟨r,hr r⟩)
  have hb (r : R) : ∃ x : S, r ∈ W x := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ r))
    obtain ⟨hx',hy⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x,hx'⟩,hy⟩
  choose b hb' using hb
  refine ⟨S,inferInstance,b,fun l y => T l y - δ/2,?_⟩
  intro l r
  have hh := abs_lt.mp (hosc (b r) r (hb' r) l)
  constructor <;> linarith

end Spencer.Asymptotic.Matching
