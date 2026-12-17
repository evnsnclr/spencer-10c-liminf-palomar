module

public import Spencer.Asymptotic.Rate
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact finite probability spaces for shuffled doubling

The means here are uniform, and finite samples may have repeated
outcomes. All target sets are allowed. The conditional inequality is
obtained directly by summing the fibers over the two independent draws.
-/

noncomputable section

open Finset
namespace Spencer.Asymptotic.Lottery

variable {Ω Ψ Δ X Y ι : Type*} [Fintype Ω] [Fintype Ψ] [Fintype Δ]

def mark (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

@[simp] theorem mark_true {p : Prop} (h : p) : mark p = 1 := by
  simp [mark,h]

@[simp] theorem mark_false {p : Prop} (h : ¬p) : mark p = 0 := by
  simp [mark,h]

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

def mean (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

theorem mean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ => h ω)) (by positivity)

theorem mean_const [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω => c) = c := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp only [mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp]

theorem mean_add (f g : Ω → ℝ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul (c : ℝ) (f : Ω → ℝ) :
    mean (fun ω => c * f ω) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_prod (f : Ω × Ψ → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  rw [mean,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [mean, ← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card Ω : ℝ)]

theorem mean_equiv (e : Ω ≃ Ψ) (f : Ψ → ℝ) :
    mean (fun ω => f (e ω)) = mean f := by
  rw [mean,Equiv.sum_comp e f,Fintype.card_congr e]
  rfl

def hit (f : Ω → X) (U : Set X) : ℝ := mean fun ω => mark (f ω ∈ U)

theorem hit_eq_card (f : Ω → X) (U : Set X) :
    hit f U = by classical exact
      ((univ.filter (fun ω => f ω ∈ U)).card : ℝ) / Fintype.card Ω := by
  classical
  simp [hit,mean,mark]

theorem hit_nonneg (f : Ω → X) (U : Set X) : 0 ≤ hit f U := by
  rw [hit_eq_card]
  positivity

theorem hit_mono (f : Ω → X) {U V : Set X} (h : U ⊆ V) : hit f U ≤ hit f V := by
  apply mean_mono
  intro ω
  by_cases hw : f ω ∈ U
  · rw [mark_true hw,mark_true (h hw)]
  · rw [mark_false hw]
    exact mark_nonneg _

def family {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (f : ∀ i, α i → X) : Rate.Family ι X where
  mass i U := hit (f i) U
  empty := by
    intro i
    simp [hit,mark,mean]
  univ := by
    intro i
    simp [hit,mark,mean_const]
  mono i _ _ h := hit_mono _ h
  union := by
    intro i U V
    unfold hit
    rw [← mean_add]
    apply mean_mono
    intro ω
    by_cases hu : f i ω ∈ U <;> by_cases hv : f i ω ∈ V <;>
      simp [mark,hu,hv]

/-- Two independent draws followed by a conditional event on the third draw. -/
theorem independent (ρ : Ω × Ψ × Δ → X) (a : Ω → Y) (b : Ψ → Y)
    (f g : X → Y) (U : Set X) {K : ℝ} (V W : Set Y)
    (hf : ∀ x y z, f (ρ (x,y,z)) = a x) (hg : ∀ x y z, g (ρ (x,y,z)) = b y)
    (h : ∀ x y, hit (fun z => ρ (x,y,z)) U ≤ K) :
    hit ρ (U ∩ f ⁻¹' V ∩ g ⁻¹' W) ≤ K * hit a V * hit b W := by
  unfold hit
  rw [mean_prod]
  simp_rw [mean_prod (Ω := Ψ) (Ψ := Δ)]
  have hi (x : Ω) (y : Ψ) :
      mean (fun z => mark (ρ (x,y,z) ∈ U ∩ f ⁻¹' V ∩ g ⁻¹' W)) ≤
        (K * mark (a x ∈ V)) * mark (b y ∈ W) := by
    by_cases hv : a x ∈ V
    · by_cases hw : b y ∈ W
      · rw [mark_true hv,mark_true hw,mul_one,mul_one]
        exact (hit_mono (fun z => ρ (x,y,z)) (fun _ hx => hx.1.1)).trans (h x y)
      · simp [hg,hw,mark,mean]
    · simp [hf,hv,mark,mean]
  refine (mean_mono (fun x => mean_mono (hi x))).trans_eq ?_
  simp_rw [mean_mul]
  have hmul (x : Ω) : K * mark (a x ∈ V) * mean (fun y => mark (b y ∈ W)) =
      (K * mean (fun y => mark (b y ∈ W))) * mark (a x ∈ V) := by ring
  simp_rw [hmul,mean_mul]
  ring

end Spencer.Asymptotic.Lottery
