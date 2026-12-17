module

public import Spencer.Asymptotic.Tree
public import Spencer.Asymptotic.Rotation

@[expose] public section

/-!
# Empirical states of the actual shuffled Hadamard ensemble

Every source, normalized signing and matching has a state in the compact
weak spaces. Both marginal identities and the rotated parent identity are
equalities of probability measures.
-/

noncomputable section

open MeasureTheory Finset Filter
open scoped BoundedContinuousFunction
namespace Spencer.Asymptotic.Empirical

open Spencer.Asymptotic.Uniform Hadamard Doubling Spencer.Asymptotic.Tree Atomic Weak Rotation Lottery Rate Matching

variable {n : ℕ} {A : Mat n}

def origin : Single :=
  ⟨samples (fun _ : Unit => (0 : ℝ)),by
    intro t ht
    rw [integral_samples,mean_const]
    simp [ht]⟩

def magnitude (A : Mat n) (b : Bits n) (j : Fin n) := |normRow A b j|

theorem magnitude_energy (hn : 0 < n) (ha : Good A) (b : Bits n) :
    ∑ j, magnitude A b j ^ 2 = n := by
  simp only [magnitude,sq_abs,norm_energy hn ha]

theorem sample_moment [Nonempty (Fin n)] (X : Fin n → ℝ)
    (hx : ∑ i, X i ^ 2 = n) {t : ℝ} :
    mean (fun i => min (X i ^ 2) t) ≤ 1 := by
  refine (mean_mono (g := fun i => X i ^ 2) fun _ => min_le_left _ _).trans_eq ?_
  rw [mean,hx,Fintype.card_fin]
  have hn : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  exact div_self (by positivity)

def realized (hn : 0 < n) (ha : Good A) (b : Bits n) : Single := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨samples (magnitude A b),?_⟩
  intro t _
  rw [integral_samples]
  exact sample_moment _ (magnitude_energy hn ha b)

def state (n : ℕ) (A : Mat n) (b : Bits n) : Single := by
  classical
  exact if h : 0 < n ∧ Good A then realized h.1 h.2 b else origin

theorem state_eq (hn : 0 < n) (ha : Good A) (b : Bits n) :
    state n A b = realized hn ha b := by
  classical
  exact dif_pos ⟨hn,ha⟩

theorem integral_state (hn : 0 < n) (ha : Good A) (b : Bits n) (f : ℝ → ℝ) :
    (∫ x, f x ∂(state n A b).val) = mean (fun i => f (magnitude A b i)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [state_eq hn ha]
  exact integral_samples _ _

theorem capped_state (C : ℝ) (hn : 0 < n) (ha : Good A) (b : Bits n) :
    capped C (state n A b) = (∑ i, min (normRow A b i ^ 2) (C ^ 2)) / n := by
  rw [capped,integral_state hn ha]
  simp only [mean,magnitude,sq_abs,Fintype.card_fin]

def values (i : Index) (x : Sample i) := magnitude ((source i).draw x.1) x.2

theorem values_energy (i : Index) (x : Sample i) :
    ∑ j, values i x j ^ 2 = i.order :=
  magnitude_energy (order_pos i) ((source i).valid x.1) x.2

def pair (i : Index) (p : Space (Sample i) i.order) : Pair := by
  letI : Nonempty (Fin i.order) := ⟨⟨0,order_pos i⟩⟩
  refine ⟨samples (fun j => (values i p.1 j, values i p.2.1 (p.2.2 j))),?_⟩
  constructor <;> intro t _ <;> rw [integral_samples]
  · exact sample_moment _ (values_energy i p.1)
  · exact sample_moment (fun j => values i p.2.1 (p.2.2 j))
      ((Equiv.sum_comp p.2.2 (fun j => values i p.2.1 j ^ 2)).trans (values_energy i p.2.1))

theorem integral_pair (i : Index) (x y : Sample i) (π : Perm i.order) (F : ℝ × ℝ → ℝ) :
    (∫ z, F z ∂(pair i (x,y,π)).val) =
    mean (fun j => F (values i x j, values i y (π j))) := by
  let _ : Nonempty (Fin i.order) := ⟨⟨0,order_pos i⟩⟩
  exact integral_samples _ _

theorem first_pair (i : Index) (x y : Sample i) (π : Perm i.order) :
    first (pair i (x,y,π)) = observe state i x := by
  apply Subtype.ext
  apply equal
  intro F
  change (∫ u, F u ∂(push continuous_fst (pair i (x,y,π)).val)) =
    ∫ u, F u ∂(state i.order ((source i).draw x.1) x.2).val
  rw [integral_push _ _ F.continuous,integral_pair,
    integral_state (order_pos i) ((source i).valid x.1)]
  rfl

theorem second_pair (i : Index) (x y : Sample i) (π : Perm i.order) :
    second (pair i (x,y,π)) = observe state i y := by
  apply Subtype.ext
  apply equal
  intro F
  change (∫ u, F u ∂(push continuous_snd (pair i (x,y,π)).val)) =
    ∫ u, F u ∂(state i.order ((source i).draw y.1) y.2).val
  rw [integral_push _ _ F.continuous,integral_pair,
    integral_state (order_pos i) ((source i).valid y.1)]
  exact mean_equiv π (fun j => F (values i y j))

theorem parent_pair : Merges state pair parent := by
  intro i x y π
  apply Subtype.ext
  apply equal
  intro F
  have hg := double_good ((source i).valid x.1) ((source i).valid y.1) π
  change (∫ u, F u ∂(rotate (pair i (x,y,π)).val)) = _
  rw [rotate_integral,integral_pair,integral_pair,← mean_add,
    integral_state (Nat.mul_pos (by norm_num) (order_pos i)) hg]
  change mean (fun j => rotation F (values i x j) (values i y (π j))) / 2 =
    mean (fun k => F |normRow (double ((source i).draw x.1) ((source i).draw y.1) π)
      (joinBits (x.2,y.2)) k|)
  rw [mean,mean,empirical_double,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,div_div,mul_comm (i.order : ℝ)]
  rfl

def P := law state
def Q := family pair

theorem step (x : Single) (r : ℝ) :
    Above P depthFilter speed r x ↔
      Above (Q.map parent) depthFilter (fun i => 2*speed i) r x :=
  rate_step state pair parent parent_pair x r

theorem condition {ν : Pair} {d : ℝ} (h : Witness pair ν d) :
    Conditional Q P depthFilter speed first second ν d :=
  Tree.conditional state pair first second first_pair second_pair h

theorem transfer {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ)
    (h : ∀ μ, 1 ≤ capped C μ → Above P depthFilter speed (Real.log 2 + δ) μ) :
    C < Filter.liminf Limit.signThreshold atTop :=
  Tree.liminf state (continuous_capped C) hc hd (fun _ hn _ ha b => capped_state C hn ha b) h

end Spencer.Asymptotic.Empirical
