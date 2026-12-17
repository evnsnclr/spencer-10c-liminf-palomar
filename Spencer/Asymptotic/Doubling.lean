module

public import Spencer.Asymptotic.Uniform
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The shuffled Hadamard doubling map

The matrix uses one uniform relative matching, applied to the right
child. Each pair of rows gives the sum and difference of child outputs.
The exact energy normalization is stated for arbitrary signings.
-/

noncomputable section

open Finset
namespace Spencer.Asymptotic.Doubling

open Spencer.Asymptotic.Uniform Hadamard Padding

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ} {A B : Mat n}

def slot (t : Fin 2) (i : Fin n) : Fin (2*n) := finProdFinEquiv (t,i)

theorem slot_eq {t s : Fin 2} {i j : Fin n} :
    slot t i = slot s j ↔ t = s ∧ i = j := by
  simp [slot]

theorem slot_cases (P : Fin (2*n) → Prop) (h : ∀ t i, P (slot t i)) :
    ∀ k, P k := by
  intro k
  obtain ⟨⟨t,i⟩,rfl⟩ :=
    (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2*n)).surjective k
  exact h t i

theorem sum_halves {M : Type*} [AddCommMonoid M] (f : Fin (2*n) → M) :
    ∑ k, f k = (∑ i, f (slot 0 i)) + ∑ i, f (slot 1 i) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2*n)) f,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  rfl

def double (A B : Mat n) (π : Perm n) : Mat (2*n) :=
  Matrix.of (fun k l =>
    let a : Fin 2 × Fin n := finProdFinEquiv.symm k
    let b : Fin 2 × Fin n := finProdFinEquiv.symm l
    if b.1 = 0 then A a.2 b.2
    else if a.1 = 0 then B (π a.2) b.2 else -B (π a.2) b.2)

theorem double_slot (A B : Mat n) (π : Perm n) (t s : Fin 2) (i j : Fin n) :
    double A B π (slot t i) (slot s j) =
    if s = 0 then A i j else if t = 0 then B (π i) j else -B (π i) j := by
  simp only [double,slot,Matrix.of_apply,Equiv.symm_apply_apply]

theorem double_good (ha : Good A) (hb : Good B) (π : Perm n) :
    Good (double A B π) where
  entries := by
    refine slot_cases _ (fun t i => slot_cases _ ?_)
    intro s j
    rw [double_slot]
    split
    · exact ha.entries i j
    · split
      · exact hb.entries (π i) j
      · rcases hb.entries (π i) j with h|h <;> simp [h]
  cols := by
    refine slot_cases _ (fun t i => slot_cases _ ?_)
    intro s j
    rw [sum_halves]
    have hπ : (∑ k, B (π k) i * B (π k) j) = if i=j then (n:ℝ) else 0 :=
      (Equiv.sum_comp π (fun k => B k i * B k j)).trans (hb.cols i j)
    fin_cases t <;> fin_cases s <;>
      simp [double_slot,slot_eq,ha.cols i j,hπ,Finset.sum_neg_distrib] <;>
      split <;> ring

def joinBits (p : Bits n × Bits n) : Bits (2*n) :=
  fun k =>
    let a : Fin 2 × Fin n := finProdFinEquiv.symm k
    if a.1 = 0 then p.1 a.2 else p.2 a.2

theorem join_slot (p : Bits n × Bits n) (t : Fin 2) (i : Fin n) :
    joinBits p (slot t i) = if t = 0 then p.1 i else p.2 i := by
  simp [joinBits,slot]

def bitsEquiv : Bits n × Bits n ≃ Bits (2*n) where
  toFun := joinBits
  invFun z := (fun i => z (slot 0 i),fun i => z (slot 1 i))
  left_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [join_slot]
  right_inv := by
    intro z
    apply funext
    refine slot_cases _ ?_
    intro t i
    fin_cases t <;> simp [join_slot]

def row (A : Mat n) (b : Bits n) (i : Fin n) : ℝ :=
  ∑ j, A i j * signs b j

def normRow (A : Mat n) (b : Bits n) (i : Fin n) : ℝ :=
  row A b i / Real.sqrt (n : ℝ)

theorem row_double (π : Perm n) (x y : Bits n) (t : Fin 2) (i : Fin n) :
    row (double A B π) (joinBits (x,y)) (slot t i) =
    if t = 0 then row A x i + row B y (π i) else row A x i - row B y (π i) := by
  unfold row
  rw [sum_halves]
  fin_cases t <;> simp [double_slot,signs,join_slot,Finset.sum_neg_distrib,sub_eq_add_neg,-mul_ite]

theorem norm_double (π : Perm n) (x y : Bits n) (t : Fin 2) (i : Fin n) :
    normRow (double A B π) (joinBits (x,y)) (slot t i) =
    (if t = 0 then normRow A x i + normRow B y (π i)
     else normRow A x i - normRow B y (π i)) / Real.sqrt 2 := by
  unfold normRow
  rw [row_double,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num)]
  split <;> rw [mul_comm (Real.sqrt 2),← div_div] <;> ring

theorem norm_sq (A : Mat n) (b : Bits n) (i : Fin n) :
    normRow A b i ^ 2 = row A b i ^ 2 / n := by
  rw [normRow, div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem norm_energy (hn : 0 < n) (ha : Good A) (b : Bits n) :
    ∑ i, normRow A b i ^ 2 = n := by
  simp_rw [norm_sq]
  unfold row
  rw [← Finset.sum_div,ha.cols.energy (signs_mem b),mul_div_cancel_right₀ _ (by positivity)]

theorem truncated_norm (A : Mat n) (C : ℝ) (b : Bits n) :
    truncated A C (signs b) = ∑ i, min (normRow A b i ^ 2) (C ^ 2) := by
  simp only [norm_sq,truncated,row]

def rotation (F : ℝ → ℝ) (x y : ℝ) :=
  F |(x+y) / Real.sqrt 2| + F |(x-y) / Real.sqrt 2|

theorem rotation_neg_left (F : ℝ → ℝ) (x y : ℝ) :
    rotation F (-x) y = rotation F x y := by
  unfold rotation
  rw [show -x+y = -(x-y) by ring,show -x-y = -(x+y) by ring,
    neg_div,neg_div,abs_neg,abs_neg,add_comm]

theorem rotation_neg_right (F : ℝ → ℝ) (x y : ℝ) :
    rotation F x (-y) = rotation F x y := by
  unfold rotation
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem rotation_abs (F : ℝ → ℝ) (x y : ℝ) :
    rotation F |x| |y| = rotation F x y := by
  rcases le_total x 0 with h|h <;> rcases le_total y 0 with k|k <;>
    simp only [abs_of_nonpos,abs_of_nonneg,h,k,rotation_neg_left,rotation_neg_right]

theorem empirical_double (F : ℝ → ℝ) (π : Perm n) (x y : Bits n) :
    (∑ k, F |normRow (double A B π) (joinBits (x,y)) k|) =
    ∑ i, rotation F |normRow A x i| |normRow B y (π i)| := by
  rw [sum_halves,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rotation_abs]
  simp [norm_double,rotation]

end Spencer.Asymptotic.Doubling
