module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Deterministic repeated-column padding of a robust sign matrix

A family of square orthogonal sign matrices with a uniform truncated
second moment gap at a dense set of orders gives a strict asymptotic
lower bound for sign discrepancy at every sufficiently large order.
-/

noncomputable section

open Finset Filter Real
namespace Spencer.Asymptotic.Padding

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C η δ α : ℝ}

/-- Orthogonality of a possibly rectangular collection of n-dimensional columns. -/
def Columns (M : Fin n → Fin r → ℝ) : Prop :=
  ∀ j k, ∑ i, M i j*M i k = if j = k then (n:ℝ) else 0

def Signs (x : Fin r → ℝ) : Prop := ∀ j, x j = 1 ∨ x j = -1

/-- The exact robust discrepancy hypothesis obtained at the dense orders. -/
structure Robust (A : Matrix (Fin n) (Fin n) ℝ) (C η : ℝ) : Prop where
  entries : ∀ i, Signs (A i)
  orthogonal : Columns A
  gap : ∀ x, Signs x → (n:ℝ)*η <
    ∑ i, max (((∑ j, A i j * x j)^2 / (n:ℝ)) - C^2) 0

/-- An order-n sign matrix defeats the discrepancy target α√n on all signings. -/
def Beats (n : ℕ) (α : ℝ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
      ∃ i, α * √(n:ℝ) < |∑ j, M i j * x j|

theorem Columns.energy {M : Fin n → Fin r → ℝ} (h : Columns M)
    {x : Fin r → ℝ} (hx : Signs x) :
    ∑ i, (∑ j, M i j * x j)^2 = (n:ℝ)*r := by
  have hsq (j) : x j * x j = 1 := by rcases hx j with hj|hj <;> rw [hj] <;> norm_num
  calc
    _ = ∑ i, ∑ j, ∑ k, x j * x k * (M i j * M i k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ _j : Fin r, (n:ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      unfold Columns at h
      simp_rw [← Finset.mul_sum, h]
      simp [hsq]
    _ = _ := by simp [mul_comm]

def extras (A : Matrix (Fin n) (Fin n) ℝ) (hr : r ≤ n) (i : Fin n) (j : Fin r) :=
  A i (Fin.castLE hr j)

theorem Columns.extras (h : Columns A) (hr : r ≤ n) : Columns (Padding.extras A hr) := by
  intro j k
  simpa only [Padding.extras, Fin.castLE_inj] using h (Fin.castLE hr j) (Fin.castLE hr k)

def padded (A : Matrix (Fin n) (Fin n) ℝ) (hr : r ≤ n) :
    Matrix (Fin (n+r)) (Fin (n+r)) ℝ :=
  Matrix.of (Fin.append (fun i ↦ Fin.append (A i) (extras A hr i)) (fun _ : Fin r ↦ fun _ ↦ 1))

theorem padded_entries (h : Robust A C η) (hr : r ≤ n) (i : Fin (n+r)) :
    Signs (padded A hr i) := by
  induction i using Fin.addCases with
  | left i =>
    intro j
    induction j using Fin.addCases with
    | left j => simpa [padded] using h.entries i j
    | right j => simpa [padded, extras] using h.entries i (Fin.castLE hr j)
  | right i => intro j; simp [padded]

theorem padded_sum (A : Matrix (Fin n) (Fin n) ℝ) (hr : r ≤ n)
    (x : Fin (n+r) → ℝ) (i : Fin n) :
    ∑ j, padded A hr (Fin.castAdd r i) j * x j =
      (∑ j, A i j * x (Fin.castAdd r j)) + ∑ j, extras A hr i j * x (Fin.natAdd n j) := by
  rw [Fin.sum_univ_add]
  simp only [padded, Matrix.of_apply, Fin.append_left, Fin.append_right]

/-- A one-coordinate perturbation estimate with a free positive parameter δ. -/
theorem local_bound {N R X Y : ℝ} (hN : 0 < N) (hR : 0 ≤ R)
    (hd : 0 < δ) (ha : α^2 = C^2 + 2*δ)
    (hs : |X+Y| ≤ α * √(N+R)) :
    δ*N * max (X^2/N-C^2) 0 ≤ δ^2*X^2 + Y^2 + δ*(2*δ*N + α^2*R) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h₁
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  apply max_le _ (by positivity)
  rw [show δ*N*(X^2/N-C^2)=δ*(X^2-N*C^2) by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h₁ hd.le, sq_nonneg (δ*X+Y),
    mul_nonneg hd.le (sq_nonneg Y), congrArg (fun t ↦ δ*N*t) ha]

theorem energy_bound {U V : Fin n → ℝ} (hn : 0 < n) (hd : 0 < δ)
    (ha : α^2 = C^2 + 2*δ) (ht : (1+δ*α^2)*(r:ℝ) ≤ δ^2*n)
    (hU : ∑ i, (U i)^2 = (n:ℝ)*n) (hV : ∑ i, (V i)^2 = (n:ℝ)*r)
    (hs : ∀ i, |U i + V i| ≤ α * √((n:ℝ)+r)) :
    ∑ i, max ((U i)^2/(n:ℝ)-C^2) 0 ≤ (n:ℝ)*(4*δ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h := Finset.sum_le_sum (s := univ) fun i _ ↦
    local_bound hn' (Nat.cast_nonneg r) hd ha (hs i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hU, hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ (mul_pos hd hn')).mp
  linarith only [h, mul_le_mul_of_nonneg_left ht hn'.le]

/-- At order n+r repeat the first r columns and add r rows filled with
ones. The proof even tolerates arbitrary choices of the last r sign rows. -/
theorem Robust.pad (h : Robust A C (4*δ)) (hn : 0 < n) (hr : r ≤ n)
    (hd : 0 < δ) (ha : α^2 = C^2 + 2*δ) (ht : (1+δ*α^2)*(r:ℝ) ≤ δ^2*n) :
    Beats (n+r) α := by
  refine ⟨padded A hr, padded_entries h hr, ?_⟩
  intro x hx
  by_contra! hsmall
  let y : Fin n → ℝ := fun j ↦ x (Fin.castAdd r j)
  let z : Fin r → ℝ := fun j ↦ x (Fin.natAdd n j)
  have hy : Signs y := fun j ↦ hx _
  have hz : Signs z := fun j ↦ hx _
  apply (h.gap y hy).not_ge
  apply energy_bound hn hd ha ht (h.orthogonal.energy hy) ((h.orthogonal.extras hr).energy hz)
  intro i
  have hi := hsmall (Fin.castAdd r i)
  rw [padded_sum, Nat.cast_add] at hi
  exact hi

def DenseRobust (C η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ((N-n:ℕ):ℝ) ≤ ε*n ∧
      ∃ A : Matrix (Fin n) (Fin n) ℝ, Robust A C η

/-- A strict liminf conclusion, in the equivalent form of a single
larger lower bound that holds at every sufficiently large integer order. -/
theorem DenseRobust.eventually (h : DenseRobust C η) (he : 0 < η) :
    ∃ α : ℝ, C < α ∧ ∀ᶠ N : ℕ in atTop, Beats N α := by
  let δ := η/4
  have hd : 0 < δ := by unfold δ; positivity
  let α := √(C^2 + 2*δ)
  have ha : α^2 = C^2 + 2*δ := Real.sq_sqrt (by positivity)
  have ha' : C < α := by
    have h₀ : 0 ≤ α := Real.sqrt_nonneg _
    nlinarith
  let ε := min 1 (δ^2/(1+δ*α^2))
  have hp : 0 < 1+δ*α^2 := by positivity
  have hε : 0 < ε := lt_min one_pos (by positivity)
  refine ⟨α,ha',?_⟩
  filter_upwards [h ε hε] with N hN
  obtain ⟨n,hn,hle,hr,A,hA⟩ := hN
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hrn : N-n ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact hr.trans (mul_le_of_le_one_left hn' (min_le_left _ _))
  have ht : (1+δ*α^2)*((N-n:ℕ):ℝ) ≤ δ^2*n := by
    calc
      _ ≤ (1+δ*α^2)*(ε*(n:ℝ)) := mul_le_mul_of_nonneg_left hr hp.le
      _ = (ε*(1+δ*α^2))*(n:ℝ) := by ring
      _ ≤ δ^2*n := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hp).mp (min_le_right _ _)) hn'
  rw [show η = 4*δ by unfold δ; ring] at hA
  simpa only [Nat.add_sub_of_le hle] using hA.pad hn hrn hd ha ht

end Spencer.Asymptotic.Padding
