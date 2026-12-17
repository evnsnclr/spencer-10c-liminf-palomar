module

public import Spencer.Asymptotic.Padding
public import Spencer.Asymptotic.Density

@[expose] public section

/-!
# Hadamard starting orders and their use in sign discrepancy

Construct the order 12 Paley matrix, verify orthogonality by integer
evaluation, and prove the multiplicative construction. The last theorem
reduces the all-orders liminf to a uniform robust gap at doubled orders.
-/

noncomputable section
open Finset Filter
namespace Spencer.Asymptotic.Hadamard
open Spencer.Asymptotic.Padding

variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin m) ℝ}

structure Good (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  entries : ∀ i, Signs (A i)
  cols : Columns A

/-- Quadratic residues modulo 11 give an explicit integer sign matrix. -/
def paleyInt (i j : Fin 12) : ℤ :=
  let r := (j.val+11-i.val)%11
  if i.val=0 ∨ j.val=0 ∨ r=1 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=9 then 1 else -1

def paley : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of (fun i j ↦ (paleyInt i j:ℝ))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem paley_int_orthogonal :
    ∀ j k, (∑ i, paleyInt i j * paleyInt i k) = if j=k then (12:ℤ) else 0 := by
  decide +kernel

theorem paley_good : Good paley where
  entries := by
    intro i j
    simp only [paley, Matrix.of_apply, paleyInt]
    split <;> norm_num
  cols := by
    intro j k
    have h := congrArg (fun z : ℤ ↦ (z:ℝ)) (paley_int_orthogonal j k)
    simp only [paley, Matrix.of_apply]
    push_cast at h ⊢
    simpa only [apply_ite (fun z : ℤ ↦ (z:ℝ)), Int.cast_ofNat, Int.cast_zero] using h

def product (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n*m)) (Fin (n*m)) ℝ :=
  Matrix.of (fun i j ↦ A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)

theorem Good.product_good (ha : Good A) (hb : Good B) : Good (product A B) where
  entries := by
    intro i j
    let e : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
    change A (e i).1 (e j).1 * B (e i).2 (e j).2 = 1 ∨
      A (e i).1 (e j).1 * B (e i).2 (e j).2 = -1
    rcases ha.entries (e i).1 (e j).1 with h|h <;>
      rcases hb.entries (e i).2 (e j).2 with g|g <;> simp [h,g]
  cols := by
    intro j k
    let e : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
    calc
      _ = ∑ i : Fin n × Fin m, product A B (e.symm i) j * product A B (e.symm i) k :=
        (Equiv.sum_comp e.symm (fun i ↦ product A B i j * product A B i k)).symm
      _ = (∑ i, A i (e j).1 * A i (e k).1) * (∑ t, B t (e j).2 * B t (e k).2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro t _
        simp only [product, Matrix.of_apply, e, Equiv.symm_symm, Equiv.symm_apply_apply]
        ring
      _ = _ := by
        rw [ha.cols, hb.cols, Nat.cast_mul]
        by_cases hjk : j = k
        · simp [hjk]
        · rw [if_neg hjk]
          by_cases h₀ : (e j).1 = (e k).1
          · have h₁ : (e j).2 ≠ (e k).2 := fun h ↦ hjk (e.injective (Prod.ext h₀ h))
            simp [h₁]
          · simp [h₀]

theorem unit_good : Good (Matrix.of (fun _ _ : Fin 1 ↦ (1:ℝ))) where
  entries := fun _ _ ↦ Or.inl rfl
  cols := by
    intro j k
    rw [Subsingleton.elim k j]
    simp

theorem order_twelve_pow (k : ℕ) : ∃ A : Matrix (Fin (12^k)) (Fin (12^k)) ℝ, Good A := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨_,unit_good⟩
  | succ k ih =>
    obtain ⟨A,ha⟩ := ih
    rw [pow_succ]
    exact ⟨_,ha.product_good paley_good⟩

/-- The robust conclusion at orders exposed to at least J random doublings. -/
def Doubled (J : ℕ) (C η : ℝ) : Prop :=
  ∀ h, 0 < h → (∃ A : Matrix (Fin h) (Fin h) ℝ, Good A) →
    ∀ j : ℕ, J ≤ j →
      ∃ A : Matrix (Fin (2^j*h)) (Fin (2^j*h)) ℝ, Robust A C η

theorem Doubled.dense {J : ℕ} {C η : ℝ} (h : Doubled J C η) : DenseRobust C η := by
  intro ε he
  filter_upwards [Density.dense_orders J he] with N hN
  obtain ⟨j,k,hj,hle,hr⟩ := hN
  exact ⟨2^j*12^k, by positivity, hle,hr,h _ (by positivity) (order_twelve_pow k) j hj⟩

/-- All sufficiently large square orders, without any divisibility condition. -/
theorem Doubled.eventually {J : ℕ} {C η : ℝ} (h : Doubled J C η) (he : 0 < η) :
    ∃ α : ℝ, C < α ∧ ∀ᶠ N : ℕ in atTop, Beats N α :=
  h.dense.eventually he

end Spencer.Asymptotic.Hadamard
