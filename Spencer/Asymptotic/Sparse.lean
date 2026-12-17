module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Counting integer projection directions at small total cost

A direction is encoded by two nonnegative digit vectors. Summing
a geometric weight coordinate by coordinate bounds the size of the
small cost set. This avoids a separate sphere net at each support.
-/

noncomputable section

open Real Finset
namespace Spencer.Asymptotic.Sparse

abbrev Digits (n : ℕ) := Fin n → Fin (n+1)
abbrev Code (n : ℕ) := Digits n × Digits n
variable {n : ℕ}

def weight (u : Digits n) : ℝ := ∑ i, ((u i).val : ℝ)
def cost (z : Code n) : ℝ := weight z.1 + weight z.2

def vector (z : Code n) (i : Fin n) : ℝ := (z.1 i).val - ((z.2 i).val : ℝ)
def normSq (z : Code n) : ℝ := ∑ i, vector z i ^ 2
def light (n : ℕ) (p : ℝ) := Finset.univ.filter fun z : Code n =>
  cost z ≤ p ∧ 0 < normSq z

theorem geom_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hl : x < 1) :
    (∑ i : Fin m, x ^ i.val) ≤ 1 / (1-x) := by
  induction m with
  | zero => simpa using (show (0 : ℝ) ≤ 1 / (1-x) by
      exact div_nonneg zero_le_one (sub_nonneg.mpr hl.le))
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,pow_succ',← Finset.mul_sum]
    have hp : 1 - x ≠ 0 := (sub_pos.mpr hl).ne'
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hx)).trans_eq ?_
    field_simp
    ring

theorem geom_exp (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑ i : Fin m, exp (-a * i.val)) ≤ exp (1/a) := by
  have hx := Real.exp_pos (-a)
  have hl := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  simp_rw [mul_comm (-a), Real.exp_nat_mul]
  refine (geom_le m hx.le hl).trans (le_trans ?_ (Real.add_one_le_exp _))
  rw [div_le_iff₀ (sub_pos.mpr hl),Real.exp_neg]
  have he := Real.add_one_le_exp a
  field_simp
  linarith

theorem digits_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑ u : Digits n, exp (-a * weight u)) ≤ exp (n * (1/a)) := by
  have h (u : Digits n) : exp (-a * weight u) =
      ∏ i, exp (-a * (u i).val) := by
    rw [weight,Finset.mul_sum,Real.exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin (n+1))
    (fun _ j => exp (-a * j.val)),prod_const,card_univ,Fintype.card_fin,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)) (geom_exp _ ha) _

theorem code_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑ z : Code n, exp (-a * cost z)) ≤ exp (2 * (n * (1/a))) := by
  rw [Fintype.sum_prod_type,two_mul,Real.exp_add]
  simp only [cost,mul_add,Real.exp_add,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul (digits_exp n ha) (digits_exp n ha)
    (sum_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le

theorem light_card (n : ℕ) (p : ℝ) {a : ℝ} (ha : 0 < a) :
    ((light n p).card : ℝ) ≤ exp (a*p + 2 * (n * (1/a))) := by
  rw [Real.exp_add]
  calc
    _ = ∑ _z ∈ light n p, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ light n p, exp (a*p) * exp (-a * cost z) := by
      refine sum_le_sum fun z hz => ?_
      have h := (Finset.mem_filter.mp hz).2.1
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    _ ≤ ∑ z, exp (a*p) * exp (-a * cost z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (code_exp n ha) (exp_pos _).le

def unit (z : Code n) (i : Fin n) := vector z i / √(normSq z)

theorem unit_norm {z : Code n} (hz : 0 < normSq z) :
    ∑ i, unit z i ^ 2 = 1 := by
  simp only [unit,div_pow, Real.sq_sqrt hz.le,← Finset.sum_div]
  exact div_self hz.ne'

theorem norm_lower {z : Code n} {x : Fin n → ℝ}
    (hz : 0 < normSq z) (hx : ∀ i, vector z i ^ 2 ≤ vector z i * x i)
    {u : ℝ} (hu : 0 < u) (hn : (n : ℝ)*u^2 ≤ normSq z) :
    √(n : ℝ) * u ≤ ∑ j, unit z j * x j := by
  have hs : √(n : ℝ)*u ≤ √(normSq z) := by
    have h := Real.sqrt_le_sqrt hn
    rwa [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hu.le] at h
  refine hs.trans ?_
  simp only [unit,div_mul_eq_mul_div,← Finset.sum_div]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hz),← pow_two, Real.sq_sqrt hz.le]
  exact Finset.sum_le_sum (fun i _ => hx i)

theorem positive_digit (hn : 0 < n) {M x : ℝ} (hM : 0 < M) (hx : M ≤ x)
    (hx' : x^2 ≤ n) :
    ∃ p : Fin (n+1),
      (p.val : ℝ) ≤ x^2/M ∧
      x^2 ≤ (p.val : ℝ)^2 + 2 * (x^2/M) ∧
      (p.val : ℝ)^2 ≤ (p.val : ℝ)*x := by
  have hp : 0 ≤ x := hM.le.trans hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx₀ : x ≤ n := by
    by_contra! hg
    nlinarith [mul_nonneg hp (sub_nonneg.mpr (hn'.trans hg.le))]
  have hx₁ : x ≤ x^2/M := by
    rw [le_div_iff₀ hM]
    nlinarith
  let p := ⌊x⌋₊
  have hle : (p : ℝ) ≤ x := Nat.floor_le hp
  have hlt : x < p+1 := Nat.lt_floor_add_one x
  refine ⟨⟨p,Nat.lt_succ_of_le (Nat.floor_le_of_le hx₀)⟩,hle.trans hx₁,?_⟩
  change x^2 ≤ (p : ℝ)^2 + 2*(x^2/M) ∧ (p : ℝ)^2 ≤ (p : ℝ)*x
  constructor
  · nlinarith [sq_nonneg (x-(p : ℝ)),mul_nonneg hp (sub_nonneg.mpr hlt.le)]
  · nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem digits_exist (hn : 0 < n) {M x : ℝ} (hM : 0 < M) (hx : x^2 ≤ n) :
    ∃ p q : Fin (n+1),
      (p.val : ℝ) + q.val ≤ x^2/M ∧
      x^2 ≤ min (x^2) (M^2) + ((p.val : ℝ)-q.val)^2 + 2 * (x^2/M) ∧
      ((p.val : ℝ)-q.val)^2 ≤ ((p.val : ℝ)-q.val)*x := by
  have hh : 0 ≤ min (x^2) (M^2) := le_min (sq_nonneg _) (sq_nonneg _)
  by_cases h : M ≤ x
  · obtain ⟨p,hp,hp',hp''⟩ := positive_digit hn hM h hx
    refine ⟨p,0,?_⟩
    simp only [Fin.val_zero, Nat.cast_zero,add_zero,sub_zero]
    exact ⟨hp,by linarith,hp''⟩
  by_cases k : M ≤ -x
  · obtain ⟨q,hq,hq',hq''⟩ := positive_digit hn hM k (by rwa [neg_sq])
    rw [neg_sq] at hq hq'
    refine ⟨0,q,?_⟩
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,zero_sub,neg_sq,neg_mul]
    exact ⟨hq,by linarith,by linarith⟩
  · have hx' : x^2 ≤ M^2 := by
      exact sq_le_sq.mpr (by rw [abs_of_pos hM,abs_le]; constructor <;> linarith)
    refine ⟨0,0,?_⟩
    simp [min_eq_left hx']
    positivity

theorem cover {M u : ℝ} (hM : 0 < M) (hu : 0 < u) (hn : 0 < n)
    (x : Fin n → ℝ) (hx : ∑ i, x i ^ 2 = n)
    (hc : (∑ i, min (x i ^ 2) (M ^ 2)) / n ≤ 1-u^2-2/M) :
    ∃ z ∈ light n (n/M), √(n : ℝ) * u ≤ ∑ i, unit z i * x i := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hi (i : Fin n) : x i ^ 2 ≤ n := by
    exact (single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq hx
  choose p q hp hq hr using fun i => digits_exist hn hM (hi i)
  let z : Code n := (p,q)
  have hw : cost z ≤ n/M := by
    have hw' := Finset.sum_le_sum (s := univ) (fun i _ => hp i)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hx] at hw'
    exact hw'
  have ht : (n : ℝ) * u^2 ≤ normSq z := by
    have ht' := Finset.sum_le_sum (s := univ) (fun i _ => hq i)
    rw [hx,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.sum_div,hx] at ht'
    rw [div_le_iff₀ hn',sub_mul,
      show 2 / M * (n : ℝ) = 2*((n : ℝ)/M) by ring] at hc
    unfold normSq vector z
    simp only
    linarith
  have hpos : 0 < normSq z := lt_of_lt_of_le (by positivity) ht
  exact ⟨z,Finset.mem_filter.mpr ⟨mem_univ _,hw,hpos⟩,
    norm_lower hpos hr hu ht⟩

end Spencer.Asymptotic.Sparse
