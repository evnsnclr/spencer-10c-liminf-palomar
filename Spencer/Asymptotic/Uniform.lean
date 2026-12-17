module

public import Spencer.Asymptotic.Rate
public import Spencer.Asymptotic.Limit

@[expose] public section

/-!
# Uniform doubling depth and first moment over signings

The directed filter retains every positive Hadamard starting order and
every starting matrix, even when these vary with the recursion depth.
The final transfer uses the actual finite signing count and a probability
mixture of Hadamard matrices. It concludes a strict real liminf.
-/

noncomputable section
open Filter Set Real Finset
namespace Spencer.Asymptotic.Uniform
open Hadamard Padding Rate

structure Start where
  size : ℕ
  pos : 0 < size
  matrix : Matrix (Fin size) (Fin size) ℝ
  good : Good matrix

def initial : Start := ⟨1,one_pos,_,unit_good⟩

structure Index where
  depth : ℕ
  start : Start

def Index.order (i : Index) : ℕ := 2^i.depth * i.start.size
def Index.next (i : Index) : Index := ⟨i.depth+1,i.start⟩

theorem order_pos (i : Index) : 0 < i.order := Nat.mul_pos (by positivity) i.start.pos

theorem order_next (i : Index) : i.next.order = 2*i.order := by
  simp only [Index.next, Index.order, pow_succ]
  ring

def depthFilter : Filter Index := comap Index.depth atTop

instance : depthFilter.NeBot := by
  refine Filter.comap_neBot ?_
  intro T hT
  obtain ⟨n,hn⟩ := Filter.nonempty_of_mem hT
  exact ⟨⟨n,initial⟩,hn⟩

theorem eventually_depth {f : Index → Prop} :
    (∀ᶠ i in depthFilter, f i) ↔ ∃ J, ∀ j ≥ J, ∀ A : Start, f ⟨j,A⟩ := by
  rw [depthFilter, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨J,h⟩
    exact ⟨J,fun j hj A ↦ h j hj ⟨j,A⟩ rfl⟩
  · rintro ⟨J,h⟩
    refine ⟨J,?_⟩
    rintro j hj ⟨k,A⟩ rfl
    exact h k hj A

theorem eventually_next (f : Index → Prop) :
    (∀ᶠ i in depthFilter, f i) ↔ ∀ᶠ i in depthFilter, f i.next := by
  rw [eventually_depth, eventually_depth]
  constructor
  · rintro ⟨J,h⟩
    exact ⟨J, fun j hj A ↦ h (j+1) (by omega) A⟩
  · rintro ⟨J,h⟩
    refine ⟨J+1,?_⟩
    rintro (_|j) hj A
    · omega
    · exact h j (by omega) A

def speed (i : Index) : ℝ := (i.order : ℝ)

theorem speed_tendsto : Tendsto speed depthFilter atTop := by
  rw [tendsto_atTop]
  intro x
  obtain ⟨J,hJ⟩ := exists_nat_gt x
  rw [eventually_depth]
  refine ⟨J,fun j hj A ↦ hJ.le.trans ?_⟩
  apply (Nat.cast_le (α := ℝ)).mpr
  exact hj.trans ((Nat.lt_two_pow_self (n := j)).le.trans
    (Nat.le_mul_of_pos_right _ A.pos))

variable {X Y : Type*} {P : Family Index X} {Q : Family Index Y}

/-- Equality of the merged law and the next-level empirical law implies
agreement of local rates with the correct factor of two. -/
theorem above_next [TopologicalSpace X] {g : Y → X}
    (h : ∀ i U, P.mass i.next U = Q.mass i (g ⁻¹' U)) (x : X) (r : ℝ) :
    Above P depthFilter speed r x ↔
      Above (Q.map g) depthFilter (fun i ↦ 2 * speed i) r x := by
  have hf (U : Set X) (s : ℝ) :
      (∀ᶠ i in depthFilter, P.mass i U ≤ exp (-s*speed i)) ↔
      ∀ᶠ i in depthFilter, (Q.map g).mass i U ≤ exp (-s*(2*speed i)) := by
    rw [eventually_next]
    simp only [h,Family.map,speed,order_next,Nat.cast_mul,Nat.cast_ofNat]
  unfold Above Fast
  simp_rw [hf]

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C η : ℝ}

/-- A Boolean cube parameterization of all real sign vectors. -/
def signs (b : Fin n → Bool) : Fin n → ℝ := fun j ↦ if b j then 1 else -1

theorem signs_mem (b : Fin n → Bool) : Signs (signs b) := by
  intro j
  unfold signs
  split <;> simp

theorem signs_surjective {x : Fin n → ℝ} (hx : Signs x) : ∃ b, signs b = x := by
  classical
  refine ⟨fun j ↦ decide (x j = 1),?_⟩
  funext j
  rcases hx j with h|h <;> norm_num [signs,h]

def truncated (A : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (x : Fin n → ℝ) :=
  ∑ i, min (((∑ j, A i j*x j)^2)/(n:ℝ)) (C^2)

theorem truncated_excess (hn : 0 < n) (h : Good A) {x : Fin n → ℝ} (hx : Signs x) :
    truncated A C x + (∑ i, max (((∑ j, A i j*x j)^2)/(n:ℝ)-C^2) 0) = (n:ℝ) := by
  have hmin (u : ℝ) : min u (C^2) + max (u-C^2) 0 = u := by
    rcases le_total u (C^2) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
  unfold truncated
  rw [← Finset.sum_add_distrib]
  simp_rw [hmin]
  rw [← Finset.sum_div, h.cols.energy hx, mul_div_cancel_right₀ _ (by positivity)]

noncomputable def failures (A : Matrix (Fin n) (Fin n) ℝ) (C η : ℝ) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun b ↦ (n:ℝ)*(1-η) ≤ truncated A C (signs b)

theorem robust_iff (hn : 0 < n) (h : Good A) :
    Robust A C η ↔ failures A C η = ∅ := by
  classical
  constructor
  · intro hr
    apply Finset.eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨_,hfail⟩ := Finset.mem_filter.mp hb
    linarith only [hr.gap _ (signs_mem b), truncated_excess (C := C) hn h (signs_mem b), hfail]
  · intro he
    refine ⟨h.entries,h.cols,?_⟩
    intro x hx
    obtain ⟨b,rfl⟩ := signs_surjective hx
    by_contra! ht
    have hb : b ∈ failures A C η := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by linarith only [ht,truncated_excess (C := C) hn h hx]⟩
    rw [he] at hb
    exact Finset.notMem_empty b hb

/-- A finite probability law on sign Hadamard matrices of fixed order. -/
structure Ensemble (n : ℕ) where
  support : Finset (Matrix (Fin n) (Fin n) ℝ)
  valid : ∀ A ∈ support, Good A
  weight : Matrix (Fin n) (Fin n) ℝ → ℝ
  pos : ∀ A ∈ support, 0 ≤ weight A
  total : ∑ A ∈ support, weight A = 1

def expected (E : Ensemble n) (C η : ℝ) : ℝ :=
  ∑ A ∈ E.support, E.weight A * (failures A C η).card

theorem exists_of_expected_lt_one (hn : 0 < n) (E : Ensemble n)
    (h : expected E C η < 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Robust A C η := by
  by_contra! hall
  apply h.not_ge
  rw [← E.total]
  apply Finset.sum_le_sum
  intro A hA
  have he : failures A C η ≠ ∅ := by
    exact fun hempty ↦ hall A ((robust_iff hn (E.valid A hA)).mpr hempty)
  have h₁ : 1 ≤ (failures A C η).card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  exact le_mul_of_one_le_right (E.pos A hA) (by exact_mod_cast h₁)

abbrev State (n : ℕ) (X : Type*) := Matrix (Fin n) (Fin n) ℝ → (Fin n → Bool) → X

def passing (f : (Fin n → Bool) → X) (U : Set X) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun b ↦ f b ∈ U)

@[simp] theorem mem_passing {f : (Fin n → Bool) → X} {b : Fin n → Bool} {U : Set X} :
    b ∈ passing f U ↔ f b ∈ U := by
  classical
  simp [passing]

def mass (E : Ensemble n) (f : State n X) (U : Set X) :=
  (∑ A ∈ E.support, E.weight A * ((passing (f A) U).card:ℝ)) / (2:ℝ)^n

variable (E : ∀ i : Index, Ensemble i.order) (f : ∀ i : Index, State i.order X)

def empirical : Family Index X where
  mass i := mass (E i) (f i)
  empty := by
    intro i
    classical
    simp [mass,passing]
  univ := by
    intro i
    classical
    simp only [mass,passing,Set.mem_univ,Finset.filter_true,Finset.card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
      ← Finset.sum_mul,(E i).total,one_mul]
    exact div_self (by positivity)
  mono := by
    intro i S T h
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro A hA
    apply mul_le_mul_of_nonneg_left _ ((E i).pos A hA)
    exact Nat.cast_le.mpr (Finset.card_le_card
      (fun _ hb ↦ mem_passing.mpr (h (mem_passing.mp hb))))
  union := by
    intro i S T
    classical
    unfold mass
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro A hA
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ ((E i).pos A hA)
    rw [show passing (f i A) (S ∪ T) = passing (f i A) S ∪ passing (f i A) T by
      ext b; simp]
    exact Nat.cast_le.mpr (Finset.card_union_le _ _)

def Represents (F : X → ℝ) (C : ℝ) : Prop :=
  ∀ i A, A ∈ (E i).support → ∀ b,
    F (f i A b) = truncated A C (signs b) / speed i

theorem empirical_threshold {F : X → ℝ} (hrep : Represents E f F C)
    (i : Index) (η : ℝ) :
    (empirical E f).mass i {x | 1-η ≤ F x} =
      expected (E i) C η / (2:ℝ)^i.order := by
  classical
  simp only [empirical,mass,expected]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  have hp : 0 < speed i := Nat.cast_pos.mpr (order_pos i)
  have he : passing (f i A) {x | 1-η ≤ F x} = failures A C η := by
    ext b
    rw [mem_passing,Set.mem_ofPred_eq,hrep i A hA b,le_div_iff₀ hp,mul_comm]
    simp only [failures,Finset.mem_filter,Finset.mem_univ,true_and,speed]
  rw [he]

theorem first_moment [TopologicalSpace X] [CompactSpace X]
    {F : X → ℝ} (hrep : Represents E f F C) (hf : Continuous F) {δ : ℝ}
    (h : ∀ x, 1 ≤ F x → Above (empirical E f) depthFilter speed (log 2 + δ) x) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in depthFilter,
      expected (E i) C η ≤ exp (-δ*speed i) := by
  obtain ⟨η,hη,hupper⟩ := robust_upper speed_tendsto hf h
  refine ⟨η,hη,?_⟩
  filter_upwards [hupper] with i hi
  rw [empirical_threshold E f hrep, div_le_iff₀ (by positivity)] at hi
  have he : (2:ℝ)^i.order = exp (speed i * log 2) := by
    rw [speed, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he, ← Real.exp_add, show -(log 2 + δ)*speed i + speed i*log 2 =
    -δ*speed i by ring] at hi
  exact hi

theorem doubled_of_first_moment {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ i in depthFilter, expected (E i) C η ≤ exp (-δ*speed i)) :
    ∃ J, Doubled J C η := by
  obtain ⟨J,hJ⟩ := eventually_depth.mp h
  refine ⟨J,?_⟩
  rintro n hn ⟨A,hA⟩ j hj
  let start : Start := ⟨n,hn,A,hA⟩
  let i : Index := ⟨j,start⟩
  have hspeed : 0 < speed i := Nat.cast_pos.mpr (order_pos i)
  have h₀ : exp (-δ*speed i) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hspeed)
  exact exists_of_expected_lt_one (order_pos i) (E i) ((hJ j hj start).trans_lt h₀)

/-- The compact face-rate criterion with all steps through the real
sign-only liminf. The state space and cap statistic are arbitrary provided
they represent the actual signed empirical truncated energy on the
indicated finite Hadamard ensembles. -/
theorem liminf_of_face_rate [TopologicalSpace X] [CompactSpace X]
    {F : X → ℝ} (hrep : Represents E f F C) (hf : Continuous F) {δ : ℝ}
    (hc : 0 ≤ C) (hd : 0 < δ)
    (h : ∀ x, 1 ≤ F x → Above (empirical E f) depthFilter speed (log 2 + δ) x) :
    C < liminf Limit.signThreshold atTop := by
  obtain ⟨η,hη,hu⟩ := first_moment E f hrep hf h
  obtain ⟨J,hJ⟩ := doubled_of_first_moment E hd hu
  exact Limit.liminf_of_doubled hc hη hJ

end Spencer.Asymptotic.Uniform
