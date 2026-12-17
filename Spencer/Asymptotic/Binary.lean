module

public import Spencer.Asymptotic.Reduction

@[expose] public section

/-!
# Binary test on a triangular support

The threshold L/2 has mass at least 19/40 in each marginal if L² = 80/39.
Since the two upper events are disjoint, their signs disagree with
probability at least 19/20.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
namespace Spencer.Asymptotic.Binary

open Rotation Weak Variational

def bit (L x : ℝ) := if L/2 < |x| then (1:ℝ) else -1

theorem cases_bit (L x : ℝ) : bit L x = 1 ∨ bit L x = -1 := by
  unfold bit
  split <;> simp

theorem measurable_bit (L : ℝ) : Measurable (bit L) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_id.abs.measurable)
    measurable_const measurable_const

theorem bit_integrable (L : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (bit L) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_bit L).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rcases cases_bit L x with h|h <;> simp [h]

theorem cap {x y L : ℝ} (h : |x| + |y| ≤ L) :
    3*x^2+y^2 ≤ L^2*(2+bit L x) := by
  have hy : |y| ≤ L - |x| := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have he := sq_abs x
  unfold bit
  split
  · nlinarith [pow_le_pow_left₀ (add_nonneg (abs_nonneg x) (abs_nonneg y)) h 2,
      mul_nonneg (abs_nonneg x) (abs_nonneg y),sq_abs y]
  · rename_i hu
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hu) (abs_nonneg x)]

def bias (L : ℝ) (μ : Single) := ∫ x, bit L x ∂μ.val

variable {ν : Pair} {f g : Plane → ℝ} {μ : Single} {L : ℝ}

theorem push_bit (L : ℝ) (ν : Pair) {μ : Single} {f : Plane → ℝ} (hf : Measurable f)
    (hμ : (ν.val : Measure Plane).map f = μ.val) :
    Integrable (fun z => bit L (f z)) ν.val ∧
    (∫ z, bit L (f z) ∂ν.val) = bias L μ := by
  have hi : MeasurePreserving f (ν.val : Measure Plane) μ.val := ⟨hf,hμ⟩
  refine ⟨hi.integrable_comp_of_integrable (bit_integrable L _),?_⟩
  rw [bias,← hμ,integral_map hf.aemeasurable (measurable_bit L).aestronglyMeasurable]

theorem push_square (ν : Pair) {μ : Single} {f : Plane → ℝ} (hf : Measurable f)
    (hμ : (ν.val : Measure Plane).map f = μ.val) :
    Integrable (fun z => (f z)^2) ν.val ∧
    (∫ z, (f z)^2 ∂ν.val) = energy μ := by
  have hi : MeasurePreserving f (ν.val : Measure Plane) μ.val := ⟨hf,hμ⟩
  refine ⟨hi.integrable_comp_of_integrable (moment μ).1,?_⟩
  rw [energy,← hμ,integral_map hf.aemeasurable continuous_sq.aestronglyMeasurable]

theorem bias_lower {P Q : Single} (hL : L^2 = 80/39)
    (hf : Measurable f) (hg : Measurable g)
    (hP : (ν.val : Measure Plane).map f = P.val)
    (hQ : (ν.val : Measure Plane).map g = Q.val)
    (h₁ : energy P = 1) (h₂ : energy Q = 1)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |f z| + |g z| ≤ L) :
    -1/20 ≤ bias L P := by
  obtain ⟨hi,he⟩ := push_bit L ν hf hP
  obtain ⟨hp,hp'⟩ := push_square ν hf hP
  obtain ⟨hq,hq'⟩ := push_square ν hg hQ
  have ha : Integrable (fun z => 3*(f z)^2 + (g z)^2) ν.val :=
    (hp.const_mul 3).add hq
  have hb : Integrable (fun z => 2 + bit L (f z)) ν.val := (integrable_const _).add hi
  have h := integral_mono_ae ha (hb.const_mul (L^2)) (ht.mono fun _ hz => cap hz)
  rw [integral_const_mul,integral_add (integrable_const _) hi,
    integral_add (hp.const_mul _) hq,integral_const_mul,integral_const,hp',hq',h₁,h₂,he] at h
  simp only [probReal_univ,one_smul,hL] at h
  linarith

theorem separate {x y : ℝ} (h : |x|+|y| ≤ L) : bit L x + bit L y ≤ 0 := by
  unfold bit
  split_ifs <;> linarith

def test (L : ℝ) (z : Plane) := log (1 - (7/8)*bit L z.1 * bit L z.2)

theorem measurable_test (L : ℝ) : Measurable (test L) :=
  (measurable_const.sub ((measurable_const.mul ((measurable_bit L).comp measurable_fst)).mul
    ((measurable_bit L).comp measurable_snd))).log

def delta := (log (15/8)-log (1/8))/2

theorem delta_pos : 0 < delta := by
  unfold delta
  exact div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))) (by norm_num)

theorem test_good (z : Plane) (h : |z.1| + |z.2| ≤ L) :
    test L z = log (15/8) + delta * (bit L z.1 + bit L z.2) := by
  have hs := separate h
  unfold test delta
  rcases cases_bit L z.1 with hx|hx <;> rcases cases_bit L z.2 with hy|hy <;>
    rw [hx,hy] at hs ⊢
  · linarith
  all_goals norm_num

theorem test_exp (L : ℝ) (z : Plane) :
    exp (test L z) = 1 - 7/8 * (bit L z.1 * bit L z.2) := by
  unfold test
  rw [mul_assoc,Real.exp_log]
  rcases cases_bit L z.1 with hx|hx <;> rcases cases_bit L z.2 with hy|hy <;>
    rw [hx,hy] <;> norm_num

theorem test_product (L : ℝ) (P Q : Single) :
    Integrable (fun z => exp (test L z)) ((P.val : Measure ℝ).prod Q.val) ∧
    (∫ z, exp (test L z) ∂((P.val : Measure ℝ).prod Q.val)) =
      1 - 7/8 * (bias L P * bias L Q) := by
  have h := (bit_integrable L (P.val : Measure ℝ)).mul_prod
    (bit_integrable L (Q.val : Measure ℝ))
  simp_rw [test_exp]
  refine ⟨(integrable_const _).sub (h.const_mul _),?_⟩
  rw [integral_sub (integrable_const _) (h.const_mul _),integral_const_mul,integral_prod_mul]
  simp [bias]

theorem joint_test (ν : Pair)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L) :
    Integrable (test L) ν.val ∧
    (∫ z, test L z ∂ν.val) =
      log (15/8) + delta * (bias L (first ν) + bias L (second ν)) ∧
    bias L (first ν) + bias L (second ν) ≤ 0 := by
  obtain ⟨hi,he⟩ := push_bit L ν (μ := first ν) measurable_fst rfl
  obtain ⟨hj,hf⟩ := push_bit L ν (μ := second ν) measurable_snd rfl
  have hs : Integrable (fun z : Plane => bit L z.1 + bit L z.2) ν.val := hi.add hj
  have hz : (∫ z : Plane, bit L z.1 + bit L z.2 ∂ν.val) ≤ 0 :=
    integral_nonpos_of_ae (ht.mono fun _ h => separate h)
  rw [integral_add hi hj,he,hf] at hz
  have ha : test L =ᵐ[(ν.val : Measure Plane)] fun z =>
      log (15/8) + delta * (bit L z.1 + bit L z.2) := ht.mono test_good
  refine ⟨((integrable_const _).add (hs.const_mul _)).congr ha.symm,?_,hz⟩
  rw [integral_congr_ae ha,integral_add (integrable_const _) (hs.const_mul _),
    integral_const_mul,integral_add hi hj,he,hf]
  simp

theorem bias_product {x y : ℝ} (hx : -1/20 ≤ x) (hy : -1/20 ≤ y)
    (hs : x+y ≤ 0) : -(1/400) ≤ x*y := by
  have h₁ : x ≤ 1/20 := by linarith
  have h₂ : y ≤ 1/20 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem lower {d : ℝ} (hL : L^2 = 80/39)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L)
    (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1)
    (hd : Supports ν d) :
    (19/20)*log (15/8) + (1/20)*log (1/8) - 7/3200 ≤ d := by
  have hp := bias_lower (ν := ν) hL measurable_fst measurable_snd rfl rfl h₁ h₂ ht
  have hq := bias_lower (ν := ν) hL measurable_snd measurable_fst rfl rfl h₂ h₁
    (ht.mono fun _ hz => by rwa [add_comm])
  obtain ⟨hi,he,hs⟩ := joint_test ν ht
  obtain ⟨hj,hf⟩ := test_product L (first ν) (second ν)
  have h := hd.lower (measurable_test L) hi hj
  unfold payoff at h
  have hf' : (∫ z, exp (test L z) ∂(product ν)) =
      1 - 7/8 * (bias L (first ν) * bias L (second ν)) := hf
  rw [he,hf'] at h
  have hm := mul_le_mul_of_nonneg_left (add_le_add hp hq) delta_pos.le
  have hk := bias_product hp hq hs
  unfold delta at hm h
  linarith

end Spencer.Asymptotic.Binary
