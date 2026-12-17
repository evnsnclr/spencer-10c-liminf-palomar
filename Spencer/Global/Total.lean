module

public import Spencer.Global.TotalMoment
public import Spencer.Global.TotalPoly
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The lower bound on total vertex weight in Gu's rounding argument

Gu, optimizationproblems PR 843, gives a product trial measure with a quadratic
distance correction. We bound the logarithm of each nonzero weight ratio from
below and use the tangent inequality for the exponential. The zero-weight case
is included directly. All that is needed about the original coordinate resource
is its polynomial lower bound summed over coordinates.
-/
noncomputable section
open Finset Set
namespace Spencer.Global.Round
namespace Total
variable {n : ℕ}

def trial (x : Fin n → ℝ) (i : Fin n) := prob (x i)
def step (x : Fin n → ℝ) (i : Fin n) (b : Bool) := |sign b - x i|
def score (x : Fin n → ℝ) (ε : Fin n → Bool) :=
  -f (dist x ε) + ∑ i, gain (x i) (ε i)

lemma trial_sum (x : Fin n → ℝ) (i : Fin n) : (∑ b, trial x i b) = 1 :=
  prob_sum (x i)

lemma avg_dist (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin n) :
    avg (trial x) (step x) i = mean (x i) := by
  have h1 : 0 ≤ 1 - x i := by linarith [(hx i).2]
  have h2 : -1 - x i ≤ 0 := by linarith [(hx i).1]
  simp only [avg, Fintype.sum_bool, trial, prob, step, sign, if_true, Bool.false_eq_true,
    if_false, abs_of_nonneg h1, abs_of_nonpos h2]
  unfold q p mean d z
  ring

lemma var_dist (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin n) :
    avg (trial x) (fun j b ↦ (step x j b)^2) i - (mean (x i))^2 = variance (x i) := by
  have h1 : 0 ≤ 1 - x i := by linarith [(hx i).2]
  have h2 : -1 - x i ≤ 0 := by linarith [(hx i).1]
  simp only [avg, Fintype.sum_bool, trial, prob, step, sign, if_true, Bool.false_eq_true,
    if_false, abs_of_nonneg h1, abs_of_nonpos h2]
  unfold variance q p mean d z
  ring

lemma avg_gain (x : Fin n → ℝ) (i : Fin n) :
    avg (trial x) (fun j ↦ gain (x j)) i = gainMean (x i) := by
  rw [avg, Fintype.sum_bool]
  rfl

lemma avg_score (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    (∑ ε, law (trial x) ε * score x ε) =
      0.39 - lam * ((∑ i, mean (x i))^2 + ∑ i, variance (x i)) +
      mu * (∑ i, mean (x i)) + ∑ i, gainMean (x i) := by
  have h1 := avg_sum (trial_sum x) (step x)
  have h2 := avg_sq (trial_sum x) (step x)
  have hg := avg_sum (trial_sum x) (fun j ↦ gain (x j))
  simp_rw [avg_dist x hx] at h1 h2
  simp_rw [var_dist x hx] at h2
  simp_rw [avg_gain] at hg
  calc
    _ = ∑ ε, (0.39 * law (trial x) ε - lam * (law (trial x) ε * (dist x ε)^2) +
        mu * (law (trial x) ε * dist x ε) +
        law (trial x) ε * ∑ j, gain (x j) (ε j)) := by
      apply Finset.sum_congr rfl
      intro ε _
      unfold score f
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, law_sum (trial_sum x), mul_one, hg]
      change (∑ ε, law (trial x) ε * dist x ε) = _ at h1
      change (∑ ε, law (trial x) ε * (dist x ε)^2) = _ at h2
      rw [h1,h2]

lemma mu_lower : 0.234 ≤ mu := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2 * 0.248698)
  unfold mu alpha gamma
  nlinarith [Real.sqrt_nonneg (2 * 0.248698)]

lemma avg_score_lower (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (hb : (∑ i, budget (x i)) ≤ 3/2) :
    -0.693 ≤ ∑ ε, law (trial x) ε * score x ε := by
  rw [avg_score x hx]
  let S := ∑ i, mean (x i)
  have hs : 0 ≤ S := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hz := (z_range (hx i)).1
    have hi := (hx i).1
    unfold mean d
    positivity
  have hv : 0 ≤ ∑ i, variance (x i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi := q_pos (hx i)
    unfold variance p
    positivity
  have h := Finset.sum_le_sum (s := univ) (fun i _ ↦ coordinate (hx i) S)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← Finset.sum_mul] at h
  have hslack := mul_nonneg (sq_nonneg S) (sub_nonneg.mpr hb)
  have hmu := mul_le_mul_of_nonneg_right mu_lower hs
  have hlam : lam ≤ 0.262 := by unfold lam; norm_num
  have hl := mul_le_mul_of_nonneg_right hlam (add_nonneg (sq_nonneg S) hv)
  dsimp [S] at h hslack hmu hl
  linarith only [h,hslack,hmu,hl,hb]

lemma half_exp : (1:ℝ)/2 ≤ Real.exp (-0.693) := by
  have h : -Real.log 2 ≤ -0.693 := by linarith [Real.log_two_gt_d9]
  have b := Real.exp_le_exp.mpr h
  simpa [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div] using b

lemma trial_nonneg (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (ε : Fin n → Bool) :
    0 ≤ law (trial x) ε :=
  Finset.prod_nonneg (fun i _ ↦ prob_nonneg (hx i) (ε i))

lemma pointwise (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (ε : Fin n → Bool) :
    law (trial x) ε * Real.exp (score x ε) ≤ mass x ε := by
  calc
    _ = Real.exp (-f (dist x ε)) *
        ∏ j, (prob (x j) (ε j) * Real.exp (gain (x j) (ε j))) := by
      rw [score,Real.exp_add,Real.exp_sum,Finset.prod_mul_distrib]
      unfold law trial
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun j _ ↦
        mul_nonneg (prob_nonneg (hx j) _) (Real.exp_pos _).le)
          (fun j _ ↦ wt_lower (hx j) (ε j))) (Real.exp_pos _).le

/-- Tangent form of Jensen's inequality. -/
lemma exp_average {ι : Type*} [Fintype ι] (w a : ι → ℝ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : (∑ i, w i) = 1) (ht : t ≤ ∑ i, w i * a i) :
    Real.exp t ≤ ∑ i, w i * Real.exp (a i) := by
  calc
    _ ≤ Real.exp t * ((∑ i, w i * a i) - t * ∑ i, w i + ∑ i, w i) := by
      rw [h1]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
    _ = ∑ i, w i * (Real.exp t * (a i - t + 1)) := by
      rw [mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
      calc
        _ ≤ Real.exp t * Real.exp (a i - t) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, add_sub_cancel]

end Total

open Total in
/-- Gu's total mass estimate using only the polynomial coordinate budget. -/
theorem total_weight {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (hb : (∑ j, (1 - (x j)^2)*(0.355 - 0.032*(x j)^2)) ≤ 3/2) :
    1/2 ≤ ∑ ε, mass x ε := by
  refine half_exp.trans ?_
  refine (exp_average (law (trial x)) (score x) (-0.693) (trial_nonneg x hx)
    (law_sum (trial_sum x)) (avg_score_lower x hx hb)).trans ?_
  exact Finset.sum_le_sum fun ε _ ↦ pointwise x hx ε

end Spencer.Global.Round
