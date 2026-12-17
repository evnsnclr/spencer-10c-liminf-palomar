module

public import Spencer.Asymptotic.ScaledPrice
public import Spencer.Asymptotic.OneSide

@[expose] public section

/-!
# Quadratic section rewards at arbitrary radii and tilts
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
namespace Spencer.Asymptotic.Slice

open Rotation Weak Noise Moments ScaledPrice Variational Spencer.Asymptotic.Normal
open Tilt (variance scale variance_pos scale_pos)

structure Design where
  L : ℝ
  a : ℝ
  b : ℝ
  radius : 1 ≤ L
  first : a ∈ Set.Icc (0:ℝ) 4
  second : b ∈ Set.Icc (0:ℝ) 5

def edge (L y : ℝ) := L - min |y| L
def excess (L x y : ℝ) := max (|x| - edge L y) 0

variable {L : ℝ}

theorem edge_nn (L y : ℝ) : 0 ≤ edge L y := sub_nonneg.mpr (min_le_right _ _)
theorem edge_le (h : 0 < L) (y : ℝ) : edge L y ≤ L :=
  sub_le_self _ (le_min (abs_nonneg _) h.le)

theorem scaled (h : 0 < L) (y : ℝ) :
    s L y = (min |y| L / L)^2 := by
  rcases le_total |y| L with h'|h'
  · rw [min_eq_left h',← s_normalized h h',div_pow,div_pow,sq_abs]
  have hp : 1 ≤ |y/L| := by
    rw [abs_div,abs_of_pos h,le_div_iff₀ h,one_mul]
    exact h'
  rw [min_eq_right h',div_self h.ne',one_pow,s,min_eq_right]
  simpa using one_le_pow₀ hp (n := 2)

theorem excess_bound {x y : ℝ} (h : |x|+|y| ≤ L) (a : ℝ) :
    (excess L a y)^2 ≤ (a-x)^2 := by
  have he : excess L a y ≤ |a-x| := by
    have hh := (le_abs_self (|a| - |x|)).trans (abs_abs_sub_abs_le_abs_sub a x)
    unfold excess edge
    exact max_le (by linarith [min_le_left |y| L]) (abs_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) he 2).trans_eq (sq_abs _)

variable (D : Design)

def baseline (x y : ℝ) := D.a*r D.L*x^2 + D.b*r D.L*y^2
def reward (z : Plane) :=
  D.a*s D.L z.1 + D.b*s D.L z.2 - scale * (excess D.L z.1 z.2)^2

theorem pos : 0 < D.L := zero_lt_one.trans_le D.radius

theorem scaled_shift {x : ℝ} (hx : |x| ≤ D.L) (a : ℝ) :
    D.a*(r D.L*x^2 - s D.L a) ≤ 8*|a-x| := by
  let p := |x| / D.L
  let q := min |a| D.L / D.L
  have hp : 0 ≤ p := div_nonneg (abs_nonneg _) (pos D).le
  have hq : 0 ≤ q := div_nonneg (le_min (abs_nonneg _) (pos D).le) (pos D).le
  have h₁ : p ≤ 1 := (div_le_iff₀ (pos D)).mpr (by simpa using hx)
  have h₂ : q ≤ 1 := (div_le_iff₀ (pos D)).mpr (by rw [one_mul]; exact min_le_right _ _)
  have h₃ : p-q ≤ |a-x| := by
    have h : |x| - |a| ≤ |a-x| := by
      rw [abs_sub_comm a x]
      exact (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x a)
    unfold p q
    rw [← sub_div,div_le_iff₀ (pos D)]
    apply le_trans _ (le_mul_of_one_le_right (abs_nonneg _) D.radius)
    rcases min_choice |a| D.L with he|he
    · rwa [he]
    · rw [he]; linarith [abs_nonneg (a-x)]
  have h₄ : p^2-q^2 ≤ 2*|a-x| := by
    nlinarith [mul_le_mul_of_nonneg_right h₃ (add_nonneg hp hq),
      mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (abs_nonneg (a-x))]
  have h₅ : r D.L*x^2 = p^2 := by
    rw [← s_eq (pos D) hx,scaled (pos D),min_eq_left hx]
  rw [h₅,scaled (pos D)]
  exact (mul_le_mul_of_nonneg_left h₄ D.first.1).trans
    (by nlinarith [mul_le_mul_of_nonneg_right D.first.2 (abs_nonneg (a-x))])

theorem continuous : Continuous (reward D) := by
  unfold reward s excess edge
  fun_prop

theorem even (x y : ℝ) : reward D (-x,y) = reward D (x,y) := by
  simp [reward,s,excess,neg_div]

theorem shift {x y : ℝ} (h : |x|+|y| ≤ D.L) (a : ℝ) :
    baseline D x y - 1/10000 - 2*scale*(a-x)^2 ≤ reward D (a,y) := by
  have hs := scaled_shift D (show |x| ≤ D.L by linarith [abs_nonneg y]) a
  have he := mul_le_mul_of_nonneg_left (excess_bound h a) scale_pos.le
  have hb : 8*|a-x| ≤ 1/10000 + scale*(a-x)^2 := by
    unfold scale
    nlinarith [sq_abs (a-x),sq_nonneg (1000000*|a-x| - 1/250000)]
  simp only [reward,baseline]
  rw [s_eq (pos D) (show |y| ≤ D.L by linarith [abs_nonneg x])]
  linarith

theorem reward_le (x y : ℝ) :
    reward D (x,y) ≤ D.a + D.b - scale*(excess D.L x y)^2 := by
  simp only [reward]
  exact sub_le_sub (add_le_add (mul_le_of_le_one_right D.first.1 (s_range _ _).2)
    (mul_le_of_le_one_right D.second.1 (s_range _ _).2)) le_rfl

theorem ceiling (z : Plane) : reward D z ≤ D.a + D.b := by
  exact (reward_le D z.1 z.2).trans (sub_le_self _ (mul_nonneg scale_pos.le (sq_nonneg _)))

theorem abs_reward (z : Plane) : ‖reward D z‖ ≤ 9 + scale*z.1^2 := by
  have hg : excess D.L z.1 z.2 ≤ |z.1| :=
    max_le (sub_le_self _ (edge_nn _ _)) (abs_nonneg _)
  have hk := pow_le_pow_left₀ (le_max_right _ _) hg 2
  rw [sq_abs] at hk
  change (excess D.L z.1 z.2)^2 ≤ z.1^2 at hk
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · unfold reward
    linarith [mul_nonneg D.first.1 (s_range D.L z.1).1,
      mul_nonneg D.second.1 (s_range D.L z.2).1,mul_le_mul_of_nonneg_left hk scale_pos.le]
  · linarith [ceiling D z,D.first.2,D.second.2,mul_nonneg scale_pos.le (sq_nonneg z.1)]

theorem integrable {J : Measure Plane} [IsFiniteMeasure J]
    (hi : Integrable (fun z => z.1^2) J) : Integrable (reward D) J :=
  ((integrable_const (9:ℝ)).add (hi.const_mul scale)).mono'
    (continuous D).aestronglyMeasurable (Eventually.of_forall (abs_reward D))

theorem integrable_section {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hi : Integrable (fun x => x^2) μ) (y : ℝ) :
    Integrable (fun x => reward D (x,y)) μ :=
  ((integrable_const (9:ℝ)).add (hi.const_mul scale)).mono'
    ((continuous D).comp (continuous_id.prodMk (continuous_const (y := y)))).aestronglyMeasurable
    (Eventually.of_forall (fun x => abs_reward D (x,y)))

theorem gaussian {x y : ℝ} (h : |x|+|y| ≤ D.L) :
    baseline D x y - 1/5000 ≤ ∫ a, reward D (a,y) ∂gaussianReal x variance := by
  obtain ⟨hi,he⟩ := Residual.gaussian_shift variance x x
  have hk := integral_mono ((integrable_const (baseline D x y - 1/10000)).sub
    (hi.const_mul (2*scale))) (integrable_section D (square_integrable x variance) y) (shift D h)
  simp only [Pi.sub_apply] at hk
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,he] at hk
  have hv : (variance:ℝ) = 1/100000000000000000 := by norm_num [Tilt.variance]
  rw [hv,scale] at hk
  linarith

theorem kernel {x y : ℝ} (h : |x|+|y| ≤ D.L) :
    baseline D x y - 1/5000 ≤ ∫ a, reward D (a,y) ∂noise variance x := by
  have he : (∫ a, reward D (a,y) ∂gaussianReal (-x) variance) =
      ∫ a, reward D (a,y) ∂gaussianReal x variance := by
    have hc : Continuous (fun a => reward D (a,y)) :=
      (continuous D).comp (continuous_id.prodMk (continuous_const (y := y)))
    rw [← gaussianReal_map_neg,integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable]
    simp only [even]
  rw [Noise.apply,integral_smul_measure,integral_add_measure
    (integrable_section D (square_integrable _ _) _) (integrable_section D (square_integrable _ _) _),
    smul_eq_mul,he]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  linarith [gaussian D h]

open OneSide (joint)
open Expectation
variable {J : Measure Plane} {P Q : Single}

theorem reward_integrable (h : J.map Prod.fst = P.val) [IsProbabilityMeasure J] :
    Integrable (reward D) (joint J) := by
  apply integrable
  have hi := Moments.smooth_square variance P
  rw [← OneSide.first_law h] at hi
  exact (integrable_map_measure continuous_sq.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hi

theorem conditional (z : Plane) (h : |z.1| + |z.2| ≤ D.L) :
    baseline D z.1 z.2 - 1/5000 ≤ ∫ a, reward D a ∂OneSide.kernel z := by
  rw [OneSide.kernel,Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,
    integral_map measurable_prodMk_right.aemeasurable (continuous D).aestronglyMeasurable]
  exact kernel D h

theorem reward_mean [IsProbabilityMeasure J]
    (hP : J.map Prod.fst = P.val) (hQ : J.map Prod.snd = Q.val)
    (he : energy P = 1) (hf : energy Q = 1)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ D.L) :
    (D.a+D.b)*r D.L - 1/5000 ≤ ∫ z, reward D z ∂joint J := by
  have hp := OneSide.square J measurable_fst hP he
  have hq := OneSide.square J measurable_snd hQ hf
  have h := ((hp.scale (D.a*r D.L)).add (hq.scale (D.b*r D.L))).sub (constant (1/5000))
  rw [show D.a*r D.L*1+D.b*r D.L*1 = (D.a+D.b)*r D.L by ring] at h
  have hi := reward_integrable D hP
  rw [OneSide.joint,Processing.integrate hi,← h.value]
  exact integral_mono_ae h.integrable (Processing.integrable_integral hi) (ht.mono (conditional D))

end Spencer.Asymptotic.Slice
