module

public import Spencer.Asymptotic.Moments

@[expose] public section

/-!
# Distance to three candidate centers

The squared residual for {0, L, -L} has a particularly useful moment
bound on the triangle. Gaussian smoothing increases its expectation by
at most the variance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace Spencer.Asymptotic.Residual

open Rotation Weak Noise Moments Spencer.Asymptotic.Normal

def loss (L x : ℝ) := min (x^2) (min ((x-L)^2) ((x+L)^2))

theorem continuous (L : ℝ) : Continuous (loss L) := by
  unfold loss
  fun_prop

theorem nonneg (L x : ℝ) : 0 ≤ loss L x :=
  le_min (sq_nonneg _) (le_min (sq_nonneg _) (sq_nonneg _))

theorem le_square (L x : ℝ) : loss L x ≤ x^2 := min_le_left _ _

theorem le_shift (L x : ℝ) : loss L x ≤ (x-L)^2 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem le_other (L x : ℝ) : loss L x ≤ (x+L)^2 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem neg (L x : ℝ) : loss L (-x) = loss L x := by
  simp only [loss,neg_sq,show (-x-L)^2 = (x+L)^2 by ring,
    show (-x+L)^2 = (x-L)^2 by ring,min_comm ((x+L)^2)]

theorem integrable (L : ℝ) {μ : Measure ℝ} (h : Integrable (fun x => x^2) μ) :
    Integrable (loss L) μ :=
  h.mono_nonneg (continuous L).aestronglyMeasurable (Eventually.of_forall (nonneg L))
    (Eventually.of_forall (le_square L))

theorem gaussian_shift (v : ℝ≥0) (x c : ℝ) :
    Integrable (fun y => (y-c)^2) (gaussianReal x v) ∧
    (∫ y, (y-c)^2 ∂gaussianReal x v) = (x-c)^2+v := by
  have hf : Integrable (fun y => y) (gaussianReal x v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  have hq := square_integrable x v
  have hl : Integrable (fun y => (2*c)*y) (gaussianReal x v) := hf.const_mul _
  have hd : Integrable (fun y => y^2 - (2*c)*y) (gaussianReal x v) := hq.sub hl
  simp only [show ∀ y : ℝ, (y-c)^2 = y^2 - (2*c)*y + c^2 by intro y; ring]
  refine ⟨hd.add (integrable_const _),?_⟩
  rw [integral_add hd (integrable_const _),integral_sub hq hl,
    square_integral,integral_const_mul,integral_id_gaussianReal]
  simp
  ring

theorem gaussian_loss (L : ℝ) (v : ℝ≥0) (x : ℝ) :
    (∫ y, loss L y ∂gaussianReal x v) ≤ loss L x + v := by
  have hi := integrable L (square_integrable x v)
  unfold loss
  rw [← min_add_add_right,← min_add_add_right]
  refine le_min ?_ (le_min ?_ ?_)
  · exact (integral_mono hi (square_integrable _ _) (le_square L)).trans_eq (square_integral _ _)
  · exact (integral_mono hi (gaussian_shift v x L).1 (le_shift L)).trans_eq
      (gaussian_shift v x L).2
  · have h := gaussian_shift v x (-L)
    simp only [sub_neg_eq_add] at h
    exact (integral_mono hi h.1 (le_other L)).trans_eq h.2

theorem noise_loss (L : ℝ) (v : ℝ≥0) (x : ℝ) :
    (∫ y, loss L y ∂noise v x) ≤ loss L x + v := by
  have h := gaussian_loss L v x
  have k := gaussian_loss L v (-x)
  rw [neg] at k
  rw [Noise.apply,integral_smul_measure,
    integral_add_measure (integrable L (square_integrable _ _))
      (integrable L (square_integrable _ _)),smul_eq_mul]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  linarith

theorem smooth_loss (L : ℝ) (v : ℝ≥0) (μ : Single) :
    (∫ y, loss L y ∂smooth v μ) ≤ (∫ x, loss L x ∂μ.val) + v := by
  have hi := integrable L (smooth_square v μ)
  have hj := integrable L (moment μ).1
  have ha : Integrable (fun x => loss L x + v) μ.val := hj.add (integrable_const _)
  rw [smooth,Processing.integrate hi]
  refine (integral_mono (Processing.integrable_integral hi) ha (noise_loss L v)).trans_eq ?_
  rw [integral_add hj (integrable_const _)]
  simp

theorem triangle {L x y : ℝ} (h : |x|+|y| ≤ L) :
    x^2+y^2+2*loss L x ≤ L^2 := by
  have hl : loss L x ≤ (|x|-L)^2 := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_shift _ _
    · rw [abs_of_nonpos hx,show (-x-L)^2 = (x+L)^2 by ring]
      exact le_other _ _
  have hy : |y| ≤ L - |x| := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have hz := sq_abs x
  have hm : loss L x ≤ |x| * (L - |x|) := by
    rcases le_total |x| (L - |x|) with hu|hu
    · nlinarith [le_square L x,mul_le_mul_of_nonneg_left hu (abs_nonneg x)]
    · nlinarith [mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans hy)]
  nlinarith

end Spencer.Asymptotic.Residual
