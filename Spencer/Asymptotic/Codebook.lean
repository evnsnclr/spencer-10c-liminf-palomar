module

public import Spencer.Asymptotic.Residual
public import Spencer.Asymptotic.Gibbs

@[expose] public section

/-!
# Entropy of a law approximated by three centers

A single test and three Gaussian integrals control differential entropy
by the mean squared distance to the nearest center.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace Spencer.Asymptotic.Codebook

open Gibbs Residual Spencer.Asymptotic.Normal

variable {u : ℝ≥0} {p : ℝ → ℝ} {M H : ℝ}

def guard (L : ℝ) (u : ℝ≥0) (y : ℝ) :=
  (gaussianPDFReal 0 u y + gaussianPDFReal L u y + gaussianPDFReal (-L) u y)/3

theorem guard_integrable (L : ℝ) (u : ℝ≥0) : Integrable (guard L u) :=
  (((integrable_gaussianPDFReal _ _).add
    (integrable_gaussianPDFReal _ _)).add (integrable_gaussianPDFReal _ _)).div_const _

theorem guard_integral (L : ℝ) (hu : 0 < u) :
    (∫ y, guard L u y) = 1 := by
  have h : Integrable (fun y => gaussianPDFReal 0 u y + gaussianPDFReal L u y) :=
    (integrable_gaussianPDFReal _ _).add (integrable_gaussianPDFReal _ _)
  unfold guard
  rw [integral_div,integral_add h (integrable_gaussianPDFReal _ _),
    integral_add (integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _)]
  simp only [integral_gaussianPDFReal_eq_one _ hu.ne']
  norm_num

def test (L : ℝ) (u : ℝ≥0) (y : ℝ) :=
  log (peak u) - log 3 - loss L y / (2*(u:ℝ))

theorem test_upper (L : ℝ) (hu : 0 < u) (y : ℝ) :
    exp (test L u y) ≤ guard L u y := by
  have hp (x : ℝ) := (gaussianPDFReal_pos x u y hu.ne').le
  have hd : loss L y = y^2 ∨ loss L y = (y-L)^2 ∨ loss L y = (y+L)^2 := by
    unfold loss
    rcases min_choice (y^2) (min ((y-L)^2) ((y+L)^2)) with h|h
    · exact Or.inl h
    · rw [h]
      exact Or.inr (min_choice _ _)
  have he : exp (test L u y) =
      exp (log (peak u) - loss L y / (2*(u:ℝ))) / 3 := by
    rw [test,sub_right_comm,exp_sub _ (log 3),exp_log (by norm_num : (0:ℝ) < 3)]
  rw [he,guard]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hh (x : ℝ) :
      exp (log (peak u) - (y-x)^2 / (2*(u:ℝ))) = gaussianPDFReal x u y := by
    rw [← log_density hu,exp_log (gaussianPDFReal_pos _ _ _ hu.ne')]
  rcases hd with h|h|h
  · have hz := hh 0
    rw [sub_zero] at hz
    rw [h,hz]
    linarith [hp L,hp (-L)]
  · rw [h,hh]
    linarith [hp 0,hp (-L)]
  · have hz := hh (-L)
    rw [sub_neg_eq_add] at hz
    rw [h,hz]
    linarith [hp 0,hp L]

theorem test_bound (hp : Law p M H) {T q : ℝ → ℝ}
    (hi : Integrable (fun y => p y * T y)) (hq : Integrable q)
    (ht : ∀ y, exp (T y) ≤ q y) (hm : (∫ y, q y) ≤ 1) :
    (∫ y, p y * T y) ≤ -H := by
  have h (y : ℝ) : p y * T y - p y * log (p y) ≤ q y - p y := by
    have he := Frame.log_tangent (exp_pos (T y)) (hp.positive y)
    rw [Real.log_exp] at he
    rw [← mul_sub]
    exact he.trans (sub_le_sub_right (ht y) _)
  have hs := integral_mono (hi.sub hp.info) (hq.sub hp.integrable) h
  simp only [Pi.sub_apply] at hs
  rw [integral_sub hi hp.info,integral_sub hq hp.integrable,hp.total,hp.entropy] at hs
  linarith

theorem entropy_upper (hp : Law p M H) {L : ℝ}
    (hr : Integrable (fun y => p y * loss L y))
    (hu : 0 < u) (hm : (∫ y, p y * loss L y) ≤ u) :
    H ≤ reference + log 3 + log u / 2 := by
  let c := log (peak u) - log 3
  have hf (y : ℝ) : p y * test L u y =
      c*p y - (p y*loss L y)/(2*(u:ℝ)) := by
    unfold c test
    ring
  have hi : Integrable (fun y => p y * test L u y) := by
    simp only [hf]
    exact (hp.integrable.const_mul c).sub (hr.div_const _)
  have he := test_bound hp hi (guard_integrable L u) (test_upper L hu) (guard_integral L hu).le
  simp only [hf] at he
  rw [integral_sub (hp.integrable.const_mul _) (hr.div_const _),
    integral_const_mul, hp.total, integral_div] at he
  have hd : (∫ y, p y * loss L y)/(2*(u:ℝ)) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold c at he
  rw [log_peak hu] at he
  unfold reference
  linarith

end Spencer.Asymptotic.Codebook
