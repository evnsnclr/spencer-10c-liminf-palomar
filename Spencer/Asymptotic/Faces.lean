module

public import Spencer.Asymptotic.Band
public import Spencer.Asymptotic.Gap25

@[expose] public section

/-!
# Four affine entropy comparisons at explicit breakpoints
-/

noncomputable section
open Real
namespace Spencer.Asymptotic.Faces

def Endpoint (t m b : ℝ) :=
  2*(log 2-m*(1418/1000)-b) ≤ 2*B (t^2)+(2*m)*log (1-t^2)/2

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y+1-y/x ≤ log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  linarith

theorem expression {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (m : ℝ) :
    2*B (t^2)+(2*m)*log (1-t^2)/2 =
    (1+t+m)*log (1+t)+(1-t+m)*log (1-t) := by
  have hh : log (1-t^2) = log (1+t)+log (1-t) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1
    ring
  rw [B,Real.sqrt_sq ht,hh]
  ring

theorem first : Endpoint (12/25) (536/1000) (-115/1000) := by
  have h₁ := tangent (by norm_num : (0:ℝ) < 1+12/25) (by norm_num : (0:ℝ) < 3/2)
  have h₂ := tangent (by norm_num : (0:ℝ) < 1-12/25) (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at h₁
  rw [one_div,Real.log_inv] at h₂
  unfold Endpoint
  rw [expression (by norm_num) (by norm_num)]
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

theorem second : Endpoint (9/10) (536/1000) (-115/1000) ∧
    Endpoint (9/10) (245/1000) (56/1000) := by
  have h₁ := tangent (by norm_num : (0:ℝ) < 1+9/10) (by norm_num : (0:ℝ) < 15/8)
  have he : log (15/8) = log 3 + log 5 - 3*log 2 := by
    rw [show (15/8:ℝ) = 3*5/2^3 by norm_num,
      Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [he] at h₁
  have h₂ : log (1-9/10) = -(log 2 + log 5) := by
    rw [show (1:ℝ)-9/10 = (2*5)⁻¹ by norm_num,Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> unfold Endpoint <;> rw [expression (by norm_num) (by norm_num),h₂] <;>
    linarith [Real.log_three_gt_d9,Real.log_five_gt_d9,Real.log_two_lt_d9]

theorem third : Endpoint (19/20) (245/1000) (56/1000) ∧
    Endpoint (19/20) (115/1000) (89/1000) := by
  have h₁ := tangent (by norm_num : (0:ℝ) < 1+19/20) (by norm_num : (0:ℝ) < 2)
  have h₂ : log (1-19/20) = -(2*log 2 + log 5) := by
    rw [show (1:ℝ)-19/20 = (2^2*5)⁻¹ by norm_num,Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  constructor <;> unfold Endpoint <;> rw [expression (by norm_num) (by norm_num),h₂] <;>
    linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_five_lt_d9]

theorem last : Endpoint (79/80) (115/1000) (89/1000) ∧
    Endpoint (79/80) 0 (39/1000) := by
  have h₁ := tangent (by norm_num : (0:ℝ) < 1+79/80) (by norm_num : (0:ℝ) < 2)
  have h₂ : log (1-79/80) = -(4*log 2 + log 5) := by
    rw [show (1:ℝ)-79/80 = (2^4*5)⁻¹ by norm_num,Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  constructor <;> unfold Endpoint <;> rw [expression (by norm_num) (by norm_num),h₂] <;>
    linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_five_lt_d9]

end Spencer.Asymptotic.Faces
