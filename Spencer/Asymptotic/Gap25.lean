module

public import Spencer.Asymptotic.ConditionalBound
public import Spencer.Asymptotic.Secant

@[expose] public section

/-!
# A signed asymptotic lower bound of 5 divided by 3 sqrt 2

The conditional test and the bilinear test control complementary
ranges of entropy power. The elementary endpoint comparison handles
the full continuum without a grid.
-/

noncomputable section

open MeasureTheory Real Filter
namespace Spencer.Asymptotic.Gap25

open Rotation Weak Variational Power Gibbs Differential

local notation "v₀" => Tilt.variance

def threshold : ℝ := √(25/18)

theorem threshold_pos : 0 < threshold := by unfold threshold; positivity

theorem level : √2*threshold = Tilt.radius := by
  unfold threshold Tilt.radius
  rw [← Real.sqrt_mul (by norm_num),show (2:ℝ)*(25/18) = (5/3)^2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem standard :
    1/2 + (log 2 + log 3 + 7/157)/2 ≤ reference := by
  unfold reference Normal.peak
  rw [Real.log_inv,NNReal.coe_one,mul_one,Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 3) Real.pi_pos)
  rw [Real.log_div (by norm_num) Real.pi_pos.ne'] at h
  have hp : 3/π ≤ 150/157 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  linarith

theorem log49 : log (49/50) ≥ -1/49 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (49/50)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem main_rate :
    49/25*(log 2-1/49) - 2/25*log 5 ≤ 2*B ((24/25)^2) := by
  have h : log (49/25) = log 2 + log (49/50) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have k : log (1/25) = -(2*log 5) := by
    rw [one_div,Real.log_inv,show (25:ℝ) = 5^2 by norm_num,Real.log_pow]
    norm_num
  rw [B,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 24/25),
    show (1:ℝ)+24/25 = 49/25 by norm_num,show (1:ℝ)-24/25 = 1/25 by norm_num,h,k]
  linarith [log49]

theorem weak_range {d : ℝ}
    (hd : log (225/64)*(9/25*(1+1))-log Price25.W ≤ d) :
    2*(log 2+1/10000) < 2*B ((24/25)^2)+d := by
  have he : log (225/64) = 2*(log 3 + log 5 - 3*log 2) := by
    rw [show (225/64:ℝ) = ((3*5)/(2^3))^2 by norm_num,Real.log_pow,
      Real.log_div (by norm_num) (by norm_num),Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hW := Real.log_le_sub_one_of_pos (div_pos Price25.W_pos zero_lt_two)
  rw [Real.log_div Price25.W_pos.ne' (by norm_num)] at hW
  rw [he] at hd
  unfold Price25.W at hd hW
  linarith [Real.log_two_lt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9,main_rate]

theorem strong_end :
    2*(log 2+1/10000) < reference + 63/1000 ∧
    2*(log 2+1/10000) <
      2*B ((24/25)^2) + log (1-(24/25)^2)/2 + reference + 63/1000 := by
  have h : log (1-(24/25)^2) = log 2 - 2*log 5 + log (49/50) := by
    rw [show (1:ℝ)-(24/25)^2 = (2/5^2)*(49/50) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [h]
  constructor <;> linarith [standard,main_rate,log49,
    Real.log_two_lt_d9,Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_lt_d9]

theorem combined {d : ℝ} {P : Single}
    (hd : log (225/64)*(9/25*(1+1))-log Price25.W ≤ d)
    (hp : entropy v₀ P + 63/1000 ≤ d) :
    2*(log 2+1/10000) < 2*B (1-power v₀ P)+d := by
  obtain ⟨ha,hb⟩ := normalized Tilt.variance_pos P
  rcases le_total (power v₀ P) (1-(24/25)^2) with h|h
  · have hk := Reduction.mono (x := (24/25)^2) (y := 1-power v₀ P)
      (by norm_num) (by linarith) (by linarith)
    linarith [weak_range hd]
  · have hh := log_power v₀ P
    have hv : 0 ≤ log (1 + (v₀:ℝ)) := Real.log_nonneg (by simp)
    rcases Secant.rate hb (t := 24/25) (by norm_num) (by norm_num) h with he|he
    · linarith [strong_end.1]
    · linarith [strong_end.2]

theorem face (ν : Pair) (h : Reduction.Face threshold ν) (d : ℝ) (_ : 0 ≤ d)
    (hd : Supports ν d) :
    2*(log 2 + 1/10000) <
      B (1-power v₀ (first ν)) + B (1-power v₀ (second ν)) + d := by
  obtain ⟨h₁,h₂,ht⟩ := h
  rw [level] at ht
  have hk := Price25.lower Tilt.radius_sq Tilt.radius_pos ht h₁ h₂ hd
  obtain ⟨ha,hb⟩ := ConditionalBound.both hd h₁ h₂ ht
  linarith [combined hk ha,combined hk hb]

theorem strict_sign_liminf :
    √(25/18) < liminf Limit.signThreshold atTop :=
  Reduction.transfer_of_face (F := fun μ => B (1-power v₀ μ))
    (Reduction.local_power (contractive Tilt.variance_pos)) threshold_pos.le
      (by norm_num : (0:ℝ) < 1/10000) face

end Spencer.Asymptotic.Gap25
