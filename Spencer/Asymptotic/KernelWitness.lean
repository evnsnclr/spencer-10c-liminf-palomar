module

public import Spencer.Asymptotic.DualTilt
public import Spencer.Asymptotic.ContinuousSchur
public import Spencer.Asymptotic.SchurControl
public import Spencer.Asymptotic.Truncated

@[expose] public section

/-!
# A continuous Schur inequality on the triangle

The witness is a polynomial in the clipped radius times the
quadratic exponential tilt. On the central interval a primitive
controls its integral. Two full Gaussian tails cover the complement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
namespace Spencer.Asymptotic.KernelWitness

open Rotation Weak Variational Differential Noise ScaledPrice
open Slice (edge edge_nn edge_le)
open Tilt (scale scale_pos)
open Truncated (clip clip_range edge_scale)
open DualTilt (L tilt reward pos radius spill)
open SchurTaylor (w q primitive)

local notation "v₀" => Tilt.variance

def weight (x : ℝ) := exp (tilt*s L x) * w (clip L x)
def integrand (y x : ℝ) :=
  exp (7*s L x-scale*(spill x y)^2)*w (clip L x)
def core (x : ℝ) := q ((x/L)^2)*w (|x|/L)
def center (y : ℝ) := (Icc (-edge L y) (edge L y)).indicator core
def tail (r x : ℝ) := exp 7 * exp (-scale*(x-r)^2)
def total (y x : ℝ) := center y x + tail (edge L y) x + tail (-edge L y) x

theorem w_cont : Continuous w := by unfold w; fun_prop
theorem w_pos (x : ℝ) : 0 < w (clip L x) := by
  obtain ⟨h₁,h₂⟩ := clip_range radius x
  exact lt_of_lt_of_le (by norm_num) (SchurControl.range h₁ h₂).1

theorem w_le (x : ℝ) : w (clip L x) ≤ 1 :=
  (SchurControl.range (clip_range radius x).1 (clip_range radius x).2).2

theorem weight_cont : Continuous weight := by
  have hw := w_cont
  unfold weight Truncated.clip s
  fun_prop

theorem weight_pos (x : ℝ) : 0 < weight x := mul_pos (exp_pos _) (w_pos x)

theorem core_cont : Continuous core := by
  have hw := w_cont
  unfold core q
  fun_prop

theorem integrand_cont (y : ℝ) : Continuous (integrand y) := by
  have hw := w_cont
  unfold integrand Truncated.clip spill s
  fun_prop

theorem integrand_pos (y x : ℝ) : 0 < integrand y x :=
  mul_pos (exp_pos _) (w_pos x)

theorem factor (y x : ℝ) :
    exp (reward (x,y))*weight x = exp (tilt*s L y) * integrand y x := by
  simp only [weight,reward,integrand,← mul_assoc,← exp_add,tilt]
  ring_nf

open SectionPrice (tiny tiny_pos)
open Spencer.Asymptotic.Normal

theorem tail_eq (r x : ℝ) :
    tail r x = (exp 7 * (peak tiny)⁻¹) * gaussianPDFReal r tiny x := by
  rw [density_formula,mul_assoc,← mul_assoc (peak tiny)⁻¹,
    inv_mul_cancel₀ (peak_pos tiny_pos).ne',one_mul]
  unfold tail scale
  congr 2
  norm_num [tiny]
  ring

theorem tail_integrable (r : ℝ) : Integrable (tail r) := by
  have he : tail r = fun x => exp 7 * (peak tiny)⁻¹ * gaussianPDFReal r tiny x :=
    funext (tail_eq _)
  rw [he]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem tail_integral (r : ℝ) : (∫ x, tail r x) ≤ 1/400 := by
  have hp : (peak tiny)⁻¹ ≤ 1/500000 := by
    rw [peak,inv_inv,Real.sqrt_le_iff]
    norm_num [tiny]
    linarith [Real.pi_lt_four]
  have ht : exp 7 ≤ (11/4)^7 := by
    have he := Real.exp_nat_mul (1 : ℝ) 7
    simp only [Nat.cast_ofNat, mul_one] at he
    rw [he]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 7
  simp_rw [tail_eq]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ tiny_pos.ne',mul_one]
  exact (mul_le_mul ht hp (inv_pos.mpr (peak_pos tiny_pos)).le (by norm_num)).trans (by norm_num)

theorem center_integrable (y : ℝ) : Integrable (center y) :=
  core_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem center_integral (y : ℝ) :
    (∫ x, center y x) = 2*L*primitive (1-clip L y) := by
  have hp := edge_nn L y
  have hs := intervalIntegral.integral_comp_neg (a := 0) (b := edge L y) core
  have he (x : ℝ) : core (-x) = core x := by simp [core,neg_div]
  simp only [he,neg_zero] at hs
  rw [center,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hp),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (core_cont.intervalIntegrable _ _) (core_cont.intervalIntegrable _ _),← hs]
  have hi : (∫ x in (0:ℝ)..edge L y, core x) =
      ∫ x in (0:ℝ)..edge L y, q ((x/L)^2)*w (x/L) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hp] at hx
    simp only [core,abs_of_nonneg hx.1]
  have hed : edge L y / L = 1-clip L y := by
    rw [edge,sub_div,div_self pos.ne']
    rfl
  rw [hi,intervalIntegral.integral_comp_div (fun x => q (x^2)*w x) pos.ne',
    smul_eq_mul,zero_div,hed,SchurTaylor.integral]
  ring

theorem total_integrable (y : ℝ) : Integrable (total y) :=
  ((center_integrable _).add (tail_integrable _)).add (tail_integrable _)

theorem total_integral (y : ℝ) : (∫ x, total y x) ≤ (73/8)*w (clip L y) := by
  have hi : Integrable (fun x => center y x + tail (edge L y) x) :=
    (center_integrable _).add (tail_integrable _)
  unfold total
  rw [integral_add hi (tail_integrable _),integral_add (center_integrable _) (tail_integrable _),
    center_integral]
  have h := SchurControl.bound (clip_range radius y).1 (clip_range radius y).2
  unfold L at h ⊢
  linarith [tail_integral (edge (9/5) y),tail_integral (-edge (9/5) y)]

theorem inside {x y : ℝ} (hx : |x| ≤ edge L y) :
    integrand y x ≤ center y x := by
  have h := hx.trans (edge_le pos y)
  have hq := SchurTaylor.q_upper (sq_nonneg (x/L)) (by
    rw [s_normalized pos h]
    exact (s_range L x).2)
  have hc : |x|/L = clip L x := by rw [Truncated.clip,min_eq_left h]
  rw [integrand,center,indicator_of_mem
    (show x ∈ Icc (-edge L y) (edge L y) from abs_le.mp hx),core,hc,← s_normalized pos h]
  exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr
    (sub_le_self _ (mul_nonneg scale_pos.le (sq_nonneg _)))).trans hq) (w_pos x).le

theorem major (y x : ℝ) : integrand y x ≤ total y x := by
  have h₁ : 0 < tail (edge L y) x := mul_pos (exp_pos _) (exp_pos _)
  have h₂ : 0 < tail (-edge L y) x := mul_pos (exp_pos _) (exp_pos _)
  unfold total
  by_cases hx : |x| ≤ edge L y
  · exact (inside hx).trans ((le_add_of_nonneg_right h₁.le).trans (le_add_of_nonneg_right h₂.le))
  have hx' : x ∉ Icc (-edge L y) (edge L y) := fun h => hx (abs_le.mpr h)
  rw [center,indicator_of_notMem hx',zero_add]
  have hs : |x|-edge L y ≤ spill x y := by
    apply le_trans _ (le_max_left _ _)
    unfold edge
    linarith [min_le_left |y| L]
  have ht := pow_le_pow_left₀ (by linarith) hs 2
  have hb : 7*s L x-scale*spill x y^2 ≤ 7-scale*(|x|-edge L y)^2 := by
    linarith [(s_range L x).2,mul_le_mul_of_nonneg_left ht scale_pos.le]
  apply (mul_le_of_le_one_right (exp_pos _).le (w_le x)).trans
  apply (exp_le_exp.mpr hb).trans
  rw [sub_eq_add_neg,Real.exp_add,← neg_mul]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right h₂.le
  · rw [abs_of_nonpos hp,show (-x-edge L y)^2 = (x- -edge L y)^2 by ring]
    exact le_add_of_nonneg_left h₁.le

theorem estimate (y : ℝ) :
    Integrable (fun x => exp (reward (x,y))*weight x) ∧
      (∫ x, exp (reward (x,y))*weight x) ≤ (73/8)*weight y := by
  have hi := (total_integrable y).mono_nonneg (integrand_cont y).aestronglyMeasurable
    (Eventually.of_forall fun x => (integrand_pos y x).le) (Eventually.of_forall (major y))
  simp_rw [factor]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,weight,mul_left_comm (73/8)]
  exact mul_le_mul_of_nonneg_left ((integral_mono hi (total_integrable y)
    (major y)).trans (total_integral y)) (exp_pos _).le

theorem schur : ContinuousSchur.Bound reward weight (73/8) :=
  ⟨DualTilt.continuous,DualTilt.symmetric,weight_cont,weight_pos,by norm_num,
    fun y => (estimate y).1,fun y => (estimate y).2⟩

theorem lower {ν : Pair} {d : ℝ} (hd : Supports ν d)
    (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L) :
    tilt*r L*(1+1)-1/2500 +
      (entropy v₀ (first ν)+entropy v₀ (second ν))/2-log (73/8) ≤ d := by
  linarith [ContinuousSchur.entropy_bound hd schur (DualTilt.joint_integrable ν),
    DualTilt.lower ν h₁ h₂ ht]

end Spencer.Asymptotic.KernelWitness
