module

public import Spencer.Asymptotic.Support
public import Spencer.Asymptotic.DualTilt
public import Spencer.Asymptotic.Gap25

@[expose] public section

/-!
# A slightly sharper support bound and its entropy-power consequence
-/

noncomputable section
open MeasureTheory Real Filter
namespace Spencer.Asymptotic.TightSupport

open Weak Variational Differential Noise Blur Power Gibbs
open DualTilt (L pos radius)
open Support (guard flat)
open Tilt (variance_pos)
local notation "v₀" => Tilt.variance

theorem mass :
    Integrable (fun x => exp (guard radius x)) ∧
      (∫ x, exp (guard radius x)) ≤ 2*L+1/1000 := by
  let g (x : ℝ) := guard radius x + log 100
  have hg : Continuous g :=
    ((Slice.continuous (flat radius)).comp
      (continuous_id.prodMk (continuous_const (y := (0:ℝ))))).add continuous_const
  have h₁ (x : ℝ) (_ : |x| ≤ L) : exp (g x) ≤ 100 := by
    have h : guard radius x ≤ 0 := by
      simpa only [Support.guard,flat,zero_add] using Slice.ceiling (flat radius) (x,0)
    exact (exp_le_exp.mpr (show g x ≤ log 100 by unfold g; linarith)).trans_eq
      (exp_log (by norm_num))
  have hl : log 100 ≤ 10 := by
    rw [show (100:ℝ) = (2*5)^2 by norm_num,Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have h₂ : SliceIntegral.Penalty L g := by
    intro x
    have he : Slice.edge L 0 = L := by
      rw [Slice.edge,abs_zero,min_eq_left pos.le,sub_zero]
    simp only [g,Support.guard,flat,Slice.reward,Slice.excess,he]
    linarith
  have hk := (SliceIntegral.bound pos.le (f := fun _ => 100) continuous_const
    (fun _ => rfl) hg h₁ h₂).2
  simp only [g,exp_add,exp_log (by norm_num : (0:ℝ) < 100)] at hk
  rw [integral_mul_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hk
  exact ⟨(Support.integral radius).1,by linarith⟩

theorem bound {P : Single} (hp : ∀ᵐ x ∂(P.val : Measure ℝ), |x| ≤ L) :
    entropy v₀ P ≤ log (2*L+1/1000) + 1/5000 := by
  let A := 2*L+1/1000
  have ha : 0 < A := by unfold A; linarith [pos]
  have hi : Integrable (guard radius) (smooth v₀ P) :=
    Slice.integrable_section (flat radius) (Moments.smooth_square v₀ P) 0
  have hj : Integrable (fun x => guard radius x - log A) (smooth v₀ P) :=
    hi.sub (integrable_const _)
  obtain ⟨hq,hu⟩ := mass
  have ht (x : ℝ) : exp (guard radius x - log A) ≤ exp (guard radius x)/A := by
    rw [exp_sub,exp_log ha]
  have hm : (∫ x, exp (guard radius x)/A) ≤ 1 := by
    rw [integral_div,div_le_one ha]
    exact hu
  have he := Codebook.test_bound (Power.law Tilt.variance_pos P)
    ((smooth_integrable Tilt.variance_pos P).mp hj) (hq.div_const A) ht hm
  rw [← smooth_integral Tilt.variance_pos P (fun x => guard radius x - log A),
    integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  unfold A at he
  linarith [Support.expected radius hp]

theorem from_map {P : Single} {J : Measure Plane} (he : J.map Prod.fst = P.val)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ L) :
    entropy v₀ P ≤ log (2*L+1/1000) + 1/5000 := by
  apply bound
  have hm : MeasurableSet {x : ℝ | |x| ≤ L} :=
    measurableSet_le continuous_id.abs.measurable measurable_const
  rw [← he,ae_map_iff measurable_fst.aemeasurable hm]
  exact ht.mono fun z hz => by linarith [abs_nonneg z.2]

theorem cap {P : Single} {J : Measure Plane} (he : J.map Prod.fst = P.val)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ L) :
    entropy v₀ P ≤ 1282/1000 := by
  have hp := from_map he ht
  have hL : 0 < 2*L+1/1000 := by norm_num [L]
  have h := Real.log_le_sub_one_of_pos (div_pos hL (by norm_num : (0:ℝ) < 18/5))
  rw [Real.log_div hL.ne' (by norm_num),show (18:ℝ)/5 = 2*3^2/5 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold L at h hp
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_gt_d9]

theorem base : 1418/1000 ≤ reference := by
  linarith [Gap25.standard,Real.log_two_gt_d9,Real.log_three_gt_d9]

theorem basic {P : Single} :
    1418/1000+log (power v₀ P)/2 ≤ entropy v₀ P := by
  have hv : 0 ≤ log (1+(v₀:ℝ)) := Real.log_nonneg (by simp)
  linarith [base,log_power v₀ P]

theorem range {P : Single} (h : entropy v₀ P ≤ 1282/1000) :
    power v₀ P ≤ 1-(12/25)^2 := by
  have hu := Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (3/2^2)/(1-(12/25)^2))
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
    Real.log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  rw [← Real.log_le_log_iff (power_pos _ _) (by norm_num)]
  linarith [basic (P := P),Real.log_three_gt_d9,Real.log_two_lt_d9]

end Spencer.Asymptotic.TightSupport
