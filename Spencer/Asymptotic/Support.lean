module

public import Spencer.Asymptotic.Slice
public import Spencer.Asymptotic.SliceIntegral
public import Spencer.Asymptotic.Codebook
public import Spencer.Asymptotic.Power

@[expose] public section

/-!
# An entropy cap from bounded support

For support in [-L,L] the smoothed law pays a quadratic cost only
outside that interval. Apply the logarithmic tangent inequality.
-/

noncomputable section
open MeasureTheory Real Filter
namespace Spencer.Asymptotic.Support

open Weak Noise Variational Blur Differential Slice Moments
open Tilt (variance_pos)
local notation "v₀" => Tilt.variance

variable {L : ℝ} {P : Single}

def flat (h : 1 ≤ L) : Design := ⟨L,0,0,h,by norm_num,by norm_num⟩

def guard (h : 1 ≤ L) (x : ℝ) := reward (flat h) (x,0)

theorem integral (h : 1 ≤ L) :
    Integrable (fun x => exp (guard h x)) ∧ (∫ x, exp (guard h x)) ≤ 2*L+1/10 := by
  refine SliceIntegral.flat (zero_le_one.trans h)
    ((Slice.continuous (flat h)).comp (continuous_id.prodMk (continuous_const (y := (0:ℝ))))) ?_ ?_
  · intro x _
    simpa only [guard,flat,zero_add] using ceiling (flat h) (x,0)
  · intro x
    have hk := reward_le (flat h) x 0
    have he : edge L 0 = L := by
      unfold edge
      rw [abs_zero,min_eq_left (zero_le_one.trans h),sub_zero]
    change reward (flat h) (x,0) ≤ 10 - _
    change reward (flat h) (x,0) ≤ 0+0 - Tilt.scale * (excess L x 0)^2 at hk
    rw [excess,he] at hk
    linarith

theorem expected (h : 1 ≤ L) (hp : ∀ᵐ x ∂(P.val : Measure ℝ), |x| ≤ L) :
    -1/5000 ≤ ∫ x, guard h x ∂smooth v₀ P := by
  have hi : Integrable (guard h) (smooth v₀ P) :=
    integrable_section (flat h) (smooth_square v₀ P) 0
  rw [smooth,Processing.integrate hi]
  have h' : ∀ᵐ x ∂(P.val : Measure ℝ), -1/5000 ≤ ∫ a, guard h a ∂noise v₀ x := by
    filter_upwards [hp] with x hx
    have ht : |x| + |(0:ℝ)| ≤ (flat h).L := by simpa [flat] using hx
    have he := Slice.kernel (flat h) ht
    simp only [baseline,flat,zero_mul,zero_add,zero_sub] at he
    rw [neg_div]
    exact he
  simpa using integral_mono_ae (integrable_const _) (Processing.integrable_integral hi) h'

theorem bound (h : 1 ≤ L) (hp : ∀ᵐ x ∂(P.val : Measure ℝ), |x| ≤ L) :
    entropy v₀ P ≤ log (2*L+1/10) + 1/5000 := by
  let A := 2*L+1/10
  have ha : 0 < A := by unfold A; linarith
  have hi : Integrable (guard h) (smooth v₀ P) :=
    integrable_section (flat h) (smooth_square v₀ P) 0
  have hj : Integrable (fun x => guard h x - log A) (smooth v₀ P) :=
    hi.sub (integrable_const _)
  obtain ⟨hq,hu⟩ := integral h
  have ht (x : ℝ) : exp (guard h x - log A) ≤ exp (guard h x)/A := by
    rw [exp_sub,exp_log ha]
  have hm : (∫ x, exp (guard h x)/A) ≤ 1 := by
    rw [integral_div,div_le_one ha]
    exact hu
  have he := Codebook.test_bound (Power.law variance_pos P)
    ((smooth_integrable variance_pos P).mp hj) (hq.div_const A) ht hm
  rw [← smooth_integral variance_pos P (fun x => guard h x - log A),
    integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  unfold A at he
  linarith [expected h hp]

theorem from_map (h : 1 ≤ L) {J : Measure Plane} (he : J.map Prod.fst = P.val)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ L) :
    entropy v₀ P ≤ log (2*L+1/10) + 1/5000 := by
  apply bound h
  have hm : MeasurableSet {x : ℝ | |x| ≤ L} :=
    measurableSet_le continuous_id.abs.measurable measurable_const
  rw [← he,ae_map_iff measurable_fst.aemeasurable hm]
  exact ht.mono fun z hz => by linarith [abs_nonneg z.2]

end Spencer.Asymptotic.Support
