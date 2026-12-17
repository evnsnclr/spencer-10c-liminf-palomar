module

public import Spencer.Asymptotic.Envelope81
public import Spencer.Asymptotic.Price81
public import Spencer.Asymptotic.KernelWitness

@[expose] public section

/-!
# Strict signed asymptotic discrepancy beyond nine over five sqrt two

The two-point conditional moments and the positive integral kernel
bound give four information estimates on the triangle.
-/

noncomputable section
open MeasureTheory Real Filter
namespace Spencer.Asymptotic.Gap81
open Rotation Weak Variational Differential Power ScaledPrice
open DualTilt (L pos radius)
local notation "v₀" => Tilt.variance

def threshold : ℝ := √(81/50)

theorem threshold_pos : 0 < threshold := by unfold threshold; positivity

theorem level : √2*threshold = L := by
  unfold threshold
  rw [← Real.sqrt_mul (by norm_num),show (2:ℝ)*(81/50) = L^2 by norm_num [L],
    Real.sqrt_sq pos.le]

theorem child {J : Measure Plane} [IsProbabilityMeasure J]
    {P Q : Single} {d : ℝ} (hb : OneSide.Budget J P Q d)
    (hP : J.map Prod.fst = P.val) (hQ : J.map Prod.snd = Q.val)
    (he : energy P = 1) (hf : energy Q = 1)
    (ht : ∀ᵐ z ∂J, |z.1|+|z.2| ≤ L)
    (hq : (∫ x, s L x ∂Q.val) = r L) :
    entropy v₀ P ≤ 1282/1000 ∧
    entropy v₀ P/2+53/1000 ≤ d ∧ entropy v₀ P/4+199/1000 ≤ d :=
  ⟨TightSupport.cap hP ht,Price81.child hb hP hQ he hf ht hq⟩

theorem face (ν : Pair) (h : Reduction.Face threshold ν) (d : ℝ) (_ : 0 ≤ d)
    (hd : Supports ν d) :
    2*(log 2+1/10000) <
      B (1-power v₀ (first ν))+B (1-power v₀ (second ν))+d := by
  obtain ⟨h₁,h₂,ht⟩ := h
  rw [level] at ht
  have hp := pos
  have hk := Price81.price (ScaledPrice.lower radius ht h₁ h₂ hd)
  have hx := marginal (ν := ν) hp measurable_fst rfl h₁
    (ht.mono fun z hz => by linarith [abs_nonneg z.2])
  have hy := marginal (ν := ν) hp measurable_snd rfl h₂
    (ht.mono fun z hz => by linarith [abs_nonneg z.1])
  have hb : OneSide.Budget (ν.val : Measure Plane) (first ν) (second ν) d := hd
  have hf := child hb rfl rfl h₁ h₂ ht hy
  have := (Measure.isProbabilityMeasure_map_iff (μ := (ν.val : Measure Plane))
    measurable_swap.aemeasurable).mpr inferInstance
  have hs : entropy v₀ (second ν) ≤ 1282/1000 ∧
      entropy v₀ (second ν)/2+53/1000 ≤ d ∧
      entropy v₀ (second ν)/4+199/1000 ≤ d := by
    refine child hb.swap ?_ ?_ h₂ h₁ ?_ hx
    · rw [Measure.map_map measurable_fst measurable_swap]
      rfl
    · rw [Measure.map_map measurable_snd measurable_swap]
      rfl
    · have hm : MeasurableSet {z : Plane | |z.1|+|z.2| ≤ L} :=
        measurableSet_le (continuous_fst.abs.add continuous_snd.abs).measurable measurable_const
      rw [ae_map_iff measurable_swap.aemeasurable hm]
      exact ht.mono fun z hz => by simpa [add_comm] using hz
  have hc := Price81.schur (KernelWitness.lower hd h₁ h₂ ht)
  have he := Envelope81.combine (Envelope81.fits hf.1) (Envelope81.fits hs.1)
    hf.1 hs.1 hk hf.2.1 hs.2.1 hf.2.2 hs.2.2 hc
  linarith only [he]

theorem strict_sign_liminf :
    √(81/50) < liminf Limit.signThreshold atTop :=
  Reduction.transfer_of_face (F := fun μ => B (1-power v₀ μ))
    (Reduction.local_power (contractive Tilt.variance_pos)) threshold_pos.le
      (by norm_num : (0:ℝ) < 1/10000) face

end Spencer.Asymptotic.Gap81
