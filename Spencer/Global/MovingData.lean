module

public import Spencer.Global.Core

@[expose] public section

/-! # Interface for the moving polynomial row barrier -/
open Set
noncomputable section
namespace Spencer.Global

/-- Pointwise bounds required from the two polynomials of the moving barrier.
    All functions use v (resource) and z (squared row fraction). -/
structure MovingBounds (lo hi δ : ℝ) (L Lp : ℝ → ℝ)
    (h hv hz hzz : ℝ → ℝ → ℝ) : Prop where
  end_pos : 0 < L hi
  Lp_neg : ∀ v ∈ Icc lo hi, Lp v < 0
  h_zero : ∀ v ∈ Icc lo hi, h v 0 = 0
  h_one : ∀ v ∈ Icc lo hi, h v 1 = 1
  hz_pos : ∀ v ∈ Icc lo hi, ∀ z ∈ Icc (0 : ℝ) 1, 0 < hz v z
  curvature : ∀ v ∈ Icc lo hi, ∀ z ∈ Icc (0 : ℝ) 1, 0 < hz v z + 2*z*hzz v z
  residual : ∀ v ∈ Icc lo hi, ∀ z ∈ Icc (0 : ℝ) 1,
    0 < v*L v*hv v z - v*z*Lp v*hz v z - L v*h v z -
        (hz v 0 + δ)*(h v z - v) - v*(1 - h v z)*(hz v z + 2*z*hzz v z)

/-- The chain rule along a curve whose first coordinate is stationary at zero. -/
def SurfaceJet (h hv hz hzz : ℝ → ℝ → ℝ) : Prop :=
  ∀ (u w : ℝ → ℝ) (a b c : ℝ), Jet u 0 b → Jet w a c →
    Jet (fun t => h (u t) (w t)) (hz (u 0) (w 0) * a)
      (hv (u 0) (w 0) * b + hz (u 0) (w 0) * c + hzz (u 0) (w 0) * a^2)

/-- The elementary regularity used by the moving barrier. -/
structure MovingSmooth (L Lp : ℝ → ℝ) (h hv hz hzz : ℝ → ℝ → ℝ) : Prop where
  L_deriv : ∀ v, HasDerivAt L (Lp v) v
  Lp_diff : Differentiable ℝ Lp
  h_cont : Continuous (fun p : ℝ × ℝ => h p.1 p.2)
  h_deriv : ∀ v z, HasDerivAt (h v) (hz v z) z
  hz_diff : Differentiable ℝ (fun v => hz v 0)
  h_jet : SurfaceJet h hv hz hzz

end Spencer.Global
