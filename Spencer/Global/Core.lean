module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-! # One-dimensional variations and row barriers for Spencer discrepancy -/
open Filter Set Topology
noncomputable section
namespace Spencer.Global

/-- A local derivative and its derivative at zero. -/
def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧ d 0 = a ∧ HasDerivAt d b 0

/-- Local upper support when the resource varies to second order only. -/
def Supports (F : ℝ → ℝ → ℝ) (v y D W : ℝ) : Prop :=
  ∀ (z : ℝ → ℝ) (a b : ℝ), z 0 = v → Jet z 0 b →
    ∃ (g : ℝ → ℝ) (p : ℝ), g 0 = F v y ∧
      (∀ᶠ t in 𝓝 0, F (z t) (y + t * a) ≤ g t) ∧ Jet g p (D * b + W * a ^ 2)

/-- A row barrier with a price depending on the spectral cutoff. -/
structure Barrier (lo hi : ℝ) where
  ok : ℝ → ℝ → Prop
  F : ℝ → ℝ → ℝ
  closed : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc lo hi ∧ ok p.1 p.2}
  cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
    {p : ℝ × ℝ | p.1 ∈ Icc lo hi ∧ ok p.1 p.2}
  down : ∀ {v w y}, v ∈ Icc lo hi → w ∈ Icc lo hi → w ≤ v → ok v y → ok w y
  D : ℝ → ℝ → ℝ
  W : ℝ → ℝ → ℝ
  fixed : ℝ → ℝ → Prop
  pos : ∀ {v y}, v ∈ Icc lo hi → ok v y → 0 < D v y
  local_ok : ∀ {v y}, v ∈ Icc lo hi → ok v y → ¬ fixed v y →
    ∀ᶠ p in 𝓝 (v,y), p.1 ∈ Icc lo hi → ok p.1 p.2
  support : ∀ {v y}, v ∈ Icc lo hi → ok v y → Supports F v y (D v y) (W v y)
  cap : ∀ {v θ}, v ∈ Icc lo hi → 0 < θ → ∃ κ : ℝ, 0 < κ ∧
    ∀ y, ok v y → ∀ T : ℝ, T ≤ θ → (¬fixed v y → T ≤ max 0 (W v y)) →
      T ≤ 2 * D v y + v * θ + κ * F v y

end Spencer.Global
