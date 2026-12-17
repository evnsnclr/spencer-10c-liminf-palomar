module

public import Spencer.Global.Core
public import Spencer.Global.Rounding

@[expose] public section

/-! # Coordinate budgets for the variational argument -/
noncomputable section
namespace Spencer.Global

/-- The profile need only satisfy a curvature inequality. We write M
for the negative of its second derivative. -/
structure Profile where
  ρ : ℝ → ℝ
  d : ℝ → ℝ
  M : ℝ → ℝ
  cont : Continuous ρ
  zero : ρ 0 = 0.355
  endpts : ∀ x : ℝ, |x| = 1 → ρ x = 0
  bound : ∀ x : ℝ, |x| ≤ 1 → ρ x ≤ 0.355
  lower : ∀ x : ℝ, |x| ≤ 1 → (1 - x^2) * (0.355 - 0.032 * x^2) ≤ ρ x
  curv : ∀ x : ℝ, |x| < 1 → 2 * Round.gamma ≤ M x * (1 - ρ x)
  jet : ∀ x : ℝ, |x| < 1 → ∀ u : ℝ, Jet (fun t => ρ (x + t * u)) (d x * u) (-M x * u^2)

end Spencer.Global
