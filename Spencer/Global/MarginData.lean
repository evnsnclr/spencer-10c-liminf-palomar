module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Data for Gu's one-sided margin function

The constants and the polynomial inequalities below follow the
margin certificate in Alex Gu's proof (optimizationproblems PR 843).
Only inequalities on the compact interval are inputs. The exponential
extension and the barrier inequalities are proved in downstream modules.
-/

noncomputable section
namespace Spencer.Global

namespace Margin

def a : ℝ := 1.38437
def b : ℝ := 5.5
def Q (t : ℝ) : ℝ := 0.525 * t ^ 2 - t / 3 - 0.39

end Margin

open Set Margin

structure MarginData where
  p : ℝ → ℝ
  p' : ℝ → ℝ
  p'' : ℝ → ℝ
  dp : ∀ t, HasDerivAt p (p' t) t
  ddp : ∀ t, HasDerivAt p' (p'' t) t
  start : 1 < p a
  mid : 1 / 2 < p 1.8
  join : (1 / b - b) * p b < p' b
  decreasing : ∀ t ∈ Icc a b, p' t < 0
  psi_pos : ∀ t ∈ Icc a b, 0 < -t * p' t - 2 * p t
  residual : ∀ t ∈ Icc a b, (1 - p t) * p'' t ≤ -t * p' t - 2 * p t
  majorizes : ∀ t ∈ Icc (1.8 : ℝ) b, Real.exp (-Q t) ≤ p t

end Spencer.Global
