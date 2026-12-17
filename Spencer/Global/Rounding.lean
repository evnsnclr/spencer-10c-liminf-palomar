module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The common vertex weights
These definitions follow Alex Gu, optimizationproblems PR 843 §§6–8.
-/
noncomputable section
namespace Spencer.Global.Round

def gamma : ℝ := 0.248698
def alpha : ℝ := Real.sqrt (2 * gamma)
def lam : ℝ := 0.2611329
def mu : ℝ := alpha / 3
def f (u : ℝ) := lam * u ^ 2 - mu * u - 0.39
def k (x : ℝ) := 0.04 - 0.036 * x
def V (x : ℝ) := 0.96 + 0.75 * x
def B (x : ℝ) := 1 - (1 - x) * k x
def wt (x : ℝ) (b : Bool) := if b then B x else (1 - x) * V x
def sign (b : Bool) : ℝ := if b then 1 else -1
variable {n : ℕ}
def dist (x : Fin n → ℝ) (ε : Fin n → Bool) := ∑ j, |sign (ε j) - x j|
def mass (x : Fin n → ℝ) (ε : Fin n → Bool) :=
  Real.exp (-f (dist x ε)) * ∏ j, wt (x j) (ε j)

end Spencer.Global.Round
