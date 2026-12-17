module

public import Spencer.Global.TotalLog
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Exact one-variable certificate for total weight

The coefficients are those of Gu's final rounding inequality, with the binomial
factors absorbed. Completing one square allows a zero coordinate budget and avoids
all divisions by this budget.
-/
noncomputable section
open Set
namespace Spencer.Global.Round.Total

def d (x : ℝ) := 1+x*z x
def diag (x : ℝ) := (1+x)*(0.355 - 0.032*x^2)
def budget (x : ℝ) := (1-x^2)*(0.355 - 0.032*x^2)
def mean (x : ℝ) := z x * d x
def variance (x : ℝ) := 4*x^2*p x*q x
def gainMean (x : ℝ) := q x * gain x true + p x * gain x false
def entropyDen (x : ℝ) := jp x * (jm x)^3
def entropyNum (x : ℝ) :=
  q x * (0.001*jp x - 2*hp x) * (jm x)^3 -
  z x * jp x * (hm x * (jm x)^2 + (hm x)^3/3)
def residual (x : ℝ) :=
  (1.083*(diag x)^2 - 0.262*(3/2)^2*(d x)^2 -
   0.524*(3/2)*x^2*z x*q x*diag x + 0.234*(3/2)*d x*diag x) * entropyDen x -
   (3/2)*entropyNum x*diag x

set_option maxHeartbeats 2000000 in
/-- Degree 13 after clearing denominators, in the homogeneous Bernstein basis. -/
theorem residual_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ residual x := by
  have h : 250000000000000000 * residual x =
        14112003555673000 * x^0 * (1-x)^13 +
        226559308068896300 * x^1 * (1-x)^12 +
        1583575287156955250 * x^2 * (1-x)^11 +
        6760910566356685885 * x^3 * (1-x)^10 +
        20262376844948456215 * x^4 * (1-x)^9 +
        45328096412406498213 * x^5 * (1-x)^8 +
        77343338557680304807 * x^6 * (1-x)^7 +
        100811753460108674207 * x^7 * (1-x)^6 +
        99308421113149183945 * x^8 * (1-x)^5 +
        72229905012547029595 * x^9 * (1-x)^4 +
        37223193300913031643 * x^10 * (1-x)^3 +
        12669985962322980552 * x^11 * (1-x)^2 +
        2503114414778213892 * x^12 * (1-x)^1 +
        210894469371054000 * x^13 * (1-x)^0 := by
    unfold residual entropyNum entropyDen diag d hm hp jp jm q p B k V z
    ring
  have h0 := hx.1
  have h1 : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 250000000000000000)
  rw [h]
  positivity

lemma entropy_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < entropyDen x :=
  mul_pos (by linarith [jp_lower hx]) (pow_pos (jm_pos hx) 3)

lemma gain_identity {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    gainMean x * entropyDen x = -z x * entropyNum x := by
  have hu : 0 < jp x := by linarith [jp_lower hx]
  have hv := jm_pos hx
  simp only [gainMean, gain, if_true, Bool.false_eq_true, if_false, entropyDen, entropyNum]
  unfold p
  field_simp
  ring

lemma diag_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < diag x := by
  unfold diag
  exact mul_pos (by linarith [hx.1]) (by nlinarith [hx.1, hx.2])

lemma budget_identity (x : ℝ) : budget x = z x * diag x := by
  unfold budget z diag
  ring

/-- A square completion gives the coordinate inequality, even at x = 1. -/
theorem coordinate {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (S : ℝ) :
    0.262*(2*S*mean x - S^2*budget x/(3/2) + variance x)
      - 0.234*mean x - gainMean x ≤ 1.083*budget x/(3/2) := by
  have hE := entropy_pos hx
  have hdiag := diag_pos hx
  have hz := (z_range hx).1
  have h :
      (1.083*budget x/(3/2) - (0.262*(2*S*mean x - S^2*budget x/(3/2) +
        variance x) - 0.234*mean x - gainMean x)) * ((3/2)*diag x*entropyDen x) =
      z x * (residual x + 0.262*(S*diag x - (3/2)*d x)^2*entropyDen x) := by
    rw [budget_identity]
    unfold mean variance p residual
    linear_combination (3/2)*diag x * gain_identity hx
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (3/2)*diag x*entropyDen x)
  rw [h]
  have hres := residual_nonneg hx
  positivity

end Spencer.Global.Round.Total
