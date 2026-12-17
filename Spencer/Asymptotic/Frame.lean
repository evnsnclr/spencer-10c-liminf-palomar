module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Scalar Jacobian inequalities for the unscaled geometric integral

The parameter t lies in (0,1]. The endpoint t=1 removes the third
weight. The same proof handles the endpoint without a zero logarithm.
-/

noncomputable section
open Real
namespace Spencer.Asymptotic.Frame

def a (t : ℝ) := (1+t^2)/2
def b (t : ℝ) := 1-t^2
def c (t : ℝ) := √(a t) / √2
def correction (t : ℝ) := a t * log (a t) - t^2 * log t
def value (t P N Q : ℝ) := a t * (P + N) + b t * Q + correction t

def xOut (t P N : ℝ) := c t * (P + N)
def yOut (t P N Q : ℝ) := c t * t * (P - N) + b t * Q

def jac (t U V W : ℝ) :=
  a t * t * U * V + √(a t) * b t / 2 * (U + V) * W

theorem a_pos (t : ℝ) : 0 < a t := by unfold a; positivity

theorem b_nonneg {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ b t := by
  unfold b
  nlinarith

theorem c_pos (t : ℝ) : 0 < c t :=
  div_pos (sqrt_pos.mpr (a_pos _)) (by positivity)

theorem c_sq (t : ℝ) : c t ^ 2 = a t / 2 := by
  unfold c
  rw [div_pow,sq_sqrt (a_pos t).le,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem norm_identity (t P N Q : ℝ) :
    a t * (P^2+N^2) + b t * Q^2 - xOut t P N ^ 2 - yOut t P N Q ^ 2 =
      b t * (c t*(P-N)-t*Q)^2 := by
  unfold xOut yOut b
  linear_combination -(2*P^2+2*N^2) * c_sq t

theorem jac_formula (t U V W : ℝ) :
    (c t * (U+V)/√2) * (c t*t*(U+V)/√2 + b t*W)
      - (c t*(U-V)/√2) * (c t*t*(U-V)/√2) = jac t U V W := by
  have hc (z : ℝ) : c t * z / √2 = √(a t) * z / 2 := by
    unfold c
    rw [div_mul_eq_mul_div, div_div, ← sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_assoc (c t) t, mul_assoc (c t) t, hc,hc,hc,hc]
  unfold jac
  linear_combination (t*U*V) * sq_sqrt (a_pos t).le

theorem jac_pos {t U V W : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) : 0 < jac t U V W := by
  have ha := a_pos t
  have hb := b_nonneg ht ht'
  unfold jac
  positivity

theorem log_tangent {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    d * (log x - log d) ≤ x - d := by
  rw [← log_div hx.ne' hd.ne']
  have h := log_le_sub_one_of_pos (div_pos hx hd)
  have k := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_sub,mul_div_cancel₀ _ hd.ne',mul_one] at k
  exact k

theorem weighted {u v A D E Z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+2*v = 1)
    (ha : 0 < A) (hd : 0 < D) (he : 0 < E) (hz : 0 < Z)
    (hm : u*A+v*D+v*E = Z) :
    u * log A + v * log D + v * log E ≤ log Z := by
  have a₀ := mul_le_mul_of_nonneg_left (log_tangent ha hz) hu
  have d₀ := mul_le_mul_of_nonneg_left (log_tangent hd hz) hv
  have e₀ := mul_le_mul_of_nonneg_left (log_tangent he hz) hv
  apply (mul_le_mul_iff_right₀ hz).mp
  linear_combination a₀ + d₀ + e₀ + hm + (Z * (log Z - 1)) * hs

theorem log_jac {t U V W : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) :
    value t (log U) (log V) (log W) ≤ log (jac t U V W) := by
  have ha := a_pos t
  have hs := sqrt_pos.mpr ha
  have hb := b_nonneg ht ht'
  have h := weighted (u := t^2) (v := b t/2) (sq_nonneg _) (by positivity)
    (by unfold b; ring)
    (by positivity : 0 < a t / t * U * V)
    (by positivity : 0 < √(a t) * U * W)
    (by positivity : 0 < √(a t) * V * W)
    (jac_pos ht ht' hu hv hw)
    (by unfold jac; field_simp; ring)
  refine le_trans (le_of_eq ?_) h
  rw [log_mul (by positivity) hv.ne',log_mul (by positivity) hu.ne',log_div ha.ne' ht.ne',
    log_mul (by positivity) hw.ne',log_mul hs.ne' hu.ne',
    log_mul (by positivity) hw.ne',log_mul hs.ne' hv.ne',Real.log_sqrt ha.le]
  unfold value correction a b
  ring

theorem log_bound {t U V W : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (P N Q K : ℝ) :
    value t (K-P^2/2+log U) (K-N^2/2+log V) (K-Q^2/2+log W) ≤
      log (jac t U V W) + (K-xOut t P N ^ 2/2) + (K-yOut t P N Q ^ 2/2) := by
  have h := log_jac ht ht' hu hv hw
  have hg := (norm_identity t P N Q).symm ▸
    (mul_nonneg (b_nonneg ht ht') (sq_nonneg (c t*(P-N)-t*Q)))
  have hw' : 2 * a t + b t = 2 := by unfold a b; ring
  unfold value at h ⊢
  linear_combination h + K * hw' + hg / 2

end Spencer.Asymptotic.Frame
