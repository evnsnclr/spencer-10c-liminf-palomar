module

public import Spencer.Global.Profile
public import Spencer.Global.Jet
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# A polynomial coordinate budget for the global bound

Gu's profile (optimizationproblems PR 843, §1) motivates the polynomial.
Its needed differential inequality is checked on the whole closed interval
by a degree-15 Bernstein identity. None of the approximations used to locate
the coefficients enters the proof.
-/

noncomputable section
namespace Spencer.Global

namespace Coord

def p (y : ℝ) :=
  (3550000 - 305796*y + 78355*y^2 - 28694*y^3 + 12249*y^4 -
    5147*y^5 + 1674*y^6 - 282*y^7) / 10000000

def q (y : ℝ) :=
  (7711592 - 4609812*y + 3211470*y^2 - 2292808*y^3 + 1565640*y^4 -
    900372*y^5 + 355992*y^6 - 67680*y^7) / 10000000

def rho (x : ℝ) :=
  (3550000 - 3855796*x^2 + 384151*x^4 - 107049*x^6 + 40943*x^8 -
    17396*x^10 + 6821*x^12 - 1956*x^14 + 282*x^16) / 10000000

def slope (x : ℝ) :=
  (-7711592*x + 1536604*x^3 - 642294*x^5 + 327544*x^7 -
    173960*x^9 + 81852*x^11 - 27384*x^13 + 4512*x^15) / 10000000

lemma factor (x : ℝ) : rho x = (1-x^2) * p (x^2) := by unfold rho p; ring

lemma lower (y : ℝ) (hy : 0 ≤ y) (hz : y ≤ 1) : 0.355 - 0.032*y ≤ p y := by
  have hw : 0 ≤ 1-y := sub_nonneg.mpr hz
  have he : 10000000 * (p y - (0.355 - 0.032*y)) =
      14204*y*(1-y)^6 + 163579*y^2*(1-y)^5 + 576141*y^3*(1-y)^4 +
      965103*y^4*(1-y)^3 + 856046*y^5*(1-y)^2 + 390350*y^6*(1-y) + 72359*y^7 := by
    unfold p
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 10000000)
  rw [he]
  positivity

lemma upper (y : ℝ) (hy : 0 ≤ y) (hz : y ≤ 1) : p y ≤ 0.355 := by
  have hw : 0 ≤ 1-y := sub_nonneg.mpr hz
  have he : 10000000 * (0.355 - p y) =
      305796*y*(1-y)^6 + 1756421*y^2*(1-y)^5 + 4223859*y^3*(1-y)^4 +
      5434897*y^4*(1-y)^3 + 3943954*y^5*(1-y)^2 + 1529650*y^6*(1-y) + 247641*y^7 := by
    unfold p
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 10000000)
  rw [he]
  positivity

set_option maxHeartbeats 2000000 in
/-- All Bernstein coefficients of the scaled curvature gap are positive. -/
lemma curvature (y : ℝ) (hy : 0 ≤ y) (hz : y ≤ 1) :
    2 * Round.gamma ≤ q y * (1 - (1-y)*p y) := by
  have hw : 0 ≤ 1-y := sub_nonneg.mpr hz
  have he : 100000000000000 * (q y * (1 - (1-y)*p y) - 2 * Round.gamma) =
      168400000 * (1-y)^15 +
      3564187232 * y * (1-y)^14 +
      9287672504 * y^2 * (1-y)^13 +
      63564386180 * y^3 * (1-y)^12 +
      320709528114 * y^4 * (1-y)^11 +
      703632012912 * y^5 * (1-y)^10 +
      746768434416 * y^6 * (1-y)^9 +
      489654665198 * y^7 * (1-y)^8 +
      558071909474 * y^8 * (1-y)^7 +
      824970014910 * y^9 * (1-y)^6 +
      671617825194 * y^10 * (1-y)^5 +
      261716994774 * y^11 * (1-y)^4 +
      51279919620 * y^12 * (1-y)^3 +
      17534195978 * y^13 * (1-y)^2 +
      7333682102 * y^14 * (1-y) +
      620000000 * y^15 := by
    unfold p q Round.gamma
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 100000000000000)
  rw [he]
  positivity

lemma monomial (x u : ℝ) (n : ℕ) :
    Jet (fun t => (x+t*u)^n) (n * x^(n-1) * u)
      (n * ((n-1:ℕ):ℝ) * x^(n-2) * u^2) := by
  have h := (Jet.affine x u).comp (Filter.Eventually.of_forall (hasDerivAt_pow n))
    ((hasDerivAt_pow (n-1) (x + 0*u)).const_mul (n:ℝ))
  simpa [Nat.sub_sub, mul_assoc] using h

set_option maxHeartbeats 800000 in
lemma jet (x u : ℝ) : Jet (fun t => rho (x+t*u)) (slope x * u) (-q (x^2) * u^2) := by
  have h1 := (Jet.const 3550000).sub ((monomial x u 2).const_mul 3855796)
  have h2 := h1.add ((monomial x u 4).const_mul 384151)
  have h3 := h2.sub ((monomial x u 6).const_mul 107049)
  have h4 := h3.add ((monomial x u 8).const_mul 40943)
  have h5 := h4.sub ((monomial x u 10).const_mul 17396)
  have h6 := h5.add ((monomial x u 12).const_mul 6821)
  have h7 := h6.sub ((monomial x u 14).const_mul 1956)
  have h8 := h7.add ((monomial x u 16).const_mul 282)
  refine (h8.div_const 10000000).congr ?_ ?_
  · unfold slope
    norm_num
    ring
  · unfold q
    norm_num
    ring

lemma sq_le (x : ℝ) (h : |x| ≤ 1) : x^2 ≤ 1 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg x) h 2).trans (by norm_num)

end Coord

open Coord

/-- A concrete polynomial profile, including its first and second variations. -/
def polyProfile : Profile where
  ρ := rho
  d := slope
  M := fun x => q (x^2)
  cont := by unfold rho; fun_prop
  zero := by norm_num [rho]
  endpts := by
    intro x hx
    rw [factor, ← sq_abs x, hx]
    norm_num
  bound := by
    intro x hx
    rw [factor]
    have hy := Coord.sq_le x hx
    exact (mul_le_mul_of_nonneg_left (upper _ (sq_nonneg x) hy) (sub_nonneg.mpr hy)).trans
      (by nlinarith [sq_nonneg x])
  lower := by
    intro x hx
    rw [factor]
    have hy := Coord.sq_le x hx
    exact mul_le_mul_of_nonneg_left (lower _ (sq_nonneg x) hy) (sub_nonneg.mpr hy)
  curv := by
    intro x hx
    rw [factor]
    exact curvature _ (sq_nonneg x) (Coord.sq_le x hx.le)
  jet := fun x _ u => jet x u

end Spencer.Global
