module

public import Spencer.Asymptotic.Price25

@[expose] public section

/-!
# Convexity of the divided section integral

The change of variables uses t and u for squared radial coordinates.
At fixed u the following log-convex weight will bound the lower atom
of a moment-constrained two-point distribution by its endpoints.
-/

noncomputable section

open Real Set
namespace Spencer.Asymptotic.Radial

def point (t u v : ℝ) := 1-√u + (√u-√t)*v

def exponent (A B : ℝ) (n : ℕ) (t u v : ℝ) :=
  A*(point t u v)^2 + B*t - log (√u+√t) - (n:ℝ)*log (u-t)

def weight (A B : ℝ) (n : ℕ) (t u v : ℝ) :=
  exp (exponent A B n t u v)

variable {A B t r u v w : ℝ} {n : ℕ}

theorem chord_log {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (h : (1-w)*a+w*b ≤ c) :
    (1-w)*log a+w*log b ≤ log c := by
  have hl := sub_nonneg.mpr hw'
  have hp := strictConcaveOn_log_Ioi.concaveOn.2
    (show a ∈ Ioi (0:ℝ) from ha) (show b ∈ Ioi (0:ℝ) from hb)
    hl hw (show 1-w+w = 1 by ring)
  have he : 0 < (1-w)*a+w*b := by
    rcases eq_or_lt_of_le hw with hk|hk
    · simpa [← hk] using ha
    exact add_pos_of_nonneg_of_pos (mul_nonneg hl ha.le) (mul_pos hk hb)
  exact le_trans hp (log_le_log he h)

theorem root_bound (r : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w*√r ≤ √(w*r) := by
  rw [Real.sqrt_mul hw]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.le_sqrt hw hw).mpr (by nlinarith)

theorem point_nn (hu : u ≤ 1) (ht : t ≤ u) (hv : 0 ≤ v) :
    0 ≤ point t u v := by
  have hs : √u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  exact add_nonneg (sub_nonneg.mpr hs)
    (mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt ht)) hv)

theorem point_bound (hr : 0 ≤ r) (hu : u ≤ 1) (h : r ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (point (w*r) u v)^2 ≤ (1-w)*(point 0 u v)^2+w*(point r u v)^2 := by
  have ht := (mul_le_of_le_one_left hr hw').trans h
  have he : point (w*r) u v ≤ (1-w)*point 0 u v+w*point r u v := by
    unfold point
    rw [Real.sqrt_zero]
    linarith [mul_le_mul_of_nonneg_right (root_bound r hw hw') hv]
  apply (pow_le_pow_left₀ (point_nn hu ht hv) he 2).trans
  linarith [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw'))
    (sq_nonneg (point 0 u v-point r u v))]

theorem exponent_bound (hA : 0 ≤ A) (hr : 0 ≤ r) (hu : u ≤ 1) (h : r < u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    exponent A B n (w*r) u v ≤
      (1-w)*exponent A B n 0 u v + w*exponent A B n r u v := by
  have hu' := hr.trans_lt h
  have hm : 0 < u-0 := by simpa using hu'
  have h₁ := chord_log hm (sub_pos.mpr h) hw hw' (show (1-w)*(u-0)+w*(u-r) ≤ u-w*r by
    exact le_of_eq (by ring))
  have h₂ := chord_log
    (show 0 < √u+√(0:ℝ) by positivity) (show 0 < √u+√r by positivity) hw hw'
    (show (1-w)*(√u+√(0:ℝ))+w*(√u+√r) ≤ √u+√(w*r) by
      rw [Real.sqrt_zero]; linarith [root_bound r hw hw'])
  unfold exponent
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left (point_bound hr hu h.le hv hw hw') hA]

theorem weight_bound (hA : 0 ≤ A) (hr : 0 ≤ r) (hu : u ≤ 1) (h : r < u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    weight A B n (w*r) u v ≤ (1-w)*weight A B n 0 u v + w*weight A B n r u v :=
  (exp_le_exp.mpr (exponent_bound hA hr hu h hv hw hw')).trans (Price25.convex hw hw')

theorem weight_eq (ht : 0 ≤ t) (h : t < u) :
    weight A B n t u v =
      exp (A*(point t u v)^2)*exp (B*t)/(√u+√t)/(u-t)^n := by
  have hu := ht.trans_lt h
  rw [weight,exponent,exp_sub,exp_sub,exp_add,exp_log (by positivity),exp_nat_mul,
    exp_log (sub_pos.mpr h)]

theorem continuous (A B : ℝ) (n : ℕ) (t u : ℝ) : Continuous (weight A B n t u) := by
  unfold weight exponent point
  fun_prop

end Spencer.Asymptotic.Radial
