module

public import Spencer.Asymptotic.Atoms
public import Spencer.Asymptotic.Truncated

@[expose] public section

/-!
# Convex power bound on nested softened supports

On the two slices, the taper of the larger atom is no greater
than the taper of the smaller atom. Interpolate the power on
the triangle with vertices (0,0), (1,0), (1,1).
-/

noncomputable section
open MeasureTheory Real
namespace Spencer.Asymptotic.Nesting

open ScaledPrice Slice
open Chord (left right weights blend)
open Atoms (center center_nn convex_power)
open Tilt (scale scale_pos)

variable {a b t u r₀ : ℝ} {m : ℕ}

theorem triangle (hm : 0 < m) {H K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 < H) (h₁ : H ≤ 1)
    (hK : 0 ≤ K) (h₂ : K ≤ H) :
    (a*H+b*K)^m ≤ a^m*H+((a+b)^m-a^m)*K := by
  have hi := convex_power m ha (add_nonneg ha hb)
    (div_nonneg hK hH.le) ((div_le_one hH).mpr h₂)
  have hj := convex_power m (le_refl (0:ℝ))
    (show 0 ≤ (1-K/H)*a+K/H*(a+b) from
      add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hH).mpr h₂)) ha)
        (mul_nonneg (div_nonneg hK hH.le) (add_nonneg ha hb))) hH.le h₁
  rw [mul_zero,zero_add,zero_pow hm.ne',mul_zero,zero_add,
    show H*((1-K/H)*a+K/H*(a+b)) = a*H+b*K by field_simp; ring] at hj
  refine hj.trans ((mul_le_mul_of_nonneg_left hi hH.le).trans ?_)
  exact le_of_eq (by field_simp; ring)

def residual (m : ℕ) (b r₀ t u : ℝ) :=
  ((center b r₀ t u)^m-(left r₀ t u*exp (b*t))^m) / exp ((m:ℝ)*b*u)

theorem residual_eq (m : ℕ) (b r₀ t u : ℝ) :
    residual m b r₀ t u * exp ((m:ℝ)*b*u) =
    (center b r₀ t u)^m-(left r₀ t u*exp (b*t))^m :=
  div_mul_cancel₀ _ (exp_pos _).ne'

theorem residual_range (m : ℕ) (hb : 0 ≤ b) (ht : t ≤ r₀) (hu : r₀ < u) :
    0 ≤ residual m b r₀ t u ∧ residual m b r₀ t u ≤ 1 := by
  obtain ⟨hl,hr,h⟩ := weights ht hu
  have hp := mul_nonneg hl.le (exp_pos (b*t)).le
  have he : center b r₀ t u ≤ exp (b*u) := by
    unfold center
    have hi := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans hu.le) hb)) hl.le
    linarith [congrArg (fun x => x*exp (b*u)) h]
  unfold residual
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp
      (le_add_of_nonneg_right (mul_nonneg hr (exp_pos _).le)) m)) (exp_pos _).le
  rw [div_le_one (exp_pos _),mul_assoc,exp_nat_mul]
  exact (sub_le_self _ (pow_nonneg hp m)).trans (pow_le_pow_left₀ (center_nn _ ht hu) he m)

def taper (L y x : ℝ) := exp (-scale*(excess L x y)^2)

theorem ordered {L y z : ℝ} (h : 1 ≤ L) (hy : s L y ≤ s L z) (x : ℝ) :
    taper L z x ≤ taper L y x := by
  have hl := zero_lt_one.trans_le h
  have he : edge L z ≤ edge L y := by
    rw [← div_le_div_iff_of_pos_right hl,Truncated.edge_scale h,Truncated.edge_scale h]
    exact sub_le_sub_left (Real.sqrt_le_sqrt hy) _
  have hh : excess L x y ≤ excess L x z := max_le_max (sub_le_sub_left he _) le_rfl
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (le_max_right _ _) hh 2) (neg_nonpos.mpr scale_pos.le))

theorem scaled_power {X H K : ℝ} (hm : 0 < m)
    (ht : t ≤ r₀) (hu : r₀ < u) (hH : 0 < H) (h₁ : H ≤ 1)
    (hK : 0 ≤ K) (h₂ : K ≤ H) :
    (left r₀ t u*(exp (X+b*t)*H)+right r₀ t u*(exp (X+b*u)*K))^m ≤
      (left r₀ t u)^m*(exp ((m:ℝ)*X+(m:ℝ)*b*t)*H)+
      residual m b r₀ t u*(exp ((m:ℝ)*X+(m:ℝ)*b*u)*K) := by
  obtain ⟨hl,hr,_⟩ := weights ht hu
  have hi := triangle hm (mul_nonneg hl.le (exp_pos (b*t)).le)
    (mul_nonneg hr (exp_pos (b*u)).le) hH h₁ hK h₂
  have hj := mul_le_mul_of_nonneg_left hi (pow_nonneg (exp_pos X).le m)
  rw [exp_add X,exp_add X,exp_add,exp_add,exp_nat_mul]
  rw [← mul_pow] at hj
  have he := residual_eq m b r₀ t u
  have ht' : exp ((m:ℝ)*b*t) = (exp (b*t))^m := by rw [mul_assoc,exp_nat_mul]
  rw [ht',show left r₀ t u*(exp X*exp (b*t)*H)+right r₀ t u*(exp X*exp (b*u)*K) =
    exp X*(left r₀ t u*exp (b*t)*H+right r₀ t u*exp (b*u)*K) by ring]
  apply hj.trans
  unfold center at he
  rw [mul_pow] at he ⊢
  linarith only [congrArg (fun z => exp X^m*z*K) he]

variable (D : Design)

def part (m : ℕ) (y x : ℝ) :=
  exp (Truncated.exponent ((m:ℝ)*D.a) ((m:ℝ)*D.b) D.L y x)

theorem major (hm : 0 < m) {y z : ℝ}
    (hy : s D.L y ≤ r D.L) (hz : r D.L < s D.L z) (x : ℝ) :
    (blend (s D.L) (fun w => exp (reward D w)) (r D.L) y z x)^m ≤
      (left (r D.L) (s D.L y) (s D.L z))^m * part D m y x +
      residual m D.b (r D.L) (s D.L y) (s D.L z)*part D m z x := by
  have hi := scaled_power (X := D.a*s D.L x) (b := D.b)
    (H := taper D.L y x) (K := taper D.L z x)
    hm hy hz (exp_pos _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr scale_pos.le) (sq_nonneg _))) (exp_pos _).le
    (ordered D.radius (hy.trans hz.le) x)
  simp only [taper,← Real.exp_add,neg_mul,← sub_eq_add_neg,← mul_assoc] at hi
  simpa only [blend,reward,part,Truncated.exponent,← mul_assoc] using hi

end Spencer.Asymptotic.Nesting
