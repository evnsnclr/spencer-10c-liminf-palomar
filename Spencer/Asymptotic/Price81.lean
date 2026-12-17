module

public import Spencer.Asymptotic.PairMoment
public import Spencer.Asymptotic.SquareAtom
public import Spencer.Asymptotic.FourthAtom
public import Spencer.Asymptotic.DualTilt

@[expose] public section

/-!
# Numerical information bounds at radial threshold 9/5
-/

noncomputable section
open MeasureTheory Real Filter
namespace Spencer.Asymptotic.Price81
open Rotation Weak Variational Differential Power ScaledPrice
open DualTilt (L tilt)
local notation "v₀" => Tilt.variance

theorem price {d : ℝ} (hd : log (225/64)*(r L*(1+1))-log (W L) ≤ d) :
    93/1000 ≤ d := by
  have he : log (225/64) = 2*(log 3 + log 5 - 3*log 2) := by
    rw [show (225/64:ℝ) = ((3*5)/(2^3))^2 by norm_num,Real.log_pow,
      Real.log_div (by norm_num) (by norm_num),Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hp := W_pos (DualTilt.radius)
  have hW := Real.log_le_sub_one_of_pos (div_pos hp zero_lt_two)
  rw [Real.log_div hp.ne' (by norm_num)] at hW
  rw [he] at hd
  unfold W Price25.price r L at hd hW
  linarith [Real.log_two_lt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9]

theorem quadratic {d x : ℝ}
    (h : (3/2+5/2)*r L - 1/5000 + x/2 - log (2*L*(26/9)+1/5)/2 ≤ d) :
    x/2+53/1000 ≤ d := by
  have ha : 0 < 2*L*(26/9)+1/5 := by norm_num [L]
  have hi := Real.log_le_sub_one_of_pos (div_pos ha (by norm_num : (0:ℝ) < 10))
  rw [Real.log_div ha.ne' (by norm_num),show (10:ℝ) = 2*5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at hi
  unfold r at h
  unfold L at hi h
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]

theorem fourth {d x : ℝ}
    (h : (11/8+2)*r L - 1/5000 + x/4 - log (2*L*8+1/5)/4 ≤ d) :
    x/4+199/1000 ≤ d := by
  have ha : 0 < 2*L*8+1/5 := by norm_num [L]
  have hi := Real.log_le_sub_one_of_pos (div_pos ha (by norm_num : (0:ℝ) < 30))
  rw [Real.log_div ha.ne' (by norm_num),show (30:ℝ) = 2*3*5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at hi
  unfold r at h
  unfold L at hi h
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

theorem schur {d x y : ℝ}
    (h : tilt*r L*(1+1)-1/2500+(x+y)/2-log (73/8) ≤ d) :
    (x+y)/2-52/1000 ≤ d := by
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (73/8)/9)
  rw [Real.log_div (by norm_num) (by norm_num),show (9:ℝ) = 3^2 by norm_num,
    Real.log_pow] at hi
  norm_num only [Nat.cast_ofNat] at hi
  unfold tilt r L at h
  linarith [Real.log_three_lt_d9]

def sq : Slice.Design :=
  ⟨L,3/2,5/2,DualTilt.radius,by norm_num,by norm_num⟩

def qt : Slice.Design :=
  ⟨L,11/8,2,DualTilt.radius,by norm_num,by norm_num⟩

theorem second_bound : PairMoment.Bound sq 2 (26/9) := by
  intro v hv hv'
  norm_num [sq,L,r] at hv ⊢
  exact SquareAtom.bound hv hv'

theorem fourth_bound : PairMoment.Bound qt 4 8 := by
  intro v hv hv'
  norm_num [qt,L,r] at hv ⊢
  exact FourthAtom.bound hv hv'

theorem child {J : Measure Plane} [IsProbabilityMeasure J]
    {P Q : Single} {d : ℝ} (hb : OneSide.Budget J P Q d)
    (hP : J.map Prod.fst = P.val) (hQ : J.map Prod.snd = Q.val)
    (he : energy P = 1) (hf : energy Q = 1)
    (ht : ∀ᵐ z ∂J, |z.1|+|z.2| ≤ L)
    (hq : (∫ x, s L x ∂Q.val) = r L) :
    entropy v₀ P/2+53/1000 ≤ d ∧ entropy v₀ P/4+199/1000 ≤ d := by
  have h₁ := PairMoment.lower sq hb hP hQ he hf ht hq
    (by norm_num [sq,L]) (by norm_num : 2 ≤ (2:ℕ))
    (by norm_num [sq]) (by norm_num [sq]) (by norm_num [sq,L]) second_bound
  have h₂ := PairMoment.lower qt hb hP hQ he hf ht hq
    (by norm_num [qt,L]) (by norm_num : 2 ≤ (4:ℕ))
    (by norm_num [qt]) (by norm_num [qt]) (by norm_num [qt,L]) fourth_bound
  simp only [sq,qt,Nat.cast_ofNat] at h₁ h₂
  exact ⟨quadratic h₁,fourth h₂⟩

end Spencer.Asymptotic.Price81
