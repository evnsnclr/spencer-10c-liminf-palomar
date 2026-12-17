module

public import Spencer.Asymptotic.HolderSlice
public import Spencer.Asymptotic.Nesting

@[expose] public section

/-!
# Entropy prices from one-variable inequalities

One can check integer moments of arbitrary order by bounding only
the family of hard-slice integrals with the smaller atom equal to
zero. The two translated Gaussian tail costs contribute 1/5.
-/

noncomputable section
open MeasureTheory Real Filter
namespace Spencer.Asymptotic.PairMoment

open Rotation Weak Variational Differential Slice ScaledPrice Nesting
open Chord (blend left right weights)
open Atoms (cost)
open RadialIntegral (area)
open OneSide (Budget)

local notation "v₀" => Tilt.variance

variable {r₀ t u L a b : ℝ} {m : ℕ}

theorem combine (ht : t ≤ r₀) (hu : r₀ < u) (hb : 0 ≤ b)
    (L a : ℝ) (m : ℕ) :
    (left r₀ t u)^m * (2*L*area a t*exp ((m:ℝ)*b*t)+1/10)+
      residual m b r₀ t u*(2*L*area a u*exp ((m:ℝ)*b*u)+1/10) ≤
    2*L*cost a b m r₀ t u + 1/5 := by
  obtain ⟨hl,hr,he⟩ := weights ht hu
  have hl' := pow_le_one₀ hl.le (show left r₀ t u ≤ 1 by linarith) (n := m)
  have hi := (residual_range m hb ht hu).2
  have hk := residual_eq m b r₀ t u
  rw [mul_pow] at hk
  unfold cost
  rw [mul_pow,show exp ((m:ℝ)*b*t) = exp (b*t)^m by rw [mul_assoc,exp_nat_mul]]
  linarith only [hl',hi,congrArg (fun z => 2*L*area a u*z) hk]

variable (D : Design)

def Bound (m : ℕ) (M : ℝ) :=
  ∀ v, r D.L ≤ v → v ≤ 1 → cost ((m:ℝ)*D.a) D.b m (r D.L) 0 v ≤ M

variable {M : ℝ}

theorem moment_bound (hm : 2 ≤ m) (hab : D.a ≤ D.b) (hb : (m:ℝ)*D.b ≤ 8)
    (h : Bound D m M) :
    HolderSlice.Moment (s D.L) (reward D) m (r D.L) (2*D.L*M+1/5) := by
  intro y z hy hz
  let f (x : ℝ) := blend (s D.L) (fun w => exp (reward D w)) (r D.L) y z x
  let p := left (r D.L) (s D.L y) (s D.L z)
  let q := residual m D.b (r D.L) (s D.L y) (s D.L z)
  obtain ⟨hl,hr,_⟩ := weights hy hz
  have hp : 0 ≤ p^m := pow_nonneg hl.le m
  have hq : 0 ≤ q := (residual_range m D.second.1 hy hz).1
  have hf (x : ℝ) : 0 ≤ f x :=
    add_nonneg (mul_nonneg hl.le (exp_pos _).le) (mul_nonneg hr (exp_pos _).le)
  have hc : Continuous (fun x => (f x)^m) := by
    have hd := Slice.continuous D
    unfold f blend
    fun_prop
  have hs := Truncated.section_bound D.radius (mul_le_mul_of_nonneg_left hab
    (Nat.cast_nonneg m : (0:ℝ) ≤ m)) (mul_nonneg (Nat.cast_nonneg _) D.second.1) hb
  have hi (w : ℝ) : Integrable (part D m w) := (hs w).1
  have hj : Integrable (fun x => p^m*part D m y x+q*part D m z x) :=
    ((hi y).const_mul _).add ((hi z).const_mul _)
  have hk := hj.mono_nonneg hc.aestronglyMeasurable
    (Eventually.of_forall fun x => pow_nonneg (hf x) m)
    (Eventually.of_forall (major D (by omega : 0 < m) hy hz))
  refine ⟨hk,(integral_mono hk hj (major D (by omega : 0 < m) hy hz)).trans ?_⟩
  rw [integral_add ((hi y).const_mul _) ((hi z).const_mul _),
    integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hs y).2 hp)
    (mul_le_mul_of_nonneg_left (hs z).2 hq)).trans
  apply (combine hy hz D.second.1 D.L ((m:ℝ)*D.a) m).trans
  have hat := mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) D.first.1
  have he := Atoms.reduce hm hat (r_pos (pos D)) (s_range D.L y).1 hy hz (s_range D.L z).2 h
  exact add_le_add_left (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two (pos D).le)) _

variable {J : Measure Plane} {P Q : Single} {d : ℝ}

theorem lower [IsProbabilityMeasure J] (hb : Budget J P Q d)
    (hP : J.map Prod.fst = P.val) (hQ : J.map Prod.snd = Q.val)
    (he : energy P = 1) (hf : energy Q = 1)
    (ht : ∀ᵐ z ∂J, |z.1| + |z.2| ≤ D.L)
    (hq : (∫ x, s D.L x ∂Q.val) = r D.L)
    (hl : 1 < D.L)
    (hm : 2 ≤ m) (hab : D.a ≤ D.b) (hb' : (m:ℝ)*D.b ≤ 8)
    (ha : 0 < 2*D.L*M+1/5) (h : Bound D m M) :
    (D.a+D.b)*r D.L - 1/5000 + entropy v₀ P / (m:ℝ) -
      log (2*D.L*M+1/5)/(m:ℝ) ≤ d := by
  have h₁ : s D.L 0 < r D.L := by simpa [s] using r_pos (pos D)
  have h₂ : r D.L < s D.L D.L := by
    rw [← s_normalized (pos D) (show |D.L| ≤ D.L by rw [abs_of_pos (pos D)]),
      div_self (pos D).ne',one_pow,r,div_lt_one (by have := pos D; positivity)]
    nlinarith
  have hi := HolderSlice.entropy_bound hb hP (Slice.continuous D)
    (reward_integrable D hP) ha (by omega : 0 < m)
    (moment_bound D hm hab hb' h) h₁ h₂ (s_integrable _ _) hq
  linarith [reward_mean D hP hQ he hf ht]

end Spencer.Asymptotic.PairMoment
