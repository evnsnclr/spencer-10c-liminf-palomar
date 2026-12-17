module

public import Spencer.Asymptotic.Entropy
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# An endpoint bound on a binary rate

Write x = sqrt(1-a), with a a normalized entropy power. To combine
the two tests d ≥ d₀ and d ≥ h(a) - M, the only interior expression
needed is 2 B(x²) + log(1-x²)/2. Its minimum on an interval [0,t]
occurs at an endpoint.
-/

noncomputable section

open Real Set
namespace Spencer.Asymptotic.Secant

def value (x : ℝ) :=
  (1+x)*log (1+x)+(1-x)*log (1-x)+log (1-x^2)/2

def slope (x : ℝ) := log (1+x) - log (1-x) - x/(1-x^2)

theorem as_rate {x : ℝ} (hx : 0 ≤ x) :
    value x = 2*B (x^2)+log (1-x^2)/2 := by
  rw [value,B,Real.sqrt_sq hx]
  ring

theorem derivative {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) :
    HasDerivAt value (slope x) x := by
  have hp : 1+x ≠ 0 := by linarith
  have hn : 1-x ≠ 0 := by linarith
  have hq : 1-x^2 ≠ 0 := by nlinarith
  have h₁ := (hasDerivAt_id' x).const_add 1
  have h₂ := (hasDerivAt_id' x).const_sub 1
  have h₃ := ((hasDerivAt_id' x).pow 2).const_sub 1
  convert (((h₁.mul (h₁.log hp)).add (h₂.mul (h₂.log hn))).add
    ((h₃.log hq).div_const 2)) using 1 <;> try rfl
  unfold slope
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem second {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) :
    HasDerivAt slope ((1-3*x^2)/(1-x^2)^2) x := by
  have hp : 1+x ≠ 0 := by linarith
  have hn : 1-x ≠ 0 := by linarith
  have hq : 1-x^2 ≠ 0 := by nlinarith
  have h₁ := ((hasDerivAt_id' x).const_add 1).log hp
  have h₂ := ((hasDerivAt_id' x).const_sub 1).log hn
  have h₃ := (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).const_sub 1) hq
  convert (h₁.sub h₂).sub h₃ using 1 <;> try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem grows {a b : ℝ} {F G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt F (G x) x)
    (hg : ∀ x ∈ Icc a b, 0 ≤ G x) : F a ≤ F b := by
  have hm : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h x (interior_subset hx)).deriv]
      exact hg x (interior_subset hx)
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem falls {a b : ℝ} {F G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt F (G x) x)
    (hg : ∀ x ∈ Icc a b, G x ≤ 0) : F b ≤ F a := by
  exact neg_le_neg_iff.mp (grows (F := fun x => -F x) (G := fun x => -G x)
    hab (fun x hx => (h x hx).neg) (fun x hx => neg_nonneg.mpr (hg x hx)))

theorem positive {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) (hu : 3*x^2 ≤ 1) :
    0 ≤ slope x := by
  have hp := grows (F := slope) (G := fun z => (1-3*z^2)/(1-z^2)^2) hx
    (fun _ hz => second hz.1 (hz.2.trans_lt hh)) (fun z hz => by
      have hk := pow_le_pow_left₀ hz.1 hz.2 2
      exact div_nonneg (by linarith) (sq_nonneg _))
  simpa [slope] using hp

theorem decreasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) (hu : 1 ≤ 3*x^2) :
    slope y ≤ slope x :=
  falls (G := fun z => (1-3*z^2)/(1-z^2)^2) h
    (fun _ hz => second (hx.trans hz.1) (hz.2.trans_lt hy)) (fun z hz => by
      have hk := pow_le_pow_left₀ hx hz.1 2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

theorem endpoints {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) (ht : t < 1) :
    0 ≤ value x ∨ value t ≤ value x := by
  have hh := h.trans_lt ht
  rcases le_or_gt 0 (slope x) with hs|hs
  · left
    have h₀ : value 0 = 0 := by simp [value]
    rw [← h₀]
    refine grows (G := slope) hx (fun _ hz => derivative hz.1 (hz.2.trans_lt hh)) ?_
    intro z hz
    rcases le_total (3*z^2) 1 with h₁|h₁
    · exact positive hz.1 (hz.2.trans_lt hh) h₁
    exact hs.trans (decreasing hz.1 hz.2 hh h₁)
  · right
    have h₁ : 1 ≤ 3*x^2 :=
      le_of_not_gt fun hk => hs.not_ge (positive hx hh hk.le)
    refine falls (G := slope) h (fun _ hz => derivative (hx.trans hz.1) (hz.2.trans_lt ht)) ?_
    exact fun _ hz => (decreasing hx hz.1 (hz.2.trans_lt ht) h₁).trans hs.le

theorem rate {a t : ℝ} (ha' : a ≤ 1) (ht : 0 ≤ t) (hu : t < 1)
    (h : 1-t^2 ≤ a) :
    0 ≤ 2*B (1-a)+log a/2 ∨ 2*B (t^2)+log (1-t^2)/2 ≤ 2*B (1-a)+log a/2 := by
  have hs := endpoints (Real.sqrt_nonneg (1-a)) ((Real.sqrt_le_iff).mpr ⟨ht,by linarith⟩) hu
  rw [as_rate (Real.sqrt_nonneg _),as_rate ht,Real.sq_sqrt (sub_nonneg.mpr ha'),
    sub_sub_cancel] at hs
  exact hs

end Spencer.Asymptotic.Secant
