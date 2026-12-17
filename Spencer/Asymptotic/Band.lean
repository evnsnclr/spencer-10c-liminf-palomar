module

public import Spencer.Asymptotic.Secant

@[expose] public section

/-!
# Rate comparison on arbitrary entropy-power bands

The slope parameter u is nonnegative. Each interior value
dominates one endpoint by the single change of sign of the
second derivative and vanishing first derivative at zero.
-/

noncomputable section
open Real Set
namespace Spencer.Asymptotic.Band

open Secant (grows falls)

variable (u : ℝ)

def value (x : ℝ) :=
  (1+x)*log (1+x)+(1-x)*log (1-x)+u*log (1-x^2)/2

def slope (x : ℝ) := log (1+x) - log (1-x) - u*(x/(1-x^2))

theorem as_rate {x : ℝ} (hx : 0 ≤ x) :
    value u x = 2*B (x^2)+u*log (1-x^2)/2 := by
  rw [value,B,Real.sqrt_sq hx]
  ring

theorem derivative {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) :
    HasDerivAt (value u) (slope u x) x := by
  have hp : 1+x ≠ 0 := by linarith
  have hn : 1-x ≠ 0 := by linarith
  have hq : 1-x^2 ≠ 0 := by nlinarith
  have h₁ := (hasDerivAt_id' x).const_add 1
  have h₂ := (hasDerivAt_id' x).const_sub 1
  have h₃ := ((hasDerivAt_id' x).pow 2).const_sub 1
  convert (((h₁.mul (h₁.log hp)).add (h₂.mul (h₂.log hn))).add
    (((h₃.log hq).const_mul u).div_const 2)) using 1 <;> try rfl
  unfold slope
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem second {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) :
    HasDerivAt (slope u) (((2-u)-(2+u)*x^2)/(1-x^2)^2) x := by
  have hp : 1+x ≠ 0 := by linarith
  have hn : 1-x ≠ 0 := by linarith
  have hq : 1-x^2 ≠ 0 := by nlinarith
  have h₁ := ((hasDerivAt_id' x).const_add 1).log hp
  have h₂ := ((hasDerivAt_id' x).const_sub 1).log hn
  have h₃ := (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).const_sub 1) hq
  convert (h₁.sub h₂).sub (h₃.const_mul u) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

variable {u : ℝ}

theorem positive (hu : 0 ≤ u) {x : ℝ} (hx : 0 ≤ x) (hh : x < 1)
    (h : (2+u)*x^2 ≤ 2-u) : 0 ≤ slope u x := by
  have hp := grows (F := slope u) (G := fun z => ((2-u)-(2+u)*z^2)/(1-z^2)^2) hx
    (fun _ hz => second u hz.1 (hz.2.trans_lt hh)) (fun z hz => by
      have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 2)
        (show 0 ≤ 2+u by linarith)
      exact div_nonneg (sub_nonneg.mpr (hk.trans h)) (sq_nonneg _))
  simpa [slope] using hp

theorem decreasing (hu : 0 ≤ u) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1)
    (hs : 2-u ≤ (2+u)*x^2) : slope u y ≤ slope u x :=
  falls (G := fun z => ((2-u)-(2+u)*z^2)/(1-z^2)^2) h
    (fun _ hz => second u (hx.trans hz.1) (hz.2.trans_lt hy)) (fun z hz => by
      have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hz.1 2)
        (show 0 ≤ 2+u by linarith)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs.trans hk)) (sq_nonneg _))

theorem endpoints (hu : 0 ≤ u) {s x t : ℝ}
    (hs : 0 ≤ s) (ha : s ≤ x) (h : x ≤ t) (ht : t < 1) :
    value u s ≤ value u x ∨ value u t ≤ value u x := by
  have hh := h.trans_lt ht
  have hx := hs.trans ha
  rcases le_or_gt 0 (slope u x) with hk|hk
  · left
    refine grows (G := slope u) ha
      (fun _ hz => derivative u (hs.trans hz.1) (hz.2.trans_lt hh)) ?_
    intro z hz
    rcases le_total ((2+u)*z^2) (2-u) with h₁|h₁
    · exact positive hu (hs.trans hz.1) (hz.2.trans_lt hh) h₁
    exact hk.trans (decreasing hu (hs.trans hz.1) hz.2 hh h₁)
  · right
    have h₁ : 2-u ≤ (2+u)*x^2 :=
      le_of_not_gt fun h₀ => hk.not_ge (positive hu hx hh h₀.le)
    refine falls (G := slope u) h
      (fun _ hz => derivative u (hx.trans hz.1) (hz.2.trans_lt ht)) ?_
    exact fun _ hz => (decreasing hu hx hz.1 (hz.2.trans_lt ht) h₁).trans hk.le

theorem rate (hu : 0 ≤ u) {a s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t < 1)
    (h₁ : 1-t^2 ≤ a) (h₂ : a ≤ 1-s^2) :
    2*B (s^2)+u*log (1-s^2)/2 ≤ 2*B (1-a)+u*log a/2 ∨
    2*B (t^2)+u*log (1-t^2)/2 ≤ 2*B (1-a)+u*log a/2 := by
  have ha : 0 ≤ 1-a := by nlinarith
  have hk := endpoints hu hs ((Real.le_sqrt hs ha).mpr (by linarith : s^2 ≤ 1-a))
    ((Real.sqrt_le_iff).mpr ⟨ht,by linarith⟩) ht'
  rw [as_rate u hs,as_rate u (Real.sqrt_nonneg _),as_rate u ht,Real.sq_sqrt ha,
    sub_sub_cancel] at hk
  exact hk

end Spencer.Asymptotic.Band
