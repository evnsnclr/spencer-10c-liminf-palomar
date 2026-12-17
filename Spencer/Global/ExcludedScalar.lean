module

public import Spencer.Global.Rounding
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Gu's per-coordinate bound on the mass of excluded vertices

The functions and constants are from Alex Gu, optimizationproblems PR 843.
The sign of the derivative for the negative endpoint is checked directly on two intervals.
-/
noncomputable section
open Set

namespace Spencer.Global.Round.Excluded

def decay (s : ℝ) := Real.exp (-1.09 * s - lam * s ^ 2)

lemma decay_pos (s : ℝ) : 0 < decay s := Real.exp_pos _

lemma decay_zero : decay 0 = 1 := by simp [decay]

lemma wt_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (b : Bool) : 0 ≤ wt x b := by
  obtain ⟨x0,x1⟩ := hx
  cases b
  · exact mul_nonneg (sub_nonneg.mpr x1) (show 0 ≤ V x by unfold V; linarith)
  · change 0 ≤ B x
    unfold B k
    nlinarith

lemma decay_convex : ConvexOn ℝ (Ici 0) decay := by
  let D : ℝ → ℝ := fun s ↦ decay s * (-1.09 - 2 * lam * s)
  let DD : ℝ → ℝ := fun s ↦ decay s * ((1.09 + 2 * lam * s)^2 - 2 * lam)
  have hd (s : ℝ) : HasDerivAt decay (D s) s := by
    have hi := hasDerivAt_id' s
    convert ((hi.const_mul (-1.09)).sub ((hi.pow 2).const_mul lam)).exp using 1
    all_goals try rfl
    dsimp [D, decay]
    ring
  have hdd (s : ℝ) : HasDerivAt D (DD s) s := by
    have hi := hasDerivAt_id' s
    convert (hd s).mul ((hi.const_mul (2 * lam)).const_sub (-1.09)) using 1
    all_goals try rfl
    dsimp [D, DD]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := D) (f'' := DD) (convex_Ici 0)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s _ ↦ (hdd s).hasDerivWithinAt) ?_
  intro s hs
  have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
  refine mul_nonneg (decay_pos s).le ?_
  unfold lam
  nlinarith [sq_nonneg s]

set_option maxHeartbeats 800000 in
lemma exp322 : 25 ≤ Real.exp 3.22 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.22) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma plus_endpoint {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    V x * decay (2 * (1+x)) ≤ k x := by
  obtain ⟨x0,x1⟩ := hx
  have hV : V x ≤ Real.exp (0.75*x) := by
    unfold V
    linarith [Real.add_one_le_exp (0.75*x)]
  have h0 : Real.exp (-3.22) ≤ 0.04 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [exp322]
  have h1 : Real.exp (-6.73) ≤ 0.004 := by
    have h : Real.exp (-6.73) ≤ Real.exp (-3.22) * Real.exp (-3.22) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      norm_num
    exact h.trans ((mul_le_mul h0 h0 (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
  have hc := convexOn_exp.2 (mem_univ (-3.22 : ℝ)) (mem_univ (-6.73 : ℝ))
    (sub_nonneg.mpr x1) x0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul] at hc
  apply (mul_le_mul_of_nonneg_right hV (decay_pos _).le).trans
  unfold decay
  rw [← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) (hc.trans ?_)
  · unfold lam
    nlinarith [sq_nonneg x]
  · unfold k
    linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr x1),
      mul_le_mul_of_nonneg_left h1 x0]

private def g (s : ℝ) := 1 - 1.71*s + 0.75*s^2
private def t (s : ℝ) := 2.18*s + 1.04*s^2
private def F (s : ℝ) := g s * Real.exp (t s)
private def cubic (s : ℝ) := 0.47 - 0.1478*s - 1.9218*s^2 + 1.56*s^3
private def slope (s : ℝ) := cubic s * Real.exp (t s)

private lemma derivF (s : ℝ) : HasDerivAt F (slope s) s := by
  have hi := hasDerivAt_id' s
  have hg := ((hi.const_mul 1.71).const_sub 1).add ((hi.pow 2).const_mul 0.75)
  have ht := (hi.const_mul 2.18).add ((hi.pow 2).const_mul 1.04)
  convert hg.mul ht.exp using 1
  all_goals try rfl
  dsimp [slope,cubic,t]
  ring

private lemma cubic_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.75) :
    cubic b ≤ cubic a := by
  have hb0 := ha.trans hab
  have hpos : 0 ≤ 0.1478 + 1.9218*(a+b) - 1.56*(a^2+a*b+b^2) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (hab.trans hb)),mul_nonneg hb0 (sub_nonneg.mpr hb),
      sq_nonneg (a-b)]
  unfold cubic
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hpos]

private lemma cubic_tail {a : ℝ} (ha : 0.75 ≤ a) (h1 : a ≤ 1) :
    cubic a ≤ 0 := by
  have hpos : 0 ≤ 1.56*a^2 - 0.3618*a - 0.5096 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a by linarith)]
  unfold cubic
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hpos]

private lemma F_ge {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 1 ≤ F s := by
  obtain ⟨h0,h1⟩ := hs
  by_cases h : s ≤ 0.75 ∧ 0 ≤ cubic s
  · have hmono : MonotoneOn F (Icc 0 s) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Icc 0 s)
        (fun t _ ↦ (derivF t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (derivF t).hasDerivWithinAt) ?_
      intro a ha
      have hz : a ∈ Icc 0 s := interior_subset ha
      exact mul_nonneg (h.2.trans (cubic_anti hz.1 hz.2 h.1)) (Real.exp_pos _).le
    have base : F 0 = 1 := by simp [F,g,t]
    exact base.symm.le.trans (hmono (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0)
  · have hmono : AntitoneOn F (Icc s 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc s 1)
        (fun t _ ↦ (derivF t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (derivF t).hasDerivWithinAt) ?_
      intro a ha
      have hz : a ∈ Icc s 1 := interior_subset ha
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      rcases le_total 0.75 a with hA|hA
      · exact cubic_tail hA hz.2
      · exact (cubic_anti h0 hz.1 hA).trans
          (le_of_not_ge (fun hd ↦ h ⟨hz.1.trans hA,hd⟩))
    have last : 1 ≤ F 1 := by
      rw [F, show t 1 = 3.22 by norm_num [t], show g 1 = 0.04 by norm_num [g]]
      linarith [exp322]
    exact last.trans (hmono (left_mem_Icc.mpr h1) (right_mem_Icc.mpr h1) h1)

lemma minus_endpoint {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    decay (2 * (1-x)) ≤ 1 - (1-x) * V x := by
  have hz : 1 - x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hg : Real.exp (-t (1-x)) ≤ g (1-x) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact F_ge hz
  have h : g (1-x) = 1 - (1-x)*V x := by unfold g V; ring
  refine le_trans ?_ (hg.trans h.le)
  unfold decay
  rw [Real.exp_le_exp]
  unfold lam t
  nlinarith only [sq_nonneg (1-x)]

/-- The two weights on one coordinate integrate the decay factor to at most one. -/
lemma factor_le {x a : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1) :
    B x * decay ((1-a)*(1-x)) + (1-x)*V x * decay ((1+a)*(1+x)) ≤ 1 := by
  let p := (1-a)/2
  let q := (1+a)/2
  have p0 : 0 ≤ p := by dsimp [p]; linarith [(abs_le.mp ha).2]
  have q0 : 0 ≤ q := by dsimp [q]; linarith [(abs_le.mp ha).1]
  have pq : p + q = 1 := by dsimp [p,q];ring
  have z0 := sub_nonneg.mpr hx.2
  have b0 : 0 ≤ B x := wt_nonneg hx true
  have v0 : 0 ≤ (1-x)*V x := wt_nonneg hx false
  have b1 : B x ≤ 1 := sub_le_self _ (mul_nonneg z0 (show 0 ≤ k x by unfold k; linarith [hx.2]))
  have endpoint1 : B x + (1-x)*V x * decay (2*(1+x)) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (plus_endpoint hx) z0
    unfold B
    linarith
  have endpoint2 : B x * decay (2*(1-x)) + (1-x)*V x ≤ 1 := by
    have hd := mul_le_mul_of_nonneg_right b1 (decay_pos (2*(1-x))).le
    linarith [minus_endpoint hx]
  have cp := decay_convex.2 (mem_Ici.mpr (show 0 ≤ 2*(1-x) by positivity))
    (mem_Ici.mpr (le_refl (0:ℝ))) p0 q0 pq
  have cm := decay_convex.2 (mem_Ici.mpr (le_refl (0:ℝ)))
    (mem_Ici.mpr (show 0 ≤ 2*(1+x) by linarith [hx.1])) p0 q0 pq
  simp only [smul_eq_mul, decay_zero, mul_one, mul_zero, add_zero, zero_add] at cp cm
  rw [show p * (2*(1-x)) = (1-a)*(1-x) by dsimp [p];ring] at cp
  rw [show q * (2*(1+x)) = (1+a)*(1+x) by dsimp [q];ring] at cm
  linarith only [mul_le_mul_of_nonneg_left cp b0,mul_le_mul_of_nonneg_left cm v0,
    mul_le_mul_of_nonneg_left endpoint1 q0,mul_le_mul_of_nonneg_left endpoint2 p0,pq]

end Spencer.Global.Round.Excluded
