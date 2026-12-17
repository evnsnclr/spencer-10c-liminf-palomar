module

public import Spencer.Global.Rounding
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Coordinate log-ratio estimates in Gu's lower bound on total weight

We use a polynomial minorant of the logarithm of each weight-to-probability ratio.
The minorant remains defined at a forced coordinate, where the minus weight vanishes.
-/
noncomputable section
open Set
namespace Spencer.Global.Round.Total

/-- The odd cubic is a lower bound for the logarithmic ratio on the positive side. -/
theorem log_ratio_cubic {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) :
    2 * u + 2 * u ^ 3 / 3 ≤ Real.log ((1+u)/(1-u)) := by
  let F : ℝ → ℝ := fun t ↦
    Real.log (1+t) - Real.log (1-t) - (2*t + 2*t^3 / 3)
  let D : ℝ → ℝ := fun t ↦ 2*t^4 / ((1+t)*(1-t))
  have hd : ∀ t ∈ Icc 0 u, HasDerivAt F (D t) t := by
    intro t ht
    have hp : 0 < 1 + t := by linarith [ht.1]
    have hm : 0 < 1 - t := by linarith [ht.2]
    have hi : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id' t
    have hplus := (hi.const_add 1).log hp.ne'
    have hminus := (hi.const_sub 1).log hm.ne'
    have hpoly := (hi.const_mul 2).add (((hi.pow 3).const_mul 2).div_const 3)
    convert (hplus.sub hminus).sub hpoly using 1
    all_goals try rfl
    norm_num [D]
    field_simp
    ring
  have hmono : MonotoneOn F (Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc 0 u)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hz : t ∈ Icc 0 u := interior_subset ht
    have hpt : 0 ≤ t := hz.1
    have hmt : 0 < 1-t := by linarith [hz.2]
    dsimp [D]
    positivity
  have hh := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  rw [Real.log_div (by linarith : 1+u ≠ 0) (by linarith : 1-u ≠ 0)]
  simpa [F] using hh

theorem log_ratio_linear {u z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hl : -0.004*z ≤ u) (hr : u < 1) :
    2*u - 0.001*z ≤ Real.log ((1+u)/(1-u)) := by
  obtain ⟨h0,h1⟩ := hz
  rcases le_total 0 u with h | h
  · exact le_trans (by linarith [pow_nonneg h 3]) (log_ratio_cubic h hr)
  have hp : 0 < 1+u := by linarith
  have hm : 0 < 1-u := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hp hm))
  rw [inv_div]
  have hsq : u ^ 2 ≤ 0.000016*z := by
    have hprod := mul_le_mul (show -u ≤ 0.004*z by linarith)
      (show -u ≤ 0.004 by linarith) (neg_nonneg.mpr h) (by positivity)
    nlinarith only [hprod]
  field_simp
  nlinarith only [hsq,h0,mul_nonneg h0 (show 0 ≤ 0.004+u by linarith)]

def z (x : ℝ) := 1-x
def p (x : ℝ) := z x ^ 2 / 2
def q (x : ℝ) := 1-p x
def hp (x : ℝ) := z x / 2 - k x
def hm (x : ℝ) := V x - z x / 2
def jp (x : ℝ) := B x + q x
def jm (x : ℝ) := V x + z x / 2
def gain (x : ℝ) (a : Bool) :=
  if a then 2*(z x*hp x/jp x) - 0.001*z x
  else 2*(hm x/jm x) + 2*(hm x/jm x)^3/3
def prob (x : ℝ) (a : Bool) := if a then q x else p x

lemma z_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : z x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

lemma q_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < q x := by
  obtain ⟨h0,h1⟩ := z_range hx
  unfold q p
  nlinarith

lemma B_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0.96 ≤ B x := by
  unfold B k
  nlinarith [hx.1,hx.2]

lemma jp_lower {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ jp x := by
  obtain ⟨h0,h1⟩ := z_range hx
  unfold jp q p
  nlinarith [B_pos hx]

lemma jm_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < jm x := by
  unfold jm V z
  linarith [hx.1]

lemma prob_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (a : Bool) : 0 ≤ prob x a := by
  cases a
  · change 0 ≤ p x
    unfold p
    positivity
  · exact (q_pos hx).le

lemma prob_sum (x : ℝ) : (∑ a, prob x a) = 1 := by
  rw [Fintype.sum_bool]
  simp [prob,q]

lemma exp_ratio {a b u t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u * (a+b) = a-b) (ht : t ≤ Real.log ((1+u)/(1-u))) :
    b * Real.exp t ≤ a := by
  have h1 : (1-u)*(a+b) = 2*b := by linarith
  have h2 : 1-u ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at h1
    linarith
  have heq : (1+u)/(1-u) = a/b := by
    apply (div_eq_div_iff h2 hb.ne').mpr
    linarith
  rw [heq] at ht
  rw [mul_comm, ← le_div_iff₀ hb]
  exact (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log (div_pos ha hb))

/-- A pointwise lower bound, without dividing by a zero probability at x = 1. -/
theorem wt_lower {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (a : Bool) :
    prob x a * Real.exp (gain x a) ≤ wt x a := by
  obtain ⟨hz,hr⟩ := z_range hx
  have hjp : 0 < jp x := by linarith [jp_lower hx]
  have hjm := jm_pos hx
  have hv : 0 < V x := by unfold V; linarith [hx.1]
  have hq := q_pos hx
  cases a
  · change p x * Real.exp (2*(hm x/jm x) + 2*(hm x/jm x)^3/3) ≤ z x * V x
    rcases eq_or_lt_of_le hz with he | he
    · simp [p, ← he]
    have h0 : 0 ≤ hm x/jm x := by
      apply div_nonneg _ hjm.le
      unfold hm V z
      linarith [hx.1]
    have h1 : hm x/jm x < 1 := by
      rw [div_lt_iff₀ hjm]
      unfold hm jm
      linarith
    have ht := log_ratio_cubic h0 h1
    have heq : hm x/jm x * (V x + z x/2) = V x - z x/2 := by
      exact div_mul_cancel₀ (hm x) hjm.ne'
    have H := exp_ratio hv (half_pos he) heq ht
    rw [show p x = z x * (z x/2) by unfold p; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left H hz
  · change q x * Real.exp (2*(z x*hp x/jp x) - 0.001*z x) ≤ B x
    have heq : (z x*hp x/jp x) * (B x + q x) = B x - q x := by
      rw [← show jp x = B x + q x from rfl, div_mul_cancel₀ _ hjp.ne']
      unfold hp q p B z
      ring
    refine exp_ratio (by linarith [B_pos hx]) hq heq (log_ratio_linear (z_range hx) ?_ ?_)
    · rw [le_div_iff₀ hjp]
      have hl : -0.004 ≤ hp x := by unfold hp k z; linarith [hx.2]
      nlinarith only [mul_le_mul_of_nonneg_left hl hz,
        mul_le_mul_of_nonneg_left (jp_lower hx) hz]
    · rw [div_lt_iff₀ hjp]
      have hu : z x*hp x = B x - q x := by unfold hp B q p z; ring
      unfold jp
      linarith

end Spencer.Global.Round.Total
