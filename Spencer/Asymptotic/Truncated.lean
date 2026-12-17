module

public import Spencer.Asymptotic.Slice
public import Spencer.Asymptotic.SliceIntegral
public import Spencer.Asymptotic.RadialIntegral

@[expose] public section

/-!
# Exponential weights on nested slices with Gaussian tails

The upper tilt is at most eight on the triangle. Outside, its
variation is absorbed by translating each tail center one millionth.
-/

noncomputable section

open MeasureTheory Real Set Filter
namespace Spencer.Asymptotic.Truncated

open Slice ScaledPrice
open Tilt (scale scale_pos)
open RadialIntegral (area)
open SectionPrice (tail tail_integral tail_integrable)

variable {L A B : ℝ}

def clip (L y : ℝ) := min |y| L / L

theorem clip_range (h : 1 ≤ L) (y : ℝ) :
    0 ≤ clip L y ∧ clip L y ≤ 1 := by
  have hl := zero_lt_one.trans_le h
  exact ⟨div_nonneg (le_min (abs_nonneg _) hl.le) hl.le,
    (div_le_iff₀ hl).mpr (by rw [one_mul]; exact min_le_right _ _)⟩

theorem edge_scale (h : 1 ≤ L) (y : ℝ) :
    edge L y / L = 1-√(s L y) := by
  have hl := zero_lt_one.trans_le h
  have he : s L y = (clip L y)^2 := scaled hl _
  rw [he,Real.sqrt_sq (clip_range h y).1,edge,sub_div,div_self hl.ne']
  rfl

theorem shift (h : 1 ≤ L) (x y : ℝ) :
    s L x+s L y ≤ 1 + excess L x y := by
  have hl := zero_lt_one.trans_le h
  have hp : s L x ≤ clip L x := by
    have he : s L x = (clip L x)^2 := scaled hl _
    rw [he,sq]
    exact mul_le_of_le_one_right (clip_range h x).1 (clip_range h x).2
  have hq : s L y ≤ clip L y := by
    have he : s L y = (clip L y)^2 := scaled hl _
    rw [he,sq]
    exact mul_le_of_le_one_right (clip_range h y).1 (clip_range h y).2
  apply (add_le_add hp hq).trans
  unfold clip
  rw [← add_div,div_le_iff₀ hl]
  have he : |x| - edge L y ≤ excess L x y := le_max_left _ _
  have hn : 0 ≤ excess L x y := le_max_right _ _
  unfold edge at he
  linarith [min_le_left |x| L,le_mul_of_one_le_right hn h]

def exponent (A B L y x : ℝ) :=
  A*s L x+B*s L y-scale*(excess L x y)^2

theorem upper (h : 1 ≤ L) (ha : A ≤ B) (hb : 0 ≤ B) (hb' : B ≤ 8) (x y : ℝ) :
    exponent A B L y x ≤ 9-scale*(excess L x y-1/1000000)^2 := by
  have hs := shift h x y
  have hk : 0 ≤ excess L x y := le_max_right _ _
  have hi : A*s L x+B*s L y ≤ 8*(1+excess L x y) := by
    linarith [mul_le_mul_of_nonneg_right ha (s_range L x).1,
      mul_le_mul_of_nonneg_left hs hb,mul_le_mul_of_nonneg_right hb' (add_nonneg zero_le_one hk)]
  unfold exponent scale
  linarith

def core (A B L y x : ℝ) := exp (A*(x/L)^2)*exp (B*s L y)
def center (A B L y : ℝ) :=
  (Icc (-edge L y) (edge L y)).indicator (core A B L y)
def total (A B L y x : ℝ) :=
  center A B L y x +
    tail (edge L y+1/1000000) x + tail (-(edge L y+1/1000000)) x

theorem core_continuous (A B L y : ℝ) : Continuous (core A B L y) := by
  unfold core
  fun_prop

theorem center_integrable (A B L y : ℝ) : Integrable (center A B L y) :=
  ((core_continuous A B L y).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem center_integral (h : 1 ≤ L) (A B y : ℝ) :
    (∫ x, center A B L y x) = 2*L*area A (s L y)*exp (B*s L y) := by
  have hl := zero_lt_one.trans_le h
  have hc := core_continuous A B L y
  have hp := edge_nn L y
  have hs := intervalIntegral.integral_comp_neg (a := 0) (b := edge L y) (core A B L y)
  have he (x : ℝ) : core A B L y (-x) = core A B L y x := by simp [core,neg_div]
  simp only [he,neg_zero] at hs
  rw [center,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hp),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),← hs]
  unfold core area
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_div (fun x => exp (A*x^2)) hl.ne',
    smul_eq_mul,zero_div,edge_scale h]
  ring

theorem major (h : 1 ≤ L) (ha : A ≤ B) (hb : 0 ≤ B) (hb' : B ≤ 8) (y x : ℝ) :
    exp (exponent A B L y x) ≤ total A B L y x := by
  have h₁ : 0 < tail (edge L y+1/1000000) x := mul_pos (exp_pos _) (exp_pos _)
  have h₂ : 0 < tail (-(edge L y+1/1000000)) x := mul_pos (exp_pos _) (exp_pos _)
  have hl := zero_lt_one.trans_le h
  unfold total center
  by_cases hx : |x| ≤ edge L y
  · rw [indicator_of_mem (show x ∈ Icc (-edge L y) (edge L y) from abs_le.mp hx)]
    apply le_trans _ ((le_add_of_nonneg_right h₁.le).trans (le_add_of_nonneg_right h₂.le))
    simp only [exponent,core,excess,max_eq_right (sub_nonpos.mpr hx),zero_pow (by decide : 2 ≠ 0),
      mul_zero,sub_zero,s_normalized hl (hx.trans (edge_le hl y)),Real.exp_add]
    exact le_rfl
  have hx' : x ∉ Icc (-edge L y) (edge L y) := fun h => hx (abs_le.mpr h)
  rw [indicator_of_notMem hx',zero_add]
  apply (exp_le_exp.mpr (upper h ha hb hb' x y)).trans
  rw [excess,max_eq_left (by linarith),
    show |x|-edge L y-1/1000000 = |x|-(edge L y+1/1000000) by ring,
    sub_eq_add_neg,Real.exp_add,← neg_mul]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right h₂.le
  · rw [abs_of_nonpos hp,show (-x-(edge L y+1/1000000))^2 =
      (x- -(edge L y+1/1000000))^2 by ring]
    exact le_add_of_nonneg_left h₁.le

theorem section_bound (h : 1 ≤ L) (ha : A ≤ B) (hb : 0 ≤ B) (hb' : B ≤ 8) (y : ℝ) :
    Integrable (fun x => exp (exponent A B L y x)) ∧
    (∫ x, exp (exponent A B L y x)) ≤ 2*L*area A (s L y)*exp (B*s L y)+1/10 := by
  have hm : Continuous (fun x => exp (exponent A B L y x)) := by
    unfold exponent excess s
    fun_prop
  have hi : Integrable (fun x => center A B L y x + tail (edge L y+1/1000000) x) :=
    (center_integrable _ _ _ _).add (tail_integrable _)
  have ht : Integrable (total A B L y) := hi.add (tail_integrable _)
  have hj := ht.mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (exp_pos _).le)
    (Eventually.of_forall (major h ha hb hb' y))
  refine ⟨hj,(integral_mono hj ht (major h ha hb hb' y)).trans ?_⟩
  unfold total
  rw [integral_add hi (tail_integrable _),integral_add (center_integrable _ _ _ _)
    (tail_integrable _),center_integral h]
  linarith [tail_integral (edge L y+1/1000000),tail_integral (-(edge L y+1/1000000))]

end Spencer.Asymptotic.Truncated
