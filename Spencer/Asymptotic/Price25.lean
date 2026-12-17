module

public import Spencer.Asymptotic.Binary
public import Spencer.Asymptotic.Expectation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A quadratic kernel bound for the triangular constraint

For two inputs in the unit interval let s,t be their squares. The
tuned bilinear kernel majorizes (225/64)^(s+t) on the triangle.
Its product expectation is determined by the two second moments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
namespace Spencer.Asymptotic.Price25

open Rotation Weak Variational

def price (s t : ℝ) := 1 + 161/64*(s+t) - 193/32*(s*t)

theorem nonneg {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ price s t := by
  unfold price
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht'),
    mul_nonneg hs (sub_nonneg.mpr ht'),mul_nonneg (sub_nonneg.mpr hs') ht]

theorem convex {u a b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    exp ((1-u)*a + u*b) ≤ (1-u)*exp a + u*exp b := by
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr hu') hu (by ring : 1-u+u = 1)
  exact h

theorem exp_chord {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (u ≤ 1/2 → exp (log (225/64)*u) ≤ 1+7/4*u) ∧
    (1/2 ≤ u → exp (log (225/64)*u) ≤ 15/64+210/64*u) := by
  have h4 : log (225/64) = 2*log (15/8) := by
    rw [show (225/64:ℝ) = (15/8)^2 by norm_num,Real.log_pow]
    norm_num
  constructor
  · intro h
    have k := convex (a := 0) (b := log (15/8)) (u := 2*u) (by linarith) (by linarith)
    rw [Real.exp_zero,Real.exp_log (by norm_num)] at k
    rw [h4,show 2*log (15/8)*u = (1-2*u)*0+2*u*log (15/8) by ring]
    linarith
  · intro h
    have k := convex (a := log (15/8)) (b := log (225/64)) (u := 2*u-1) (by linarith) (by linarith)
    rw [Real.exp_log (by norm_num),Real.exp_log (by norm_num)] at k
    rw [show log (225/64)*u = (1-(2*u-1))*log (15/8)+(2*u-1)*log (225/64) by rw [h4]; ring]
    linarith

theorem major {x y : ℝ} (h : |x|+|y| ≤ 1) :
    exp (log (225/64) * (x^2+y^2)) ≤ price (x^2) (y^2) := by
  have hxy := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have hs := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) (abs_nonneg y)) h 2
  have ha := sq_abs x
  have hb := sq_abs y
  have hu : x^2+y^2 ≤ 1 := by nlinarith
  obtain ⟨h₁,h₂⟩ := exp_chord (by positivity) hu
  unfold price
  rcases le_total (x^2+y^2) (1/2) with he|he
  · refine (h₁ he).trans ?_
    nlinarith [sq_nonneg (x^2-y^2),mul_le_mul_of_nonneg_right he
      (show 0 ≤ x^2+y^2 by positivity)]
  · refine (h₂ he).trans ?_
    have he' : 2*|x*y| ≤ 1-(x^2+y^2) := by
      rw [abs_mul]
      nlinarith
    have hk := pow_le_pow_left₀ (by positivity) he' 2
    rw [mul_pow,sq_abs,mul_pow] at hk
    nlinarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu)]

def W : ℝ := 20296/10000+1/10000

theorem W_pos : 0 < W := by unfold W; norm_num

def test (L : ℝ) (z : Plane) :=
  if |z.1|+|z.2| ≤ L
  then log (225/64)*((z.1/L)^2 + (z.2/L)^2) - log W
  else log (1/10000) - log W

theorem measurable_test (L : ℝ) : Measurable (test L) := by
  unfold test
  exact Measurable.ite (measurableSet_le (continuous_fst.abs.add
    continuous_snd.abs).measurable measurable_const) (by fun_prop) measurable_const

def s (x : ℝ) := min ((9/25)*x^2) 1

theorem s_range (x : ℝ) : 0 ≤ s x ∧ s x ≤ 1 :=
  ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

theorem s_integrable (μ : Single) : Integrable s μ.val := by
  apply (integrable_const (1:ℝ)).mono_nonneg (f := s)
  · exact (show Continuous s by unfold s; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (s_range x).1
  · exact Eventually.of_forall fun x => (s_range x).2

variable {L : ℝ}

theorem s_eq (hL : L^2 = 25/9) {x : ℝ} (hx : |x| ≤ L) :
    s x = 9/25*x^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,hL] at hs
  exact min_eq_left (by linarith)

theorem s_normalized (hL : L^2 = 25/9) {x : ℝ} (hx : |x| ≤ L) :
    (x/L)^2 = s x := by
  rw [s_eq hL hx,div_pow,hL]
  ring

def upper (z : Plane) := (price (s z.1) (s z.2) + 1/10000) / W

theorem exp_le_upper (hL : L^2 = 25/9) (hl : 0 < L) (z : Plane) :
    exp (test L z) ≤ upper z := by
  unfold test upper
  split
  · rename_i h
    rw [exp_sub,exp_log W_pos]
    apply div_le_div_of_nonneg_right _ W_pos.le
    have hnorm : |z.1/L| + |z.2/L| ≤ 1 := by
      rw [abs_div,abs_div,abs_of_pos hl,← add_div,div_le_iff₀ hl]
      simpa using h
    have hk := major hnorm
    have he := s_normalized hL (show |z.1| ≤ L by linarith [abs_nonneg z.2])
    have hf := s_normalized hL (show |z.2| ≤ L by linarith [abs_nonneg z.1])
    rw [← he,← hf]
    exact hk.trans (le_add_of_nonneg_right (by norm_num))
  · rw [exp_sub,exp_log W_pos,exp_log (by norm_num)]
    apply div_le_div_of_nonneg_right _ W_pos.le
    exact le_add_of_nonneg_left
      (nonneg (s_range _).1 (s_range _).2 (s_range _).1 (s_range _).2)

variable {ν : Pair} {f : Plane → ℝ} {μ : Single}

theorem marginal (hL : L^2 = 25/9) (hf : Measurable f)
    (hμ : (ν.val : Measure Plane).map f = μ.val) (he : energy μ = 1)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |f z| ≤ L) :
    (∫ x, s x ∂μ.val) = 9/25 := by
  obtain ⟨hi,h⟩ := Binary.push_square ν hf hμ
  have hs : (fun z => s (f z)) =ᵐ[(ν.val : Measure Plane)]
      fun z => (9/25)*(f z)^2 := ht.mono fun _ hz => s_eq hL hz
  have hc : Continuous s := by unfold s; fun_prop
  rw [← hμ,integral_map hf.aemeasurable hc.aestronglyMeasurable,
    integral_congr_ae hs,integral_const_mul,h,he,mul_one]

open Expectation

theorem upper_mean (P Q : Single)
    (hp : (∫ x, s x ∂P.val) = 9/25) (hq : (∫ x, s x ∂Q.val) = 9/25) :
    Mean ((P.val : Measure ℝ).prod (Q.val : Measure ℝ)) upper 1 := by
  let ρ := (P.val : Measure ℝ).prod (Q.val : Measure ℝ)
  have h₁ : Mean ρ (fun z => s z.1) (9/25) :=
    ⟨(s_integrable P).comp_fst _, by unfold ρ; rw [integral_fun_fst,hp]; simp⟩
  have h₂ : Mean ρ (fun z => s z.2) (9/25) :=
    ⟨(s_integrable Q).comp_snd _,by unfold ρ; rw [integral_fun_snd,hq]; simp⟩
  have h₃ : Mean ρ (fun z => s z.1 * s z.2) ((9/25)*(9/25)) :=
    ⟨(s_integrable P).mul_prod (s_integrable Q),by unfold ρ; rw [integral_prod_mul,hp,hq]⟩
  have h₄ : Mean ρ (fun z => price (s z.1) (s z.2)) (20296/10000) := by
    have h := ((constant 1).add ((h₁.add h₂).scale (161/64))).sub (h₃.scale (193/32))
    rw [show (1:ℝ) + 161/64*(9/25+9/25) - 193/32*(9/25*(9/25)) = 20296/10000 by norm_num] at h
    exact h
  have h₅ : Mean ρ (fun z => price (s z.1) (s z.2) + 1/10000) W :=
    h₄.add (constant _)
  have h := h₅.scale W⁻¹
  rw [inv_mul_cancel₀ W_pos.ne'] at h
  have he : upper = fun z => W⁻¹ * (price (s z.1) (s z.2) + 1/10000) := by
    funext z
    rw [upper, div_eq_inv_mul]
  rw [he]
  exact h

theorem test_mean (hL : L^2 = 25/9)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L)
    (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1) :
    Mean (ν.val : Measure Plane) (test L) (log (225/64)*(9/25*(1+1))-log W) := by
  obtain ⟨hi,he⟩ := Binary.push_square ν (μ := first ν) measurable_fst rfl
  obtain ⟨hj,hf⟩ := Binary.push_square ν (μ := second ν) measurable_snd rfl
  have hp : Mean (ν.val : Measure Plane) (fun z => z.1^2) 1 := ⟨hi,he.trans h₁⟩
  have hq : Mean (ν.val : Measure Plane) (fun z => z.2^2) 1 := ⟨hj,hf.trans h₂⟩
  have h := (((hp.add hq).scale (9/25)).scale (log (225/64))).sub (constant (log W))
  have hs : test L =ᵐ[(ν.val : Measure Plane)]
      fun z => log (225/64)*(9/25*(z.1^2+z.2^2))-log W := by
    filter_upwards [ht] with z hz
    rw [test,if_pos hz,div_pow,div_pow,hL]
    ring
  exact ⟨h.integrable.congr hs.symm,(integral_congr_ae hs).trans h.value⟩

theorem lower {d : ℝ} (hL : L^2 = 25/9) (hl : 0 < L)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L)
    (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1)
    (hd : Supports ν d) :
    log (225/64)*(9/25*(1+1))-log W ≤ d := by
  have hx := marginal (ν := ν) hL measurable_fst rfl h₁
    (ht.mono fun z hz => by linarith [abs_nonneg z.2])
  have hy := marginal (ν := ν) hL measurable_snd rfl h₂
    (ht.mono fun z hz => by linarith [abs_nonneg z.1])
  have hu : Mean (product ν : Measure Plane) upper 1 := upper_mean _ _ hx hy
  have hm := test_mean hL ht h₁ h₂
  have hi : Integrable (fun z => exp (test L z)) (product ν) :=
    hu.integrable.mono_nonneg (measurable_test L).exp.aestronglyMeasurable
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall (exp_le_upper hL hl))
  have hle := integral_mono hi hu.integrable (exp_le_upper hL hl)
  have hd' := hd.lower (measurable_test L) hm.integrable hi
  unfold payoff at hd'
  rw [hu.value] at hle
  rw [hm.value] at hd'
  linarith

end Spencer.Asymptotic.Price25
