module

public import Spencer.Asymptotic.Price25

@[expose] public section

/-!
# Bilinear information price at an arbitrary scale
-/

noncomputable section

open MeasureTheory Real Filter
namespace Spencer.Asymptotic.ScaledPrice

open Rotation Weak Variational
open Price25 (price major nonneg)

def r (L : ℝ) := 1 / L^2
def W (L : ℝ) := price (r L) (r L) + 1/10000

theorem r_pos {L : ℝ} (hl : 0 < L) : 0 < r L := by unfold r; positivity
theorem r_le {L : ℝ} (hl : 1 ≤ L) : r L ≤ 1 := by
  unfold r
  exact div_le_self zero_le_one (one_le_pow₀ hl)

theorem W_pos {L : ℝ} (hl : 1 ≤ L) : 0 < W L := by
  have h := (r_pos (zero_lt_one.trans_le hl)).le
  exact add_pos_of_nonneg_of_pos (nonneg h (r_le hl) h (r_le hl)) (by norm_num)

def test (L : ℝ) (z : Plane) :=
  if |z.1|+|z.2| ≤ L
  then log (225/64)*((z.1/L)^2 + (z.2/L)^2) - log (W L)
  else log (1/10000) - log (W L)

theorem measurable_test (L : ℝ) : Measurable (test L) := by
  unfold test
  exact Measurable.ite (measurableSet_le (continuous_fst.abs.add
    continuous_snd.abs).measurable measurable_const) (by fun_prop) measurable_const

def s (L x : ℝ) := min ((x/L)^2) 1

theorem s_range (L x : ℝ) : 0 ≤ s L x ∧ s L x ≤ 1 :=
  ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

theorem s_integrable (L : ℝ) (μ : Single) : Integrable (s L) μ.val := by
  apply (integrable_const (1:ℝ)).mono_nonneg (f := s L)
  · exact (show Continuous (s L) by unfold s; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (s_range L x).1
  · exact Eventually.of_forall fun x => (s_range L x).2

variable {L : ℝ}

theorem s_normalized (hL : 0 < L) {x : ℝ} (hx : |x| ≤ L) :
    (x/L)^2 = s L x := by
  unfold s
  rw [min_eq_left]
  have h : |x/L| ≤ 1 := by
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL,one_mul]
    exact hx
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem s_eq (hL : 0 < L) {x : ℝ} (hx : |x| ≤ L) :
    s L x = r L*x^2 := by rw [← s_normalized hL hx,div_pow,r]; ring

def upper (L : ℝ) (z : Plane) := (price (s L z.1) (s L z.2) + 1/10000) / W L

theorem exp_le_upper (hL : 1 ≤ L) (z : Plane) :
    exp (test L z) ≤ upper L z := by
  have hl := zero_lt_one.trans_le hL
  unfold test upper
  split
  · rename_i h
    rw [exp_sub,exp_log (W_pos hL)]
    apply div_le_div_of_nonneg_right _ (W_pos hL).le
    have hnorm : |z.1/L| + |z.2/L| ≤ 1 := by
      rw [abs_div,abs_div,abs_of_pos hl,← add_div,div_le_iff₀ hl]
      simpa using h
    have hk := major hnorm
    have he := s_normalized hl (show |z.1| ≤ L by linarith [abs_nonneg z.2])
    have hf := s_normalized hl (show |z.2| ≤ L by linarith [abs_nonneg z.1])
    rw [← he,← hf]
    exact hk.trans (le_add_of_nonneg_right (by norm_num))
  · rw [exp_sub,exp_log (W_pos hL),exp_log (by norm_num)]
    apply div_le_div_of_nonneg_right _ (W_pos hL).le
    exact le_add_of_nonneg_left
      (nonneg (s_range _ _).1 (s_range _ _).2 (s_range _ _).1 (s_range _ _).2)

variable {ν : Pair} {f : Plane → ℝ} {μ : Single}

theorem marginal (hL : 0 < L) (hf : Measurable f)
    (hμ : (ν.val : Measure Plane).map f = μ.val) (he : energy μ = 1)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |f z| ≤ L) :
    (∫ x, s L x ∂μ.val) = r L := by
  obtain ⟨hi,h⟩ := Binary.push_square ν hf hμ
  have hs : (fun z => s L (f z)) =ᵐ[(ν.val : Measure Plane)]
      fun z => r L*(f z)^2 := ht.mono fun _ hz => s_eq hL hz
  have hc : Continuous (s L) := by unfold s; fun_prop
  rw [← hμ,integral_map hf.aemeasurable hc.aestronglyMeasurable,
    integral_congr_ae hs,integral_const_mul,h,he,mul_one]

open Expectation

theorem upper_mean (hL : 1 ≤ L) (P Q : Single)
    (hp : (∫ x, s L x ∂P.val) = r L) (hq : (∫ x, s L x ∂Q.val) = r L) :
    Mean ((P.val : Measure ℝ).prod (Q.val : Measure ℝ)) (upper L) 1 := by
  let ρ := (P.val : Measure ℝ).prod (Q.val : Measure ℝ)
  have h₁ : Mean ρ (fun z => s L z.1) (r L) :=
    ⟨(s_integrable L P).comp_fst _, by unfold ρ; rw [integral_fun_fst,hp]; simp⟩
  have h₂ : Mean ρ (fun z => s L z.2) (r L) :=
    ⟨(s_integrable L Q).comp_snd _,by unfold ρ; rw [integral_fun_snd,hq]; simp⟩
  have h₃ : Mean ρ (fun z => s L z.1 * s L z.2) ((r L)*(r L)) :=
    ⟨(s_integrable L P).mul_prod (s_integrable L Q),by unfold ρ; rw [integral_prod_mul,hp,hq]⟩
  have h₄ : Mean ρ (fun z => price (s L z.1) (s L z.2)) (price (r L) (r L)) := by
    have h := ((constant 1).add ((h₁.add h₂).scale (161/64))).sub (h₃.scale (193/32))
    exact h
  have h₅ : Mean ρ (fun z => price (s L z.1) (s L z.2) + 1/10000) (W L) :=
    h₄.add (constant _)
  have h := h₅.scale (W L)⁻¹
  rw [inv_mul_cancel₀ (W_pos hL).ne'] at h
  have he : upper L = fun z => (W L)⁻¹ * (price (s L z.1) (s L z.2) + 1/10000) := by
    funext z
    rw [upper, div_eq_inv_mul]
  rw [he]
  exact h

theorem test_mean (L : ℝ)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L)
    (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1) :
    Mean (ν.val : Measure Plane) (test L) (log (225/64)*(r L*(1+1))-log (W L)) := by
  obtain ⟨hi,he⟩ := Binary.push_square ν (μ := first ν) measurable_fst rfl
  obtain ⟨hj,hf⟩ := Binary.push_square ν (μ := second ν) measurable_snd rfl
  have hp : Mean (ν.val : Measure Plane) (fun z => z.1^2) 1 := ⟨hi,he.trans h₁⟩
  have hq : Mean (ν.val : Measure Plane) (fun z => z.2^2) 1 := ⟨hj,hf.trans h₂⟩
  have h := (((hp.add hq).scale (r L)).scale (log (225/64))).sub (constant (log (W L)))
  have hs : test L =ᵐ[(ν.val : Measure Plane)]
      fun z => log (225/64)*(r L*(z.1^2+z.2^2))-log (W L) := by
    filter_upwards [ht] with z hz
    rw [test,if_pos hz,div_pow,div_pow,r]
    ring
  exact ⟨h.integrable.congr hs.symm,(integral_congr_ae hs).trans h.value⟩

theorem lower {d : ℝ} (hL : 1 ≤ L)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L)
    (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1)
    (hd : Supports ν d) :
    log (225/64)*(r L*(1+1))-log (W L) ≤ d := by
  have hl := zero_lt_one.trans_le hL
  have hx := marginal (ν := ν) hl measurable_fst rfl h₁
    (ht.mono fun z hz => by linarith [abs_nonneg z.2])
  have hy := marginal (ν := ν) hl measurable_snd rfl h₂
    (ht.mono fun z hz => by linarith [abs_nonneg z.1])
  have hu : Mean (product ν : Measure Plane) (upper L) 1 := upper_mean hL _ _ hx hy
  have hm := test_mean L ht h₁ h₂
  have hi : Integrable (fun z => exp (test L z)) (product ν) :=
    hu.integrable.mono_nonneg (measurable_test L).exp.aestronglyMeasurable
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall (exp_le_upper hL))
  have hle := integral_mono hi hu.integrable (exp_le_upper hL)
  have hd' := hd.lower (measurable_test L) hm.integrable hi
  unfold payoff at hd'
  rw [hu.value] at hle
  rw [hm.value] at hd'
  linarith

end Spencer.Asymptotic.ScaledPrice
