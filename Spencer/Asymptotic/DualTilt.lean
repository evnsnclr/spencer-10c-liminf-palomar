module

public import Spencer.Asymptotic.Slice

@[expose] public section

/-!
# Simultaneously smoothing the two coordinates of a triangular law
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter

namespace Spencer.Asymptotic.DualTilt

open Rotation Weak Noise Variational Moments ScaledPrice
open Tilt (scale scale_pos)

local notation "v₀" => Tilt.variance

def L : ℝ := 9/5
def tilt : ℝ := 7/2
def design : Slice.Design := ⟨L,tilt,tilt,by norm_num [L],by norm_num [tilt],by norm_num [tilt]⟩

def delta (x a : ℝ) := (|a|-|x|)^2
def spill (x y : ℝ) := max (|x|+|y|-L) 0
def reward (z : Plane) := tilt*s L z.1+tilt*s L z.2-scale*(spill z.1 z.2)^2

theorem radius : 1 ≤ L := by norm_num [L]
theorem pos : 0 < L := zero_lt_one.trans_le radius

theorem continuous : Continuous reward := by
  unfold reward s spill
  fun_prop

theorem symmetric (x y : ℝ) : reward (x,y) = reward (y,x) := by
  simp only [reward,spill]
  rw [add_comm (tilt*s L x),add_comm |x|]

theorem delta_nn (x a : ℝ) : 0 ≤ delta x a := sq_nonneg _

theorem delta_bound (x a : ℝ) : delta x a ≤ (a-x)^2 := by
  unfold delta
  simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub a x) 2

theorem gaussian (x : ℝ) :
    Integrable (delta x) (gaussianReal x v₀) ∧
    (∫ a, delta x a ∂gaussianReal x v₀) ≤ (v₀:ℝ) := by
  obtain ⟨hi,he⟩ := Residual.gaussian_shift v₀ x x
  have hc : Continuous (delta x) := by unfold delta; fun_prop
  have hj := hi.mono_nonneg hc.aestronglyMeasurable
    (Eventually.of_forall (delta_nn x)) (Eventually.of_forall (delta_bound x))
  exact ⟨hj,(integral_mono hj hi (delta_bound x)).trans_eq (by simpa using he)⟩

theorem shift_noise (x : ℝ) :
    Integrable (delta x) (noise v₀ x) ∧ (∫ a, delta x a ∂noise v₀ x) ≤ (v₀:ℝ) := by
  obtain ⟨hi,he⟩ := gaussian x
  have heq : delta (-x) = delta x := by funext a; simp [delta]
  have h := gaussian (-x)
  rw [heq] at h
  rw [Noise.apply]
  refine ⟨(hi.add_measure h.1).smul_measure (by simp),?_⟩
  rw [integral_smul_measure,integral_add_measure hi h.1,smul_eq_mul]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  linarith [h.2]

theorem scaled (x a : ℝ) (hx : |x| ≤ L) :
    tilt*(r L*x^2-s L a) ≤ 1/10000+scale*delta x a := by
  have hh := Slice.scaled_shift design (x := |x|) (by simpa [design] using hx) |a|
  have he : s L |a| = s L a := by rw [s,s,div_pow,div_pow,sq_abs]
  simp only [design,sq_abs,he] at hh
  apply hh.trans
  unfold scale delta
  nlinarith [sq_abs (|a|-|x|),sq_nonneg (1000000*|(|a|-|x|)|-1/250000)]

theorem spill_bound {x y : ℝ} (h : |x|+|y| ≤ L) (a b : ℝ) :
    (spill a b)^2 ≤ 2*(delta x a+delta y b) := by
  unfold spill delta
  rcases le_total (|a|+|b|-L) 0 with ha|ha
  · rw [max_eq_right ha,zero_pow (by decide : 2 ≠ 0)]; positivity
  · rw [max_eq_left ha]
    have hk : |a|+|b|-L ≤ (|a|-|x|)+(|b|-|y|) := by linarith
    exact (pow_le_pow_left₀ ha hk 2).trans (by nlinarith [sq_nonneg ((|a|-|x|)-(|b|-|y|))])

theorem joint_lower {x y : ℝ} (h : |x|+|y| ≤ L) (z : Plane) :
    tilt*r L*(x^2+y^2)-1/5000-3*scale*(delta x z.1+delta y z.2) ≤ reward z := by
  have hx := scaled x z.1 (by linarith [abs_nonneg y])
  have hy := scaled y z.2 (by linarith [abs_nonneg x])
  unfold reward
  linarith [mul_le_mul_of_nonneg_left (spill_bound h z.1 z.2) scale_pos.le]

theorem integrable {J : Measure Plane} [IsFiniteMeasure J]
    (hi : Integrable (fun z => z.1^2) J) (hj : Integrable (fun z => z.2^2) J) :
    Integrable reward J := by
  have hk : Integrable (fun z : Plane => 7+2*scale*(z.1^2+z.2^2)) J :=
    (integrable_const _).add ((hi.add hj).const_mul _)
  apply hk.mono' continuous.aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  have hs : (spill z.1 z.2)^2 ≤ 2*(z.1^2+z.2^2) := by
    have hp := spill_bound (x := 0) (y := 0) (by simpa using pos.le) z.1 z.2
    simpa [delta] using hp
  rw [Real.norm_eq_abs,abs_le]
  unfold reward tilt
  constructor <;> linarith [(s_range L z.1).1,(s_range L z.2).1,(s_range L z.1).2,
    (s_range L z.2).2,mul_le_mul_of_nonneg_left hs scale_pos.le,
    mul_nonneg scale_pos.le (sq_nonneg (spill z.1 z.2)),
    mul_nonneg scale_pos.le (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2))]

theorem joint_integrable (ν : Pair) : Integrable reward (joint v₀ ν) := by
  have hx := smooth_square v₀ (first ν)
  have hy := smooth_square v₀ (second ν)
  rw [← first_law] at hx
  rw [← second_law] at hy
  exact integrable ((integrable_map_measure continuous_sq.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hx)
    ((integrable_map_measure continuous_sq.aestronglyMeasurable measurable_snd.aemeasurable).mp hy)

theorem conditional (z : Plane) (h : |z.1|+|z.2| ≤ L) :
    tilt*r L*(z.1^2+z.2^2)-1/2500 ≤ ∫ w, reward w ∂(noise v₀ ∥ₖ noise v₀) z := by
  rw [Kernel.parallelComp_apply]
  let ρ := (noise v₀ z.1).prod (noise v₀ z.2)
  let f (w : Plane) := delta z.1 w.1 + delta z.2 w.2
  obtain ⟨hi,h₁⟩ := shift_noise z.1
  obtain ⟨hj,h₂⟩ := shift_noise z.2
  have hk : Integrable f ρ := (hi.comp_fst _).add (hj.comp_snd _)
  have hs : (∫ w, f w ∂ρ) ≤ 2*(v₀:ℝ) := by
    unfold f ρ
    rw [integral_add (hi.comp_fst _) (hj.comp_snd _),integral_fun_fst,integral_fun_snd,
      probReal_univ,probReal_univ,one_smul,one_smul]
    linarith
  have hr : Integrable reward ρ :=
    integrable ((noise_square _ _).comp_fst _) ((noise_square _ _).comp_snd _)
  let a := tilt*r L*(z.1^2+z.2^2)-1/5000
  have hb := integral_mono ((integrable_const a).sub (hk.const_mul (3*scale))) hr (joint_lower h)
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const _) (hk.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hb
  change _ ≤ ∫ w, reward w ∂ρ
  have hv : (v₀:ℝ) = 1/100000000000000000 := by norm_num [Tilt.variance]
  rw [hv] at hs
  unfold a scale at hb
  linarith

open Expectation

theorem lower (ν : Pair) (h₁ : energy (first ν) = 1) (h₂ : energy (second ν) = 1)
    (ht : ∀ᵐ z ∂(ν.val : Measure Plane), |z.1|+|z.2| ≤ L) :
    tilt*r L*(1+1)-1/2500 ≤ ∫ w, reward w ∂joint v₀ ν := by
  have hp := OneSide.square (ν.val : Measure Plane) measurable_fst rfl h₁
  have hq := OneSide.square (ν.val : Measure Plane) measurable_snd rfl h₂
  have h := ((hp.add hq).scale (tilt*r L)).sub (constant (1/2500))
  have hi := joint_integrable ν
  rw [joint,Processing.integrate hi,← h.value]
  exact integral_mono_ae h.integrable (Processing.integrable_integral hi) (ht.mono conditional)

end Spencer.Asymptotic.DualTilt
