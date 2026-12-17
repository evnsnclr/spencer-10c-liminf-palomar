module

public import Spencer.Asymptotic.Weak
public import Spencer.Asymptotic.Atomic
public import Spencer.Asymptotic.Doubling

@[expose] public section

/-!
# Marginals and the rotated parent on compact weak states

Only the absolute empirical values are needed. The two rotations are
continuous even at zero. The quadratic moment of the parent equals the
average of the marginal moments, whether or not mass escaped at infinity.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace Spencer.Asymptotic.Rotation

open Atomic Weak Doubling

theorem continuous_sq : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2

def first (ν : Pair) : Single :=
  ⟨push continuous_fst ν.val, by
    intro t ht
    rw [integral_push continuous_fst _ (continuous_sq.min (continuous_const (y := t)))]
    exact ν.property.1 t ht⟩

def second (ν : Pair) : Single :=
  ⟨push continuous_snd ν.val, by
    intro t ht
    rw [integral_push continuous_snd _ (continuous_sq.min (continuous_const (y := t)))]
    exact ν.property.2 t ht⟩

theorem continuous_first : Continuous first :=
  ((continuous_push continuous_fst).comp continuous_subtype_val).subtype_mk _

theorem continuous_second : Continuous second :=
  ((continuous_push continuous_snd).comp continuous_subtype_val).subtype_mk _

def plus (z : ℝ × ℝ) := |(z.1+z.2) / Real.sqrt 2|
def minus (z : ℝ × ℝ) := |(z.1-z.2) / Real.sqrt 2|

theorem continuous_plus : Continuous plus :=
  ((continuous_fst.add continuous_snd).div_const _).abs

theorem continuous_minus : Continuous minus :=
  ((continuous_fst.sub continuous_snd).div_const _).abs

def rotate (ν : Prob (ℝ × ℝ)) : Prob ℝ :=
  mix (push continuous_plus ν) (push continuous_minus ν)

theorem continuous_rotate : Continuous rotate :=
  continuous_mix.comp ((continuous_push continuous_plus).prodMk (continuous_push continuous_minus))

theorem rotate_integral (ν : Prob (ℝ × ℝ)) (F : ℝ →ᵇ ℝ) :
    (∫ x, F x ∂(rotate ν)) =
    ((∫ z, F (plus z) ∂ν) + ∫ z, F (minus z) ∂ν) / 2 := by
  unfold rotate
  rw [integral_mix (integrable_bcf F _) (integrable_bcf F _),integral_push _ _ F.continuous,
    integral_push _ _ F.continuous]

theorem squares (z : ℝ × ℝ) :
    plus z ^ 2 + minus z ^ 2 = z.1^2 + z.2^2 := by
  unfold plus minus
  rw [sq_abs,sq_abs,div_pow,div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem rotated_second_integrable (ν : Pair) {r : ℝ × ℝ → ℝ} (hr : Continuous r)
    (hle : ∀ z, r z ^ 2 ≤ z.1^2 + z.2^2) :
    Integrable (fun x : ℝ => x^2) (push hr ν.val) ∧
    Integrable (fun z => r z^2) ν.val := by
  have hi := (first_moment ν).1.add (second_moment ν).1
  have hj : Integrable (fun z => r z^2) ν.val :=
    hi.mono_nonneg (hr.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hle)
  exact ⟨(integrable_map_measure continuous_sq.aestronglyMeasurable
    hr.measurable.aemeasurable).mpr hj,hj⟩

theorem rotation_moment (ν : Pair) :
    Integrable (fun x : ℝ => x^2) (rotate ν.val) ∧
    (∫ x : ℝ, x^2 ∂(rotate ν.val)) =
      ((∫ z : ℝ × ℝ, z.1^2 ∂ν.val) + ∫ z : ℝ × ℝ, z.2^2 ∂ν.val) / 2 := by
  have p := rotated_second_integrable ν continuous_plus
    (fun z => by rw [← squares]; exact le_add_of_nonneg_right (sq_nonneg _))
  have q := rotated_second_integrable ν continuous_minus
    (fun z => by rw [← squares]; exact le_add_of_nonneg_left (sq_nonneg _))
  have h := (p.1.add_measure q.1).smul_measure
    (show (2 : ℝ≥0∞)⁻¹ ≠ ∞ by simp)
  refine ⟨h,?_⟩
  unfold rotate
  rw [integral_mix p.1 q.1, integral_push _ _ continuous_sq,
    integral_push _ _ continuous_sq,← integral_add p.2 q.2,
    ← integral_add (first_moment ν).1 (second_moment ν).1]
  simp_rw [squares]

def parent (ν : Pair) : Single :=
  ⟨rotate ν.val,by
    intro t ht
    have h := rotation_moment ν
    refine (integral_mono
      (integrable_clip continuous_sq sq_nonneg ht (rotate ν.val)) h.1
      (fun _ => min_le_left _ _)).trans ?_
    rw [h.2]
    linarith [(first_moment ν).2,(second_moment ν).2]⟩

theorem continuous_parent : Continuous parent :=
  (continuous_rotate.comp continuous_subtype_val).subtype_mk _

def energy (μ : Single) := ∫ x : ℝ, x^2 ∂μ.val

theorem energy_eq (ν : Pair) :
    energy (parent ν) = (energy (first ν) + energy (second ν)) / 2 := by
  unfold energy parent first second
  simp only [integral_push continuous_fst _ continuous_sq,
    integral_push continuous_snd _ continuous_sq]
  exact (rotation_moment ν).2

theorem full_children (ν : Pair) (h : 1 ≤ energy (parent ν)) :
    energy (first ν) = 1 ∧ energy (second ν) = 1 := by
  have hf : energy (first ν) ≤ 1 := (moment _).2
  have hg : energy (second ν) ≤ 1 := (moment _).2
  rw [energy_eq] at h
  constructor <;> linarith

def capped (C : ℝ) (μ : Single) := ∫ x : ℝ, min (x^2) (C^2) ∂μ.val

theorem continuous_capped (C : ℝ) : Continuous (capped C) :=
  (continuous_clip continuous_sq sq_nonneg (sq_nonneg C)).comp continuous_subtype_val

theorem capped_le (C : ℝ) (μ : Single) : capped C μ ≤ energy μ :=
  integral_mono (integrable_clip continuous_sq sq_nonneg (sq_nonneg C) μ.val)
    (moment μ).1 (fun _ => min_le_left _ _)

theorem capped_ae {C : ℝ} (μ : Single) (h : 1 ≤ capped C μ) :
    ∀ᵐ x : ℝ ∂(μ.val : Measure ℝ), x ^ 2 ≤ C ^ 2 := by
  have he : capped C μ = energy μ := le_antisymm (capped_le C μ)
    ((moment μ).2.trans h)
  have hh := (integral_eq_iff_of_ae_le
    (integrable_clip continuous_sq sq_nonneg (sq_nonneg C) μ.val)
    (moment μ).1 (Filter.Eventually.of_forall (fun x => min_le_left _ _))).mp he
  exact hh.mono fun x hx => min_eq_left_iff.mp hx

theorem parent_ae (ν : Pair) {p : ℝ → Prop} (h : ∀ᵐ x ∂((parent ν).val : Measure ℝ), p x) :
    ∀ᵐ z ∂(ν.val : Measure (ℝ × ℝ)), p (plus z) ∧ p (minus z) := by
  change ∀ᵐ x ∂((2 : ℝ≥0∞)⁻¹ •
    ((push continuous_plus ν.val : Measure ℝ) + (push continuous_minus ν.val : Measure ℝ))), p x at h
  rw [Measure.ae_ennreal_smul_measure_iff (by simp),ae_add_measure_iff] at h
  exact (ae_of_ae_map continuous_plus.measurable.aemeasurable h.1).and
    (ae_of_ae_map continuous_minus.measurable.aemeasurable h.2)

theorem two_sides {C : ℝ} (hc : 0 ≤ C) (x y : ℝ)
    (hp : plus (x,y)^2 ≤ C^2) (hm : minus (x,y)^2 ≤ C^2) :
    |x| + |y| ≤ Real.sqrt 2 * C := by
  have hq : 0 < Real.sqrt 2 := by positivity
  have h₁ : |x+y| ≤ Real.sqrt 2 * C := by
    have h : plus (x,y) ≤ C := by nlinarith
    simpa [plus, abs_div, abs_of_pos hq,div_le_iff₀ hq,mul_comm C] using h
  have h₂ : |x-y| ≤ Real.sqrt 2 * C := by
    have h : minus (x,y) ≤ C := by nlinarith
    simpa [minus, abs_div, abs_of_pos hq,div_le_iff₀ hq,mul_comm C] using h
  rw [abs_le] at h₁ h₂
  rcases le_total x 0 with h|h <;> rcases le_total y 0 with k|k <;>
    simp only [abs_of_nonneg,abs_of_nonpos,h,k] <;> linarith

theorem triangle {C : ℝ} (hc : 0 ≤ C) (ν : Pair) (h : 1 ≤ capped C (parent ν)) :
    energy (first ν) = 1 ∧ energy (second ν) = 1 ∧
      ∀ᵐ z : ℝ × ℝ ∂(ν.val : Measure (ℝ × ℝ)), |z.1| + |z.2| ≤ Real.sqrt 2 * C := by
  have hp := full_children ν (h.trans (capped_le C _))
  refine ⟨hp.1,hp.2,?_⟩
  exact (parent_ae ν (capped_ae (parent ν) h)).mono
    fun z hz => two_sides hc z.1 z.2 hz.1 hz.2

end Spencer.Asymptotic.Rotation
