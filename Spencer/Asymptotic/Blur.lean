module

public import Spencer.Asymptotic.Noise
public import Spencer.Asymptotic.Processing
public import Spencer.Asymptotic.Transport

@[expose] public section

/-!
# Positive smooth densities of bounded-second-moment laws

The density is continuous separately in the weak input law and the
output location. No uniform integrability assumption on the squares
of the input laws is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Spencer.Asymptotic.Blur

open Spencer.Asymptotic.Normal Rotation Weak Noise

variable {v : ℝ≥0}

def pairPDF (v : ℝ≥0) (x y : ℝ) :=
  (gaussianPDFReal x v y + gaussianPDFReal (-x) v y)/2

theorem continuous_pairPDF (v : ℝ≥0) :
    Continuous (fun z : ℝ × ℝ => pairPDF v z.1 z.2) :=
  ((density_continuous v).add ((density_continuous v).comp
    (continuous_fst.neg.prodMk continuous_snd))).div_const _

theorem pairPDF_pos (hv : 0 < v) (x y : ℝ) : 0 < pairPDF v x y :=
  div_pos (add_pos (gaussianPDFReal_pos _ _ _ hv.ne') (gaussianPDFReal_pos _ _ _ hv.ne'))
    zero_lt_two

theorem pairPDF_bound (hv : 0 < v) (x y : ℝ) : ‖pairPDF v x y‖ ≤ peak v := by
  rw [Real.norm_eq_abs,abs_of_pos (pairPDF_pos hv _ _)]
  unfold pairPDF
  linarith [density_le hv x y,density_le hv (-x) y]

theorem continuous_location (v : ℝ≥0) (y : ℝ) :
    Continuous (fun x => pairPDF v x y) := by
  simp only [pairPDF,density_formula]
  fun_prop

theorem continuous_target (v : ℝ≥0) (x : ℝ) :
    Continuous (pairPDF v x) := by
  unfold pairPDF
  simp only [density_formula]
  fun_prop

def pdf (v : ℝ≥0) (μ : Single) (y : ℝ) := ∫ x, pairPDF v x y ∂μ.val

theorem location_integrable (hv : 0 < v) (μ : Single) (y : ℝ) :
    Integrable (fun x => pairPDF v x y) μ.val :=
  (integrable_const (peak v)).mono' (continuous_location _ _).aestronglyMeasurable
    (Eventually.of_forall fun x => pairPDF_bound hv x y)

theorem pdf_pos (hv : 0 < v) (μ : Single) (y : ℝ) : 0 < pdf v μ y := by
  unfold pdf
  rw [integral_pos_iff_support_of_nonneg (fun x => (pairPDF_pos hv x y).le)
    (location_integrable hv μ y)]
  have hs : (Function.support fun x => pairPDF v x y) = Set.univ := by
    ext x
    simp [Function.mem_support,(pairPDF_pos hv x y).ne']
  simp [hs]

theorem pdf_le (hv : 0 < v) (μ : Single) (y : ℝ) : pdf v μ y ≤ peak v := by
  unfold pdf
  have h := norm_integral_le_of_norm_le_const (μ := (μ.val : Measure ℝ))
    (Eventually.of_forall fun x => pairPDF_bound hv x y)
  simpa [Real.norm_eq_abs,measureReal_def] using (Real.le_norm_self _).trans h

theorem pdf_continuous (hv : 0 < v) (μ : Single) : Continuous (pdf v μ) :=
  continuous_of_dominated (fun y => (continuous_location v y).aestronglyMeasurable)
    (fun y => Eventually.of_forall fun x => pairPDF_bound hv x y)
    (integrable_const (peak v)) (Eventually.of_forall (continuous_target _))

theorem pdf_weak (hv : 0 < v) (y : ℝ) :
    Continuous (fun μ => pdf v μ y) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => pairPDF v x y)
      (continuous_location v y) (peak v) (fun x => pairPDF_bound hv x y))).comp
    continuous_subtype_val

theorem noise_apply (hv : 0 < v) (x : ℝ) (s : Set ℝ) :
    noise v x s = ∫⁻ y in s, ENNReal.ofReal (pairPDF v x y) := by
  rw [Noise.apply,Measure.smul_apply,Measure.add_apply,
    gaussianReal_apply_eq_integral _ hv.ne',gaussianReal_apply_eq_integral _ hv.ne',
    ← ofReal_integral_eq_lintegral_ofReal,smul_eq_mul]
  · unfold pairPDF
    rw [integral_div,integral_add (integrable_gaussianPDFReal _ _).restrict
      (integrable_gaussianPDFReal _ _).restrict,ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_add (integral_nonneg (gaussianPDFReal_nonneg _ _))
        (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    simp [div_eq_mul_inv,mul_comm]
  · exact (((integrable_gaussianPDFReal _ _).add (integrable_gaussianPDFReal _ _)).div_const
      (2:ℝ)).restrict
  · exact Eventually.of_forall fun y => (pairPDF_pos hv x y).le

theorem smooth_eq (hv : 0 < v) (μ : Single) :
    smooth v μ = volume.withDensity (fun x => ENNReal.ofReal (pdf v μ x)) := by
  ext s hs
  rw [smooth,Measure.bind_apply hs (Kernel.aemeasurable _),withDensity_apply _ hs]
  simp_rw [noise_apply hv]
  rw [lintegral_lintegral_swap (continuous_pairPDF v).measurable.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro y
  exact (ofReal_integral_eq_lintegral_ofReal (location_integrable hv μ y)
    (Eventually.of_forall fun x => (pairPDF_pos hv x y).le)).symm

theorem integrate {E : Type*} [MeasurableSpace E] {ρ μ : Measure E} {p : E → ℝ}
    (hp : Measurable p) (hp' : ∀ x, 0 < p x)
    (he : μ = ρ.withDensity (fun x => ENNReal.ofReal (p x))) (f : E → ℝ) :
    (∫ x, f x ∂μ) = ∫ x, p x * f x ∂ρ := by
  rw [he,integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp' _).le]

theorem integrable {E : Type*} [MeasurableSpace E] {ρ μ : Measure E} {p : E → ℝ}
    (hp : Measurable p) (hp' : ∀ x, 0 < p x)
    (he : μ = ρ.withDensity (fun x => ENNReal.ofReal (p x))) {f : E → ℝ} :
    Integrable f μ ↔ Integrable (fun x => p x * f x) ρ := by
  rw [he,integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp' _).le]

theorem smooth_integral (hv : 0 < v) (μ : Single) (f : ℝ → ℝ) :
    (∫ y, f y ∂smooth v μ) = ∫ y, pdf v μ y * f y :=
  integrate (pdf_continuous hv μ).measurable (pdf_pos hv μ) (smooth_eq hv μ) _

theorem smooth_integrable (hv : 0 < v) (μ : Single) {f : ℝ → ℝ} :
    Integrable f (smooth v μ) ↔ Integrable (fun x => pdf v μ x * f x) :=
  integrable (pdf_continuous hv μ).measurable (pdf_pos hv μ) (smooth_eq hv μ)

theorem pdf_density (hv : 0 < v) (μ : Single) : Transport.Density (pdf v μ) := by
  refine ⟨pdf_pos hv μ, pdf_continuous hv μ, ?_⟩
  simpa using (smooth_integral hv μ (fun _ => 1)).symm

end Spencer.Asymptotic.Blur
