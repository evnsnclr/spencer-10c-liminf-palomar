module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Bounded continuous approximations for exponential tests

One finite control measure can be a sum of several laws. The
subsequence converges simultaneously almost everywhere for every
summand. Truncation of real values is continuous and preserves the
bound on the target.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction Topology
namespace Spencer.Asymptotic.Approx

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
  [NormalSpace E] {μ : Measure E}

theorem sequence [μ.WeaklyRegular] {f : E → ℝ} (hf : Integrable f μ) :
    ∃ g : ℕ → E →ᵇ ℝ, ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨u,_,up,ul⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have hm := memLp_one_iff_integrable.mpr hf
  choose g hg _ using fun n =>
    hm.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top (up n).1.ne'
  have ht : TendstoInMeasure μ (fun n => ⇑(g n)) atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ul
      (fun _ => bot_le) (fun n => by rw [eLpNorm_sub_comm]; exact hg n)
  obtain ⟨ns,_,h⟩ := ht.exists_seq_tendsto_ae
  exact ⟨fun n => g (ns n),h⟩

def truncate {M : ℝ} (hM : 0 ≤ M) (x : ℝ) := (projIcc (-M) M (neg_le_self hM) x : ℝ)

theorem continuous_truncate {M : ℝ} (hM : 0 ≤ M) : Continuous (truncate hM) :=
  continuous_subtype_val.comp continuous_projIcc

theorem abs_truncate {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncate hM x| ≤ M :=
  abs_le.mpr (projIcc (-M) M (neg_le_self hM) x).property

theorem truncate_eq {M : ℝ} (hM : 0 ≤ M) {x : ℝ} (h : |x| ≤ M) :
    truncate hM x = x := by
  unfold truncate
  rw [Set.projIcc_of_mem _ (abs_le.mp h)]

theorem bounded_sequence [μ.WeaklyRegular] {f : E → ℝ} (hf : Integrable f μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    ∃ g : ℕ → E →ᵇ ℝ, (∀ n x, |g n x| ≤ M) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨w,hw⟩ := sequence hf
  let g (n : ℕ) : E →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => truncate hM (w n x))
      ((continuous_truncate hM).comp (w n).continuous) M
      (fun x => by rw [Real.norm_eq_abs]; exact abs_truncate hM _)
  refine ⟨g,fun _ _ => abs_truncate hM _,?_⟩
  apply hw.mono
  intro x hx
  have h := ((continuous_truncate hM).tendsto _).comp hx
  rw [truncate_eq hM (hb x)] at h
  exact h

variable {ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [(μ + ν).WeaklyRegular] {d : ℝ}

def Expr (μ ν : Measure E) (f : E → ℝ) :=
  (∫ x, f x ∂μ) - ((∫ x, Real.exp (f x) ∂ν) - 1)

theorem bounded (hd : ∀ T : E →ᵇ ℝ, Expr μ ν T ≤ d)
    {f : E → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    Expr μ ν f ≤ d := by
  have hi : Integrable f (μ + ν) :=
    (integrable_const M).mono' hf.aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hb x))
  obtain ⟨g,hg,ht⟩ := bounded_sequence hi hM hb
  rw [ae_add_measure_iff] at ht
  have h₁ : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (g n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg n x)
      ht.1
  have h₂ : Tendsto (fun n => ∫ x, Real.exp (g n x) ∂ν) atTop
      (𝓝 (∫ x, Real.exp (f x) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp M)
      (fun n => (g n).continuous.rexp.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg n x))
    · exact ht.2.mono fun x hx => Real.continuous_exp.continuousAt.tendsto.comp hx
  exact le_of_tendsto (h₁.sub (h₂.sub (tendsto_const_nhds (x := 1))))
    (Eventually.of_forall fun n => hd (g n))

theorem truncate_dom {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncate hM x| ≤ |x| := by
  rw [abs_le]
  unfold truncate
  rw [Set.coe_projIcc]
  exact ⟨le_max_of_le_right (le_min
      ((neg_nonpos.mpr (abs_nonneg x)).trans hM) (neg_abs_le x)),
    max_le ((neg_nonpos.mpr hM).trans (abs_nonneg _))
      ((min_le_right _ _).trans (le_abs_self _))⟩

theorem exp_truncate_dom {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    Real.exp (truncate hM x) ≤ Real.exp x + 1 := by
  unfold truncate
  rw [Set.coe_projIcc]
  rcases le_total x 0 with h|h
  · exact (Real.exp_le_one_iff.mpr
      (max_le (neg_nonpos.mpr hM) ((min_le_right _ _).trans h))).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr
      (max_le ((neg_nonpos.mpr hM).trans h) (min_le_right _ _))).trans
      (le_add_of_nonneg_right zero_le_one)

theorem comparison (hd : ∀ T : E →ᵇ ℝ, Expr μ ν T ≤ d)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) ν) :
    Expr μ ν f ≤ d := by
  let g (n : ℕ) (x : E) := truncate (Nat.cast_nonneg n) (f x)
  have hg (n : ℕ) : Measurable (g n) :=
    (continuous_truncate (Nat.cast_nonneg n)).measurable.comp hf
  have ht (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |f x|)] with n hn
    exact (truncate_eq (Nat.cast_nonneg n) hn).symm
  have h₁ : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => (hg n).aestronglyMeasurable) hi.abs
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact truncate_dom (Nat.cast_nonneg n) _) (Eventually.of_forall ht)
  have h₂ : Tendsto (fun n => ∫ x, Real.exp (g n x) ∂ν) atTop
      (𝓝 (∫ x, Real.exp (f x) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (f x) + 1)
      (fun n => (Real.continuous_exp.measurable.comp (hg n)).aestronglyMeasurable)
      (he.add (integrable_const 1)) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => Real.continuous_exp.continuousAt.tendsto.comp (ht x))
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact exp_truncate_dom (Nat.cast_nonneg n) _
  exact le_of_tendsto (h₁.sub (h₂.sub (tendsto_const_nhds (x := 1))))
    (Eventually.of_forall fun n => bounded hd (hg n) (Nat.cast_nonneg n)
      (fun x => abs_truncate (Nat.cast_nonneg n) (f x)))

theorem tangent_zero {a b : ℝ}
    (h : ∀ t : ℝ, a * t - b * (Real.exp t - 1) ≤ 0) : a = b := by
  let f (t : ℝ) := a * t - b * (Real.exp t - 1)
  have hm : IsLocalMax f 0 := by
    apply Eventually.of_forall
    intro t
    change f t ≤ f 0
    simpa [f] using h t
  have hd : HasDerivAt f (a-b) 0 := by
    simpa [f,Pi.sub_def] using!
      (((hasDerivAt_id' (0 : ℝ)).const_mul a).sub
        (((Real.hasDerivAt_exp 0).sub_const 1).const_mul b))
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

omit [TopologicalSpace E] [BorelSpace E] [NormalSpace E] [IsFiniteMeasure μ]
  [(μ + ν).WeaklyRegular] in
theorem indicator_expr [IsProbabilityMeasure ν] {s : Set E} (hs : MeasurableSet s) (t : ℝ) :
    Expr μ ν (s.indicator (fun _ => t)) = μ.real s * t - ν.real s * (Real.exp t - 1) := by
  have he (x : E) : Real.exp (s.indicator (fun _ => t) x) =
      s.indicator (fun _ => Real.exp t - 1) x + 1 := by
    by_cases h : x ∈ s <;> simp [h]
  unfold Expr
  simp_rw [he]
  rw [integral_add ((integrable_const _).indicator hs) (integrable_const _),
    integral_indicator_const _ hs,integral_indicator_const _ hs]
  simp [smul_eq_mul,measureReal_def]

theorem equal_of_zero [IsProbabilityMeasure ν]
    (hd : ∀ T : E →ᵇ ℝ, Expr μ ν T ≤ 0) : μ = ν := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply tangent_zero
  intro t
  change μ.real s * t - ν.real s * (Real.exp t - 1) ≤ 0
  rw [← indicator_expr hs t]
  apply bounded hd (measurable_const.indicator hs) (abs_nonneg t)
  intro x
  by_cases h : x ∈ s <;> simp [h]

end Spencer.Asymptotic.Approx
