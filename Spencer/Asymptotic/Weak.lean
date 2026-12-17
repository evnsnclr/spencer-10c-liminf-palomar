module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Compact weak state spaces with second moment loss

The bounds are required at every finite cap. Therefore they define a
closed set for weak convergence and do not rule out loss of second moment
at infinity. Tightness follows by applying Markov at a single large cap.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction
namespace Spencer.Asymptotic.Weak

abbrev Prob (E : Type*) [MeasurableSpace E] := ProbabilityMeasure E

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {f : E → ℝ} {c : ℝ}

def clip (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hc : 0 ≤ c) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) c)
    (hf.min continuous_const) c (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp _) hc)]
      exact min_le_right _ _)

theorem continuous_clip (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hc : 0 ≤ c) :
    Continuous (fun μ : Prob E => ∫ x, min (f x) c ∂μ) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clip hf hp hc)

theorem integrable_clip (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (μ : Prob E) : Integrable (fun x => min (f x) c) μ :=
  BoundedContinuousFunction.integrable (μ : Measure E) (clip hf hp hc)

theorem closed_budget (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (a : ℝ) :
    IsClosed {μ : Prob E | ∀ t : ℝ, 0 ≤ t → (∫ x, min (f x) t ∂μ) ≤ a} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun ht =>
    isClosed_le (continuous_clip hf hp ht) continuous_const

theorem tight_budget {S : Set (Prob E)} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hk : ∀ t : ℝ, 0 ≤ t → IsCompact {x | f x ≤ t})
    (h : ∀ μ ∈ S, ∀ t : ℝ, 0 ≤ t → (∫ x, min (f x) t ∂μ) ≤ 2) :
    IsTightMeasureSet {((μ : Prob E) : Measure E) | μ ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ => he.symm ▸ le_top⟩
  have hε' := ENNReal.toReal_pos hε.ne' he
  let t := 2 / ε.toReal
  have ht : 0 < t := by unfold t; positivity
  refine ⟨_,hk t ht.le,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hm : {x | f x ≤ t}ᶜ ⊆ {x | t ≤ min (f x) t} :=
    fun x hx => le_min (le_of_not_ge (show ¬ f x ≤ t from hx)) le_rfl
  refine (measure_mono (μ := (μ : Measure E)) hm).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he, ← mul_le_mul_iff_right₀ ht]
  have ht' : t * ε.toReal = 2 := div_mul_cancel₀ _ hε'.ne'
  rw [ht']
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => le_min (hp x) ht.le))
    (integrable_clip hf hp ht.le μ) t).trans (h μ hμ _ ht.le)

theorem compact_budget [T2Space E] {S : Set (Prob E)} (hs : IsClosed S)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hk : ∀ t : ℝ, 0 ≤ t → IsCompact {x | f x ≤ t})
    (h : ∀ μ ∈ S, ∀ t : ℝ, 0 ≤ t → (∫ x, min (f x) t ∂μ) ≤ 2) :
    IsCompact S := by
  have hc := isCompact_closure_of_isTightMeasureSet (S := S) (tight_budget hf hp hk h)
  rwa [hs.closure_eq] at hc

def SingleSet : Set (Prob ℝ) :=
  {μ | ∀ t : ℝ, 0 ≤ t → (∫ x, min (x^2) t ∂μ) ≤ 1}

def PairSet : Set (Prob (ℝ × ℝ)) :=
  {μ | (∀ t : ℝ, 0 ≤ t → (∫ x : ℝ × ℝ, min (x.1^2) t ∂μ) ≤ 1) ∧
       (∀ t : ℝ, 0 ≤ t → (∫ x : ℝ × ℝ, min (x.2^2) t ∂μ) ≤ 1)}

abbrev Single := ↥SingleSet
abbrev Pair := ↥PairSet

theorem compact_single : IsCompact SingleSet := by
  have hf : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  refine compact_budget (closed_budget hf sq_nonneg _) hf sq_nonneg ?_ ?_
  · intro t _
    refine (isCompact_Icc (a := -(t+1)) (b := t+1)).of_isClosed_subset
      (isClosed_le hf continuous_const) ?_
    intro x hx
    change x^2 ≤ t at hx
    exact ⟨by nlinarith [sq_nonneg (x+1/2)],by nlinarith [sq_nonneg (x-1/2)]⟩
  · intro μ hμ t ht
    exact (hμ t ht).trans (by norm_num)

theorem compact_pair : IsCompact PairSet := by
  have hf : Continuous (fun x : ℝ × ℝ => x.1^2) := continuous_fst.pow 2
  have hg : Continuous (fun x : ℝ × ℝ => x.2^2) := continuous_snd.pow 2
  have hf' (x : ℝ × ℝ) := sq_nonneg x.1
  have hg' (x : ℝ × ℝ) := sq_nonneg x.2
  have hfg (x : ℝ × ℝ) := add_nonneg (hf' x) (hg' x)
  refine compact_budget ((closed_budget hf hf' 1).inter (closed_budget hg hg' 1))
    (hf.add hg) hfg ?_ ?_
  · intro t _
    have hk := isCompact_Icc (a := -(t+1)) (b := t+1)
    refine (hk.prod hk).of_isClosed_subset (isClosed_le (hf.add hg) continuous_const) ?_
    intro x hx
    change x.1^2 + x.2^2 ≤ t at hx
    have h (y : ℝ) (hy : y^2 ≤ t) : y ∈ Set.Icc (-(t+1)) (t+1) :=
      ⟨by nlinarith [sq_nonneg (y+1/2)],by nlinarith [sq_nonneg (y-1/2)]⟩
    exact ⟨h _ (by nlinarith [hg' x]), h _ (by nlinarith [hf' x])⟩
  · intro μ hμ t ht
    have hi := integrable_clip hf hf' ht μ
    have hj := integrable_clip hg hg' ht μ
    refine (integral_mono (integrable_clip (hf.add hg) hfg ht μ) (hi.add hj) ?_).trans ?_
    · intro x
      change min (x.1^2+x.2^2) t ≤ min (x.1^2) t + min (x.2^2) t
      rcases le_total (x.1^2) t with h|h <;>
        rcases le_total (x.2^2) t with k|k <;>
        simp only [min_eq_left,min_eq_right,h,k] <;>
        linarith [min_le_left (x.1^2+x.2^2) t,min_le_right (x.1^2+x.2^2) t,hf' x,hg' x]
    · simp only [Pi.add_apply]
      rw [integral_add hi hj]
      exact (add_le_add (hμ.1 t ht) (hμ.2 t ht)).trans (by norm_num)

instance singleCompact : CompactSpace Single := isCompact_iff_compactSpace.mp compact_single
instance pairCompact : CompactSpace Pair := isCompact_iff_compactSpace.mp compact_pair

/-- All finite caps imply the actual untruncated expectation bound. -/
theorem remove_clip (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (μ : Prob E)
    (h : ∀ t : ℝ, 0 ≤ t → (∫ x, min (f x) t ∂μ) ≤ 1) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 := by
  let g (n : ℕ) (x : E) := ENNReal.ofReal (min (f x) n)
  have gm (n : ℕ) : Measurable (g n) :=
    (hf.min continuous_const).measurable.ennreal_ofReal
  have go : Monotone g := fun i j hij x =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  have ge (x : E) : ENNReal.ofReal (f x) = ⨆ n, g n x := by
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_gt (f x)
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le))
    · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hi : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ 1 := by
    simp_rw [ge]
    rw [lintegral_iSup gm go]
    refine iSup_le fun n => ?_
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_clip hf hp (Nat.cast_nonneg n) μ)
      (Eventually.of_forall fun x => le_min (hp x) (Nat.cast_nonneg n))]
    exact (ENNReal.ofReal_le_ofReal (h n (Nat.cast_nonneg n))).trans_eq ENNReal.ofReal_one
  have hnn : 0 ≤ᵐ[(μ : Measure E)] f := Eventually.of_forall hp
  have hi' : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (hi.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hi',?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hnn] at hi
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (hi.trans_eq ENNReal.ofReal_one.symm)

theorem moment (μ : Single) :
    Integrable (fun x : ℝ => x^2) μ.val ∧ (∫ x : ℝ, x^2 ∂μ.val) ≤ 1 :=
  remove_clip (continuous_id.pow 2) sq_nonneg μ.val μ.property

theorem first_moment (ν : Pair) :
    Integrable (fun x : ℝ × ℝ => x.1^2) ν.val ∧ (∫ x : ℝ × ℝ, x.1^2 ∂ν.val) ≤ 1 :=
  remove_clip (continuous_fst.pow 2) (fun _ => sq_nonneg _) ν.val ν.property.1

theorem second_moment (ν : Pair) :
    Integrable (fun x : ℝ × ℝ => x.2^2) ν.val ∧ (∫ x : ℝ × ℝ, x.2^2 ∂ν.val) ≤ 1 :=
  remove_clip (continuous_snd.pow 2) (fun _ => sq_nonneg _) ν.val ν.property.2

end Spencer.Asymptotic.Weak
