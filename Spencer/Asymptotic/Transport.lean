module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section

/-!
# Monotone transport on the line

Two positive continuous probability densities admit a strictly increasing
bijection with derivative given by their density ratio. This is the
one-dimensional input for the geometric integral inequality.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Spencer.Asymptotic.Transport

structure Density (f : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < f x
  continuous : Continuous f
  total : ∫ x, f x = 1

variable {f g : ℝ → ℝ}

theorem Density.integrable (h : Density f) : Integrable f := integrable_of_integral_eq_one h.total

def cumulative (f : ℝ → ℝ) (x : ℝ) := ∫ y in Iic x, f y

theorem Density.derivative (h : Density f) (x : ℝ) :
    HasDerivAt (cumulative f) (f x) x := by
  have he : cumulative f = fun y => (∫ z in (0:ℝ)..y, f z) + cumulative f 0 := by
    funext y
    unfold cumulative
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      h.integrable.integrableOn h.integrable.integrableOn))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right
    (h.continuous.intervalIntegrable _ _) (h.continuous.stronglyMeasurableAtFilter _ _)
    h.continuous.continuousAt).add_const _

theorem Density.strict (h : Density f) : StrictMono (cumulative f) := by
  refine strictMono_of_deriv_pos ?_
  intro x
  rw [(h.derivative x).deriv]
  exact h.positive x

theorem Density.continuous_cdf (h : Density f) : Continuous (cumulative f) :=
  continuous_iff_continuousAt.mpr fun x => (h.derivative x).continuousAt

theorem left_limit (f : ℝ → ℝ) : Tendsto (cumulative f) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

theorem Density.right_limit (h : Density f) : Tendsto (cumulative f) atTop (𝓝 1) := by
  rw [← h.total]
  exact (aecover_Iic (μ := volume) tendsto_id).integral_tendsto_of_countably_generated h.integrable

theorem Density.inside (h : Density f) (x : ℝ) : cumulative f x ∈ Ioo (0:ℝ) 1 := by
  have h₁ (a : ℝ) : 0 ≤ cumulative f a :=
    integral_nonneg fun _ => (h.positive _).le
  have h₂ (a : ℝ) : cumulative f a ≤ 1 :=
    (setIntegral_le_integral h.integrable
      (Eventually.of_forall fun _ => (h.positive _).le)).trans_eq h.total
  exact ⟨(h₁ _).trans_lt (h.strict (sub_one_lt _)),(h.strict (lt_add_one _)).trans_le (h₂ _)⟩

theorem Density.onto (h : Density f) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ x, cumulative f x = y := by
  obtain ⟨a,ha⟩ := ((left_limit f).eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨b,hb⟩ := (h.right_limit.eventually (lt_mem_nhds hy.2)).exists
  exact intermediate_value_univ a b h.continuous_cdf ⟨ha.le,hb.le⟩

theorem exists_transport (hf : Density f) (hg : Density g) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ Function.Surjective T ∧
      ∀ x, HasDerivAt T (f x / g (T x)) x := by
  let T (x : ℝ) := Classical.choose (hg.onto (hf.inside x))
  have hT (x : ℝ) : cumulative g (T x) = cumulative f x :=
    Classical.choose_spec (hg.onto (hf.inside x))
  have ht : StrictMono T := by
    intro x y hxy
    apply hg.strict.lt_iff_lt.mp
    rw [hT,hT]
    exact hf.strict hxy
  have hs : Function.Surjective T := by
    intro y
    obtain ⟨x,hx⟩ := hf.onto (hg.inside y)
    exact ⟨x,hg.strict.injective ((hT x).trans hx)⟩
  have hc := ht.monotone.continuous_of_surjective hs
  refine ⟨T,ht,hs,fun x => ?_⟩
  exact (hg.derivative (T x)).of_comp_left hc.continuousAt (hf.derivative x)
    (hg.positive _).ne' (Eventually.of_forall hT)

end Spencer.Asymptotic.Transport
