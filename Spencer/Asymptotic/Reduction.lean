module

public import Spencer.Asymptotic.Escape
public import Spencer.Asymptotic.Variational
public import Spencer.Asymptotic.Maximum

@[expose] public section

/-!
# Analytic reduction for the asymptotic sign discrepancy theorem

All compactness, local matching estimates, control of lost second
moment, matrix recursion and all-order transfer are instantiated. A
normalized power enters through its pointwise contraction and a
classification only for product pairs. The last estimate is a strict
inequality on measures supported on a triangle.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace Spencer.Asymptotic.Reduction

open Spencer.Asymptotic.Uniform Weak Rotation Empirical Variational Rate

structure Contractive (N : Single → ℝ) : Prop where
  normalized : ∀ μ, 0 < N μ ∧ N μ ≤ 1
  continuous : Continuous N
  compare : ∀ ν : Pair, ∀ d : ℝ, 0 ≤ d → Supports ν d →
    PowerLower (N (first ν)) (N (second ν)) (N (parent ν)) d
  equality : ∀ ν : Pair, ν.val = product ν →
    N (first ν) = N (second ν) → N (parent ν) = N (first ν) →
    energy (parent ν) ≤ N (parent ν)

theorem mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : B x ≤ B y := by
  rcases h.eq_or_lt with he|he
  · exact he ▸ le_rfl
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := B x))
    (ProjectionCodes.continuous_B.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio y)))
  filter_upwards [((lt_mem_nhds he).filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with z hz hz'
  exact (signRateMono hx hz ((show z < y from hz').trans_le hy)).le

/-- The probabilistic and matrix assumptions of the compact maximum principle
are now discharged. -/
theorem local_power {N : Single → ℝ} (hN : Contractive N) :
    ∀ μ : Single, ∀ r < B (1-N μ), Above P depthFilter speed r μ := by
  have hc : Continuous (potential N) :=
    ProjectionCodes.continuous_B.comp (continuous_const.sub hN.continuous)
  refine entropy_power_rate speed_tendsto N hN.normalized hc continuous_first
    continuous_second continuous_parent step (fun μ => energy μ ≤ N μ) ?_ ?_
  · intro ν r hr
    obtain ⟨d,hd,_,hc,hs⟩ := finite_cost hr
    refine ⟨d,hd,hc,hN.compare ν d hd hs,?_⟩
    intro he hz hp
    subst d
    exact hN.equality ν hs.independent he hp
  · intro μ hm r hr
    refine Escape.local_rate μ r (hr.trans_le ?_)
    exact mono (sub_nonneg.mpr (hN.normalized μ).2) (sub_le_sub_left hm 1)
      (sub_le_self _ (Escape.energy_nonneg μ))

def Face (C : ℝ) (ν : Pair) : Prop :=
  energy (first ν) = 1 ∧ energy (second ν) = 1 ∧
    ∀ᵐ z : Plane ∂(ν.val : Measure Plane), |z.1| + |z.2| ≤ Real.sqrt 2 * C

def Lower (F : Single → ℝ) : Prop :=
  ∀ μ : Single, ∀ r < F μ, Above P depthFilter speed r μ

theorem lower_limit {N : ℕ → Single → ℝ} (hN : ∀ n, Contractive (N n))
    {F : Single → ℝ} (ht : ∀ μ, Tendsto (fun n => B (1-N n μ)) atTop (𝓝 (F μ))) :
    Lower F := by
  intro μ r hr
  obtain ⟨n,hn⟩ := ((ht μ).eventually (lt_mem_nhds hr)).exists
  exact local_power (hN n) μ r hn

theorem rate_of_face {F : Single → ℝ} (hf : Lower F) {C L : ℝ} (hc : 0 ≤ C)
    (hface : ∀ ν, Face C ν → ∀ d, 0 ≤ d → Supports ν d →
      2*L < F (first ν) + F (second ν) + d) :
    ∀ μ, 1 ≤ capped C μ → Above P depthFilter speed L μ := by
  intro μ hμ
  have ht : Tendsto (fun i => 2*speed i) depthFilter atTop :=
    speed_tendsto.const_mul_atTop (by norm_num)
  rw [step,contraction ht continuous_parent]
  intro ν hν
  subst μ
  by_contra he
  obtain ⟨d,hd,_,hcond,hs⟩ := finite_cost he
  have hk := hface ν (triangle hc ν hμ) d hd hs
  let ε := (F (first ν) + F (second ν) + d - 2*L)/2
  have he' : 0 < ε := by unfold ε; linarith
  exact he ((hcond.add continuous_first continuous_second
    (hf (first ν) _ (sub_lt_self _ he')) (hf (second ν) _ (sub_lt_self _ he'))).weaken
    (by unfold ε; linarith))

theorem transfer_of_face {F : Single → ℝ} (hf : Lower F) {C δ : ℝ}
    (hc : 0 ≤ C) (hd : 0 < δ)
    (hface : ∀ ν, Face C ν → ∀ d, 0 ≤ d → Supports ν d →
      2*(Real.log 2 + δ) < F (first ν) + F (second ν) + d) :
    C < Filter.liminf Limit.signThreshold atTop :=
  transfer hc hd (rate_of_face hf hc hface)

end Spencer.Asymptotic.Reduction
