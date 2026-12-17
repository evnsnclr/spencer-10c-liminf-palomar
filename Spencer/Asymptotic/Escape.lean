module

public import Spencer.Asymptotic.Empirical
public import Spencer.Asymptotic.ProjectionCodes

@[expose] public section

/-!
# Cost of second moment at infinity for the actual ensemble

This proves the local rate for lost energy, including loss of all
energy at a point mass, using the integer projection directions.
-/

noncomputable section

open MeasureTheory Finset Real Filter
namespace Spencer.Asymptotic.Escape

open Spencer.Asymptotic.Uniform Spencer.Asymptotic.Tree Doubling ProjectionCodes
open Rotation Lottery Rate Weak Empirical

theorem cube (i : Index) (ω : (source i).Ω) {M a u : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) :
    hit (fun b => observe state i (ω,b)) {μ | capped M μ < 1-u^2-2/M} ≤
      exp (-(B (u^2) - (a/M + 2/a)) * speed i) := by
  classical
  rw [hit_eq_card]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hg := (source i).valid ω
  refine ProjectionCodes.count (order_pos i) hg hM ha hu hu' _ ?_
  intro b hb
  have h : capped M (state i.order ((source i).draw ω) b) < 1-u^2-2/M :=
    (mem_filter.mp hb).2
  rw [capped_state M (order_pos i) hg] at h
  exact h.le

theorem uniform (i : Index) {M a u : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) :
    P.mass i {μ | capped M μ < 1-u^2-2/M} ≤
      exp (-(B (u^2) - (a/M + 2/a)) * speed i) := by
  change hit (observe state i) _ ≤ _
  rw [hit,mean_prod]
  refine (mean_mono (fun ω => cube i ω hM ha hu hu')).trans_eq ?_
  exact mean_const _

theorem energy_nonneg (μ : Single) : 0 ≤ energy μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem local_rate (μ : Single) (r : ℝ) (hr : r < B (1-energy μ)) :
    Above P depthFilter speed r μ := by
  have he : energy μ ≤ 1 := (moment μ).2
  by_cases h : energy μ = 1
  · exact above_negative P μ (by simpa [h,B] using hr)
  obtain ⟨u,M,a,hu,hu',hM,ha,hcut,hgap⟩ :=
    parameters (sub_pos.mpr (lt_of_le_of_ne he h))
      (sub_le_self _ (energy_nonneg μ)) hr
  refine ⟨{x | capped M x < 1-u^2-2/M},
    isOpen_lt (continuous_capped M) continuous_const,?_,_,hgap,?_⟩
  · exact lt_of_le_of_lt (capped_le M μ) (by linarith)
  · exact Eventually.of_forall fun i => uniform i hM ha hu hu'

end Spencer.Asymptotic.Escape
