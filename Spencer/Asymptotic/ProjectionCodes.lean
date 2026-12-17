module

public import Spencer.Asymptotic.Doubling
public import Spencer.Asymptotic.Projection
public import Spencer.Asymptotic.Sparse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Directional bound for the sparse excess energy of a signing

At every positive order the estimate is uniform in the initial
Hadamard matrix and contains only explicit real parameters.
-/

noncomputable section

open Finset Real
namespace Spencer.Asymptotic.ProjectionCodes
open Hadamard Doubling Sparse
open scoped Matrix

variable {n : ℕ} {A : Mat n}

def normalized (A : Mat n) : Mat n := Matrix.of (fun i j => A i j / √(n : ℝ))

theorem gram (hn : 0 < n) (ha : Good A) :
    (normalized A)ᵀ * normalized A = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.transpose_apply,normalized,Matrix.of_apply,div_mul_div_comm,
    ← Finset.sum_div,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [ha.cols]
  split <;> simp [hn.ne']

theorem rows (hn : 0 < n) (ha : Good A) : orthogonalRows (normalized A) := by
  have hg := mul_eq_one_comm.mp (gram hn ha)
  intro i j
  have h := congrArg (fun M : Mat n => M i j) hg
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

theorem signing (A : Mat n) (b : Bits n) (i : Fin n) :
    signedSum (normalized A i) b = normRow A b i := by
  simp only [signedSum,normalized,Matrix.of_apply,normRow,row,signVal,
    Spencer.Asymptotic.Uniform.signs,div_mul_eq_mul_div,← Finset.sum_div]

set_option maxHeartbeats 600000 in
theorem count (hn : 0 < n) (ha : Good A) {M a u : ℝ}
    (hM : 0 < M) (ha' : 0 < a) (hu : 0 < u) (hu' : u < 1)
    (S : Finset (Bits n))
    (h : ∀ b ∈ S, (∑ i, min (normRow A b i ^ 2) (M^2)) / n ≤ 1-u^2-2/M) :
    (S.card : ℝ) / (2:ℝ)^n ≤ exp (-(B (u^2) - (a/M + 2/a)) * n) := by
  let W := light n (n/M)
  have hw (z : W) : 0 < normSq z.val := by
    have hz : z.val ∈ light n (n/M) := z.property
    unfold light at hz
    exact (mem_filter.mp hz).2.2
  have hc : (S.card : ℝ) ≤ (Fintype.card W : ℝ) * ((2 : ℝ)^n * exp (-n * B (u^2))) := by
    refine signNetBound hn (rows hn ha) (fun z : W => unit z.val)
      (fun z => unit_norm (hw z)) hu hu' S ?_
    intro b hb
    obtain ⟨z,hz,hz'⟩ := cover hM hu hn _ (norm_energy hn ha b) (h b hb)
    refine ⟨⟨z,hz⟩,?_⟩
    simp_rw [signing]
    exact hz'
  rw [Fintype.card_coe] at hc
  rw [div_le_iff₀ (by positivity)]
  refine hc.trans ((mul_le_mul_of_nonneg_right (light_card n (n/M) ha')
    (by positivity)).trans_eq ?_)
  rw [mul_left_comm,mul_comm ((2 : ℝ)^n), ← Real.exp_add]
  congr 2
  ring

open Filter Set Topology

theorem continuous_B : Continuous B :=
  ((Real.continuous_mul_log.comp (continuous_const.add Real.continuous_sqrt)).add
    (Real.continuous_mul_log.comp (continuous_const.sub Real.continuous_sqrt))).div_const 2

theorem select_bias {θ r : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1) (hr : r < B θ) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u^2 < θ ∧ r < B (u^2) := by
  have he : ∀ᶠ v in 𝓝[<] θ, 0 < v ∧ v < θ ∧ r < B v := by
    have hh : ∀ᶠ v in 𝓝 θ, r < B v := continuous_B.continuousAt.eventually
      (lt_mem_nhds hr)
    exact ((lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ v in 𝓝[<] θ, v < θ from self_mem_nhdsWithin).and (hh.filter_mono nhdsWithin_le_nhds))
  obtain ⟨v,hv,hv',hv''⟩ := he.exists
  refine ⟨√v,Real.sqrt_pos.mpr hv,?_,?_⟩
  · nlinarith [Real.sq_sqrt hv.le]
  · rw [Real.sq_sqrt hv.le]
    exact ⟨hv',hv''⟩

theorem parameters {θ r : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1) (hr : r < B θ) :
    ∃ u M a : ℝ, 0 < u ∧ u < 1 ∧ 0 < M ∧ 0 < a ∧
      1-θ < 1-u^2-2/M ∧ r < B (u^2) - (a/M + 2/a) := by
  obtain ⟨u,hu,hu',ht',hr'⟩ := select_bias ht ht' hr
  have small (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ M : ℝ in atTop, b / M < ε :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hε)
  obtain ⟨a,ha,ha'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (small 2 (sub_pos.mpr hr'))).exists
  obtain ⟨M,hM,hM',hM''⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((small 2 (sub_pos.mpr ht')).and (small a (sub_pos.mpr ha')))).exists
  exact ⟨u,M,a,hu,hu',hM,ha,by linarith,by linarith⟩

end Spencer.Asymptotic.ProjectionCodes
