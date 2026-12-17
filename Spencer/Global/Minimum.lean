module

public import Spencer.Global.Trace
public import Spencer.Global.Jet
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Minimization under row barriers

The proof applies to any compact configuration set admitting the local
variations below. All derivatives are evaluated along actual paths.
-/

open Filter Set Topology Module Finset
noncomputable section
namespace Spencer.Global.Barrier

variable {lo hi : ℝ} (P : Barrier lo hi)
  {n : ℕ} {X : Type*} (H : Set X) (V : X → ℝ) (Y : X → Fin n → ℝ)

def feasible (x : X) : Prop :=
  x ∈ H ∧ V x ∈ Icc lo hi ∧ ∀ i, P.ok (V x) (Y x i)

def obj (x : X) : ℝ := ∑ i, P.F (V x) (Y x i)

theorem min_exists [TopologicalSpace X] (hH : IsCompact H) (hV : Continuous V)
    (hY : ∀ i, Continuous fun x => Y x i)
    (h0 : ∃ x, P.feasible H V Y x ∧ P.obj V Y x < 0) :
    ∃ x, P.feasible H V Y x ∧ P.obj V Y x < 0 ∧
      ∀ z, P.feasible H V Y z → P.obj V Y x ≤ P.obj V Y z := by
  let S := {x | P.feasible H V Y x}
  have hc : IsCompact S := by
    have he : S = H ∩ ((V ⁻¹' Icc lo hi) ∩
        ⋂ i, {x | V x ∈ Icc lo hi ∧ P.ok (V x) (Y x i)}) := by
      ext x
      simp only [S, feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter]
      exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun i => ⟨b,c i⟩⟩,fun ⟨a,b,c⟩ => ⟨a,b,fun i => (c i).2⟩⟩
    rw [he]
    apply hH.inter_right
    exact (isClosed_Icc.preimage hV).inter
      (isClosed_iInter fun i => P.closed.preimage (hV.prodMk (hY i)))
  have hf : ContinuousOn (P.obj V Y) S := by
    apply continuousOn_finsetSum
    intro i _
    exact P.cont.comp (hV.prodMk (hY i)).continuousOn fun x hx => ⟨hx.2.1, hx.2.2 i⟩
  obtain ⟨z,hz,hz'⟩ := h0
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ⟨z,hz⟩ hf
  exact ⟨x,hx,lt_of_le_of_lt (hm hz) hz',fun _ h => hm h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem no_min (hn : 0 < n) (x : X) (hx : P.feasible H V Y x)
    (hx' : P.obj V Y x < 0) (hm : ∀ z, P.feasible H V Y z → P.obj V Y x ≤ P.obj V Y z)
    (hlt : lo < V x) (g : E) (b : Fin n → E)
    (hq : 0 < (finrank ℝ E : ℝ) - 1 - n * V x)
    (hb : ∀ i, ‖b i‖ ^ 2 ≤ (finrank ℝ E : ℝ) - 1 - n * V x)
    (step : ∀ w : E, ∃ f : ℝ → X, f 0 = x ∧ (∀ᶠ t in 𝓝 0, f t ∈ H) ∧
      Jet (fun t => V (f t)) (inner ℝ g w) (-2 * ‖w‖ ^ 2) ∧
      ∀ i t, Y (f t) i = Y x i + t * inner ℝ (b i) w) :
    False := by
  apply P.trace_obstruction hn (V x) hx.2.1 (Y x) hx.2.2 hx' g b hq hb
  intro w hw hw'
  by_cases h0 : w = 0
  · simp [h0]
  obtain ⟨f,hf,hH,hJ,hY⟩ := step w
  rw [hw] at hJ
  have hM := hJ.localMax (mul_neg_of_neg_of_pos (by norm_num)
    (pow_pos (norm_pos_iff.mpr h0) 2))
  have hv : ∀ᶠ t in 𝓝 0, V (f t) ∈ Icc lo hi ∧ V (f t) ≤ V x := by
    have hl : lo < V (f 0) := by rwa [hf]
    filter_upwards [hJ.continuous.eventually (lt_mem_nhds hl), hM] with t ht hm'
    change V (f t) ≤ V (f 0) at hm'
    rw [hf] at hm'
    exact ⟨⟨le_of_lt ht, hm'.trans hx.2.1.2⟩,hm'⟩
  have hy (i : Fin n) : ∀ᶠ t in 𝓝 0, P.ok (V (f t)) (Y (f t) i) := by
    by_cases hfix : P.fixed (V x) (Y x i)
    · filter_upwards [hv] with t ht
      rw [hY, hw' i hfix, mul_zero, add_zero]
      exact P.down hx.2.1 ht.1 ht.2 (hx.2.2 i)
    have hct : Tendsto (fun t => (V (f t),Y x i + t * inner ℝ (b i) w))
        (𝓝 0) (𝓝 (V x,Y x i)) := by
      simpa only [hf,zero_mul,add_zero] using
        (hJ.continuous.tendsto.prodMk_nhds (Jet.affine (Y x i) (inner ℝ (b i) w)).continuous.tendsto)
    filter_upwards [hv, hct.eventually (P.local_ok hx.2.1 (hx.2.2 i) hfix)] with t ht ht'
    rw [hY]
    exact ht' ht.1
  have hs (i : Fin n) := P.support hx.2.1 (hx.2.2 i) (fun t => V (f t))
    (inner ℝ (b i) w) _ (by rw [hf]) hJ
  choose u p hu hu' hj using hs
  have hmin : IsLocalMin (fun t => ∑ i, u i t) 0 := by
    filter_upwards [hH,hv,eventually_all.mpr hy,eventually_all.mpr hu'] with t ht ht' htY hu''
    simp only [hu]
    exact (hm (f t) ⟨ht,ht'.1,htY⟩).trans
      (sum_le_sum fun i _ => by rw [hY]; exact hu'' i)
  have hpos := (Jet.sum hj).nonneg hmin
  simp only [sum_add_distrib, ← sum_mul] at hpos
  linarith

end Spencer.Global.Barrier
