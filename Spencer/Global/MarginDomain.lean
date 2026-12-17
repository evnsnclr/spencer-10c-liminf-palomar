module

public import Spencer.Global.MarginCore

@[expose] public section

/-! # Closedness and local feasibility of the late-phase domain -/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.MarginData
open Margin

variable (m : MarginData) {lo hi v y : ℝ}

theorem cont_minus (c : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun x : ℝ × ℝ => (c - x.2) / √x.1) p :=
  (continuousAt_const.sub continuousAt_snd).div continuousAt_fst.sqrt (Real.sqrt_pos.mpr hp).ne'

theorem cont_plus (c : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun x : ℝ × ℝ => (c + x.2) / √x.1) p :=
  (continuousAt_const.add continuousAt_snd).div continuousAt_fst.sqrt (Real.sqrt_pos.mpr hp).ne'

theorem cont_P (c : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun x : ℝ × ℝ => m.P c x.1 x.2) p :=
  (m.continuous_phi.continuousAt.comp (cont_minus c hp)).add
    (m.continuous_phi.continuousAt.comp (cont_plus c hp))

theorem closed (c : ℝ) (hlo : 0 < lo) :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Icc lo hi ∧ m.OK c p.1 p.2} := by
  let s := {p : ℝ × ℝ | p.1 ∈ Icc lo hi}
  have hs : IsClosed s := isClosed_Icc.preimage continuous_fst
  have hp (p : ℝ × ℝ) (h : p ∈ s) : 0 < p.1 := hlo.trans_le h.1
  have hm : ContinuousOn (fun p : ℝ × ℝ => (c - p.2) / √p.1) s :=
    fun p h => (cont_minus c (hp p h)).continuousWithinAt
  have hu : ContinuousOn (fun p : ℝ × ℝ => (c + p.2) / √p.1) s :=
    fun p h => (cont_plus c (hp p h)).continuousWithinAt
  have hc : ContinuousOn (fun p : ℝ × ℝ => m.P c p.1 p.2) s :=
    fun p h => (m.cont_P c (hp p h)).continuousWithinAt
  have ha := hs.isClosed_le (continuousOn_const (c := a)) hm
  have hb := hs.isClosed_le (continuousOn_const (c := a)) hu
  have hP := hs.isClosed_le hc (continuousOn_const (c := 1))
  convert ha.inter (hb.inter hP) using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, s, OK]
  tauto

theorem cont_F (c : ℝ) (hlo : 0 < lo) :
    ContinuousOn (fun p : ℝ × ℝ => m.F c p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc lo hi ∧ m.OK c p.1 p.2} := by
  intro p hp
  have h : 0 < p.1 := hlo.trans_le hp.1.1
  exact (((m.cont_P c h).div continuousAt_fst h.ne').sub continuousAt_const).continuousWithinAt

theorem local_OK (c : ℝ) (hv : 0 < v) (h : m.OK c v y) (hfree : m.P c v y ≠ 1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (v,y), m.OK c p.1 p.2 := by
  have h₁ := (cont_minus c (p := (v,y)) hv).eventually (lt_mem_nhds (m.arg_strict h).1)
  have h₂ := (cont_plus c (p := (v,y)) hv).eventually (lt_mem_nhds (m.arg_strict h).2)
  have h₃ := (m.cont_P c (p := (v,y)) hv).eventually (gt_mem_nhds (h.2.2.lt_of_ne hfree))
  filter_upwards [h₁,h₂,h₃] with p hp₁ hp₂ hp₃
  exact ⟨le_of_lt hp₁, le_of_lt hp₂, le_of_lt hp₃⟩

end Spencer.Global.MarginData
