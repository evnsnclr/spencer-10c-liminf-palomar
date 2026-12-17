module

public import Spencer.Global.MovingDeriv
public import Spencer.Global.Cap

@[expose] public section

/-! # The early phase of the all-order discrepancy proof

The polynomial certificate is separated from this variational argument.
The scale is the exponential of an integral. On z = y² / L(v), the potential
is the scale times h(v,z) − v. The domain expands as v decreases.
-/

open Filter Set Topology
noncomputable section
namespace Spencer.Global.Moving

variable {lo hi top δ : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz : ℝ → ℝ → ℝ}

theorem cont_potential (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc lo hi) :
    ContinuousAt (fun q : ℝ × ℝ => potential (scale lo hi δ L hz) L h q.1 q.2) p := by
  have hf : ContinuousAt (fun q : ℝ × ℝ => frac L q.1 q.2) p :=
    (continuous_snd.pow 2).continuousAt.div
      ((cont_L s).comp continuous_fst).continuousAt (pos_L s m hp).ne'
  have hh : ContinuousAt (fun q : ℝ × ℝ => h q.1 (frac L q.1 q.2)) p :=
    s.h_cont.continuousAt.comp (continuous_fst.continuousAt.prodMk_nhds hf)
  exact ((scale_cont hlo s m).comp continuous_fst).continuousAt.mul
    (hh.sub continuous_fst.continuousAt)

def barrier (hlo : 0 < lo) (htop : top ≤ hi) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) : Barrier lo top where
  ok v y := y^2 ≤ L v
  F := potential (scale lo hi δ L hz) L h
  closed := by
    have hc₁ : Continuous (fun p : ℝ × ℝ => p.2^2) := continuous_snd.pow 2
    have hc₂ : Continuous (fun p : ℝ × ℝ => L p.1) := (cont_L s).comp continuous_fst
    have h₁ : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc lo top} :=
      isClosed_Icc.preimage continuous_fst
    exact h₁.inter (isClosed_le hc₁ hc₂)
  cont := by
    intro p hp
    exact (cont_potential hlo s m ⟨hp.1.1,hp.1.2.trans htop⟩).continuousWithinAt
  down := by
    intro v w y hv' hw hwv hy
    exact hy.trans (anti_L s m ⟨hw.1,hw.2.trans htop⟩ ⟨hv'.1,hv'.2.trans htop⟩ hwv)
  D := D δ (scale lo hi δ L hz) L Lp h hv hz
  W := W (scale lo hi δ L hz) L hz hzz
  fixed v y := y^2 = L v
  pos := by
    intro v y hv' hy
    exact D_pos hlo s m ⟨hv'.1,hv'.2.trans htop⟩ hy (scale_pos v)
  local_ok := by
    intro v y hv' hy hf
    have hop : IsOpen {p : ℝ × ℝ | p.2^2 < L p.1} :=
      isOpen_lt (continuous_snd.pow 2) ((cont_L s).comp continuous_fst)
    filter_upwards [hop.mem_nhds (show (v,y) ∈ _ from lt_of_le_of_ne hy hf)]
      with p hp
    exact fun _ => le_of_lt hp
  support := by
    intro v y hv' hy
    exact support hlo s m ⟨hv'.1,hv'.2.trans htop⟩ y
  cap := by
    intro v θ hv' hθ
    have hu : v ∈ Icc lo hi := ⟨hv'.1,hv'.2.trans htop⟩
    have hB : 0 < scale lo hi δ L hz v := scale_pos v
    refine standardCaps (χ := fun y => h v (frac L v y)) hθ (inv_pos.mpr hB) ?_
    intro y hy
    have hr := range_h s m hu (range_frac s m hu hy)
    refine ⟨?_,hr.1,hr.2,(D_pos hlo s m hu hy hB).le,(gap hlo s m hu hy hB).le,?_⟩
    · unfold potential
      rw [inv_mul_cancel_left₀ hB.ne']
      ring
    · intro hf
      unfold frac
      rw [hf, div_self (pos_L s m hu).ne', m.h_one v hu]

theorem initial (hlo : 0 < lo) (htop : top ≤ hi) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) {v : ℝ} (hv' : v ∈ Icc lo top) :
    (barrier hlo htop s m).ok v 0 ∧ (barrier hlo htop s m).F v 0 < 0 := by
  have hvi : v ∈ Icc lo hi := ⟨hv'.1,hv'.2.trans htop⟩
  constructor
  · change (0 : ℝ)^2 ≤ L v
    simpa using (pos_L s m hvi).le
  · change potential (scale lo hi δ L hz) L h v 0 < 0
    unfold potential
    apply mul_neg_of_pos_of_neg (scale_pos v)
    rw [show frac L v 0 = 0 by simp [frac], m.h_zero v hvi]
    exact sub_neg.mpr (hlo.trans_le hv'.1)

/-- The average row-budget conclusion at a switching point. -/
theorem mean {n : ℕ} (hlo : 0 < lo) (htop : top ≤ hi) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) (v : ℝ) (y : Fin n → ℝ)
    (hneg : (∑ i, (barrier hlo htop s m).F v (y i)) < 0) :
    (∑ i, h v (frac L v (y i))) < (n : ℝ) * v := by
  change (∑ i, scale lo hi δ L hz v * (h v (frac L v (y i)) - v)) < 0 at hneg
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hneg
  exact sub_neg.mp (neg_of_mul_neg_right hneg (scale_pos v).le)

end Spencer.Global.Moving
