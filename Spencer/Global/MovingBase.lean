module

public import Spencer.Global.MovingData
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The moving interval and normalized row coordinate -/
open Set
noncomputable section
namespace Spencer.Global.Moving

variable {lo hi δ : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz : ℝ → ℝ → ℝ}

theorem cont_L (s : MovingSmooth L Lp h hv hz hzz) : Continuous L :=
  continuous_iff_continuousAt.mpr fun v => (s.L_deriv v).continuousAt

theorem anti_L (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) : AntitoneOn L (Icc lo hi) := by
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Icc lo hi) (cont_L s).continuousOn
  intro v hv'
  rw [(s.L_deriv v).deriv]
  exact m.Lp_neg v (interior_subset hv')

theorem pos_L (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v : ℝ} (hv' : v ∈ Icc lo hi) : 0 < L v := by
  exact lt_of_lt_of_le m.end_pos ((anti_L s m) hv' (right_mem_Icc.mpr (hv'.1.trans hv'.2)) hv'.2)

theorem mono_h (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v : ℝ} (hv' : v ∈ Icc lo hi) : MonotoneOn (h v) (Icc 0 1) := by
  apply StrictMonoOn.monotoneOn
  have hc : Continuous (h v) := continuous_iff_continuousAt.mpr
    fun z => (s.h_deriv v z).continuousAt
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn
  intro z hz'
  rw [(s.h_deriv v z).deriv]
  exact m.hz_pos v hv' z (interior_subset hz')

theorem range_h (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v z : ℝ} (hv' : v ∈ Icc lo hi) (hz' : z ∈ Icc (0 : ℝ) 1) :
    h v z ∈ Icc (0 : ℝ) 1 := by
  have hm := mono_h s m hv'
  constructor
  · rw [← m.h_zero v hv']
    exact hm (left_mem_Icc.mpr zero_le_one) hz' hz'.1
  · rw [← m.h_one v hv']
    exact hm hz' (right_mem_Icc.mpr zero_le_one) hz'.2

def frac (L : ℝ → ℝ) (v y : ℝ) := y^2 / L v

theorem range_frac (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v y : ℝ} (hv' : v ∈ Icc lo hi) (hy : y^2 ≤ L v) :
    frac L v y ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg y) (pos_L s m hv').le, (div_le_one (pos_L s m hv')).mpr hy⟩

end Spencer.Global.Moving
