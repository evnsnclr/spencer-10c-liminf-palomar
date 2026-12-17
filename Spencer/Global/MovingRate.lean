module

public import Spencer.Global.MovingBase
public import Spencer.Global.Jet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # A continuously varying positive scale for the moving barrier -/

open Filter Set Topology
noncomputable section
namespace Spencer.Global.Moving

/-- The denominator is clipped below away from the working interval. This gives
    a globally continuous integrand without changing the derivative on the interval. -/
def rate (lo hi δ : ℝ) (L : ℝ → ℝ) (hz : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  -(L v + hz v 0 + δ) / (max v (lo/2) * max (L v) (L hi/2))

def scale (lo hi δ : ℝ) (L : ℝ → ℝ) (hz : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.exp (∫ x in lo..v, rate lo hi δ L hz x)

variable {lo hi δ : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz : ℝ → ℝ → ℝ}

theorem scale_pos (v : ℝ) : 0 < scale lo hi δ L hz v := Real.exp_pos _

theorem rate_cont (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) :
    Continuous (rate lo hi δ L hz) := by
  unfold rate
  have hnum := ((cont_L s).add s.hz_diff.continuous).add (continuous_const (y := δ))
  exact hnum.neg.div ((continuous_id.max continuous_const).mul
    ((cont_L s).max continuous_const)) (fun v => (mul_pos
      (lt_of_lt_of_le (half_pos hlo) (le_max_right v _))
      (lt_of_lt_of_le (half_pos m.end_pos) (le_max_right (L v) _))).ne')

theorem rate_eventually (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v : ℝ} (hv' : v ∈ Icc lo hi) :
    rate lo hi δ L hz =ᶠ[𝓝 v] fun x => -(L x + hz x 0 + δ) / (x * L x) := by
  have hl : lo/2 < v := lt_of_lt_of_le (half_lt_self hlo) hv'.1
  have hL : L hi/2 < L v := lt_of_lt_of_le (half_lt_self m.end_pos)
    ((anti_L s m) hv' (right_mem_Icc.mpr (hv'.1.trans hv'.2)) hv'.2)
  filter_upwards [lt_mem_nhds hl, (cont_L s).continuousAt.eventually (lt_mem_nhds hL)]
    with x hx hx'
  simp only [rate, max_eq_left hx.le, max_eq_left hx'.le]

theorem rate_diff (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v : ℝ} (hv' : v ∈ Icc lo hi) :
    DifferentiableAt ℝ (rate lo hi δ L hz) v := by
  have hL := (s.L_deriv v).differentiableAt
  have hnum := (hL.add (s.hz_diff v)).add (differentiableAt_const (c := δ))
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (rate_eventually hlo s m hv')
  exact hnum.neg.div (differentiableAt_id.mul hL)
    (mul_pos (hlo.trans_le hv'.1) (pos_L s m hv')).ne'

theorem log_scale_deriv (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) (v : ℝ) :
    HasDerivAt (fun u => ∫ x in lo..u, rate lo hi δ L hz x) (rate lo hi δ L hz v) v := by
  have hc := rate_cont hlo s m
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem scale_cont (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz) :
    Continuous (scale lo hi δ L hz) :=
  continuous_iff_continuousAt.mpr fun v => (log_scale_deriv hlo s m v).exp.continuousAt

theorem scale_jet (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {u : ℝ → ℝ} {b : ℝ} (hu : Jet u 0 b) (hu0 : u 0 ∈ Icc lo hi) :
    Jet (fun t => scale lo hi δ L hz (u t)) 0
      (scale lo hi δ L hz (u 0) * (-(L (u 0) + hz (u 0) 0 + δ) / (u 0 * L (u 0))) * b) := by
  have hj := (hu.comp_zero (Eventually.of_forall (log_scale_deriv hlo s m))
    (rate_diff hlo s m hu0)).exp
  refine hj.congr (by simp) ?_
  rw [(rate_eventually hlo s m hu0).self_of_nhds]
  unfold scale
  ring

end Spencer.Global.Moving
