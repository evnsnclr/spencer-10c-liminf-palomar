module

public import Spencer.Global.BivarShape
public import Spencer.Global.BivarResidualTest
public import Spencer.Global.MovingData

@[expose] public section

/-! # The moving barrier certificate on [1/10,71/200] × [0,1] -/
namespace Spencer.Global.Bivar
open Set

theorem eval_const (c : ℤ) (u z : ℝ) : eval [[c]] u z = c := by
  simp [eval,ueval]

theorem eval_Vnum (v z : ℝ) : eval Vnum (coord v) z = 200*v := by
  norm_num [Vnum,eval,ueval,coord]
  ring

theorem eval_Lnum (u z : ℝ) : eval Lnum u z = eval Lnum u 0 :=
  eval_unused _ (by decide +kernel) u z

theorem eval_dxLnum (u z : ℝ) : eval (dx Lnum) u z = eval (dx Lnum) u 0 :=
  eval_unused _ (by decide +kernel) u z

set_option maxHeartbeats 1000000 in
theorem eval_rCalc (v z : ℝ) :
    eval rCalc (coord v) z = 10200 * D^2 *
      (v*L v*hv v z - v*z*Lp v*hz v z - L v*h v z -
        (hz v 0 + 1/5000)*(h v z - v) - v*(1 - h v z)*(hz v z + 2*z*hzz v z)) := by
  simp only [rCalc,eval_sub,eval_scale,eval_add,eval_mul,eval_shiftZ,eval_Vnum,
    eval_zzero,eval_curv,eval_const]
  rw [eval_Lnum,eval_dxLnum]
  unfold L Lp h hv hz hzz D
  push_cast
  ring

theorem residual (v : ℝ) (hvr : v ∈ Icc (1/10 : ℝ) (71/200))
    (z : ℝ) (hz' : z ∈ Icc (0 : ℝ) 1) :
    0 < v*L v*hv v z - v*z*Lp v*hz v z - L v*h v z -
        (hz v 0 + 1/5000)*(h v z - v) - v*(1 - h v z)*(hz v z + 2*z*hzz v z) := by
  have hu := coord_range v hvr
  have hpos := eval_rCalc_pos (coord v) z hu.1 hu.2 hz'.1 hz'.2
  rw [eval_rCalc] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem movingBounds : MovingBounds (1/10) (71/200) (1/5000) L Lp h hv hz hzz :=
  ⟨end_pos,Lp_neg,fun v _ => h_zero v,fun v _ => h_one v,hz_pos,curvature,residual⟩

end Spencer.Global.Bivar
