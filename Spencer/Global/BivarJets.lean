module

public import Spencer.Global.BivarCalculus
public import Spencer.Global.BivarData
public import Spencer.Global.MovingData
public import Spencer.Global.Jet

@[expose] public section

/-! # Second variations of the certified bivariate polynomials -/

open Filter Set Topology
noncomputable section
namespace Spencer.Global

namespace Bivar

theorem ueval_jet (p : U) {w : ℝ → ℝ} {a c : ℝ} (hw : Jet w a c) :
    Jet (fun t => ueval p (w t)) (ueval (ud p) (w 0) * a)
      (ueval (ud (ud p)) (w 0) * a^2 + ueval (ud p) (w 0) * c) :=
  hw.comp (Eventually.of_forall (hasDerivAt_ueval p)) (hasDerivAt_ueval (ud p) _)

theorem surface_eval (p : B) :
    SurfaceJet (eval p) (eval (dx p)) (eval (dz p)) (eval (dz (dz p))) := by
  intro u w a b c hu hw
  induction p with
  | nil =>
    simpa [eval,dx,dz] using Jet.const 0
  | cons q p ih =>
    refine ((ueval_jet q hw).add (hu.mul ih)).congr ?_ ?_
    · simp only [dz_cons,eval]
      ring
    · simp only [dx_cons,dz_cons,eval_add,eval,ueval]
      ring

/-- Any two rational arrays, evaluated at an affine time coordinate, have the
    required regularity. The signs of the coefficient scales are immaterial here. -/
theorem movingSmooth_eval (l p : B) (v₀ s d e : ℝ) :
    MovingSmooth
      (fun v => eval l ((v-v₀)/s) 0 / d)
      (fun v => eval (dx l) ((v-v₀)/s) 0 / d / s)
      (fun v z => eval p ((v-v₀)/s) z / e)
      (fun v z => eval (dx p) ((v-v₀)/s) z / e / s)
      (fun v z => eval (dz p) ((v-v₀)/s) z / e)
      (fun v z => eval (dz (dz p)) ((v-v₀)/s) z / e) := by
  have hlin (v : ℝ) : HasDerivAt (fun t => (t-v₀)/s) (1/s) v :=
    ((hasDerivAt_id' v).sub_const v₀).div_const s
  constructor
  · intro v
    convert ((hasDerivAt_eval_x l ((v-v₀)/s) 0).comp v (hlin v)).div_const d using 1 <;> try rfl
    ring
  · intro v
    exact (((hasDerivAt_eval_x (dx l) ((v-v₀)/s) 0).comp v
      (hlin v)).div_const d |>.div_const s).differentiableAt
  · exact ((continuous_eval p).comp
      (((continuous_fst.sub continuous_const).div_const s).prodMk continuous_snd)).div_const e
  · intro v z
    exact (hasDerivAt_eval_z p _ _).div_const e
  · intro v
    exact ((hasDerivAt_eval_x (dz p) ((v-v₀)/s) 0).comp v
      (hlin v) |>.div_const e).differentiableAt
  · intro u w a b c hu hw
    have hu' : Jet (fun t => (u t - v₀) / s) 0 (b / s) := by
      simpa using (hu.sub (Jet.const v₀)).div_const s
    exact ((surface_eval p _ _ _ _ _ hu' hw).div_const e).congr (by ring) (by ring)

theorem movingSmooth : MovingSmooth L Lp h hv hz hzz := by
  have q := movingSmooth_eval Lnum hnum (1/10) (51/200) D D
  simp only [div_div] at q
  exact q

end Bivar
end Spencer.Global
