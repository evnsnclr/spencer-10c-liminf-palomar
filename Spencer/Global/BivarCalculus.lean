module

public import Spencer.Global.Bivar
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # Derivatives of the finite power arrays used in the barrier certificate -/
noncomputable section
namespace Spencer.Global.Bivar

theorem hasDerivAt_ueval (p : U) (z : ℝ) :
    HasDerivAt (ueval p) (ueval (ud p) z) z := by
  induction p with
  | nil => simpa [ueval,ud] using hasDerivAt_const z (0 : ℝ)
  | cons a p ih =>
    simpa [ueval,ud,ueval_add] using
      (((hasDerivAt_id' z).fun_mul ih).const_add (a : ℝ))

theorem hasDerivAt_eval_x (p : B) (u z : ℝ) :
    HasDerivAt (fun x => eval p x z) (eval (dx p) u z) u := by
  induction p with
  | nil => simpa [eval,dx] using hasDerivAt_const u (0 : ℝ)
  | cons a p ih =>
    simpa [eval,dx_cons,eval_add,ueval] using
      (((hasDerivAt_id' u).fun_mul ih).const_add (ueval a z))

theorem hasDerivAt_eval_z (p : B) (u z : ℝ) :
    HasDerivAt (eval p u) (eval (dz p) u z) z := by
  induction p with
  | nil => simpa [eval,dz] using hasDerivAt_const z (0 : ℝ)
  | cons a p ih =>
    simpa [eval,dz_cons] using ((hasDerivAt_ueval a z).fun_add (ih.const_mul u))

theorem continuous_eval (p : B) : Continuous (fun t : ℝ × ℝ => eval p t.1 t.2) := by
  induction p with
  | nil => simpa [eval] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)))
  | cons a p ih =>
    have ha : Continuous (ueval a) := continuous_iff_continuousAt.mpr
      fun z => (hasDerivAt_ueval a z).continuousAt
    simp only [eval]
    exact (ha.comp continuous_snd).add (continuous_fst.mul ih)

end Spencer.Global.Bivar
