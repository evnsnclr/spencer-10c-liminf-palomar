module

public import Spencer.Global.BivarTests
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

/-! Endpoint values and derivative signs of the moving barrier. -/
namespace Spencer.Global.Bivar
open Set

theorem eval_one_zero (p : B) :
    eval p 1 0 = ((p.map (fun a => a.headD 0)).sum : ℤ) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval,ueval_zero,ih]

theorem eval_zero_zero (p : B) :
    eval p 0 0 = ((p.headD []).headD 0 : ℤ) := by
  cases p <;> simp [eval,ueval_zero]

theorem eval_unused (p : B) (hc : p.all (fun a => decide (a.length ≤ 1)) = true)
    (u z : ℝ) : eval p u z = eval p u 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [eval,eval,ih hc.2]
    have h : a.length ≤ 1 := hc.1
    cases a with
    | nil => rfl
    | cons c q =>
      have : q = [] := by simpa using h
      simp [this,ueval]

theorem eval_repl (n : ℕ) (u z : ℝ) : eval (List.replicate n [0]) u z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,eval,ueval,ih]

theorem coord_range (v : ℝ) (hv : v ∈ Icc (1/10 : ℝ) (71/200)) :
    coord v ∈ Icc (0 : ℝ) 1 := by
  unfold coord
  constructor <;> linarith [hv.1,hv.2]

theorem end_pos : 0 < L (71/200) := by
  have e : (Lnum.map (fun a => a.headD 0)).sum = 13570196 := by decide +kernel
  rw [L,show coord (71/200) = 1 by norm_num [coord],eval_one_zero,e]
  norm_num [D]

theorem start_eq : L (1/10) = 88864601296/100000000000 := by
  have e : (Lnum.headD []).headD 0 = 88864601296 := by decide +kernel
  rw [L,show coord (1/10) = 0 by norm_num [coord],eval_zero_zero,e]
  norm_num [D]

theorem h_zero (v : ℝ) : h v 0 = 0 := by
  have e : zzero hnum = List.replicate 17 [0] := by decide +kernel
  rw [h,← eval_zzero _ _ 0,e,eval_repl,zero_div]

theorem h_one (v : ℝ) : h v 1 = 1 := by
  have e : zones hnum = [100000000000] :: List.replicate 16 [0] := by decide +kernel
  rw [h,← eval_zones _ _ 0,e,eval,eval_repl]
  norm_num [ueval,D]

theorem Lp_neg (v : ℝ) (hv : v ∈ Icc (1/10 : ℝ) (71/200)) : Lp v < 0 := by
  have hv' := coord_range v hv
  have hpos := bcheck_unit _ Lp_check (coord v) 0 hv'.1 hv'.2 le_rfl zero_le_one
  rw [eval_scale] at hpos
  norm_num at hpos
  exact div_neg_of_neg_of_pos hpos (by norm_num [D])

theorem hz_pos (v : ℝ) (hv : v ∈ Icc (1/10 : ℝ) (71/200))
    (z : ℝ) (hz' : z ∈ Icc (0 : ℝ) 1) : 0 < hz v z := by
  have hv' := coord_range v hv
  have hpos := bcheck_unit _ hz_check (coord v) z hv'.1 hv'.2 hz'.1 hz'.2
  exact div_pos hpos (by norm_num [D])

theorem eval_curv (u z : ℝ) :
    eval curvNum u z = eval (dz hnum) u z + 2*z*eval (dz (dz hnum)) u z := by
  rw [curvNum,eval_add,eval_scale,eval_shiftZ]
  norm_num
  ring

theorem curvature (v : ℝ) (hvr : v ∈ Icc (1/10 : ℝ) (71/200))
    (z : ℝ) (hz' : z ∈ Icc (0 : ℝ) 1) : 0 < hz v z + 2*z*hzz v z := by
  have hv' := coord_range v hvr
  have hpos := bcheck_halves _ curvature_check₁ curvature_check₂ (coord v) z
    hv'.1 hv'.2 hz'.1 hz'.2
  rw [eval_curv] at hpos
  rw [hz,hzz,← mul_div_assoc,← add_div]
  exact div_pos hpos (by norm_num [D])

end Spencer.Global.Bivar
