module

public import Spencer.Global.BivarMarginChecks
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The compact interval inequalities for Gu's margin polynomial. -/
namespace Spencer.Global.Bivar
open Set Margin

def rval (a d : ℤ) : U → ℤ
  | [] => 0
  | c :: q => c * d^(q.length+1) + a * rval a d q

theorem rval_eq (a d : ℤ) (hd : 0 < (d : ℝ)) (q : U) :
    (rval a d q : ℝ) = (d:ℝ)^q.length * ueval q (a/d) := by
  induction q with
  | nil => simp [rval,ueval]
  | cons c q ih =>
    rw [rval,List.length_cons,ueval,Int.cast_add,Int.cast_mul,Int.cast_mul,ih,Int.cast_pow,pow_succ]
    field_simp

theorem pos_halves (q : U) (h1 : ucheck 0 1 2 q = true) (h2 : ucheck 1 2 2 q = true)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < ueval q x := by
  by_cases he : 2*x ≤ 1
  · have h := ucheck_pos 0 1 2 q h1 (2*x) (1-2*x) (by linarith) (by linarith)
      (by ring) (by norm_num)
    norm_num at h
    exact h
  · have h := ucheck_pos 1 2 2 q h2 (2*x-1) (2-2*x) (by linarith) (by linarith)
      (by ring) (by norm_num)
    have eq : ((1:ℤ)*(2-2*x)+(2:ℤ)*(2*x-1))/(2:ℤ) = x := by norm_num; ring
    rw [eq] at h
    exact h

theorem pc_range (t : ℝ) (ht : t ∈ Icc a b) : pc t ∈ Icc (0:ℝ) 1 := by
  have h : 0 < b-a := by norm_num [a,b]
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) h.le,
    (div_le_iff₀ h).mpr (by linarith [ht.2])⟩

theorem start : 1 < p a := by
  have he : pnum.headD 0 = 10000011056020466 := by decide +kernel
  rw [p,show pc a = 0 by simp [pc],ueval_zero,he]
  norm_num [PD]

theorem mid : 1 / 2 < p 1.8 := by
  have h : 10000000000000000 * (411563:ℤ)^pnum.length < 2*rval 41563 411563 pnum := by
    decide +kernel
  have h' : 10000000000000000 * (411563:ℝ)^pnum.length <
      2*(rval 41563 411563 pnum : ℝ) := by exact_mod_cast h
  rw [rval_eq _ _ (by norm_num)] at h'
  have he : pc 1.8 = ((41563:ℤ):ℝ)/((411563:ℤ):ℝ) := by norm_num [pc,a,b]
  rw [p,he,div_lt_div_iff₀ (by norm_num) (by norm_num [PD])]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (411563:ℝ)^pnum.length by positivity)
  push_cast at h' ⊢
  unfold PD
  linarith only [h']

theorem join : (1/b - b) * p b < p' b := by
  have hn : pnum.sum = 23347583024 := by decide +kernel
  have hd : (ud pnum).sum = 31*(23347583024-35509024401 : ℤ) := by decide +kernel
  have h : pc b = 1 := by norm_num [pc,a,b]
  rw [p,p',h,ueval_one,ueval_one,hn,hd]
  norm_num [a,b,PD]

theorem decreasing (t : ℝ) (ht : t ∈ Icc a b) : p' t < 0 := by
  have hx := pc_range t ht
  have hpos := ucheck_unit _ dec_check (pc t) hx.1 hx.2
  rw [ueval_scale] at hpos
  norm_num at hpos
  exact div_neg_of_neg_of_pos hpos (by norm_num [PD,a,b])

theorem eval_tNum (t : ℝ) : ueval tNum (pc t) = 100000*t := by
  norm_num [ueval,tNum,pc,a,b]
  ring

theorem eval_psi (t : ℝ) :
    ueval psiNum (pc t) = 411563*PD*(-t*p' t - 2*p t) := by
  rw [psiNum,ueval_sub,ueval_scale,ueval_mul,ueval_scale,eval_tNum,p',p]
  norm_num [a,b,PD]
  ring

theorem psi_pos (t : ℝ) (ht : t ∈ Icc a b) : 0 < -t * p' t - 2*p t := by
  have hx := pc_range t ht
  have hpos := ucheck_unit _ psi_check (pc t) hx.1 hx.2
  rw [eval_psi] at hpos
  exact pos_of_mul_pos_right hpos (by norm_num [PD])

theorem eval_margin (t : ℝ) :
    ueval marginNum (pc t) = (411563*PD)^2 *
      (-t*p' t - 2*p t - (1-p t)*p'' t) := by
  rw [marginNum,ueval_sub,ueval_scale,ueval_scale,ueval_mul,ueval_sub,eval_psi]
  have ec : ueval [pDen] (pc t) = PD := by norm_num [ueval,pDen,PD]
  rw [ec]
  unfold p p''
  norm_num [a,b,pDen,PD]
  ring

theorem margin_residual (t : ℝ) (ht : t ∈ Icc a b) :
    (1-p t)*p'' t ≤ -t*p' t - 2*p t := by
  have hx := pc_range t ht
  have hpos := pos_halves _ margin_check₁ margin_check₂ (pc t) hx.1 hx.2
  rw [eval_margin] at hpos
  exact (sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))).le

end Spencer.Global.Bivar
