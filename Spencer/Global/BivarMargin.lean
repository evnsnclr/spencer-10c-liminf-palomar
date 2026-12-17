module

public import Spencer.Global.BivarMarginBounds
public import Spencer.Global.BivarMajorCheck
public import Spencer.Global.MarginExp
public import Spencer.Global.MarginDeriv

@[expose] public section

/-! # Certified input to the one-sided margin argument -/
namespace Spencer.Global.Bivar
open Set Margin Finset

theorem eval_qNum (t : ℝ) : ueval qNum (pc t) / qDen = Q t := by
  rw [qNum,ueval_sub,ueval_sub,ueval_scale,ueval_scale,ueval_mul,eval_tNum]
  norm_num [qDen,Q,ueval]
  ring

theorem tDen_pos : 0 < (tDen : ℝ) := by
  have hq : 0 < (qDen : ℝ) := by norm_num [qDen]
  have hf : 0 < (Nat.factorial 25 : ℝ) := by exact_mod_cast Nat.factorial_pos 25
  rw [tDen,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  exact mul_pos hf (pow_pos hq _)

theorem eval_tsum (t : ℝ) :
    ueval (taylor qNum qDen 25) (pc t) =
      tDen * (∑ i ∈ range 26, (Q t)^i / (i.factorial : ℝ)) := by
  rw [eval_taylor _ _ (by norm_num [qDen]),eval_qNum,tDen,Int.cast_mul,
    Int.cast_natCast,Int.cast_pow]

theorem eval_majorNum (t : ℝ) :
    ueval majorNum (pc t) = PD * tDen *
      (p t * (∑ i ∈ range 26, (Q t)^i / (i.factorial : ℝ)) - 1) := by
  have hd : (pDen : ℝ) = PD := by norm_num [pDen,PD]
  have hd' : 0 < PD := by norm_num [PD]
  rw [majorNum,ueval_sub,ueval_mul,eval_tsum,ueval,ueval,Int.cast_mul,hd,p]
  field_simp
  ring

theorem major_taylor (t : ℝ) (ht : t ∈ Icc (1.8 : ℝ) b) :
    1 < p t * (∑ i ∈ range 26, (Q t)^i / (i.factorial : ℝ)) := by
  let x := (t-1.8)/(b-1.8)
  have hb : (1.8 : ℝ) < b := by norm_num [b]
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hb.le)
  have hx' : x ≤ 1 := (div_le_iff₀ (sub_pos.mpr hb)).mpr (by linarith [ht.2])
  have hpos := ucheck_pos _ _ _ _ major_check x (1-x) hx (by linarith) (by ring) (by norm_num)
  have he : (((41563:ℤ):ℝ)*(1-x) + ((411563:ℤ):ℝ)*x) / ((411563:ℤ):ℝ) = pc t := by
    norm_num [pc,x,a,b]
    ring
  rw [he,eval_majorNum] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos
    (mul_nonneg (by norm_num [PD]) tDen_pos.le))

noncomputable def certifiedMargin : MarginData where
  p := p
  p' := p'
  p'' := p''
  dp := dp
  ddp := ddp
  start := start
  mid := mid
  join := join
  decreasing := decreasing
  psi_pos := psi_pos
  residual := margin_residual
  majorizes := majorizes_of_taylor p major_taylor

end Spencer.Global.Bivar
