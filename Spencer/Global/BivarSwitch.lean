module

public import Spencer.Global.BivarSwitchCheck
public import Spencer.Global.BivarMarginBounds

@[expose] public section

/-! # The switch from the moving barrier to Gu's one-sided polynomial -/
namespace Spencer.Global.Bivar
open Set Margin

theorem ucheck_interval (i j d : ℤ) (q : U) (hc : ucheck i j d q = true)
    (hd : 0 < (d : ℝ)) (hij : (i : ℝ) < j) (x : ℝ)
    (hlo : i ≤ d*x) (hhi : d*x ≤ j) : 0 < ueval q x := by
  let y := (d*x-i) / ((j : ℝ)-i)
  let z := (j-d*x) / ((j : ℝ)-i)
  have h : 0 < ((j : ℝ)-i) := sub_pos.mpr hij
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) h.le
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hhi) h.le
  have he : y+z=1 := by unfold y z; field_simp; ring
  have hpos := ucheck_pos i j d q hc y z hy hz he hd
  have hxe : (i*z+j*y)/d = x := by unfold y z; field_simp; ring
  rwa [hxe] at hpos

theorem eval_xzero (q : B) (x : ℝ) : eval q 0 x = ueval (q.headD []) x := by
  cases q <;> simp [eval,ueval]

theorem eval_switchH (x : ℝ) :
    ueval switchH x = switchHD * h (1/10) ((1/10)*x^2/L (1/10)) := by
  have he : (hnum.headD []).length = 10 := by decide +kernel
  have hm : coord (1/10) = 0 := by norm_num [coord]
  have harg : ueval [0,0,10000000000] x / ((88864601296:ℤ):ℝ) =
      (1/10)*x^2/L (1/10) := by
    rw [start_eq]
    norm_num [ueval]
    ring
  rw [switchH,eval_compose _ _ _ _ (by norm_num),he,harg,h,hm,eval_xzero]
  norm_num [switchHD,D]
  ring

theorem eval_switchP (s : ℤ) (x : ℝ) :
    ueval (switchP s) x = switchPD * p (T + s*x) := by
  have he : pnum.length = 32 := by decide +kernel
  have harg : ueval [29855418,10000000*s] x / ((41156300:ℤ):ℝ) = pc (T + s*x) := by
    norm_num [ueval,pc,T,a,b]
    ring
  rw [switchP,eval_compose _ _ _ _ (by norm_num),he,harg,p]
  norm_num [switchPD,pDen,PD]
  ring

theorem eval_joinValue (x : ℝ) :
    ueval joinValue x = switchPD * p b := by
  have hn : pnum.sum = 23347583024 := by decide +kernel
  have h : pc b = 1 := by norm_num [pc,a,b]
  rw [p,h,ueval_one,hn]
  norm_num [ueval,joinValue,switchPD,pDen,PD]

theorem eval_switchTop (x : ℝ) :
    ueval switchTop x = switchScale *
      (β + (1 - β/(1/10)) * h (1/10) ((1/10)*x^2/L (1/10))) := by
  rw [switchTop,ueval_add,ueval_scale,eval_switchH]
  norm_num [ueval,switchScale,β]
  ring

theorem switch_delta_pos (x t : ℝ) (q : U)
    (he : ueval q x = switchPD * p t) (hpos : 0 < ueval (switchDelta q) x) :
    p (T - x) + p t < β + (1 - β/(1/10)) * h (1/10) ((1/10)*x^2/L (1/10)) := by
  have hm : T + ((-1:ℤ):ℝ)*x = T - x := by simp [sub_eq_add_neg]
  rw [switchDelta,ueval_sub,ueval_scale,ueval_scale,ueval_add,eval_switchTop,
    eval_switchP,hm,he] at hpos
  have hd : 0 < (switchScale:ℝ) * switchPD := by
    norm_num [switchScale,switchHD,switchPD,pDen]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hpos]

/-- The strict inequality controls the two margin contributions at the switch.
The term with increasing argument is frozen at b once T+x reaches b. -/
theorem switch_strict (x : ℝ) (hx : x ∈ Icc (0 : ℝ) H) :
    p (T - x) + p (min Margin.b (T+x)) <
      β + (1 - β/(1/10)) * h (1/10) ((1/10)*x^2/L (1/10)) := by
  by_cases he : T+x ≤ b
  · rw [min_eq_right he]
    have hp : ueval (switchP 1) x = switchPD * p (T+x) := by
      simpa only [Int.cast_one,one_mul] using eval_switchP 1 x
    refine switch_delta_pos _ _ _ hp (ucheck_interval _ _ _ _ switch_check₁
      (by norm_num) (by norm_num) x ?_ ?_)
    · push_cast; linarith [hx.1]
    · norm_num [T,b] at he ⊢
      linarith
  · rw [min_eq_left (le_of_not_ge he)]
    refine switch_delta_pos _ _ _ (eval_joinValue x)
      (ucheck_interval _ _ _ _ switch_check₂ (by norm_num) (by norm_num) x ?_ ?_)
    · norm_num [T,b] at he ⊢
      linarith
    · have hx' := hx.2
      norm_num [H] at hx' ⊢
      linarith

theorem switch (x : ℝ) (hx : x ∈ Icc (0 : ℝ) H) :
    p (T - x) + p (min Margin.b (T+x)) ≤
      β + (1 - β/(1/10)) * h (1/10) ((1/10)*x^2/L (1/10)) :=
  (switch_strict x hx).le

end Spencer.Global.Bivar
