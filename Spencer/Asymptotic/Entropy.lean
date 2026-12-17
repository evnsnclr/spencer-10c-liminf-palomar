module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# The scalar comparison for the sign rate and entropy powers

The candidate discrepancy argument for asymptotically large sign matrices
uses the binary large-deviation rate `B(t)` at bias `√t`. We establish
the calculus comparison for the entropy-power recursion from its explicit
real formula. This is the scalar part of the argument.
-/

noncomputable section
open Real Set
namespace Spencer.Asymptotic

def B (t : ℝ) : ℝ :=
  ((1 + √t) * log (1 + √t) + (1 - √t) * log (1 - √t)) / 2

private def L (x : ℝ) := log (1 + x) - log (1 - x)
private def major (x : ℝ) := (2 * x - 4 * x^3 / 3) / (1 - x^2)

private lemma ends_le {x y : ℝ} {f : ℝ → ℝ} (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ d, HasDerivAt f d z ∧ 0 ≤ d) :
    f x ≤ f y := by
  have hm : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc
    · intro z hz
      rw [interior_Icc] at hz
      obtain ⟨d, h, _⟩ := hd z hz
      exact h.differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      obtain ⟨d, h, hd'⟩ := hd z hz
      rw [h.deriv]
      exact hd'
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

private lemma ends_lt {x y : ℝ} {f : ℝ → ℝ} (hxy : x < y)
    (hc : ContinuousOn f (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ d, HasDerivAt f d z ∧ 0 < d) :
    f x < f y := by
  have hm : StrictMonoOn f (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y) hc
    intro z hz
    rw [interior_Icc] at hz
    obtain ⟨d, h, hd'⟩ := hd z hz
    rw [h.deriv]
    exact hd'
  exact hm (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

private lemma L_deriv {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    HasDerivAt L (2 / (1 - x^2)) x := by
  have hp : 1 + x ≠ 0 := by linarith
  have hn : 1 - x ≠ 0 := by linarith
  have hd : 1 - x^2 ≠ 0 := by nlinarith
  have ha := ((hasDerivAt_id' x).const_add 1).log hp
  have hb := ((hasDerivAt_id' x).const_sub 1).log hn
  convert ha.sub hb using 1 <;> try rfl
  field_simp
  ring

private lemma gap_deriv {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    HasDerivAt (fun z ↦ major z - L z) (4 * x^4 / (3 * (1 - x^2)^2)) x := by
  have hd : 1 - x^2 ≠ 0 := by nlinarith
  have ha := ((hasDerivAt_id' x).const_mul 2).sub
    ((((hasDerivAt_id' x).pow 3).const_mul 4).div_const 3)
  have hb := ((hasDerivAt_id' x).pow 2).const_sub 1
  convert (ha.div hb hd).sub (L_deriv hx h) using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

private lemma L_le_major {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : L x ≤ major x := by
  have hc : ContinuousOn (fun z ↦ major z - L z) (Icc 0 x) := by
    intro z hz
    exact (gap_deriv hz.1 (hz.2.trans_lt h)).continuousAt.continuousWithinAt
  have hd (z : ℝ) (hz : z ∈ Ioo 0 x) :
      ∃ d, HasDerivAt (fun t ↦ major t - L t) d z ∧ 0 ≤ d :=
    ⟨_, gap_deriv hz.1.le (hz.2.trans h), by positivity⟩
  have hg := ends_le hx hc hd
  have h0 : major 0 - L 0 = 0 := by simp [major, L]
  rw [h0] at hg
  exact sub_nonneg.mp hg

private def B₁ (t : ℝ) := L (√t) / (4 * √t)
private def B₂ (t : ℝ) := (2 * √t / (1 - t) - L (√t)) / (8 * (√t)^3)

private lemma sqrt_lt {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : √t < 1 := by
  nlinarith [sq_sqrt ht]

lemma B_cont {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : ContinuousAt B t := by
  have hp : 1 + √t ≠ 0 := by positivity
  have hn : 1 - √t ≠ 0 := by linarith [sqrt_lt ht hu]
  unfold B
  fun_prop

private lemma B_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt B (B₁ t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hx : 0 < √t := Real.sqrt_pos.mpr ht
  have hp : 1 + √t ≠ 0 := by positivity
  have hn : 1 - √t ≠ 0 := by linarith [sqrt_lt ht.le hu]
  have ha := hs.const_add 1
  have hb := hs.const_sub 1
  convert ((ha.mul (ha.log hp)).add (hb.mul (hb.log hn))).div_const 2 using 1 <;> try rfl
  unfold B₁ L
  field_simp
  ring

private lemma B₁_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt B₁ (B₂ t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hx : 0 < √t := Real.sqrt_pos.mpr ht
  have hd : 1 - t ≠ 0 := by linarith
  have ha := (L_deriv hx.le (sqrt_lt ht.le hu)).comp t hs
  have hb := hs.const_mul 4
  convert ha.div hb (by positivity) using 1 <;> try rfl
  unfold B₂
  simp only [sq_sqrt ht.le, Function.comp_apply]
  field_simp
  ring


private lemma B₁_upper {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    2 * B₁ t ≤ 1 + t / (3 * (1 - t)) := by
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hd : 0 < 1 - t := by linarith
  have h := L_le_major hs.le (sqrt_lt ht.le hu)
  unfold B₁
  calc
    _ ≤ 2 * (major (√t) / (4 * √t)) := by
      gcongr
    _ = 1 + t / (3 * (1 - t)) := by
      unfold major
      rw [pow_succ (√t) 2, sq_sqrt ht.le]
      field_simp
      ring

private lemma B₂_lower {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    1 / (6 * (1 - t)) ≤ B₂ t := by
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hd : 0 < 1 - t := by linarith
  have h := L_le_major hs.le (sqrt_lt ht.le hu)
  unfold B₂
  calc
    _ = (2 * √t / (1-t) - major (√t)) / (8 * (√t)^3) := by
      unfold major
      rw [pow_succ (√t) 2, sq_sqrt ht.le]
      field_simp
      ring
    _ ≤ _ := by gcongr

private lemma curve_sum {c z : ℝ} (hz : 0 ≤ z) (hzc : z < c) :
    1 / (3*c) ≤ 1 / (6*(c-z)) + 1 / (6*(c+z)) := by
  have hc : 0 < c := by linarith
  have h1 : 0 < c-z := by linarith
  have h2 : 0 < c+z := by linarith
  field_simp
  nlinarith [sq_nonneg z]

private def slopeGap (u c z : ℝ) :=
  B₁ (u + z) - B₁ (u - z) - z / (3*c)

private lemma slopeGap_deriv {u c z : ℝ} (huc : u + c = 1)
    (hz : 0 ≤ z) (hzu : z < u) (hzc : z < c) :
    HasDerivAt (slopeGap u c) (B₂ (u+z) + B₂ (u-z) - 1/(3*c)) z := by
  have ha := (B₁_deriv (t:=u+z) (by linarith) (by linarith)).comp z
    ((hasDerivAt_id' z).const_add u)
  have hb := (B₁_deriv (t:=u-z) (by linarith) (by linarith)).comp z
    ((hasDerivAt_id' z).const_sub u)
  convert (ha.sub hb).sub ((hasDerivAt_id' z).div_const (3*c)) using 1 <;> try rfl
  ring

private lemma slopeGap_nonneg {u c y : ℝ} (huc : u + c = 1)
    (hy : 0 ≤ y) (hyu : y < u) (hyc : y < c) :
    0 ≤ slopeGap u c y := by
  have hc : ContinuousOn (slopeGap u c) (Icc 0 y) := by
    intro z hz
    exact (slopeGap_deriv huc hz.1 (hz.2.trans_lt hyu)
      (hz.2.trans_lt hyc)).continuousAt.continuousWithinAt
  have hd (z : ℝ) (hz : z ∈ Ioo 0 y) :
      ∃ d, HasDerivAt (slopeGap u c) d z ∧ 0 ≤ d := by
    have hzu := hz.2.trans hyu
    have hzc := hz.2.trans hyc
    refine ⟨_, slopeGap_deriv huc hz.1.le hzu hzc, sub_nonneg.mpr ?_⟩
    have ha := B₂_lower (t:=u+z) (by linarith [hz.1]) (by linarith)
    have hb := B₂_lower (t:=u-z) (by linarith) (by linarith [hz.1])
    rw [show 1-(u+z) = c-z by linarith] at ha
    rw [show 1-(u-z) = c+z by linarith] at hb
    exact (curve_sum hz.1.le hzc).trans (add_le_add ha hb)
  have h := ends_le hy hc hd
  simpa only [slopeGap, add_zero, sub_zero, sub_self, zero_div] using h

private def jensenGap (u c z : ℝ) :=
  B (u+z) + B (u-z) - z^2/(6*c)

/-- Uniform convexity estimate for the binary sign rate. -/
theorem signRateJensen {u c e : ℝ} (huc : u+c=1)
    (he : 0 ≤ e) (heu : e ≤ u) (hec : e < c) :
    e^2/(6*c) ≤ B (u+e) + B (u-e) - 2 * B u := by
  have hc : ContinuousOn (jensenGap u c) (Icc 0 e) := by
    intro z hz
    have ha := B_cont (t:=u+z) (by linarith [hz.1]) (by linarith [hz.2])
    have hb := B_cont (t:=u-z) (by linarith [hz.2]) (by linarith [hz.1])
    apply ContinuousAt.continuousWithinAt
    unfold jensenGap
    exact ((ha.comp (f:=fun w => u+w) (by fun_prop)).add
      (hb.comp (f:=fun w => u-w) (by fun_prop))).sub (by fun_prop)
  have hd (z : ℝ) (hz : z ∈ Ioo 0 e) :
      ∃ d, HasDerivAt (jensenGap u c) d z ∧ 0 ≤ d := by
    have hzu := hz.2.trans_le heu
    have hzc := hz.2.trans hec
    refine ⟨_, ?_, slopeGap_nonneg huc hz.1.le hzu hzc⟩
    have ha := (B_deriv (t:=u+z) (by linarith [hz.1]) (by linarith)).comp z
      ((hasDerivAt_id' z).const_add u)
    have hb := (B_deriv (t:=u-z) (by linarith) (by linarith [hz.1])).comp z
      ((hasDerivAt_id' z).const_sub u)
    convert (ha.add hb).sub (((hasDerivAt_id' z).pow 2).div_const (6*c))
      using 1 <;> try rfl
    unfold slopeGap
    ring
  have hr := ends_le he hc hd
  simp only [jensenGap, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hr
  linarith

private def gap (u c a z : ℝ) : ℝ :=
  2 * (B (u + z) - B u) + (c / a) * (log (c - z) - log c)

private def gap₁ (u c a z : ℝ) : ℝ :=
  2 * B₁ (u + z) - c / a / (c - z)

private lemma gap_zero (u c a : ℝ) : gap u c a 0 = 0 := by simp [gap]

private lemma gap_cont {u c z : ℝ} (a : ℝ) (huc : u+c=1)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hzc : z < c) :
    ContinuousAt (gap u c a) z := by
  have ha := B_cont (t:=u+z) (by linarith) (by linarith)
  have hb : c-z ≠ 0 := by linarith
  have hc : ContinuousAt (fun x ↦ B (u+x)) z :=
    ha.comp (f:=fun x => u+x) (by fun_prop)
  unfold gap
  fun_prop

private lemma gap₁_deriv {u c z : ℝ} (a : ℝ) (huc : u+c=1)
    (hu : 0 ≤ u) (hz : 0 < z) (hzc : z < c) :
    HasDerivAt (gap u c a) (gap₁ u c a z) z := by
  have ha := (B_deriv (t:=u+z) (by linarith) (by linarith)).comp z
    ((hasDerivAt_id' z).const_add u)
  have hb := ((hasDerivAt_id' z).const_sub c).log (show c-z ≠ 0 by linarith)
  convert ((ha.sub_const (B u)).const_mul 2).add
    ((hb.sub_const (log c)).const_mul (c/a)) using 1 <;> try rfl
  unfold gap₁
  ring

private lemma gap₁_upper {u c e a z : ℝ} (huc : u+c=1) (ha : a=c+e)
    (he : 0 ≤ e) (heu : e ≤ u) (hec : e < c) (hz : 0 < z) (hzc : z < c) :
    gap₁ u c a z ≤ (e-2*z)/(3*(c-z)) := by
  have ha' : 0 < a := by linarith
  have hc' : 0 < c-z := by linarith
  have h := B₁_upper (t:=u+z) (by linarith) (by linarith)
  rw [show 1-(u+z) = c-z by linarith] at h
  unfold gap₁
  calc
    _ ≤ 1 + (u+z)/(3*(c-z)) - c/a/(c-z) := by linarith
    _ ≤ _ := by
      have hp := mul_nonneg (sub_nonneg.mpr heu)
        (show 0 ≤ 2*c-e by linarith)
      field_simp
      rw [ha]
      nlinarith [congrArg (fun x : ℝ => x*c) huc,
        congrArg (fun x : ℝ => x*e) huc]

private def cap (c e z : ℝ) : ℝ := 2*(e*z-z^2)/(3*c)

private lemma cap_deriv (c e z : ℝ) :
    HasDerivAt (cap c e) (2*(e-2*z)/(3*c)) z := by
  have ha := ((hasDerivAt_id' z).const_mul e).sub ((hasDerivAt_id' z).pow 2)
  convert (ha.const_mul 2).div_const (3*c) using 1 <;> try rfl
  ring

private lemma gap_early {u c e a q : ℝ} (huc : u+c=1) (ha : a=c+e)
    (he : 0 ≤ e) (heu : e ≤ u) (hec : e < c) (hq : 0 < q) (hqe : q ≤ e/2) :
    gap u c a q < e^2/(6*c) := by
  have hc : 0 < c := by linarith
  have hcap : cap c e q ≤ e^2/(6*c) := by
    unfold cap
    field_simp
    nlinarith [sq_nonneg (e-2*q)]
  apply lt_of_lt_of_le _ hcap
  have hcont : ContinuousOn (fun z ↦ cap c e z - gap u c a z) (Icc 0 q) := by
    intro z hz
    exact ((cap_deriv c e z).continuousAt.sub
      (gap_cont a huc (by linarith) hz.1 (by linarith [hz.2]))).continuousWithinAt
  have hd (z : ℝ) (hz : z ∈ Ioo 0 q) :
      ∃ d, HasDerivAt (fun z ↦ cap c e z - gap u c a z) d z ∧ 0 < d := by
    have hzc : z < c := by linarith [hz.2]
    have hcz : 0 < c-z := by linarith
    refine ⟨_, (cap_deriv c e z).sub
      (gap₁_deriv a huc (by linarith) hz.1 hzc), sub_pos.mpr ?_⟩
    apply lt_of_le_of_lt (gap₁_upper huc ha he heu hec hz.1 hzc)
    have hprod := mul_pos (show 0 < e-2*z by linarith [hz.2])
      (show 0 < c-2*z by linarith [hz.2])
    field_simp
    nlinarith
  have h := ends_lt hq hcont hd
  rw [gap_zero,show cap c e 0 = 0 by simp [cap]] at h
  linarith

private lemma gap_late {u c e a q : ℝ} (huc : u+c=1) (ha : a=c+e)
    (he : 0 ≤ e) (heu : e ≤ u) (hec : e < c) (hqe : e/2 < q) (hqc : q < c) :
    gap u c a q < gap u c a (e/2) := by
  have hcont : ContinuousOn (fun z ↦ -gap u c a z) (Icc (e/2) q) := by
    intro z hz
    exact (gap_cont a huc (by linarith) (by linarith [hz.1])
      (hz.2.trans_lt hqc)).neg.continuousWithinAt
  have hd (z : ℝ) (hz : z ∈ Ioo (e/2) q) :
      ∃ d, HasDerivAt (fun z ↦ -gap u c a z) d z ∧ 0 < d := by
    have hz0 : 0 < z := by linarith [hz.1]
    have hzc := hz.2.trans hqc
    refine ⟨_, (gap₁_deriv a huc (by linarith) hz0 hzc).neg, neg_pos.mpr ?_⟩
    apply lt_of_le_of_lt (gap₁_upper huc ha he heu hec hz0 hzc)
    exact div_neg_of_neg_of_pos (by linarith [hz.1]) (by linarith)
  have h := ends_lt hqe hcont hd
  exact neg_lt_neg_iff.mp h

private lemma gap_strict {u c e a q : ℝ} (huc : u+c=1) (ha : a=c+e)
    (he : 0 ≤ e) (heu : e ≤ u) (hec : e < c) (hq : 0 ≤ q) (hqc : q < c)
    (hne : 0 < e ∨ 0 < q) : gap u c a q < e^2/(6*c) := by
  have hc : 0 < c := by linarith
  rcases hq.eq_or_lt with h0 | hpos
  · have he' : 0 < e := hne.resolve_right (by linarith)
    rw [← h0, gap_zero]
    positivity
  rcases le_or_gt q (e/2) with h | h
  · exact gap_early huc ha he heu hec hpos h
  apply lt_of_lt_of_le (gap_late huc ha he heu hec h hqc)
  rcases he.eq_or_lt with he' | he'
  · rw [← he']
    simp [gap_zero]
  exact (gap_early huc ha he heu hec (by positivity : 0 < e/2) le_rfl).le

theorem signRateStrict {a b d c : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ha : a ≤ 1) (hd : 0 ≤ d) (hc : c=(a+b)/2) (hdiff : b < a ∨ 0 < d) :
    2 * B (1 - c * exp (-a*d/c)) < B (1-a) + B (1-b) + d := by
  let e := (a-b)/2
  let u := 1-c
  let q := c*(1 - exp (-a*d/c))
  have hcp : 0 < c := by linarith
  have hap : 0 < a := by linarith
  have huc : u+c=1 := by unfold u; ring
  have haa : a=c+e := by unfold e; linarith
  have he : 0 ≤ e := by unfold e; linarith
  have heu : e ≤ u := by unfold e u; linarith
  have hec : e < c := by unfold e; linarith
  have hq : 0 ≤ q := by
    apply mul_nonneg hcp.le
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd) hcp.le)
  have hqc : q < c := by
    unfold q
    nlinarith [mul_pos hcp (Real.exp_pos (-a*d/c))]
  have hne : 0 < e ∨ 0 < q := by
    rcases hdiff with h | h
    · left; unfold e; linarith
    · right
      apply mul_pos hcp
      apply sub_pos.mpr
      exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by linarith) h) hcp)
  have hg := gap_strict huc haa he heu hec hq hqc hne
  have hj := signRateJensen huc he heu hec
  have hl : c / a * (log (c - q) - log c) = -d := by
    have hq' : c-q = c*exp (-a*d/c) := by unfold q; ring
    rw [hq', Real.log_mul hcp.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp
    ring
  unfold gap at hg
  rw [hl,show u+q=1-c*exp (-a*d/c) by unfold u q; ring] at hg
  rw [show u+e=1-b by unfold u e; linarith,
    show u-e=1-a by unfold u e; linarith] at hj
  linarith

/-- The scalar entropy-power comparison for a binary Hadamard rotation.
Here `a,b` are the two normalized input entropy powers and `d` is the
mutual information. -/
theorem signRateEntropyPower {a b d c : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ha : a ≤ 1) (hd : 0 ≤ d) (hc : c=(a+b)/2) :
    2 * B (1 - c * exp (-a*d/c)) ≤ B (1-a) + B (1-b) + d := by
  rcases hba.eq_or_lt with rfl | h
  · rcases hd.eq_or_lt with hd0 | h
    · rw [← hd0, show c=b by linarith]
      simp [two_mul]
    · exact (signRateStrict hb le_rfl ha hd hc (Or.inr h)).le
  exact (signRateStrict hb hba ha hd hc (Or.inl h)).le

theorem signRateEquality {a b d c : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ha : a ≤ 1) (hd : 0 ≤ d) (hc : c=(a+b)/2)
    (heq : B (1-a) + B (1-b) + d ≤ 2 * B (1 - c * exp (-a*d/c))) :
    a=b ∧ d=0 := by
  constructor
  · exact le_antisymm (le_of_not_gt (fun h ↦
      (signRateStrict hb hba ha hd hc (Or.inl h)).not_ge heq)) hba
  · exact le_antisymm (le_of_not_gt (fun h ↦
      (signRateStrict hb hba ha hd hc (Or.inr h)).not_ge heq)) hd


theorem signRateMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    B x < B y := by
  have hc : ContinuousOn B (Icc x y) := by
    intro z hz
    exact (B_cont (hx.trans hz.1) (hz.2.trans_lt hy)).continuousWithinAt
  apply ends_lt hxy hc
  intro z hz
  have hz0 := hx.trans_lt hz.1
  have hz1 := hz.2.trans hy
  have hs := Real.sqrt_pos.mpr hz0
  have hl : 0 < L (√z) := by
    apply sub_pos.mpr
    exact Real.log_lt_log (by linarith [sqrt_lt hz0.le hz1]) (by linarith)
  exact ⟨_, B_deriv hz0 hz1, div_pos hl (by positivity)⟩

/-- Normalized entropy powers obey the same binary sign-rate inequality
when the output lies above the Brascamp–Lieb lower bound. -/
theorem entropyPowerComparison {a b c d x : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ha : a ≤ 1) (hd : 0 ≤ d) (hc : c=(a+b)/2) (hx : x ≤ 1)
    (hbl : c * exp (-a*d/c) ≤ x) :
    2 * B (1-x) ≤ B (1-a) + B (1-b) + d := by
  have hp : 0 < c := by linarith
  apply le_trans _ (signRateEntropyPower hb hba ha hd hc)
  rcases hbl.eq_or_lt with h | h
  · rw [h]
  have hm := signRateMono (sub_nonneg.mpr hx) (sub_lt_sub_left h 1)
    (sub_lt_self _ (mul_pos hp (Real.exp_pos _)))
  linarith

/-- Equality forced by the three rate inequalities at a maximizer of the
difference between the entropy-power potential and the empirical rate.
The analytic and probabilistic hypotheses are kept explicit. -/
theorem entropyPowerAtMaximum {a b c d x R R₁ R₂ : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) (hd : 0 ≤ d) (hc : c=(a+b)/2)
    (hx : x ≤ 1) (hbl : c * exp (-a*d/c) ≤ x)
    (hrate : R₁+R₂+d ≤ 2*R)
    (hmax₁ : B (1-a) - R₁ ≤ B (1-x) - R)
    (hmax₂ : B (1-b) - R₂ ≤ B (1-x) - R) :
    a=b ∧ d=0 ∧ x=a := by
  have hp : 0 < c := by linarith
  have hle := signRateEntropyPower hb hba ha hd hc
  have hxeq : c * exp (-a*d/c) = x := by
    rcases hbl.eq_or_lt with h | h
    · exact h
    have hm := signRateMono (sub_nonneg.mpr hx) (sub_lt_sub_left h 1)
      (sub_lt_self _ (mul_pos hp (Real.exp_pos _)))
    linarith
  obtain ⟨hab,hd0⟩ := signRateEquality hb hba ha hd hc (by rw [hxeq]; linarith)
  refine ⟨hab,hd0,?_⟩
  rw [hd0] at hxeq
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at hxeq
  linarith

end Spencer.Asymptotic
