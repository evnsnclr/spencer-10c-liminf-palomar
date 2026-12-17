module

public import Spencer.Asymptotic.Frame
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

/-!
# Jacobian of the two-dimensional transport

The first component fixes the sum of the first two transport
coordinates. If the first one increases along a level set of this
sum, the second one decreases and the vertical input increases.
Consequently the second component changes strictly.
-/

noncomputable section
open Real
namespace Spencer.Asymptotic.Jacobian

open Spencer.Asymptotic.Frame

abbrev Plane := ℝ × ℝ
abbrev Lin := Plane →L[ℝ] ℝ

def posLin : Lin :=
  (√2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

def negLin : Lin :=
  (√2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem posLin_apply (z : Plane) : posLin z = (z.1+z.2)/√2 := by
  simp [posLin,div_eq_inv_mul,mul_add]

theorem negLin_apply (z : Plane) : negLin z = (z.1-z.2)/√2 := by
  simp [negLin,div_eq_inv_mul]

def lift (t : ℝ) (R Q : ℝ → ℝ) (z : Plane) : Plane :=
  (xOut t (R (posLin z)) (R (negLin z)),
   yOut t (R (posLin z)) (R (negLin z)) (Q z.2))

variable {R Q : ℝ → ℝ} {t : ℝ}

theorem first_unchanged (ht : 0 < t) (ht' : t ≤ 1) (hr : StrictMono R) (hq : StrictMono Q)
    {z w : Plane} (h : lift t R Q z = lift t R Q w) :
    R (posLin z) ≤ R (posLin w) := by
  by_contra! hp
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [lift,xOut,yOut] at hx hy
  have hh := mul_left_cancel₀ (c_pos t).ne' hx
  have hm : R (negLin z) < R (negLin w) := by linarith
  have ha := hr.lt_iff_lt.mp hp
  have hb := hr.lt_iff_lt.mp hm
  rw [posLin_apply,posLin_apply,div_lt_div_iff_of_pos_right (by positivity)] at ha
  rw [negLin_apply,negLin_apply,div_lt_div_iff_of_pos_right (by positivity)] at hb
  have hq' := hq (show w.2 < z.2 by linarith)
  have hs := mul_le_mul_of_nonneg_left hq'.le (b_nonneg ht ht')
  exact (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (sub_lt_sub hp hm) (mul_pos (c_pos t) ht)) hs).ne hy.symm

theorem injective (ht : 0 < t) (ht' : t ≤ 1) (hr : StrictMono R) (hq : StrictMono Q) :
    Function.Injective (lift t R Q) := by
  intro z w h
  have hp := le_antisymm (first_unchanged ht ht' hr hq h)
    (first_unchanged ht ht' hr hq h.symm)
  have hx := congrArg Prod.fst h
  simp only [lift,xOut,hp] at hx
  have hm := hr.injective (add_left_cancel (mul_left_cancel₀ (c_pos t).ne' hx))
  have hp' := hr.injective hp
  rw [posLin_apply,posLin_apply,div_left_inj' (by positivity)] at hp'
  rw [negLin_apply,negLin_apply,div_left_inj' (by positivity)] at hm
  exact Prod.ext (by linarith) (by linarith)

def differential (t U V W : ℝ) : Plane →L[ℝ] Plane :=
  (c t • (U • posLin + V • negLin)).prod
    ((c t*t) • (U • posLin - V • negLin) +
      b t • (W • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem derivative {U V W : ℝ} (t : ℝ) (z : Plane)
    (hp : HasDerivAt R U (posLin z)) (hm : HasDerivAt R V (negLin z))
    (hq : HasDerivAt Q W z.2) :
    HasFDerivAt (lift t R Q) (differential t U V W) z := by
  have h₁ := hp.comp_hasFDerivAt z posLin.hasFDerivAt
  have h₂ := hm.comp_hasFDerivAt z negLin.hasFDerivAt
  have h₃ := hq.comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact ((h₁.add h₂).const_mul (c t)).prodMk
    (((h₁.sub h₂).const_mul (c t*t)).add (h₃.const_mul (b t)))

theorem determinant_formula (L : Plane →L[ℝ] Plane) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem determinant (t U V W : ℝ) : (differential t U V W).det = jac t U V W := by
  rw [determinant_formula, ← jac_formula]
  simp [differential,posLin_apply,negLin_apply]
  ring

open MeasureTheory

theorem substitution (ht : 0 < t) (ht' : t ≤ 1) (hr : StrictMono R) (hq : StrictMono Q)
    {D E : ℝ → ℝ} (hr' : ∀ x, HasDerivAt R (D x) x) (hq' : ∀ x, HasDerivAt Q (E x) x)
    (F : Plane → ℝ) (hi : Integrable F) (hn : ∀ z, 0 ≤ F z) :
    let G := fun z : Plane =>
      |jac t (D (posLin z)) (D (negLin z)) (E z.2)| * F (lift t R Q z)
    Integrable G ∧ ∫ z, G z ≤ ∫ z, F z := by
  let d (z : Plane) := differential t (D (posLin z)) (D (negLin z)) (E z.2)
  have hd (z : Plane) (_ : z ∈ Set.univ) :
      HasFDerivWithinAt (lift t R Q) (d z) Set.univ z :=
    (derivative t z (hr' _) (hr' _) (hq' _)).hasFDerivWithinAt
  have hj := (injective ht ht' hr hq).injOn (s := Set.univ)
  have ha := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ hd hj F).mp hi.integrableOn
  have hb := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hd hj F
  simp only [integrableOn_univ, setIntegral_univ, d, determinant, smul_eq_mul] at ha hb
  exact ⟨ha,hb.symm.le.trans (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))⟩

end Spencer.Asymptotic.Jacobian
