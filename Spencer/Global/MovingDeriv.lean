module

public import Spencer.Global.MovingRate

@[expose] public section

/-! # Derivative identities for the moving polynomial barrier -/

open Filter Set Topology
noncomputable section
namespace Spencer.Global.Moving

def potential (B L : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (v y : ℝ) : ℝ :=
  B v * (h v (frac L v y) - v)

def D (δ : ℝ) (B L Lp : ℝ → ℝ) (h hv hz : ℝ → ℝ → ℝ) (v y : ℝ) : ℝ :=
  let z := frac L v y
  B v * (hv v z - z * Lp v / L v * hz v z - 1 -
    (L v + hz v 0 + δ) / (v * L v) * (h v z - v))

def W (B L : ℝ → ℝ) (hz hzz : ℝ → ℝ → ℝ) (v y : ℝ) : ℝ :=
  let z := frac L v y
  2 * B v / L v * (hz v z + 2*z*hzz v z)

variable {lo hi δ : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz : ℝ → ℝ → ℝ}

theorem frac_jet (s : MovingSmooth L Lp h hv hz hzz)
    {u : ℝ → ℝ} {b : ℝ} (hu : Jet u 0 b) (hL : 0 < L (u 0)) (y a : ℝ) :
    Jet (fun t => frac L (u t) (y + t*a)) (2*y*a / L (u 0))
      (2*a^2 / L (u 0) - frac L (u 0) y * Lp (u 0) * b / L (u 0)) := by
  have hj := hu.comp_zero (Eventually.of_forall s.L_deriv) (s.Lp_diff _)
  have hy := Jet.affine y a
  have hh := (hy.mul hy).mul (hj.inv hL.ne')
  simp only [frac, sq, div_eq_mul_inv] at *
  refine hh.congr ?_ ?_
  · ring
  · simp only [mul_inv]
    ring

theorem support (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {v : ℝ} (hv' : v ∈ Icc lo hi) (y : ℝ) :
    let B := scale lo hi δ L hz
    Supports (potential B L h) v y (D δ B L Lp h hv hz v y) (W B L hz hzz v y) := by
  intro B u a b hu0 hu
  subst v
  have hL := pos_L s m hv'
  have hf := frac_jet s hu hL y a
  have hh := s.h_jet u _ _ _ _ hu hf
  have hscale := scale_jet hlo s m hu hv'
  have hj := hscale.mul (hh.sub hu)
  refine ⟨fun t => potential B L h (u t) (y+t*a), _, by simp,
    Eventually.of_forall (fun _ => le_rfl), hj.congr rfl ?_⟩
  simp only [D, W, B, frac, zero_mul, add_zero]
  field_simp
  ring

/-- The certified bivariate residual is exactly the differential gap after
    multiplication by a strictly positive factor. -/
theorem gap (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {B : ℝ → ℝ} {v y : ℝ} (hv' : v ∈ Icc lo hi) (hy : y^2 ≤ L v)
    (hB : 0 < B v) :
    (1 - h v (frac L v y)) * W B L hz hzz v y < 2 * D δ B L Lp h hv hz v y := by
  have hv0 := hlo.trans_le hv'.1
  have hL := pos_L s m hv'
  have hR := m.residual v hv' _ (range_frac s m hv' hy)
  have hpos := mul_pos hR (show 0 < 2 * B v / (v * L v) by positivity)
  rw [← sub_pos]
  convert hpos using 1 <;> try rfl
  unfold W D
  dsimp only
  field_simp
  ring

theorem D_pos (hlo : 0 < lo) (s : MovingSmooth L Lp h hv hz hzz)
    (m : MovingBounds lo hi δ L Lp h hv hz hzz)
    {B : ℝ → ℝ} {v y : ℝ} (hv' : v ∈ Icc lo hi) (hy : y^2 ≤ L v)
    (hB : 0 < B v) : 0 < D δ B L Lp h hv hz v y := by
  have hz' := range_frac s m hv' hy
  have hχ := (range_h s m hv' hz').2
  have hW : 0 < W B L hz hzz v y := mul_pos
    (div_pos (mul_pos (by norm_num) hB) (pos_L s m hv')) (m.curvature v hv' _ hz')
  have hg := gap hlo s m hv' hy hB
  have := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hχ) hW.le) hg
  linarith

end Spencer.Global.Moving
