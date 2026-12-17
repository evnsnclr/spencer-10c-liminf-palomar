module

public import Spencer.Global.MarginCore
public import Spencer.Global.Jet

@[expose] public section

/-! # Local upper supports and exact second variations of the margin cost -/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.MarginData

variable {v h : ℝ} {z : ℝ → ℝ}

theorem sqrt_jet (hz : Jet z 0 h) (h0 : z 0 = v) (hv : 0 < v) :
    Jet (fun t => √(z t)) 0 (1 / (2 * √v) * h) := by
  have hu : 0 < z 0 := h0.symm ▸ hv
  have hd : ∀ᶠ x in 𝓝 (z 0), HasDerivAt Real.sqrt (1 / (2 * √x)) x := by
    filter_upwards [lt_mem_nhds hu] with x hx
    exact Real.hasDerivAt_sqrt hx.ne'
  have he : DifferentiableAt ℝ (fun x : ℝ => 1 / (2 * √x)) (z 0) :=
    ((hasDerivAt_const (z 0) (1:ℝ)).div
      ((Real.hasDerivAt_sqrt hu.ne').const_mul 2)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hu).ne')).differentiableAt
  simpa only [h0] using hz.comp_zero (g' := fun x => 1 / (2 * √x)) hd he

theorem arg_jet (hz : Jet z 0 h) (h0 : z 0 = v) (hv : 0 < v) (u r : ℝ) :
    Jet (fun t => (u + t * r) / √(z t)) (r / √v) (- (u / √v) * h / (2 * v)) := by
  have hs := sqrt_jet hz h0 hv
  have hn : √(z 0) ≠ 0 := by rw [h0]; exact (Real.sqrt_pos.mpr hv).ne'
  simp only [div_eq_mul_inv]
  refine ((Jet.affine u r).mul (hs.inv hn)).congr ?_ ?_
  · simp [h0]
  · simp only [h0, Real.sq_sqrt hv.le, zero_mul, add_zero, zero_add, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_div, zero_sub]
    ring

variable (m : MarginData)

theorem one_sided (hz : Jet z 0 h) (h0 : z 0 = v) (hv : 0 < v) (u r : ℝ) :
    ∃ (g : ℝ → ℝ) (p : ℝ), g 0 = m.phi (u / √v) / v ∧
      (∀ᶠ t in 𝓝 0, m.phi ((u + t * r) / √(z t)) / z t ≤ g t) ∧
      Jet g p (m.psi (u / √v) / (2 * v ^ 2) * h + m.ddphi (u / √v) / v ^ 2 * r ^ 2) := by
  let q := fun t => (u + t * r) / √(z t)
  have hq : Jet q (r / √v) (- (u / √v) * h / (2 * v)) := arg_jet hz h0 hv u r
  have hq0 : q 0 = u / √v := by simp [q, h0]
  obtain ⟨g, g', he, he', hs, hd, hd'⟩ := m.upper_support (q 0)
  have hjet := (hq.comp (Eventually.of_forall hd) hd').mul (hz.inv (by rw [h0]; exact hv.ne'))
  refine ⟨fun t => g (q t) * (z t)⁻¹, _, ?_, ?_, hjet.congr rfl ?_⟩
  · change g (q 0) * (z 0)⁻¹ = _
    rw [he, hq0, h0, ← div_eq_mul_inv]
  · have hpos : ∀ᶠ t in 𝓝 0, 0 < z t := hz.continuous.eventually (lt_mem_nhds (h0.symm ▸ hv))
    filter_upwards [hq.continuous.eventually hs, hpos] with t ht ht'
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ht ht'.le
  · rw [he, he']
    simp only [hq0, h0, div_pow, Real.sq_sqrt hv.le, psi]
    ring

theorem supports (c y : ℝ) (hv : 0 < v) : Supports (m.F c) v y (m.D c v y) (m.W c v y) := by
  intro u r s h0 hu
  obtain ⟨g,p,ge,gs,gj⟩ := m.one_sided hu h0 hv (c - y) (-r)
  obtain ⟨k,q,ke,ks,kj⟩ := m.one_sided hu h0 hv (c + y) r
  refine ⟨fun t => g t + k t - 1, _, ?_, ?_, ((gj.add kj).sub (Jet.const 1)).congr rfl ?_⟩
  · change g 0 + k 0 - 1 = _
    rw [ge, ke, F, P, ← add_div]
  · filter_upwards [gs,ks] with t hg hk
    rw [F, P, add_div, show c - (y + t * r) = c - y + t * -r by ring, ← add_assoc c y]
    exact sub_le_sub (add_le_add hg hk) le_rfl
  · unfold D W
    ring

end Spencer.Global.MarginData
