module

public import Spencer.Global.MarginSwitch
public import Spencer.Global.MovingBase
public import Spencer.Global.BivarMoving
public import Spencer.Global.BivarJets
public import Spencer.Global.BivarSwitchData

@[expose] public section

/-! # Exact scalar bounds at the switching point for the 2.771 certificate -/

noncomputable section
namespace Spencer.Global

open Set Margin

theorem scalar_switch {v C T : ℝ} (hv : 0 < v) (hC : 0 ≤ C)
    (hs : T ^ 2 * v ≤ C ^ 2 * Round.gamma) :
    T ≤ (C * √Round.gamma) / √v := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hv)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow C, Real.sq_sqrt hv.le,
    Real.sq_sqrt (by norm_num [Round.gamma] : 0 ≤ Round.gamma)]
  exact hs

namespace Bivar

theorem h_at_switch (z : ℝ) (hz' : z ∈ Icc (0 : ℝ) 1) : h (1/10) z ≤ 1 :=
  (Moving.range_h movingSmooth movingBounds (v := 1/10)
    ⟨le_rfl, by norm_num⟩ hz').2

theorem transfer {n : ℕ} (m : MarginData) (hp : m.p = p)
    (hswitch : ∀ x ∈ Icc (0 : ℝ) H,
      p (T - x) + p (min b (T + x)) ≤
        β + (1 - β / (1/10)) * h (1/10) ((1/10) * x ^ 2 / L (1/10)))
    (y : Fin n → ℝ) (ho : ∀ i, y i ^ 2 ≤ L (1/10))
    (hs : (∑ i, h (1/10) (Moving.frac L (1/10) (y i))) < (n : ℝ) * (1/10)) :
    (∀ i, m.OK (2.771 * √Round.gamma) (1/10) (y i)) ∧
    (∑ i, m.F (2.771 * √Round.gamma) (1/10) (y i)) < 0 := by
  refine m.transfer (T := T) (H := H) (β := β) (h := h (1/10)) (L := L (1/10))
    (by norm_num) (by norm_num [β]) (by norm_num [β]) ?_ (by norm_num [T,b])
    (by norm_num [a,T,H]) (by norm_num [H]) ?_ ?_ h_at_switch ?_ y ho hs
  · exact scalar_switch (by norm_num) (by norm_num) (by norm_num [T,Round.gamma])
  · rw [start_eq]
    norm_num
  · rw [start_eq]
    norm_num [H]
  · rw [hp]
    exact hswitch

end Bivar
end Spencer.Global
