module

public import Spencer.Global.BivarSwitch
public import Spencer.Global.Late
public import Spencer.Global.Coord
public import Spencer.Global.Moving2771
public import Spencer.Global.MarginTransfer
public import Spencer.Global.BivarMargin

@[expose] public section

/-!
# A uniform real discrepancy bound by moving barriers

The evidence for the auxiliary scalar inequalities is supplied by kernel
reduction of integer calculations and by polynomial identities. The result
includes all real entries in [−1,1] and every positive integer order.
-/

open Finset Set
noncomputable section
namespace Spencer.Global
open Bivar

theorem upper_of_switch
    (hswitch : ∀ x ∈ Icc (0 : ℝ) H,
      p (T - x) + p (min Margin.b (T + x)) ≤
        β + (1 - β / (1/10)) * h (1/10) ((1/10) * x ^ 2 / L (1/10)))
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, |A i j| ≤ 1) :
    Good A (2.771 * Real.sqrt n) := by
  by_cases hn : 8 ≤ n
  · obtain ⟨x,hx,hv,ho,hs⟩ := Moving.descend2771 polyProfile A hn ha
    obtain ⟨hOK,hneg⟩ := Bivar.transfer certifiedMargin rfl hswitch (row A x) ho hs
    have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hv' : 1 / (2 * (n:ℝ)) ≤ 1/10 := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * (n:ℝ))]
      linarith
    exact certifiedMargin.late A polyProfile (by omega) ha 2.771 (1/10) hv' x hx hv hOK hneg
  · apply small_order A ha (by norm_num)
    have hn' : (n:ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
    linarith


/-- The explicit all-orders bound, with the matrix and signing domains
expanded. It includes order zero by the empty signing. -/
theorem upper2771 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * ε j| ≤ (2771 / 1000 : ℝ) * Real.sqrt n := by
  rw [show (2771 / 1000 : ℝ) = 2.771 by norm_num]
  exact upper_of_switch Bivar.switch n A ha

end Spencer.Global
