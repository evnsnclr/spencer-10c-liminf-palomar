module

public import Spencer.Global.MovingEarly
public import Spencer.Global.BivarJets
public import Spencer.Global.BivarMoving

@[expose] public section

/-! # Reaching the switch with the 2.771 certificate -/

open Finset Set
noncomputable section
namespace Spencer.Global.Moving

variable {n : ℕ}

/-- Gu's variational descent with the concrete moving polynomial certificate. -/
theorem descend2771 (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (hn : 8 ≤ n)
    (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ x ∈ cube n, R.value x = 1/10 ∧
      (∀ i, (row A x i)^2 ≤ Bivar.L (1/10)) ∧
      (∑ i, Bivar.h (1/10) ((row A x i)^2 / Bivar.L (1/10))) < (n : ℝ) * (1/10) :=
  descendMoving R A hn ha Bivar.movingSmooth Bivar.movingBounds

end Spencer.Global.Moving
