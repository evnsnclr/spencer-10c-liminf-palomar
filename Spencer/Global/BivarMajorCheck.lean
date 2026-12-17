module

public import Spencer.Global.BivarMarginChecks
public import Spencer.Global.BivarTaylor

@[expose] public section

/-! A single degree-81 positivity test, using integral homogeneous coordinates.
On the normalized interval x=(t-a)/(b-a) the left endpoint t=1.8 corresponds
to 41563/411563. The polynomial is p·S₂₅(Q)−1 after clearing denominators. -/
namespace Spencer.Global.Bivar

def qDen : ℤ := 1200000000000
def qNum : U :=
  usub (usub (uscale 63 (umul tNum tNum)) (uscale 4000000 tNum)) [468000000000]

def tDen : ℤ := (Nat.factorial 25 : ℤ) * qDen^25
def majorNum : U :=
  usub (umul pnum (taylor qNum qDen 25)) [pDen * tDen]

set_option maxHeartbeats 15000000 in
theorem major_check : ucheck 41563 411563 411563 majorNum = true := by
  rw [← fast_eq]
  decide +kernel

end Spencer.Global.Bivar
