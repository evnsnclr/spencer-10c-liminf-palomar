module

public import Spencer.Global.BivarBernstein
public import Spencer.Global.BivarData

@[expose] public section

/-! The derivative sign tests for the moving barrier. -/
namespace Spencer.Global.Bivar

def curvNum : B := add (dz hnum) (scale 2 (shiftZ (dz (dz hnum))))

set_option maxHeartbeats 5000000 in
theorem Lp_check : bcheck 0 1 1 (scale (-1) (dx Lnum)) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem hz_check : bcheck 0 1 1 (dz hnum) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem curvature_check₁ : bcheck 0 1 2 curvNum = true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem curvature_check₂ : bcheck 1 2 2 curvNum = true := by decide +kernel

end Spencer.Global.Bivar
