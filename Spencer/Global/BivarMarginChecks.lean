module

public import Spencer.Global.BivarFast
public import Spencer.Global.BivarMarginData

@[expose] public section

/-! Positive integer-polynomial certificates for the one-sided margin.
All variables here use x = (t − a)/(b − a). On [0,1], 100000t evaluates
to tNum. Multiplying by 411563 PD clears the denominator of ψ. A further
factor of 411563 PD clears that of ψ − (1−p)p''. -/
namespace Spencer.Global.Bivar

def tNum : U := [138437,411563]
def pDen : ℤ := 10000000000000000
def psiNum : U :=
  usub (uscale (-1) (umul tNum (ud pnum))) (uscale 823126 pnum)
def marginNum : U :=
  usub (uscale (411563*pDen) psiNum)
    (uscale 10000000000 (umul (usub [pDen] pnum) (ud (ud pnum))))

set_option Elab.async false
set_option maxHeartbeats 5000000

theorem dec_check : ucheck 0 1 1 (uscale (-1) (ud pnum)) = true := by
  rw [← unit_eq]
  decide +kernel

theorem psi_check : ucheck 0 1 1 psiNum = true := by
  rw [← unit_eq]
  decide +kernel

theorem margin_check₁ : ucheck 0 1 2 marginNum = true := by
  rw [← fast_eq]
  decide +kernel

theorem margin_check₂ : ucheck 1 2 2 marginNum = true := by
  rw [← fast_eq]
  decide +kernel

end Spencer.Global.Bivar
