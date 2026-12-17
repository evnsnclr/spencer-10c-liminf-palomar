module

public import Spencer.Global.BivarSwitchData
public import Spencer.Global.BivarMarginChecks
public import Spencer.Global.BivarTaylor

@[expose] public section

/-! # Exact transition certificates

Substitute z=x²/(10 L(1/10)) in the time-zero slice of h and
substitute (T±x−a)/(b−a) in the polynomial p. The two difference
polynomials share one strictly positive scaling factor. Their domains
meet at b−T, where the increasing argument reaches the join of the
polynomial with the exponential continuation. -/
namespace Spencer.Global.Bivar

def switchH : U := compose [0,0,10000000000] 88864601296 (hnum.headD [])
def switchHD : ℤ := 100000000000 * 88864601296^10
def switchP (s : ℤ) : U := compose [29855418,10000000*s] 41156300 pnum
def switchPD : ℤ := pDen * 41156300^32
def switchTop : U := uadd [7043788 * switchHD] (uscale 9929562120 switchH)
def switchScale : ℤ := 10000000000 * switchHD
def switchDelta (q : U) : U :=
  usub (uscale switchPD switchTop) (uscale switchScale (uadd (switchP (-1)) q))

def joinValue : U := [23347583024 * 41156300^32]

set_option Elab.async false

set_option maxHeartbeats 6000000 in
theorem switch_check₁ : ucheck 0 11300882 10000000 (switchDelta (switchP 1)) = true := by
  rw [← fast_eq]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem switch_check₂ : ucheck 11300882 29810170 10000000 (switchDelta joinValue) = true := by
  rw [← fast_eq]
  decide +kernel

end Spencer.Global.Bivar
