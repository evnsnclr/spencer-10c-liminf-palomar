module

public import Spencer.Global.BivarShape
public import Spencer.Global.BivarMarginData

@[expose] public section

/-! Constants used in the transition from the moving barrier to the
one-sided margin polynomial. -/
noncomputable section
namespace Spencer.Global.Bivar

def T : ℝ := 4.3699118
def H : ℝ := 2.981017
def β : ℝ := 0.0007043788

end Spencer.Global.Bivar
