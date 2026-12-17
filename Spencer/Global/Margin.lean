module

public import Spencer.Global.MarginDomain
public import Spencer.Global.MarginJet

@[expose] public section

/-! # Gu's late-phase barrier on any positive resource interval -/

noncomputable section
namespace Spencer.Global.MarginData

/-- A compact-interval certificate for the polynomial gives the entire
late-phase barrier, including a valid smooth upper support at each join. -/
def barrier (m : MarginData) (c lo hi : ℝ) (hlo : 0 < lo) : Barrier lo hi where
  ok := m.OK c
  F := m.F c
  closed := m.closed c hlo
  cont := m.cont_F c hlo
  down := fun hv hw hwv h => m.down (hlo.trans_le hv.1) (hlo.trans_le hw.1) hwv h
  D := m.D c
  W := m.W c
  fixed := fun v y => m.P c v y = 1
  pos := fun hv h => m.D_pos (hlo.trans_le hv.1) h
  local_ok := fun hv h hf => (m.local_OK c (hlo.trans_le hv.1) h hf).mono fun _ hp _ => hp
  support := fun hv _ => m.supports c _ (hlo.trans_le hv.1)
  cap := fun hv hθ => m.cap (hlo.trans_le hv.1) hθ c

end Spencer.Global.MarginData
