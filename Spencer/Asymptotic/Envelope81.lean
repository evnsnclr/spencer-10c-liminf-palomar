module

public import Spencer.Asymptotic.Faces
public import Spencer.Asymptotic.TightSupport

@[expose] public section

/-!
# The four affine comparisons and the resulting information margin
-/

noncomputable section
open Real
namespace Spencer.Asymptotic.Envelope81
open Weak Differential Power
local notation "v₀" => Tilt.variance

def Fits (x a : ℝ) :=
  a ≤ 536/1000*x+(-115/1000) ∨ a ≤ 245/1000*x+56/1000 ∨
  a ≤ 115/1000*x+89/1000 ∨ a ≤ 39/1000

theorem band {P : Single} {s t m b : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t < 1) (hm : 0 ≤ m)
    (h₁ : Faces.Endpoint s m b) (h₂ : Faces.Endpoint t m b)
    (h₃ : 1-t^2 ≤ power v₀ P) (h₄ : power v₀ P ≤ 1-s^2) :
    log 2-B (1-power v₀ P) ≤ m*entropy v₀ P+b := by
  have h := mul_le_mul_of_nonneg_left (TightSupport.basic (P := P)) hm
  unfold Faces.Endpoint at h₁ h₂
  rcases Band.rate (show 0 ≤ 2*m by positivity) hs ht ht' h₃ h₄ with hk|hk <;> linarith

theorem fits {P : Single} (hb : entropy v₀ P ≤ 1282/1000) :
    Fits (entropy v₀ P) (log 2-B (1-power v₀ P)) := by
  rcases le_total (1-(9/10)^2) (power v₀ P) with h₁|h₁
  · exact Or.inl (band (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      Faces.first Faces.second.1 h₁ (TightSupport.range hb))
  right
  rcases le_total (1-(19/20)^2) (power v₀ P) with h₂|h₂
  · exact Or.inl (band (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      Faces.second.2 Faces.third.1 h₂ h₁)
  right
  rcases le_total (1-(79/80)^2) (power v₀ P) with h₃|h₃
  · exact Or.inl (band (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      Faces.third.2 Faces.last.1 h₃ h₂)
  right
  have ha := power_pos v₀ P
  have hx := Reduction.mono (x := (79/80)^2) (y := 1-power v₀ P)
    (by norm_num) (by linarith) (by linarith)
  have h := Faces.last.2
  unfold Faces.Endpoint at h
  linarith

set_option maxHeartbeats 4000000 in
theorem combine {x y a b d : ℝ} (ha : Fits x a) (hb : Fits y b)
    (hx : x ≤ 1282/1000) (hy : y ≤ 1282/1000) (h₀ : 93/1000 ≤ d)
    (h₂x : x/2+53/1000 ≤ d) (h₂y : y/2+53/1000 ≤ d)
    (h₄x : x/4+199/1000 ≤ d) (h₄y : y/4+199/1000 ≤ d)
    (hs : (x+y)/2-52/1000 ≤ d) :
    a+b+2/10000 < d := by
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> linarith

end Spencer.Asymptotic.Envelope81
