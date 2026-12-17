module

public import Spencer.Asymptotic.Replica

@[expose] public section

/-!
# Reducing an integral constraint to two atoms

Let s have fixed mean r. If the inner integrals of a nonnegative map
are bounded in every two-point law with this mean, an affine function
of s majorizes the inner integrals. Integrability of individual
sections follows from positivity and the two endpoint comparisons.
-/

noncomputable section

open MeasureTheory Real Filter
namespace Spencer.Asymptotic.Chord

open Variational

variable {r : ℝ} {s F : ℝ → ℝ} {G : Plane → ℝ}

def left (r t u : ℝ) := (u-r)/(u-t)
def right (r t u : ℝ) := (r-t)/(u-t)

theorem weights {t u : ℝ} (ht : t ≤ r) (hu : r < u) :
    0 < left r t u ∧ 0 ≤ right r t u ∧ left r t u + right r t u = 1 := by
  have h := sub_pos.mpr (ht.trans_lt hu)
  unfold left right
  refine ⟨div_pos (sub_pos.mpr hu) h,div_nonneg (sub_nonneg.mpr ht) h.le,?_⟩
  rw [← add_div,show u-r+(r-t) = u-t by ring,div_self h.ne']

def Chords (s F : ℝ → ℝ) (r : ℝ) :=
  ∀ y z, s y ≤ r → r < s z →
    left r (s y) (s z)*F y+right r (s y) (s z)*F z ≤ 1

theorem clear (h : Chords s F r) {y z : ℝ} (hy : s y ≤ r) (hz : r < s z) :
    (s z-r)*F y + (r-s y)*F z ≤ s z-s y := by
  have hk := h _ _ hy hz
  unfold left right at hk
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    div_le_one (sub_pos.mpr (hy.trans_lt hz))] at hk
  exact hk

theorem affine (h : Chords s F r) {a b : ℝ} (ha : s a < r) (hb : r < s b) :
    ∃ k : ℝ, ∀ y, F y ≤ 1+k*(s y-r) := by
  let S := {t : ℝ | ∃ z, r < s z ∧ t = (F z-1)/(s z-r)}
  have hn : S.Nonempty := ⟨_,b,hb,rfl⟩
  have hu (y : ℝ) (hy : s y < r) :
      (1-F y)/(r-s y) ∈ upperBounds S := by
    rintro _ ⟨z,hz,rfl⟩
    rw [div_le_div_iff₀ (sub_pos.mpr hz) (sub_pos.mpr hy)]
    linarith [clear h hy.le hz]
  refine ⟨sSup S,fun y => ?_⟩
  rcases lt_trichotomy (s y) r with hy|hy|hy
  · have hk := csSup_le hn (hu y hy)
    rw [le_div_iff₀ (sub_pos.mpr hy)] at hk
    linarith
  · have hk := clear h hy.le hb
    rw [hy] at hk ⊢
    nlinarith [sub_pos.mpr hb]
  · have hk := le_csSup (show BddAbove S from ⟨_,hu _ ha⟩)
      (show (F y-1)/(s y-r) ∈ S from ⟨y,hy,rfl⟩)
    rw [div_le_iff₀ (sub_pos.mpr hy)] at hk
    linarith

def blend (s : ℝ → ℝ) (G : Plane → ℝ) (r y z x : ℝ) :=
  left r (s y) (s z)*G (x,y)+right r (s y) (s z)*G (x,z)

def Valid (s : ℝ → ℝ) (G : Plane → ℝ) (r : ℝ) :=
  ∀ y z, s y ≤ r → r < s z →
    Integrable (blend s G r y z) ∧ (∫ x, blend s G r y z x) ≤ 1

theorem sections (hg : Continuous G) (hp : ∀ w, 0 < G w)
    (h : Valid s G r) {a b : ℝ} (ha : s a < r) (hb : r < s b) (y : ℝ) :
    Integrable (fun x => G (x,y)) := by
  have hm : Continuous (fun x => G (x,y)) := hg.comp (continuous_id.prodMk continuous_const)
  rcases le_or_gt (s y) r with hy|hy
  · obtain ⟨hl,hr,_⟩ := weights hy hb
    refine ((h y b hy hb).1.div_const (left r (s y) (s b))).mono_nonneg
      hm.aestronglyMeasurable (Eventually.of_forall fun x => (hp (x,y)).le)
      (Eventually.of_forall fun x => ?_)
    rw [le_div_iff₀ hl,mul_comm]
    exact le_add_of_nonneg_right (mul_nonneg hr (hp _).le)
  · have hl := (weights ha.le hy).1
    have hr : 0 < right r (s a) (s y) :=
      div_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hy))
    refine ((h a y ha.le hy).1.div_const (right r (s a) (s y))).mono_nonneg
      hm.aestronglyMeasurable (Eventually.of_forall fun x => (hp (x,y)).le)
      (Eventually.of_forall fun x => ?_)
    rw [le_div_iff₀ hr,mul_comm]
    exact le_add_of_nonneg_left (mul_nonneg hl.le (hp _).le)

theorem chords_of_valid (hg : Continuous G) (hp : ∀ w, 0 < G w)
    (h : Valid s G r) {a b : ℝ} (ha : s a < r) (hb : r < s b) :
    Chords s (fun y => ∫ x, G (x,y)) r := by
  intro y z hy hz
  have hi := sections hg hp h ha hb
  have hk := (h y z hy hz).2
  unfold blend at hk
  rw [integral_add ((hi y).const_mul _) ((hi z).const_mul _),
    integral_const_mul,integral_const_mul] at hk
  exact hk

theorem product {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hg : Continuous G) (hp : ∀ w, 0 < G w)
    (h : Valid s G r) {a b : ℝ} (ha : s a < r) (hb : r < s b)
    (hi : Integrable s μ) (he : (∫ y, s y ∂μ) = r) :
    Integrable G (volume.prod μ) ∧ (∫ w, G w ∂(volume.prod μ)) ≤ 1 := by
  obtain ⟨k,hk⟩ := affine (chords_of_valid hg hp h ha hb) ha hb
  have hj : Integrable (fun y => s y-r) μ := hi.sub (integrable_const r)
  have hu : Integrable (fun y => 1+k*(s y-r)) μ :=
    (integrable_const _).add (hj.const_mul k)
  obtain ⟨h₁,h₂⟩ := Replica.product_bound hg.stronglyMeasurable hp hu
    (sections hg hp h ha hb) hk
  rw [integral_add (integrable_const _) (hj.const_mul k),integral_const_mul,
    integral_sub hi (integrable_const _),he] at h₂
  exact ⟨h₁,by simpa using h₂⟩

end Spencer.Asymptotic.Chord
