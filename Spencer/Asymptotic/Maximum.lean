module

public import Spencer.Asymptotic.Rate
public import Spencer.Asymptotic.Entropy

@[expose] public section

/-!
# Compact maximum principle for the entropy-power recursion

The strict lower cuts in Rate.lean suffice to extract a maximizer of a
continuous potential minus the local exponential cost, including when
some costs are infinite. This avoids arithmetic with extended reals.
-/

noncomputable section

open Set Filter Topology
namespace Spencer.Asymptotic.Rate

variable {ι X Y : Type*} [TopologicalSpace X]
variable {l : Filter ι} {b : ι → ℝ} {P : Family ι X}
variable {F : X → ℝ} {S : Set X}

theorem uniform_margin (hS : IsCompact S) (hF : Continuous F)
    (h : ∀ x ∈ S, Above P l b (F x) x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, Above P l b (F x + ε) x := by
  refine hS.induction_on (p := fun U ↦
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ U, Above P l b (F x + ε) x)
      ⟨1,one_pos,fun x hx ↦ (notMem_empty x hx).elim⟩ ?_ ?_ ?_
  · rintro t u htu ⟨ε,hε,hu⟩
    exact ⟨ε,hε,fun x hx ↦ hu x (htu hx)⟩
  · rintro t u ⟨ε,hε,ht⟩ ⟨δ,hδ,hu⟩
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    rintro x (hx|hx)
    · exact (ht x hx).weaken (add_le_add le_rfl (min_le_left _ _))
    · exact (hu x hx).weaken (add_le_add le_rfl (min_le_right _ _))
  · intro x hx
    obtain ⟨U,hU,hxU,s,hs,hf⟩ := h x hx
    let δ := (s - F x)/2
    have hδ : 0 < δ := by unfold δ; linarith
    have ho : IsOpen (U ∩ {y | F y < F x + δ}) := hU.inter (isOpen_lt hF continuous_const)
    refine ⟨_,mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds (x := x) ⟨hxU,show F x < F x + δ by linarith⟩),δ,hδ,?_⟩
    intro y hy
    refine ⟨U,hU,hy.1,s,?_,hf⟩
    have hy' : F y < F x + δ := hy.2
    unfold δ at *
    linarith

/-- An attained maximum t of F minus the local cost I. -/
structure Maximizes (P : Family ι X) (l : Filter ι) (b : ι → ℝ)
    (F : X → ℝ) (x : X) (t : ℝ) : Prop where
  attained : ¬ Above P l b (F x - t) x
  upper : ∀ y r, r < F y - t → Above P l b r y

theorem exists_maximizer [CompactSpace X] [l.NeBot] (hb : Tendsto b l atTop)
    (hF : Continuous F) (P : Family ι X) :
    ∃ x t, Maximizes P l b F x t := by
  let S := {t : ℝ | ∃ x, ¬ Above P l b (F x - t) x}
  obtain ⟨z,hz⟩ := exists_zero hb P
  have hn : S.Nonempty := ⟨F z,z,by simpa only [sub_self] using hz⟩
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨z,mem_univ z⟩
    hF.continuousOn
  have hbd : BddAbove S := by
    refine ⟨F y,?_⟩
    rintro t ⟨x,hx⟩
    apply le_trans _ (show F x ≤ F y from hy (mem_univ x))
    exact le_of_not_gt fun h ↦ hx (above_negative P x (sub_neg.mpr h))
  let t := sSup S
  have hlow : ∀ x r, r < F x - t → Above P l b r x := by
    intro x r hr
    by_contra h
    have hmem : F x - r ∈ S := ⟨x,by rwa [sub_sub_cancel]⟩
    have hle : F x - r ≤ t := le_csSup hbd hmem
    linarith
  have hmem : t ∈ S := by
    by_contra h
    have hc : ∀ x ∈ (Set.univ : Set X), Above P l b (F x - t) x :=
      fun x _ ↦ by by_contra hx; exact h ⟨x,hx⟩
    obtain ⟨ε,hε,hfast⟩ := uniform_margin isCompact_univ (hF.sub continuous_const) hc
    have ht : t ≤ t-ε := by
      apply csSup_le hn
      rintro s ⟨x,hx⟩
      by_contra! hs
      exact hx ((hfast x (mem_univ x)).weaken (by change F x - s ≤ F x - t + ε; linarith))
    exact ht.not_gt (sub_lt_self t hε)
  obtain ⟨x,hx⟩ := hmem
  exact ⟨x,t,hx,hlow⟩

variable [TopologicalSpace Y] {Q : Family ι Y} {f g parent : Y → X}

/-- The matching inequality forces the reverse inequality for the potential
at an attained maximum. Neither of the two child rates has to be attained
separately. -/
theorem Maximizes.reverse {x : X} {y : Y} {t d : ℝ}
    (h : Maximizes P l b F x t)
    (hy : ¬ Above Q l (fun i ↦ 2*b i) (F x-t) y)
    (hf : Continuous f) (hg : Continuous g)
    (hmatch : Conditional Q P l b f g y d) :
    F (f y) + F (g y) + d ≤ 2 * F x := by
  by_contra! hbad
  let ε := (F (f y)+F (g y)+d-2*F x)/2
  have he : 0 < ε := by unfold ε; linarith
  have hr := h.upper (f y) _ (sub_lt_self _ he)
  have hs := h.upper (g y) _ (sub_lt_self _ he)
  exact hy ((hmatch.add hf hg hr hs).weaken (by unfold ε; linarith))

def potential (N : X → ℝ) (x : X) : ℝ := B (1-N x)

/-- The normalized two-direction geometric entropy inequality. -/
def PowerLower (a b x d : ℝ) : Prop :=
  let c := (a+b)/2
  c * Real.exp (-(max a b)*d/c) ≤ x

theorem power_rigidity {a b x d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hx : x ≤ 1) (hd : 0 ≤ d)
    (hbl : PowerLower a b x d)
    (hrev : B (1-a)+B (1-b)+d ≤ 2 * B (1-x)) :
    a = b ∧ d = 0 ∧ x = a := by
  unfold PowerLower at hbl
  rcases le_total b a with h|h
  · rw [max_eq_left h] at hbl
    exact entropyPowerAtMaximum hb h ha' hd rfl hx hbl hrev (by simp) (by simp)
  · rw [max_eq_right h,add_comm a b] at hbl
    rw [add_comm (B (1-a)) (B (1-b))] at hrev
    obtain ⟨he,hd₀,hx'⟩ := entropyPowerAtMaximum ha h hb' hd rfl hx hbl hrev (by simp) (by simp)
    exact ⟨he.symm,hd₀,hx'.trans he⟩

/-- Abstract entropy-power principle for a uniform recursive family.
The assumptions separate the probabilistic matching estimate, the
geometric inequality, the classification of equality cases and the
escape estimate on these cases. -/
theorem entropy_power_rate [CompactSpace X] [T2Space X] [CompactSpace Y]
    [l.NeBot] (hb : Tendsto b l atTop) (N : X → ℝ)
    (hN : ∀ x, 0 < N x ∧ N x ≤ 1) (hF : Continuous (potential N))
    (hf : Continuous f) (hg : Continuous g) (hp : Continuous parent)
    (hstep : ∀ x r, Above P l b r x ↔ Above (Q.map parent) l (fun i ↦ 2*b i) r x)
    (classified : X → Prop)
    (hpair : ∀ y r, ¬ Above Q l (fun i ↦ 2*b i) r y →
      ∃ d, 0 ≤ d ∧ Conditional Q P l b f g y d ∧
        PowerLower (N (f y)) (N (g y)) (N (parent y)) d ∧
        (N (f y) = N (g y) → d = 0 → N (parent y) = N (f y) → classified (parent y)))
    (hcost : ∀ x, classified x → ∀ r < potential N x, Above P l b r x) :
    ∀ x, ∀ r < B (1-N x), Above P l b r x := by
  obtain ⟨x,t,hmax⟩ := exists_maximizer hb hF P
  have hx := hmax.attained
  have hb₂ : Tendsto (fun i ↦ 2*b i) l atTop := hb.const_mul_atTop (by norm_num)
  rw [hstep, contraction hb₂ hp] at hx
  push Not at hx
  obtain ⟨y,hy,hy'⟩ := hx
  subst x
  obtain ⟨d,hd,hm,hbl,heq⟩ := hpair y _ hy'
  have hrev := hmax.reverse hy' hf hg hm
  obtain ⟨hfg,hzero,hparent⟩ := power_rigidity
    (hN (f y)).1 (hN (g y)).1 (hN (f y)).2 (hN (g y)).2 (hN (parent y)).2 hd hbl hrev
  have hc := hcost _ (heq hfg hzero hparent)
  have ht : t ≤ 0 := le_of_not_gt fun ht ↦ hmax.attained (hc _ (sub_lt_self _ ht))
  intro z r hr
  apply hmax.upper
  unfold potential
  linarith

end Spencer.Asymptotic.Rate
