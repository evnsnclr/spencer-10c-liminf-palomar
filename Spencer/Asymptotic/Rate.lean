module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Local exponential upper bounds on compact state spaces

The local rate is encoded by its strict lower cuts, so an impossible event
causes no special log-zero case. The underlying directed filter is arbitrary.
In particular its indices can include the full ensemble of starting matrices.
-/

noncomputable section
open Set Filter Real Topology
namespace Spencer.Asymptotic.Rate

/-- Only the union bound and monotonicity of probabilities are needed.
The framework also applies to outer probabilities of nonmeasurable sets. -/
structure Family (ι X : Type*) where
  mass : ι → Set X → ℝ
  empty : ∀ i, mass i ∅ = 0
  univ : ∀ i, mass i Set.univ = 1
  mono : ∀ i ⦃S T⦄, S ⊆ T → mass i S ≤ mass i T
  union : ∀ i S T, mass i (S ∪ T) ≤ mass i S + mass i T

variable {ι X Y : Type*} {l : Filter ι} {b : ι → ℝ}
variable {P : Family ι X} {r s : ℝ} {S T : Set X}

def Fast (P : Family ι X) (l : Filter ι) (b : ι → ℝ) (r : ℝ) (S : Set X) : Prop :=
  ∃ s : ℝ, r < s ∧ ∀ᶠ i in l, P.mass i S ≤ exp (-s*b i)

theorem Fast.empty : Fast P l b r ∅ :=
  ⟨r+1,by linarith,Eventually.of_forall fun i ↦ (P.empty i).le.trans (exp_pos _).le⟩

theorem Fast.subset (h : Fast P l b r T) (hst : S ⊆ T) : Fast P l b r S := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,h.mono fun i hi ↦ (P.mono i hst).trans hi⟩

theorem Fast.weaken (h : Fast P l b s T) (hrs : r ≤ s) : Fast P l b r T := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,hrs.trans_lt ht,h⟩

theorem Fast.at_rate (h : Fast P l b r S) (hb : Tendsto b l atTop) :
    ∀ᶠ i in l, P.mass i S ≤ exp (-r*b i) := by
  obtain ⟨s,hs,h⟩ := h
  filter_upwards [h,hb.eventually (eventually_ge_atTop 0)] with i hi hi₀
  exact hi.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs.le) hi₀))

theorem Family.mass_nonneg (P : Family ι X) (i : ι) (S : Set X) :
    0 ≤ P.mass i S := (P.empty i).symm.le.trans (P.mono i (empty_subset S))

theorem Fast.union (hS : Fast P l b r S) (hT : Fast P l b r T)
    (hb : Tendsto b l atTop) : Fast P l b r (S ∪ T) := by
  obtain ⟨s,hs,hS⟩ := hS
  obtain ⟨u,hu,hT⟩ := hT
  let w := min s u
  obtain ⟨t,hrt,htw⟩ := exists_between (lt_min hs hu)
  have hp : 0 < w-t := sub_pos.mpr htw
  refine ⟨t,hrt,?_⟩
  filter_upwards [hS,hT,hb.eventually (eventually_ge_atTop (1/(w-t)))] with i h₁ h₂ hi
  have bi : 0 ≤ b i := (by positivity : 0 ≤ 1/(w-t)).trans hi
  have he : 2 ≤ exp ((w-t)*b i) := by
    have h₃ := (div_le_iff₀ hp).mp hi
    linarith only [h₃,Real.add_one_le_exp ((w-t)*b i)]
  calc
    _ ≤ P.mass i S + P.mass i T := P.union i S T
    _ ≤ exp (-w*b i) + exp (-w*b i) :=
      add_le_add (h₁.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left s u)) bi)))
        (h₂.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_right s u)) bi)))
    _ = 2*exp (-w*b i) := (two_mul _).symm
    _ ≤ exp ((w-t)*b i) * exp (-w*b i) :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = exp (-t*b i) := by rw [← Real.exp_add]; congr 1; ring

variable [TopologicalSpace X]

/-- The strict lower cut I(x)>r for the local exponential cost. -/
def Above (P : Family ι X) (l : Filter ι) (b : ι → ℝ) (r : ℝ) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Fast P l b r U

theorem above_open : IsOpen {x | Above P l b r x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU,hx,h⟩ := hx
  exact Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy ↦ ⟨U,hU,hy,h⟩)

theorem Above.weaken {x : X} (h : Above P l b s x) (hrs : r ≤ s) :
    Above P l b r x := by
  obtain ⟨U,hU,hx,hf⟩ := h
  exact ⟨U,hU,hx,hf.weaken hrs⟩

theorem above_negative (P : Family ι X) (x : X)
    (hr : r < 0) : Above P l b r x := by
  refine ⟨univ,isOpen_univ,mem_univ _,0,hr,?_⟩
  exact Eventually.of_forall fun i ↦ by simp [P.univ]


theorem compact_fast_open (hb : Tendsto b l atTop) (hS : IsCompact S)
    (h : ∀ x ∈ S, Above P l b r x) :
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ Fast P l b r U := by
  refine hS.induction_on (p := fun T ↦ ∃ U, IsOpen U ∧ T ⊆ U ∧ Fast P l b r U)
    ⟨∅,isOpen_empty,Set.Subset.rfl,Fast.empty⟩ ?_ ?_ ?_
  · rintro s t hst ⟨U,hU,ht,hf⟩
    exact ⟨U,hU,hst.trans ht,hf⟩
  · rintro s t ⟨U,hU,hs,hf⟩ ⟨V,hV,ht,hg⟩
    exact ⟨U ∪ V,hU.union hV,Set.union_subset_union hs ht,hf.union hg hb⟩
  · intro x hx
    obtain ⟨U,hU,hxU,hf⟩ := h x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU),U,hU,Set.Subset.rfl,hf⟩

/-- Uniform upper bound over a compact set. -/
theorem compact_fast (hb : Tendsto b l atTop) (hS : IsCompact S)
    (h : ∀ x ∈ S, Above P l b r x) : Fast P l b r S := by
  obtain ⟨_,_,hsub,hf⟩ := compact_fast_open hb hS h
  exact hf.subset hsub

def Family.map (P : Family ι X) (f : X → Y) : Family ι Y where
  mass i S := P.mass i (f ⁻¹' S)
  empty := P.empty
  univ := P.univ
  mono i _ _ h := P.mono i (preimage_mono h)
  union i S T := P.union i (f ⁻¹' S) (f ⁻¹' T)


/-- The conditional matching estimate needed for the local recurrence.
All polynomial prefactors can be absorbed by the arbitrary ε loss. -/
def Conditional (P : Family ι X) (Q : Family ι Y) (l : Filter ι) (b : ι → ℝ)
    (f g : X → Y) (x : X) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U, IsOpen U ∧ x ∈ U ∧
    ∀ᶠ i in l, ∀ V W,
      P.mass i (U ∩ f ⁻¹' V ∩ g ⁻¹' W) ≤
        exp (-(d-ε)*b i) * Q.mass i V * Q.mass i W

theorem Conditional.add [TopologicalSpace Y] {Q : Family ι Y}
    {f g : X → Y} {x : X} {d : ℝ} (h : Conditional P Q l b f g x d)
    (hf : Continuous f) (hg : Continuous g)
    (hr : Above Q l b r (f x)) (hs : Above Q l b s (g x)) :
    Above P l (fun i ↦ 2*b i) ((r+s+d)/2) x := by
  obtain ⟨V,hV,hxV,r',hr',h₁⟩ := hr
  obtain ⟨W,hW,hxW,s',hs',h₂⟩ := hs
  obtain ⟨U,hU,hxU,h₀⟩ := h (r'-r) (sub_pos.mpr hr')
  refine ⟨U ∩ f ⁻¹' V ∩ g ⁻¹' W,(hU.inter (hV.preimage hf)).inter (hW.preimage hg),
    ⟨⟨hxU,hxV⟩,hxW⟩,(r+s'+d)/2,by linarith,?_⟩
  filter_upwards [h₀,h₁,h₂] with i hi hi₁ hi₂
  refine (hi V W).trans ?_
  calc
    _ ≤ exp (-(d-(r'-r))*b i) * exp (-r'*b i) * exp (-s'*b i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hi₁ (exp_pos _).le) hi₂
        (Q.mass_nonneg _ _) (by positivity)
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

variable [CompactSpace X]

theorem exists_zero [l.NeBot] (hb : Tendsto b l atTop) (P : Family ι X) :
    ∃ x, ¬ Above P l b 0 x := by
  by_contra! h
  have h₀ : Fast P l b 0 univ := compact_fast hb isCompact_univ fun x _ ↦ h x
  obtain ⟨s,hs,hf⟩ := h₀
  obtain ⟨i,hi,hi'⟩ := (hf.and (hb.eventually (eventually_gt_atTop 0))).exists
  rw [P.univ, Real.one_le_exp_iff] at hi
  exact hi.not_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hi')

/-- The strict-cut version of I(y)=min {J(x) | f(x)=y}, allowing infinite
rates and empty fibers. -/
theorem contraction [TopologicalSpace Y] [T2Space Y] (hb : Tendsto b l atTop)
    {f : X → Y} (hf : Continuous f) (y : Y) :
    Above (P.map f) l b r y ↔ ∀ x, f x = y → Above P l b r x := by
  constructor
  · rintro ⟨U,hU,hy,h⟩ x hxy
    exact ⟨f ⁻¹' U,hU.preimage hf,show f x ∈ U by rwa [hxy],h⟩
  · intro h
    have hc : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf).isCompact
    obtain ⟨U,hU,hsub,hfast⟩ := compact_fast_open (P := P) (r := r) hb hc (fun x hx ↦ h x hx)
    have ho : IsOpen (f '' Uᶜ)ᶜ := (hU.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
    have hyn : y ∈ (f '' Uᶜ)ᶜ := by
      rintro ⟨x,hx,hxy⟩
      exact hx (hsub (show f x ∈ ({y} : Set Y) from hxy))
    refine ⟨_,ho,hyn,?_⟩
    change Fast P l b r (f ⁻¹' (f '' Uᶜ)ᶜ)
    exact hfast.subset (fun x hx ↦ by
      by_contra hx'
      exact hx ⟨x,hx',rfl⟩)

/-- Transfer a strict local gap on the cap face to a uniform estimate on
a thicker closed superlevel set, preserving exponential rate r. -/
theorem robust_upper (hb : Tendsto b l atTop) {F : X → ℝ} (hf : Continuous F)
    (h : ∀ x, 1 ≤ F x → Above P l b r x) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in l, P.mass i {x | 1-η ≤ F x} ≤ exp (-r*b i) := by
  let V := {x | Above P l b r x}
  have hc : IsCompact Vᶜ := (show IsOpen V from above_open).isClosed_compl.isCompact
  have hη : ∃ η : ℝ, 0 < η ∧ ∀ x, 1-η ≤ F x → x ∈ V := by
    by_cases hn : (Vᶜ).Nonempty
    · obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
      have hlt : F x < 1 := lt_of_not_ge fun he ↦ hx (h x he)
      refine ⟨(1-F x)/2,by linarith,?_⟩
      intro y hy
      by_contra hy'
      have hle : F y ≤ F x := hmax (show y ∈ Vᶜ from hy')
      linarith
    · exact ⟨1,one_pos,fun y _ ↦ by by_contra hy; exact hn ⟨y,hy⟩⟩
  obtain ⟨η,hη,hsub⟩ := hη
  exact ⟨η,hη,(compact_fast hb (isClosed_le continuous_const hf).isCompact
    (fun x hx ↦ hsub x hx)).at_rate hb⟩

end Spencer.Asymptotic.Rate
