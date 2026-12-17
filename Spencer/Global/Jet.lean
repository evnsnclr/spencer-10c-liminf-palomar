module

public import Spencer.Global.Core
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Derivative rules for variations of a potential at zero -/

open Filter Set Topology
noncomputable section
namespace Spencer.Global.Jet

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem first (h : Jet f a b) : HasDerivAt f a 0 := by
  obtain ⟨df, hd, rfl, _⟩ := h
  exact hd.self_of_nhds

theorem continuous (h : Jet f a b) : ContinuousAt f 0 := h.first.continuousAt

theorem second (h : Jet f a b) : HasDerivAt (deriv f) b 0 := by
  obtain ⟨df, hd, _, he⟩ := h
  exact he.congr_of_eventuallyEq (hd.mono fun _ hi => hi.deriv)

theorem congr (h : Jet f a b) (ha : a = c) (hb : b = d) : Jet f c d :=
  ha ▸ hb ▸ h

theorem const (a : ℝ) : Jet (fun _ => a) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t a, rfl, hasDerivAt_const _ _⟩

theorem affine (x v : ℝ) : Jet (fun t => x + t * v) v 0 := by
  refine ⟨fun _ => v, Eventually.of_forall fun t => ?_, rfl, hasDerivAt_const _ _⟩
  simpa using (((hasDerivAt_id' t).mul_const v).const_add x)

theorem add (h : Jet f a b) (k : Jet g c d) :
    Jet (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨df, hf, rfl, hdf⟩ := h
  obtain ⟨dg, hg, rfl, hdg⟩ := k
  exact ⟨_, (hf.and hg).mono fun _ hl => hl.1.fun_add hl.2, rfl, hdf.fun_add hdg⟩

theorem sub (h : Jet f a b) (k : Jet g c d) :
    Jet (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨df, hf, rfl, hdf⟩ := h
  obtain ⟨dg, hg, rfl, hdg⟩ := k
  exact ⟨_, (hf.and hg).mono fun _ hl => hl.1.fun_sub hl.2, rfl, hdf.fun_sub hdg⟩

theorem mul (h : Jet f a b) (k : Jet g c d) :
    Jet (fun t => f t * g t) (a * g 0 + f 0 * c) (b * g 0 + 2 * a * c + f 0 * d) := by
  obtain ⟨df, hf, rfl, hdf⟩ := h
  obtain ⟨dg, hg, rfl, hdg⟩ := k
  refine ⟨fun t => df t * g t + f t * dg t,
    (hf.and hg).mono (fun _ hl => hl.1.fun_mul hl.2), rfl, ?_⟩
  convert (hdf.fun_mul hg.self_of_nhds).fun_add (hf.self_of_nhds.fun_mul hdg) using 1 <;> try rfl
  ring

theorem const_mul (u : ℝ) (h : Jet f a b) :
    Jet (fun t => u * f t) (u*a) (u*b) := by
  simpa using (const u).mul h

theorem mul_const (h : Jet f a b) (u : ℝ) :
    Jet (fun t => f t * u) (a*u) (b*u) := by
  simpa using h.mul (const u)

theorem div_const (h : Jet f a b) (u : ℝ) :
    Jet (fun t => f t / u) (a/u) (b/u) := by
  simpa only [div_eq_mul_inv] using h.mul_const u⁻¹

theorem neg (h : Jet f a b) : Jet (fun t => -f t) (-a) (-b) := by
  simpa using h.const_mul (-1)

theorem exp (h : Jet f a b) :
    Jet (fun t => Real.exp (f t)) (Real.exp (f 0) * a) (Real.exp (f 0) * (a^2 + b)) := by
  obtain ⟨df, hf, rfl, hdf⟩ := h
  refine ⟨fun t => Real.exp (f t) * df t, hf.mono (fun _ hi => hi.exp), rfl, ?_⟩
  convert hf.self_of_nhds.exp.fun_mul hdf using 1 <;> try rfl
  ring

theorem inv (h : Jet f a b) (h0 : f 0 ≠ 0) :
    Jet (fun t => (f t)⁻¹) (-a / f 0 ^ 2) (2 * a ^ 2 / f 0 ^ 3 - b / f 0 ^ 2) := by
  have hn := h.continuous.eventually_ne h0
  obtain ⟨df, hf, rfl, hdf⟩ := h
  refine ⟨fun t => -df t / f t ^ 2, (hf.and hn).mono (fun _ hi => hi.1.inv hi.2), rfl, ?_⟩
  convert hdf.neg.div (hf.self_of_nhds.pow 2) (pow_ne_zero 2 h0) using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i, Jet (f i) (a i) (b i)) :
    Jet (fun t => ∑ i, f i t) (∑ i, a i) (∑ i, b i) := by
  unfold Jet at h
  choose df hd h0 he using h
  refine ⟨fun t => ∑ i, df i t, ?_, by simp only [h0], HasDerivAt.fun_sum fun i _ => he i⟩
  filter_upwards [eventually_all.mpr hd] with t ht
  exact HasDerivAt.fun_sum fun i _ => ht i

theorem comp (h : Jet f a b) {g' : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝 (f 0), HasDerivAt g (g' x) x)
    (hg' : HasDerivAt g' c (f 0)) :
    Jet (fun t => g (f t)) (g' (f 0) * a) (c * a^2 + g' (f 0) * b) := by
  have ht := h.continuous.tendsto.eventually hg
  obtain ⟨df, hf, rfl, hdf⟩ := h
  refine ⟨fun t => g' (f t) * df t, (ht.and hf).mono
    (fun t hi => hi.1.comp t hi.2), rfl, ?_⟩
  convert (hg'.comp 0 hf.self_of_nhds).fun_mul hdf using 1 <;> try rfl
  simp only [Function.comp_apply]
  ring

theorem comp_zero (h : Jet f 0 b) {g' : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝 (f 0), HasDerivAt g (g' x) x)
    (hg' : DifferentiableAt ℝ g' (f 0)) :
    Jet (fun t => g (f t)) 0 (g' (f 0) * b) := by
  simpa using h.comp hg hg'.hasDerivAt

theorem localMax (h : Jet f 0 b) (hb : b < 0) : IsLocalMax f 0 :=
  isLocalMax_of_deriv_deriv_neg (by rw [h.second.deriv]; exact hb) h.first.deriv h.continuous

theorem nonneg (h : Jet f a b) (hm : IsLocalMin f 0) : 0 ≤ b := by
  by_contra! hn
  have hv : a = 0 := h.first.deriv.symm.trans hm.deriv_eq_zero
  have hM := (h.congr hv rfl).localMax hn
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm, hM] with t ht ht'
    exact le_antisymm ht' ht
  have he' := he.deriv.deriv_eq
  rw [h.second.deriv] at he'
  simp at he'
  exact hn.ne he'

end Spencer.Global.Jet
