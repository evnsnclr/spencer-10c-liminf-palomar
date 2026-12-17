module

public import Spencer.Asymptotic.Empirical
public import Spencer.Asymptotic.Approx
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The local variational cost of an empirical matching

Every test of the matched probability measure against the product of
its marginals gives a local exponential bound, provided the right
coordinate admits a finite uniform approximation. At every point of
finite pair rate the resulting costs are bounded above. Their least
upper bound is therefore an ordinary nonnegative real number.
-/

noncomputable section

open MeasureTheory Finset Filter
open scoped BoundedContinuousFunction Topology
namespace Spencer.Asymptotic.Variational

open Spencer.Asymptotic.Uniform Spencer.Asymptotic.Tree Doubling Atomic Weak
open Rotation Lottery Rate Matching Empirical

abbrev Plane := ℝ × ℝ
abbrev TestFn := Plane →ᵇ ℝ

def product (ν : Pair) : Prob Plane := (first ν).val.prod (second ν).val

theorem continuous_product : Continuous product :=
  ProbabilityMeasure.continuous_prod.comp
    ((continuous_subtype_val.comp continuous_first).prodMk
      (continuous_subtype_val.comp continuous_second))

def payoff (T : Plane → ℝ) (ν : Pair) : ℝ :=
  (∫ z, T z ∂ν.val) - ((∫ z, Real.exp (T z) ∂(product ν)) - 1)

def expTest (T : TestFn) : TestFn :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => Real.exp (T z))
    T.continuous.rexp (Real.exp ‖T‖) (fun z => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using T.norm_coe_le_norm z)))

theorem continuous_payoff (T : TestFn) : Continuous (payoff T) :=
  ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction T).comp
    continuous_subtype_val).sub
    (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (expTest T)).comp
    continuous_product).sub continuous_const)

theorem integral_product (g : TestFn) (ν : Pair) :
    (∫ z, g z ∂(product ν)) =
      ∫ x : ℝ, (∫ y : ℝ, g (x,y) ∂(second ν).val) ∂(first ν).val := by
  exact integral_prod g (integrable_bcf g (product ν))

theorem empirical_integral (g : TestFn) (i : Index) (x y : Sample i) (π : Perm i.order) :
    (∫ z, g z ∂(product (pair i (x,y,π)))) =
      mean (fun j => mean (fun k => g (values i x j,values i y k))) := by
  rw [integral_product,first_pair,second_pair]
  unfold observe Source.observe
  simp_rw [integral_state (order_pos i) ((source i).valid x.1),
    integral_state (order_pos i) ((source i).valid y.1)]
  rfl

theorem score_mean {n : ℕ} (hn : 0 < n) (T : Fin n → Fin n → ℝ) (π : Perm n) :
    Match.score id T π =
      mean (fun j => T j (π j)) - (mean (fun j => mean (fun k => Real.exp (T j k))) - 1) := by
  have hp : (n : ℝ) ≠ 0 := by positivity
  simp only [Match.score,id_eq,mean,Fintype.card_fin,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul, mul_one]
  rw [sub_div,sub_div _ (n : ℝ),div_self hp]

theorem payoff_pair (T : TestFn) (i : Index) (x y : Sample i) (π : Perm i.order) :
    payoff T (pair i (x,y,π)) =
      Match.score id (fun j k => T (values i x j,values i y k)) π := by
  rw [score_mean (order_pos i),payoff,integral_pair]
  rw [show (∫ z, Real.exp (T z) ∂(product (pair i (x,y,π)))) =
    mean (fun j => mean (fun k => Real.exp (T (values i x j,values i y k)))) from
    empirical_integral (expTest T) i x y π]

def Table (T : TestFn) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ β : Type, ∃ _ : Fintype β,
    ∃ (b : ℝ → β) (φ : ℝ → β → ℝ), ∀ l r,
      φ l (b r) ≤ T (l,r) ∧ T (l,r) ≤ φ l (b r) + δ

theorem test {T : TestFn} (h : Table T) : Test pair (payoff T) :=
  test_of_table pair (fun l r => T (l,r)) order_pos h values values _
    (continuous_payoff T) (payoff_pair T)

theorem zero_table : Table 0 := by
  intro δ hδ
  exact ⟨Unit,inferInstance,fun _ => (),fun _ _ => 0,fun _ _ => ⟨le_rfl,
    (zero_add δ).symm ▸ hδ.le⟩⟩

theorem payoff_zero (ν : Pair) : payoff (0 : TestFn) ν = 0 := by
  simp [payoff,measureReal_def]

def costs (ν : Pair) : Set ℝ := {r | ∃ T : TestFn, Table T ∧ r = payoff T ν}

theorem zero_mem (ν : Pair) : 0 ∈ costs ν :=
  ⟨0,zero_table,(payoff_zero ν).symm⟩

theorem condition_of_mem {ν : Pair} {d : ℝ} (hd : d ∈ costs ν) :
    Conditional Q P depthFilter speed first second ν d := by
  obtain ⟨T,hT,rfl⟩ := hd
  exact condition (witness_of_tests pair (fun _ h => ⟨_,test hT,h⟩))

theorem upper {ν : Pair} {r : ℝ}
    (h : ¬ Above Q depthFilter (fun i => 2*speed i) r ν)
    {d : ℝ} (hd : d ∈ costs ν) : d ≤ 2*r := by
  by_contra! he
  have hn : (2*r-d)/4 < 0 := by linarith
  have hh := (condition_of_mem hd).add continuous_first continuous_second
    (above_negative P (first ν) hn) (above_negative P (second ν) hn)
  exact h (hh.weaken (by linarith))

def information (ν : Pair) := sSup (costs ν)

theorem finite_information {ν : Pair} {r : ℝ}
    (h : ¬ Above Q depthFilter (fun i => 2*speed i) r ν) :
    0 ≤ information ν ∧ information ν ≤ 2*r ∧
    (∀ T : TestFn, Table T → payoff T ν ≤ information ν) ∧
    Conditional Q P depthFilter speed first second ν (information ν) := by
  have hb : BddAbove (costs ν) := ⟨2*r,fun _ hd => upper h hd⟩
  have hn : (costs ν).Nonempty := ⟨0,zero_mem ν⟩
  refine ⟨le_csSup hb (zero_mem ν),csSup_le hn (fun _ hd => upper h hd),
    fun T ht => le_csSup hb ⟨T,ht,rfl⟩,?_⟩
  apply condition
  apply witness_of_tests
  intro t ht
  obtain ⟨d,⟨T,hT,rfl⟩,hd⟩ := exists_lt_of_lt_csSup hn ht
  exact ⟨_,test hT,hd⟩

theorem radius (n : ℕ) : -(n : ℝ) ≤ n := by
  exact neg_le_self (Nat.cast_nonneg _)

abbrev Box (n : ℕ) := Set.Icc (-(n : ℝ)) n

def proj (n : ℕ) : ℝ → Box n := Set.projIcc _ _ (radius n)

theorem continuous_proj (n : ℕ) : Continuous (proj n) := continuous_projIcc

def clamp (n : ℕ) (z : Plane) : Plane :=
  ((proj n z.1 : ℝ),(proj n z.2 : ℝ))

theorem continuous_clamp (n : ℕ) : Continuous (clamp n) :=
  (continuous_subtype_val.comp ((continuous_proj n).comp continuous_fst)).prodMk
    (continuous_subtype_val.comp ((continuous_proj n).comp continuous_snd))

def restrictTest (T : TestFn) (n : ℕ) : TestFn :=
  T.compContinuous ⟨clamp n,continuous_clamp n⟩

theorem table_restrict (T : TestFn) (n : ℕ) : Table (restrictTest T n) := by
  intro δ hδ
  let U (x y : Box n) := T (x,y)
  have hc : Continuous (fun p : Box n × Box n => U p.1 p.2) :=
    T.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  obtain ⟨β,hβ,b,φ,hφ⟩ := quantize U hc δ hδ
  exact ⟨β,hβ,fun x => b (proj n x),fun x => φ (proj n x),
    fun x y => hφ (proj n x) (proj n y)⟩

theorem eventually_proj (x : ℝ) :
    ∀ᶠ n in atTop, ((proj n x) : ℝ) = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |x|)] with n hn
  have hx := abs_le.mp hn
  unfold proj
  rw [Set.projIcc_of_mem _ hx]

theorem eventually_clamp (z : Plane) :
    ∀ᶠ n in atTop, clamp n z = z := by
  filter_upwards [eventually_proj z.1,eventually_proj z.2] with n hn hn'
  exact Prod.ext hn hn'

theorem clamp_integral (T : TestFn) (μ : Prob Plane) :
    Tendsto (fun n => ∫ z, T (clamp n z) ∂μ) atTop (𝓝 (∫ z, T z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖T‖)
    (fun n => (T.continuous.comp (continuous_clamp n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => T.norm_coe_le_norm _) ?_
  exact Eventually.of_forall fun z => tendsto_const_nhds.congr'
    ((eventually_clamp z).mono fun n hn => congrArg T hn.symm)

theorem payoff_tendsto (T : TestFn) (ν : Pair) :
    Tendsto (fun n => payoff (restrictTest T n) ν) atTop (𝓝 (payoff T ν)) :=
  (clamp_integral T ν.val).sub
    ((clamp_integral (expTest T) (product ν)).sub tendsto_const_nhds)

def Supports (ν : Pair) (d : ℝ) : Prop := ∀ T : TestFn, payoff T ν ≤ d

theorem finite_cost {ν : Pair} {r : ℝ}
    (h : ¬ Above Q depthFilter (fun i => 2*speed i) r ν) :
    ∃ d, 0 ≤ d ∧ d ≤ 2*r ∧
      Conditional Q P depthFilter speed first second ν d ∧ Supports ν d := by
  obtain ⟨hd,hu,ht,hc⟩ := finite_information h
  refine ⟨_,hd,hu,hc,fun T => ?_⟩
  exact le_of_tendsto (payoff_tendsto T ν)
    (Eventually.of_forall fun n => ht _ (table_restrict T n))

theorem Supports.lower {ν : Pair} {d : ℝ} (h : Supports ν d)
    {T : Plane → ℝ} (hm : Measurable T) (hi : Integrable T ν.val)
    (he : Integrable (fun z => Real.exp (T z)) (product ν)) :
    payoff T ν ≤ d :=
  Approx.comparison (μ := (ν.val : Measure Plane)) (ν := (product ν : Measure Plane))
    h hm hi he

theorem Supports.bounded {ν : Pair} {d : ℝ} (h : Supports ν d)
    {T : Plane → ℝ} (hm : Measurable T) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, |T z| ≤ M) :
    payoff T ν ≤ d :=
  Approx.bounded (μ := (ν.val : Measure Plane)) (ν := (product ν : Measure Plane))
    h hm hM hb

theorem Supports.independent {ν : Pair} (h : Supports ν 0) : ν.val = product ν := by
  apply Subtype.ext
  exact Approx.equal_of_zero (μ := (ν.val : Measure Plane)) (ν := (product ν : Measure Plane)) h

end Spencer.Asymptotic.Variational
