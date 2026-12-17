module

public import Spencer.Asymptotic.Entropy
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Sharp directional concentration for the escaped-energy estimate

For every unit vector in Rⁿ and 0 < u < 1, the fraction of signs whose
scalar product with the vector is at least u√n is at most exp(-n B(u²)).
The calculation retains the binary rate all the way to u approaching 1.
-/

noncomputable section

open Real Set Finset
namespace Spencer.Asymptotic

private def ratio (x : ℝ) := sinh x / (x * cosh x)

private lemma mul_sinh_cosh (x : ℝ) (hx : 0 ≤ x) :
    x ≤ sinh x * cosh x := by
  let f (y : ℝ) := sinh y * cosh y - y
  have hd (y : ℝ) : HasDerivAt f (2 * sinh y ^ 2) y := by
    have h := ((Real.hasDerivAt_sinh y).mul (Real.hasDerivAt_cosh y)).sub (hasDerivAt_id' y)
    convert h using 1 <;> try rfl
    nlinarith [Real.cosh_sq y]
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun y _ ↦ (hd y).continuousAt.continuousWithinAt
    · exact fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      positivity
  have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simpa [f] using h

private lemma ratio_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt ratio ((x - sinh x * cosh x) / (x * cosh x) ^ 2) x := by
  have hp := Real.cosh_pos x
  have h := (Real.hasDerivAt_sinh x).div ((hasDerivAt_id' x).mul
    (Real.hasDerivAt_cosh x)) (mul_pos hx hp).ne'
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply]
  congr 1
  rw [show cosh x * (x * cosh x) = x * cosh x ^ 2 by ring, Real.cosh_sq]
  ring

private lemma ratio_decreasing : AntitoneOn ratio (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx ↦ (ratio_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (ratio_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(ratio_deriv hp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mul_sinh_cosh x hp.le)) (sq_nonneg _)

private def tilt (z x : ℝ) := log (cosh x) - ratio z / 2 * x ^ 2

private lemma tilt_deriv (z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tilt z) (x * (ratio x - ratio z)) x := by
  have hp := Real.cosh_pos x
  have h := ((Real.hasDerivAt_cosh x).log hp.ne').sub
    (((hasDerivAt_id' x).pow 2).const_mul (ratio z / 2))
  convert h using 1 <;> try rfl
  unfold ratio
  field_simp
  ring

private lemma tilt_continuous (z : ℝ) : Continuous (tilt z) := by
  exact (Real.continuous_cosh.log (fun x ↦ (Real.cosh_pos x).ne')).sub
    (continuous_const.mul (continuous_id.pow 2))

private lemma tilt_max {z : ℝ} (hz : 0 < z) (x : ℝ) (hx : 0 ≤ x) :
    tilt z x ≤ tilt z z := by
  rcases le_total x z with h|h
  · have hm : MonotoneOn (tilt z) (Icc x z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x z) (tilt_continuous z).continuousOn
      · intro y hy
        rw [interior_Icc] at hy
        exact (tilt_deriv z (hx.trans_lt hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hpos := hx.trans_lt hy.1
        rw [(tilt_deriv z hpos).deriv]
        exact mul_nonneg hpos.le (sub_nonneg.mpr (ratio_decreasing hpos hz hy.2.le))
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have hm : AntitoneOn (tilt z) (Icc z x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc z x) (tilt_continuous z).continuousOn
      · intro y hy
        rw [interior_Icc] at hy
        exact (tilt_deriv z (hz.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hpos := hz.trans hy.1
        rw [(tilt_deriv z hpos).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le
          (sub_nonpos.mpr (ratio_decreasing hz hpos hy.1.le))
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- A supporting quadratic for log cosh, with contact at ±z. -/
theorem logCoshMajorant {z : ℝ} (hz : 0 < z) (x : ℝ) :
    log (cosh x) ≤ log (cosh z) + sinh z / (z * cosh z) / 2 * (x ^ 2 - z ^ 2) := by
  have h := tilt_max hz |x| (abs_nonneg x)
  unfold tilt ratio at h
  rw [Real.cosh_abs, sq_abs] at h
  linarith


/-- Rademacher sign, encoded on a finite Boolean type. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

def signedSum {n : ℕ} (a : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∑ i, a i * signVal (b i)

theorem logCoshSum {n : ℕ} {a : Fin n → ℝ} (ha : ∑ i, (a i)^2 = (n:ℝ))
    {z : ℝ} (hz : 0 < z) :
    ∑ i, log (cosh (z * a i)) ≤ (n:ℝ) * log (cosh z) := by
  have hf : ∑ i, ((z * a i)^2 - z^2) = 0 := by
    simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, ha, Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc
    ∑ i, log (cosh (z * a i)) ≤ ∑ i, (log (cosh z) +
        sinh z / (z * cosh z) / 2 * ((z * a i)^2 - z^2)) :=
      Finset.sum_le_sum fun i _ ↦ logCoshMajorant hz _
    _ = (n:ℝ) * log (cosh z) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf]
      simp

/-- Exact Laplace transform comparison, with the flat coefficient vector
as extremizer at each positive parameter. -/
theorem signExpSum {n : ℕ} {a : Fin n → ℝ} (ha : ∑ i, (a i)^2 = (n:ℝ))
    {z : ℝ} (hz : 0 < z) :
    ∑ b : Fin n → Bool, exp (z * signedSum a b) ≤
      (2:ℝ)^n * exp ((n:ℝ) * log (cosh z)) := by
  calc
    ∑ b : Fin n → Bool, exp (z * signedSum a b) =
        ∑ b : Fin n → Bool, ∏ i, exp (z * (a i * signVal (b i))) := by
      simp only [signedSum, Finset.mul_sum, Real.exp_sum]
    _ = ∏ i, ∑ r : Bool, exp (z * (a i * signVal r)) :=
      (Fintype.prod_sum (fun i (r : Bool) ↦ exp (z * (a i * signVal r)))).symm
    _ = ∏ i, (2 * cosh (z * a i)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp [signVal, Real.cosh_eq]
      ring
    _ = (2:ℝ)^n * exp (∑ i, log (cosh (z * a i))) := by
      rw [Finset.prod_mul_distrib, Real.exp_sum]
      simp [fun x ↦ Real.exp_log (Real.cosh_pos x)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (logCoshSum ha hz))
      (by positivity)

/-- Evaluation at the Chernoff optimizer. -/
theorem signCumulant {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    log (cosh (artanh u)) - u * artanh u = -B (u^2) := by
  have hpos : 0 < 1-u^2 := by nlinarith
  have hp : 1+u ≠ 0 := by linarith
  have hm : 1-u ≠ 0 := by linarith
  rw [Real.cosh_artanh ⟨by linarith,h1⟩, one_div, Real.log_inv, Real.log_sqrt hpos.le,
    Real.artanh_eq_half_log ⟨by linarith,h1.le⟩, Real.log_div hp hm,
    show 1-u^2=(1+u)*(1-u) by ring, Real.log_mul hp hm]
  unfold B
  rw [Real.sqrt_sq h0.le]
  ring


/-- The optimized Chernoff bound as a count of signs. This formulation
also allows zero dimension, in which the right side is one. -/
theorem signChernoff {n : ℕ} {a : Fin n → ℝ} (ha : ∑ i, (a i)^2 = (n:ℝ))
    {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    (↑(Finset.univ.filter (fun b : Fin n → Bool ↦
      (n:ℝ) * u ≤ signedSum a b)).card : ℝ) ≤
      (2:ℝ)^n * exp (-(n:ℝ) * B (u^2)) := by
  let z := artanh u
  have hz : 0 < z := Real.artanh_pos ⟨h0,h1⟩
  have fac : exp (-(n:ℝ) * B (u^2)) =
      exp (-(z * ((n:ℝ) * u))) * exp ((n:ℝ) * log (cosh z)) := by
    rw [← Real.exp_add]
    congr 1
    have h : log (cosh z) - u * z = -B (u^2) := signCumulant h0 h1
    rw [show -(n:ℝ) * B (u^2) = (n:ℝ) * (-B (u^2)) by ring, ← h]
    ring
  rw [← Finset.sum_boole]
  calc
    _ ≤ ∑ b : Fin n → Bool, exp (-(z * ((n:ℝ) * u))) * exp (z * signedSum a b) := by
      apply Finset.sum_le_sum
      intro b _
      split
      · rename_i h
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [mul_le_mul_of_nonneg_left h hz.le]
      · positivity
    _ = exp (-(z * ((n:ℝ) * u))) * ∑ b : Fin n → Bool, exp (z * signedSum a b) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [fac, mul_left_comm ((2:ℝ)^n)]
      exact mul_le_mul_of_nonneg_left (signExpSum ha hz) (Real.exp_pos _).le

/-- Unit-vector normalization used for the sparse-energy net argument. -/
theorem signProjection {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∑ i, (a i)^2 = (1:ℝ)) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    (↑(Finset.univ.filter (fun b : Fin n → Bool ↦
      √(n:ℝ) * u ≤ signedSum a b)).card : ℝ) ≤
      (2:ℝ)^n * exp (-(n:ℝ) * B (u^2)) := by
  let c : Fin n → ℝ := fun i ↦ √(n:ℝ) * a i
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hp
  have hc : ∑ i, (c i)^2 = (n:ℝ) := by
    simp only [c, mul_pow, ← Finset.mul_sum, ha, Real.sq_sqrt hp.le, mul_one]
  have he (b : Fin n → Bool) :
      (√(n:ℝ) * u ≤ signedSum a b) = ((n:ℝ) * u ≤ signedSum c b) := by
    have hv : signedSum c b = √(n:ℝ) * signedSum a b := by
      simp only [signedSum, c, Finset.mul_sum, mul_assoc]
    rw [hv, ← mul_le_mul_iff_right₀ hs, ← mul_assoc, ← sq, Real.sq_sqrt hp.le]
  simp_rw [he]
  exact signChernoff hc h0 h1


/-- The rows of an orthogonally normalized real matrix. -/
def orthogonalRows {n : ℕ} (Q : Fin n → Fin n → ℝ) : Prop :=
  ∀ i k, ∑ j, Q i j * Q k j = if i = k then 1 else 0

def projectedCoeffs {n : ℕ} (Q : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (j : Fin n) : ℝ := ∑ i, w i * Q i j

theorem projectedNorm {n : ℕ} {Q : Fin n → Fin n → ℝ} (hq : orthogonalRows Q)
    (w : Fin n → ℝ) : ∑ j, (projectedCoeffs Q w j)^2 = ∑ i, (w i)^2 := by
  calc
    _ = ∑ j, ∑ i, ∑ k, w i * w k * (Q i j * Q k j) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold projectedCoeffs
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      unfold orthogonalRows at hq
      simp_rw [← Finset.mul_sum, hq]
      simp [sq]

theorem projectedSum {n : ℕ} (Q : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (b : Fin n → Bool) :
    signedSum (projectedCoeffs Q w) b = ∑ i, w i * signedSum (Q i) b := by
  simp only [signedSum, projectedCoeffs, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Simultaneous finite union bound for projection tests on an orthogonal image
of the sign cube. The index type can encode a support together with a net point. -/
theorem signNetBound {n : ℕ} (hn : 0 < n) {Q : Fin n → Fin n → ℝ}
    (hq : orthogonalRows Q) {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ)
    (hw : ∀ i, ∑ j, (w i j)^2 = 1) {u : ℝ} (h0 : 0 < u) (h1 : u < 1)
    (S : Finset (Fin n → Bool))
    (hcov : ∀ b ∈ S, ∃ i, √(n:ℝ) * u ≤ ∑ j, w i j * signedSum (Q j) b) :
    (S.card:ℝ) ≤ (Fintype.card ι:ℝ) * ((2:ℝ)^n * exp (-(n:ℝ) * B (u^2))) := by
  classical
  let T (i : ι) := Finset.univ.filter (fun b : Fin n → Bool ↦
    √(n:ℝ) * u ≤ signedSum (projectedCoeffs Q (w i)) b)
  have hsub : S ⊆ Finset.univ.biUnion T := by
    intro b hb
    obtain ⟨i, hi⟩ := hcov b hb
    rw [← projectedSum] at hi
    exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ i, ((T i).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i : ι, (2:ℝ)^n * exp (-(n:ℝ) * B (u^2)) :=
      Finset.sum_le_sum fun i _ ↦ signProjection hn ((projectedNorm hq (w i)).trans (hw i)) h0 h1
    _ = _ := by simp

end Spencer.Asymptotic
