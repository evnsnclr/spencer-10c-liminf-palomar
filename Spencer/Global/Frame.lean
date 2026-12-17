module

public import Spencer.Global.Minimum
public import Spencer.Global.Profile
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Variations of a point of the cube

Use a separate Euclidean coordinate for each non-endpoint entry.
The step lengths normalize the second variation to −2 times the
squared Euclidean norm. The profile curvature pays for every row norm.
-/
open Filter Set Topology Finset Module
noncomputable section
namespace Spencer.Global

variable {n : ℕ}

def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, |x j| ≤ 1}

theorem cube_compact (n : ℕ) : IsCompact (cube n) := by
  have he : cube n = {x : Fin n → ℝ | ∀ j, x j ∈ Icc (-1:ℝ) 1} := by
    ext x
    simp only [cube, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [he]
  exact isCompact_pi_infinite (s := fun _ => Icc (-1 : ℝ) 1) fun _ => isCompact_Icc

def row (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  Real.sqrt (Round.gamma / n) * ∑ j, A i j * x j

namespace Profile

variable (R : Profile) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)

def value := ((∑ j, R.ρ (x j)) - 1) / n

abbrev Active (x : Fin n → ℝ) := {j // |x j| < 1}
abbrev Space (x : Fin n → ℝ) := EuclideanSpace ℝ (Active x)

private theorem active_sum (f : Fin n → ℝ) (hf : ∀ j, ¬ |x j| < 1 → f j = 0) :
    (∑ j, f j) = ∑ j : Active x, f j := by
  rw [← sum_filter_of_ne (p := fun j => |x j| < 1)
    (fun j _ hj => by_contra fun h => hj (hf j h))]
  exact Finset.sum_subtype _ (by simp) f

theorem accounting (hn : 0 < n) (hx : x ∈ cube n) :
    (finrank ℝ (Space x) : ℝ) - 1 - n * R.value x =
      ∑ j : Active x, (1 - R.ρ (x j)) := by
  rw [finrank_euclideanSpace, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold value
  rw [mul_div_cancel₀ _ hn', active_sum x (fun j => R.ρ (x j))
    (fun j hj => R.endpts (x j) (le_antisymm (hx j) (not_lt.mp hj)))]
  ring

theorem positive_budget (hn : 0 < n) (hx : x ∈ cube n) (hv : 0 < R.value x) :
    0 < (finrank ℝ (Space x) : ℝ) - 1 - n * R.value x := by
  rw [R.accounting x hn hx]
  have hne : Nonempty (Active x) := by
    by_contra hempty
    have hzero : ∀ j, R.ρ (x j) = 0 := by
      intro j
      exact R.endpts _ (le_antisymm (hx j) (not_lt.mp (fun h => hempty ⟨⟨j,h⟩⟩)))
    simp only [value, hzero, sum_const_zero, zero_sub] at hv
    exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))) hv
  apply sum_pos
  · exact fun j _ => sub_pos.mpr (lt_of_le_of_lt (R.bound (x j) (hx j)) (by norm_num))
  · exact univ_nonempty

def scale (n : ℕ) (u : ℝ) := Real.sqrt (2 * n / R.M u)
def grad : Space x := WithLp.toLp 2 fun j : Active x => R.d (x j) * R.scale n (x j) / n
def vec (i : Fin n) : Space x := WithLp.toLp 2 fun j : Active x =>
  Real.sqrt (Round.gamma / n) * A i j * R.scale n (x j)

theorem M_pos {u : ℝ} (hu : |u| < 1) : 0 < R.M u := by
  have h := R.curv u hu
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num [Round.gamma]) h)
    (by linarith [R.bound u hu.le])

theorem scale_sq (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    R.scale n u ^ 2 = 2 * n / R.M u :=
  Real.sq_sqrt (div_nonneg (by positivity) (R.M_pos hu).le)

theorem vec_budget (hn : 0 < n) (hx : x ∈ cube n) (ha : ∀ i j, |A i j| ≤ 1) (i : Fin n) :
    ‖R.vec A x i‖ ^ 2 ≤ (finrank ℝ (Space x) : ℝ) - 1 - n * R.value x := by
  rw [R.accounting x hn hx,EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun j _ => ?_
  change (Real.sqrt (Round.gamma / n) * A i j * R.scale n (x j)) ^ 2 ≤ 1 - R.ρ (x j)
  have hγ : 0 < Round.gamma := by norm_num [Round.gamma]
  have hM := R.M_pos j.property
  have hn' : 0 < (n : ℝ) := by positivity
  have hA : A i j ^ 2 ≤ 1 := by
    nlinarith [sq_abs (A i j), ha i j, abs_nonneg (A i j)]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), R.scale_sq n j.property]
  calc
    _ = (2 * Round.gamma / R.M (x j)) * A i j ^ 2 := by field_simp
    _ ≤ (2 * Round.gamma / R.M (x j)) * 1 := by gcongr
    _ ≤ 1 - R.ρ (x j) := by
      rw [mul_one,div_le_iff₀ hM,mul_comm (1 - _)]
      exact R.curv _ j.property

def inc (w : Space x) (j : Fin n) : ℝ :=
  if hj : |x j| < 1 then R.scale n (x j) * w ⟨j,hj⟩ else 0

def line (w : Space x) (t : ℝ) : Fin n → ℝ := fun j => x j + t * R.inc x w j

theorem inch (w : Space x) (j : Active x) :
    R.inc x w j = R.scale n (x j) * w j := by simp [inc, j.property]

theorem line_cube (hx : x ∈ cube n) (w : Space x) :
    ∀ᶠ t in 𝓝 0, R.line x w t ∈ cube n := by
  apply eventually_all.mpr
  intro j
  by_cases hj : |x j| < 1
  · have he : |R.line x w 0 j| < 1 := by simpa [line]
    have hc : Continuous (fun t => |R.line x w t j|) := by unfold line; fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with t ht
    exact le_of_lt ht
  · exact Eventually.of_forall fun t => by simpa [line,inc,hj] using hx j

theorem line_row (w : Space x) (i : Fin n) (t : ℝ) :
    row A (R.line x w t) i = row A x i + t * inner ℝ (R.vec A x i) w := by
  unfold row line
  simp only [mul_add, sum_add_distrib]
  congr 1
  rw [active_sum x (fun j => A i j * (t * R.inc x w j))
    (fun j hj => by simp [inc,hj]),PiLp.inner_apply,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [R.inch x w j, Real.inner_apply]
  change _ = t * (Real.sqrt (Round.gamma / n) * A i j * R.scale n (x j) * w j)
  ring

theorem line_value (hn : 0 < n) (hx : x ∈ cube n) (w : Space x) :
    Jet (fun t => R.value (R.line x w t)) (inner ℝ (R.grad x) w) (-2 * ‖w‖ ^ 2) := by
  have he : (fun t => R.value (R.line x w t)) = fun t =>
      ((∑ j : Active x, R.ρ (x j + t * R.inc x w j)) - 1) / n := by
    funext t
    unfold value line
    rw [active_sum x (fun j => R.ρ (x j + t * R.inc x w j))]
    intro j hj
    simp only [inc, dif_neg hj, mul_zero, add_zero]
    exact R.endpts (x j) (le_antisymm (hx j) (not_lt.mp hj))
  rw [he]
  have hjet := Jet.sum fun j : Active x => R.jet (x j) j.property (R.inc x w j)
  apply ((hjet.sub (Jet.const 1)).div_const n).congr
  · rw [sub_zero,Finset.sum_div, PiLp.inner_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [R.inch x w j,Real.inner_apply]
    change _ = R.d (x j) * R.scale n (x j) / n * w j
    ring
  · rw [sub_zero,Finset.sum_div, EuclideanSpace.real_norm_sq_eq, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [R.inch x w j,mul_pow,R.scale_sq n j.property]
    have hp := R.M_pos j.property
    have hn' : 0 < (n:ℝ) := by positivity
    field_simp

end Profile
end Spencer.Global
