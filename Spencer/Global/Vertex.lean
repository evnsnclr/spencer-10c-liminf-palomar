module

public import Spencer.Global.Excluded
public import Spencer.Global.Total
public import Spencer.Global.Descent

@[expose] public section

/-! # Rounding to a vertex, allowing both signs of each row -/

open Set Finset
noncomputable section
namespace Spencer.Global

variable {n : ℕ}

def Good (A : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ) :=
  ∃ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧ ∀ i, |∑ j, A i j * e j| ≤ Δ

namespace Round

private def bad (x a : Fin n → ℝ) (Δ : ℝ) (ε : Fin n → Bool) :=
  if Δ < ∑ j, a j * sign (ε j) then mass x ε else 0

private theorem one_side (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (Δ : ℝ) (hu : 1.8 < alpha * (Δ - ∑ j, a j * x j)) :
    (∑ ε, bad x a Δ ε) ≤ Real.exp (-f (Δ - ∑ j, a j * x j)) := by
  have hα : 0 < alpha := Real.sqrt_pos.mpr (by norm_num [gamma])
  have he := excluded_weight x a hx ha (Δ - ∑ j, a j * x j)
    ((div_le_iff₀ hα).mpr (by rw [mul_comm]; exact hu.le))
  simpa only [bad,mul_sub, sum_sub_distrib, sub_lt_sub_iff_right] using he

private def both (x a : Fin n → ℝ) (Δ : ℝ) (ε : Fin n → Bool) :=
  bad x a Δ ε + bad x (fun j => -a j) Δ ε

private theorem two_sides (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (Δ : ℝ)
    (hu : 1.8 < alpha * (Δ - ∑ j, a j * x j) ∧ 1.8 < alpha * (Δ + ∑ j, a j * x j)) :
    (∑ ε, both x a Δ ε) ≤ Real.exp (-f (Δ - ∑ j, a j * x j)) +
      Real.exp (-f (Δ + ∑ j, a j * x j)) := by
  unfold both
  rw [sum_add_distrib]
  refine add_le_add (one_side x a hx ha Δ hu.1) ?_
  simpa only [neg_mul, sum_neg_distrib, sub_neg_eq_add] using
    one_side x (fun j => -a j) hx (fun j => by simpa using ha j) Δ
      (by simpa only [neg_mul,sum_neg_distrib,sub_neg_eq_add] using hu.2)

private theorem nonnegative_vertex (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (hb : (∑ j, (1 - (x j)^2)*(0.355 - 0.032*(x j)^2)) ≤ 3/2)
    (Δ : ℝ) (hu : ∀ i, 1.8 < alpha * (Δ - ∑ j, A i j * x j) ∧
      1.8 < alpha * (Δ + ∑ j, A i j * x j))
    (hs : (∑ i, (Real.exp (-f (Δ - ∑ j, A i j * x j)) +
      Real.exp (-f (Δ + ∑ j, A i j * x j)))) < 1/2) : Good A Δ := by
  by_contra h
  have he (ε : Fin n → Bool) : mass x ε ≤ ∑ i, both x (A i) Δ ε := by
    have hv : ∃ i, Δ < |∑ j, A i j * sign (ε j)| := by
      by_contra! he
      exact h ⟨fun j => sign (ε j), fun j => by dsimp only [sign]; split <;> simp, he⟩
    obtain ⟨i,hi⟩ := hv
    have hnn (a : Fin n → ℝ) : 0 ≤ bad x a Δ ε := by
      unfold bad
      split
      · exact mass_nonneg x hx ε
      · exact le_rfl
    refine le_trans ?_ (single_le_sum (f := fun j => both x (A j) Δ ε)
      (fun j _ => add_nonneg (hnn _) (hnn _)) (mem_univ i))
    rcases lt_abs.mp hi with hp | hm
    · exact le_add_of_le_of_nonneg (by simp [bad,hp]) (hnn _)
    · apply le_add_of_nonneg_of_le (hnn _)
      have hm' : Δ < -(∑ j, A i j * sign (ε j)) := by linarith
      simp [bad, neg_mul,sum_neg_distrib,hm']
  have hle := (total_weight x hx hb).trans (sum_le_sum (s := univ) (fun ε _ => he ε))
  rw [sum_comm] at hle
  exact (not_lt.mpr (hle.trans (sum_le_sum fun i _ => two_sides x (A i) hx (ha i) Δ (hu i)))) hs

/-- Column sign changes take an arbitrary point in the cube to the
nonnegative orthant. Undo the same changes on the rounded vertex. -/
theorem vertex (R : Profile) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
    (x : Fin n → ℝ) (hx : x ∈ cube n) (hv : R.value x = 1 / (2 * (n:ℝ)))
    (Δ : ℝ) (hu : ∀ i, 1.8 < alpha * (Δ - ∑ j, A i j * x j) ∧
      1.8 < alpha * (Δ + ∑ j, A i j * x j))
    (hs : (∑ i, (Real.exp (-f (Δ - ∑ j, A i j * x j)) +
      Real.exp (-f (Δ + ∑ j, A i j * x j)))) < 1/2) : Good A Δ := by
  let s := fun j => if 0 ≤ x j then (1:ℝ) else -1
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => A i j * s j
  let z := fun j => |x j|
  have hz (j) : z j ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _, hx j⟩
  have hB (i j) : |B i j| ≤ 1 := by
    simp [B, abs_mul, show |s j| = 1 by unfold s; split <;> norm_num, ha i j]
  have he (i) : (∑ j, B i j * z j) = ∑ j, A i j * x j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ x j
    · simp [B,z,s,hj,abs_of_nonneg hj]
    · simp [B,z,s,hj,abs_of_neg (not_le.mp hj)]
  have hr : (∑ j, R.ρ (x j)) = 3/2 := by
    have hn' : 0 < (n:ℝ) := by positivity
    unfold Profile.value at hv
    rw [div_eq_iff hn'.ne'] at hv
    rw [show 1 / (2 * (n:ℝ)) * n = 1/2 by field_simp] at hv
    linarith
  have hb : (∑ j, (1 - (z j)^2)*(0.355 - 0.032*(z j)^2)) ≤ 3/2 := by
    rw [← hr]
    exact sum_le_sum fun j _ => by simpa only [z, sq_abs] using R.lower (x j) (hx j)
  obtain ⟨e,hε,hg⟩ := nonnegative_vertex B hB z hz hb Δ (by simpa only [he] using hu)
    (by simpa only [he] using hs)
  refine ⟨fun j => s j * e j, ?_, ?_⟩
  · intro j
    rcases hε j with h|h <;> simp only [s,h] <;> split <;> norm_num
  · intro i
    simpa only [B, mul_assoc] using hg i

end Round
end Spencer.Global
