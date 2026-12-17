module

public import Spencer.Asymptotic.Hadamard
public import Spencer.Global.Upper
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# The real asymptotic sign-discrepancy parameter

Define the exact sign-only constant at each order and formalize its liminf.
The only use of the global upper bound is to ensure boundedness from above,
which is needed for the conditionally complete real liminf.
-/

noncomputable section
open Filter Set
namespace Spencer.Asymptotic.Limit
open Spencer.Asymptotic.Padding Spencer.Asymptotic.Hadamard

def admissible (n : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j = 1 ∨ A i j = -1) →
      ∃ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧
        ∀ i, |∑ j, A i j*x j| ≤ a * Real.sqrt n}

/-- D_n^±, the exact constant at order n with square sign matrices only. -/
def signThreshold (n : ℕ) : ℝ := sInf (admissible n)

theorem admissible_upper (n : ℕ) : (2771/1000:ℝ) ∈ admissible n := by
  refine ⟨by norm_num, fun A ha ↦ Spencer.Global.upper2771 n A ?_⟩
  intro i j
  rcases ha i j with h|h <;> simp [h]

theorem admissible_bdd (n : ℕ) : BddBelow (admissible n) := ⟨0, fun _ h ↦ h.1⟩

private def sign (b : Bool) : ℝ := if b then 1 else -1

theorem admissible_closed (n : ℕ) : IsClosed (admissible n) := by
  have he : admissible n = Ici (0:ℝ) ∩ ⋂ A : Matrix (Fin n) (Fin n) ℝ,
      ⋂ _ : (∀ i j, A i j = 1 ∨ A i j = -1), ⋃ b : Fin n → Bool, ⋂ i,
        {a : ℝ | |∑ j, A i j * sign (b j)| ≤ a * Real.sqrt n} := by
    ext a
    simp only [admissible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici,
      Set.mem_iInter, Set.mem_iUnion]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h A ha
      obtain ⟨x,hx,hh⟩ := h A ha
      classical
      let b j := decide (x j = 1)
      have hb : ∀ j, sign (b j) = x j := by
        intro j
        rcases hx j with hj|hj <;> norm_num [sign,b,hj]
      exact ⟨b,by simpa only [hb] using hh⟩
    · intro h A ha
      obtain ⟨b,hb⟩ := h A ha
      exact ⟨fun j ↦ sign (b j), fun j ↦ by dsimp [sign]; split <;> simp, hb⟩
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))

theorem least (n : ℕ) : IsLeast (admissible n) (signThreshold n) :=
  ⟨(admissible_closed n).csInf_mem ⟨_,admissible_upper n⟩ (admissible_bdd n),
    fun _ h ↦ csInf_le (admissible_bdd n) h⟩

theorem beats_iff {n : ℕ} {a : ℝ} (ha : 0 ≤ a) : Beats n a ↔ a < signThreshold n := by
  constructor
  · rintro ⟨A,hA,h⟩
    obtain ⟨x,hx,hupper⟩ := (least n).1.2 A hA
    obtain ⟨i,hi⟩ := h x hx
    by_contra! he
    exact hi.not_ge ((hupper i).trans
      (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)))
  · intro h
    by_contra hn
    apply h.not_ge
    apply (least n).2
    refine ⟨ha,?_⟩
    unfold Beats at hn
    push Not at hn
    exact hn

/-- Real liminf over all integer orders, with a strictly better constant. -/
theorem liminf_of_doubled {J : ℕ} {C η : ℝ} (hc : 0 ≤ C) (he : 0 < η)
    (h : Doubled J C η) : C < liminf signThreshold atTop := by
  obtain ⟨a,ha,h₁⟩ := h.eventually he
  refine lt_of_lt_of_le ha (le_liminf_of_le ?_ ?_)
  · exact isCoboundedUnder_ge_of_le _ (fun n ↦ (least n).2 (admissible_upper n))
  · filter_upwards [h₁] with n hn
    exact ((beats_iff (hc.trans ha.le)).mp hn).le

end Spencer.Asymptotic.Limit
