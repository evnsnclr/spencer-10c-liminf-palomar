module

public import Spencer.Asymptotic.Chord
public import Spencer.Asymptotic.RadialIntegral
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-!
# The extremal lower radial atom is zero

At fixed upper atom u, compare the exact central integral with a
convex combination of the lower endpoints 0 and r. The case t=r
coincides with the single-atom law at r.
-/

noncomputable section
open Real Set
namespace Spencer.Asymptotic.Atoms

open RadialIntegral
open Chord (left right weights)

def center (b r t u : ℝ) :=
  left r t u * exp (b*t) + right r t u * exp (b*u)

def cost (A b : ℝ) (m : ℕ) (r t u : ℝ) :=
  (center b r t u)^m*area A u +
  (left r t u * exp (b*t))^m * (area A t - area A u)

variable {A b r t u w : ℝ} {m n : ℕ}

theorem convex_power (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    ((1-w)*x+w*y)^m ≤ (1-w)*x^m+w*y^m :=
  (convexOn_pow m).2 (show x ∈ Ici (0:ℝ) from hx) (show y ∈ Ici (0:ℝ) from hy)
    (sub_nonneg.mpr hw') hw (by ring : 1-w+w=1)

theorem center_nn (b : ℝ) (ht : t ≤ r) (hu : r < u) : 0 ≤ center b r t u := by
  obtain ⟨ha,hb,_⟩ := weights ht hu
  exact add_nonneg (mul_nonneg ha.le (exp_pos _).le) (mul_nonneg hb (exp_pos _).le)

theorem mixture (hr : 0 < r) (hu : r < u) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 ≤ left r (w*r) u * w ∧ left r (w*r) u * w ≤ 1 ∧
    left r (w*r) u * (1-w) = (1-left r (w*r) u*w)*left r 0 u ∧
    right r (w*r) u = (1-left r (w*r) u*w)*right r 0 u := by
  have ht := mul_le_of_le_one_left hr.le hw'
  obtain ⟨ha,hb,h⟩ := weights ht hu
  refine ⟨mul_nonneg ha.le hw,(mul_le_of_le_one_right ha.le hw').trans (by linarith),?_⟩
  have hu' := hr.trans hu
  have he := sub_pos.mpr (ht.trans_lt hu)
  have hlo : left r (w*r) u*(u-w*r) = u-r :=
    div_mul_cancel₀ _ he.ne'
  have hlo' : left r 0 u = (u-r)/u := by rw [left,sub_zero]
  have hro' : right r 0 u = r/u := by rw [right,sub_zero,sub_zero]
  rw [hlo',hro',← mul_div_assoc,← mul_div_assoc]
  constructor
  · rw [eq_div_iff hu'.ne']
    linarith
  · rw [eq_div_iff hu'.ne']
    linarith [congrArg (fun x => x*u) h]

theorem center_bound (b : ℝ) (hr : 0 < r) (hu : r < u) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    center b r (w*r) u ≤
      (1-left r (w*r) u*w)*center b r 0 u+left r (w*r) u*w*exp (b*r) := by
  obtain ⟨_,_,h₁,h₂⟩ := mixture hr hu hw hw'
  have ht := mul_le_of_le_one_left hr.le hw'
  have ha := (weights ht hu).1
  have hk := Price25.convex (a := b*0) (b := b*r) hw hw'
  rw [show (1-w)*(b*0)+w*(b*r) = b*(w*r) by ring] at hk
  unfold center
  linarith only [mul_le_mul_of_nonneg_left hk ha.le,
    congrArg (fun t => t*exp (b*0)) h₁,congrArg (fun t => t*exp (b*u)) h₂]

theorem ratio_identity (A b r t u : ℝ) (n : ℕ) :
    (left r t u * exp (b*t))^(n+2) * (area A t-area A u) =
      left r t u*(u-r)^(n+1)*ratio A ((↑(n+2):ℝ)*b) n t u := by
  rw [mul_pow,← exp_nat_mul,pow_succ (left r t u) (n+1)]
  unfold ratio left
  rw [div_pow]
  ring

theorem tail_bound (n : ℕ) (hA : 0 ≤ A) (b : ℝ) (hr : 0 < r)
    (hu : r < u) (hu' : u ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (left r (w*r) u * exp (b*(w*r)))^(n+2) * (area A (w*r)-area A u) ≤
      (1-left r (w*r) u*w)*
        ((left r 0 u * exp (b*0))^(n+2) * (area A 0-area A u))+
      left r (w*r) u*w*
        ((left r r u * exp (b*r))^(n+2) * (area A r-area A u)) := by
  have hk := ratio_bound (B := (↑(n+2):ℝ)*b) (n := n) hA hr.le hu' hu hw hw'
  obtain ⟨_,_,h₁,_⟩ := mixture hr hu hw hw'
  have ha := (weights (mul_le_of_le_one_left hr.le hw') hu).1
  have he := mul_le_mul_of_nonneg_left hk
    (mul_nonneg ha.le (pow_nonneg (sub_nonneg.mpr hu.le) (n+1)))
  rw [ratio_identity,ratio_identity,ratio_identity,
    show left r r u = 1 by exact div_self (sub_pos.mpr hu).ne']
  have hi := congrArg (fun t => t*(u-r)^(n+1)*ratio A ((↑(n+2):ℝ)*b) n 0 u) h₁
  linarith only [he,hi]

theorem endpoint (A b : ℝ) (m : ℕ) (hm : m ≠ 0) (hr : 0 < r) :
    cost A b m r 0 r = exp (b*r)^m*area A r := by
  simp [cost,center,left,right,hr.ne',hm]

theorem comparison (m : ℕ) (hm : 2 ≤ m) (hA : 0 ≤ A)
    (b : ℝ) (hr : 0 < r) (hu : r < u) (hu' : u ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    cost A b m r (w*r) u ≤
      (1-left r (w*r) u*w)*cost A b m r 0 u+
        left r (w*r) u*w*cost A b m r 0 r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hp,hp',_,_⟩ := mixture hr hu hw hw'
  have h₁ := pow_le_pow_left₀ (center_nn b (mul_le_of_le_one_left hr.le hw') hu)
    (center_bound b hr hu hw hw') (n+2)
  have h₂ := convex_power (n+2) (center_nn b hr.le hu) (exp_pos (b*r)).le hp hp'
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (area_nn A hu')
  have h₄ := tail_bound n hA b hr hu hu' hw hw'
  rw [show left r r u = 1 by exact div_self (sub_pos.mpr hu).ne',one_mul] at h₄
  rw [endpoint A b _ (by omega) hr]
  unfold cost
  linarith only [h₃,h₄]

theorem reduce (hm : 2 ≤ m) (hA : 0 ≤ A)
    (hr : 0 < r) (ht : 0 ≤ t) (ht' : t ≤ r) (hu : r < u) (hu' : u ≤ 1)
    {M : ℝ} (h : ∀ v, r ≤ v → v ≤ 1 → cost A b m r 0 v ≤ M) :
    cost A b m r t u ≤ M := by
  have hw := div_nonneg ht hr.le
  have hw' := (div_le_one hr).mpr ht'
  have hk := comparison m hm hA b hr hu hu' hw hw'
  obtain ⟨hp,hp',_,_⟩ := mixture hr hu hw hw'
  rw [div_mul_cancel₀ t hr.ne'] at hk hp hp'
  apply hk.trans
  linarith only [mul_le_mul_of_nonneg_left (h u hu.le hu') (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left (h r le_rfl (hu.le.trans hu')) hp]

end Spencer.Asymptotic.Atoms
