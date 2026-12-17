module

public import Spencer.Global.BivarOps
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Scaled substitution and Taylor sums over integer polynomials. -/
namespace Spencer.Global.Bivar
open Finset

def power (p : U) : ℕ → U
  | 0 => [1]
  | n+1 => umul p (power p n)

theorem eval_power (p : U) (x : ℝ) (n : ℕ) : ueval (power p n) x = ueval p x ^ n := by
  induction n with
  | zero => simp [power,ueval]
  | succ n ih => rw [power,ueval_mul,ih,pow_succ']

def taylor (p : U) (d : ℤ) : ℕ → U
  | 0 => [1]
  | n+1 => uadd (uscale ((n+1 : ℕ)*d) (taylor p d n)) (power p (n+1))

theorem eval_taylor (p : U) (d : ℤ) (hd : 0 < (d : ℝ)) (x : ℝ) (n : ℕ) :
    ueval (taylor p d n) x = (n.factorial : ℝ)*(d : ℝ)^n *
      (∑ i ∈ range (n+1), (ueval p x / d)^i / (i.factorial : ℝ)) := by
  induction n with
  | zero => simp [taylor,ueval]
  | succ n ih =>
    rw [taylor,ueval_add,ueval_scale,eval_power,ih,sum_range_succ _ (n+1),
      Nat.factorial_succ,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    rw [mul_add,div_pow]
    congr 1
    · rw [pow_succ]
      ring
    · field_simp

def compose (q : U) (d : ℤ) : U → U
  | [] => []
  | c :: p => uadd [c*d^(p.length+1)] (umul q (compose q d p))

theorem eval_compose (q : U) (d : ℤ) (p : U) (x : ℝ) (hd : 0 < (d : ℝ)) :
    ueval (compose q d p) x = (d : ℝ)^p.length * ueval p (ueval q x / d) := by
  induction p with
  | nil => simp [compose,ueval]
  | cons c p ih =>
    rw [compose,ueval_add,ueval_mul,ih,List.length_cons,ueval,ueval,ueval,
      Int.cast_mul,Int.cast_pow,mul_zero,add_zero,pow_succ]
    field_simp

end Spencer.Global.Bivar
