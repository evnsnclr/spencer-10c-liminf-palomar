module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Integer power series with finite support, for exact polynomial checks.
Rows are indexed by increasing powers of u, entries by increasing powers of z.
Trailing zeros may be retained. -/
namespace Spencer.Global.Bivar

abbrev U := List ℤ
abbrev B := List U

noncomputable def ueval : U → ℝ → ℝ
  | [], _ => 0
  | a :: p, z => (a : ℝ) + z * ueval p z

noncomputable def eval : B → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, u, z => ueval a z + u * eval p u z

def uadd : U → U → U
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: uadd p q

def add : B → B → B
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => uadd a b :: add p q

def ud : U → U
  | [] => []
  | _ :: p => uadd p (0 :: ud p)

def dx : B → B
  | [] => []
  | _ :: p => add p ([] :: dx p)

def dz (p : B) : B := p.map ud

theorem dx_cons (a : U) (p : B) : dx (a :: p) = add p ([] :: dx p) := rfl
theorem dz_cons (a : U) (p : B) : dz (a :: p) = ud a :: dz p := rfl

theorem ueval_add (p q : U) (z : ℝ) :
    ueval (uadd p q) z = ueval p z + ueval q z := by
  induction p generalizing q with
  | nil => simp [ueval,uadd]
  | cons a p ih =>
    cases q <;> simp [ueval,uadd,ih]; ring

theorem eval_add (p q : B) (u z : ℝ) :
    eval (add p q) u z = eval p u z + eval q u z := by
  induction p generalizing q with
  | nil => simp [eval,add]
  | cons a p ih =>
    cases q <;> simp [eval,add,ueval_add,ih]; ring

end Spencer.Global.Bivar
