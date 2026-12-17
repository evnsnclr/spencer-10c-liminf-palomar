module

public import Mathlib.Tactic.FieldSimp
public import Spencer.Global.BivarOps
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact tensor Bernstein certificates

With ascending coefficient rows, `hom p x y z` evaluates the homogenization
of the outer polynomial at `(x,y)`. The transformation `bern a b d p`
produces integer coefficients on the interval `[a/d,b/d]`, multiplied by
the positive binomial factors and a common denominator. It uses degree
`p.length`, one above the ordinary degree bound. This slightly elevated
degree removes the exceptional case of the empty polynomial.

No strict interior or nonvanishing variable assumptions are needed. At either
endpoint, one extreme coefficient remains with multiplier one. The inner
variable can be handled by a second independent certificate on each row.
-/
namespace Spencer.Global.Bivar

noncomputable def hom : B → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | a :: p, x, y, z => ueval a z * y^p.length + x * hom p x y z

def lin (a b : ℤ) (p : B) : B :=
  add (scale a (p ++ [[]])) ([] :: scale b p)

def denpow (d : ℤ) : ℕ → B
  | 0 => [[1]]
  | n+1 => lin d d (denpow d n)

def times (p : B) (a : U) : B := p.map (fun c => umul c a)

def bern (a b d : ℤ) : B → B
  | [] => [[]]
  | c :: p => add (times (denpow d (p.length+1)) c) (lin a b (bern a b d p))

theorem length_add (p q : B) (hlen : p.length = q.length) :
    (add p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [add]
  | cons a p ih => cases q <;> simp_all [add]

theorem length_scale (a : ℤ) (p : B) : (scale a p).length = p.length := by
  simp [scale]

theorem length_lin (a b : ℤ) (p : B) : (lin a b p).length = p.length + 1 := by
  unfold lin
  rw [length_add _ _ (by simp [scale])]
  simp [scale]

theorem length_denpow (d : ℤ) (n : ℕ) : (denpow d n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [denpow,length_lin,ih]

theorem length_bern (a b d : ℤ) (p : B) : (bern a b d p).length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [bern,length_add _ _ (by simp [times,length_denpow,length_lin,ih])]
    simp [times,length_denpow]

theorem hom_add (p q : B) (hlen : p.length = q.length) (x y z : ℝ) :
    hom (add p q) x y z = hom p x y z + hom q x y z := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [hom,add]
    | cons => simp at hlen
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have h := Nat.succ.inj hlen
      rw [add,hom,hom,hom,length_add p q h,ueval_add,ih q h,h]
      ring

theorem hom_scale (a : ℤ) (p : B) (x y z : ℝ) :
    hom (scale a p) x y z = a * hom p x y z := by
  induction p with
  | nil => simp [scale,hom]
  | cons b p ih =>
    simp only [scale,List.map_cons,List.length_map,hom] at *
    rw [ueval_scale,ih]
    ring

theorem hom_append (p : B) (x y z : ℝ) :
    hom (p ++ [[]]) x y z = y * hom p x y z := by
  induction p with
  | nil => simp [hom,ueval]
  | cons a p ih =>
    rw [List.cons_append,hom,hom,ih,List.length_append]
    simp only [List.length_cons,List.length_nil,pow_succ]
    ring

theorem hom_lin (a b : ℤ) (p : B) (x y z : ℝ) :
    hom (lin a b p) x y z = (a*y + b*x) * hom p x y z := by
  unfold lin
  rw [hom_add _ _ (by simp [scale]),hom_scale,hom_append,hom,hom_scale,ueval]
  ring

theorem hom_denpow (d : ℤ) (n : ℕ) (x y z : ℝ) (hxy : x + y = 1) :
    hom (denpow d n) x y z = (d : ℝ)^n := by
  induction n with
  | zero => simp [denpow,hom,ueval]
  | succ n ih =>
    rw [denpow,hom_lin,ih,← mul_add,add_comm y x,hxy,pow_succ]
    ring

theorem hom_times (p : B) (a : U) (x y z : ℝ) :
    hom (times p a) x y z = hom p x y z * ueval a z := by
  induction p with
  | nil => simp [times,hom]
  | cons b p ih =>
    simp only [times,List.map_cons,List.length_map,hom] at *
    rw [ueval_mul,ih]
    ring

theorem hom_bern (a b d : ℤ) (p : B) (x y z : ℝ) (hxy : x+y=1)
    (hd : 0 < (d : ℝ)) :
    hom (bern a b d p) x y z =
      (d : ℝ)^p.length * eval p ((a*y+b*x)/d) z := by
  induction p with
  | nil => simp [bern,hom,ueval,eval]
  | cons c p ih =>
    rw [bern,hom_add _ _ (by simp [times,length_denpow,length_lin,length_bern]),
        hom_times,hom_denpow _ _ _ _ _ hxy,hom_lin,ih,List.length_cons,eval,pow_succ]
    field_simp

theorem hom_nonneg (p : B) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpos : ∀ c ∈ p, 0 < ueval c z) : 0 ≤ hom p x y z := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    rw [hom]
    exact add_nonneg
      (mul_nonneg (hpos c (List.mem_cons_self ..)).le (pow_nonneg hy _))
      (mul_nonneg hx (ih fun b hb => hpos b (List.mem_cons_of_mem _ hb)))

theorem hom_pos (p : B) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x+y=1) (hne : p ≠ []) (hpos : ∀ c ∈ p, 0 < ueval c z) :
    0 < hom p x y z := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | cons c p ih =>
    have h0 := hpos c (List.mem_cons_self ..)
    have h1 : ∀ b ∈ p, 0 < ueval b z := fun b hb => hpos b (List.mem_cons_of_mem _ hb)
    rw [hom]
    by_cases hx0 : 0 < x
    · by_cases e : p = []
      · subst p; simpa [hom] using h0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (pow_nonneg hy _))
          (mul_pos hx0 (ih e h1))
    · have hy0 : 0 < y := by linarith
      exact add_pos_of_pos_of_nonneg (mul_pos h0 (pow_pos hy0 _))
        (mul_nonneg hx (hom_nonneg p x y z hx hy h1))

theorem positive (a b d : ℤ) (p : B) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) (hd : 0 < (d : ℝ))
    (hpos : ∀ c ∈ bern a b d p, 0 < ueval c z) :
    0 < eval p ((a*y+b*x)/d) z := by
  have hne : bern a b d p ≠ [] := by
    intro eq
    have he := length_bern a b d p
    rw [eq,List.length_nil] at he
    omega
  have h := hom_pos _ x y z hx hy hxy hne hpos
  rw [hom_bern _ _ _ _ _ _ _ hxy hd] at h
  exact pos_of_mul_pos_right h (pow_nonneg hd.le _)

/-- Certificate for a univariate polynomial on the interval [a/d,b/d]. -/
def ucheck (a b d : ℤ) (p : U) : Bool :=
  (bern a b d (liftX p)).all (fun q => decide (0 < q.headD 0))

theorem ucheck_pos (a b d : ℤ) (p : U) (hc : ucheck a b d p = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) (hd : 0 < (d : ℝ)) :
    0 < ueval p ((a*y+b*x)/d) := by
  rw [← eval_liftX p _ 0]
  apply positive a b d _ x y _ hx hy hxy hd
  intro c hmem
  have h : 0 < c.headD 0 := of_decide_eq_true (List.all_eq_true.mp hc c hmem)
  rw [ueval_zero]
  exact_mod_cast h

theorem ucheck_unit (p : U) (hc : ucheck 0 1 1 p = true)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < ueval p x := by
  have h := ucheck_pos 0 1 1 p hc x (1-x) hx (by linarith) (by ring) (by norm_num)
  simpa using h

/-- Certificate for a bivariate polynomial with u in [0,1] and z in [a/d,b/d]. -/
def bcheck (a b d : ℤ) (p : B) : Bool :=
  (bern a b d (swap p)).all (ucheck 0 1 1)

theorem bcheck_pos (a b d : ℤ) (p : B) (hc : bcheck a b d p = true)
    (u x y : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x+y=1) (hd : 0 < (d : ℝ)) : 0 < eval p u ((a*y+b*x)/d) := by
  rw [← eval_swap]
  apply positive a b d _ x y _ hx hy hxy hd
  intro c hmem
  exact ucheck_unit c (List.all_eq_true.mp hc c hmem) u hu hu'

theorem bcheck_unit (p : B) (hc : bcheck 0 1 1 p = true)
    (u z : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 < eval p u z := by
  have h := bcheck_pos 0 1 1 p hc u z (1-z) hu hu' hz (by linarith) (by ring) (by norm_num)
  simpa using h

theorem bcheck_halves (p : B) (h1 : bcheck 0 1 2 p = true) (h2 : bcheck 1 2 2 p = true)
    (u z : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 < eval p u z := by
  by_cases he : 2*z ≤ 1
  · have h := bcheck_pos 0 1 2 p h1 u (2*z) (1-2*z) hu hu' (by linarith) (by linarith)
      (by ring) (by norm_num)
    norm_num at h
    exact h
  · have h := bcheck_pos 1 2 2 p h2 u (2*z-1) (2-2*z) hu hu' (by linarith) (by linarith)
      (by ring) (by norm_num)
    have eq : ((1:ℤ)*(2-2*z)+(2:ℤ)*(2*z-1))/(2:ℤ) = z := by norm_num; ring
    rw [eq] at h
    exact h

end Spencer.Global.Bivar
