module

public import Spencer.Global.BivarBernstein

@[expose] public section

/-!
# Specialized verification for integer univariate coefficients

Projection at z=0 commutes with all operations of the homogeneous certificate.
The tail-recursive sharing of the normalizing polynomial keeps the cost
quadratic even at high degree.
-/
namespace Spencer.Global.Bivar

def project (p : B) : U := p.map (fun a => a.headD 0)

theorem project_liftX (p : U) : project (liftX p) = p := by
  simp [project,liftX,Function.comp_def]

theorem project_scale (a : ℤ) (p : B) : project (scale a p) = uscale a (project p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change ((uscale a c).headD 0 :: project (scale a p)) =
      _ :: uscale a (project p)
    rw [ih]
    cases c <;> simp [uscale,project]

theorem project_add (p q : B) : project (add p q) = uadd (project p) (project q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change (uadd a b).headD 0 :: project (add p q) =
        (a.headD 0 + b.headD 0) :: uadd (project p) (project q)
      rw [ih]
      cases a <;> cases b <;> simp [uadd]

theorem project_times (p : B) (a : ℤ) :
    project (times p [a]) = uscale a (project p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (umul c [a]).headD 0 :: project (times p [a]) =
      (a * c.headD 0) :: uscale a (project p)
    rw [ih]
    cases c <;> simp [umul,uadd,uscale,mul_comm]

def ulin (a b : ℤ) (p : U) : U :=
  uadd (uscale a (p ++ [0])) (0 :: uscale b p)

theorem project_lin (a b : ℤ) (p : B) :
    project (lin a b p) = ulin a b (project p) := by
  rw [lin,project_add,project_scale]
  change uadd _ (0 :: project (scale b p)) = _
  rw [project_scale]
  simp [ulin,project]

def fastAux (a b d : ℤ) : U → U × U
  | [] => ([0],[1])
  | c :: p =>
    let v := fastAux a b d p
    let w := ulin d d v.2
    (uadd (uscale c w) (ulin a b v.1), w)

theorem fastAux_eq (a b d : ℤ) (p : U) :
    fastAux a b d p =
      (project (bern a b d (liftX p)), project (denpow d p.length)) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [fastAux,ih]
    change (_, _) = (project (bern a b d ([c] :: liftX p)), _)
    rw [bern,project_add,project_times,project_lin]
    simp only [liftX,List.length_map,List.length_cons,denpow,project_lin]

def fast (a b d : ℤ) (p : U) : Bool := (fastAux a b d p).1.all fun c => decide (0 < c)

theorem fast_eq (a b d : ℤ) (p : U) : fast a b d p = ucheck a b d p := by
  rw [fast,fastAux_eq]
  simp [ucheck,project,Function.comp_def]

theorem ulin_one (p : U) : ulin 1 1 p = uadd p (0 :: p) := by
  have h (v : U) : uadd (v ++ [0]) (0 :: v) = uadd v (0 :: v) := by
    suffices ∀ q : U, q.length = v.length+1 → uadd (v ++ [0]) q = uadd v q by
      exact this _ rfl
    induction v with
    | nil =>
      intro q hq
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hq
      simp [uadd]
    | cons c v ih =>
      rintro (_|⟨a,q⟩) hq
      · simp at hq
      · rw [List.cons_append,uadd,uadd,ih q (Nat.succ.inj hq)]
  simp [ulin,uscale,h]

theorem ulin_shift (p : U) : ulin 0 1 p = 0 :: p := by
  have h (v : U) : uadd (uscale 0 v) v = v := by
    induction v with
    | nil => rfl
    | cons c v ih =>
      change (0 * c+c) :: uadd (uscale 0 v) v = c :: v
      simp [ih]
  have h' : uscale 0 (p ++ [0]) = uscale 0 (0 :: p) := by
    induction p with
    | nil => rfl
    | cons c p ih =>
      change (0 * c) :: uscale 0 (p ++ [0]) = (0 * 0) :: uscale 0 (c :: p)
      rw [ih]
      simp [uscale]
  rw [ulin,h']
  have hu : uscale 1 p = p := by simp [uscale]
  rw [hu,h]

def unitAux : U → U × U
  | [] => ([0],[1])
  | c :: p =>
    let v := unitAux p
    let w := uadd v.2 (0 :: v.2)
    (uadd (uscale c w) (0 :: v.1),w)

theorem unitAux_eq (p : U) : unitAux p = fastAux 0 1 1 p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [unitAux,fastAux,ih,ulin_shift,ulin_one]

def unit (p : U) : Bool := (unitAux p).1.all fun c => decide (0 < c)

theorem unit_eq (p : U) : unit p = ucheck 0 1 1 p := by
  rw [unit,unitAux_eq,← fast_eq]
  rfl

theorem bcheck_of_parts (a b d : ℤ) (p q : B)
    (he : bern a b d (swap p) = q) (hq : q.all unit = true) :
    bcheck a b d p = true := by
  rw [bcheck,he]
  exact List.all_eq_true.mpr fun c hc => by rw [← unit_eq]; exact List.all_eq_true.mp hq c hc

end Spencer.Global.Bivar
