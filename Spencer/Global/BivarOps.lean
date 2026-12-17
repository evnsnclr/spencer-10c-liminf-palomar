module

public import Spencer.Global.Bivar

@[expose] public section

/-! Integer polynomial operations with evaluation lemmas. -/
namespace Spencer.Global.Bivar

def uscale (a : ℤ) (p : U) : U := p.map (a * ·)
def scale (a : ℤ) (p : B) : B := p.map (uscale a)
def usub (p q : U) : U := uadd p (uscale (-1) q)
def sub (p q : B) : B := add p (scale (-1) q)

def umul : U → U → U
  | [], _ => []
  | a :: p, q => uadd (uscale a q) (0 :: umul p q)

def byRow (a : U) (p : B) : B := p.map (umul a)

def mul : B → B → B
  | [], _ => []
  | a :: p, q => add (byRow a q) ([] :: mul p q)

def zzero (p : B) : B := p.map (fun a => [a.headD 0])
def zones (p : B) : B := p.map (fun a => [a.sum])
def shiftZ (p : B) : B := p.map (0 :: ·)
def liftX (p : U) : B := p.map (fun a => [a])
def swap : B → B
  | [] => []
  | a :: p => add (liftX a) (shiftZ (swap p))

theorem ueval_scale (a : ℤ) (p : U) (z : ℝ) :
    ueval (uscale a p) z = a * ueval p z := by
  induction p with
  | nil => simp [uscale,ueval]
  | cons b p ih =>
    simp only [uscale,List.map_cons,ueval] at *
    rw [ih,Int.cast_mul]
    ring

theorem eval_scale (a : ℤ) (p : B) (u z : ℝ) :
    eval (scale a p) u z = a * eval p u z := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih =>
    simp only [scale,List.map_cons,eval] at *
    rw [ih,ueval_scale]
    ring

theorem ueval_sub (p q : U) (z : ℝ) :
    ueval (usub p q) z = ueval p z - ueval q z := by
  simp [usub,ueval_add,ueval_scale,sub_eq_add_neg]

theorem eval_sub (p q : B) (u z : ℝ) :
    eval (sub p q) u z = eval p u z - eval q u z := by
  simp [sub,eval_add,eval_scale,sub_eq_add_neg]

theorem ueval_mul (p q : U) (z : ℝ) :
    ueval (umul p q) z = ueval p z * ueval q z := by
  induction p with
  | nil => simp [umul,ueval]
  | cons a p ih =>
    rw [umul,ueval_add,ueval_scale,ueval,ih,ueval,Int.cast_zero]
    ring

theorem eval_byRow (a : U) (p : B) (u z : ℝ) :
    eval (byRow a p) u z = ueval a z * eval p u z := by
  induction p with
  | nil => simp [byRow,eval]
  | cons b p ih =>
    simp only [byRow,List.map_cons,eval] at *
    rw [ih,ueval_mul]
    ring

theorem eval_mul (p q : B) (u z : ℝ) :
    eval (mul p q) u z = eval p u z * eval q u z := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih =>
    rw [mul,eval_add,eval_byRow,eval,ih,eval,ueval]
    ring

theorem ueval_zero (p : U) : ueval p 0 = p.headD 0 := by
  cases p <;> simp [ueval]

theorem ueval_one (p : U) : ueval p 1 = p.sum := by
  induction p <;> simp [ueval, *]

theorem eval_zzero (p : B) (u z : ℝ) :
    eval (zzero p) u z = eval p u 0 := by
  induction p with
  | nil => simp [zzero,eval]
  | cons a p ih =>
    simp only [zzero,List.map_cons,eval] at *
    rw [ih,ueval_zero]
    simp [ueval]

theorem eval_zones (p : B) (u z : ℝ) :
    eval (zones p) u z = eval p u 1 := by
  induction p with
  | nil => simp [zones,eval]
  | cons a p ih =>
    simp only [zones,List.map_cons,eval] at *
    rw [ih,ueval_one]
    simp [ueval]

theorem eval_shiftZ (p : B) (u z : ℝ) :
    eval (shiftZ p) u z = z * eval p u z := by
  induction p with
  | nil => simp [shiftZ,eval]
  | cons a p ih =>
    simp only [shiftZ,List.map_cons,eval] at *
    rw [ih,ueval,Int.cast_zero]
    ring

theorem eval_liftX (p : U) (u z : ℝ) : eval (liftX p) u z = ueval p u := by
  induction p with
  | nil => simp [liftX,eval,ueval]
  | cons a p ih =>
    simp only [liftX,List.map_cons,eval] at *
    rw [ih]
    simp [ueval]

theorem eval_swap (p : B) (u z : ℝ) : eval (swap p) u z = eval p z u := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [swap,eval_add,eval_liftX,eval_shiftZ,ih,eval]

end Spencer.Global.Bivar
