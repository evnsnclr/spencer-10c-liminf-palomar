module

public import Spencer.Asymptotic.Directional
public import Spencer.Asymptotic.PartitionFunction
public import Spencer.Asymptotic.Differential
public import Spencer.Asymptotic.Rigidity

@[expose] public section

/-!
# Entropic comparison and its product equality case
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace Spencer.Asymptotic.Expectation

open Rotation Weak Noise Jacobian Blur Directional Differential PartitionFunction
open Spencer.Asymptotic.Frame

variable {v : ℝ≥0} {P Q R : Single} {t d : ℝ} {J : Measure Plane}

structure Mean (J : Measure Plane) (F : Plane → ℝ) (m : ℝ) : Prop where
  integrable : Integrable F J
  value : (∫ z, F z ∂J) = m

variable {F G : Plane → ℝ} {m n : ℝ}

theorem Mean.add (h : Mean J F m) (k : Mean J G n) :
    Mean J (fun z => F z + G z) (m+n) :=
  ⟨h.integrable.add k.integrable,by rw [integral_add h.integrable k.integrable,h.value,k.value]⟩

theorem Mean.sub (h : Mean J F m) (k : Mean J G n) :
    Mean J (fun z => F z - G z) (m-n) :=
  ⟨h.integrable.sub k.integrable,by rw [integral_sub h.integrable k.integrable,h.value,k.value]⟩

theorem Mean.scale (h : Mean J F m) (c : ℝ) :
    Mean J (fun z => c * F z) (c*m) :=
  ⟨h.integrable.const_mul c,by rw [integral_const_mul,h.value]⟩

theorem constant [IsProbabilityMeasure J] (c : ℝ) : Mean J (fun _ => c) c :=
  ⟨integrable_const _,by simp⟩

theorem projection (hv : 0 < v) {X : Single} {f : Plane → ℝ}
    (hf : Measurable f) (hp : J.map f = smooth v X) :
    Mean J (fun z => log (pdf v X (f z))) (-entropy v X) := by
  have h : MeasurePreserving f J (smooth v X) := ⟨hf,hp⟩
  have hi := log_integrable hv X
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  unfold entropy
  rw [neg_neg,← hp,integral_map hf.aemeasurable]
  exact hi.aestronglyMeasurable.mono_measure hp.le

def score (t p q r : ℝ) :=
  a t * (-r + -r) + b t * (-q) + correction t - (-p + -q)

theorem test_mean [IsProbabilityMeasure J] (hv : 0 < v) (h : Marginals v P Q R J) (t : ℝ) :
    Mean J (test v P Q R t) (score t (entropy v P) (entropy v Q) (entropy v R)) :=
  let hp := projection hv measurable_fst h.first
  let hq := projection hv measurable_snd h.second
  let hr := projection hv posLin.continuous.measurable h.positive
  let hs := projection hv negLin.continuous.measurable h.negative
  ((((hr.add hs).scale (a t)).add (hq.scale (b t))).add
    (constant (correction t))).sub (hp.add hq)

theorem comparison [IsProbabilityMeasure J] (hv : 0 < v) (h : Marginals v P Q R J)
    (hb : Budget v P Q J d) (ht : 0 < t) (ht' : t ≤ 1) :
    score t (entropy v P) (entropy v Q) (entropy v R) ≤ d := by
  have hm := test_mean hv h t
  obtain ⟨hi,he⟩ := partition hv P Q R ht ht'
  have hle := hb _ (continuous_test hv P Q R t).measurable hm.integrable hi
  change Approx.Expr J (product v P Q) _ ≤ d at hle
  unfold Approx.Expr at hle
  rw [hm.value] at hle
  linarith

theorem even (v : ℝ≥0) (X : Single) (y : ℝ) :
    pdf v X (-y) = pdf v X y := by
  have h (x : ℝ) : pairPDF v x (-y) = pairPDF v x y := by
    simp only [pairPDF,Normal.density_formula,sub_neg_eq_add,
      show (-y - x)^2 = (y+x)^2 by ring,show (-y+x)^2 = (y-x)^2 by ring]
    rw [add_comm]
  unfold Blur.pdf
  simp_rw [h]

theorem rigidity [IsProbabilityMeasure J] (hv : 0 < v) (h : Marginals v P Q R J)
    (hj : J = product v P Q) (hpq : entropy v P = entropy v Q)
    (hrp : entropy v R = entropy v P) :
    Gibbs.Quadratic (pdf v R) := by
  have hm := test_mean hv h 1
  obtain ⟨hi,he⟩ := partition hv P Q R (t := 1) zero_lt_one le_rfl
  rw [← hj] at hi he
  have hj' : volume ≪ J := hj.symm ▸ product_dominates hv P Q
  have hz : (∫ z, test v P Q R 1 z ∂J) = 0 := by
    rw [hm.value,hrp,hpq]
    norm_num [score,correction,a,b]
  have hzero := strict hj' (continuous_test hv P Q R 1) hm.integrable hi hz he
  have hlin (x y : ℝ) : log (pdf v P x) + log (pdf v Q y) =
      log (pdf v R ((x+y)/√2)) + log (pdf v R ((x-y)/√2)) := by
    have h0 := hzero (x,y)
    norm_num [test,Geometric.exponent,value,correction,a,b,posLin_apply,negLin_apply] at h0
    linarith
  have heven (x : ℝ) : log (pdf v R (-x)) = log (pdf v R x) := by rw [even]
  have hc := (pdf_continuous hv R).log fun z => (pdf_pos hv R z).ne'
  refine ⟨log (pdf v R 0),log (pdf v R 1) - log (pdf v R 0),fun y => ?_⟩
  exact (Rigidity.log_quadratic hlin heven hc y).trans (by rw [mul_comm (y^2)])

end Spencer.Asymptotic.Expectation
