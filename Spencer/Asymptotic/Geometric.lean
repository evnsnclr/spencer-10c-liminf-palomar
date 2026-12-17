module

public import Spencer.Asymptotic.Jacobian
public import Spencer.Asymptotic.Transport

@[expose] public section

/-!
# A three-projection geometric Brascamp–Lieb inequality

The integral inequality is proved directly in the two physical
coordinates, using two one-dimensional transports. All scales remain
unmodified. The parameter t=1 includes the orthogonal endpoint.
-/

noncomputable section

open MeasureTheory Real
namespace Spencer.Asymptotic.Geometric

open Spencer.Asymptotic.Frame Jacobian Transport

variable {g r q R Q : ℝ → ℝ} {K t : ℝ}

def exponent (t : ℝ) (r q : ℝ → ℝ) (z : Plane) :=
  value t (log (r (posLin z))) (log (r (negLin z))) (log (q z.2))

def integrand (t : ℝ) (r q : ℝ → ℝ) (z : Plane) := exp (exponent t r q z)

theorem integrand_continuous (t : ℝ) (hr : Density r) (hq : Density q) :
    Continuous (integrand t r q) := by
  have h := hr.continuous.log (fun z => (hr.positive z).ne')
  have k := hq.continuous.log (fun z => (hq.positive z).ne')
  exact (((continuous_const.mul ((h.comp posLin.continuous).add
    (h.comp negLin.continuous))).add (continuous_const.mul
      (k.comp continuous_snd))).add continuous_const).rexp

def ratio (g r R : ℝ → ℝ) (x : ℝ) := r x / g (R x)

theorem ratio_pos (hg : Density g) (hr : Density r) (R : ℝ → ℝ) (x : ℝ) :
    0 < ratio g r R x := div_pos (hr.positive x) (hg.positive _)

theorem log_ratio (hg : Density g) (hr : Density r) (hk : ∀ x, log (g x) = K-x^2/2)
    (R : ℝ → ℝ) (x : ℝ) :
    log (r x) = K-(R x)^2/2 + log (ratio g r R x) := by
  rw [ratio,log_div (hr.positive _).ne' (hg.positive _).ne',hk]
  ring

theorem dominate (hg : Density g) (hk : ∀ x, log (g x) = K-x^2/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : Density r) (hq : Density q)
    (R Q : ℝ → ℝ) (z : Plane) :
    integrand t r q z ≤ |jac t (ratio g r R (posLin z)) (ratio g r R (negLin z))
      (ratio g q Q z.2)| * (g (lift t R Q z).1 * g (lift t R Q z).2) := by
  let U := ratio g r R (posLin z)
  let V := ratio g r R (negLin z)
  let W := ratio g q Q z.2
  have hu : 0 < U := ratio_pos hg hr R _
  have hv : 0 < V := ratio_pos hg hr R _
  have hw : 0 < W := ratio_pos hg hq Q _
  have hj := jac_pos ht ht' hu hv hw
  rw [abs_of_pos hj,← mul_assoc]
  have hx := hg.positive (lift t R Q z).1
  have hy := hg.positive (lift t R Q z).2
  rw [integrand,← Real.le_log_iff_exp_le (mul_pos (mul_pos hj hx) hy),
    Real.log_mul (mul_pos hj hx).ne' hy.ne',Real.log_mul hj.ne' hx.ne',hk,hk]
  unfold exponent
  rw [log_ratio hg hr hk R,log_ratio hg hr hk R (negLin z),log_ratio hg hq hk Q]
  exact log_bound ht ht' hu hv hw _ _ _ _

theorem bound (hg : Density g) (hk : ∀ x, log (g x) = K-x^2/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : Density r) (hq : Density q) :
    Integrable (integrand t r q) ∧ (∫ z, integrand t r q z) ≤ 1 := by
  obtain ⟨R,hrm,_,hrd⟩ := exists_transport hr hg
  obtain ⟨Q,hqm,_,hqd⟩ := exists_transport hq hg
  let F (z : Plane) := g z.1 * g z.2
  have hi : Integrable F := hg.integrable.mul_prod hg.integrable
  have hn (z : Plane) : 0 ≤ F z := mul_nonneg (hg.positive _).le (hg.positive _).le
  obtain ⟨hi',h₁⟩ := substitution (D := ratio g r R) (E := ratio g q Q)
    ht ht' hrm hqm hrd hqd F hi hn
  have hle := dominate hg hk ht ht' hr hq R Q
  have h₂ : Integrable (integrand t r q) := hi'.mono_nonneg
    (integrand_continuous t hr hq).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall hle)
  have h₃ : ∫ z, F z = 1 := by
    change (∫ z : Plane, g z.1 * g z.2 ∂(volume.prod volume)) = 1
    rw [integral_prod_mul,hg.total,one_mul]
  exact ⟨h₂,(integral_mono h₂ hi' hle).trans (h₁.trans_eq h₃)⟩

end Spencer.Asymptotic.Geometric
