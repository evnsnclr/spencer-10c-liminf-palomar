module

public import Spencer.Asymptotic.Normal
public import Spencer.Asymptotic.Transport
public import Spencer.Asymptotic.Frame

@[expose] public section

/-!
# Gaussian entropy comparison in both directions

Any positive density with a quadratic logarithm maximizes entropy
among positive densities with its second moment. The reverse bound
then requires no classification of the quadratic coefficient.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace Spencer.Asymptotic.Gibbs

open Spencer.Asymptotic.Normal Transport

def reference := 1/2 - log (peak 1)

structure Law (p : ℝ → ℝ) (M H : ℝ) : Prop extends Density p where
  square : Integrable (fun y => p y * y^2)
  moment : (∫ y, p y * y^2) = M
  info : Integrable (fun y => p y * log (p y))
  entropy : (∫ y, p y * log (p y)) = -H

def Quadratic (p : ℝ → ℝ) :=
  ∃ c k : ℝ, ∀ y, log (p y) = c + k*y^2

variable {p q : ℝ → ℝ} {M H J : ℝ}

theorem cross (hp : Density p) (hs : Integrable (fun y => p y * y^2))
    (hm : (∫ y, p y * y^2) = M) (c k : ℝ) :
    Integrable (fun y => p y * (c+k*y^2)) ∧
    (∫ y, p y * (c+k*y^2)) = c+k*M := by
  have e (y : ℝ) : p y * (c+k*y^2) = c*p y + k*(p y*y^2) := by ring
  simp only [e]
  have hc := hp.integrable.const_mul c
  have hk := hs.const_mul k
  exact ⟨hc.add hk,by rw [integral_add hc hk,integral_const_mul,integral_const_mul,
    hp.total,hm,mul_one]⟩

theorem comparison (hp : Law p M H) (hq : Law q M J) (hc : Quadratic q) :
    H ≤ J := by
  obtain ⟨c,k,hk⟩ := hc
  obtain ⟨hi,he⟩ := cross hp.toDensity hp.square hp.moment c k
  have eq := (cross hq.toDensity hq.square hq.moment c k).2
  simp_rw [← hk] at hi he eq
  have hle := integral_mono (hi.sub hp.info) (hq.integrable.sub hp.integrable) (fun y => by
    simp only [Pi.sub_apply,← mul_sub]
    exact Frame.log_tangent (hq.positive y) (hp.positive y))
  change (∫ y, p y * log (q y) - p y * log (p y)) ≤ (∫ y, q y - p y) at hle
  rw [integral_sub hi hp.info, integral_sub hq.integrable hp.integrable,
    hp.entropy,hp.total,hq.total,he] at hle
  rw [hq.entropy] at eq
  linarith

theorem gaussian_density {u : ℝ≥0} (hu : 0 < u) : Density (gaussianPDFReal 0 u) := by
  refine ⟨fun y => gaussianPDFReal_pos _ _ _ hu.ne',?_,
    integral_gaussianPDFReal_eq_one _ hu.ne'⟩
  unfold gaussianPDFReal
  fun_prop

theorem log_peak {u : ℝ≥0} (hu : 0 < u) :
    log (peak u) = log (peak 1) - log u / 2 := by
  simp only [peak,NNReal.coe_one,mul_one,Real.log_inv,
    Real.log_sqrt (by positivity : 0 ≤ 2 * π * u), Real.log_sqrt (by positivity : 0 ≤ 2 * π)]
  rw [Real.log_mul (by positivity : 2 * π ≠ 0) (by positivity : (u:ℝ) ≠ 0)]
  ring

theorem gaussian_log {u : ℝ≥0} (hu : 0 < u) (y : ℝ) :
    log (gaussianPDFReal 0 u y) = log (peak u) + (-(2*(u:ℝ))⁻¹)*y^2 := by
  rw [log_density hu, sub_zero]
  ring

theorem gaussian_law {u : ℝ≥0} (hu : 0 < u) :
    Law (gaussianPDFReal 0 u) u (reference + log u/2) := by
  have hd := gaussian_density hu
  have hu' : 0 < (u:ℝ) := by positivity
  have hm : (∫ y, gaussianPDFReal 0 u y * y^2) = (u:ℝ) := by
    have h := square_integral 0 u
    rw [integral_gaussianReal_eq_integral_smul hu.ne'] at h
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_add,smul_eq_mul] using h
  have hs : Integrable (fun y => gaussianPDFReal 0 u y * y^2) := by
    by_contra hn
    exact hu'.ne' (hm.symm.trans (integral_undef hn))
  refine ⟨hd,hs,hm,?_,?_⟩
  · simp_rw [gaussian_log hu]
    exact (cross hd hs hm _ _).1
  · simp_rw [gaussian_log hu]
    rw [(cross hd hs hm _ _).2,log_peak hu]
    unfold reference
    field_simp
    ring

theorem gaussian_bound (hp : Law p M H) (hM : 0 < M) :
    H ≤ reference + log M/2 := by
  let u : ℝ≥0 := ⟨M,hM.le⟩
  have hu : 0 < u := hM
  exact comparison hp (gaussian_law hu) ⟨_,_,gaussian_log hu⟩

theorem gaussian_lower (hp : Law p M H) (hM : 0 < M) (hq : Quadratic p) :
    reference + log M/2 ≤ H := by
  let u : ℝ≥0 := ⟨M,hM.le⟩
  have hu : 0 < u := hM
  exact comparison (gaussian_law hu) hp hq

end Spencer.Asymptotic.Gibbs
