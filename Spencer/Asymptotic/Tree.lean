module

public import Spencer.Asymptotic.Doubling
public import Spencer.Asymptotic.Conditional

@[expose] public section

/-!
# Finite random shuffled Hadamard matrices

Each sample is a matrix built by independent duplication and a uniform
relative permutation. The auxiliary sign vector is sampled separately.
The law of the following level is the pushforward of the two empirical
states and matching, including the respective probability normalizations.
-/

noncomputable section

open Finset Filter
namespace Spencer.Asymptotic.Tree
open Spencer.Asymptotic.Uniform Hadamard Doubling Lottery Matching Rate

structure Source (n : ℕ) where
  Ω : Type
  finite : Fintype Ω
  inhabited : Nonempty Ω
  draw : Ω → Mat n
  valid : ∀ ω, Good (draw ω)

attribute [instance] Source.finite Source.inhabited

variable {n m : ℕ} {X Y : Type*}

def Source.support (E : Source n) : Finset (Mat n) := by
  classical
  exact Finset.univ.image E.draw

theorem Source.mem_support (E : Source n) (A : Mat n) :
    A ∈ E.support ↔ ∃ ω, E.draw ω = A := by
  classical
  simp [Source.support]

def Source.weight (E : Source n) (A : Mat n) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun ω => E.draw ω = A)).card : ℝ) / Fintype.card E.Ω

theorem Source.integrate (E : Source n) (f : Mat n → ℝ) :
    (∑ A ∈ E.support, E.weight A * f A) = mean (fun ω => f (E.draw ω)) := by
  classical
  have hs := Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (g := E.draw)
    (t := E.support) (fun ω _ => (E.mem_support _).mpr ⟨ω,rfl⟩) f
  unfold mean
  rw [← hs,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  rw [sum_const,nsmul_eq_mul,Source.weight]
  ring

def Source.ensemble (E : Source n) : Ensemble n where
  support := E.support
  valid := by
    intro A hA
    obtain ⟨ω,rfl⟩ := (E.mem_support A).mp hA
    exact E.valid ω
  weight := E.weight
  pos := by
    intro A _
    unfold Source.weight
    positivity
  total := by
    simpa [mean_const] using E.integrate (fun _ => 1)

abbrev Source.Signed (E : Source n) := E.Ω × Bits n

def Source.observe (E : Source n) (f : State n X) (p : E.Signed) : X :=
  f (E.draw p.1) p.2

theorem Source.mass_eq (E : Source n) (f : State n X) (U : Set X) :
    mass E.ensemble f U = hit (E.observe f) U := by
  classical
  change (∑ A ∈ E.support, E.weight A * ((passing (f A) U).card : ℝ)) / (2:ℝ)^n = _
  rw [E.integrate,hit,mean_prod]
  have hm (ω : E.Ω) :
      mean (fun b => mark (E.observe f (ω,b) ∈ U)) =
        ((passing (f (E.draw ω)) U).card : ℝ) / (2:ℝ)^n := by
    change hit (f (E.draw ω)) U = _
    rw [hit_eq_card]
    simp [passing]
  simp_rw [hm]
  simp only [mean,← Finset.sum_div,div_div]
  rw [mul_comm]

def Source.merge (E : Source n) : Source (2*n) where
  Ω := Space E.Ω n
  finite := inferInstance
  inhabited := inferInstance
  draw p := double (E.draw p.1) (E.draw p.2.1) p.2.2
  valid p := double_good (E.valid p.1) (E.valid p.2.1) p.2.2

def Source.transport (e : n = m) (E : Source n) : Source m := e ▸ E

theorem Source.transport_mass (e : n = m) (E : Source n)
    (f : ∀ k, State k X) (U : Set X) :
    hit ((E.transport e).observe (f m)) U = hit (E.observe (f n)) U := by
  subst m
  rfl

def leaf (s : Start) : Source s.size where
  Ω := Unit
  finite := inferInstance
  inhabited := inferInstance
  draw _ := s.matrix
  valid _ := s.good

def generate (s : Start) : ∀ j : ℕ, Source (2^j * s.size)
  | 0 => (leaf s).transport (by simp)
  | j+1 => (generate s j).merge.transport (order_next ⟨j,s⟩).symm

def source (i : Index) : Source i.order := generate i.start i.depth

theorem source_next (i : Index) :
    source i.next = (source i).merge.transport (order_next i).symm := by
  cases i
  rfl

def Source.couple (E : Source n) : Space E.Signed n ≃ E.merge.Signed where
  toFun p := ((p.1.1,p.2.1.1,p.2.2),bitsEquiv (p.1.2,p.2.1.2))
  invFun p := ((p.1.1,(bitsEquiv.symm p.2).1),
    (p.1.2.1,(bitsEquiv.symm p.2).2),p.1.2.2)
  left_inv := by
    rintro ⟨⟨x,a⟩,⟨y,b⟩,π⟩
    simp
  right_inv := by
    rintro ⟨⟨x,y,π⟩,z⟩
    simp

theorem Source.merge_observe (E : Source n) (f : State (2*n) X) (x y : E.Signed)
    (π : Perm n) :
    E.merge.observe f (E.couple (x,y,π)) =
      f (double (E.draw x.1) (E.draw y.1) π) (joinBits (x.2,y.2)) := rfl

abbrev Sample (i : Index) := (source i).Signed

def observe (f : ∀ n, State n X) (i : Index) : Sample i → X :=
  (source i).observe (f i.order)

def law (f : ∀ n, State n X) : Family Index X := family (observe f)

theorem family_ext {ι : Type*} {P Q : Family ι X}
    (h : ∀ i U, P.mass i U = Q.mass i U) : P = Q := by
  cases P
  cases Q
  congr
  exact funext fun i => funext (h i)

theorem law_eq (f : ∀ n, State n X) :
    law f = empirical (fun i => (source i).ensemble) (fun i => f i.order) := by
  exact family_ext fun i U => ((source i).mass_eq (f i.order) U).symm

variable (f : ∀ n, State n X) (ρ : ∀ i, Space (Sample i) i.order → Y) (parent : Y → X)

def Merges : Prop :=
  ∀ i (x y : Sample i) (π : Perm i.order),
    parent (ρ i (x,y,π)) =
      f (2*i.order) (double ((source i).draw x.1) ((source i).draw y.1) π)
        (joinBits (x.2,y.2))

theorem pushforward (h : Merges f ρ parent) (i : Index) (U : Set X) :
    (law f).mass i.next U = (family ρ).mass i (parent ⁻¹' U) := by
  change hit ((source i.next).observe (f i.next.order)) U = hit (ρ i) (parent ⁻¹' U)
  rw [source_next,Source.transport_mass _ _ f]
  unfold hit
  rw [← mean_equiv (source i).couple]
  congr 1
  funext p
  rcases p with ⟨x,y,π⟩
  rw [Source.merge_observe,← h i x y π]
  rfl

theorem rate_step [TopologicalSpace X] (h : Merges f ρ parent) (x : X) (r : ℝ) :
    Above (law f) depthFilter speed r x ↔
      Above ((family ρ).map parent) depthFilter (fun i => 2 * speed i) r x :=
  above_next (P := law f) (Q := family ρ) (g := parent)
    (pushforward f ρ parent h) x r

theorem order_tendsto : Tendsto Index.order depthFilter atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [speed_tendsto.eventually (eventually_ge_atTop (m : ℝ))] with i hi
  exact Nat.cast_le.mp hi

theorem conditional [TopologicalSpace Y] (a b : Y → X)
    (ha : ∀ i x y π, a (ρ i (x,y,π)) = observe f i x)
    (hb : ∀ i x y π, b (ρ i (x,y,π)) = observe f i y)
    {z : Y} {d : ℝ} (hw : Witness ρ z d) :
    Conditional (family ρ) (law f) depthFilter speed a b z d :=
  Matching.conditional ρ (observe f) a b order_tendsto ha hb hw

theorem liminf [TopologicalSpace X] [CompactSpace X] {F : X → ℝ}
    (hf : Continuous F) {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ)
    (hrep : ∀ n, 0 < n → ∀ A : Mat n, Good A → ∀ b,
      F (f n A b) = (∑ i, min (normRow A b i ^ 2) (C ^ 2)) / n)
    (h : ∀ x, 1 ≤ F x → Above (law f) depthFilter speed (Real.log 2 + δ) x) :
    C < Filter.liminf Limit.signThreshold atTop := by
  rw [law_eq] at h
  refine liminf_of_face_rate _ _ ?_ hf hc hd h
  intro i A hA b
  rw [truncated_norm]
  exact hrep _ (order_pos i) A ((source i).ensemble.valid A hA) b

end Spencer.Asymptotic.Tree
