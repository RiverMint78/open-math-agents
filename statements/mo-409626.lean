import Mathlib

/-!
# Conditions for a minimal derived A-infinity algebra to be bounded

Source: https://mathoverflow.net/questions/409626 (including the edit)
Credit: @RiverMint78

The question asks for a sufficient condition on the input DGA. We give one
by characterizing when one can take a particularly small strict model.
See S. Sagave, https://arxiv.org/abs/0711.4499, Theorem 1.1, Definitions
2.10, 2.19, 3.2 and Remark 2.11. We ask for existence, with no prescribed
cofibrant replacement or choice of transfer.
-/

namespace OMA.S_mo_409626

/-- A unital associative, homologically graded DGA. The carrier is the
internal direct sum of its homogeneous components, with no support bound. -/
structure DGA (k A : Type) [CommRing k] [Ring A] [Algebra k A] where
  part : ℤ → Submodule k A
  grading : DirectSum.IsInternal part
  unit_mem : (1 : A) ∈ part 0
  mul_mem : ∀ i j : ℤ, ∀ x ∈ part i, ∀ y ∈ part j, x * y ∈ part (i + j)
  d : A →ₗ[k] A
  degree : ∀ i : ℤ, ∀ x ∈ part i, d x ∈ part (i - 1)
  sq_zero : ∀ x, d (d x) = 0
  d_one : d 1 = 0
  leibniz : ∀ i : ℤ, ∀ x ∈ part i, ∀ y,
    d (x * y) = d x * y + (if Even i then x * d y else -(x * d y))

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

def Cycle (D : DGA k A) (i : ℤ) (x : A) : Prop :=
  x ∈ D.part i ∧ D.d x = 0

def Boundary (D : DGA k A) (i : ℤ) (x : A) : Prop :=
  ∃ y ∈ D.part (i + 1), D.d y = x

/-- A length at most one projective resolution as a k-module.
There is no algebra structure or multiplication constraint on Q. -/
def PDAtMostOne (k M : Type) [CommRing k] [AddCommGroup M] [Module k M] : Prop :=
  ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module k Q) (q : Q →ₗ[k] M),
    Module.Projective k Q ∧ Function.Surjective q ∧ Module.Projective k (LinearMap.ker q)

/-- The test on the input. Homology is concentrated in degree zero,
Z₀ → H₀ has a unital algebra section (with image S), and H₀ has
projective dimension at most one over k. Boundaries in Z₀ are allowed. -/
def Criterion (D : DGA k A) : Prop :=
  (∀ i : ℤ, i ≠ 0 → ∀ x, Cycle D i x → Boundary D i x) ∧
  ∃ S : Subalgebra k A, (∀ x ∈ S, Cycle D 0 x) ∧
    (∀ x, Cycle D 0 x → ∃ s ∈ S, Boundary D 0 (x - s)) ∧
    (∀ s ∈ S, Boundary D 0 s → s = 0) ∧ PDAtMostOne k S

variable {P I : Type} [Ring P] [Algebra k P] [AddCommGroup I] [Module k I]

/-- Component form of the bidga axioms on E₀₀ = P, E₁₀ = I, zero elsewhere.
The vertical differential is zero (minimality). The only operations are
m₁₁ = d from I to P and m₀₂ given by multiplication on P, the two actions
and zero on I × I. Thus mᵢⱼ = 0 for i + j ≥ 3. The first five equations
are the remaining unit and associativity laws. Then come the horizontal
Leibniz rules, including d(xy) = (dx)y - x(dy) = 0 for x,y in I.
Both square-zero laws and commutation follow from the zero components. -/
def BidgaLaws (d : I →ₗ[k] P) (L : P →ₗ[k] I →ₗ[k] I) (R : I →ₗ[k] P →ₗ[k] I) : Prop :=
  (∀ x, L 1 x = x) ∧ (∀ x, R x 1 = x) ∧
  (∀ p q x, L (p * q) x = L p (L q x)) ∧
  (∀ x p q, R (R x p) q = R x (p * q)) ∧
  (∀ p x q, R (L p x) q = L p (R x q)) ∧
  (∀ p x, d (L p x) = p * d x) ∧
  (∀ x p, d (R x p) = d x * p) ∧
  (∀ x y, L (d x) y = R x (d y))

/-- A strict bidga map (f on P, zero on I) inducing an isomorphism
on horizontal homology of vertical homology. The first two clauses
express compatibility with both differentials. At (1,0) we need ker d = 0,
at (0,0) we need surjectivity and injectivity of P / im d → H₀(A),
and at (0,i) for i ≠ 0 we need Hᵢ(A) = 0. All other entries are zero. -/
def StrictE2 (D : DGA k A) (d : I →ₗ[k] P) (f : P →ₐ[k] A) : Prop :=
  (∀ p, Cycle D 0 (f p)) ∧ (∀ x, f (d x) = 0) ∧ Function.Injective d ∧
  (∀ x, Cycle D 0 x → ∃ p, Boundary D 0 (x - f p)) ∧
  (∀ p, Boundary D 0 (f p) → ∃ x, d x = p) ∧
  (∀ i : ℤ, i ≠ 0 → ∀ x, Cycle D i x → Boundary D i x)

/-- A two-column minimal model which is itself a projective E₁-resolution.
Its vertical homology is the model itself, with k-linearly split unit. -/
def HasTwoColumnModel (D : DGA k A) : Prop :=
  ∃ (P I : Type) (_ : Ring P) (_ : Algebra k P) (_ : AddCommGroup I) (_ : Module k I)
    (d : I →ₗ[k] P) (L : P →ₗ[k] I →ₗ[k] I) (R : I →ₗ[k] P →ₗ[k] I) (f : P →ₐ[k] A),
    Module.Projective k P ∧ Module.Projective k I ∧
    (∃ r : P →ₗ[k] k, ∀ t, r (algebraMap k P t) = t) ∧
    BidgaLaws d L R ∧ StrictE2 D d f

/-- The forward implication gives the requested sufficient condition.
The converse concerns only this strict shape of bounded minimal model. -/
theorem main : ∀ (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A] (D : DGA k A),
    Criterion D ↔ HasTwoColumnModel D := by
  sorry

end OMA.S_mo_409626
