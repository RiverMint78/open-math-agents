import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Polynomial growth of a poly-ℤ group

Source: ghc1997, https://mathoverflow.net/questions/429500

The question asks for necessary and sufficient conditions on the successive
actions in an iterated semidirect product by ℤ. Test each action on just the
generators of the preceding group. The intrinsic word lengths of their
images under the j-th power of the automorphism must grow at most polynomially
in |j|. This criterion uses the actions directly and needs no choice of
matrix realizations.

We state the recursive step for arbitrary finitely generated groups and
include the resulting criterion for every finite tower by ℤ. All generating
sets are symmetric and contain the identity, so their n-th powers are
exactly the closed word balls. The bound (n + 2)^d absorbs multiplicative
constants by increasing d.
-/

open scoped Pointwise
open SemidirectProduct

namespace OMA.S_mo_429500

variable {N G : Type*} [Group N] [Group G] [DecidableEq N] [DecidableEq G]

structure Generators (S : Finset N) : Prop where
  unit : 1 ∈ S
  symm : ∀ x ∈ S, x⁻¹ ∈ S
  covers : ∀ x : N, ∃ n : ℕ, x ∈ S ^ n

def PolynomialGrowth (S : Finset N) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, (S ^ n).card ≤ (n + 2) ^ d

/-- Only test single generators of N, measured in N itself. -/
def PolynomialAction (S : Finset N) (T : Finset G) (φ : G →* MulAut N) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, ∀ g ∈ T ^ n, ∀ s ∈ S, φ g s ∈ S ^ ((n + 2) ^ d)

def expanded (S : Finset N) (T : Finset G) (φ : G →* MulAut N) :
    Finset (N ⋊[φ] G) :=
  S.image inl ∪ T.image inr

def steps : Finset (Multiplicative ℤ) :=
  {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

/-- A tower with its canonical generators and the conjunction of its action tests. -/
inductive Tower : (H : Type) → [Group H] → [DecidableEq H] → Finset H → Prop → Prop
  | base : Tower (Multiplicative ℤ) steps True
  | extend {H : Type} [Group H] [DecidableEq H] {A : Finset H} {P : Prop}
      (φ : Multiplicative ℤ →* MulAut H) (prev : Tower H A P) :
      Tower (H ⋊[φ] Multiplicative ℤ) (expanded A steps φ) (P ∧ PolynomialAction A steps φ)

theorem main :
    (∀ (N G : Type*) [Group N] [Group G] [DecidableEq N] [DecidableEq G]
      (S : Finset N) (T : Finset G) (φ : G →* MulAut N),
      Generators S → Generators T →
      Generators (expanded S T φ) ∧
      (PolynomialGrowth (expanded S T φ) ↔
        PolynomialGrowth S ∧ PolynomialGrowth T ∧ PolynomialAction S T φ)) ∧
    (∀ (H : Type) [Group H] [DecidableEq H] (A : Finset H) (P : Prop),
      Tower H A P → Generators A ∧ (PolynomialGrowth A ↔ P)) := by
  sorry

end OMA.S_mo_429500
