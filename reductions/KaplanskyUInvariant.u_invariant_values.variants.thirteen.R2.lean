import FormalConjectures.Paper.KaplanskyUInvariant

/-!
# Detecting u = 13 via quotients of represented values

The remaining field search involves diagonal forms in at most seven variables.
For two diagonal forms A, B with nonzero coefficients and leading coefficient 1,
test whether every nonzero scalar is a quotient A(x)/B(y) with B(y) nonzero.
Only the pairs of dimensions (7,7) and (6,7) are needed. There is no requirement
that either block be anisotropic.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2

open QuadraticForm

/-- The general quotient test for a bound on anisotropic dimensions. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NeZero (2 : F)],
  let covers (m n : ℕ) : Prop :=
    ∀ (a : Fin (m + 1) → F) (b : Fin (n + 1) → F),
      a 0 = 1 → b 0 = 1 → (∀ i, a i ≠ 0) → (∀ j, b j ≠ 0) →
      ∀ c : F, c ≠ 0 → ∃ (x : Fin (m + 1) → F) (y : Fin (n + 1) → F),
        (∑ j, b j * y j ^ 2) ≠ 0 ∧ (∑ i, a i * x i ^ 2) = c * ∑ j, b j * y j ^ 2
  ∀ m n : ℕ, covers m n ↔ ∀ r ∈ anisotropicDims F, r < (m + 1) + (n + 1)

/-- Find a field on which all 7-by-7 quotients cover but some 6-by-7 pair misses a value. -/
def H2 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)),
  let covers (m n : ℕ) : Prop :=
    ∀ (a : Fin (m + 1) → F) (b : Fin (n + 1) → F),
      a 0 = 1 → b 0 = 1 → (∀ i, a i ≠ 0) → (∀ j, b j ≠ 0) →
      ∀ c : F, c ≠ 0 → ∃ (x : Fin (m + 1) → F) (y : Fin (n + 1) → F),
        (∑ j, b j * y j ^ 2) ≠ 0 ∧ (∑ i, a i * x i ^ 2) = c * ∑ j, b j * y j ^ 2
  covers 6 6 ∧ ¬ covers 5 6

theorem main : H1 → H2 → type_of% @KaplanskyUInvariant.u_invariant_values.variants.thirteen := by
  rintro test ⟨F, hF, h₂, h₇, h₆⟩
  have upper := (test F 6 6).mp h₇
  have lower := mt (test F 5 6).mpr h₆
  push Not at lower
  obtain ⟨r, hr, hr'⟩ := lower
  have heq : r = 13 := by have := upper r hr; omega
  exact ⟨F, hF, h₂, heq ▸ hr, fun i hi => by have := upper i hi; omega⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2
