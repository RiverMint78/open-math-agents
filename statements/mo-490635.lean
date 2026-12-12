import Mathlib

/-!
# Completely ω-branching homogeneous trees for computable functionals

Source: https://mathoverflow.net/questions/490635 (Peter Gerdes)
Credit: @RiverMint78

We address both mathematical questions. Every computable functional admits
a completely ω-branching tree homogeneous for totality, but in general no
such tree is arithmetical (so in particular none is Δ⁰₄).

Only the domain of the functional matters. We use the usual effective-open
presentation of convergence on input i. A finite initial segment of the
oracle and a natural certificate pass a primitive recursive check, e.g. a
halting computation with a time bound and all queries inside that segment.
Conversely any such check defines a functional by searching for a passing
pair of length and certificate and returning zero when one is found.
-/

namespace OMA.S_mo_490635

abbrev Word := List ℕ
abbrev Test := ℕ × Word × ℕ → Prop

def pref (x : ℕ → ℕ) (k : ℕ) : Word := List.ofFn (fun i : Fin k => x i.val)

def Branching (T : Set Word) : Prop :=
  [] ∈ T ∧ (∀ s j, s ++ [j] ∈ T → s ∈ T) ∧
    ∀ s ∈ T, ∀ b : ℕ, ∃ j ≥ b, s ++ [j] ∈ T

def Path (T : Set Word) (x : ℕ → ℕ) : Prop := ∀ k, pref x k ∈ T

def Total (p : Test) (x : ℕ → ℕ) : Prop := ∀ i : ℕ, ∃ k w : ℕ, p (i, pref x k, w)

def Homogeneous (p : Test) (T : Set Word) : Prop :=
  (∀ x, Path T x → Total p x) ∨ (∀ x, Path T x → ¬ Total p x)

/-- Alternating quantifiers in front of a bounded universal-machine test.
The innermost variable is a time bound. Its existential quantification
expresses halting and its universal dual expresses nonhalting. -/
def quant (c : Nat.Partrec.Code) : ℕ → Word → Prop
  | 0, u => (c.evaln u.headI (Encodable.encode u.tail)).isSome = false
  | n + 1, u => ∃ j : ℕ, ¬ quant c n (j :: u)

/-- Prenex normal form for arithmetic membership, on nodes given by their
parent and last digit. The root is fixed. The complement of an arithmetic
relation can always be written with existential first quantifier (insert
a dummy if necessary), alternating blocks coded by single numbers, and a
computable matrix. Replace the matrix by a halting or nonhalting test
for it or its negation, as required by the parity of the last block. -/
def Arithmetic (T : Set Word) : Prop :=
  ∃ (c : Nat.Partrec.Code) (n : ℕ), ∀ s j, s ++ [j] ∈ T ↔ ¬ quant c n (j :: s)

theorem main :
    (∀ p : Test, PrimrecPred p → ∃ T, Branching T ∧ Homogeneous p T) ∧
    ¬ (∀ p : Test, PrimrecPred p → ∃ T, Branching T ∧ Homogeneous p T ∧ Arithmetic T) := by
  sorry

end OMA.S_mo_490635
