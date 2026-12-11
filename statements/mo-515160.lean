import Mathlib

/-!
# Coefficientwise convergence for a q-commuting unitary calculus

Source [MathOverflow 515160](https://mathoverflow.net/questions/515160).
The weak conclusion and its formulation follow @samuelmichelich in
https://github.com/lefttosolve2/open-math-agents/pull/187490.
Credit: @RiverMint78

The first conjunct states the weak convergence version of the proposed analogue of
Apostol's Proposition 1.8 on the norm closure of the ordered analytic
polynomials in the universal q-commutation algebra. Finitely supported
coefficients on pairs of natural numbers are evaluated with U first and
V second, with the entries of the pair giving the exponents. A universal
norm bound means the same
operator norm bound holds on evaluation in every Hilbert space
representation by q-commuting unitaries.

An element of the norm closure is given by a sequence of polynomials
Cauchy in the universal norm. The approximants for the given sequence of
elements are uniformly bounded. Coefficients are the limits of the
coefficients of the approximants. At the chosen pair of unitaries the
functional calculus is their limit in operator norm. Convergence on
vectors is weak, tested by all inner products.

The q-analogue of Apostol's C-zero condition is uniform decay of the
matrix coefficients of each power of U or V after applying any
polynomial in the universal unit ball. The quantifiers allow the decay
threshold to depend on the two vectors and the tolerance.

The second conjunct gives the obstruction to a strong version for
unitaries: even coefficientwise-null polynomials in the universal unit
ball can keep the norm of a nonzero vector constant.
-/

namespace OMA.S_mo_515160

open Filter
open scoped Topology

universe u

abbrev AnalyticPolynomial := (ℕ × ℕ) →₀ ℂ

abbrev Operators (H : Type u) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def QCommutes (q : ℂ) (U V : unitary (Operators H)) : Prop :=
  (U : Operators H) * (V : Operators H) = q • ((V : Operators H) * (U : Operators H))

noncomputable def evaluate (U V : unitary (Operators H)) (p : AnalyticPolynomial) :
    Operators H :=
  p.sum fun e a => a • ((U : Operators H) ^ e.1 * (V : Operators H) ^ e.2)

end

def UniversalNormLE (q : ℂ) (p : AnalyticPolynomial) (B : ℝ) : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S T : unitary (Operators K)), QCommutes q S T → ‖evaluate S T p‖ ≤ B

def HasWeakPowerDecay {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : ℂ) (U V : unitary (Operators H)) : Prop :=
  ∀ (x y : H) (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : AnalyticPolynomial, UniversalNormLE.{u} q p 1 →
      ‖inner ℂ (evaluate U V p (((U : Operators H) ^ n) x)) y‖ < ε ∧
      ‖inner ℂ (evaluate U V p (((V : Operators H) ^ n) x)) y‖ < ε

def WeakConclusion : Prop :=
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (q : ℂ) (U V : unitary (Operators H)) (p : ℕ → ℕ → AnalyticPolynomial)
      (coeff : ℕ → ℕ × ℕ → ℂ),
      ‖q‖ = 1 → QCommutes q U V → HasWeakPowerDecay q U V →
      (∃ B : ℝ, 0 < B ∧ ∀ n j, UniversalNormLE.{u} q (p n j) B) →
      (∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, UniversalNormLE.{u} q (p n j - p n k) ε) →
      (∀ n e, Tendsto (fun j => p n j e) atTop (𝓝 (coeff n e))) →
      (∀ e, Tendsto (fun n => coeff n e) atTop (𝓝 0)) →
      ∃ A : ℕ → Operators H,
        (∀ n, Tendsto (fun j => evaluate U V (p n j)) atTop (𝓝 (A n))) ∧
        ∀ x y : H, Tendsto (fun n => inner ℂ (A n x) y) atTop (𝓝 0)

def StrongObstruction : Prop :=
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (q : ℂ) (U V : unitary (Operators H)) (x : H), x ≠ 0 →
      ∃ p : ℕ → AnalyticPolynomial,
        (∀ n, UniversalNormLE.{u} q (p n) 1) ∧
        (∀ e, Tendsto (fun n => p n e) atTop (𝓝 0)) ∧
        ¬ Tendsto (fun n => evaluate U V (p n) x) atTop (𝓝 0)

theorem main : WeakConclusion.{u} ∧ StrongObstruction.{u} := by
  sorry

end OMA.S_mo_515160
