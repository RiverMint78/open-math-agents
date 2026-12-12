import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# A Mittag-Leffler expansion for the inverse square root of the p-th cyclotomic polynomial

Source: https://mathoverflow.net/questions/352615
Question by Martin Ortiz (CC BY-SA 4.0).
Credit: @RiverMint78

We use the analytic-element interpretation of the open-ended request for a
continuation. The ordinary locus is |x| ≤ 1, |1−x| = 1, containing the open
unit disk. The denominator is normalized to have absolute value 1 there,
so the expansion converges uniformly there. This normalization matters for
the negative result at 2. We do not rule out pointwise interpolation with
unnormalized denominators.

We work in the completion of the algebraic closure. Multiplying through by
1 + x + ... + x^(p−1) expresses the square relation without a removable 0/0.
That relation and f(0) = 1 specify the germ. The coefficient bounds are
the exponential form of ord_p(a_n) ≥ rn−m with r > 0 and convergence of
g in a disk of radius greater than one. The two series are summed together.

We also require the denominator to be nonzero and the series to give a
square root at every Teichmüller representative. The value c at 1 is a
separate pointwise requirement outside the ordinary locus. The theorem
characterizes the possible c, without claiming analytic uniqueness there.
-/

namespace OMA.S_mo_352615
noncomputable section
open Polynomial Finset

variable (p : ℕ) [Fact (Nat.Prime p)]

def ordinary (x : ℂ_[p]) : Prop := ‖x‖ ≤ 1 ∧ ‖1-x‖ = 1

def teich (x : ℂ_[p]) : Prop := ∃ r : ℕ, 0 < r ∧ x^(p^r) = x

def expansion (c : ℂ_[p]) : Prop :=
  ∃ (h : ℂ_[p][X]) (a : ℕ → ℂ_[p][X]) (g : ℕ → ℂ_[p]) (f : ℂ_[p] → ℂ_[p])
    (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ i, ‖h.coeff i‖ ≤ 1) ∧
    (∀ x, ordinary p x → ‖h.eval x‖ = 1) ∧
    (∀ n, ‖g n‖ ≤ M * ρ^n ∧ ∀ i, ‖(a n).coeff i‖ ≤ M * ρ^n) ∧
    f 0 = 1 ∧ f 1 = c ∧
    ∀ x, ordinary p x ∨ teich p x →
      h.eval x ≠ 0 ∧
      HasSum (fun n => g n * x^n + (a n).eval x / (h.eval x)^n) (f x) ∧
      (f x)^2 * (∑ i ∈ range p, x^i) = 1

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)] (c : ℂ_[p]),
    expansion p c ↔ p ≠ 2 ∧ c^2 * (p : ℂ_[p]) = 1 := by
  sorry

end
end OMA.S_mo_352615
