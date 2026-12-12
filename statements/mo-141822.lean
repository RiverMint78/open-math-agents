import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card

/-!
# What a Benford test after powering reveals about the original data

Source: https://mathoverflow.net/questions/141822
Question by Mauricio Tec (CC BY-SA).
Credit: @RiverMint78

The question asks what one may infer about a database from conformity
to the first-digit law after a large power transformation. We address
the inference about the original first digits, with no distributional
model imposed on the data. Data are positive reals. Decimal first digits
are defined by half-open intervals in base-ten logarithms. The divisor
used for rescaling is fixed before the sample is chosen.

Even the entire ordered digit sequence after powering is compatible
with every ordered sequence of original first digits. We give the exact
threshold for integer powers without rescaling and a uniform sufficient
bound for real powers with arbitrary positive rescaling. In particular,
every original digit pattern can pass the transformed Benford test
to within less than one observation in each digit class.
-/

namespace OMA.S_mo_141822

noncomputable section
open Real

def Digit (d : ℕ) : Prop := 1 ≤ d ∧ d ≤ 9

def Leads (d : ℕ) (x : ℝ) : Prop :=
  Digit d ∧ 0 < x ∧ ∃ k : ℤ,
    (k : ℝ) + logb 10 d ≤ logb 10 x ∧ logb 10 x < (k : ℝ) + logb 10 (d+1 : ℕ)

def CanPrescribe (p σ : ℝ) : Prop :=
  ∀ f g : ℕ → ℕ, (∀ i, Digit (f i)) → (∀ i, Digit (g i)) →
    ∃ x : ℕ → ℝ, StrictMono x ∧ ∀ i, Leads (f i) (x i) ∧ Leads (g i) ((x i / σ) ^ p)

noncomputable def frequency (x : ℕ → ℝ) (n d : ℕ) : ℝ := by
  classical
  exact (((Finset.range n).filter (fun i => Leads d (x i))).card : ℝ) / n

theorem main :
    (∀ m : ℕ, 0 < m → (CanPrescribe (m : ℝ) 1 ↔ 16 ≤ m)) ∧
    (∀ p σ : ℝ, 22 ≤ p → 0 < σ → CanPrescribe p σ) ∧
    (∀ p σ : ℝ, CanPrescribe p σ →
      ∀ (n : ℕ), 0 < n → ∀ f : ℕ → ℕ, (∀ i, Digit (f i)) →
        ∃ x : ℕ → ℝ, StrictMono x ∧ (∀ i, Leads (f i) (x i)) ∧
          ∀ d : ℕ, Digit d →
            |frequency (fun i => (x i / σ)^p) n d - logb 10 (1 + 1 / (d : ℝ))| <
              1 / (n : ℝ)) := by
  sorry

end

end OMA.S_mo_141822
