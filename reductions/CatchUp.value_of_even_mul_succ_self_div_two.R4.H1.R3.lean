import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

/-! Reduction of the large-deficit Catch-Up question to a uniform interval theorem
and the remaining lower band. The former drops both parity assumptions. The
threshold 13N/25 + 4h + 7 improves the 9N/17 + 4h + 9 cutoff proposed in #208927. -/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R3

open CatchUp

/-- Uniform upper band for any number of missing cards, without a parity restriction. -/
def H1 : Prop :=
  ∀ (N h d : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (Finset.Icc 1 N \ S).card ≤ h → d ≤ N → 13 * N + 100 * h + 175 ≤ 25 * d →
    valueAux S 0 d false ≠ Outcome.loss

/-- Only smaller deficits in the original two- and three-hole game remain. -/
def H2 : Prop :=
  ∀ (N h d : ℕ) (S : Finset ℕ), 4 ≤ N → Even (N * (N + 1) / 2) →
    (h = 2 ∨ h = 3) → S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ h →
    d ≤ N → Even (S.sum id + d) → 2 * h + 3 ≤ d →
    25 * d < 13 * N + 100 * h + 175 → valueAux S 0 d false ≠ Outcome.loss

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.H1 := by
  intro hi lo N hN hp
  have both : ∀ (h : ℕ), h = 2 ∨ h = 3 →
      ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N →
        (Finset.Icc 1 N \ S).card ≤ h → d ≤ N → Even (S.sum id + d) →
        2 * h + 3 ≤ d → valueAux S 0 d false ≠ Outcome.loss := by
    intro h hh S d hS hholes hd hev hd'
    rcases le_or_gt (13 * N + 100 * h + 175) (25 * d) with hbig | hsmall
    · exact hi N h d S hS hholes hd hbig
    · exact lo N h d S hN hp hh hS hholes hd hev hd' hsmall
  exact ⟨both 2 (.inl rfl), both 3 (.inr rfl)⟩

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R3
