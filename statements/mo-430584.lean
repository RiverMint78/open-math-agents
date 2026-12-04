import Mathlib

/-!
# Ergodicity of a two-block diagonal element on the space of lattices

Source: https://mathoverflow.net/questions/430584

The indexing type Fin m ⊕ Fin n labels the two blocks. The quotient carries a
left-invariant Borel probability measure. We allow any closed subgroup whose
quotient carries such a measure, including the integer special linear group
in the question. The claim is ergodicity of each time-t map with t ≠ 0.
-/

open Matrix MeasureTheory

namespace OMA.S_mo_430584

abbrev SL (m n : ℕ) := SpecialLinearGroup (Fin m ⊕ Fin n) ℝ

noncomputable def flowEntry (m n : ℕ) (t : ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => Real.exp (t / m)) (fun _ => Real.exp (-t / n))

noncomputable def flowMatrix (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    SL m n :=
  ⟨diagonal (flowEntry m n t), by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (diagonal (flowEntry m n t)).det = 1
    rw [det_diagonal, Fintype.prod_sum_type]
    simp only [flowEntry, Sum.elim_inl, Sum.elim_inr, Fin.prod_const, ← Real.exp_nat_mul,
      ← Real.exp_add]
    have hl : (m : ℝ) * (t / m) = t := by field_simp
    have hr : (n : ℝ) * (-t / n) = -t := by field_simp
    rw [hl, hr, add_neg_cancel, Real.exp_zero]⟩

theorem main : ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (Γ : Subgroup (SL m n)),
    IsClosed (Γ : Set (SL m n)) →
    ∀ [MeasurableSpace (SL m n ⧸ Γ)] [BorelSpace (SL m n ⧸ Γ)]
      (μ : Measure (SL m n ⧸ Γ)) [IsProbabilityMeasure μ]
      [SMulInvariantMeasure (SL m n) (SL m n ⧸ Γ) μ],
      ∀ t : ℝ, t ≠ 0 → Ergodic (fun x : SL m n ⧸ Γ => flowMatrix m n hm hn t • x) μ := by
  sorry

end OMA.S_mo_430584
