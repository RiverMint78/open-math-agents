import OMAStatements.S_wp_spectral_gap_conjecture

-- Reduction wp-spectral-gap-conjecture.R3
-- Credit: @RiverMint78

/-!
# A countable family of tests for the spectral gap

Coordinate polynomials with rational coefficients separate the points of SU(2).
For a fixed tuple, it suffices to bound the energy below by a positive multiple
of the variance on this countable family. The same constant must work at every
degree. Using the variance avoids imposing a mean-zero constraint on rational
polynomials, whose means need not be known.

H1 transfers such an inequality to all continuous mean-zero functions on a
compact space. H2 asks for the polynomial inequality almost surely. Its null
set and gap are chosen before the polynomial, so no exchange of quantifiers
is required.
-/

namespace OMA.R_wp_spectral_gap_conjecture_R3

open MeasureTheory OMA.S_wp_spectral_gap_conjecture
open scoped Matrix

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩

-- Compactness lemmas by @perturbedmuffin in #140253.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/wp-spectral-gap-conjecture.R1.lean#L23-L37 (via LTS Wiki)
private theorem abs_entry_le_one {A : (Matrix (Fin 2) (Fin 2) ℂ)} (hA : A ∈ SU2) (i j : Fin 2) :
    ‖A i j‖ ≤ 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  have h := congrArg (fun B : (Matrix (Fin 2) (Fin 2) ℂ) => B i i) hu
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two] at h
  have h' : Complex.normSq (A i 0) + Complex.normSq (A i 1) = 1 := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, starRingEnd_apply] using h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  fin_cases j
  · change ‖A i 0‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 1‖, norm_nonneg (A i 0)]
  · change ‖A i 1‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 0‖, norm_nonneg (A i 1)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/wp-spectral-gap-conjecture.R1.lean#L39-L46 (via LTS Wiki)
private theorem compact_su2 : IsCompact (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hc : IsClosed (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    change IsClosed ((Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
      (fun A : (Matrix (Fin 2) (Fin 2) ℂ) => A.det) ⁻¹' {1})
    exact isClosed_unitary.inter (isClosed_singleton.preimage (by fun_prop))
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hc
  intro A hA i j
  simpa [Metric.mem_closedBall, dist_zero_right] using abs_entry_le_one hA i j

/-- Each coordinate belongs to the polynomial range, so the range separates points. -/
private lemma separates {ι X : Type} [TopologicalSpace X] (z : ι → C(X, ℝ))
    (hz : ∀ x y : X, (∀ i : ι, z i x = z i y) → x = y) :
    (MvPolynomial.aeval (R := ℚ) z).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hz x y) hxy)
  refine ⟨_, ⟨z i, ?_, rfl⟩, hi⟩
  exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X z i⟩

/-- Transfer from a point-separating rational algebra for any finite family of maps. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (n : ℕ) (T : Fin n → C(X, X)) (A : Subalgebra ℚ C(X, ℝ)), A.SeparatesPoints →
      ∀ δ : ℝ, (∀ f : C(X, ℝ), f ∈ A →
        δ * ((∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) ≤
          ∑ j, ∫ x, (f (T j x) - f x) ^ 2 ∂μ) →
        ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = 0 →
          δ * (∫ x, (f x) ^ 2 ∂μ) ≤ ∑ j, ∫ x, (f (T j x) - f x) ^ 2 ∂μ

/-- One gap for all rational polynomials in the eight real matrix coordinates. -/
def H2 : Prop :=
  let z : Fin 2 × Fin 2 × Bool → C(SU2, ℝ) := fun i =>
    if i.2.2 then
      ⟨fun x => ((x : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2.1).im,
       Complex.continuous_im.comp (continuous_subtype_val.matrix_elem i.1 i.2.1)⟩
    else
      ⟨fun x => ((x : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2.1).re,
       Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i.1 i.2.1)⟩
  ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => μ)),
      ∃ δ : ℝ, 0 < δ ∧ ∀ P : MvPolynomial (Fin 2 × Fin 2 × Bool) ℚ,
        let f := MvPolynomial.aeval z P
        δ * ((∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) ≤
          ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ

theorem main : H1 → H2 → type_of% @OMA.S_wp_spectral_gap_conjecture.main := by
  intro htransfer hpoly
  let _ : CompactSpace SU2 := isCompact_iff_compactSpace.mp compact_su2
  let z : Fin 2 × Fin 2 × Bool → C(SU2, ℝ) := fun i =>
    if i.2.2 then
      ⟨fun x => ((x : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2.1).im,
       Complex.continuous_im.comp (continuous_subtype_val.matrix_elem i.1 i.2.1)⟩
    else
      ⟨fun x => ((x : Matrix (Fin 2) (Fin 2) ℂ) i.1 i.2.1).re,
       Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i.1 i.2.1)⟩
  have hsep : (MvPolynomial.aeval (R := ℚ) z).range.SeparatesPoints := by
    apply separates z
    intro x y h
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact Complex.ext (h (i, j, false)) (h (i, j, true))
  obtain ⟨μ, hHaar, hprob, hall⟩ := hpoly
  refine ⟨μ, hHaar, hprob, ?_⟩
  intro n hn
  filter_upwards [hall n hn] with U hU
  obtain ⟨δ, hδ, hp⟩ := hU
  let T : Fin n → C(SU2, SU2) := fun j => ⟨fun x => U j * x, by fun_prop⟩
  refine ⟨δ, hδ, htransfer SU2 μ hprob n T _ hsep δ ?_⟩
  rintro f ⟨P, rfl⟩
  exact hp P

end

end OMA.R_wp_spectral_gap_conjecture_R3
