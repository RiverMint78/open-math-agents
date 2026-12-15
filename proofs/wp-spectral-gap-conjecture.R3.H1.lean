import OMAReductions.R_wp_spectral_gap_conjecture_R3

-- Credit: @RiverMint78

/-!
# Extending the variance bound from a rational test algebra

The closure of a rational algebra contains every real constant by density of ℚ.
It is therefore a closed real algebra, so Stone-Weierstrass applies. The variance
and all finitely many energy terms are continuous for the uniform topology.
Working with the variance until the last step means the approximants can have
arbitrary means.
-/

open MeasureTheory

namespace RationalGapTests

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- Rational coefficients suffice even for an arbitrary compact space. -/
lemma dense (A : Subalgebra ℚ C(X, ℝ)) (hA : A.SeparatesPoints) (f : C(X, ℝ)) :
    f ∈ closure (A : Set C(X, ℝ)) := by
  have allConst (r : ℝ) : algebraMap ℝ C(X, ℝ) r ∈ A.topologicalClosure := by
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · have hc : Continuous (fun t : ℝ => algebraMap ℝ C(X, ℝ) t) :=
        ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
      exact A.isClosed_topologicalClosure.preimage hc
    · intro q
      exact A.le_topologicalClosure (A.algebraMap_mem q)
  let B : Subalgebra ℝ C(X, ℝ) :=
    { toSubsemiring := A.topologicalClosure.toSubsemiring
      algebraMap_mem' := allConst }
  have hB : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨_, ⟨g, hg, rfl⟩, hne⟩ := hA hxy
    exact ⟨_, ⟨g, A.le_topologicalClosure hg, rfl⟩, hne⟩
  have hf : f ∈ closure (B : Set C(X, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hB f
  have hclosed : IsClosed (B : Set C(X, ℝ)) := A.isClosed_topologicalClosure
  rw [hclosed.closure_eq] at hf
  exact hf

variable [MeasurableSpace X] [BorelSpace X]

/-- Use the continuous inclusion in L¹ to integrate a varying test function. -/
lemma continuous_mean (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂μ) := by
  have hc := MeasureTheory.continuous_integral.comp
    (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous
  refine hc.congr fun f => ?_
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) μ f)

/-- Composition, subtraction, squaring and integration are all continuous here. -/
lemma continuous_energy (μ : Measure X) [IsFiniteMeasure μ] (S : C(X, X)) :
    Continuous (fun f : C(X, ℝ) => ∫ x, (f (S x) - f x) ^ 2 ∂μ) := by
  have hc : Continuous (fun f : C(X, ℝ) => f.comp S) := ContinuousMap.continuous_precomp S
  simpa only [Function.comp_def, Pi.pow_apply, Pi.sub_apply, id_eq,
    ContinuousMap.pow_apply, ContinuousMap.sub_apply,
    ContinuousMap.comp_apply] using (continuous_mean μ).comp ((hc.sub continuous_id).pow 2)

end RationalGapTests

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R3.H1 := by
  intro X _ _ _ _ μ hμ n T A hA δ htest f hf
  have hi := RationalGapTests.continuous_mean μ
  have hsq : Continuous (fun g : C(X, ℝ) => ∫ x, (g x) ^ 2 ∂μ) := by
    simpa only [Function.comp_def, Pi.pow_apply, id_eq, ContinuousMap.pow_apply] using
      hi.comp ((continuous_id : Continuous (id : C(X, ℝ) → C(X, ℝ))).pow 2)
  have hleft : Continuous (fun g : C(X, ℝ) =>
      δ * ((∫ x, (g x) ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2)) :=
    continuous_const.mul (hsq.sub (hi.pow 2))
  have hright : Continuous (fun g : C(X, ℝ) =>
      ∑ j, ∫ x, (g (T j x) - g x) ^ 2 ∂μ) :=
    continuous_finsetSum _ fun j _ => RationalGapTests.continuous_energy μ (T j)
  have bound : δ * ((∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) ≤
      ∑ j, ∫ x, (f (T j x) - f x) ^ 2 ∂μ :=
    closure_minimal (s := (A : Set C(X, ℝ))) (fun g hg => htest g hg)
      (isClosed_le hleft hright) (RationalGapTests.dense A hA f)
  simpa [hf] using bound
