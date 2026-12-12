import Mathlib

/-!
# Normalized tube volumes and Hausdorff measure

Source: https://mathoverflow.net/questions/445592
Cross-post: https://math.stackexchange.com/questions/4686471
Credit: @RiverMint78

The general question asks what relation holds for compact plane sets of
Hausdorff dimension strictly between 1 and 2. In particular the cross-post
asks about absolute continuity. We give a negative answer in a form that
keeps the entire Hausdorff measure fixed. Starting with any such K and any
point p of K, adjoining countably many points suffices to force even the
full weak limit of normalized tube volumes to be the point mass at p.
No assertion about the special subclass of Julia sets is intended.
-/

namespace OMA.S_mo_445592

open Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def atom (p : Plane) : ProbabilityMeasure Plane :=
  ⟨Measure.dirac p, inferInstance⟩

/-- Normalized Lebesgue measure on the closed r-neighborhood. The fallback
is immaterial for nonempty compact sets and positive radii. -/
noncomputable def tube (K : Set Plane) (r : ℝ) : ProbabilityMeasure Plane :=
  if h : volume (cthickening r K) ≠ 0 ∧ volume (cthickening r K) ≠ ∞ then
    ⟨ProbabilityTheory.cond volume (cthickening r K),
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.1 h.2⟩
  else atom 0

theorem main :
    ∀ K : Set Plane, IsCompact K → ∀ d : ℝ≥0, dimH K = d → 1 < d → d < 2 →
    ∀ p ∈ K,
    ∃ F : Set Plane, K ⊆ F ∧ IsCompact F ∧ (F \ K).Countable ∧ dimH F = d ∧
      (Measure.hausdorffMeasure d).restrict F = (Measure.hausdorffMeasure d).restrict K ∧
      ¬ (Measure.dirac p ≪ (Measure.hausdorffMeasure d).restrict F) ∧
      Tendsto (tube F) (𝓝[>] 0) (𝓝 (atom p)) := by
  sorry

end OMA.S_mo_445592
