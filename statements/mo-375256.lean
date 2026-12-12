import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Sharp two-weight inequality for the generalized Hardy operator

Source: https://mathoverflow.net/questions/375256
Question by user4164 (CC BY-SA 4.0).
Credit: @RiverMint78

The question asks for an inequality between two Lorentz Gamma spaces.
We give a necessary and sufficient test for every constant in the
weighted Γ¹(w) to Γ¹(v) inequality on (0,L), including L = ∞.

All data are nonnegative. The kernel k can be any measurable function,
in particular the decreasing rearrangement k* in the question. We use
the standard positive cone formulation of Hardy inequalities.

The integral of the decreasing rearrangement of h up to t equals
the layer-cake integral of min(t, measure{h > u}), denoted by topMass.
Thus gamma integrates the maximal average h** against the given weight.
The functions input and output use only lengths, weights and k. They
are the exact norms for the test h = 1_(0,r) and its image.
-/

namespace OMA.S_mo_375256

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

def cut (r : ℝ≥0∞) : Set ℝ := {x | 0 < x ∧ ENNReal.ofReal x < r}

def μ (L : ℝ≥0∞) := volume.restrict (cut L)

def mass (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  μ L {x | ENNReal.ofReal u < h x}

def topMass (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0:ℝ), min (ENNReal.ofReal t) (mass L h u)

def gamma (L : ℝ≥0∞) (w h : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, w t / ENNReal.ofReal t * topMass L h t ∂μ L

def hardy (L : ℝ≥0∞) (k h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, h y * (∫⁻ s in Ioo y t, k s ∂μ L) ∂μ L

def input (L : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, w t / ENNReal.ofReal t * min (ENNReal.ofReal t) r ∂μ L

def output (L : ℝ≥0∞) (v k : ℝ → ℝ≥0∞) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, v t / ENNReal.ofReal t *
    (∫⁻ s, k s * min (ENNReal.ofReal s) r *
      min (ENNReal.ofReal t) (μ L (Ioi s)) ∂μ L) ∂μ L

theorem main :
    ∀ (L : ℝ≥0∞) (w v k : ℝ → ℝ≥0∞), Measurable w → Measurable v → Measurable k →
      ∀ C : ℝ≥0∞,
        (∀ h : ℝ → ℝ≥0∞, Measurable h → gamma L v (hardy L k h) ≤ C * gamma L w h) ↔
          ∀ r : ℝ≥0∞, r ≤ L → output L v k r ≤ C * input L w r := by
  sorry

end

end OMA.S_mo_375256
