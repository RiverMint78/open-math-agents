import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Characterizing the direct integral by two coefficients

Source: https://math.stackexchange.com/questions/2378141 (Saal Hardali, CC BY-SA 3.0)
Credit: @RiverMint78

The question asks for properties that specify the Hilbert space direct
integral uniquely. Fix a generating family of square-integrable sections.
One can always take all measurable square-integrable sections. Alternatively
one can take a family whose span is dense for the integrated square norm.
The direct integral is the separated Hilbert completion of that span.
This formulation admits arbitrary base measures, varying complex Hilbert
fibres, and arbitrary index sets. Integrability of the pairings on the
span is the only analytic input needed from the measurable structure.

A realization marks the images of the generating sections. We ask for an
intrinsic test on those vectors. Totality, individual energy lower bounds
and pair energy upper bounds for the two coefficients 1 and -1+i suffice.
No linear relations on the marked vectors are assumed. The test is sharp
in the number of coefficients in this family of tests. One fixed coefficient
cannot suffice, even for two sections on a one-point space.

The conclusion also identifies the equality and linear relations among
the marked sections modulo null sets. Taking all square-integrable
measurable sections makes this exactly the usual identification of
sections representing the same vector. A group acting by fibre unitaries
and preserving the chosen family then induces a unique unitary action.
In particular, for measurable families of unitary representations one
can again take all square-integrable sections. No topology on the group
is needed or asserted.
-/

namespace OMA.S_mse_2378141

noncomputable section
open MeasureTheory

variable {X I : Type} [MeasurableSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def energy (μ : Measure X) (f : ∀ x, E x) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂μ

def Admissible (μ : Measure X) (e : I → ∀ x, E x) : Prop :=
  ∀ f ∈ Submodule.span ℂ (Set.range e), ∀ g ∈ Submodule.span ℂ (Set.range e),
    Integrable (fun x => inner ℂ (f x) (g x)) μ

def Total (v : I → K) : Prop := Dense (Submodule.span ℂ (Set.range v) : Set K)

def Realizes (μ : Measure X) (e : I → ∀ x, E x) (v : I → K) : Prop :=
  Total v ∧ ∀ i j, inner ℂ (v i) (v j) = ∫ x, inner ℂ (e i x) (e j x) ∂μ

def Checks (μ : Measure X) (e : I → ∀ x, E x) (v : I → K) (z : ℂ) : Prop :=
  Total v ∧ (∀ i, energy μ (e i) ≤ ‖v i‖^2) ∧
    ∀ i j, ‖v i + z • v j‖^2 ≤ energy μ (e i + z • e j)

theorem main :
    (∀ (X I : Type) [MeasurableSpace X] (μ : Measure X) (E : X → Type)
      [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
      [∀ x, CompleteSpace (E x)] (e : I → ∀ x, E x), Admissible μ e →
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (u : I → H), Realizes μ e u) ∧
      (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
          [CompleteSpace K] (v : I → K),
        (Realizes μ e v ↔ Checks μ e v 1 ∧ Checks μ e v (-1 + Complex.I)) ∧
        (Realizes μ e v →
          (∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
            [CompleteSpace L] (w : I → L), Realizes μ e w →
            ∃! U : K ≃ₗᵢ[ℂ] L, ∀ i, U (v i) = w i) ∧
          (∀ i j k (z w : ℂ),
            v i + z • v j = w • v k ↔ ∀ᵐ x ∂μ, e i x + z • e j x = w • e k x) ∧
          (∀ (G : Type) [Group G] [MulAction G I] (T : G → ∀ x, E x ≃ₗᵢ[ℂ] E x),
            (∀ g i x, T g x (e i x) = e (g • i) x) →
            ∃! U : G → K ≃ₗᵢ[ℂ] K,
              (∀ g i, U g (v i) = v (g • i)) ∧ (∀ y, U 1 y = y) ∧
              ∀ g h y, U (g*h) y = U g (U h y))))) ∧
    (∀ z : ℂ, ∃ (μ : Measure Unit) (H : Type) (_ : NormedAddCommGroup H)
        (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (e : Bool → Unit → H) (v : Bool → ℂ),
      Admissible μ e ∧ Checks μ e v z ∧ ¬ Realizes μ e v) := by
  sorry

end

end OMA.S_mse_2378141
