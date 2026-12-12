import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Computing a decomposable operator field from localized quadratic measurements

Source: https://mathoverflow.net/questions/11865
Question by Łukasz Grabowski (CC BY-SA).
Credit: @RiverMint78

Use the usual countable fundamental family of sections of a measurable
Hilbert field. Normalize its members individually and include all finite
Gaussian-rational combinations, so its values are dense in each fibre
and it is closed under the four combinations used in polarization.

The direct integral K is presented on generators v(A,i), the section eᵢ
cut down to a measurable set A of finite measure. Their pairings are the
integrated fibre pairings. A field represents T if its matrix coefficients
give those of T between all these generators. This tests the entire
operator by totality. We work with bounded representatives, as any
essential bound can be enforced by zeroing an exceptional set.

The scalar input for the reconstruction uses only the diagonal matrix
entries on the cuts. Take arbitrary scalar densities qᵢ of these data,
then on a common regular set recover the unique operator whose quadratic
values are qᵢ. Off that set use zero. The regular set is defined entirely
from the scalar densities and the given sections. No decomposition of T
is used as an input to this formula.

Over an arbitrary measure, equality of representatives is guaranteed
almost everywhere on every finite-measure window. This is global almost
everywhere equality for σ-finite measures. We include a stability bound
in terms of errors in the localized scalar observations.
-/

namespace OMA.S_mo_11865

noncomputable section

open MeasureTheory Set
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Window (μ : Measure X) (A : Set X) : Prop := MeasurableSet A ∧ μ A < ⊤

def Direct (μ : Measure X) (e : ℕ → ∀ x, E x) (v : Set X → ℕ → K) : Prop :=
  (∀ x, Dense (Set.range fun i => e i x)) ∧
  (∀ i j, ∀ z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
    ∃ k, ∀ x, e k x = e i x + z • e j x) ∧
  (∀ i j, Measurable (fun x => inner ℂ (e i x) (e j x))) ∧
  (∀ i, ∃ C : ℝ, ∀ x, ‖e i x‖ ≤ C) ∧
  Dense (Submodule.span ℂ {w | ∃ A, Window μ A ∧ ∃ i, v A i = w} : Set K) ∧
  (∀ A, Window μ A → ∀ B, Window μ B → ∀ i j,
    inner ℂ (v A i) (v B j) = ∫ x in A ∩ B, inner ℂ (e i x) (e j x) ∂μ)

def Represents (μ : Measure X) (e : ℕ → ∀ x, E x) (v : Set X → ℕ → K)
    (T : K →L[ℂ] K) (F : ∀ x, E x →L[ℂ] E x) : Prop :=
  (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) ∧
  (∀ i j, Measurable (fun x => inner ℂ (F x (e i x)) (e j x))) ∧
  ∀ A, Window μ A → ∀ B, Window μ B → ∀ i j,
    IntegrableOn (fun x => inner ℂ (F x (e i x)) (e j x)) (A ∩ B) μ ∧
    inner ℂ (T (v A i)) (v B j) = ∫ x in A ∩ B, inner ℂ (F x (e i x)) (e j x) ∂μ

def Densities (μ : Measure X) (v : Set X → ℕ → K) (T : K →L[ℂ] K)
    (q : ℕ → X → ℂ) : Prop :=
  ∀ i, Measurable (q i) ∧ ∀ A, Window μ A →
    IntegrableOn (q i) A μ ∧ ∫ x in A, q i x ∂μ = inner ℂ (T (v A i)) (v A i)

def Fits (e : ℕ → ∀ x, E x) (q : ℕ → X → ℂ) (x : X) (L : E x →L[ℂ] E x) : Prop :=
  ∀ i, inner ℂ (L (e i x)) (e i x) = q i x

def Regular (μ : Measure X) (e : ℕ → ∀ x, E x) (q : ℕ → X → ℂ) (S : Set X) : Prop :=
  MeasurableSet S ∧ (∀ A, Window μ A → ∀ᵐ x ∂μ.restrict A, x ∈ S) ∧
    ∃ C : ℝ, ∀ x ∈ S, ∃ L : E x →L[ℂ] E x, Fits e q x L ∧ ‖L‖ ≤ C

open scoped Classical in
def rebuild (e : ℕ → ∀ x, E x) (q : ℕ → X → ℂ) (S : Set X)
    (x : X) : E x →L[ℂ] E x :=
  if h : ∃ L : E x →L[ℂ] E x, x ∈ S ∧ Fits e q x L then h.choose else 0

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (E : X → Type)
      [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
      [∀ x, CompleteSpace (E x)] (K : Type) [NormedAddCommGroup K]
      [InnerProductSpace ℂ K] [CompleteSpace K] (e : ℕ → ∀ x, E x) (v : Set X → ℕ → K),
      Direct μ e v → ∀ T : K →L[ℂ] K, (∃ F, Represents μ e v T F) →
      (∃ q, Densities μ v T q) ∧
      (∀ q, Densities μ v T q →
        (∃ S, Regular μ e q S) ∧
        ∀ S, Regular μ e q S →
          Represents μ e v T (rebuild e q S) ∧
          ∀ x ∈ S, ∀ L, Fits e q x L ↔ L = rebuild e q S x) ∧
      ∀ (U : K →L[ℂ] K) (F G : ∀ x, E x →L[ℂ] E x),
        Represents μ e v T F → Represents μ e v U G →
        ∀ δ : ℝ, 0 ≤ δ →
          (∀ A, Window μ A → ∀ i,
            ‖inner ℂ (T (v A i)) (v A i) - inner ℂ (U (v A i)) (v A i)‖ ≤
              δ * ‖v A i‖ ^ 2) →
          ∀ B, Window μ B → ∀ᵐ x ∂μ.restrict B, ‖F x - G x‖ ≤ 2 * δ := by
  sorry

end

end OMA.S_mo_11865
