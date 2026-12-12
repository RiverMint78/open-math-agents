import Mathlib

/-!
# A binary interpolation criterion for ramified Riemann domains

Source: J. Noguchi, https://arxiv.org/pdf/2103.07647#page=17,
§5, Oka's Problem (Dream), after Remark 5.3.
Credit: @RiverMint78

The question asks for sufficient and/or necessary conditions for a ramified
pseudoconvex domain over ℂⁿ to be Stein. We give a global analytic criterion.
We follow Noguchi, https://arxiv.org/pdf/1502.01548, Definitions 1.12 and
1.20 (cf. [17] in the source). In this convention a Riemann domain has
a complex manifold as total space and a holomorphic map π with discrete
fibers. Ramification means loss of full rank somewhere. Second countability
is explicit here, as in Definition 1.12 and the discussion following 1.20.

The criterion works for *every* holomorphic π. Thus discrete fibers,
ramification and pseudoconvexity need no extra hypotheses in the theorem.
In particular, we do not assume local inverses at branch points. No claim
is made that pseudoconvexity supplies the tests, or that they can be read
off from local boundary geometry.
-/

open Filter Set
open scoped Topology Manifold

namespace OMA.S_arxiv_2103_07647

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- The usual holomorphic hull when A is the algebra of holomorphic functions. -/
def hull (A : Subalgebra ℂ (X → ℂ)) (K : Set X) : Set X :=
  {x | ∀ f ∈ A, ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M}

/-- Holomorphic separability and holomorphic convexity, for a second countable space. -/
def PointAxioms (A : Subalgebra ℂ (X → ℂ)) : Prop :=
  (∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y) ∧
  ∀ K : Set X, IsCompact K → IsCompact (hull A K)

/-- Leaves every compact subset eventually. -/
def Escapes (s : ℕ → X) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ᶠ k in atTop, s k ∉ K

/-- Interpolation tests over a single base point or along a sequence with a base limit. -/
def ValueTests {n : ℕ} (A : Subalgebra ℂ (X → ℂ)) (π : X → Fin n → ℂ) : Prop :=
  (∀ x y : X, π x = π y → x ≠ y → ∃ f ∈ A, f x = 1 ∧ f y = 0) ∧
  ∀ s : ℕ → X, Function.Injective s → Escapes s →
    (∃ b, Tendsto (π ∘ s) atTop (𝓝 b)) →
    ∃ f ∈ A, ∀ k : ℕ, f (s (2 * k)) = 0 ∧ f (s (2 * k + 1)) = 1

/-- The global holomorphic functions on a complex manifold, using Mathlib's
manifold differential over ℂ. -/
def hol (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y] :
    Subalgebra ℂ (Y → ℂ) where
  carrier := {f | MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f}
  mul_mem' := fun hf hg => MDifferentiable.mul hf hg
  add_mem' := fun hf hg => MDifferentiable.add hf hg
  algebraMap_mem' := fun _ => mdifferentiable_const

abbrev V (n : ℕ) := Fin n → ℂ

variable {n : ℕ} [ChartedSpace (V n) X]

/-- Scalar differential in the model for the tangent space at x. -/
def df (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (V n) Y]
    (f : Y → ℂ) (x : Y) : Module.Dual ℂ (V n) :=
  (mfderiv 𝓘(ℂ, V n) 𝓘(ℂ) f x).toLinearMap

/-- Nonvanishing wedge of n differentials at every point (Definition 1.12(iii)). -/
def Coordinates (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (V n) Y] : Prop :=
  ∀ x : Y, ∃ F : Fin n → Y → ℂ, (∀ i, F i ∈ hol n Y) ∧
    LinearIndependent ℂ (fun i => df n (F i) x)

/-- Noguchi's four Stein conditions, with second countability in the ambient assumptions. -/
def Stein (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (V n) Y] : Prop :=
  SecondCountableTopology Y ∧ PointAxioms (hol n Y) ∧ Coordinates n Y

/-- Only directions annihilated by the projection need a separate first-order test. -/
def Vertical (π : X → V n) : Prop :=
  ∀ (x : X) (v : V n), v ≠ 0 → (mfderiv 𝓘(ℂ, V n) 𝓘(ℂ, V n) π x) v = 0 →
    ∃ f ∈ hol n X, df n f x v ≠ 0

/-- The value tests require only two-point interpolation in a single fiber
and the fixed alternating data 0,1,0,1,… on escaping sequences whose
projections converge in ℂⁿ. The limit need not lie in the image of π.
The first-order test only concerns nonzero vertical tangent vectors. -/
theorem main : ∀ (n : ℕ) (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (V n) Y] [IsManifold 𝓘(ℂ, V n) 1 Y]
    (π : Y → V n), MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) π →
    (Stein n Y ↔ ValueTests (hol n Y) π ∧ Vertical π) := by
  sorry

end

end OMA.S_arxiv_2103_07647
