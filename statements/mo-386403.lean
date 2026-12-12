import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-!
# Testing and constructing vertex-transitive simplicial polytopes

Source https://mathoverflow.net/questions/386403

The three specific questions are how to accelerate the simpliciality
test, how to narrow the search for groups, and whether irreducible
nonregular examples exist. We give a general test, a restriction at
dimension plus two vertices, and an infinite series of examples with
an exact criterion for irreducibility of transitive subgroups.

We work in the space S of linear scores on the finite vertex set. For
a polytope centered at the vertex centroid, these are exactly the vectors
of values of linear functionals at the vertices. Conversely take as
vertices in the dual of S the evaluations x ↦ x i. The dot product
inherited by S and its dual makes all coordinate permutations preserving
S act by Euclidean isometries. The dimension is dim S when all scores
have sum zero. A proper face is specified by the indices maximizing a
nonconstant score. Its vertices form a simplex exactly when no nonzero
affine relation is supported there. The group acts irreducibly on S
exactly when it does on its dual.

For m ≥ 3 the example has two blocks of m vertices. It is the free sum
of two regular (m−1)-simplices in orthogonal subspaces. It also admits
integral coordinates by scaling the projections of the standard unit
vectors by m. The question's comments mention other nonregular examples.
For related background on these free sums see the theorem on two
orthogonal regular simplices in "Equipartite polytopes and graphs".
-/

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι]
abbrev Scores (ι : Type) := Submodule ℝ (ι → ℝ)

def Centered (S : Scores ι) : Prop := ∀ x ∈ S, ∑ i, x i = 0

def Invariant (G : Subgroup (Perm ι)) (S : Scores ι) : Prop :=
  ∀ g ∈ G, ∀ x ∈ S, x ∘ g ∈ S

def Trans (G : Subgroup (Perm ι)) : Prop :=
  ∀ i j, ∃ g ∈ G, g i = j

def Irred (G : Subgroup (Perm ι)) (S : Scores ι) : Prop :=
  ∀ W : Scores ι, W ≤ S → Invariant G W → W ≠ ⊥ → W = S

/-- Strictly positive gaps off the maximizer set, which is proper. -/
def Face (S : Scores ι) (A : Set ι) : Prop :=
  A.Nonempty ∧ A ≠ Set.univ ∧ ∃ x ∈ S, ∃ t : ℝ,
    (∀ i ∈ A, x i = t) ∧ ∀ i ∉ A, x i < t

def Relation (S : Scores ι) (r : ι → ℝ) : Prop :=
  ∑ i, r i = 0 ∧ ∀ x ∈ S, ∑ i, r i * x i = 0

def Simplex (S : Scores ι) (A : Set ι) : Prop :=
  ∀ r, Relation S r → (∀ i ∉ A, r i = 0) → r = 0

def Simplicial (S : Scores ι) : Prop :=
  ∀ A, Face S A → Simplex S A

/-- The dimension-plus-two case has a one-dimensional space of affine
relations among the vertices. -/
def OneRelation (S : Scores ι) : Prop :=
  ∃ r, Relation S r ∧ r ≠ 0 ∧ ∀ z, Relation S z → ∃ t : ℝ, z = t • r

def PreservesBlocks (G : Subgroup (Perm ι)) (b : ι → Bool) : Prop :=
  ∀ g ∈ G, ∀ i j, b (g i) = b (g j) ↔ b i = b j

abbrev Label (m : ℕ) := Bool × Fin m

def free (m : ℕ) : Scores (Label m) where
  carrier := {x | ∀ b, ∑ i, x (b,i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy b
    simp [Finset.sum_add_distrib,hx b,hy b]
  smul_mem' := by
    intro r x hx b
    simp [← Finset.mul_sum,hx b]

/-- Transitivity on each of the two types of unordered vertex pairs. -/
def TwoOrbits {m : ℕ} (G : Subgroup (Perm (Label m))) : Prop :=
  ∀ i j k l : Label m, i ≠ j → k ≠ l → (i.1 = j.1 ↔ k.1 = l.1) →
    ∃ g ∈ G, (g i = k ∧ g j = l) ∨ (g i = l ∧ g j = k)

/-- Even combinatorial automorphisms cannot act transitively on edges. -/
def InequivalentEdges (S : Scores ι) : Prop :=
  ∃ i j k l : ι, i ≠ j ∧ k ≠ l ∧ Face S {i,j} ∧ Face S {k,l} ∧
    ∀ g : Perm ι, (∀ A, Face S A ↔ Face S (g ⁻¹' A)) →
      (g i = k ∧ g j = l) ∨ (g i = l ∧ g j = k) → False

theorem main :
    (∀ (ι : Type) [Fintype ι] (S : Scores ι) (G : Subgroup (Perm ι)),
      Invariant G S → Trans G → ∀ b : ι,
        Simplicial S ↔ ∀ A, Face S A → b ∈ A →
          ∀ r, Relation S r → (∀ i ∉ A, r i = 0) → r b = 0) ∧
    (∀ (ι : Type) [Fintype ι] (S : Scores ι) (G : Subgroup (Perm ι)),
      Invariant G S → Trans G → OneRelation S →
        Simplicial S ∧ ∃ b : ι → Bool, PreservesBlocks G b ∧
          (Finset.univ.filter fun i => b i = true).card =
            (Finset.univ.filter fun i => b i = false).card) ∧
    (∀ m : ℕ, 3 ≤ m → ∀ G : Subgroup (Perm (Label m)),
      Trans G → PreservesBlocks G Prod.fst →
        Invariant G (free m) ∧ (Irred G (free m) ↔ TwoOrbits G)) ∧
    (∀ m : ℕ, 3 ≤ m →
      Centered (free m) ∧ (∀ i, Face (free m) {i}) ∧
      OneRelation (free m) ∧ Simplicial (free m) ∧ InequivalentEdges (free m) ∧
      ∃ G : Subgroup (Perm (Label m)),
        Trans G ∧ Invariant G (free m) ∧ Irred G (free m)) := by
  sorry

end
end OMA.S_mo_386403
