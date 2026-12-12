import Mathlib

/-!
# Convex non-tiles with arbitrarily thick straight crossings

Source [MathOverflow 500913](https://mathoverflow.net/questions/500913).

We use the question's test by **lines** joining the two sides, counting
only crossings of positive length. A different test, counting stacked
walls, appears in Friedman and Nandakumar (arXiv:1605.09203).

We specify a convex hexagon by a closed counterclockwise edge walk,
the six supporting half-planes and strictly positive turns below π.
A motion takes world coordinates to tile coordinates. In polar form
it may translate, rotate and reflect. A tiling need only cover the
whole plane with disjoint interiors. We do not assume face-to-face
matching, local finiteness, angle sums or restrictions on orientations.

The wall is the closed region |y| ≤ h(x − |y|) for a continuous h
bounded above and bounded away from zero. A homeomorphism carries it
to a horizontal strip. Thus the wall is simply connected and has two
simply connected complementary regions a positive distance apart.
Any segment joining those regions includes the part of a straight
line (b + m y,y) in the open core |y| < H. We exhibit a nondegenerate
closed interval of this line in the interior of each of n distinct
units. A matching upper bound counts even positive-length contacts
along tile edges. Thus the constructed wall has minimum crossing
count exactly n. For the same polygon, the maximal thickness over
all walls is finite and at least n.
-/

namespace OMA.S_mo_500913

noncomputable section
open Real

abbrev Point := ℝ × ℝ
abbrev Index := Bool × ℤ

def leftOf (p q z : Point) : Prop :=
  (q.1 - p.1) * (z.2 - p.2) ≥ (q.2 - p.2) * (z.1 - p.1)

def Hexagon (P : Set Point) (v : ℕ → Point) (t : ℕ → ℝ) : Prop :=
  (interior P).Nonempty ∧ v 6 = v 0 ∧ t 0 = 0 ∧ t 6 = 2 * π ∧
  (∀ i : Fin 6, v i ∈ P ∧
    (0 < t (i.val+1) - t i.val ∧ t (i.val+1) - t i.val < π) ∧
    ∃ a : ℝ, 0 < a ∧
      v (i.val+1) = ((v i).1 + a * cos (t i), (v i).2 + a * sin (t i))) ∧
  ∀ z, z ∈ P ↔ ∀ i : Fin 6, leftOf (v i) (v (i.val+1)) z

def ray (z : Point) (a r : ℝ) : Point :=
  (z.1+r*cos a,z.2+r*sin a)

/-- A rigid motion in polar coordinates, including orientation reversal. -/
def Motion (f : Point ≃ₜ Point) : Prop :=
  ∃ (a : ℝ) (flip : Bool), ∀ z t r,
    f (ray z t r) = ray (f z) (if flip then a - t else a + t) r

def FullTiling (P : Set Point) : Prop :=
  ∃ (ι : Type) (_ : Nonempty ι) (f : ι → Point ≃ₜ Point),
    (∀ i, Motion (f i)) ∧
    (∀ z, ∃ i, f i z ∈ P) ∧
    (∀ i j, i ≠ j → Disjoint (interior ((f i) ⁻¹' P)) (interior ((f j) ⁻¹' P)))

/-- Integer translates of the tile and its reflection in the horizontal axis. -/
def piece (P : Set Point) (k : Index) : Set Point :=
  {z | (z.1 - k.2, if k.1 then -z.2 else z.2) ∈ P}

/-- The wall is carried to a horizontal strip by a homeomorphism.
Every transverse line meets at least n units in positive-length intervals
in their interiors and in the core of the wall. -/
def StraightWall (P : Set Point) (n : ℕ) : Prop :=
  ∃ (h : ℝ → ℝ) (H B : ℝ) (f : Point ≃ₜ Point),
    Continuous h ∧ 0 < H ∧ (∀ x, H ≤ h x ∧ h x ≤ B) ∧
    (∀ z : Point, (∃ k, z ∈ piece P k) ↔ |z.2| ≤ h (z.1 - |z.2|)) ∧
    (∀ z : Point, (∃ k, z ∈ piece P k) ↔ |(f z).2| ≤ 1) ∧
    (∀ k l, k ≠ l → Disjoint (interior (piece P k)) (interior (piece P l))) ∧
    ∀ m b : ℝ, ∃ a : Fin n → Index, Function.Injective a ∧
      ∀ i, ∃ l u : ℝ, l < u ∧ ∀ y ∈ Set.Icc l u,
        |y| < H ∧ (b + m * y,y) ∈ interior (piece P (a i))

/-- An affine line meeting the two sides which meets at most n
units in nondegenerate intervals. Boundary intervals also count
for this upper bound. -/
def Sharp (P : Set Point) (n : ℕ) : Prop :=
  ∃ (m b : ℝ) (A : Finset Index), A.card = n ∧
    ∀ i, (∃ l u : ℝ, l < u ∧ ∀ y ∈ Set.Icc l u, (b+m*y,y) ∈ piece P i) → i ∈ A

/-- Every partition of the uncovered points has a joining segment with a bounded count.
The upper bound is uniform over all placements of the polygon, counting
even tiles touched just at one point of this segment. -/
def Limited (P : Set Point) : Prop :=
  ∃ M : ℕ, ∀ {ι : Type} (f : ι → Point ≃ₜ Point),
    (∀ i, Motion (f i)) →
    (∀ i j, i ≠ j → Disjoint (interior ((f i) ⁻¹' P)) (interior ((f j) ⁻¹' P))) →
    ∀ A B : Set Point, A.Nonempty → B.Nonempty → Disjoint A B →
    (⋃ i, (f i) ⁻¹' P)ᶜ = A ∪ B →
      ∃ a ∈ A, ∃ b ∈ B, ∃ S : Finset ι, S.card ≤ M ∧
        ∀ i, (∃ z ∈ segment ℝ a b, f i z ∈ P) → i ∈ S

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ (P : Set Point) (v : ℕ → Point) (t : ℕ → ℝ),
      Hexagon P v t ∧ Convex ℝ P ∧ IsCompact P ∧
        ¬ FullTiling P ∧ Limited P ∧ StraightWall P n ∧ Sharp P n := by
  sorry

end
end OMA.S_mo_500913
