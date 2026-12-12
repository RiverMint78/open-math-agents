import Mathlib

/-!
# Recovering a discrete stabilizer from numerical data

Source https://mathoverflow.net/questions/375533

The question asks for the order and elements, given a vector numerically.
We give a consistent procedure. Its integer output is eventually exactly
right, and it returns representatives for all elements to any prescribed
accuracy as input precision increases. The theorem gives no a priori
stopping index at a fixed input precision.

Use an invariant inner product on the representation space and use
operator distance in a faithful orthogonal realization of the compact
Lie group. Such a realization exists by Peter–Weyl. For O(N) one takes
the defining matrices, independently of the action on the tensors.
The orbit map of a smooth representation on a compact matrix Lie group
is Lipschitz. For tensor degree four this follows directly by telescoping
the four factors. We work more generally with an isometric action on
any metric space with a Lipschitz orbit map. Irreducibility is unnecessary.

At stage n the supplied vector has error at most δ = 1/(n+8).
Sample a finite δ²-net. Keep the points moving the supplied vector
by at most 3δ. Find a gap [r,4r] in their distances from the identity,
testing r = 1/8, 1/9, ..., δ in order. Retain a point if no earlier
candidate is within r of it. All operations at one stage are finite.
The input error refers to the vector. Distances on the given samples
and threshold comparisons are exact.
-/

namespace OMA.S_mo_375533

open Filter
noncomputable section

def scale (n : ℕ) : ℝ := ((n : ℝ) + 8)⁻¹

variable {G X : Type*} [Group G] [MetricSpace G] [MetricSpace X] [MulAction G X]
  {m : ℕ}

def candidates (n : ℕ) (s : Fin m → G) (v : X) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => dist (s i • v) v ≤ 3 * scale n

def radii (n : ℕ) (s : Fin m → G) (v : X) : Finset ℝ := by
  classical
  exact insert 0 (((Finset.range (n+1)).image scale).filter fun r =>
    ∀ i ∈ candidates n s v, dist (s i) 1 < r ∨ 4*r < dist (s i) 1)

def gap (n : ℕ) (s : Fin m → G) (v : X) : ℝ :=
  (radii n s v).max' ⟨0, by simp [radii]⟩

def selected (n : ℕ) (s : Fin m → G) (v : X) : Finset (Fin m) := by
  classical
  exact (candidates n s v).filter fun i =>
    ∀ j ∈ candidates n s v, dist (s i) (s j) ≤ gap n s v → i ≤ j

theorem main :
    ∀ (G X A : Type*) [Group G] [MetricSpace G] [CompactSpace G]
      [IsIsometricSMul G G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
      [NormedRing A] [NormedAlgebra ℝ A] (ι : G →* A), Isometry ι →
      ∀ (x : X), DiscreteTopology (MulAction.stabilizer G x) →
      (∃ C, ∀ a b : G, dist (a • x) (b • x) ≤ C * dist a b) →
      ∀ (v : ℕ → X) (m : ℕ → ℕ) (s : ∀ n, Fin (m n) → G),
      (∀ n, dist (v n) x ≤ scale n) →
      (∀ n (g : G), ∃ i, dist (s n i) g ≤ scale n ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (selected n (s n) (v n)).card = Nat.card (MulAction.stabilizer G x) ∧
        ∃ e : ↥(selected n (s n) (v n)) ≃ ↥(MulAction.stabilizer G x),
          ∀ i : ↥(selected n (s n) (v n)), dist (s n i.val) (e i).val < ε := by
  sorry

end
end OMA.S_mo_375533
