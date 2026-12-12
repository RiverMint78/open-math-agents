import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Function
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Basic

/-!
# Can the easy reflection and unitary liberation families be dual?

Source: Teo Banica, Unitary quantum groups vs quantum reflection groups,
https://arxiv.org/pdf/1904.12647v1, diagram at the end of §7 and Problem 8.3.
Credit: @RiverMint78

Here “contravariant duality” means an inclusion-reversing correspondence
with inclusion-reversing inverse, pairing the indicated endpoints. We
work at the level of the easy families, as in §§3, 6 and 7 of the paper.
These have a concrete description by categories of partitions. The H
interval runs from noncrossing even partitions to all even partitions.
The U interval consists of categories of two-colored matching pairings,
containing all noncrossing matchings by the pair and tensor rules.

Bending both rows onto one line gives the usual word presentations.
On the H side we include the redundant vertical gluing rule for two
rows with matching blocks. On the U side the colors of bent points
change. A valid relabeling of a matching must be injective on blocks.
There is no restriction to finitely many block names or to a fixed
matrix size, and no classification theorem is assumed.
-/

namespace OMA.S_arxiv_1904_12647.H

/-- The one-row word of a partition. Equal letters are in the same block. -/
abbrev W := List ℕ

def evenBlocks (w : W) : Prop := ∀ a : ℕ, Even (w.count a)

/-- A pair of interlaced blocks. -/
def crossing (w : W) : Prop := ∃ a b : ℕ, a ≠ b ∧ [a,b,a,b].Sublist w

def free : Set W := {w | evenBlocks w ∧ ¬ crossing w}

def fuse (a b x : ℕ) : ℕ := if x = b then a else x

/-- One-row categories in the interval from NC_even to P_even. Tensor
uses disjoint alphabets. A cap deletes its two inputs, identifying their
blocks. The last operation is ordinary vertical composition when the
middle rows already have identical block labels and unrelated outer
blocks have been given disjoint names. -/
structure IsCat (C : Set W) : Prop where
  lower : free ⊆ C
  upper : ∀ w ∈ C, evenBlocks w
  rename : ∀ (w : W) (f : ℕ → ℕ), w ∈ C → Set.InjOn f {x | x ∈ w} → w.map f ∈ C
  rotate : ∀ u v, u ++ v ∈ C → v ++ u ∈ C
  reflect : ∀ w ∈ C, w.reverse ∈ C
  tensor : ∀ u v, u ∈ C → v ∈ C → (∀ x ∈ u, x ∉ v) → u ++ v ∈ C
  cap : ∀ u v a b, u ++ [a,b] ++ v ∈ C → (u ++ v).map (fuse a b) ∈ C
  stack : ∀ u v w, u ++ v ∈ C → v.reverse ++ w ∈ C →
    (∀ x ∈ u, x ∈ w → x ∈ v) → u ++ w ∈ C

end OMA.S_arxiv_1904_12647.H

namespace OMA.S_arxiv_1904_12647.U

/-- Read the lower row from left to right, followed by the upper row
from right to left with reversed colors. Names label blocks. -/
abbrev L := ℕ × Bool
abbrev W := List L

def neutral (w : W) : Prop :=
  ∀ x ∈ w, w.count (x.1,true) = w.count (x.1,false) ∧ w.count (x.1,true) ≤ 1

def dual (w : W) : W := w.reverse.map fun a => (a.1,!a.2)

def rename (f : ℕ → ℕ) (w : W) : W := w.map fun a => (f a.1,a.2)

def fuse (i j x : ℕ) := if x = j then i else x

/-- One-line presentation. Gluing along any common row can be built
from rotation, disjoint tensor product and consecutive turn erasures. -/
structure IsCat (C : Set W) : Prop where
  valid : ∀ {w}, w ∈ C → neutral w
  point : ∀ i c, [(i,c),(i,!c)] ∈ C
  tensor : ∀ {u v}, u ∈ C → v ∈ C → neutral (u ++ v) → u ++ v ∈ C
  rotate : ∀ {u v}, u ++ v ∈ C → v ++ u ∈ C
  flip : ∀ {w}, w ∈ C → dual w ∈ C
  relabel : ∀ (f : ℕ → ℕ) {w}, w ∈ C → neutral (rename f w) → rename f w ∈ C
  erase : ∀ (i j : ℕ) (c : Bool) {w}, (i,c)::(j,!c)::w ∈ C → rename (fuse i j) w ∈ C

end OMA.S_arxiv_1904_12647.U

namespace OMA.S_arxiv_1904_12647

/-- The correspondence at the end of §7. Inclusion of easy quantum
group families is reverse inclusion of partition categories on BOTH sides.
Thus contravariance still means reversing inclusion on these categories.
As in the diagram, the free reflection group is paired with the classical
unitary group. Maps are evaluated only on the respective intervals. -/
def Duality : Prop :=
  ∃ (F : Set H.W → Set U.W) (G : Set U.W → Set H.W),
    (∀ A, H.IsCat A → U.IsCat (F A) ∧ G (F A) = A) ∧
    (∀ B, U.IsCat B → H.IsCat (G B) ∧ F (G B) = B) ∧
    (∀ A B, H.IsCat A → H.IsCat B → A ⊆ B → F B ⊆ F A) ∧
    (∀ A B, U.IsCat A → U.IsCat B → A ⊆ B → G B ⊆ G A) ∧
    F H.free = {w | U.neutral w} ∧ G {w | U.neutral w} = H.free

theorem main : Duality := by
  sorry

end OMA.S_arxiv_1904_12647
