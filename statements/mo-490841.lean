import Mathlib

/-!
# Algebraic Hochschild and cyclic homology of the trace-class ideal

Source https://mathoverflow.net/questions/490841

Use a countable orthonormal basis indexed by pairs of natural numbers.
Trace class is summability of the approximation numbers, starting with
distance to rank zero. The theorem includes equivalence with the
condensed version used in the chain groups.

We use the ordinary (not periodic) cyclic bicomplex with b, -b', 1-t
and N, over the complex numbers. See J.-L. Loday, Cyclic Homology,
§2.1. The first two columns give normalized Hochschild chains for the
nonunital algebra, relative to the augmentation of the unitization.
No tensor products are completed. We ask for both graded vector
spaces up to isomorphism, equivalently for all their Hamel dimensions.
-/

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Set Cardinal
noncomputable section

abbrev H := ℓ²(ℕ × ℕ, ℂ)
abbrev E := H →L[ℂ] H

/-- Trace class in terms of summable approximation numbers,
condensed on the scales C, 4C, 16C, ... . -/
def TC (T : E) : Prop := ∃ C : ℕ, ∃ a : ℕ → ℝ,
  Summable (fun n => (4:ℝ)^n * a n) ∧
  ∀ n : ℕ, ∃ F : E, Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ ↑(C * 4^n) ∧
    ‖T - F‖ ≤ a n

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841

/-- The (m+1)-st approximation number is the distance to maps of rank at most m.
On Hilbert space summability of these numbers is the trace class condition. -/
def TraceClass (T : E) : Prop :=
  Summable (fun m : ℕ => sInf {r : ℝ | ∃ F : E,
    Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ ↑m ∧ ‖T - F‖ = r})

end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Set Cardinal
noncomputable section

open scoped Classical

/-- A prequotient presentation of the reduced cyclic bicomplex.
A generator in column k with word length m > 0 has total degree k+m-1.
The Hochschild complex of the unitization relative to the field consists
of the first two columns, after normalization. In column one the implicit
first factor is the adjoined unit. -/
abbrev Words := (ℕ × List E) →₀ ℂ

def bar (k : ℕ) (w : List E) : Words := Finsupp.single (k,w) 1

/-- Algebraic tensor relations. We can impose these in the ambient space
because tensor powers of a vector subspace embed over a field. -/
inductive TensorRel : Words → Prop
  | add (k : ℕ) (p q : List E) (x y : E) :
      TensorRel (bar k (p ++ (x+y)::q) - bar k (p ++ x::q) - bar k (p ++ y::q))
  | scale (k : ℕ) (p q : List E) (c : ℂ) (x : E) :
      TensorRel (bar k (p ++ (c • x)::q) - c • bar k (p ++ x::q))
  | zero (k : ℕ) (p q : List E) : TensorRel (bar k (p ++ (0:E)::q))

def relations := Submodule.span ℂ {x | TensorRel x}

def stepRot (w : List E) : List E :=
  match w.reverse with
  | [] => []
  | x::q => x::q.reverse

def shiftBar (k : ℕ) (w : List E) :=
  ((-1:ℂ)^(w.length - 1)) • bar k (stepRot w)

def normBar (k : ℕ) (w : List E) :=
  ∑ i ∈ Finset.range w.length,
    ((-1:ℂ)^((w.length - 1) * i)) • bar k (stepRot^[i] w)

/-- The bar differential b', with a prefix accumulator. -/
def innerFaces (k : ℕ) (p : List E) : List E → Words
  | x::y::q => bar k (p ++ (x*y)::q) - innerFaces k (p ++ [x]) (y::q)
  | _ => 0

def lastFace (k : ℕ) : List E → Words
  | [] => 0
  | x::q =>
    match q.reverse with
    | [] => 0
    | y::p => ((-1:ℂ)^q.length) • bar k ((y*x)::p.reverse)

def columnD (k : ℕ) (w : List E) : Words :=
  if k % 2 = 1 then
    bar (k-1) w - shiftBar (k-1) w - innerFaces k [] w
  else
    innerFaces k [] w + lastFace k w + (if k = 0 then 0 else normBar (k-1) w)

def diff : Words →ₗ[ℂ] Words :=
  Finsupp.linearCombination ℂ (fun p : ℕ × List E => columnD p.1 p.2)

/-- Set cyclic = false for Hochschild homology and true for ordinary
cyclic homology. Each word has only trace-class letters. -/
def row (cyclic : Bool) (n : ℕ) : Submodule ℂ Words :=
  Submodule.span ℂ {z | ∃ (k : ℕ) (w : List E),
    (cyclic = true ∨ k ≤ 1) ∧ w ≠ [] ∧ k + w.length = n+1 ∧
    (∀ x ∈ w, TC x) ∧ z = bar k w}

def cycles (cyclic : Bool) (n : ℕ) :=
  row cyclic n ⊓ relations.comap diff

def boundaries (cyclic : Bool) (n : ℕ) : Submodule ℂ Words :=
  relations ⊔ (row cyclic (n+1)).map diff

/-- The space of classes represented by cycles modulo tensor identities
and total boundaries. -/
def Homology (cyclic : Bool) (n : ℕ) :=
  (cycles cyclic n).map (boundaries cyclic n).mkQ

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped Cardinal

theorem main :
    (∀ T : E, TC T ↔ TraceClass T) ∧
    ∀ (cyclic : Bool) (n : ℕ), Module.rank ℂ (Homology cyclic n) = 𝔠 := by
  sorry

end OMA.S_mo_490841
