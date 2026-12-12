import Mathlib

/-!
# Blind two-sided gauge recovery in the rank-gap regime

Ramteke, https://arxiv.org/html/2606.25715v1, §9.3. Version 2 withdrew the
paper after the dense controls were found to have no rank gap. We address
the separate blind-search question on genuine gaps, including the regular
octagon. See also §8 of https://arxiv.org/html/2606.22451v3.

The input contains a thin SVD M = U D Vᵀ and a target width r+d.
The leading frames are arbitrary. We allow any invertible D, including
the positive diagonal of singular values. Searching the extra orthonormal
columns in ambient coordinates is equivalent to searching for G,K in
fixed bases of the two orthogonal complements.

Blind recovery here means finite success, in exact real arithmetic with
univariate real root isolation, on every feasible input. The search receives
neither factors nor a successful frame nor an initialization near one.
First test the two extended frames. At a passing pair search square core
matrices with the required product and signs. Every loop at a fixed depth
is finite. Stop at the first depth returning a certificate. There is no
efficiency claim or stopping guarantee at infeasible widths.
-/

namespace OMA.S_arxiv_2606_25715

open Matrix Polynomial
open scoped Matrix
noncomputable section

/-- Expressions of bounded depth built from the input scalars, 0, 1, the
indeterminate, arithmetic operations and inversion of constant terms. -/
def programs (s : Finset ℝ) : ℕ → Finset ℝ[X]
  | 0 => insert X (insert 0 (insert 1 (s.image C)))
  | t+1 =>
    let p := programs s t
    p ∪ p.image Neg.neg ∪ p.image (fun f => C (f.coeff 0)⁻¹) ∪
      (p ×ˢ p).image (fun x => x.1+x.2) ∪ (p ×ˢ p).image (fun x => x.1*x.2)

/-- The zero polynomial contributes no roots. -/
def pool (s : Finset ℝ) (t : ℕ) : Finset ℝ :=
  (programs s t).biUnion fun p => p.roots.toFinset

def entries {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ) : Finset ℝ :=
  Finset.univ.image (fun ij : I × J => M ij.1 ij.2)

def boxes (I J : Type) [Fintype I] [Fintype J] (s : Finset ℝ) :
    Finset (Matrix I J ℝ) := by
  classical
  exact (Fintype.piFinset fun _ : I => Fintype.piFinset fun _ : J => s).image Matrix.of

abbrev Width (r d : ℕ) := Fin r ⊕ Fin d

variable {m n r d : ℕ}

/-- The search extends the given frame without changing its columns. -/
def frame (U : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin m) (Width r d) ℝ) : Prop :=
  Aᵀ * A = 1 ∧ ∀ i j, A i (.inl j) = U i j

/-- The zero-padded core and the two nonnegative factors. -/
def passes (D : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Width r d) ℝ) (B : Matrix (Fin n) (Width r d) ℝ)
    (Q P : Matrix (Width r d) (Width r d) ℝ) : Prop :=
  Q * P = fromBlocks D 0 0 0 ∧
    (∀ i j, 0 ≤ (A * Q) i j) ∧ (∀ i j, 0 ≤ (P * Bᵀ) i j)

/-- Finite enumeration, checking each pair of frames against the same
finite list of possible core matrices. -/
def search (d t : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) := by
  classical
  exact let s := pool (entries M ∪ entries U ∪ entries D ∪ entries V) t
        let left := (boxes (Fin m) (Width r d) s).filter (frame U)
        let right := (boxes (Fin n) (Width r d) s).filter (frame V)
        let core := boxes (Width r d) (Width r d) s
        (left ×ˢ right ×ˢ core ×ˢ core).filter
          (fun z => passes D z.1 z.2.1 z.2.2.1 z.2.2.2)

/-- Exact finite recovery for every feasible width. In particular r = 3
and d = 3 give width six, the parameters for the
regular octagon slack matrix. No hypothesis about the ranks of either
factor, column selection, or the measure of valid gauges is needed. -/
theorem main :
    ∀ (m n r d : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
      (U : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (V : Matrix (Fin n) (Fin r) ℝ),
      r + d ≤ m → r + d ≤ n → Uᵀ * U = 1 → Vᵀ * V = 1 → IsUnit D →
      M = U * D * Vᵀ →
      ((∃ (W : Matrix (Fin m) (Width r d) ℝ) (H : Matrix (Width r d) (Fin n) ℝ),
          W * H = M ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ H i j)) →
        ∃ t, (search d t M U D V).Nonempty) ∧
      ∀ t A B Q P, (A, B, Q, P) ∈ search d t M U D V →
        frame U A ∧ frame V B ∧ passes D A B Q P ∧ (A * Q) * (P * Bᵀ) = M := by
  sorry

end
end OMA.S_arxiv_2606_25715

