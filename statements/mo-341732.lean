import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A coefficient test for the Grigorchuk expansion

Source: https://mathoverflow.net/questions/341732 (F. Fournier-Facio, CC BY-SA)
Credit: @RiverMint78

Which sequences of coefficients in the homogeneous Brooks expansion give
homogeneous quasimorphisms on a free group, vanishing on its free basis?

Extend the coefficients on the chosen positive representatives by zero to all
words. We allow arbitrary support on non-overlapping words of length at least
two, so the answer applies to every choice of representatives in the question.
The no-overlap condition says that no proper nonempty prefix is a suffix.

For a cyclically reduced word of length m, the homogeneous Brooks count is
the number of cyclic starting positions spelling a given word, less the same
count on the inverse. This also follows by counting in k concatenated copies,
dividing by k and letting k grow, since the two ends and the conjugating
prefix and suffix affect only boundedly many positions for each fixed word.
Non-overlap precludes any occurrence longer than one period. Thus summing
the coefficient of the block at each position and length gives the pointwise
series by a finite computation, implemented below by "score".

The test uses growth and second differences along translations. In rank
at least two it only samples pairs of cyclically reduced words beginning with
the same oriented letter. In ranks zero and one we allow all pairs.
-/

namespace OMA.S_mo_341732

noncomputable section

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)
abbrev FG (n : ℕ) := FreeGroup (Fin n)

variable {n : ℕ}

def Supported (a : Word n → ℝ) : Prop :=
  ∀ w, a w ≠ 0 → 2 ≤ w.length ∧ ∀ d : ℕ, 0 < d → d < w.length →
    ∃ j : ℕ, j + d < w.length ∧ w[j]? ≠ w[j + d]?

def block (u : Word n) (i k : ℕ) : Word n :=
  if h : 0 < u.length then
    List.ofFn fun j : Fin k => u[(i + j.val) % u.length]'(Nat.mod_lt _ h)
  else []

def weight (a : Word n → ℝ) (u : Word n) : ℝ :=
  ∑ i ∈ Finset.range u.length, ∑ k ∈ Finset.range (u.length + 1), a (block u i k)

def circ (g : FG n) : Word n := FreeGroup.reduceCyclically g.toWord

def score (a : Word n → ℝ) (g : FG n) : ℝ :=
  weight a (circ g) - weight a (circ g⁻¹)

def InQ (f : FG n → ℝ) : Prop :=
  (∀ i : Fin n, f (FreeGroup.of i) = 0) ∧
  (∀ g : FG n, ∀ k : ℤ, f (g ^ k) = (k : ℝ) * f g) ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ g h : FG n, |f (g*h) - f g - f h| ≤ D

def cone (b : Letter n) (g : FG n) : Prop :=
  FreeGroup.IsCyclicallyReduced g.toWord ∧ g.toWord.head? = some b

def Test (a : Word n → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ g : FG n, |score a g| ≤ C * (g.toWord.length : ℝ)) ∧
    ∀ x y : FG n, (2 ≤ n → ∃ b, cone b x ∧ cone b y) →
      |score a (x*y) - 2 * score a y + score a (x⁻¹*y)| ≤ C ∧
      |score a (y*x) - 2 * score a y + score a (y*x⁻¹)| ≤ C

theorem main : ∀ (n : ℕ) (a : Word n → ℝ), Supported a →
    (InQ (score a) ↔ Test a) := by
  sorry

end

end OMA.S_mo_341732