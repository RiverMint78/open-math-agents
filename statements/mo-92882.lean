import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Does appending a short suffix increase time-bounded Kolmogorov complexity?

Source: https://mathoverflow.net/questions/92882 (user22579).
Credit: @RiverMint78

The question gives a common time bound for both outputs, without specifying
a reference machine. We use plain binary programs, with universality by a
fixed compiler prefix for each simulated machine. There is no imposed bound
on the overhead of universal simulation. We ask whether the answer depends
on the choice of reference machine, even with identical unclocked semantics.

The model is a deterministic four-stack machine with structured finite
control. A transition reads the four top symbols (including an empty flag).
On each stack it can pop one symbol or prepend a fixed word. The table is
finite, so the amount written per transition is bounded for each machine.
One transition or one control test costs one step. Sequencing costs nothing
extra. Stack A contains the program initially and the result at termination.
Two stacks already suffice for the two halves of a Turing tape.

Logarithms are binary and the length is rounded down. The negative case
also requires failures at arbitrarily large powers of two, where the
unrounded length is already an integer. Both machines have short literal
programs for every output. The result is uniform in the starting interpreter:
both machines simulate it behind the same two bits, so one may start with
any optimal universal interpreter.
-/

namespace OMA.S_mo_92882

abbrev Word := List Bool

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Store := Four Word
abbrev Heads := Four (Option Bool)

def tops (s : Store) : Heads :=
  ⟨s.a.head?, s.b.head?, s.c.head?, s.d.head?⟩

def edit (w : Word) : Option Word → Word
  | none => w.tail
  | some v => v ++ w

def applyEdits (s : Store) (e : Four (Option Word)) : Store :=
  ⟨edit s.a e.a, edit s.b e.b, edit s.c e.c, edit s.d e.d⟩

inductive Machine
  | act (table : Heads → Four (Option Word))
  | seq (first second : Machine)
  | test (guard : Heads → Bool) (yes no : Machine)
  | loop (guard : Heads → Bool) (body : Machine)

inductive Run : Machine → Store → Store → ℕ → Prop
  | act (f s) : Run (.act f) s (applyEdits s (f (tops s))) 1
  | seq {P Q s t u i j} : Run P s t i → Run Q t u j → Run (.seq P Q) s u (i + j)
  | yes {g P Q s t i} : g (tops s) = true → Run P s t i → Run (.test g P Q) s t (i + 1)
  | no {g P Q s t i} : g (tops s) = false → Run Q s t i → Run (.test g P Q) s t (i + 1)
  | stop {g P s} : g (tops s) = false → Run (.loop g P) s s 1
  | more {g P s t u i j} : g (tops s) = true → Run P s t i → Run (.loop g P) t u j →
      Run (.loop g P) s u (i + j + 1)

def start (p : Word) : Store := ⟨p, [], [], []⟩

def Prints (M : Machine) (p w : Word) : Prop :=
  ∃ s t, Run M (start p) s t ∧ s.a = w

def Universal (M : Machine) : Prop :=
  ∀ V : Machine, ∃ h : Word, ∀ p w : Word, Prints M (h ++ p) w ↔ Prints V p w

def Within (M : Machine) (T : ℕ) (p w : Word) : Prop :=
  ∃ s t, Run M (start p) s t ∧ s.a = w ∧ t ≤ T

/-- The least program length among computations finishing within the budget. -/
def Complexity (M : Machine) (T : ℕ) (w : Word) (k : ℕ) : Prop :=
  (∃ p : Word, Within M T p w ∧ p.length = k) ∧
    ∀ p : Word, Within M T p w → k ≤ p.length

def Raises (M : Machine) (n : ℕ) (x : Word) : Prop :=
  ∃ y : Word, y.length ≤ n ∧ ∃ i j : ℕ,
    Complexity M (2 ^ n) x i ∧ Complexity M (2 ^ n) (x ++ y) j ∧ i < j

noncomputable def sizeAt (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (Real.logb 2 n)⌋₊

def ExtensionProperty (M : Machine) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ x : Word, x.length = sizeAt n → Raises M n x

theorem main : ∀ V : Machine, ∃ A B : Machine,
    (∀ p w : Word, Prints A (true :: true :: p) w ↔ Prints V p w) ∧
    (∀ p w : Word, Prints A p w ↔ Prints B p w) ∧
    (Universal V → Universal A ∧ Universal B) ∧
    (∀ w : Word, Within A 4 (false :: w) w ∧ Within B 4 (false :: w) w) ∧
    ExtensionProperty A ∧ ¬ ExtensionProperty B ∧
    ∀ N : ℕ, ∃ k : ℕ, N ≤ 2 ^ k ∧ ∃ x : Word,
      x.length = sizeAt (2 ^ k) ∧ ¬ Raises B (2 ^ k) x := by
  sorry

end OMA.S_mo_92882
