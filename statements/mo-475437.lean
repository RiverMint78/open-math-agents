import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset

/-!
# Counting Eilenberg/Schutzenberger-type definitions of pseudovarieties

Source: https://mathoverflow.net/questions/475437, Noah Schweber
Credit: @RiverMint78

An equation is an ordered pair of terms in countably many variables, as in
https://agda-algebras.universalalgebra.org/Legacy/Base/Varieties/EquationalLogic/ .
The source compares sets of equations by literal equality. In particular,
interchanging terms can change a description despite preserving satisfaction.
We use finite nonempty algebras in a finitary operation signature including
symbols of arity zero. `IsPseudo` expresses nonemptiness and closure under
subalgebras, homomorphic images and binary products.

The answer for positive finite cardinals uses finite diagrams of ground terms.
Each diagram carries an equivalence relation R. Replacing inputs of a term in
the diagram by R-equivalent inputs stays in the diagram and preserves its
class. Classes have ranks increasing from children to parents. Only symbols
and ranks on the finite diagram matter. For each subset P of R, generation
can be checked by testing the equivalence relations on this same finite set.
Count the inclusion-minimal generating subsets, with the order of each
equation retained. This recipe uses no quantification over algebras.
-/

namespace OMA.S_mo_475437

abbrev Sig := ℕ → Type

abbrev language (S : Sig) : FirstOrder.Language.{0,0} :=
  ⟨S, fun _ => Empty⟩

abbrev Tm (S : Sig) := (language S).Term ℕ
abbrev Law (S : Sig) := Tm S × Tm S
abbrev Desc (S : Sig) := Set (Law S) × Set (Law S)

structure Alg (S : Sig) where
  D : Type
  fin : Finite D
  ne : Nonempty D
  op : ∀ {n : ℕ}, S n → (Fin n → D) → D

variable {S : Sig}

def val (A : Alg S) (v : ℕ → A.D) : Tm S → A.D
  | .var i => v i
  | .func f t => A.op f fun i => val A v (t i)

def Holds (A : Alg S) (e : Law S) : Prop := ∀ v, val A v e.1 = val A v e.2

def models (d : Desc S) : Set (Alg S) :=
  {A | (∀ e ∈ d.1, Holds A e) ∧ {e ∈ d.2 | ¬Holds A e}.Finite}

def IsMin (V : Set (Alg S)) (d : Desc S) : Prop :=
  models d = V ∧ ∀ p : Desc S, p.1 ⊆ d.1 → p.2 ⊆ d.2 → models p = V →
    p.1 = d.1 ∧ (d.2 \ p.2).Finite

/-- The equivalence class of d, including arbitrary finite changes to F. -/
def classOf (d : Desc S) : Set (Desc S) :=
  {p | d.1 = p.1 ∧ (d.2 \ p.2).Finite ∧ (p.2 \ d.2).Finite}

def classes (V : Set (Alg S)) : Set (Set (Desc S)) :=
  {c | ∃ d : Desc S, IsMin V d ∧ c = classOf d}

noncomputable def tally (V : Set (Alg S)) : Cardinal := Cardinal.mk (classes V)

def Hom (A B : Alg S) (f : A.D → B.D) : Prop :=
  ∀ n (g : S n) a, f (A.op g a) = B.op g (f ∘ a)

def product (A B : Alg S) : Alg S where
  D := A.D × B.D
  fin := by
    let _ := A.fin
    let _ := B.fin
    infer_instance
  ne := ⟨⟨A.ne.some, B.ne.some⟩⟩
  op g a := (A.op g (Prod.fst ∘ a), B.op g (Prod.snd ∘ a))

def IsPseudo (V : Set (Alg S)) : Prop :=
  V.Nonempty ∧
  (∀ A B : Alg S, ∀ f : A.D → B.D, Hom A B f → Function.Injective f → B ∈ V → A ∈ V) ∧
  (∀ A B : Alg S, ∀ f : A.D → B.D, Hom A B f → Function.Surjective f → A ∈ V → B ∈ V) ∧
  (∀ A B : Alg S, A ∈ V → B ∈ V → product A B ∈ V)

def Achievable (κ : Cardinal) : Prop :=
  ∃ S : Sig, Countable (Σ n, S n) ∧ ∃ V : Set (Alg S), IsPseudo V ∧ tally V = κ

open FirstOrder.Language.Term

def Ground (t : Tm S) : Prop := t.varFinset = ∅

/-- An equivalence relation respecting all pairs of nodes with the same operation. -/
structure Compatible (X : Set (Tm S)) (R : Set (Law S)) : Prop where
  inside : ∀ {s t}, (s, t) ∈ R → s ∈ X ∧ t ∈ X
  refl : ∀ {s}, s ∈ X → (s, s) ∈ R
  symm : ∀ {s t}, (s, t) ∈ R → (t, s) ∈ R
  trans : ∀ {s t u}, (s, t) ∈ R → (t, u) ∈ R → (s, u) ∈ R
  cong : ∀ {n} {f : S n} {s t : Fin n → Tm S}, func f s ∈ X → func f t ∈ X →
    (∀ i, (s i, t i) ∈ R) → (func f s, func f t) ∈ R

structure Diagram (S : Sig) where
  X : Set (Tm S)
  R : Set (Law S)
  rank : Tm S → ℕ
  fin : X.Finite
  ground : ∀ t ∈ X, Ground t
  ok : Compatible X R
  sub : ∀ {n} {f : S n} {s : Fin n → Tm S}, func f s ∈ X → ∀ i, s i ∈ X
  closed : ∀ {n} {f : S n} {s t : Fin n → Tm S}, func f s ∈ X →
    (∀ i, (s i, t i) ∈ R) → func f t ∈ X
  level : ∀ {s t}, (s, t) ∈ R → rank s = rank t
  lt : ∀ {n} {f : S n} {s : Fin n → Tm S}, func f s ∈ X → ∀ i, rank (s i) < rank (func f s)

/-- P generates R if no proper compatible subrelation contains P. -/
def Generates (D : Diagram S) (P : Set (Law S)) : Prop :=
  ∀ Q ⊆ D.R, Compatible D.X Q → P ⊆ Q → D.R ⊆ Q

def bases (D : Diagram S) : Set (Set (Law S)) :=
  {P | P ⊆ D.R ∧ Generates D P ∧ ∀ Q ⊆ P, Generates D Q → Q = P}

def Tabulated (κ : Cardinal) : Prop :=
  ∃ S : Sig, Countable (Σ n, S n) ∧ ∃ D : Diagram S, Cardinal.mk (bases D) = κ

open Cardinal
open scoped Cardinal

theorem main :
    (∀ κ : Cardinal, Achievable κ ↔ κ = 0 ∨ κ = ℵ₀ ∨ κ = 𝔠 ∨ Tabulated κ) ∧
    (∀ κ : Cardinal, Tabulated κ → 0 < κ ∧ κ < ℵ₀) ∧
    ¬ Achievable 3 ∧
    ((ℵ₁ : Cardinal.{0}) ≠ 𝔠 → ¬ Achievable ℵ₁) ∧
    Achievable 1 := by
  sorry

end OMA.S_mo_475437
