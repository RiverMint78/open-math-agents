import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Projections of arbitrary terms in a CaTT cone

Source: https://arxiv.org/abs/2412.13310, Thomas Jan Mikhail, Conjecture 3.6 (v2, p. 18).
Credit: @RiverMint78

The question is whether every cone recognised by EK and KE supplies
projections of the displayed recursive form for every term. The conjecture
allows a general context and does not require the cone to have been built
by the particular construction of Theorem 3.3.

We follow Definitions 2.1–2.5 and 3.1. Names carry their dimension so
the test for linearity can read it without a context lookup. All context
formation rules check the annotation. We combine types and terms in one
raw datatype. The judgements distinguish their roles. In a substitution
each declaration only depends on earlier ones, so it is equivalent to use
the whole tuple when checking each component. The arity and defining type
of OP or COH are separate from the ambient context.

The paragraph before KE in Section 3.1 interchanges the arities of
δCond relative to the appendix (Rules for cones as contexts). We use
the appendix, the 2-globe example and the verification in Theorem 3.3.
The condition with c applies to the source. Linearity in x applies to
the target. For an object the source and target dependency unions are empty.

In the recursive display of Conjecture 3.6, p applied to a face denotes
a projection of that face with the same requirements. The existential
choices may even vary between occurrences of the same face.
-/

namespace OMA.S_arxiv_2412_13310

/-- A name includes its dimension. -/
abbrev Name := ℕ × ℕ

/-- Raw syntax. A context is listed in reverse declaration order.
The arity and defining type of an operation are stored before substitution. -/
inductive E
| ob
| var (x : Name)
| arr (A s t : E)
| app (op : Bool) (arity : List (Name × E)) (T : E) (args : Name → E)

abbrev Ctx := List (Name × E)

def names (G : Ctx) : Finset Name := (G.map Prod.fst).toFinset

def dim : E → ℕ
| .arr A _ _ => dim A + 1
| _ => 0

def subst (a : Name → E) : E → E
| .ob => .ob
| .var x => a x
| .arr A s t => .arr (subst a A) (subst a s) (subst a t)
| .app k G T f => .app k G T (fun x => subst a (f x))

def fv : E → Finset Name
| .ob => ∅
| .var x => {x}
| .arr A s t => fv A ∪ fv s ∪ fv t
| .app _ G _ f => (names G).biUnion fun x => fv (f x)

/-- Number of linear immediate inputs, as in Definition 3.1. -/
def count (x : Name) : E → ℕ
| .var y => if x = y then 1 else 0
| .app _ G _ f => ∑ y ∈ names G, if x.2 = y.2 ∧ count x (f y) = 1 then 1 else 0
| _ => 0

def isLinear (x : Name) (d : ℕ) (t : E) := x.2 = d ∧ count x t = 1

def upper (b : Bool) (k : ℕ) : Ctx → Ctx
| (f,B)::(y,A)::G =>
  if dim A < k then (f,B)::(y,A)::upper b k G
  else if b && dim A == k then (y,A)::(upper b k G).tail
  else upper b k G
| G => G

inductive PS : Ctx → Name → E → Prop
| first {x} : x.2 = 0 → PS [(x,.ob)] x .ob
| ext {G x A y f} : PS G x A → y ∉ names G → f ∉ names G →
  y.2 = dim A → f.2 = dim A + 1 →
  PS ((f,.arr A (.var x) (.var y)) :: (y,A) :: G) f (.arr A (.var x) (.var y))
| drop {G f x y A} : PS G f (.arr A (.var x) (.var y)) → PS G y A

def arityDim (G : Ctx) := (names G).sup Prod.snd

def active (op : Bool) (b : Bool) (G : Ctx) :=
  if op then names (upper b (arityDim G - 1) G) else names G

/-- The CaTT term rules on a well-formed context (Definition 2.1). The argument
map codes a tuple, padded off the arity with Ob. `true` is OP and `false` is COH. -/
inductive Term : Ctx → E → E → Prop
| var {G x A} : (x,A) ∈ G → Term G (.var x) A
| app {G H : Ctx} {x op A s t} {f : Name → E} :
    PS H x .ob → Term H s A → Term H t A →
    (op = true → 0 < arityDim H) →
    fv A ∪ fv s = active op false H → fv A ∪ fv t = active op true H →
    (∀ y B, (y,B) ∈ H → Term G (f y) (subst f B)) →
    (∀ y, y ∉ names H → f y = .ob) →
    Term G (.app op H (.arr A s t) f) (subst f (.arr A s t))

inductive Ty (G : Ctx) : E → Prop
| ob : Ty G .ob
| arr {A s t} : Term G s A → Term G t A → Ty G (.arr A s t)

inductive WF : Ctx → Prop
| nil : WF []
| cons {G x A} : WF G → Ty G A → x ∉ names G → x.2 = dim A → WF ((x,A)::G)

abbrev Cell := E × E

/-- The type of the top generator of D^d. At each dimension the first coordinate
0 names a source (or the top cell itself) and 1 names a target. -/
def diskTy : ℕ → E
| 0 => .ob
| n + 1 => .arr (diskTy n) (.var (0,n)) (.var (1,n))

def disk : ℕ → Ctx
| 0 => [((0,0),.ob)]
| n + 1 => ((0,n+1),diskTy (n+1)) :: ((1,n),diskTy n) :: disk n

/-- The second disk in O^d_k shares the k-target of the first as its k-source.
New source and target names use 2 and 3 respectively. -/
def otherTy (k : ℕ) : ℕ → E
| 0 => .ob
| n + 1 =>
  if n < k then diskTy (n+1)
  else if n = k then .arr (diskTy n) (.var (1,n)) (.var (3,n))
  else .arr (otherTy k n) (.var (2,n)) (.var (3,n))

def extra (k : ℕ) : ℕ → Ctx
| 0 => []
| n + 1 =>
  if n < k then []
  else ((2,n+1),otherTy k (n+1)) :: ((3,n),otherTy k n) :: extra k n

def arity (d k : ℕ) := extra k d ++ disk d

/-- The n-dimensional source or target of a cell, including the cell itself
at top dimension. -/
def face (b : Bool) (n : ℕ) (u : E) : E → E
| .arr A s t => if n ≤ dim A then face b n (if b then t else s) A else u
| _ => u

def inputs (H : Ctx) (P Q : Cell) (x : Name) : E :=
  if x ∈ names H then
    if x.1 < 2 then face (x.1 == 1) x.2 P.1 P.2
    else face (x.1 == 3) x.2 Q.1 Q.2
  else .ob

def composeAt (d k : ℕ) (T : E) (P Q : Cell) : Cell :=
  let a := inputs (arity d k) P Q
  (.app true (arity d k) T a, subst a T)

/-- The defining type of the binary operation in Section 2.2. -/
def binaryTy (k : ℕ) : ℕ → E
| 0 => .ob
| n + 1 =>
  if n ≤ k then .arr (diskTy n) (.var (0,n)) (.var (3,n))
  else
    let op := composeAt n k (binaryTy k n)
    let L := op (.var (0,n), diskTy n) (.var (2,n), otherTy k n)
    let R := op (.var (1,n), diskTy n) (.var (3,n), otherTy k n)
    .arr L.2 L.1 R.1

def star (d k : ℕ) := composeAt d k (binaryTy k d)

def identity (P : Cell) : Cell :=
  let d := dim P.2
  let x := E.var (0,d)
  (.app false (disk d) (.arr (diskTy d) x x) (inputs (disk d) P P),
    .arr P.2 P.1 P.1)

def identities : ℕ → Cell → Cell
| 0, P => P
| n + 1, P => identity (identities n P)

def sources : ℕ → Cell → Cell
| 0, P => P
| n + 1, (_, .arr A s _) => sources n (s,A)
| _, P => P

def support (P : Cell) := fv P.1 ∪ fv P.2

def boundaryVars (b : Bool) : E → Finset Name
| .arr A s t => support ((if b then t else s),A)
| _ => ∅

/-- Union over the projections with a variable of U linear in their target. -/
def deps (U : Finset Name) : Ctx → Finset Name
| [] => ∅
| (p,.arr A s t)::P =>
    let S := if ∃ y ∈ U, y.2 = dim A ∧ count y t = 1 then
      support (.var p,.arr A s t) else ∅
    S ∪ deps U P
| _::P => deps U P

def extend (G : Ctx) (c : Name) (P : Ctx) : Ctx := P ++ ((c,.ob)::G)

/-- EK and KE. We use the orientation from the appendix and the motivating
2-globe in Section 3: source uses the apex and target projections, target uses
the new variable linearly and the source projections. -/
inductive Cone : Ctx → Name → Ctx → Prop
| ek {c} : c.2 = 0 → Cone [] c []
| ke {G P c x X p A s t} :
    Cone G c P → WF (extend ((x,X)::G) c ((p,.arr A s t)::P)) →
    support (s,A) = insert c (deps (boundaryVars true X) P) →
    support (t,A) = support (.var x,X) ∪ deps (boundaryVars false X) P →
    isLinear x (dim A) t →
    Cone ((x,X)::G) c ((p,.arr A s t)::P)

/-- Build the target of Conjecture 3.6 from inside out. The term q i
projects the iterated source of dimension i. -/
def target (d : ℕ) (P : Cell) (q : ℕ → Cell) : ℕ → Cell
| 0 => P
| k + 1 => star d k (identities (d-1-k) (q k)) (target d P q k)

def property (K P : Ctx) (u v : Cell) :=
  Term K v.1 v.2 ∧ support v = deps (support u) P

/-- Recursive projection formula with the free variable requirement at each
stage. Choices of projections of the faces can be made independently. -/
inductive Projection (K : Ctx) (c : Name) (P : Ctx) : Cell → Cell → Prop
| point {t p} : property K P (t,.ob) (p,.arr .ob (.var c) t) →
    Projection K c P (t,.ob) (p,.arr .ob (.var c) t)
| step {A s t u L p B} {q : ℕ → Cell} :
    Projection K c P (t,A) L →
    (∀ i ≤ dim A, Projection K c P (sources (dim A + 1 - i) (u,.arr A s t)) (q i)) →
    B = .arr L.2 L.1 (target (dim A + 1) (u,.arr A s t) q (dim A + 1)).1 →
    property K P (u,.arr A s t) (p,B) →
    Projection K c P (u,.arr A s t) (p,B)

def Conjecture : Prop := ∀ G c P t A, Cone G c P → Term G t A →
  ∃ v, Projection (extend G c P) c P (t,A) v

theorem main : Conjecture := by
  sorry

end OMA.S_arxiv_2412_13310
