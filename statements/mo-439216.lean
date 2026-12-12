import Mathlib

/-!
# Infinite-stack poker with a polarized river

Source https://mathoverflow.net/questions/439216

The question explicitly invites simplifications, in particular a single
betting round with the whole board dealt. We answer it for a family of
such games. The two stakes are initially 1 and 2, with no extra pot.
The opener knows whether their hand beats the defender. The defender
has private information, with arbitrary correlations subject to the
balance condition below. We make no assertion about four-street play
or unrestricted deals from the whole deck.

An example on an actual board uses 2♣ 5♦ 8♥ J♠ K♣, opener KK, 33 or 44,
defender TT or 99. Choose two disjoint cards of each pocket rank, avoiding
the board. Neither hand can make a straight or flush. With rows KK, 33, 44
and columns TT, 99 one can take weights (3,5), (6,2), (2,6) divided by 24.
The weak hands' balancing fractions are 1/4, 3/4.
-/

namespace OMA.S_mo_439216

noncomputable section
open Filter

/-- Each elementary deal reveals labels x and y privately to the opener
and defender respectively. For each defender label, the total strong
weight equals the weak weight thinned by the given fractions. We express
the equality against arbitrary test functions on defender labels. -/
structure River (Ω I J : Type) [Fintype Ω] where
  mass : Ω → ℝ
  pos : ∀ o, 0 < mass o
  total : ∑ o, mass o = 1
  x : Ω → I
  y : Ω → J
  win : I → Bool
  strong : ∃ o, win (x o) = true
  frac : I → ℝ
  bounds : ∀ i, 0 ≤ frac i ∧ frac i ≤ 1
  balance : ∀ f : J → ℝ,
    ∑ o, mass o * ((if win (x o) then 1 else -frac (x o)) * f (y o)) = 0

/-- A stack of some s has s + 3 chips. None means no cap.
Histories list actual raises with the latest amount first.
Actions 0, 1 mean fold and call. Action b+2 means raise to b+3.
Except for all-ins, a raise must match the previous increment. -/
def Legal (cap : Option ℕ) (h : List ℕ) (a : ℕ) : Prop :=
  2 ≤ a → h.headD 2 < a+1 ∧ (∀ s, cap = some s → a ≤ s+2) ∧
    ((∃ s, cap = some s ∧ a = s+2) ∨
      h.headD 2 - h.tail.headD (if h.isEmpty then 1 else 2) ≤ a+1 - h.headD 2)

structure Act (cap : Option ℕ) (h : List ℕ) where
  p : ℕ → ℝ
  nn : ∀ a, 0 ≤ p a
  prob : HasSum p 1
  legal : ∀ a, 0 < p a → Legal cap h a

abbrev Policy (cap : Option ℕ) (I : Type) := I → (h : List ℕ) → Act cap h

/-- Conditional expected opener profit, clipped at m chips with unfinished
paths scored as ties after d further decisions. With surv true the same
recursion computes the probability that play has not stopped by then. -/
def run {c : Option ℕ} (p q : (h : List ℕ) → Act c h) (w surv : Bool)
    (m : ℕ) : ℕ → Bool → List ℕ → ℝ
  | 0, _, _ => if surv then 1 else 0
  | d+1, t, h =>
    ∑' a : ℕ, (if t then p h else q h).p a *
      (if a = 0 then
        (if surv then 0 else
          (if t then -1 else 1) * min (h.tail.headD (if t then 1 else 2) : ℝ) m)
       else if a = 1 then
        (if surv then 0 else (if w then 1 else -1) * min (h.headD 2 : ℝ) m)
       else run p q w surv m d (!t) ((a+1)::h))

variable {Ω I J : Type} [Fintype Ω] (D : River Ω I J) {c : Option ℕ}

def score (P : Policy c I) (Q : Policy c J) (surv : Bool) (m : ℕ) : ℝ :=
  ∑ o, D.mass o * run (P (D.x o)) (Q (D.y o)) (D.win (D.x o)) surv m m true []

/-- In game A, infinite play pays both players minus infinity, so an
equilibrium must terminate almost surely (either player can fold).
In game B infinite play is a tie. -/
def admissible (A : Bool) (P : Policy c I) (Q : Policy c J) : Prop :=
  A = true → Tendsto (score D P Q true) atTop (nhds 0)

/-- ε-saddle conditions. For a unilateral change with a defined expected
payoff, any improvement by more than ε is eventually visible with a
strict margin in the depth and chip truncations. We test exactly such
deviations, including one-sided infinite improvements. A strategy with
positive probability of endless play in A cannot improve on a finite
payoff. The certificates below only use deviations terminating within
three decisions. Thus undefined signed expectations play no role. -/
structure Nash (A : Bool) (ε : ℝ) (P : Policy c I) (Q : Policy c J) (u : ℝ) : Prop where
  ends : admissible D A P Q
  result : Tendsto (score D P Q false) atTop (nhds u)
  opener : ∀ P' : Policy c I, admissible D A P' Q → ∀ r : ℝ,
    (∀ᶠ m in atTop, r ≤ score D P' Q false m) → r ≤ u + ε
  defender : ∀ Q' : Policy c J, admissible D A P Q' → ∀ r : ℝ,
    (∀ᶠ m in atTop, score D P Q' false m ≤ r) → u ≤ r + ε

def ratio (s : ℕ) : ℝ := ((s : ℝ) + 1) / (s + 5)

def value (t : ℝ) : ℝ :=
  ∑ o, D.mass o * (if D.win (D.x o) then 2 + 3*t else -1)

def raiseMass (P : Policy c I) (s : ℕ) (f : J → ℝ) : ℝ :=
  ∑ o, D.mass o * ((P (D.x o) []).p (s+2) * f (D.y o))

def winMass (f : J → ℝ) : ℝ :=
  ∑ o, D.mass o * (if D.win (D.x o) then f (D.y o) else 0)

theorem main :
    ∀ (Ω I J : Type) [Fintype Ω] (D : River Ω I J) (A : Bool),
    (∀ s : ℕ,
      (∃ (P : Policy (some s) I) (Q : Policy (some s) J),
        Nash D A 0 P Q (value D (ratio s))) ∧
      (∀ (P : Policy (some s) I) (Q : Policy (some s) J) (u : ℝ),
        Nash D A 0 P Q u →
          u = value D (ratio s) ∧
          (∀ o, D.win (D.x o) = true → (P (D.x o) []).p (s+2) = 1) ∧
          (∀ o a, 0 < (P (D.x o) []).p a → a = 0 ∨ a = s+2) ∧
          (∀ f : J → ℝ, raiseMass D P s f = (1 + ratio s) * winMass D f))) ∧
    (Tendsto (fun s => value D (ratio s)) atTop (nhds (value D 1))) ∧
    (∀ (P : Policy none I) (Q : Policy none J) (u : ℝ), ¬ Nash D A 0 P Q u) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (P : Policy none I) (Q : Policy none J) (u : ℝ),
        Nash D A ε P Q u) ∧
    (∀ (P : Policy none I) (Q : Policy none J) (u ε : ℝ), Nash D A ε P Q u →
      ∀ o, D.win (D.x o) = true → ∀ n : ℕ,
        D.mass o * ((∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b) *
          (3 * (1 - ratio n))) ≤ 2 * ε) := by
  sorry

end
end OMA.S_mo_439216
