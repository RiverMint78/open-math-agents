import Mathlib

/-!
# A six-ended Schreier graph of the lamplighter group

Source: https://mathoverflow.net/questions/512887
Credit: @RiverMint78

This formalizes the second concrete question in the post, on the group
`C₂ ≀ ℤ`. The post asks whether the displayed end counts exhaust the
Schreier graphs of this group. It lists zero, one, powers of two, and
countably infinitely many ends, and the edit adds one more than a power of
two. Six is outside all of these families.

The group is the semidirect product of the finitely supported functions
`ℤ →₀ ZMod 2` and `ℤ`, acting on the base by translation. The generators
are toggling the lamp at zero and translating by one. The action used in
the statement is transitive. Its Schreier graph is undirected, with loops
discarded. The six-end assertion uses Mathlib's graph ends and implies
that their type is finite.
-/

noncomputable section

namespace OMA.S_mo_512887

abbrev Bit := ZMod 2
abbrev Lamps := ℤ →₀ Bit

def shift (n : ℤ) : Lamps ≃+ Lamps :=
  Finsupp.domCongr (Equiv.addRight n)

def shifts : Multiplicative ℤ →* MulAut (Multiplicative Lamps) where
  toFun := fun n => (shift n.toAdd).toMultiplicative
  map_one' := by
    ext f j
    change f.toAdd (j - 0) = f.toAdd j
    rw [sub_zero]
  map_mul' := by
    intro n k
    ext f j
    change f.toAdd (j - (n.toAdd + k.toAdd)) = f.toAdd (j - n.toAdd - k.toAdd)
    have h : j - (n.toAdd + k.toAdd) = j - n.toAdd - k.toAdd := by omega
    rw [h]

abbrev GroupType := SemidirectProduct (Multiplicative Lamps) (Multiplicative ℤ) shifts

def toggle : GroupType := SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single 0 1))

def move : GroupType := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

def schreier {X : Type} (act : GroupType →* Equiv.Perm X) : SimpleGraph X :=
  SimpleGraph.fromRel (fun x y => y = act move x ∨ y = act toggle x)

theorem main :
    Subgroup.closure ({toggle, move} : Set GroupType) = ⊤ ∧
      ∃ (X : Type) (act : GroupType →* Equiv.Perm X),
        (∀ x y : X, ∃ g : GroupType, act g x = y) ∧ Nat.card (schreier act).end = 6 := by
  sorry

end OMA.S_mo_512887
