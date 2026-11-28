import Mathlib

/-!
A parity test for any four far vertices that choose the same two mate-pair labels
in each of the three fibers at a triangle. Index the four rows by their A sign
patterns. Their B and C sign patterns are then permutations of the same four words.
Two distinct words may agree at at most two of the six signed positions, since
three agreements would give two vertices three common neighbors.
The totals used in no_unmixed_blocks and no_unmixed_star specialize this test
to a triangle whose 36 near vertices induce six disjoint triangular prisms.
-/

namespace Conway99BlockParity

abbrev Word := Fin 4

/-- A word represents the two signs by its binary digits. -/
def plus (x : Word) : ℕ := x.val % 2 + x.val / 2

def agree (x y : Word) : ℕ :=
  (if x.val % 2 = y.val % 2 then 1 else 0) +
  (if x.val / 2 = y.val / 2 then 1 else 0)

abbrev Compatible (b c : Word → Word) : Prop :=
  ∀ i j : Word, i ≠ j → agree i j + agree (b i) (b j) + agree (c i) (c j) ≤ 2

/-- Number of incidences with a positive A anchor and a positive B anchor in one block. -/
def crossPlus (b : Word → Word) : ℕ :=
  plus 0 * plus (b 0) + plus 1 * plus (b 1) +
  plus 2 * plus (b 2) + plus 3 * plus (b 3)

private def permutations : List ℕ :=
  [228, 180, 216, 120, 156, 108, 225, 177,
   201, 57, 141, 45, 210, 114, 198, 54,
   78, 30, 147, 99, 135, 39, 75, 27]

private def tab (k : Fin 24) (i : Word) : Word :=
  ⟨permutations[k.val]! / 4 ^ i.val % 4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem covers : ∀ a b c d : Word,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ k : Fin 24, tab k 0 = a ∧ tab k 1 = b ∧ tab k 2 = c ∧ tab k 3 = d := by
  decide +kernel

private theorem index_of (f : Word → Word) (hf : Function.Injective f) :
    ∃ k : Fin 24, f = tab k := by
  have sep {a b : Word} (h : a ≠ b) : f a ≠ f b := fun eq => h (hf eq)
  obtain ⟨k, h0, h1, h2, h3⟩ := covers (f 0) (f 1) (f 2) (f 3)
    (sep (by decide)) (sep (by decide)) (sep (by decide)) (sep (by decide))
    (sep (by decide)) (sep (by decide))
  refine ⟨k, funext fun i => ?_⟩
  fin_cases i <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm

private theorem tables : ∀ p q : Fin 24,
    Compatible (tab p) (tab q) → crossPlus (tab p) = 3 ∨ crossPlus (tab p) = 5 := by
  decide +kernel

theorem block_count (b c : Word → Word) (hb : Function.Injective b)
    (hc : Function.Injective c) (h : Compatible b c) :
    crossPlus b = 3 ∨ crossPlus b = 5 := by
  obtain ⟨p, rfl⟩ := index_of b hb
  obtain ⟨q, rfl⟩ := index_of c hc
  exact tables p q h

/-- Across the six prisms the global target count is 30 pairs times two far common
neighbors. An array of fifteen unmixed four-row blocks cannot realize this count. -/
theorem no_unmixed_blocks (b c : Fin 15 → Word → Word)
    (hb : ∀ i, Function.Injective (b i)) (hc : ∀ i, Function.Injective (c i))
    (h : ∀ i, Compatible (b i) (c i)) (total : ∑ i, crossPlus (b i) = 60) : False := by
  have odd_block (i : Fin 15) : crossPlus (b i) % 2 = 1 := by
    rcases block_count (b i) (c i) (hb i) (hc i) (h i) with h3 | h5
    · rw [h3]
    · rw [h5]
  have parity (s : Finset (Fin 15)) : (∑ i ∈ s, crossPlus (b i)) % 2 = s.card % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod, odd_block, ih]
      omega
  have contradiction := parity Finset.univ
  rw [total] at contradiction
  norm_num at contradiction

#print axioms Conway99BlockParity.no_unmixed_blocks

def selectedSign (a : Fin 2) (x : Word) : ℕ :=
  if a = 0 then x.val % 2 else x.val / 2

/-- Count positive B and C anchors in rows positive at one specified A prism. -/
def starPlus (a : Fin 2) (b c : Word → Word) : ℕ :=
  ∑ i : Word, selectedSign a i * (plus (b i) + plus (c i))

private theorem star_tables : ∀ (p q : Fin 24) (a : Fin 2),
    Compatible (tab p) (tab q) →
    starPlus a (tab p) (tab q) = 3 ∨ starPlus a (tab p) (tab q) = 5 := by
  decide +kernel

theorem star_block_count (a : Fin 2) (b c : Word → Word) (hb : Function.Injective b)
    (hc : Function.Injective c) (h : Compatible b c) :
    starPlus a b c = 3 ∨ starPlus a b c = 5 := by
  obtain ⟨p, rfl⟩ := index_of b hb
  obtain ⟨q, rfl⟩ := index_of c hc
  exact star_tables p q a h

/-- The other five prisms provide ten positive B/C anchors. Each has exactly two
far common neighbors with the fixed positive A anchor. Five unmixed blocks give
an odd total, incompatible with these twenty incidences. -/
theorem no_unmixed_star (b c : Fin 5 → Word → Word) (a : Fin 5 → Fin 2)
    (hb : ∀ i, Function.Injective (b i)) (hc : ∀ i, Function.Injective (c i))
    (h : ∀ i, Compatible (b i) (c i))
    (total : ∑ i, starPlus (a i) (b i) (c i) = 20) : False := by
  have odd_block (i : Fin 5) : starPlus (a i) (b i) (c i) % 2 = 1 := by
    rcases star_block_count (a i) (b i) (c i) (hb i) (hc i) (h i) with h3 | h5
    · rw [h3]
    · rw [h5]
  have parity (s : Finset (Fin 5)) :
      (∑ i ∈ s, starPlus (a i) (b i) (c i)) % 2 = s.card % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mod, odd_block, ih]
      omega
  have contradiction := parity Finset.univ
  rw [total] at contradiction
  norm_num at contradiction

#print axioms Conway99BlockParity.no_unmixed_star
end Conway99BlockParity

