import Conway99.TriangleMixing

/-! Finite and combinatorial steps in the five-mixed-block lower bound. -/

namespace Conway99TriangleFive

open Conway99TriangleMixing

private theorem mates_choose_one (s : Fin 6 → Bool) (x : Signed) :
    pairSum s x (flip x) = 1 := by
  rcases x with ⟨i, b⟩
  cases hs : s i <;> cases b <;> simp [pairSum, selected, Conway99TriangleMixing.flip, hs]

/-- Balanced transport in both other fibers contradicts the endpoint parity. -/
theorem no_good_endpoint {α : Type} (p : α ≃ α) (la lb lc : α ≃ Signed) (i : α)
    (back : p.symm i = mate lb (mate la i))
    (forward : p i = mate lc (mate la i))
    (odd : ∀ s t, (pairSum s (lb (mate la i)) (lb (p.symm i)) +
        pairSum t (lc (mate la i)) (lc (p i))) % 2 = 1) : False := by
  have parity := odd (fun _ => false) (fun _ => false)
  rw [back, forward] at parity
  simp only [mate, Equiv.apply_symm_apply, mates_choose_one] at parity
  omega

abbrev MatchingTable := Fin 2 → Fin 2 → Bool

def bit (p : MatchingTable) (i j : Fin 2) : ℤ := if p i j then 1 else 0

def isPartialMatching (p : MatchingTable) : Prop :=
  (bit p 0 0 + bit p 0 1 ≤ 1) ∧ (bit p 1 0 + bit p 1 1 ≤ 1) ∧
  (bit p 0 0 + bit p 1 0 ≤ 1) ∧ (bit p 0 1 + bit p 1 1 ≤ 1)

instance (p : MatchingTable) : Decidable (isPartialMatching p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def mass (p : MatchingTable) : ℤ :=
  bit p 0 0 + bit p 0 1 + bit p 1 0 + bit p 1 1

def farCount (p t : MatchingTable) (i j : Fin 2) : ℤ :=
  2 - mass p + bit p (1 - i) (1 - j) - bit t i j

def balanced (p t : MatchingTable) : Prop :=
  (∀ i j, 0 ≤ farCount p t i j) ∧
  (∀ i, (farCount p t i 0 + farCount p t i 1) % 2 = 0) ∧
  (∀ j, (farCount p t 0 j + farCount p t 1 j) % 2 = 0)

instance (p t : MatchingTable) : Decidable (balanced p t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A whole-block contribution to this two-by-two table forces two-step
transport to equal the conjugate of direct transport by the mate maps. -/
theorem forced_transport : ∀ p t : MatchingTable,
    isPartialMatching p → isPartialMatching t → mass p = mass t → balanced p t →
    ∀ i j, t i j = p (1 - i) (1 - j) := by
  decide +kernel

/-- Two rows through a leaf cannot have disjoint mate-label duads if their
odd multiplicities are supported on the two matching images. -/
theorem leaf_duads_intersect {ι : Type} [DecidableEq ι] (a b : Finset ι)
    (p q : ι) (ha : a.card = 2) (hb : b.card = 2)
    (h : ∀ x, ((if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0)) % 2 =
              ((if x = p then 1 else 0) + (if x = q then 1 else 0)) % 2) :
    (a ∩ b).Nonempty := by
  by_contra hempty
  have he : a ∩ b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hc : (a ∪ b).card = 4 := by
    have heq := Finset.card_union_add_card_inter a b
    rw [he, Finset.card_empty, add_zero, ha, hb] at heq
    exact heq
  have hs : a ∪ b ⊆ {p, q} := by
    intro x hx
    by_contra hn
    have hp : x ≠ p := fun hp => hn (by simp [hp])
    have hq : x ≠ q := fun hq => hn (by simp [hq])
    have hz := h x
    have hnot : ¬ (x ∈ a ∧ x ∈ b) := by
      intro hab
      have hx_inter : x ∈ a ∩ b := Finset.mem_inter.mpr hab
      simp [he] at hx_inter
    simp only [Finset.mem_union] at hx
    rcases hx with hxa | hxb
    · have hnb : x ∉ b := fun hxb => hnot ⟨hxa, hxb⟩
      simp [hxa, hnb, hp, hq] at hz
    · have hna : x ∉ a := fun hxa => hnot ⟨hxa, hxb⟩
      simp [hna, hxb, hp, hq] at hz
  have hbound := Finset.card_le_card hs
  have htwo : ({p, q} : Finset ι).card ≤ 2 := by
    have hpair := Finset.card_insert_le (a := p) (s := {q})
    simpa using hpair
  omega

/-- Two groups with residue two consume both direct and both indirect
incidences of the source mate group. -/
theorem two_columns (d₁ d₂ t₁ t₂ : ℕ) (hd : d₁ + d₂ ≤ 2) (ht : t₁ + t₂ ≤ 2)
    (h₁ : ((d₁ : ℤ) - t₁) % 4 = 2) (h₂ : ((d₂ : ℤ) - t₂) % 4 = 2) :
    (d₁ = 2 ∧ d₂ = 0 ∧ t₁ = 0 ∧ t₂ = 2) ∨
    (d₁ = 0 ∧ d₂ = 2 ∧ t₁ = 2 ∧ t₂ = 0) := by omega

/-- When a mate group sends both direct edges to another, its total far
incidence is at most two. -/
theorem cap_at_two_direct (c r d t : ℕ) (h : c + 3 * d + t = 8)
    (hr : r ≤ c) (hd : d = 2) : r ≤ 2 := by omega

/-- The matching on a full pair of mate pairs is invariant under flipping
both sets of endpoints. -/
theorem full_flip : ∀ p : MatchingTable, isPartialMatching p → mass p = 2 →
    ∀ i j, p i j = p (1 - i) (1 - j) := by
  decide +kernel

/-- Normalize the two direct matchings from the first fiber to the identity.
If its two linked center triangles force a leaf mate in the third fiber,
both endpoints of the other center group map into that same leaf group. -/
theorem triangle_mates {α : Type} (p : α ≃ α) (la lb lc : α ≃ Signed) (i : α)
    (mates : mate la i = mate lb i)
    (first : p i = i) (second : p (mate la i) = mate la i)
    (transport : p i = mate lc (mate la i)) :
    p (mate lb i) = mate lc (p i) := by
  have hmate : mate lc i = mate la i := by
    have h := congrArg (mate lc) (first.symm.trans transport)
    simpa [mate] using h
  rw [← mates, second, first, hmate]

#print axioms no_good_endpoint
#print axioms forced_transport
#print axioms leaf_duads_intersect
#print axioms two_columns
#print axioms cap_at_two_direct
#print axioms full_flip
#print axioms triangle_mates

end Conway99TriangleFive
