import OMAReductions.R_wp_gold_partition_conjecture_R3

/-!
# Exchanging two ranks when there is at most one blocking cover

With D(y) contained in D(x), the only obstruction to swapping x before y
to y before x is a successor of x between them. It suffices to test upper
covers. In the one-cover case we count just those extensions in which
y precedes that cover. The swap need not be onto.
-/

open OMA.S_wp_gold_partition_conjecture

namespace GoldExchange

variable {α : Type} [Fintype α] [PartialOrder α]

/-- Extra comparisons may force the required ordering of all successors. -/
private theorem exchange {x y : α} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (down : ∀ z, z < y → z < x) (L : List (α × α))
    (up : ∀ σ : α ≃ Fin (Fintype.card α),
      (∀ a b, a < b → σ a < σ b) → (∀ c ∈ L, σ c.1 < σ c.2) →
      ∀ z, x < z → σ y < σ z) :
    numExt α ((x,y) :: L) ≤ numExt α [(y,x)] := by
  classical
  have preserve (σ : α ≃ Fin (Fintype.card α)) (ho : ∀ a b, a < b → σ a < σ b)
      (hs : σ x < σ y) (hl : ∀ c ∈ L, σ c.1 < σ c.2) :
      ∀ a b, a < b → σ (Equiv.swap x y a) < σ (Equiv.swap x y b) := by
    intro a b hab
    by_cases ax : a = x
    · subst a
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne'
        (show b ≠ y from fun e => hxy (hab.le.trans e.le))]
      exact up σ ho hl b hab
    by_cases ay : a = y
    · subst a
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (show b ≠ x from fun e => hyx (hab.le.trans e.le)) hab.ne']
      exact hs.trans (ho y b hab)
    rw [Equiv.swap_apply_of_ne_of_ne ax ay]
    by_cases bx : b = x
    · subst b
      rw [Equiv.swap_apply_left]
      exact (ho a x hab).trans hs
    by_cases by' : b = y
    · subst b
      rw [Equiv.swap_apply_right]
      exact ho a x (down a hab)
    rw [Equiv.swap_apply_of_ne_of_ne bx by']
    exact ho a b hab
  unfold numExt
  refine Nat.card_le_card_of_injective (fun σ =>
    ⟨(Equiv.swap x y).trans σ.val, ?_, ?_⟩) ?_
  · apply preserve σ.val σ.property.1 (σ.property.2 (x,y) (by simp))
    exact fun c hc => σ.property.2 c (List.mem_cons_of_mem _ hc)
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    simpa using σ.property.2 (x,y) (by simp)
  · intro σ τ h
    apply Subtype.ext
    have e : (Equiv.swap x y).trans σ.val = (Equiv.swap x y).trans τ.val :=
      by
        have hh := congrArg Subtype.val h
        exact hh
    apply Equiv.ext
    intro z
    simpa using congrArg (fun f : α ≃ Fin (Fintype.card α) => f (Equiv.swap x y z)) e

theorem single_cover : OMA.R_wp_gold_partition_conjecture_R3.H1 := by
  intro α _ _ x y hxy hyx down unique
  by_cases has : ∃ u, x ⋖ u ∧ ¬ y ≤ u
  · obtain ⟨u, hu, hyu⟩ := has
    refine Or.inr ⟨u,hu,hyu,exchange hxy hyx down [(y,u)] ?_⟩
    intro σ ho hl z hz
    obtain ⟨v,hv,hvz⟩ := exists_covBy_le_of_lt hz
    by_cases hyv : y ≤ v
    · have hne : y ≠ v := fun e => hxy (hv.lt.le.trans e.ge)
      exact ho y z ((lt_of_le_of_ne hyv hne).trans_le hvz)
    · have huz := (unique u v hu hv hyu hyv).le.trans hvz
      have h : σ y < σ u := hl (y,u) (by simp)
      rcases huz.eq_or_lt with rfl | huz
      · exact h
      · exact h.trans (ho _ _ huz)
  · apply Or.inl
    refine exchange hxy hyx down [] ?_
    intro σ ho _ z hz
    obtain ⟨v,hv,hvz⟩ := exists_covBy_le_of_lt hz
    have hyv : y ≤ v := by
      by_contra hn
      exact has ⟨v,hv,hn⟩
    have hne : y ≠ v := fun e => hxy (hv.lt.le.trans e.ge)
    exact ho y z ((lt_of_le_of_ne hyv hne).trans_le hvz)

end GoldExchange

theorem OMA.solution : OMA.R_wp_gold_partition_conjecture_R3.H1 := by
  exact GoldExchange.single_cover
