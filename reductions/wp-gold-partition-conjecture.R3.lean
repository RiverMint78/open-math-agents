import OMAStatements.S_wp_gold_partition_conjecture

/-!
# Gold partitions via a branching condition on the cover graph

Start with an incomparable pair a,y having the same strict predecessors, oriented
by a weak majority. Move a up, keeping it incomparable with y and keeping the
weak majority. At a maximal such x, all covers of x incomparable with y follow
y by strict majority. Call these the blocking covers.

H1 is a local counting lemma of independent interest. When there is at most
one blocking cover, exchanging x and y gives either a tie or a bound on the
joint count for the two comparisons through y. It needs no majority assumptions.

H2 is the remaining open problem. Every admissible starting pair must now
lead to a fork of two distinct blocking covers. The two-event criterion in the
conclusion uses the larger minority count first, as in C. D. Long, Gold partitions
and balanced comparisons in partially ordered sets of width three, §2.2
(https://hexagonmath.org/2612.00793v1). No width bound is assumed here.
-/

namespace OMA.R_wp_gold_partition_conjecture_R3

open OMA.S_wp_gold_partition_conjecture

/-- A local bound when at most one upper cover can prevent the interchange. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (x y : α),
    ¬ x ≤ y → ¬ y ≤ x → (∀ z, z < y → z < x) →
    (∀ u v, x ⋖ u → x ⋖ v → ¬ y ≤ u → ¬ y ≤ v → u = v) →
    numExt α [(x,y)] ≤ numExt α [(y,x)] ∨
    ∃ u, x ⋖ u ∧ ¬ y ≤ u ∧ numExt α [(x,y), (y,u)] ≤ numExt α [(y,x)]

/-- Find two majority events with small intersection in the remaining class. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∃ a y : α, ¬ a ≤ y ∧ ¬ y ≤ a ∧ (∀ z, z < y ↔ z < a) ∧
      numExt α [(y,a)] ≤ numExt α [(a,y)]) →
    (∀ a y : α, ¬ a ≤ y → ¬ y ≤ a → (∀ z, z < y → z < a) →
      numExt α [(y,a)] ≤ numExt α [(a,y)] →
      ∃ x, a ≤ x ∧ ¬ x ≤ y ∧ ¬ y ≤ x ∧ numExt α [(y,x)] < numExt α [(x,y)] ∧
        (∀ z, x < z → ¬ y ≤ z → numExt α [(z,y)] < numExt α [(y,z)]) ∧
        ∃ u v, x ⋖ u ∧ x ⋖ v ∧ ¬ y ≤ u ∧ ¬ y ≤ v ∧ u ≠ v) →
    ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y,x)] ≤ numExt α [(x,y)] ∧
      numExt α [(v,u)] ≤ numExt α [(u,v)] ∧
      numExt α [(x,y),(u,v)] ≤ max (numExt α [(y,x)]) (numExt α [(v,u)])

variable {α : Type} [Fintype α] [PartialOrder α]

private theorem split (L : List (α × α)) {x y : α} (hne : x ≠ y) :
    numExt α L = numExt α ((x,y) :: L) + numExt α ((y,x) :: L) := by
  classical
  let W := {σ : α ≃ Fin (Fintype.card α) //
    (∀ a b, a < b → σ a < σ b) ∧ ∀ c ∈ L, σ c.1 < σ c.2}
  let p : W → Prop := fun σ => σ.val x < σ.val y
  have f : numExt α ((x,y) :: L) = Nat.card {σ : W // p σ} := by
    unfold numExt
    exact Nat.card_congr
      { toFun := fun ⟨σ,ho,hl⟩ => ⟨⟨σ,ho,fun c hc => hl c (by simp [hc])⟩,hl (x,y) (by simp)⟩
        invFun := fun ⟨⟨σ,ho,hl⟩,h⟩ => ⟨σ,ho,by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact h
          · exact hl c hc⟩
        left_inv := by rintro ⟨σ,ho,hl⟩; rfl
        right_inv := by rintro ⟨⟨σ,ho,hl⟩,h⟩; rfl }
  have g : numExt α ((y,x) :: L) = Nat.card {σ : W // ¬p σ} := by
    unfold numExt
    exact Nat.card_congr
      { toFun := fun ⟨σ,ho,hl⟩ => ⟨⟨σ,ho,fun c hc => hl c (by simp [hc])⟩,
          not_lt_of_ge (le_of_lt (hl (y,x) (by simp)))⟩
        invFun := fun ⟨⟨σ,ho,hl⟩,h⟩ => ⟨σ,ho,by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne hne.symm)
          · exact hl c hc⟩
        left_inv := by rintro ⟨σ,ho,hl⟩; rfl
        right_inv := by rintro ⟨⟨σ,ho,hl⟩,h⟩; rfl }
  rw [f,g, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p).symm

private theorem bound (p q : α × α) : numExt α [p,q] ≤ numExt α [p] := by
  unfold numExt
  apply Nat.card_le_card_of_injective (fun σ =>
    ⟨σ.val, σ.property.1, fun c hc => σ.property.2 c (by simp_all)⟩)
  intro a b he
  have ee := congrArg Subtype.val he
  exact Subtype.ext ee

private theorem flip (p q : α × α) : numExt α [p,q] = numExt α [q,p] := by
  unfold numExt
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  simp [and_comm]

private theorem gold {x y u v : α} (hne : x ≠ y)
    (hxy : numExt α [(y,x)] ≤ numExt α [(x,y)])
    (hvu : numExt α [(v,u)] ≤ numExt α [(y,x)])
    (hi : numExt α [(x,y),(u,v)] ≤ numExt α [(y,x)]) :
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
      numExt α [] ≥ numExt α [p] + numExt α [p,q] := by
  have h := split [] hne
  intro p hp q hq
  rcases List.mem_cons.mp hp with rfl | hp
  · simp at hq
    rcases hq with rfl | rfl
    · omega
    · rw [flip]
      have := bound (v,u) (x,y)
      omega
  · obtain rfl := List.mem_singleton.mp hp
    have := bound (y,x) q
    omega

private theorem start (hn : ∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a) :
    ∃ a y : α, ¬ a ≤ y ∧ ¬ y ≤ a ∧ (∀ z, z < y ↔ z < a) ∧
      numExt α [(y,a)] ≤ numExt α [(a,y)] := by
  let S : Set α := {a | ∃ b, ¬ a ≤ b ∧ ¬ b ≤ a}
  obtain ⟨a, ⟨b, hab, hba⟩, ha⟩ := (Set.toFinite S).exists_minimal hn
  let T : Set α := {y | ¬ a ≤ y ∧ ¬ y ≤ a}
  obtain ⟨y, ⟨hay, hya⟩, hy⟩ := (Set.toFinite T).exists_minimal ⟨b, hab, hba⟩
  have hd : ∀ z, z < y ↔ z < a := by
    intro z
    constructor
    · intro hz
      have ha' : ¬ a ≤ z := fun h => hay (h.trans hz.le)
      exact lt_of_le_not_ge (by
        by_contra h
        exact hz.not_ge (hy (show z ∈ T from ⟨ha', h⟩) hz.le)) ha'
    · intro hz
      have hy' : ¬ y ≤ z := fun h => hya (h.trans hz.le)
      exact lt_of_le_not_ge (by
        by_contra h
        exact hz.not_ge (ha (show z ∈ S from ⟨y, h, hy'⟩) hz.le)) hy'
  rcases le_total (numExt α [(y,a)]) (numExt α [(a,y)]) with h|h
  · exact ⟨a,y,hay,hya,hd,h⟩
  · exact ⟨y,a,hya,hay,fun z => (hd z).symm,h⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_gold_partition_conjecture.main := by
  classical
  intro swapCount forks α _ _ hn
  by_contra miss
  have large : ∀ x y u v : α, x ≠ y → u ≠ v →
      numExt α [(y,x)] ≤ numExt α [(x,y)] →
      numExt α [(v,u)] ≤ numExt α [(u,v)] →
      max (numExt α [(y,x)]) (numExt α [(v,u)]) < numExt α [(x,y),(u,v)] := by
    intro x y u v hxy huv hx hu
    by_contra! small
    apply miss
    rcases le_total (numExt α [(v,u)]) (numExt α [(y,x)]) with h | h
    · rw [max_eq_left h] at small
      exact ⟨x,y,u,v,hxy,huv,gold hxy hx h small⟩
    · rw [max_eq_right h, flip] at small
      exact ⟨u,v,x,y,huv,hxy,gold huv hu h small⟩
  have noTie : ∀ x y : α, ¬ x ≤ y → numExt α [(y,x)] ≤ numExt α [(x,y)] →
      numExt α [(y,x)] < numExt α [(x,y)] := by
    intro x y h hle
    have ne : x ≠ y := fun e => h e.le
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (large x y x y ne ne hle hle))
      (bound _ _)
  apply (show ¬ (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y,x)] ≤ numExt α [(x,y)] ∧
      numExt α [(v,u)] ≤ numExt α [(u,v)] ∧
      numExt α [(x,y),(u,v)] ≤ max (numExt α [(y,x)]) (numExt α [(v,u)])) from by
        rintro ⟨x,y,u,v,hxy,huv,hx,hu,h⟩
        exact (large x y u v hxy huv hx hu).not_ge h)
  apply forks α (start hn)
  intro a y hay hya hd hw
  let S : Set α := {x | a ≤ x ∧ ¬ x ≤ y ∧ ¬ y ≤ x ∧
    numExt α [(y,x)] ≤ numExt α [(x,y)]}
  obtain ⟨x, ⟨hax, hxy, hyx, hle⟩, hmax⟩ :=
    (Set.toFinite S).exists_maximal ⟨a, le_rfl, hay, hya, hw⟩
  have past : ∀ z, x < z → ¬ y ≤ z → numExt α [(z,y)] < numExt α [(y,z)] := by
    intro z hxz hyz
    by_contra! hz
    exact hxz.not_ge (hmax (show z ∈ S from ⟨hax.trans hxz.le,
      fun h => hxy (hxz.le.trans h), hyz, hz⟩) hxz.le)
  have strict := noTie x y hxy hle
  refine ⟨x,hax,hxy,hyx,strict,past,?_⟩
  by_contra noFork
  have one : ∀ u v, x ⋖ u → x ⋖ v → ¬ y ≤ u → ¬ y ≤ v → u = v :=
    fun u v hu hv hyu hyv => by
      by_contra h
      exact noFork ⟨u,v,hu,hv,hyu,hyv,h⟩
  rcases swapCount α x y hxy hyx (fun z h => (hd z h).trans_le hax) one with h | ⟨u,hu,hyu,h⟩
  · exact strict.not_ge h
  · have big := large x y y u (fun e => hxy e.le) (fun e => hyu e.le)
      hle (past u hu.lt hyu).le
    exact big.not_ge (h.trans (le_max_left _ _))

end OMA.R_wp_gold_partition_conjecture_R3
