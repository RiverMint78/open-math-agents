import OMAReductions.R_mo_490051_R1
import Mathlib

-- Credit: @RiverMint78

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  rintro n F _ _ hunion ⟨B, hB, k, hkB, hdisj⟩
  refine ⟨k, ?_⟩
  let S0 := F.filter (fun A => k ∉ A)
  let S1 := F.filter (fun A => k ∈ A)
  let f : Finset (Fin n) → Finset (Fin n) := fun A => A ∪ B
  have hsub : S0.image f ⊆ S1 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
    exact Finset.mem_filter.mpr ⟨hunion A (Finset.mem_filter.mp hA).1 B hB, Finset.mem_union_right A hkB⟩
  have hinj : ∀ A1 ∈ S0, ∀ A2 ∈ S0, f A1 = f A2 → A1 = A2 := by
    intro A1 hA1 A2 hA2 heq
    have d1 : Disjoint A1 B := hdisj A1 (Finset.mem_filter.mp hA1).1 (Finset.mem_filter.mp hA1).2
    have d2 : Disjoint A2 B := hdisj A2 (Finset.mem_filter.mp hA2).1 (Finset.mem_filter.mp hA2).2
    have heq' : A1 ∪ B = A2 ∪ B := heq
    ext x
    constructor
    · intro hx
      have hxB : x ∉ B := Finset.disjoint_left.mp d1 hx
      have hxu : x ∈ A2 ∪ B := by rw [← heq']; exact Finset.mem_union_left B hx
      exact (Finset.mem_union.mp hxu).resolve_right hxB
    · intro hx
      have hxB : x ∉ B := Finset.disjoint_left.mp d2 hx
      have hxu : x ∈ A1 ∪ B := by rw [heq']; exact Finset.mem_union_left B hx
      exact (Finset.mem_union.mp hxu).resolve_right hxB
  calc
    ∑ A ∈ S0, (A.card + 1)
      ≤ ∑ A ∈ S0, (f A).card := by
        apply Finset.sum_le_sum
        intro A hA
        have d : Disjoint A B := hdisj A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
        have hBpos : 1 ≤ B.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨k, hkB⟩)
        rw [show (f A).card = A.card + B.card from Finset.card_union_of_disjoint d]
        exact Nat.add_le_add_left hBpos A.card
    _ = ∑ C ∈ S0.image f, C.card := (Finset.sum_image hinj).symm
    _ ≤ ∑ C ∈ S1, C.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
