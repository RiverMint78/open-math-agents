import OMAReductions.R_mo_194281_R1

open Set
open OMA.S_mo_194281

namespace CountableBoxRefinement

abbrev Point := ℕ → WithTop ℕ

def cell (m : ℕ) (x : WithTop ℕ) : Set (WithTop ℕ) :=
  if (m : WithTop ℕ) ≤ x then Ici (m : WithTop ℕ) else {x}

theorem mem_cell (m : ℕ) (x : WithTop ℕ) : x ∈ cell m x := by
  classical
  unfold cell
  split_ifs with h
  · exact h
  · exact mem_singleton _

theorem cell_eq_of_mem {m : ℕ} {x y : WithTop ℕ} (hy : y ∈ cell m x) :
    cell m y = cell m x := by
  classical
  by_cases h : (m : WithTop ℕ) ≤ x
  · have h' : (m : WithTop ℕ) ≤ y := by simpa only [cell, if_pos h, mem_Ici] using hy
    simp only [cell, if_pos h, if_pos h']
  · have h' : y = x := by simpa only [cell, if_neg h, mem_singleton_iff] using hy
    subst y
    rfl

theorem cell_basic (m : ℕ) (x : WithTop ℕ) : IsBasic (cell m x) := by
  classical
  by_cases h : (m : WithTop ℕ) ≤ x
  · exact Or.inr ⟨m, if_pos h⟩
  · have hx : x ≠ ⊤ := fun he => h (he ▸ le_top)
    obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp hx
    exact Or.inl ⟨n, if_neg h⟩

/-- A high enough cutoff makes membership in each given basic set constant
on every cell of the cutoff partition. -/
theorem cutoff_of_basic {U : Set (WithTop ℕ)} (hU : IsBasic U) :
    ∃ t : ℕ, ∀ m : ℕ, t ≤ m → ∀ x y : WithTop ℕ,
      y ∈ cell m x → (x ∈ U ↔ y ∈ U) := by
  classical
  rcases hU with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · refine ⟨n+1, fun m hm x y hy => ?_⟩
    by_cases hx : (m : WithTop ℕ) ≤ x
    · have hy' : (m : WithTop ℕ) ≤ y := by simpa only [cell, if_pos hx, mem_Ici] using hy
      have hnm : (n : WithTop ℕ) < (m : WithTop ℕ) := WithTop.coe_lt_coe.mpr hm
      have hnx : x ≠ (n : WithTop ℕ) := (hnm.trans_le hx).ne'
      have hny : y ≠ (n : WithTop ℕ) := (hnm.trans_le hy').ne'
      simp only [mem_singleton_iff, hnx, hny]
    · have he : y = x := by simpa only [cell, if_neg hx, mem_singleton_iff] using hy
      rw [he]
  · refine ⟨n, fun m hm x y hy => ?_⟩
    by_cases hx : (m : WithTop ℕ) ≤ x
    · have hy' : (m : WithTop ℕ) ≤ y := by simpa only [cell, if_pos hx, mem_Ici] using hy
      have hnm : (n : WithTop ℕ) ≤ (m : WithTop ℕ) := WithTop.coe_le_coe.mpr hm
      exact iff_of_true (hnm.trans hx) (hnm.trans hy')
    · have he : y = x := by simpa only [cell, if_neg hx, mem_singleton_iff] using hy
      rw [he]

/-- Take a common coordinate cutoff for the first k+1 boxes. Use the
least cover index at each point to select the resulting partition cell. -/
theorem countable_cover : OMA.R_mo_194281_R1.H1 := by
  classical
  intro C hcount hbasic hcover
  have hne : C.Nonempty := by
    let x : Point := fun _ => ⊤
    have hx : x ∈ ⋃₀ C := hcover ▸ mem_univ x
    obtain ⟨B, hB, _⟩ := mem_sUnion.mp hx
    exact ⟨B, hB⟩
  obtain ⟨B,hB⟩ := hcount.exists_eq_range hne
  have hB_in (n : ℕ) : B n ∈ C := by rw [hB]; exact mem_range_self n
  choose U hU heq using fun n => hbasic (B n) (hB_in n)
  choose T hT using fun n i => cutoff_of_basic (hU n i)
  let cutoff (n i : ℕ) : ℕ := (Finset.range (n+1)).sup (fun k => T k i)
  have cutoff_le (k n i : ℕ) (hk : k ≤ n) : T k i ≤ cutoff n i := by
    exact Finset.le_sup (f := fun j => T j i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  let P (n : ℕ) (x : Point) : Set Point := Set.pi univ (fun i => cell (cutoff n i) (x i))
  have self (n : ℕ) (x : Point) : x ∈ P n x := by
    exact mem_pi.mpr (fun i _ => mem_cell _ _)
  have st (n : ℕ) (x y : Point) (hy : y ∈ P n x) : P n y = P n x := by
    dsimp only [P]
    congr 1
    funext i
    exact cell_eq_of_mem ((mem_pi.mp hy) i (mem_univ i))
  have constMem {k n : ℕ} (hk : k ≤ n) {x y : Point} (hy : y ∈ P n x) :
      x ∈ B k ↔ y ∈ B k := by
    rw [heq k]
    simp only [mem_pi, mem_univ, forall_const]
    exact forall_congr' fun i => hT k i _ (cutoff_le k n i hk) _ _
      (mem_pi.mp hy i (mem_univ i))
  have anyCover (x : Point) : ∃ n : ℕ, x ∈ B n := by
    obtain ⟨b, hb, hx⟩ := mem_sUnion.mp (hcover ▸ mem_univ x)
    obtain ⟨n, rfl⟩ := mem_range.mp (hB ▸ hb)
    exact ⟨n, hx⟩
  let index (x : Point) : ℕ := Nat.find (anyCover x)
  have hIndex (x : Point) : x ∈ B (index x) := Nat.find_spec (anyCover x)
  have psub (x : Point) : P (index x) x ⊆ B (index x) :=
    fun _ hy => (constMem le_rfl hy).mp (hIndex x)
  have index_eq {x y : Point} (hy : y ∈ P (index x) x) : index y = index x := by
    apply le_antisymm (Nat.find_min' (anyCover y) (psub x hy))
    by_contra! hn
    exact (Nat.find_min (anyCover x) hn) ((constMem hn.le hy).mpr (hIndex y))
  let D : Set (Set Point) := range (fun x => P (index x) x)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · rintro b ⟨x, rfl⟩
    exact ⟨fun i => cell (cutoff (index x) i) (x i), fun i => cell_basic _ _, rfl⟩
  · apply eq_univ_of_forall
    intro x
    exact mem_sUnion.mpr ⟨P (index x) x, mem_range_self x, self _ _⟩
  · rintro b ⟨x,rfl⟩
    exact ⟨B (index x), hB_in _, psub x⟩
  · rintro a ⟨x,rfl⟩ b ⟨y,rfl⟩ hne
    apply disjoint_left.mpr
    intro z hzx hzy
    have hix := index_eq hzx
    have hiy := index_eq hzy
    apply hne
    calc
      _ = P (index z) z := by rw [hix, st _ _ _ hzx]
      _ = _ := by rw [hiy, st _ _ _ hzy]

end CountableBoxRefinement

theorem OMA.solution : OMA.R_mo_194281_R1.H1 :=
  CountableBoxRefinement.countable_cover
