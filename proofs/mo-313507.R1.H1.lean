import OMAReductions.R_mo_313507_R1

/-!
The selection follows the transfinite argument of Rałowski and Żeberski,
*Complete nonmeasurability in regular families*, Theorem 3.1.
The point-countable bound works for initial segments of any cardinality below the continuum.
-/

namespace OMA.P_mo_313507_R1_H1

open Set Cardinal
open scoped Cardinal

private def Admissible {X K J : Type} [LT J] (F : K → Set X) (T : J → Set X)
    (j : J) (earlier : ∀ i : J, i < j → K × X) (chosen : K × X) : Prop :=
  (T j ∩ F chosen.1).Nonempty ∧
  chosen.2 ∈ T j ∧ chosen.2 ∉ F chosen.1 ∧
  ∀ (i : J) (hi : i < j),
    (earlier i hi).2 ∉ F chosen.1 ∧ chosen.2 ∉ F (earlier i hi).1

private theorem exists_admissible {X K J : Type} [Preorder J] (F : K → Set X) (T : J → Set X)
    (cover : ∀ x, ∃ k, x ∈ F k) (pointCountable : ∀ x, {k | x ∈ F k}.Countable)
    (j : J) (smallInitial : #(Set.Iio j) < 𝔠)
    (avoid : ∀ c : Set K, #c < 𝔠 → ∃ x ∈ T j, ∀ k ∈ c, x ∉ F k)
    (earlier : ∀ i : J, i < j → K × X) :
    ∃ chosen, Admissible F T j earlier chosen := by
  let forbidden (i : Set.Iio j) : Set K := {k | (earlier i.1 i.2).2 ∈ F k}
  have hForbidden : #(⋃ i, forbidden i) < 𝔠 := by
    calc
      #(⋃ i, forbidden i) ≤ Cardinal.sum (fun i => #(forbidden i)) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Set.Iio j => ℵ₀) :=
        Cardinal.sum_le_sum _ _ fun i => (pointCountable (earlier i.1 i.2).2).le_aleph0
      _ = #(Set.Iio j) * ℵ₀ := Cardinal.sum_const' _ _
      _ < 𝔠 := Cardinal.mul_lt_of_lt aleph0_le_continuum smallInitial aleph0_lt_continuum
  obtain ⟨x, hx, hxAvoid⟩ := avoid _ hForbidden
  obtain ⟨k, hxk⟩ := cover x
  let previous : Set K := Set.range (fun i : Set.Iio j => (earlier i.1 i.2).1)
  have hPrevious : #previous < 𝔠 := Cardinal.mk_range_le.trans_lt smallInitial
  have hSelected : #(previous ∪ {k} : Set K) < 𝔠 := by
    refine (Cardinal.mk_union_le previous {k}).trans_lt ?_
    rw [Cardinal.mk_singleton]
    exact Cardinal.add_one_lt_of_lt aleph0_le_continuum hPrevious
  obtain ⟨y, hy, hyAvoid⟩ := avoid _ hSelected
  refine ⟨(k, y), ⟨x, hx, hxk⟩, hy, hyAvoid k (Or.inr rfl), ?_⟩
  intro i hi
  refine ⟨fun hyik => hxAvoid k ?_ hxk, hyAvoid _ (Or.inl ⟨⟨i, hi⟩, rfl⟩)⟩
  exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hyik⟩

end OMA.P_mo_313507_R1_H1

open Set Cardinal OMA.P_mo_313507_R1_H1
open scoped Cardinal

theorem OMA.solution : OMA.R_mo_313507_R1.H1 := by
  classical
  intro X K J _ _ smallInitial F T cover pointCountable avoid
  let chooseStep (j : J) (earlier : ∀ i : J, i < j → K × X) : K × X :=
    Classical.choose (exists_admissible F T cover pointCountable j (smallInitial j)
      (avoid j) earlier)
  let chosen (j : J) : K × X := WellFoundedLT.fix chooseStep j
  have hChosen (j : J) : Admissible F T j (fun i _ => chosen i) (chosen j) := by
    have eq : chosen j = chooseStep j (fun i _ => chosen i) :=
      WellFoundedLT.fix_eq chooseStep j
    rw [eq]
    exact Classical.choose_spec
      (exists_admissible F T cover pointCountable j (smallInitial j) (avoid j)
        (fun i _ => chosen i))
  refine ⟨Set.range (fun j => (chosen j).1), ?_⟩
  intro j
  obtain ⟨⟨x, hx, hxCover⟩, hy, hyOwn, hyOther⟩ := hChosen j
  refine ⟨⟨x, hx, Set.mem_iUnion.mpr
    ⟨(chosen j).1, Set.mem_iUnion.mpr ⟨⟨j, rfl⟩, hxCover⟩⟩⟩,
    ⟨(chosen j).2, hy, ?_⟩⟩
  intro h
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
  obtain ⟨⟨i, rfl⟩, hyi⟩ := Set.mem_iUnion.mp hk
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hyOther i hij).2 hyi
  · subst i
    exact hyOwn hyi
  · exact ((hChosen i).2.2.2 j hji).1 hyi
