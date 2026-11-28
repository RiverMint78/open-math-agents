import OMAStatements.S_mo_472264

open Module
universe u v

private theorem counterexample :
    ¬ (type_of% @OMA.S_mo_472264.main.{u, v}) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  -- Lifting preserves the extension degree in the universes of the statement.
  let K := ULift.{u} (ZMod 2)
  let L := ULift.{v} (GaloisField 2 5)
  let : Algebra K L := ULift.algebra' (ZMod 2) L
  have hdim : finrank K L = 5 := by
    calc
      finrank K L = finrank (ZMod 2) (GaloisField 2 5) :=
        Algebra.finrank_eq_of_equiv_equiv ULift.ringEquiv ULift.ringEquiv rfl
      _ = 5 := GaloisField.finrank 2 (by decide)
  let basis : Basis (Fin 5) K L := finBasisOfFinrankEq K L hdim
  let vectors : Fin 4 → L := fun i => basis i.castSucc
  let A : Submodule K L := Submodule.span K (Set.range vectors)
  have hli : LinearIndependent K vectors :=
    basis.linearIndependent.comp _ (Fin.castSucc_injective 4)
  have hA : finrank K A = 4 := by
    simpa [A] using finrank_span_eq_card hli
  have hM (M : IntermediateField K L) : M = ⊥ ∨ M = ⊤ := by
    have hd : finrank K M ∣ 5 :=
      ⟨finrank M L, hdim.symm.trans (finrank_mul_finrank K M L).symm⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hd with hone | hfive
    · exact Or.inl (IntermediateField.finrank_eq_one_iff.mp hone)
    · right
      apply IntermediateField.eq_of_le_of_finrank_le le_top
      simp [hdim, hfive]
  have impossible := h K L A A (by omega) (by omega) (by
    intro a b M hbot htop _
    exact ((hM M).elim hbot htop).elim)
  have hbound := Submodule.finrank_le (A * A)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472264.main) := counterexample
