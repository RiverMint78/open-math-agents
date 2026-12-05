import OMAStatements.S_mo_514726

/-!
# MO 514726: reduce to certificates in minimal simple quotients and lifting

Every finite nonsolvable group has a minimal nonsolvable subgroup. Its Frattini
subgroup is nilpotent and contains every solvable normal subgroup. The quotient
is simple and its proper subgroups are solvable. A witness in the subgroup
gives a witness in the ambient group.

H1 supplies a conjugacy triple in each such quotient together with a right-ideal
identity in its integral group ring. H2 lifts any triple with this identity
through a finite nilpotent kernel.
-/

namespace OMA.R_mo_514726_R1

open scoped commutatorElement
open Subgroup OMA.S_mo_514726

theorem exists_minimalNonsolvable_subgroup {G : Type*} [Group G] [Finite G]
    (hn : ¬ Group.IsSolvable G) : ∃ H : Subgroup G, (¬ Group.IsSolvable H ∧ ∀ K : Subgroup H, K ≠ ⊤ → Group.IsSolvable K) := by
  have htop : ¬ Group.IsSolvable (⊤ : Subgroup G) := by
    intro h
    let : Group.IsSolvable (⊤ : Subgroup G) := h
    exact hn (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
      (MonoidHom.range_eq_top.mp (range_subtype ⊤)))
  obtain ⟨H, hH⟩ := exists_minimal_of_wellFoundedLT
    (fun H : Subgroup G => ¬ Group.IsSolvable H) ⟨⊤, htop⟩
  refine ⟨H, hH.1, fun K hk => ?_⟩
  have hlt : K.map H.subtype < H := by
    calc
      K.map H.subtype < (⊤ : Subgroup H).map H.subtype :=
        map_subtype_lt_map_subtype.mpr (lt_top_iff_ne_top.mpr hk)
      _ = H := by rw [← H.subtype.range_eq_map, H.range_subtype]
  have hsol : Group.IsSolvable (K.map H.subtype) := by
    by_contra hns
    exact hlt.not_ge (hH.2 hns hlt.le)
  let : Group.IsSolvable (K.map H.subtype) := hsol
  exact Group.isSolvable_of_isSolvable_injective
    (f := (K.equivMapOfInjective H.subtype H.subtype_injective).toMonoidHom)
    (K.equivMapOfInjective H.subtype H.subtype_injective).injective

theorem solvable_normal_le_frattini {G : Type*} [Group G]
    (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    N ≤ frattini G := by
  rw [frattini, Order.radical]
  refine le_iInf fun M => le_iInf fun hM => ?_
  by_contra hNM
  have hsup : M ⊔ N = ⊤ := hM.2 _ (left_lt_sup.mpr hNM)
  let π := QuotientGroup.mk' N
  have hNm : N.map π = ⊥ := (map_eq_bot_iff (f := π) N).2 (by simp [π])
  have hMm : M.map π = ⊤ := by
    have he := congrArg (map π) hsup
    rw [Subgroup.map_sup, hNm, sup_bot_eq,
      map_top_of_surjective π (QuotientGroup.mk'_surjective N)] at he
    exact he
  let : Group.IsSolvable M := hG.2 M hM.1
  let : Group.IsSolvable (M.map π) :=
    Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective π M)
  have : Group.IsSolvable (⊤ : Subgroup (G ⧸ N)) :=
    hMm ▸ inferInstanceAs (Group.IsSolvable (M.map π))
  have hQ : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective
    (f := (⊤ : Subgroup (G ⧸ N)).subtype) (MonoidHom.range_eq_top.mp (range_subtype ⊤))
  exact hG.1 ((Group.isSolvable_iff_subgroup_quotient N).2 ⟨inferInstance, hQ⟩)

theorem minimalNonsolvable_perfect {G : Type*} [Group G] (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) :
    Group.IsPerfect G := by
  refine ⟨?_⟩
  by_contra h
  exact hG.1 ((Group.isSolvable_iff_subgroup_quotient (commutator G)).2
    ⟨hG.2 _ h, inferInstanceAs (Group.IsSolvable (Abelianization G))⟩)

theorem minimalNonsolvable_quotient {G : Type*} [Group G]
    (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    (¬ Group.IsSolvable (G ⧸ N) ∧ ∀ K : Subgroup (G ⧸ N), K ≠ ⊤ → Group.IsSolvable K) := by
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  refine ⟨fun hs => hG.1 ((Group.isSolvable_iff_subgroup_quotient N).2 ⟨inferInstance, hs⟩),
    fun K hK => ?_⟩
  have hproper : K.comap π ≠ ⊤ := by
    rw [← comap_top π]
    exact fun he => hK (comap_injective hπ he)
  let : Group.IsSolvable (K.comap π) := hG.2 _ hproper
  have he : (K.comap π).map π = K := map_comap_eq_self_of_surjective hπ K
  rw [← he]
  exact Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective π (K.comap π))

theorem minimalNonsolvable_frattini_quotient {G : Type*} [Group G] [Finite G]
    (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) :
    IsSimpleGroup (G ⧸ frattini G) ∧ (¬ Group.IsSolvable (G ⧸ frattini G) ∧ ∀ K : Subgroup (G ⧸ frattini G), K ≠ ⊤ → Group.IsSolvable K) := by
  let N := frattini G
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let : Group.IsNilpotent N := frattini_nilpotent (G := G)
  have hQuot : (¬ Group.IsSolvable (G ⧸ N) ∧ ∀ K : Subgroup (G ⧸ N), K ≠ ⊤ → Group.IsSolvable K) := minimalNonsolvable_quotient hG N
  have : Nontrivial (G ⧸ N) := by
    by_contra h
    let : Subsingleton (G ⧸ N) := not_nontrivial_iff_subsingleton.mp h
    exact hQuot.1 inferInstance
  refine ⟨⟨fun K hK => ?_⟩, hQuot⟩
  by_cases h : K = ⊤
  · exact Or.inr h
  · have hproper : K.comap π ≠ ⊤ := by
      rw [← comap_top π]
      exact fun he => h (comap_injective hπ he)
    let : (K.comap π).Normal := hK.comap π
    let : Group.IsSolvable (K.comap π) := hG.2 _ hproper
    have hle : K.comap π ≤ N := solvable_normal_le_frattini hG _
    apply Or.inl
    apply comap_injective hπ
    rw [MonoidHom.comap_bot, show π.ker = N from QuotientGroup.ker_mk' N]
    exact le_antisymm hle (QuotientGroup.le_comap_mk' N K)

/-- The Frattini subgroup is solvable and contains every solvable normal subgroup. -/
theorem minimalNonsolvable_frattini_is_largest_solvable_normal
    {G : Type*} [Group G] [Finite G] (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) :
    IsGreatest {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} (frattini G) := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  intro N hN
  have h : N.Normal ∧ Group.IsSolvable N := hN
  let : N.Normal := h.1
  let : Group.IsSolvable N := h.2
  exact solvable_normal_le_frattini hG N

private theorem hasWitness_of_injective {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (h : HasWitness A) : HasWitness B := by
  obtain ⟨x, y, hx, hy, hxy, hw⟩ := h
  have hnot {v : A} (hv : v ≠ 1) : f v ≠ 1 :=
    fun e => hv (hf (e.trans (map_one f).symm))
  have hmap {u v : A} (hc : IsConj u v) : IsConj (f u) (f v) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨f g, by simpa only [map_mul, map_inv] using congrArg f hg⟩
  refine ⟨f x, f y, hnot hx, hnot hy, hmap hxy, ?_⟩
  simpa only [map_mul, map_inv] using hmap hw

/-- Each finite minimal nonsolvable simple group has a conjugacy triple
whose three coefficient elements generate the unit right ideal. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → ¬ Group.IsSolvable S →
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
    ∃ x z t : S, x ≠ 1 ∧
      let y := z * x * z⁻¹
      let w := x * y * x⁻¹ * y⁻¹
      w = t * x * t⁻¹ ∧
        let j := MonoidAlgebra.of ℤ S
        let P := 1 - j (x * y * x⁻¹) + (j x - j w) * j z - j t
        let Q := (j x - j w) * (1 - j y)
        let R := j w - 1
        ∃ U V W : MonoidAlgebra ℤ S, P * U + Q * V + R * W = 1

/-- An integral right-ideal certificate for a conjugacy triple permits a
witness upstairs through every finite nilpotent kernel. -/
def H2 : Prop :=
  ∀ (G S : Type) [Group G] [Group S] [Finite S] (π : G →* S) [Finite π.ker],
    Function.Surjective π → Group.IsNilpotent π.ker →
      ∀ x z t : S, x ≠ 1 →
        let y := z * x * z⁻¹
        let w := x * y * x⁻¹ * y⁻¹
        w = t * x * t⁻¹ →
          let j := MonoidAlgebra.of ℤ S
          let P := 1 - j (x * y * x⁻¹) + (j x - j w) * j z - j t
          let Q := (j x - j w) * (1 - j y)
          let R := j w - 1
          (∃ U V W : MonoidAlgebra ℤ S, P * U + Q * V + R * W = 1) → HasWitness G

theorem main : H1 → H2 → type_of% @OMA.S_mo_514726.main := by
  intro h1 h2 G _ _ hn
  obtain ⟨H, hH⟩ := exists_minimalNonsolvable_subgroup hn
  obtain ⟨hs, hns, hproper⟩ := minimalNonsolvable_frattini_quotient hH
  obtain ⟨x, z, t, hx, hw, hcert⟩ := h1 (H ⧸ frattini H) hs hns hproper
  let π := QuotientGroup.mk' (frattini H)
  have hker : π.ker = frattini H := QuotientGroup.ker_mk' _
  have hnil : Group.IsNilpotent π.ker := hker.symm ▸ frattini_nilpotent
  exact hasWitness_of_injective H.subtype H.subtype_injective
    (h2 H (H ⧸ frattini H) π (QuotientGroup.mk'_surjective _) hnil x z t hx hw hcert)

end OMA.R_mo_514726_R1
