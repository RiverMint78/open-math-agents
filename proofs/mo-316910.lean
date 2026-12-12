import OMAStatements.S_mo_316910

open OMA.S_mo_316910

namespace MO316910

variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/- A finite commuting family admits a common eigenline. At each step the eigenspaces
already chosen cut out a nonzero invariant subspace for the new operator. -/
theorem jointLine [Nontrivial V] [FiniteDimensional ℂ V] {I : Type*}
    (A : I → Module.End ℂ V) (hc : ∀ i j v, A i (A j v) = A j (A i v))
    (s : Finset I) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, ∃ c : ℂ, A i v = c • v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    choose c hc' using hv'
    let W : Submodule ℂ V :=
      { carrier := {w | ∀ i, ∀ hi : i ∈ s, A i w = c i hi • w}
        zero_mem' := by intro i hi; simp
        add_mem' := by
          intro x y hx hy i hi
          rw [map_add, hx i hi, hy i hi, smul_add]
        smul_mem' := by
          intro b x hx i hi
          rw [map_smul, hx i hi, smul_comm] }
    have stable : ∀ w ∈ W, A j w ∈ W := by
      intro w hw i hi
      rw [hc, hw i hi, map_smul]
    let : Nontrivial W := ⟨⟨⟨v, hc'⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
    obtain ⟨d, hd⟩ := Module.End.exists_eigenvalue ((A j).restrict stable)
    obtain ⟨w, hw⟩ := hd.exists_hasEigenvector
    refine ⟨w.val, fun h => hw.2 (Subtype.ext h), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨d, congrArg Subtype.val hw.apply_eq_smul⟩
    · exact ⟨c i hi, w.property i hi⟩

theorem constituent [Finite G] [Nontrivial V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : ∃ χ, CentralConstituent ρ χ := by
  classical
  let Z := Subgroup.center (commutator G)
  let ι : Z →* G := (commutator G).subtype.comp Z.subtype
  let A : Representation ℂ Z V := ρ.comp ι
  let := Fintype.ofFinite Z
  have commuteA (i j : Z) (v : V) : A i (A j v) = A j (A i v) := by
    change (A i * A j) v = (A j * A i) v
    have e : i * j = j * i := Subtype.ext ((Subgroup.mem_center_iff.mp j.property) i.val)
    rw [← map_mul, ← map_mul, e]
  obtain ⟨v, hv, hw⟩ := jointLine A commuteA Finset.univ
  choose c hc using fun i => hw i (Finset.mem_univ i)
  let χ : Z →* ℂ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hv
        change c 1 • v = (1 : ℂ) • v
        rw [← hc, map_one, one_smul]
        rfl
      map_mul' := by
        intro i j
        apply smul_left_injective ℂ hv
        change c (i * j) • v = (c i * c j) • v
        rw [← hc, map_mul]
        change A i (A j v) = _
        rw [hc, map_smul, hc, smul_smul, mul_comm] }
  exact ⟨χ.toHomUnits, v, hv, hc⟩

/- In a nonabelian nilpotent finite group, the last nontrivial lower central term
gives a central element of prime order in the derived subgroup. -/
theorem centralPrime [Finite H] [Group.IsNilpotent H] (hn : commutator H ≠ ⊥) :
    ∃ x : H, x ∈ commutator H ∧ x ∈ Subgroup.center H ∧ (orderOf x).Prime := by
  have ht : 1 < Group.nilpotencyClass H := by
    by_contra! h
    exact hn ((commutator_eq_bot_iff H).mpr
      (Group.IsNilpotent.nilpotencyClass_le_one_iff.mp h))
  let n := Group.nilpotencyClass H - 1
  let P := (⊤ : Subgroup H).lowerCentralSeries n
  have hP : P ≠ ⊥ := by
    intro he
    have := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp he
    unfold n at this
    omega
  have hd : P ≤ commutator H := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone ⊤ (show 1 ≤ n by unfold n; omega)
  have hz : P ≤ Subgroup.center H := by
    have hc : ⁅P, (⊤ : Subgroup H)⁆ = ⊥ := by
      rw [show P = (⊤ : Subgroup H).lowerCentralSeries n from rfl,
        ← Subgroup.lowerCentralSeries_succ,
        show n + 1 = Group.nilpotencyClass H by unfold n; omega]
      exact Subgroup.lowerCentralSeries_nilpotencyClass
    simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc
  let : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hP
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
  let y := x ^ (orderOf x / p)
  refine ⟨y.val, hd y.property, hz y.property, ?_⟩
  rw [Subgroup.orderOf_coe, show orderOf y = p from
    orderOf_pow_orderOf_div (orderOf_pos x).ne' hp']
  exact hp

theorem charMove (L : Subgroup H) [hL : L.Characteristic] (e : MulAut H)
    {x : H} (hx : x ∈ L) : e x ∈ L := by
  change x ∈ L.comap e.toMonoidHom
  rw [hL.fixed]
  exact hx

/- If every translate of a nonzero vector is fixed by a group element,
faithfulness and irreducibility force the element to be trivial. -/
theorem orbitFix (ρ : Representation ℂ G V) (hf : Function.Injective ρ)
    [Representation.IsIrreducible ρ] {v : V} (hv : v ≠ 0) {x : G}
    (h : ∀ g : G, ρ x (ρ g v) = ρ g v) : x = 1 := by
  let W : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {w | ∀ g : G, ρ x (ρ g w) = ρ g w}
          zero_mem' := by intro g; simp
          add_mem' := by
            intro u w hu hw g
            rw [map_add, map_add, hu, hw]
          smul_mem' := by
            intro c w hw g
            rw [map_smul, map_smul, hw] }
      apply_mem_toSubmodule := by
        intro a w hw g
        change ρ x ((ρ g * ρ a) w) = (ρ g * ρ a) w
        rw [← map_mul]
        exact hw _ }
  have hw : v ∈ W := h
  rcases IsSimpleOrder.eq_bot_or_eq_top W with he | he
  · rw [he] at hw
    exact (hv (show v = 0 from hw)).elim
  · apply hf
    ext w
    have hh : w ∈ W := by rw [he]; exact Submodule.mem_top
    have hh' : ρ x (ρ 1 w) = ρ 1 w := hh 1
    simpa using hh'

theorem test [Finite G] [Group.IsNilpotent (commutator G)]
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ) [Representation.IsIrreducible ρ]
    (χ : Subgroup.center (commutator G) →* ℂˣ) (hχ : CentralConstituent ρ χ) :
    commutator (commutator G) = ⊥ ↔ LocalExtensions χ := by
  constructor
  · intro h z _
    have hz := (commutator_eq_bot_iff_center_eq_top _).mp h
    let ι : commutator G →* Subgroup.center (commutator G) :=
      { toFun := fun a => ⟨a, by rw [hz]; exact Subgroup.mem_top a⟩
        map_one' := by rfl
        map_mul' := by intros; rfl }
    exact ⟨χ.comp ι, rfl⟩
  intro hext
  by_contra hn
  obtain ⟨x, hd, hz, hp⟩ := centralPrime hn
  obtain ⟨v, hv, hv'⟩ := hχ
  have hone : x.val = 1 := by
    apply orbitFix ρ hf hv
    intro g
    let e : MulAut (commutator G) := MulAut.conjNormal g⁻¹
    let z : Subgroup.center (commutator G) := ⟨e x, charMove _ e hz⟩
    have hprime : (orderOf z.val).Prime := by
      change (orderOf (e x)).Prime
      rw [e.orderOf_eq]
      exact hp
    obtain ⟨η, hη⟩ := hext z hprime
    have trivial : η z.val = 1 :=
      Abelianization.commutator_subset_ker η (charMove _ e hd)
    have hfix : ρ z.val.val v = v := by
      rw [hv' z, ← hη, trivial]
      simp
    have he : x.val * g = g * z.val.val := by
      change x.val * g = g * ((MulAut.conjNormal g⁻¹ x : commutator G) : G)
      rw [MulAut.conjNormal_apply, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    change (ρ x.val * ρ g) v = ρ g v
    rw [← map_mul, he, map_mul]
    change ρ g (ρ z.val.val v) = ρ g v
    rw [hfix]
  exact hp.ne_one (orderOf_eq_one_iff.mpr (Subtype.ext hone))

end MO316910

theorem OMA.solution : type_of% @OMA.S_mo_316910.main := by
  intro G V _ _ _ _ _ _ _ ρ hf hirr
  exact ⟨MO316910.constituent ρ, MO316910.test ρ hf⟩

