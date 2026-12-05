import OMAStatements.S_mo_312427

namespace Mo312427

open CategoryTheory CategoryTheory.Limits
open scoped ENat

variable {C : Type*} [Category C] [Abelian C]

theorem dimension_shift_le {S : ShortComplex C} (hS : S.ShortExact)
    (hP : Projective S.X₂) (n : ℕ) :
    projectiveDimension S.X₃ ≤ ((n + 1 : ℕ) : WithBot ℕ∞) ↔
      projectiveDimension S.X₁ ≤ (n : WithBot ℕ∞) := by
  rw [projectiveDimension_le_iff, projectiveDimension_le_iff]
  exact hS.hasProjectiveDimensionLT_X₃_iff n hP

theorem dimension_of_nonsplit_quotient {S : ShortComplex C} (hS : S.ShortExact)
    (hP : Projective S.X₂) (hSplit : ¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃)
    (n : ℕ) (hK : projectiveDimension S.X₁ = (n : WithBot ℕ∞)) :
    projectiveDimension S.X₃ = ((n + 1 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (dimension_shift_le hS hP n).mpr hK.le
  · apply (projectiveDimension_ge_iff S.X₃ (n + 1)).mpr
    cases n with
    | zero =>
        intro hM
        have : Projective S.X₃ := projective_iff_hasProjectiveDimensionLT_one.mpr hM
        have : Epi S.g := hS.epi_g
        exact hSplit ⟨Projective.factorThru (𝟙 S.X₃) S.g,
          Projective.factorThru_comp (𝟙 S.X₃) S.g⟩
    | succ n =>
        intro hM
        have hMp : projectiveDimension S.X₃ ≤ ((n + 1 : ℕ) : WithBot ℕ∞) :=
          (projectiveDimension_le_iff S.X₃ (n + 1)).mpr hM
        have hKp := (dimension_shift_le hS hP n).mp hMp
        rw [hK] at hKp
        have hbad : n + 1 ≤ n := by exact_mod_cast hKp
        omega

theorem dimension_binary_biproduct (X Y : C) :
    projectiveDimension (X ⊞ Y) = max (projectiveDimension X) (projectiveDimension Y) := by
  apply le_antisymm
  · change sInf {m : WithBot ℕ∞ | ∀ i : ℕ, m < i →
        HasProjectiveDimensionLT (X ⊞ Y) i} ≤ _
    apply sInf_le
    intro n hn
    have : HasProjectiveDimensionLT X n :=
      projectiveDimension_lt_iff.mp ((le_max_left _ _).trans_lt hn)
    have : HasProjectiveDimensionLT Y n :=
      projectiveDimension_lt_iff.mp ((le_max_right _ _).trans_lt hn)
    infer_instance
  · apply max_le
    · exact (⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ : Retract X (X ⊞ Y)).projectiveDimension_le
    · exact (⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ : Retract Y (X ⊞ Y)).projectiveDimension_le

theorem dimension_bound_of_filtration (M : ℕ → C) (L d : ℕ) (h0 : IsZero (M 0))
    (steps : ∀ i < L, ∃ S : ShortComplex C, S.ShortExact ∧
      S.X₁ = M i ∧ S.X₂ = M (i + 1) ∧ projectiveDimension S.X₃ ≤ (d : WithBot ℕ∞)) :
    projectiveDimension (M L) ≤ (d : WithBot ℕ∞) := by
  apply (projectiveDimension_le_iff _ d).mpr
  have H (i : ℕ) (hi : i ≤ L) : HasProjectiveDimensionLE (M i) d := by
    induction i with
    | zero =>
        apply (projectiveDimension_le_iff _ d).mp
        rw [(projectiveDimension_eq_bot_iff _).mpr h0]
        exact bot_le
    | succ i ih =>
        obtain ⟨S, hS, h1, h2, h3⟩ := steps i (by omega)
        rw [← h2]
        have hprev : HasProjectiveDimensionLE S.X₁ d := by
          rw [h1]
          exact ih (by omega)
        exact hS.hasProjectiveDimensionLT_X₂ (d + 1) hprev
          ((projectiveDimension_le_iff _ d).mp h3)
  exact H L le_rfl

section DirectSum

open scoped DirectSum

universe u

variable {R : Type u} [Ring R] {I : Type u}

private theorem directSum_exact {K P M : I → ModuleCat.{u} R}
    (f : ∀ i, K i ⟶ P i) (g : ∀ i, P i ⟶ M i)
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap (fun i => (f i).hom))
      (DirectSum.lmap (fun i => (g i).hom)) := by
  classical
  intro x
  constructor
  · intro hx
    have hpre (i : I) : ∃ y : K i, f i y = x i := by
      apply (h i (x i)).mp
      simpa using congrArg (fun z : ⨁ j, M j => z i) hx
    let lift (i : I) (p : P i) : K i :=
      if p = 0 then 0 else if h' : ∃ y : K i, f i y = p then h'.choose else 0
    refine ⟨DFinsupp.mapRange lift (by simp [lift]) x, ?_⟩
    apply DFinsupp.ext
    intro i
    simp only [DirectSum.lmap_apply, DFinsupp.mapRange_apply]
    by_cases hxi : x i = 0
    · simp [lift, hxi]
    · rw [show lift i (x i) = (hpre i).choose by simp [lift, hxi, dif_pos (hpre i)]]
      exact (hpre i).choose_spec
  · rintro ⟨y, rfl⟩
    apply DFinsupp.ext
    intro i
    simp only [DirectSum.lmap_apply, DFinsupp.zero_apply]
    exact (h i _).mpr ⟨y i, rfl⟩

private theorem directSum_projective (F : I → ModuleCat.{u} R)
    (h : ∀ i, Projective (F i)) :
    Projective (ModuleCat.of R (⨁ i, F i)) :=
  (IsProjective.iff_projective _).mp <|
    Module.Projective.directSum_iff.mpr fun i =>
      (IsProjective.iff_projective _).mpr (h i)

theorem dimension_directSum_le (F : I → ModuleCat.{u} R)
    (n : ℕ) (h : ∀ i, projectiveDimension (F i) ≤ (n : WithBot ℕ∞)) :
    projectiveDimension (ModuleCat.of R (⨁ i, F i)) ≤ (n : WithBot ℕ∞) := by
  classical
  induction n generalizing F with
  | zero =>
      apply (projectiveDimension_le_iff _ 0).mpr
      apply (projective_iff_hasProjectiveDimensionLE_zero _).mp
      exact directSum_projective F fun i => (projective_iff_hasProjectiveDimensionLE_zero _).mpr
        ((projectiveDimension_le_iff _ 0).mp (h i))
  | succ n ih =>
      let p (i : I) : ProjectivePresentation (F i) :=
        (EnoughProjectives.presentation (F i)).some
      let S (i : I) : ShortComplex (ModuleCat.{u} R) := (p i).f.hom.shortComplexKer
      have hS (i : I) : (S i).ShortExact :=
        LinearMap.shortExact_shortComplexKer <| (ModuleCat.epi_iff_surjective _).mp (p i).epi
      have hP (i : I) : Projective (S i).X₂ := (p i).projective
      have hK (i : I) : projectiveDimension (S i).X₁ ≤ (n : WithBot ℕ∞) :=
        (dimension_shift_le (hS i) (hP i) n).mp (h i)
      let f := DirectSum.lmap (fun i => (S i).f.hom)
      let g := DirectSum.lmap (fun i => (S i).g.hom)
      have hexact : Function.Exact f g := directSum_exact
        (fun i => (S i).f) (fun i => (S i).g) fun i =>
          (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS i).exact
      let T := ModuleCat.shortComplexOfCompEqZero f g (by
        apply LinearMap.ext
        intro x
        exact (hexact (f x)).mpr ⟨x, rfl⟩)
      have hT : T.ShortExact := ModuleCat.shortComplex_shortExact _ hexact
        ((DirectSum.lmap_injective _).mpr fun i => (hS i).moduleCat_injective_f)
        ((DirectSum.lmap_surjective _).mpr fun i => (hS i).moduleCat_surjective_g)
      exact (dimension_shift_le hT (directSum_projective _ hP) n).mpr (ih _ hK)

theorem dimension_le_directSum (F : I → ModuleCat.{u} R) (i : I) :
    projectiveDimension (F i) ≤ projectiveDimension (ModuleCat.of R (⨁ j, F j)) := by
  classical
  let A : I → Type u := fun j => F j
  let r : Retract (F i) (ModuleCat.of R (⨁ j, F j)) :=
    { i := ModuleCat.ofHom (DirectSum.lof R I A i)
      r := ModuleCat.ofHom (DirectSum.component R I A i)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp [A] }
  exact r.projectiveDimension_le

end DirectSum

section NilpotentIdeal

open scoped Pointwise

universe u

variable {R : Type u} [Ring R]

/-- A projective dimension bound on modules annihilated by a nilpotent ideal
is a bound on all modules. -/
theorem dimension_bound_of_nilpotent_ideal (J : Ideal R) [J.IsTwoSided]
    (hnil : IsNilpotent J) (d : ℕ)
    (hkill : ∀ X : ModuleCat.{u} R, (∀ r ∈ J, ∀ x : X, r • x = 0) →
      projectiveDimension X ≤ (d : WithBot ℕ∞))
    (M : ModuleCat.{u} R) : projectiveDimension M ≤ (d : WithBot ℕ∞) := by
  let P (n : ℕ) : Submodule R M := J ^ n • (⊤ : Submodule R M)
  have hP (n : ℕ) : P (n + 1) = J • P n := by
    simp only [P, Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
  have allQuotients (n : ℕ) : projectiveDimension (ModuleCat.of R (M ⧸ P n)) ≤
      (d : WithBot ℕ∞) := by
    induction n with
    | zero =>
        have htop : P 0 = ⊤ := by
          simp only [P, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        have hz : IsZero (ModuleCat.of R (M ⧸ P 0)) :=
          ModuleCat.isZero_iff_subsingleton.mpr (Submodule.Quotient.subsingleton_iff.mpr htop)
        rw [(projectiveDimension_eq_bot_iff _).mpr hz]
        exact bot_le
    | succ n ih =>
        have hle : P (n + 1) ≤ P n := by rw [hP]; exact Submodule.smul_le_right
        let f := Submodule.factor hle
        let S := f.shortComplexKer
        have hs : S.ShortExact := LinearMap.shortExact_shortComplexKer
          (Submodule.factor_surjective hle)
        have hk : projectiveDimension S.X₁ ≤ (d : WithBot ℕ∞) := by
          apply hkill
          intro r hr y
          apply Subtype.ext
          obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (P (n + 1))
            (y : M ⧸ P (n + 1))
          have hy : f (y : M ⧸ P (n + 1)) = 0 := y.property
          have hxP : x ∈ P n := by
            rw [← hx] at hy
            exact (Submodule.Quotient.mk_eq_zero (P n)).mp hy
          change r • (y : M ⧸ P (n + 1)) = 0
          rw [← hx, ← Submodule.Quotient.mk_smul]
          apply (Submodule.Quotient.mk_eq_zero (P (n + 1))).mpr
          rw [hP]
          exact Submodule.smul_mem_smul hr hxP
        exact (projectiveDimension_le_iff _ d).mpr <|
          hs.hasProjectiveDimensionLT_X₂ (d + 1)
            ((projectiveDimension_le_iff _ d).mp hk)
            ((projectiveDimension_le_iff _ d).mp ih)
  obtain ⟨N, hn⟩ := hnil
  have hbot : P N = ⊥ := by simp [P, hn]
  rw [← ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R (M ⧸ P N)) (N := M) ((P N).quotEquivOfEqBot hbot)]
  exact allQuotients N

theorem simple_killed_by_nilpotent_ideal (J : Ideal R) [J.IsTwoSided] (hNil : IsNilpotent J)
    (M : ModuleCat.{u} R) [Simple M] :
    ∀ r ∈ J, ∀ x : M, r • x = 0 := by
  have hbot : J • (⊤ : Submodule R M) = ⊥ := by
    rcases eq_bot_or_eq_top (J • (⊤ : Submodule R M)) with h | h
    · exact h
    · have hPow (n : ℕ) : J ^ n • (⊤ : Submodule R M) = ⊤ := by
        induction n with
        | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        | succ n ih => rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul, ih, h]
      obtain ⟨N, hN⟩ := hNil
      have hbad := hPow N
      have : Nontrivial M := IsSimpleModule.nontrivial R M
      simp [hN] at hbad
  intro r hr x
  have hx := Submodule.smul_mem_smul hr (Submodule.mem_top : x ∈ (⊤ : Submodule R M))
  rwa [hbot, Submodule.mem_bot] at hx

open scoped DirectSum in
theorem dimension_bound_of_semisimple (d : ℕ) (M : ModuleCat.{u} R)
    (hM : IsSemisimpleModule R M)
    (hSimple : ∀ X : ModuleCat.{u} R, Simple X → projectiveDimension X ≤ (d : WithBot ℕ∞)) :
    projectiveDimension M ≤ (d : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hi, hs, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R M
  let A (i : s) := (i : Submodule R M)
  have htop : ⨆ i, A i = ⊤ := by simpa only [sSup_eq_iSup'] using hs
  have hInternal : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ((sSupIndep_iff s).mp hi) htop
  let F (i : s) := ModuleCat.of R (A i)
  let e : (⨁ i, F i) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hInternal
  rw [← ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R (⨁ i, F i)) (N := M) e]
  apply dimension_directSum_le F d
  intro i
  exact hSimple _ ((simple_iff_isSimpleModule' _).mpr (hsimple i i.property))

/-- Over a ring with a nilpotent ideal and semisimple quotient, bounding the
projective dimensions of all simple modules bounds the global dimension. -/
theorem dimension_bound_from_simples (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    (hNil : IsNilpotent J) (d : ℕ)
    (hSimple : ∀ X : ModuleCat.{u} R, Simple X → projectiveDimension X ≤ (d : WithBot ℕ∞))
    (M : ModuleCat.{u} R) : projectiveDimension M ≤ (d : WithBot ℕ∞) := by
  apply dimension_bound_of_nilpotent_ideal J hNil d _ M
  intro X hX
  have ht : Module.IsTorsionBySet R X J := fun x r => hX r r.property x
  let _ : Module (R ⧸ J) X := ht.module
  exact dimension_bound_of_semisimple d X (ht.isSemisimpleModule_iff.mp inferInstance) hSimple

end NilpotentIdeal


end Mo312427

namespace Mo312427

theorem maximal_eq_coordinate_kernel {I k : Type*} [Fintype I] [Field k]
    (J : Ideal (I → k)) (hJ : J.IsMaximal) :
    ∃ i : I, J = RingHom.ker (Pi.evalRingHom (fun _ : I => k) i) := by
  classical
  let e (i : I) : I → k := Pi.single i (1 : k)
  have hsum : ∑ i, e i = 1 := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hex : ∃ i, e i ∉ J := by
    by_contra! h
    have hOne : (1 : I → k) ∈ J := hsum ▸ J.sum_mem fun i _ => h i
    exact hJ.ne_top (J.eq_top_iff_one.mpr hOne)
  obtain ⟨i, hei⟩ := hex
  let q := Pi.evalRingHom (fun _ : I => k) i
  have hker : (RingHom.ker q).IsMaximal := Ideal.bot_isMaximal.comap_piEvalRingHom
  have hle : RingHom.ker q ≤ J := by
    intro f hf
    have hfi : f i = 0 := RingHom.mem_ker.mp hf
    have hmul : f * e i = 0 := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [e, hfi]
      · simp [e, Pi.single_eq_of_ne hji]
    have hmem : f * e i ∈ J := by rw [hmul]; exact J.zero_mem
    exact (hJ.isPrime.mem_or_mem hmem).resolve_right hei
  exact ⟨i, (hker.eq_of_le hJ.ne_top hle).symm⟩


section Coordinates

open CategoryTheory

universe u v
variable {R k : Type u} {I : Type v} [Ring R] [Field k]

/-- The action on the simple module at a coordinate of the product quotient. -/
def coordinateMap (q : R →+* (I → k)) (i : I) : R →+* k :=
  (Pi.evalRingHom (fun _ : I => k) i).comp q

noncomputable def coordinateSimple (q : R →+* (I → k)) (i : I) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (coordinateMap q i)).obj (ModuleCat.of k k)

theorem coordinate_smul (q : R →+* (I → k)) (i : I)
    (r : R) (x : coordinateSimple q i) :
    (show k from (r • x : coordinateSimple q i)) = q r i * (show k from x) := rfl

theorem coordinateSimple_simple (q : R →+* (I → k)) (hq : Function.Surjective q) (i : I) :
    Simple (coordinateSimple q i) := by
  let Q := coordinateMap q i
  have hQ : Function.Surjective Q := by
    intro x
    obtain ⟨r, hr⟩ := hq (fun _ => x)
    exact ⟨r, congrFun hr i⟩
  let _ : RingHomSurjective Q := ⟨hQ⟩
  let f : coordinateSimple q i →ₛₗ[Q] k :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (simple_iff_isSimpleModule' _).mpr <|
    (f.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

theorem coordinateSimple_index_eq_of_iso (q : R →+* (I → k)) (hq : Function.Surjective q)
    {i j : I} (iso : coordinateSimple q i ≅ coordinateSimple q j) : i = j := by
  classical
  by_contra hij
  obtain ⟨r, hr⟩ := hq (Pi.single i (1 : k) : I → k)
  let e := iso.toLinearEquiv
  have hi : r • (show coordinateSimple q i from (1 : k)) =
      (show coordinateSimple q i from (1 : k)) := by
    change q r i * 1 = 1
    rw [hr]
    simp
  have hj (x : coordinateSimple q j) : r • x = 0 := by
    change q r j * (show k from x) = 0
    rw [hr]
    rw [Pi.single_eq_of_ne (Ne.symm hij), zero_mul]
  have hz := e.map_smul r (show coordinateSimple q i from (1 : k))
  rw [hi, hj] at hz
  exact (one_ne_zero (α := k)) (e.injective (hz.trans e.map_zero.symm))

theorem simple_iso_coordinate [Fintype I] (q : R →+* (I → k)) (hq : Function.Surjective q)
    (X : ModuleCat.{u} R) [Simple X]
    (hkill : ∀ r ∈ RingHom.ker q, ∀ x : X, r • x = 0) :
    ∃ i : I, Nonempty (X ≅ coordinateSimple q i) := by
  classical
  have actionEq (r s : R) (h : q r = q s) (x : X) : r • x = s • x := by
    have hk : r - s ∈ RingHom.ker q := RingHom.mem_ker.mpr (by simp [h])
    exact sub_eq_zero.mp (by rw [← sub_smul]; exact hkill _ hk _)
  choose e he using fun i : I => hq (Pi.single i (1 : k) : I → k)
  have hsum : q (∑ i, e i) = q 1 := by
    ext j
    rw [map_sum, map_one, Finset.sum_apply]
    simp [he, Pi.single_apply]
  have hNT : Nontrivial X := IsSimpleModule.nontrivial R X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hv : ∃ i, e i • x ≠ 0 := by
    by_contra! h
    have hx' := actionEq (∑ i, e i) 1 hsum x
    rw [Finset.sum_smul, one_smul] at hx'
    exact hx (by simpa [h] using hx'.symm)
  obtain ⟨i, hy⟩ := hv
  let y := e i • x
  have localAction (a b : R) (h : q a i = q b i) : a • y = b • y := by
    dsimp [y]
    rw [← mul_smul, ← mul_smul]
    apply actionEq
    ext j
    rw [map_mul, map_mul]
    change q a j * q (e i) j = q b j * q (e i) j
    rw [he i]
    by_cases hji : j = i
    · subst j
      simp [h]
    · simp [Pi.single_eq_of_ne hji]
  choose lift hl using fun c : k => hq (fun _ : I => c)
  have hval (c : k) : q (lift c) i = c := congrFun (hl c) i
  let f : coordinateSimple q i →ₗ[R] X :=
    { toFun := fun c => lift c • y
      map_add' := by
        intro a b
        change k at a b
        change lift (a + b) • y = lift a • y + lift b • y
        rw [← add_smul]
        apply localAction
        rw [map_add, Pi.add_apply, hval (a + b), hval a, hval b]
      map_smul' := by
        intro r c
        change k at c
        change lift (q r i * c) • y = r • lift c • y
        calc
          lift (q r i * c) • y = (r * lift c) • y := localAction _ _ (by
            rw [map_mul, Pi.mul_apply, hval (q r i * c), hval c])
          _ = r • lift c • y := mul_smul _ _ _ }
  have fone : f (show coordinateSimple q i from (1 : k)) = y := by
    change lift 1 • y = y
    calc
      lift 1 • y = (1 : R) • y := localAction _ _ (by simp [hval])
      _ = y := one_smul R y
  let g := ModuleCat.ofHom f
  have hg : g ≠ 0 := by
    intro hz
    have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hz)
      (show coordinateSimple q i from (1 : k))
    have h' : f (show coordinateSimple q i from (1 : k)) = 0 := h
    rw [fone] at h'
    exact hy h'
  have : Simple (coordinateSimple q i) := coordinateSimple_simple q hq i
  have : Epi g := epi_of_nonzero_to_simple hg
  have : IsIso g := isIso_of_epi_of_nonzero hg
  exact ⟨i, ⟨(asIso g).symm⟩⟩


end Coordinates

end Mo312427

namespace Mo312427

open CategoryTheory OMA.S_mo_312427

universe u v

/-- Assemble the exact witness from the dimensions of the coordinate simples. -/
theorem finite_algebra_witness {k A : Type u} {I : Type v} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] [Fintype I] (n t : ℕ) (e : Fin t ≃ I)
    (q : A →+* (I → k)) (hq : Function.Surjective q) (hNil : IsNilpotent (RingHom.ker q))
    (P : I → ℕ) (hpd : ∀ i, projectiveDimension (coordinateSimple q i) = P i)
    (hMax : ∀ i, P i ≤ n) (hAttain : ∃ i, P i = n)
    (hSum : ∑ i, P i = n * t - 1) :
    ∃ (k' A' : Type u) (_ : Field k') (_ : Ring A') (_ : Algebra k' A')
      (_ : Module.Finite k' A'),
      globalDimension A' = n ∧
        ∃ (S : Fin t → ModuleCat.{u} A'),
          (∀ i, Simple (S i)) ∧
            (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
              (∀ (M : ModuleCat.{u} A'), Simple M → ∃ i, Nonempty (M ≅ S i)) ∧
                ∃ (p : Fin t → ℕ),
                  (∀ i, projectiveDimension (S i) = p i) ∧
                    ∑ i, p i = n * t - 1 := by
  let J := RingHom.ker q
  let _ : J.IsTwoSided := inferInstanceAs (RingHom.ker q).IsTwoSided
  let _ : IsSemisimpleRing (A ⧸ J) :=
    (RingHom.quotientKerEquivOfSurjective hq).symm.isSemisimpleRing
  have classification (M : ModuleCat.{u} A) (hs : Simple M) :
      ∃ i, Nonempty (M ≅ coordinateSimple q i) := by
    letI : Simple M := hs
    exact simple_iso_coordinate q hq M (simple_killed_by_nilpotent_ideal J hNil M)
  have hsBound (M : ModuleCat.{u} A) (hs : Simple M) :
      projectiveDimension M ≤ (n : WithBot ℕ∞) := by
    obtain ⟨i, ⟨iso⟩⟩ := classification M hs
    rw [projectiveDimension_eq_of_iso iso, hpd i]
    exact_mod_cast hMax i
  have hg : globalDimension A = (n : WithBot ℕ∞) := by
    unfold globalDimension
    apply le_antisymm
    · exact iSup_le (dimension_bound_from_simples J hNil n hsBound)
    · obtain ⟨i, hi⟩ := hAttain
      rw [← hi, ← hpd i]
      exact le_iSup (fun M : ModuleCat.{u} A => projectiveDimension M) (coordinateSimple q i)
  let S : Fin t → ModuleCat.{u} A := fun i => coordinateSimple q (e i)
  refine ⟨k, A, inferInstance, inferInstance, inferInstance, inferInstance, hg, S,
    fun i => coordinateSimple_simple q hq (e i), ?_, ?_, fun i => P (e i), ?_, ?_⟩
  · intro i j hij
    exact ⟨fun iso => hij (e.injective (coordinateSimple_index_eq_of_iso q hq iso))⟩
  · intro M hs
    obtain ⟨j, hj⟩ := classification M hs
    exact ⟨e.symm j, by simpa [S] using hj⟩
  · intro i
    exact hpd (e i)
  · exact (e.sum_comp P).trans hSum


end Mo312427

namespace MO312427ArrowChains

abbrev Vertex (s : ℕ) := Fin 2 ⊕ Fin s
abbrev Arrow (n s : ℕ) := Fin s ⊕ Fin n

def parity (i : ℕ) : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩

def source {n s : ℕ} : Arrow n s → Vertex s
  | .inl x => .inr x
  | .inr i => .inl (parity i.val)

def target {n s : ℕ} : Arrow n s → Vertex s
  | .inl _ => .inl 1
  | .inr i => .inl (parity (i.val + 1))

def rank {n s : ℕ} : Arrow n s → ℕ
  | .inl _ => 0
  | .inr i => i.val + 1

def IncreasingWalk {n s m : ℕ} (v : Vertex s) (p : Fin m → Arrow n s) : Prop :=
  (∀ i, i.val = 0 → source (p i) = v) ∧
  (∀ i j, i.val + 1 = j.val → target (p i) = source (p j)) ∧
  StrictMono (fun i => rank (p i))

def attainable (n s : ℕ) (v : Vertex s) : Set ℕ :=
  {m | ∃ p : Fin m → Arrow n s, IncreasingWalk v p}

theorem rank_le {n s : ℕ} (a : Arrow n s) : rank a ≤ n := by
  cases a with
  | inl _ => exact Nat.zero_le _
  | inr i => exact i.isLt

private theorem length_bound {n s m : ℕ} (p : Fin m → Arrow n s) (a : ℕ)
    (h : StrictMono (fun i => rank (p i))) (ha : ∀ i, a ≤ rank (p i)) :
    m ≤ n + 1 - a := by
  let f (i : Fin m) : Fin (n + 1 - a) := ⟨rank (p i) - a, by
    have h1 := rank_le (p i)
    have h2 := ha i
    omega⟩
  have hf : Function.Injective f := by
    intro i j hj
    have he := congrArg Fin.val hj
    change rank (p i) - a = rank (p j) - a at he
    have hr : rank (p i) = rank (p j) := by
      have hi := ha i
      have hj' := ha j
      omega
    exact h.injective hr
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

private theorem core_bound {n s m : ℕ} (p : Fin (m + 1) → Arrow n s) (i : Fin 2)
    (h : IncreasingWalk (.inl i) p) : m + 1 ≤ n - i.val := by
  have h0 := h.1 0 rfl
  have hlow : i.val + 1 ≤ rank (p 0) := by
    cases hp : p 0 with
    | inl x => rw [hp] at h0; cases h0
    | inr j =>
      rw [hp] at h0
      have he := Fin.ext_iff.mp (Sum.inl.inj h0)
      change j.val % 2 = i.val at he
      change i.val + 1 ≤ j.val + 1
      omega
  have hbound := length_bound p (i.val + 1) h.2.2
    (fun j => hlow.trans (h.2.2.monotone (Fin.zero_le j)))
  omega

private theorem tail_walk {n s m : ℕ} (p : Fin (m + 1) → Arrow n s) {v : Vertex s}
    (h : IncreasingWalk v p) : IncreasingWalk (target (p 0)) (p ∘ Fin.succ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (h.2.1 0 i.succ (by simp [hi])).symm
  · intro i j hij
    exact h.2.1 i.succ j.succ (by
      change (i.val + 1) + 1 = j.val + 1
      omega)
  · intro i j hij
    exact h.2.2 (Fin.succ_lt_succ_iff.mpr hij)

private theorem right_bound {n s m : ℕ} (p : Fin m → Arrow n s)
    (h : IncreasingWalk (.inl 1) p) : m ≤ n - 1 := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact core_bound p 1 h

private theorem extra_bound {n s m : ℕ} (hn : 0 < n) (x : Fin s)
    (p : Fin m → Arrow n s) (h : IncreasingWalk (.inr x) p) : m ≤ n := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    have h0 := h.1 0 rfl
    have htarget : target (p 0) = .inl 1 := by
      cases hp : p 0 with
      | inl e => rfl
      | inr j => rw [hp] at h0; cases h0
    have htail := tail_walk p h
    rw [htarget] at htail
    have hbound := right_bound (p ∘ Fin.succ) htail
    omega

private theorem consecutive_parity {i j : ℕ} (h : i + 1 = j) : parity (i + 1) = parity j := by
  rw [h]

private theorem left_witness (n s : ℕ) :
    IncreasingWalk (.inl 0 : Vertex s) (Sum.inr : Fin n → Arrow n s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp [source, parity, hi]
  · intro i j hij
    exact congrArg Sum.inl (consecutive_parity hij)
  · intro i j hij
    exact Nat.succ_lt_succ hij

private theorem right_witness (n s : ℕ) :
    ∃ p : Fin (n - 1) → Arrow n s, IncreasingWalk (.inl 1) p := by
  let p (i : Fin (n - 1)) : Arrow n s := .inr ⟨i.val + 1, by omega⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i hi
    simp [p, source, parity, hi]
  · intro i j hij
    exact congrArg Sum.inl (consecutive_parity (congrArg (· + 1) hij))
  · intro i j hij
    exact Nat.succ_lt_succ (Nat.succ_lt_succ hij)

private theorem extra_witness (n s : ℕ) (x : Fin s) :
    ∃ p : Fin n → Arrow n s, IncreasingWalk (.inr x) p := by
  let p (i : Fin n) : Arrow n s := if i.val = 0 then .inl x else .inr i
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i hi
    simp [p, source, hi]
  · intro i j hij
    have hj : j.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · have hj1 : j.val = 1 := by omega
      simp [p, source, target, hi, hj1, parity]
    · simp only [p, if_neg hi, if_neg hj, source, target]
      exact congrArg Sum.inl (consecutive_parity hij)
  · intro i j hij
    have hval : i.val < j.val := hij
    have hj : j.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · simp [p, rank, hi, hj]
    · simpa [p, rank, hi, hj] using hval

/-- Longest increasing relation walks for all vertices of the construction. -/
theorem projective_path_profile (n s : ℕ) (hn : 0 < n) :
    IsGreatest (attainable n s (.inl 0)) n ∧
    IsGreatest (attainable n s (.inl 1)) (n - 1) ∧
    ∀ x : Fin s, IsGreatest (attainable n s (.inr x)) n := by
  refine ⟨⟨⟨Sum.inr, left_witness n s⟩, ?_⟩, ⟨right_witness n s, ?_⟩, ?_⟩
  · rintro m ⟨p, hp⟩
    cases m with
    | zero => exact Nat.zero_le _
    | succ m => simpa using core_bound p 0 hp
  · rintro m ⟨p, hp⟩
    exact right_bound p hp
  · intro x
    refine ⟨extra_witness n s x, ?_⟩
    rintro m ⟨p, hp⟩
    exact extra_bound hn x p hp

def profile (n s : ℕ) : Vertex s → ℕ
  | .inl i => n - i.val
  | .inr _ => n

theorem isGreatest_profile (n s : ℕ) (hn : 0 < n) (v : Vertex s) :
    IsGreatest (attainable n s v) (profile n s v) := by
  obtain ⟨h₀, h₁, h₂⟩ := projective_path_profile n s hn
  cases v with
  | inl i =>
    fin_cases i
    · simpa [profile] using h₀
    · exact h₁
  | inr x => exact h₂ x

theorem profile_sum (n s : ℕ) (hn : 0 < n) :
    ∑ v : Vertex s, profile n s v = n * (s + 2) - 1 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  change n + (n - 1) + (∑ _ : Fin s, n) = n * (s + 2) - 1
  have hsum : (∑ _ : Fin s, n) = n * s := by simp [Nat.mul_comm]
  rw [hsum, Nat.mul_add]
  have htwo : n * 2 = n + n := by omega
  rw [htwo]
  omega

/-- The length bound used to make the surviving path basis finite. -/
theorem descending_length_bound {n s m : ℕ} (p : Fin m → Arrow n s)
    (h : StrictAnti (fun i => rank (p i))) : m ≤ n + 1 := by
  let f (i : Fin m) : Fin (n + 1) := ⟨rank (p i), Nat.lt_succ_of_le (rank_le _)⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact h.injective (congrArg Fin.val hij)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf


end MO312427ArrowChains

namespace MO312427PathAlgebra

open MO312427ArrowChains

abbrev Descends {n s : ℕ} (a b : Arrow n s) : Prop := rank b < rank a

inductive Walk {n s : ℕ} : Vertex s → List (Arrow n s) → Vertex s → Prop
  | nil (v : Vertex s) : Walk v [] v
  | cons (a : Arrow n s) {as : List (Arrow n s)} {v : Vertex s}
      (h : Walk (target a) as v) : Walk (source a) (a :: as) v

theorem Walk.append {n s : ℕ} {u v w : Vertex s}
    {as bs : List (Arrow n s)} (ha : Walk u as v) (hb : Walk v bs w) :
    Walk u (as ++ bs) w := by
  induction ha with
  | nil => simpa only [List.nil_append] using hb
  | cons a _ ih => exact Walk.cons a (ih hb)

structure Path (n s : ℕ) where
  start : Vertex s
  finish : Vertex s
  arrows : List (Arrow n s)
  isWalk : Walk start arrows finish
  isDescending : arrows.IsChain Descends

namespace Path

variable {n s : ℕ}

theorem ext_data {p q : Path n s} (h₁ : p.start = q.start) (h₂ : p.finish = q.finish)
    (h₃ : p.arrows = q.arrows) : p = q := by
  cases p
  cases q
  cases h₁
  cases h₂
  cases h₃
  rfl

def vertex (v : Vertex s) : Path n s :=
  ⟨v, v, [], Walk.nil v, List.isChain_nil⟩

def arrow (a : Arrow n s) : Path n s :=
  ⟨source a, target a, [a], Walk.cons a (Walk.nil _), List.isChain_singleton a⟩

def CanConcat (p q : Path n s) : Prop :=
  p.finish = q.start ∧ (p.arrows ++ q.arrows).IsChain Descends

def concat (p q : Path n s) (h : CanConcat p q) : Path n s :=
  ⟨p.start, q.finish, p.arrows ++ q.arrows, p.isWalk.append (h.1.symm ▸ q.isWalk), h.2⟩

noncomputable def mul (p q : Path n s) : Option (Path n s) := by
  classical
  exact if h : CanConcat p q then some (concat p q h) else none

theorem mul_eq_none_of_not (p q : Path n s) (h : ¬ CanConcat p q) : mul p q = none := by
  classical
  simp only [mul, dif_neg h]

theorem mul_eq_some_of (p q : Path n s) (h : CanConcat p q) :
    mul p q = some (concat p q h) := by
  classical
  simp only [mul, dif_pos h]

theorem concat_congr_seams (p q r : Path n s) (h₁ : CanConcat p q) (h₂ : CanConcat q r) :
    CanConcat (concat p q h₁) r ↔ CanConcat p (concat q r h₂) := by
  change (q.finish = r.start ∧ ((p.arrows ++ q.arrows) ++ r.arrows).IsChain Descends) ↔
    (p.finish = q.start ∧ (p.arrows ++ (q.arrows ++ r.arrows)).IsChain Descends)
  rw [List.append_assoc]
  simp only [h₁.1, h₂.1, true_and]

theorem canConcat_right_of_left (p q r : Path n s) (h : CanConcat p q)
    (hh : CanConcat (concat p q h) r) : CanConcat q r := by
  refine ⟨hh.1, ?_⟩
  have hchain : ((p.arrows ++ q.arrows) ++ r.arrows).IsChain Descends := hh.2
  rw [List.append_assoc] at hchain
  exact hchain.right_of_append

theorem canConcat_left_of_right (p q r : Path n s) (h : CanConcat q r)
    (hh : CanConcat p (concat q r h)) : CanConcat p q := by
  refine ⟨hh.1, ?_⟩
  have hchain : (p.arrows ++ (q.arrows ++ r.arrows)).IsChain Descends := hh.2
  rw [← List.append_assoc] at hchain
  exact hchain.left_of_append

theorem concat_assoc (p q r : Path n s) (hpq : CanConcat p q) (hqr : CanConcat q r)
    (hpqr : CanConcat (concat p q hpq) r) (hpqr' : CanConcat p (concat q r hqr)) :
    concat (concat p q hpq) r hpqr = concat p (concat q r hqr) hpqr' := by
  exact ext_data rfl rfl (List.append_assoc ..)

theorem mul_assoc (p q r : Path n s) :
    (mul p q).bind (fun t => mul t r) = (mul q r).bind (mul p) := by
  classical
  by_cases hpq : CanConcat p q <;> by_cases hqr : CanConcat q r
  · rw [mul_eq_some_of _ _ hpq, mul_eq_some_of _ _ hqr]
    change mul (concat p q hpq) r = mul p (concat q r hqr)
    have he := concat_congr_seams p q r hpq hqr
    by_cases hpqr : CanConcat (concat p q hpq) r
    · rw [mul_eq_some_of _ _ hpqr, mul_eq_some_of _ _ (he.mp hpqr),
        concat_assoc p q r hpq hqr hpqr (he.mp hpqr)]
    · rw [mul_eq_none_of_not _ _ hpqr, mul_eq_none_of_not _ _ (mt he.mpr hpqr)]
  · rw [mul_eq_some_of _ _ hpq, mul_eq_none_of_not _ _ hqr]
    exact mul_eq_none_of_not _ _ (mt (canConcat_right_of_left p q r hpq) hqr)
  · rw [mul_eq_none_of_not _ _ hpq, mul_eq_some_of _ _ hqr]
    exact (mul_eq_none_of_not _ _ (mt (canConcat_left_of_right p q r hqr) hpq)).symm
  · simp only [mul_eq_none_of_not _ _ hpq, mul_eq_none_of_not _ _ hqr, Option.bind_none]

theorem vertex_mul (v : Vertex s) (p : Path n s) :
    mul (vertex v) p = if v = p.start then some p else none := by
  classical
  by_cases h : v = p.start
  · subst v
    have hcan : CanConcat (vertex p.start) p :=
      ⟨rfl, by simpa only [vertex, List.nil_append] using p.isDescending⟩
    rw [mul_eq_some_of _ _ hcan, if_pos rfl]
    exact congrArg some (ext_data rfl rfl (List.nil_append p.arrows))
  · rw [if_neg h, mul_eq_none_of_not _ _ (fun hp => h hp.1)]

theorem mul_vertex (p : Path n s) (v : Vertex s) :
    mul p (vertex v) = if p.finish = v then some p else none := by
  classical
  by_cases h : p.finish = v
  · subst v
    have hcan : CanConcat p (vertex p.finish) :=
      ⟨rfl, by simpa only [vertex, List.append_nil] using p.isDescending⟩
    rw [mul_eq_some_of _ _ hcan, if_pos rfl]
    exact congrArg some (ext_data rfl rfl (List.append_nil p.arrows))
  · rw [if_neg h, mul_eq_none_of_not _ _ (fun hp => h hp.1)]

theorem arrow_mul_arrow (a b : Arrow n s) :
    (mul (arrow a) (arrow b)).isSome ↔ target a = source b ∧ rank b < rank a := by
  classical
  change (if h : CanConcat (arrow a) (arrow b) then
      some (concat (arrow a) (arrow b) h) else none).isSome ↔ _
  have h : CanConcat (arrow a) (arrow b) ↔ target a = source b ∧ rank b < rank a := by
    simp [CanConcat, arrow, List.isChain_cons_cons, Descends]
  split_ifs with hp <;> simp [← h, hp]

theorem arrows_nodup (p : Path n s) : p.arrows.Nodup := by
  let : Trans (@Descends n s) Descends Descends := ⟨fun h h' => Nat.lt_trans h' h⟩
  refine (List.isChain_iff_pairwise.mp p.isDescending).imp ?_
  intro a b h e
  subst b
  exact (Nat.lt_irrefl _) h

instance : Finite (Path n s) := by
  let pack (p : Path n s) : Vertex s × Vertex s × {as : List (Arrow n s) // as.Nodup} :=
    (p.start, p.finish, ⟨p.arrows, p.arrows_nodup⟩)
  apply Finite.of_injective pack
  intro p q h
  exact ext_data (congrArg Prod.fst h) (congrArg (fun r => r.2.1) h)
    (congrArg (fun r => r.2.2.1) h)

theorem canConcat_arrow_iff (a : Arrow n s) (p : Path n s) :
    CanConcat (arrow a) p ↔
      target a = p.start ∧ ∀ b ∈ p.arrows.head?, Descends a b := by
  simp [CanConcat, arrow, List.isChain_cons, p.isDescending]

theorem arrow_mul_eq_some_injective (a : Arrow n s) {p q r : Path n s}
    (hp : mul (arrow a) p = some r) (hq : mul (arrow a) q = some r) : p = q := by
  classical
  have hpc : CanConcat (arrow a) p := by
    by_contra h
    rw [mul_eq_none_of_not _ _ h] at hp
    contradiction
  have hqc : CanConcat (arrow a) q := by
    by_contra h
    rw [mul_eq_none_of_not _ _ h] at hq
    contradiction
  rw [mul_eq_some_of _ _ hpc, Option.some.injEq] at hp
  rw [mul_eq_some_of _ _ hqc, Option.some.injEq] at hq
  have he := hp.trans hq.symm
  have hfinish := congrArg Path.finish he
  change p.finish = q.finish at hfinish
  have hword : a :: p.arrows = a :: q.arrows := congrArg Path.arrows he
  exact ext_data (hpc.1.symm.trans hqc.1) hfinish (List.cons.inj hword).2

theorem beginsWith_iff (a : Arrow n s) (r : Path n s) :
    (∃ p : Path n s, mul (arrow a) p = some r) ↔ r.arrows.head? = some a := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    have hpc : CanConcat (arrow a) p := by
      by_contra h
      rw [mul_eq_none_of_not _ _ h] at hp
      contradiction
    rw [mul_eq_some_of _ _ hpc, Option.some.injEq] at hp
    rw [← hp]
    rfl
  · rcases r with ⟨v, w, as, hw, hd⟩
    cases as with
    | nil => simp
    | cons b bs =>
      intro hab
      have hba : b = a := by simpa using hab
      subst b
      cases hw with
      | cons a hwalk =>
        let p : Path n s := ⟨target a, w, bs, hwalk, hd.tail⟩
        have h : CanConcat (arrow a) p := ⟨rfl, hd⟩
        exact ⟨p, (mul_eq_some_of _ _ h).trans (congrArg some (ext_data rfl rfl rfl))⟩

end Path


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open MO312427ArrowChains

universe u
variable {K : Type u} [CommRing K] {n s : ℕ}

abbrev Coefficients (K : Type u) [Zero K] (n s : ℕ) := Path n s →₀ K

noncomputable def basisOption (p : Option (Path n s)) : Coefficients K n s :=
  p.elim 0 fun q => Finsupp.single q 1

noncomputable def linearMul : Coefficients K n s →ₗ[K] Coefficients K n s →ₗ[K] Coefficients K n s :=
  Finsupp.lsum K fun p =>
    (LinearMap.id : K →ₗ[K] K).smulRight
      (Finsupp.lsum K fun q =>
        (LinearMap.id : K →ₗ[K] K).smulRight (basisOption (p.mul q)))

noncomputable def mul (x y : Coefficients K n s) : Coefficients K n s :=
  linearMul x y

@[simp] theorem mul_zero (x : Coefficients K n s) : mul x 0 = 0 :=
  (linearMul x).map_zero

@[simp] theorem zero_mul (x : Coefficients K n s) : mul 0 x = 0 := by
  simp [mul]

theorem mul_add (x y z : Coefficients K n s) : mul x (y + z) = mul x y + mul x z :=
  (linearMul x).map_add y z

theorem add_mul (x y z : Coefficients K n s) : mul (x + y) z = mul x z + mul y z := by
  simp [mul]

theorem mul_smul (a : K) (x y : Coefficients K n s) : mul x (a • y) = a • mul x y :=
  (linearMul x).map_smul a y

theorem smul_mul (a : K) (x y : Coefficients K n s) : mul (a • x) y = a • mul x y := by
  simp [mul]

theorem mul_single_single (p q : Path n s) (a b : K) :
    mul (Finsupp.single p a) (Finsupp.single q b) = (a * b) • basisOption (p.mul q) := by
  simp [mul, linearMul, Finsupp.lsum_single, smul_smul]

theorem mul_basis_assoc (p q r : Path n s) :
    mul (basisOption (p.mul q)) (Finsupp.single r (1 : K)) =
      mul (Finsupp.single p 1) (basisOption (q.mul r)) := by
  have h := congrArg (basisOption (K := K)) (Path.mul_assoc p q r)
  cases hpq : p.mul q <;> cases hqr : q.mul r <;>
    simpa [basisOption, hpq, hqr, mul_single_single] using h

theorem mul_assoc (x y z : Coefficients K n s) : mul (mul x y) z = mul x (mul y z) := by
  have hsingle (p q r : Path n s) (a b c : K) :
      mul (mul (Finsupp.single p a) (Finsupp.single q b)) (Finsupp.single r c) =
        mul (Finsupp.single p a) (mul (Finsupp.single q b) (Finsupp.single r c)) := by
    have hs (l : Path n s) (v : K) : (Finsupp.single l v : Coefficients K n s) =
        v • Finsupp.single l (1 : K) := by simp [Finsupp.smul_single]
    rw [hs p, hs q, hs r]
    simp only [smul_mul, mul_smul]
    simp only [mul_single_single, one_mul, one_smul, mul_basis_assoc]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, h₁, h₂]
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]
    | single q b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [mul_add, h₁, h₂]
      | single r c => exact hsingle p q r a b c

noncomputable def unit : Coefficients K n s :=
  ∑ v : Vertex s, Finsupp.single (Path.vertex v) 1

theorem unit_mul (x : Coefficients K n s) : mul unit x = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, hf, hg]
  | single p a =>
    change linearMul (∑ v : Vertex s, Finsupp.single (Path.vertex v) 1)
      (Finsupp.single p a) = Finsupp.single p a
    rw [map_sum, LinearMap.sum_apply]
    change (∑ v : Vertex s, mul (Finsupp.single (Path.vertex v) 1) (Finsupp.single p a)) = _
    have hv (v : Vertex s) :
        mul (Finsupp.single (Path.vertex v) (1 : K)) (Finsupp.single p a) =
          if v = p.start then Finsupp.single p a else 0 := by
      rw [mul_single_single, one_mul, Path.vertex_mul]
      split <;> simp [basisOption, Finsupp.smul_single]
    simp_rw [hv]
    exact Fintype.sum_ite_eq' p.start (fun _ => Finsupp.single p a)

theorem mul_unit (x : Coefficients K n s) : mul x unit = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, hf, hg]
  | single p a =>
    change linearMul (Finsupp.single p a) (∑ v : Vertex s, Finsupp.single (Path.vertex v) 1) =
      Finsupp.single p a
    rw [map_sum]
    change (∑ v : Vertex s, mul (Finsupp.single p a) (Finsupp.single (Path.vertex v) 1)) = _
    have hv (v : Vertex s) :
        mul (Finsupp.single p a) (Finsupp.single (Path.vertex v) (1 : K)) =
          if p.finish = v then Finsupp.single p a else 0 := by
      rw [mul_single_single, mul_one, Path.mul_vertex]
      split <;> simp [basisOption, Finsupp.smul_single]
    simp_rw [hv]
    exact Fintype.sum_ite_eq p.finish (fun _ => Finsupp.single p a)

def Carrier (K : Type u) [Zero K] (n s : ℕ) := Coefficients K n s

noncomputable instance : AddCommGroup (Carrier K n s) :=
  show AddCommGroup (Coefficients K n s) from inferInstance

instance : FunLike (Carrier K n s) (Path n s) K :=
  show FunLike (Coefficients K n s) (Path n s) K from inferInstance

noncomputable instance : Module K (Carrier K n s) :=
  show Module K (Coefficients K n s) from inferInstance

noncomputable instance : Ring (Carrier K n s) where
  mul := mul
  one := unit
  mul_assoc := mul_assoc
  one_mul := unit_mul
  mul_one := mul_unit
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  __ := (inferInstance : AddCommGroup (Carrier K n s))

noncomputable instance : Algebra K (Carrier K n s) :=
  Algebra.ofModule smul_mul (fun a x y => mul_smul a x y)

instance : Module.Finite K (Carrier K n s) :=
  show Module.Finite K (Coefficients K n s) from
    Module.finite_finsupp_self_iff.mpr (Or.inr inferInstance)


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open MO312427ArrowChains

universe u
variable {K : Type u} [CommRing K] {n s : ℕ}

private theorem walk_nil_finish {a b : Vertex s} (h : Walk (n := n) a [] b) : b = a := by
  cases h
  rfl

theorem Path.empty_eq_vertex (p : Path n s) (h : p.arrows = []) :
    p = vertex p.start := by
  have hw := p.isWalk
  rw [h] at hw
  have hf := walk_nil_finish hw
  exact ext_data rfl hf h

theorem Path.concat_eq_vertex_iff (p q : Path n s) (v : Vertex s) (h : p.CanConcat q) :
    p.concat q h = vertex v ↔ p = vertex v ∧ q = vertex v := by
  constructor
  · intro he
    have hs := congrArg Path.start he
    have hf := congrArg Path.finish he
    have ha := congrArg Path.arrows he
    change p.start = v at hs
    change q.finish = v at hf
    change p.arrows ++ q.arrows = [] at ha
    obtain ⟨hp, hq⟩ := List.append_eq_nil_iff.mp ha
    have hp' := p.empty_eq_vertex hp
    have hq' := q.empty_eq_vertex hq
    refine ⟨hp'.trans (congrArg vertex hs), hq'.trans (congrArg vertex ?_)⟩
    rwa [hq'] at hf
  · rintro ⟨rfl, rfl⟩
    exact ext_data rfl rfl rfl

noncomputable def basis (p : Path n s) (a : K) : Carrier K n s := Finsupp.single p a

def toCoeffs (x : Carrier K n s) : Coefficients K n s := x

theorem ext_coeffs (x y : Carrier K n s) (h : ∀ p, x p = y p) : x = y :=
  Finsupp.ext h

@[simp] theorem coeff_zero (p : Path n s) : (0 : Carrier K n s) p = 0 := rfl

@[simp] theorem coeff_add (x y : Carrier K n s) (p : Path n s) :
    (x + y) p = x p + y p := rfl

theorem basis_vertex_mul (v : Vertex s) (p : Path n s) (a : K) :
    basis (Path.vertex v) (1 : K) * basis p a =
      if v = p.start then basis p a else 0 := by
  classical
  change mul (Finsupp.single (Path.vertex v) 1) (Finsupp.single p a) = _
  rw [mul_single_single, one_mul, Path.vertex_mul]
  split <;> (simp [basis, basisOption, Finsupp.smul_single] <;> rfl)

theorem basis_mul_vertex (p : Path n s) (v : Vertex s) (a : K) :
    basis p a * basis (Path.vertex v) (1 : K) =
      if p.finish = v then basis p a else 0 := by
  classical
  change mul (Finsupp.single p a) (Finsupp.single (Path.vertex v) 1) = _
  rw [mul_single_single, mul_one, Path.mul_vertex]
  split <;> (simp [basis, basisOption, Finsupp.smul_single] <;> rfl)

theorem basis_vertex_idempotent (v : Vertex s) :
    IsIdempotentElem (basis (Path.vertex (n := n) v) (1 : K)) := by
  classical
  exact (basis_vertex_mul v (Path.vertex v) 1).trans (if_pos rfl)

theorem vertex_single_mul_single (v : Vertex s) (p q : Path n s) (a b : K) :
    (mul (Finsupp.single p a) (Finsupp.single q b)) (Path.vertex v) =
      Finsupp.single p a (Path.vertex v) * Finsupp.single q b (Path.vertex v) := by
  classical
  rw [mul_single_single]
  by_cases hh : p.CanConcat q
  · rw [Path.mul_eq_some_of _ _ hh]
    change ((a * b) • Finsupp.single (p.concat q hh) (1 : K)) (Path.vertex v) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [Finsupp.single_apply, p.concat_eq_vertex_iff q v hh]
    by_cases hp : p = Path.vertex v <;> by_cases hq : q = Path.vertex v <;> simp [hp, hq]
  · rw [Path.mul_eq_none_of_not _ _ hh]
    by_cases hp : p = Path.vertex v <;> by_cases hq : q = Path.vertex v
    · subst p
      subst q
      exact (hh ⟨rfl, by simp [Path.vertex]⟩).elim
    all_goals simp [basisOption, hp, hq, eq_comm]

theorem vertex_mul_coeff_aux (v : Vertex s) (x y : Coefficients K n s) :
    (mul x y) (Path.vertex v) = x (Path.vertex v) * y (Path.vertex v) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, Finsupp.add_apply, h₁, h₂, _root_.add_mul]
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, Finsupp.add_apply, h₁, h₂, _root_.mul_add]
    | single q b => exact vertex_single_mul_single v p q a b

theorem vertex_mul_coeff (v : Vertex s) (x y : Carrier K n s) :
    (x * y) (Path.vertex v) = x (Path.vertex v) * y (Path.vertex v) :=
  vertex_mul_coeff_aux v (toCoeffs x) (toCoeffs y)

theorem vertex_single_coeff (u v : Vertex s) (a : K) :
    Finsupp.single (Path.vertex (n := n) u) a (Path.vertex v) =
      if u = v then a else 0 := by
  classical
  by_cases h : u = v
  · subst u
    simp
  · have hp : (Path.vertex (n := n) v) ≠ Path.vertex u :=
      fun e => h (congrArg Path.start e).symm
    simp [h, hp]
noncomputable def vertexCoeffs : Carrier K n s →+* (Vertex s → K) where
  toFun x v := x (Path.vertex v)
  map_one' := by
    classical
    funext v
    change (∑ u : Vertex s, Finsupp.single (Path.vertex u) (1 : K)) (Path.vertex v) = 1
    rw [Finsupp.finsetSum_apply]
    simp_rw [vertex_single_coeff]
    exact Fintype.sum_ite_eq' v (fun _ => 1)
  map_mul' x y := funext fun v => vertex_mul_coeff v x y
  map_zero' := rfl
  map_add' _ _ := rfl

theorem vertexCoeffs_surjective :
    Function.Surjective (vertexCoeffs (K := K) (n := n) (s := s)) := by
  classical
  intro h
  refine ⟨∑ u : Vertex s, Finsupp.single (Path.vertex u) (h u), ?_⟩
  funext v
  change (∑ u : Vertex s, Finsupp.single (Path.vertex u) (h u)) (Path.vertex v) = h v
  rw [Finsupp.finsetSum_apply]
  simp_rw [vertex_single_coeff]
  exact Fintype.sum_ite_eq' v h

noncomputable def vertexIdeal : Ideal (Carrier K n s) :=
  RingHom.ker vertexCoeffs

instance : (vertexIdeal (K := K) (n := n) (s := s)).IsTwoSided :=
  show (RingHom.ker (vertexCoeffs (K := K) (n := n) (s := s))).IsTwoSided from inferInstance

noncomputable def quotientVertices : (Carrier K n s) ⧸ (vertexIdeal (K := K) (n := n) (s := s))
    ≃+* (Vertex s → K) :=
  RingHom.quotientKerEquivOfSurjective vertexCoeffs_surjective

def Long (d : ℕ) (x : Carrier K n s) : Prop :=
  ∀ p : Path n s, p.arrows.length < d → x p = 0

theorem mem_vertexIdeal_iff {x : Carrier K n s} :
    x ∈ vertexIdeal ↔ Long 1 x := by
  constructor
  · intro hx p hp
    have hnil : p.arrows = [] := List.length_eq_zero_iff.mp (by omega)
    have hzero : vertexCoeffs x = 0 := RingHom.mem_ker.mp hx
    rw [p.empty_eq_vertex hnil]
    exact congrFun hzero p.start
  · intro hx
    apply RingHom.mem_ker.mpr
    funext v
    exact hx (Path.vertex v) (by simp [Path.vertex])

theorem mul_eq_sum (x y : Coefficients K n s) :
    mul x y = Finsupp.sum x fun p a => Finsupp.sum y fun q b => (a * b) • basisOption (p.mul q) := by
  rw [mul, linearMul, Finsupp.lsum_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.id_coe, id_eq, LinearMap.smul_apply, Finsupp.lsum_apply, Finset.smul_sum, smul_smul]
theorem mul_long {d e : ℕ} {x y : Carrier K n s} (hx : Long d x) (hy : Long e y) :
    Long (d + e) (x * y) := by
  classical
  intro t ht
  change (mul (toCoeffs x) (toCoeffs y)) t = 0
  rw [mul_eq_sum, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  have hpd : d ≤ p.arrows.length := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hp (hx p h)
  have hqe : e ≤ q.arrows.length := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hq (hy q h)
  by_cases hc : p.CanConcat q
  · rw [Path.mul_eq_some_of _ _ hc]
    have ht' : t ≠ p.concat q hc := by
      intro he
      rw [he] at ht
      change (p.arrows ++ q.arrows).length < d + e at ht
      rw [List.length_append] at ht
      omega
    simp [basisOption, Finsupp.smul_single, ht']
  · simp [Path.mul_eq_none_of_not _ _ hc, basisOption]

noncomputable def degreeIdeal (d : ℕ) : Ideal (Carrier K n s) where
  carrier := {x | Long d x}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy p hp := by rw [coeff_add, hx p hp, hy p hp, add_zero]
  smul_mem' a x hx := by
    change Long d (a * x)
    simpa only [Nat.zero_add] using mul_long (show Long 0 a from fun _ h => (Nat.not_lt_zero _ h).elim) hx

theorem vertexIdeal_pow_le (d : ℕ) :
    (vertexIdeal (K := K) (n := n) (s := s)) ^ d ≤ degreeIdeal d := by
  induction d with
  | zero =>
    intro x _
    exact fun _ hp => (Nat.not_lt_zero _ hp).elim
  | succ j ih =>
    rw [Submodule.pow_succ]
    exact Ideal.mul_le.mpr fun _ hx _ hy => mul_long (ih hx) (mem_vertexIdeal_iff.mp hy)

theorem vertexIdeal_isNilpotent :
    IsNilpotent (vertexIdeal (K := K) (n := n) (s := s)) := by
  classical
  let d := Fintype.card (Arrow n s) + 1
  refine ⟨d, le_antisymm ?_ bot_le⟩
  intro x hx
  have h := vertexIdeal_pow_le d hx
  change Long d x at h
  apply Ideal.mem_bot.mpr
  apply ext_coeffs
  intro p
  have hlen : p.arrows.length ≤ Fintype.card (Arrow n s) := by
    rw [← List.toFinset_card_of_nodup p.arrows_nodup]
    exact Finset.card_le_univ _
  exact h p (Nat.lt_succ_of_le hlen)


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open MO312427ArrowChains

universe u
variable {K : Type u} [CommRing K] {n s : ℕ}

noncomputable def opVertexCoeffs : (Carrier K n s)ᵐᵒᵖ →+* (Vertex s → K) where
  toFun x := vertexCoeffs x.unop
  map_one' := map_one vertexCoeffs
  map_mul' x y := by rw [MulOpposite.unop_mul, map_mul, mul_comm]
  map_zero' := map_zero vertexCoeffs
  map_add' x y := map_add vertexCoeffs x.unop y.unop

theorem opVertexCoeffs_surjective :
    Function.Surjective (opVertexCoeffs (K := K) (n := n) (s := s)) := by
  intro y
  obtain ⟨x, hx⟩ := vertexCoeffs_surjective y
  exact ⟨MulOpposite.op x, hx⟩

noncomputable def opVertexIdeal : Ideal (Carrier K n s)ᵐᵒᵖ :=
  RingHom.ker opVertexCoeffs

instance : (opVertexIdeal (K := K) (n := n) (s := s)).IsTwoSided :=
  show (RingHom.ker (opVertexCoeffs (K := K) (n := n) (s := s))).IsTwoSided from inferInstance

noncomputable def opQuotientVertices :
    (Carrier K n s)ᵐᵒᵖ ⧸ (opVertexIdeal (K := K) (n := n) (s := s)) ≃+* (Vertex s → K) :=
  RingHom.quotientKerEquivOfSurjective opVertexCoeffs_surjective

theorem mem_opVertexIdeal_iff {x : (Carrier K n s)ᵐᵒᵖ} :
    x ∈ opVertexIdeal ↔ Long 1 x.unop :=
  mem_vertexIdeal_iff

noncomputable def opDegreeIdeal (d : ℕ) : Ideal (Carrier K n s)ᵐᵒᵖ where
  carrier := {x | Long d x.unop}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy p hp := by rw [MulOpposite.unop_add, coeff_add, hx p hp, hy p hp, add_zero]
  smul_mem' a x hx := by
    change Long d (x.unop * a.unop)
    simpa only [Nat.add_zero] using mul_long hx
      (show Long 0 a.unop from fun _ h => (Nat.not_lt_zero _ h).elim)

theorem opVertexIdeal_pow_le (d : ℕ) :
    (opVertexIdeal (K := K) (n := n) (s := s)) ^ d ≤ opDegreeIdeal d := by
  induction d with
  | zero =>
    intro x _
    exact fun _ hp => (Nat.not_lt_zero _ hp).elim
  | succ j ih =>
    rw [Submodule.pow_succ]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change Long (j + 1) (y.unop * x.unop)
    simpa only [Nat.add_comm 1 j] using mul_long (mem_opVertexIdeal_iff.mp hy) (ih hx)

theorem opVertexIdeal_isNilpotent :
    IsNilpotent (opVertexIdeal (K := K) (n := n) (s := s)) := by
  classical
  let d := Fintype.card (Arrow n s) + 1
  refine ⟨d, le_antisymm ?_ bot_le⟩
  intro x hx
  have h := opVertexIdeal_pow_le d hx
  change Long d x.unop at h
  apply Ideal.mem_bot.mpr
  apply MulOpposite.unop_injective
  apply ext_coeffs
  intro p
  have hlen : p.arrows.length ≤ Fintype.card (Arrow n s) := by
    rw [← List.toFinset_card_of_nodup p.arrows_nodup]
    exact Finset.card_le_univ _
  exact h p (Nat.lt_succ_of_le hlen)


end MO312427PathAlgebra

namespace Mo312427

open CategoryTheory MO312427ArrowChains MO312427PathAlgebra

universe u

theorem solution_from_profiles
    (h : ∀ (n s : ℕ), 0 < n → ∀ v : Vertex s,
      projectiveDimension (coordinateSimple
        (opVertexCoeffs (K := ULift.{u} (ZMod 2)) (n := n) (s := s)) v) =
          (profile n s v : WithBot ℕ∞)) :
    type_of% @_root_.OMA.S_mo_312427.main.{u} := by
  intro n t hn ht
  let s := t - 2
  have hts : t = 2 + s := by dsimp [s]; omega
  let e : Fin t ≃ Vertex s := (finCongr hts).trans finSumFinEquiv.symm
  have hBound (v : Vertex s) : profile n s v ≤ n := by
    cases v with
    | inl i => exact Nat.sub_le n i.val
    | inr i => exact le_rfl
  have hAttain : ∃ v : Vertex s, profile n s v = n := ⟨.inl 0, Nat.sub_zero n⟩
  have hSum : ∑ v : Vertex s, profile n s v = n * t - 1 := by
    rw [profile_sum n s (by omega : 0 < n), show s + 2 = t by omega]
  let q := opVertexCoeffs (K := ULift.{u} (ZMod 2)) (n := n) (s := s)
  have hNil : IsNilpotent (RingHom.ker q) := by
    change IsNilpotent (opVertexIdeal (K := ULift.{u} (ZMod 2)) (n := n) (s := s))
    exact opVertexIdeal_isNilpotent
  exact finite_algebra_witness n t e q opVertexCoeffs_surjective hNil (profile n s)
    (h n s (by omega)) hBound hAttain hSum


end Mo312427

namespace Mo312427

open CategoryTheory CategoryTheory.Limits
open MO312427ArrowChains
open scoped DirectSum ENat

universe u

/-- A linear presentation with a projective middle term and the indicated
kernel summands. A nonempty kernel index prevents a splitting. -/
structure CoverBy {R : Type u} [Ring R] (ι : Type u)
    (F : ι → ModuleCat.{u} R) (X : ModuleCat.{u} R) where
  P : ModuleCat.{u} R
  map : P →ₗ[R] X
  surj : Function.Surjective map
  projective : Projective P
  kernel : LinearMap.ker map ≃ₗ[R] ⨁ i, F i
  nonsplit : Nonempty ι → ¬ ∃ t : X →ₗ[R] P, Function.RightInverse t map

section CoverBy

variable {R : Type u} [Ring R] {ι : Type u}
  {F : ι → ModuleCat.{u} R} {X : ModuleCat.{u} R}

theorem CoverBy.dimension_of_empty (T : CoverBy ι F X) (hι : IsEmpty ι)
    (hX : Nontrivial X) : projectiveDimension X = (0 : WithBot ℕ∞) := by
  have : IsEmpty ι := hι
  have : Subsingleton (⨁ i, F i) := ⟨fun x y => by
    apply DFinsupp.ext
    intro i
    exact isEmptyElim i⟩
  have : Subsingleton (LinearMap.ker T.map) := T.kernel.injective.subsingleton
  have hInjective : Function.Injective T.map := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker T.map) 0
    exact congrArg Subtype.val hx'
  let e := LinearEquiv.ofBijective T.map ⟨hInjective, T.surj⟩
  have : Nontrivial X := hX
  have : Nontrivial T.P := e.symm.injective.nontrivial
  rw [← ModuleCat.projectiveDimension_eq_of_linearEquiv e]
  have : Projective T.P := T.projective
  exact ModuleCat.projectiveDimension_eq_zero_of_projective T.P

theorem CoverBy.dimension_of_max (T : CoverBy ι F X) (d : ℕ) (i : ι)
    (hmax : ∀ j, projectiveDimension (F j) ≤ (d : WithBot ℕ∞))
    (hi : projectiveDimension (F i) = (d : WithBot ℕ∞)) :
    projectiveDimension X = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  let S := T.map.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer T.surj
  have hnonsplit : ¬ ∃ t : S.X₃ ⟶ S.X₂, t ≫ S.g = 𝟙 S.X₃ := by
    rintro ⟨t, ht⟩
    refine T.nonsplit ⟨i⟩ ⟨t.hom, fun x => ?_⟩
    exact congrArg (fun f : S.X₃ ⟶ S.X₃ => f x) ht
  have hK : projectiveDimension S.X₁ = (d : WithBot ℕ∞) := by
    change projectiveDimension (ModuleCat.of R (LinearMap.ker T.map)) = _
    rw [ModuleCat.projectiveDimension_eq_of_linearEquiv
      (M := ModuleCat.of R (LinearMap.ker T.map))
      (N := ModuleCat.of R (⨁ i, F i)) T.kernel]
    refine le_antisymm (dimension_directSum_le F d hmax) ?_
    rw [← hi]
    exact dimension_le_directSum F i
  exact dimension_of_nonsplit_quotient hS T.projective hnonsplit d hK

end CoverBy

/-- The arrow relations that can follow a given arrow. The lift keeps the
direct-sum indices in the same universe as the module category. -/
abbrev ForbiddenFollower.{v} {n s : ℕ} (a : Arrow n s) :=
  ULift.{v} {b : Arrow n s // target a = source b ∧ rank a < rank b}

/-- Arrows leaving the given vertex. -/
abbrev OutgoingArrow.{v} (n : ℕ) {s : ℕ} (v : Vertex s) :=
  ULift.{v} {a : Arrow n s // source a = v}

/-- Longest remaining increasing walk once an arrow has been chosen. -/
def arrowHeight {n s : ℕ} : Arrow n s → ℕ
  | .inl _ => n - 1
  | .inr i => n - (i.val + 1)

theorem follower_height_bound {n s : ℕ} {a : Arrow n s} (b : ForbiddenFollower.{u} a) :
    arrowHeight b.down.val + 1 ≤ arrowHeight a := by
  rcases b with ⟨⟨b,hcomp,hrank⟩⟩
  cases a with
  | inl x =>
    cases b with
    | inl y => exact (Nat.lt_irrefl 0 hrank).elim
    | inr j =>
      have hj := Fin.ext_iff.mp (Sum.inl.inj hcomp)
      change 1 = j.val % 2 at hj
      change n - (j.val + 1) + 1 ≤ n - 1
      have hjn := j.isLt
      omega
  | inr i =>
    cases b with
    | inl y => exact (Nat.not_lt_zero _ hrank).elim
    | inr j =>
      change i.val + 1 < j.val + 1 at hrank
      change n - (j.val + 1) + 1 ≤ n - (i.val + 1)
      have hjn := j.isLt
      omega

theorem follower_height_attained {n s : ℕ} (a : Arrow n s) (ha : 0 < arrowHeight a) :
    ∃ b : ForbiddenFollower.{u} a, arrowHeight b.down.val + 1 = arrowHeight a := by
  cases a with
  | inl x =>
    change 0 < n - 1 at ha
    let j : Fin n := ⟨1, by omega⟩
    refine ⟨⟨⟨Sum.inr j, ?_, ?_⟩⟩, ?_⟩
    · rfl
    · change 0 < j.val + 1
      omega
    · change n - (1 + 1) + 1 = n - 1
      omega
  | inr i =>
    change 0 < n - (i.val + 1) at ha
    let j : Fin n := ⟨i.val + 1, by omega⟩
    refine ⟨⟨⟨Sum.inr j, ?_, ?_⟩⟩, ?_⟩
    · rfl
    · change i.val + 1 < (i.val + 1) + 1
      omega
    · change n - ((i.val + 1) + 1) + 1 = n - (i.val + 1)
      omega

theorem outgoing_height_bound {n s : ℕ} (hn : 0 < n) {v : Vertex s}
    (a : OutgoingArrow.{u} n v) : arrowHeight a.down.val + 1 ≤ profile n s v := by
  rcases a with ⟨⟨a,ha⟩⟩
  cases a with
  | inl x =>
    change Sum.inr x = v at ha
    subst v
    change n - 1 + 1 ≤ n
    omega
  | inr j =>
    change Sum.inl (parity j.val) = v at ha
    subst v
    change n - (j.val + 1) + 1 ≤ n - j.val % 2
    have hj := j.isLt
    have hm := Nat.mod_le j.val 2
    omega

theorem outgoing_height_attained {n s : ℕ} (hn : 0 < n) (v : Vertex s)
    (hv : 0 < profile n s v) :
    ∃ a : OutgoingArrow.{u} n v, arrowHeight a.down.val + 1 = profile n s v := by
  cases v with
  | inl i =>
    change 0 < n - i.val at hv
    let j : Fin n := ⟨i.val, by omega⟩
    refine ⟨⟨⟨Sum.inr j, ?_⟩⟩, ?_⟩
    · apply congrArg Sum.inl
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    · change n - (i.val + 1) + 1 = n - i.val
      omega
  | inr x =>
    refine ⟨⟨⟨Sum.inl x, rfl⟩⟩, ?_⟩
    change n - 1 + 1 = n
    omega

section Profile

variable {R : Type u} [Ring R] {n s : ℕ}

theorem arrow_projective_profile (A : Arrow n s → ModuleCat.{u} R)
    (hA : ∀ a, Nontrivial (A a))
    (step : ∀ a, CoverBy (ForbiddenFollower.{u} a) (fun b => A b.down.val) (A a))
    (a : Arrow n s) :
    projectiveDimension (A a) = (arrowHeight a : WithBot ℕ∞) := by
  have H (d : ℕ) : ∀ a : Arrow n s, arrowHeight a = d →
      projectiveDimension (A a) = (d : WithBot ℕ∞) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a ha
      cases d with
      | zero =>
        apply (step a).dimension_of_empty _ (hA a)
        refine ⟨fun b => ?_⟩
        have hb := follower_height_bound b
        omega
      | succ d =>
        obtain ⟨b,hb⟩ := follower_height_attained a (by omega)
        apply (step a).dimension_of_max d b
        · intro c
          have hc := follower_height_bound c
          rw [ih (arrowHeight c.down.val) (by omega) c.down.val rfl]
          exact_mod_cast (show arrowHeight c.down.val ≤ d by omega)
        · rw [ih (arrowHeight b.down.val) (by omega) b.down.val rfl]
          exact_mod_cast (show arrowHeight b.down.val = d by omega)
  exact H (arrowHeight a) a rfl

/-- Once the vertex and arrow presentations are known, the computed
combinatorial profile is exactly the projective dimension profile. -/
theorem vertex_projective_profile (hn : 0 < n) (A : Arrow n s → ModuleCat.{u} R)
    (S : Vertex s → ModuleCat.{u} R)
    (hA : ∀ a, Nontrivial (A a)) (hS : ∀ v, Nontrivial (S v))
    (arrowStep : ∀ a, CoverBy (ForbiddenFollower.{u} a) (fun b => A b.down.val) (A a))
    (vertexStep : ∀ v, CoverBy (OutgoingArrow.{u} n v) (fun a => A a.down.val) (S v))
    (v : Vertex s) :
    projectiveDimension (S v) = (profile n s v : WithBot ℕ∞) := by
  generalize hd : profile n s v = d
  cases d with
  | zero =>
    apply (vertexStep v).dimension_of_empty _ (hS v)
    refine ⟨fun a => ?_⟩
    have ha := outgoing_height_bound hn a
    omega
  | succ d =>
    obtain ⟨a,ha⟩ := outgoing_height_attained hn v (by omega)
    apply (vertexStep v).dimension_of_max d a
    · intro b
      have hb := outgoing_height_bound hn b
      rw [arrow_projective_profile A hA arrowStep]
      exact_mod_cast (show arrowHeight b.down.val ≤ d by omega)
    · rw [arrow_projective_profile A hA arrowStep]
      exact_mod_cast (show arrowHeight a.down.val = d by omega)

end Profile


end Mo312427

namespace Mo312427

variable {R : Type*} [Ring R]

/-- The left ideal consisting of the elements fixed by right multiplication by an idempotent. -/
def leftIdempotentIdeal (e : R) : Submodule R R where
  carrier := {x | x * e = x}
  zero_mem' := zero_mul e
  add_mem' := by
    intro a b ha hb
    change (a + b) * e = a + b
    rw [add_mul, ha, hb]
  smul_mem' := by
    intro a b hb
    change (a * b) * e = a * b
    rw [mul_assoc, hb]

theorem leftIdempotentIdeal_projective (e : R) (h : IsIdempotentElem e) :
    Module.Projective R (leftIdempotentIdeal e) := by
  let project : R →ₗ[R] leftIdempotentIdeal e :=
    { toFun := fun x => ⟨x * e, by change (x * e) * e = x * e; rw [mul_assoc, h.eq]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y e)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x e) }
  exact Module.Projective.of_split (leftIdempotentIdeal e).subtype project (by
    apply LinearMap.ext
    intro x
    exact Subtype.ext x.property)

/-- A split quotient of a vertex projective with a nil kernel has zero kernel. -/
theorem injective_of_split_of_nil_kernel {M : Type*} [AddCommGroup M] [Module R M]
    (e : R) (he : IsIdempotentElem e) (f : leftIdempotentIdeal e →ₗ[R] M)
    (s : M →ₗ[R] leftIdempotentIdeal e) (hs : ∀ z, f (s z) = z)
    (hNil : ∀ x : leftIdempotentIdeal e, f x = 0 → IsNilpotent (x : R)) :
    Function.Injective f := by
  let p : leftIdempotentIdeal e →ₗ[R] leftIdempotentIdeal e := LinearMap.id - s.comp f
  have fp (x : leftIdempotentIdeal e) : f (p x) = 0 := by simp [p, hs]
  have fix (x : leftIdempotentIdeal e) (hx : f x = 0) : p x = x := by simp [p, hx]
  let a : leftIdempotentIdeal e := ⟨e, he.eq⟩
  have generate (x : leftIdempotentIdeal e) : (x : R) • a = x := Subtype.ext x.property
  let y := p a
  have idem : IsIdempotentElem (y : R) := by
    change (y : R) * (y : R) = (y : R)
    change (((y : R) • p a : leftIdempotentIdeal e) : R) = (y : R)
    rw [← p.map_smul, generate, fix y (fp a)]
  have hy : y = 0 := Subtype.ext (idem.eq_zero_of_isNilpotent (hNil y (fp a)))
  have pzero (x : leftIdempotentIdeal e) : p x = 0 := by
    conv_lhs => rw [← generate x]
    rw [p.map_smul]
    change (x : R) • y = 0
    rw [hy, smul_zero]
  intro x y hxy
  have hker : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp ((fix (x - y) hker).symm.trans (pzero (x - y)))


end Mo312427

namespace Mo312427

open CategoryTheory
open scoped DirectSum

universe u

variable {R : Type u} [Ring R] {ι : Type u}
  {F : ι → ModuleCat.{u} R} {X : ModuleCat.{u} R}

/-- Build the abstract cover from an idempotent ideal presentation. A putative
section would force its nil kernel to vanish, contrary to a nonzero summand. -/
noncomputable def CoverBy.ofIdempotent
    (e : R) (he : IsIdempotentElem e) (f : leftIdempotentIdeal e →ₗ[R] X)
    (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≃ₗ[R] ⨁ i, F i)
    (hnil : ∀ x : leftIdempotentIdeal e, f x = 0 → IsNilpotent (x : R))
    (hF : ∀ i, Nontrivial (F i)) : CoverBy ι F X where
  P := ModuleCat.of R (leftIdempotentIdeal e)
  map := f
  surj := hf
  projective := (IsProjective.iff_projective _).mp (leftIdempotentIdeal_projective e he)
  kernel := hker
  nonsplit := by
    classical
    rintro ⟨i⟩ ⟨t,ht⟩
    have hinj := injective_of_split_of_nil_kernel e he f t ht hnil
    have : Nontrivial (F i) := hF i
    obtain ⟨x,hx⟩ := exists_ne (0 : F i)
    let A : ι → Type u := fun j => F j
    let y := hker.symm (DirectSum.lof R ι A i x)
    have hy : y = 0 := by
      apply Subtype.ext
      apply hinj
      change f (y : leftIdempotentIdeal e) = f 0
      rw [map_zero]
      exact y.property
    have hzero : DirectSum.lof R ι A i x = 0 := by
      rw [← hker.apply_symm_apply (DirectSum.lof R ι A i x)]
      change hker y = 0
      rw [hy, map_zero]
    apply hx
    simpa [A] using congrArg (fun d : ⨁ i, F i => d i) hzero


end Mo312427

namespace Mo312427

open scoped DirectSum

universe u v w z

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {B : Type w} {D : Type z} [AddCommMonoid D] {ι : Type u} [Fintype ι]

/-- If the coordinates of a module are divided into disjoint blocks, a
submodule supported on their union is the direct sum of the block submodules.
The coordinate equivalence need only be additive. -/
noncomputable def directSumOfSupportBlocks (E : M ≃+ (B →₀ D))
    (K : Submodule R M) (F : ι → Submodule R M) (block : ι → B → Prop)
    (disjoint : ∀ i j b, block i b → block j b → i = j)
    (hK : ∀ x : M, x ∈ K ↔ ∀ b, E x b ≠ 0 → ∃ i, block i b)
    (hF : ∀ (i : ι) (x : M), x ∈ F i ↔ ∀ b, E x b ≠ 0 → block i b) :
    K ≃ₗ[R] ⨁ i, F i := by
  classical
  have hsub (i : ι) : F i ≤ K := by
    intro x hx
    exact (hK x).mpr (fun b hb => ⟨i, (hF i x).mp hx b hb⟩)
  let A : ι → Type v := fun i => F i
  let L : (⨁ i, F i) →ₗ[R] K :=
    DirectSum.toModule R ι K (fun i => Submodule.inclusion (hsub i))
  let coord (b : B) : (⨁ i, F i) →+ D :=
    (Finsupp.applyAddHom b).comp
      (E.toAddMonoidHom.comp (K.subtype.comp L).toAddMonoidHom)
  have hgen (i : ι) (x : F i) (b : B) :
      coord b (DirectSum.lof R ι A i x) = E (x : M) b := by
    change E (L (DirectSum.lof R ι A i x) : M) b = E (x : M) b
    rw [show L (DirectSum.lof R ι A i x) = Submodule.inclusion (hsub i) x by
      simp [L, A]]
    rfl
  have coordSum (x : ⨁ i, F i) (b : B) :
      E (L x : M) b = ∑ i, E (x i : M) b := by
    have hsum : (∑ i, DirectSum.lof R ι A i (x i)) = x :=
      DirectSum.sum_univ_of x
    change coord b x = _
    calc
      _ = coord b (∑ i, DirectSum.lof R ι A i (x i)) := congrArg (coord b) hsum.symm
      _ = _ := by simp only [map_sum, hgen]
  have hi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot (f := L)).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero := LinearMap.mem_ker.mp hx
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    apply E.injective
    ext b
    simp only [DFinsupp.zero_apply, Submodule.coe_zero, map_zero, Finsupp.zero_apply]
    have vanish (j : ι) (hj : ¬ block j b) : E (x j : M) b = 0 := by
      by_contra! h
      exact hj ((hF j _).mp (x j).property b h)
    by_cases hb : block i b
    · calc
        _ = ∑ j, E (x j : M) b := (Finset.sum_eq_single i
          (fun j _ hj => vanish j (fun h => hj (disjoint j i b h hb))) (by simp)).symm
        _ = 0 := by rw [← coordSum, hzero]; simp
    · exact vanish i hb
  have hs : Function.Surjective L := by
    intro x
    let y (i : ι) : F i := ⟨E.symm ((E (x : M)).filter (block i)),
      (hF i _).mpr (fun b hb => by
        by_contra! hi'
        have h := Finsupp.filter_apply_neg (block i) (E (x : M)) hi'
        exact hb (by simpa using h))⟩
    refine ⟨∑ i, DirectSum.lof R ι A i (y i), ?_⟩
    apply Subtype.ext
    apply E.injective
    ext b
    change coord b (∑ i, DirectSum.lof R ι A i (y i)) = E (x : M) b
    simp only [map_sum, hgen]
    have hvalue (i : ι) : E (y i : M) b = if block i b then E (x : M) b else 0 := by
      simp [y, Finsupp.filter_apply]
    simp_rw [hvalue]
    by_cases hb : E (x : M) b = 0
    · simp [hb]
    · obtain ⟨i,hi'⟩ := (hK _).mp x.property b hb
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg (fun h => hj (disjoint j i b h hi')))
        (by simp), if_pos hi']
  exact (LinearEquiv.ofBijective L ⟨hi, hs⟩).symm


end Mo312427

namespace Mo312427

universe u v

variable {A k : Type u} {I : Type v} [Ring A] [Field k]

/-- The quotient of a coordinate idempotent ideal by evaluation at its coordinate. -/
noncomputable def idempotentToCoordinate (q : A →+* (I → k)) (i : I) (e : A) :
    leftIdempotentIdeal e →ₗ[A] coordinateSimple q i where
  toFun x := q (x : A) i
  map_add' x y := congrFun (map_add q (x : A) (y : A)) i
  map_smul' a x := congrFun (map_mul q a (x : A)) i

theorem idempotentToCoordinate_surjective (q : A →+* (I → k)) (hq : Function.Surjective q)
    (i : I) (e : A) (he : IsIdempotentElem e) (hqi : q e i = 1) :
    Function.Surjective (idempotentToCoordinate q i e) := by
  intro x
  obtain ⟨a, ha⟩ := hq (fun _ => (show k from x))
  refine ⟨⟨a * e, ?_⟩, ?_⟩
  · change (a * e) * e = a * e
    rw [mul_assoc, he.eq]
  · change q (a * e) i = (show k from x)
    rw [map_mul, Pi.mul_apply, ha, hqi, mul_one]

theorem idempotentToCoordinate_eq_zero_iff (q : A →+* (I → k)) [DecidableEq I]
    (i : I) (e : A) (he : q e = Pi.single i (1 : k)) (x : leftIdempotentIdeal e) :
    idempotentToCoordinate q i e x = 0 ↔ (x : A) ∈ RingHom.ker q := by
  rw [RingHom.mem_ker]
  change q (x : A) i = 0 ↔ q (x : A) = 0
  constructor
  · intro hi
    ext j
    by_cases hj : j = i
    · subst j
      exact hi
    · have hx : q ((x : A) * e) j = q (x : A) j :=
        congrArg (fun a : A => q a j) x.property
      rw [map_mul, Pi.mul_apply, he, Pi.single_eq_of_ne hj, mul_zero] at hx
      exact hx.symm
  · intro h
    exact congrFun h i

theorem idempotentToCoordinate_nil_kernel (q : A →+* (I → k)) [DecidableEq I]
    (hNil : IsNilpotent (RingHom.ker q)) (i : I) (e : A)
    (he : q e = Pi.single i (1 : k)) (x : leftIdempotentIdeal e)
    (hx : idempotentToCoordinate q i e x = 0) : IsNilpotent (x : A) := by
  obtain ⟨N, hN⟩ := hNil
  have h := Ideal.pow_mem_pow ((idempotentToCoordinate_eq_zero_iff q i e he x).mp hx) N
  rw [hN] at h
  exact ⟨N, Ideal.mem_bot.mp h⟩


end Mo312427

namespace MO312427PathAlgebra

open CategoryTheory Mo312427 MO312427ArrowChains

universe u

variable {K : Type u} [CommRing K] {n s : ℕ}

theorem vertex_mul_apply (v : Vertex s) (f : Coefficients K n s) (p : Path n s) :
    (mul (Finsupp.single (Path.vertex v) (1 : K)) f) p =
      if v = p.start then f p else 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
      rw [mul_zero]
      split <;> rfl
  | add x y hx hy =>
      rw [mul_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
      split <;> simp
  | single q a =>
      have h : mul (Finsupp.single (Path.vertex v) 1) (Finsupp.single q a) =
          if v = q.start then Finsupp.single q a else 0 := by
        rw [mul_single_single, one_mul, Path.vertex_mul]
        split <;> simp [basisOption, Finsupp.smul_single]
      rw [h]
      by_cases hpq : p = q
      · subst p
        split <;> rfl
      · rw [Finsupp.single_eq_of_ne hpq]
        split <;> simp [Finsupp.single_eq_of_ne hpq]

noncomputable def opVertex (v : Vertex s) : (Carrier K n s)ᵐᵒᵖ :=
  MulOpposite.op (show Carrier K n s from Finsupp.single (Path.vertex v) (1 : K))

theorem opVertex_idempotent (v : Vertex s) :
    IsIdempotentElem (opVertex (K := K) (n := n) v) := by
  apply MulOpposite.unop_injective
  change mul (Finsupp.single (Path.vertex v) 1) (Finsupp.single (Path.vertex v) 1) =
    (Finsupp.single (Path.vertex v) 1 : Coefficients K n s)
  rw [mul_single_single, one_mul, Path.vertex_mul,
    if_pos (show v = (Path.vertex v).start from rfl)]
  simp [basisOption, Finsupp.smul_single]

theorem mem_vertex_projective_iff (v : Vertex s) (x : (Carrier K n s)ᵐᵒᵖ) :
    x ∈ leftIdempotentIdeal (opVertex v) ↔
      ∀ p : Path n s, p.start ≠ v → x.unop p = 0 := by
  classical
  constructor
  · intro hx p hp
    have h := congrArg (fun a : (Carrier K n s)ᵐᵒᵖ => a.unop p) hx
    change (mul (Finsupp.single (Path.vertex v) 1) (show Coefficients K n s from x.unop)) p = x.unop p at h
    rw [vertex_mul_apply, if_neg hp.symm] at h
    exact h.symm
  · intro hx
    change x * opVertex v = x
    apply MulOpposite.unop_injective
    change mul (Finsupp.single (Path.vertex v) 1) (show Coefficients K n s from x.unop) =
      (show Coefficients K n s from x.unop)
    apply Finsupp.ext
    intro p
    change (mul (Finsupp.single (Path.vertex v) 1) (show Coefficients K n s from x.unop)) p = x.unop p
    rw [vertex_mul_apply]
    by_cases hp : v = p.start
    · rw [if_pos hp]
      rfl
    · rw [if_neg hp, hx p (Ne.symm hp)]


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open CategoryTheory Mo312427 MO312427ArrowChains

universe u

variable {K : Type u} [Field K] {n s : ℕ}

theorem opVertex_coordinate [DecidableEq (Vertex s)] (v : Vertex s) :
    opVertexCoeffs (opVertex (K := K) (n := n) v) = Pi.single v (1 : K) := by
  ext j
  change Finsupp.single (Path.vertex (n := n) v) (1 : K) (Path.vertex j) =
    (Pi.single v (1 : K) : Vertex s → K) j
  rw [vertex_single_coeff, Pi.single_apply]
  simp [eq_comm]

noncomputable def vertexProjection (v : Vertex s) :
    leftIdempotentIdeal (opVertex (K := K) (n := n) v) →ₗ[(Carrier K n s)ᵐᵒᵖ]
      coordinateSimple (opVertexCoeffs (K := K) (n := n) (s := s)) v :=
  idempotentToCoordinate (opVertexCoeffs (K := K) (n := n) (s := s)) v (opVertex v)

theorem vertexProjection_surjective (v : Vertex s) :
    Function.Surjective (vertexProjection (K := K) (n := n) v) := by
  classical
  apply idempotentToCoordinate_surjective opVertexCoeffs opVertexCoeffs_surjective v _
    (opVertex_idempotent v)
  rw [opVertex_coordinate]
  simp

theorem vertexProjection_nil_kernel (v : Vertex s)
    (x : leftIdempotentIdeal (opVertex (K := K) (n := n) v)) (hx : vertexProjection v x = 0) :
    IsNilpotent (x : (Carrier K n s)ᵐᵒᵖ) := by
  classical
  exact idempotentToCoordinate_nil_kernel opVertexCoeffs opVertexIdeal_isNilpotent v _
    (opVertex_coordinate v) x hx

theorem vertexProjection_kernel_support (v : Vertex s)
    (x : leftIdempotentIdeal (opVertex (K := K) (n := n) v)) :
    vertexProjection v x = 0 ↔
      ∀ p : Path n s, p.start ≠ v ∨ p.arrows = [] → (x : (Carrier K n s)ᵐᵒᵖ).unop p = 0 := by
  classical
  constructor
  · intro h p hp
    rcases hp with hs | he
    · exact (mem_vertex_projective_iff v (x : (Carrier K n s)ᵐᵒᵖ)).mp x.property p hs
    · have hJ := (idempotentToCoordinate_eq_zero_iff opVertexCoeffs v _ (opVertex_coordinate v) x).mp h
      exact (mem_opVertexIdeal_iff.mp hJ) p (by simp [he])
  · intro h
    change (x : (Carrier K n s)ᵐᵒᵖ).unop (Path.vertex v) = 0
    exact h (Path.vertex v) (Or.inr rfl)


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open MO312427ArrowChains

universe u
variable {K : Type u} [CommRing K] {n s : ℕ}

noncomputable def prefixMap (a : Arrow n s) : Coefficients K n s →ₗ[K] Coefficients K n s :=
  linearMul (Finsupp.single (Path.arrow a) 1)

theorem prefix_eq_sum (a : Arrow n s) (x : Coefficients K n s) :
    prefixMap a x = ∑ p ∈ x.support, x p • basisOption ((Path.arrow a).mul p) := by
  rw [prefixMap, linearMul, Finsupp.lsum_single]
  simp only [LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, one_smul,
    Finsupp.lsum_apply, Finsupp.sum]

theorem prefix_coeff_of_some (a : Arrow n s) (x : Coefficients K n s)
    {p r : Path n s} (h : (Path.arrow a).mul p = some r) :
    prefixMap a x r = x p := by
  classical
  rw [prefix_eq_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · simp [h, basisOption, Finsupp.smul_single]
  · intro q _ hqp
    cases he : (Path.arrow a).mul q with
    | none => simp [basisOption]
    | some t =>
      have ht : r ≠ t := by
        intro ht
        subst t
        exact hqp (Path.arrow_mul_eq_some_injective a he h)
      simp [basisOption, Finsupp.smul_single, ht]
  · intro hp
    simp [(Finsupp.notMem_support_iff.mp hp)]

theorem prefix_coeff_of_no_preimage (a : Arrow n s) (x : Coefficients K n s)
    (r : Path n s) (h : ¬ ∃ p : Path n s, (Path.arrow a).mul p = some r) :
    prefixMap a x r = 0 := by
  classical
  rw [prefix_eq_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p _
  cases he : (Path.arrow a).mul p with
  | none => simp [basisOption]
  | some t =>
    have ht : r ≠ t := by
      intro ht
      subst t
      exact h ⟨p, he⟩
    simp [basisOption, Finsupp.smul_single, ht]

theorem prefix_eq_zero_iff (a : Arrow n s) (x : Coefficients K n s) :
    prefixMap a x = 0 ↔ ∀ p : Path n s, (Path.arrow a).CanConcat p → x p = 0 := by
  constructor
  · intro h p hp
    rw [← prefix_coeff_of_some a x (Path.mul_eq_some_of _ _ hp), h]
    rfl
  · intro h
    classical
    apply Finsupp.ext
    intro r
    change prefixMap a x r = 0
    by_cases hp : ∃ p : Path n s, (Path.arrow a).mul p = some r
    · obtain ⟨p, hp⟩ := hp
      have hc : (Path.arrow a).CanConcat p := by
        by_contra hh
        rw [Path.mul_eq_none_of_not _ _ hh] at hp
        contradiction
      exact (prefix_coeff_of_some a x hp).trans (h p hc)
    · exact prefix_coeff_of_no_preimage a x r hp

theorem Path.source_of_head {p : Path n s} {a : Arrow n s} (h : p.arrows.head? = some a) :
    p.start = source a := by
  rcases p with ⟨v, w, as, hw, _⟩
  cases hw with
  | nil => simp at h
  | cons b hb =>
    have e : b = a := by simpa using h
    exact congrArg source e

theorem rank_ne_of_composable (a b : Arrow n s) (h : target a = source b) :
    rank a ≠ rank b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => cases h
    | inr b => simp [rank]
  | inr a =>
    cases b with
    | inl b => cases h
    | inr b =>
      intro e
      have hab : a = b := Fin.ext (Nat.add_right_cancel e)
      subst b
      have hpar := congrArg (fun x : Fin 2 => x.val) (Sum.inl.inj h)
      change (a.val + 1) % 2 = a.val % 2 at hpar
      omega

theorem is_bad_suffix_iff (a : Arrow n s) (p : Path n s) (hp : p.start = target a) :
    ¬ (Path.arrow a).CanConcat p ↔
      ∃ b : Arrow n s, p.arrows.head? = some b ∧ target a = source b ∧ rank a < rank b := by
  simp only [Path.canConcat_arrow_iff, hp, true_and]
  cases h : p.arrows.head? with
  | none => simp
  | some b =>
    have hc : target a = source b := hp.symm.trans (Path.source_of_head h)
    have hne := rank_ne_of_composable a b hc
    simp only [Option.mem_some, Option.some.injEq]
    constructor
    · intro hb
      refine ⟨b, rfl, hc, ?_⟩
      have hlt : ¬ rank b < rank a := fun l => hb (fun c e => e ▸ l)
      omega
    · rintro ⟨c, e, _, hlt⟩ ht
      subst c
      exact (Nat.not_lt_of_ge hlt.le) (ht b rfl)

theorem prefix_kernel_of_start (a : Arrow n s) (x : Coefficients K n s)
    (hx : ∀ p : Path n s, p.start ≠ target a → x p = 0) :
    prefixMap a x = 0 ↔ ∀ p : Path n s, x p ≠ 0 →
      ∃ b : Arrow n s, p.arrows.head? = some b ∧ target a = source b ∧ rank a < rank b := by
  classical
  rw [prefix_eq_zero_iff]
  constructor
  · intro h p hp
    have hs : p.start = target a := by_contra fun hh => hp (hx p hh)
    exact (is_bad_suffix_iff a p hs).mp (fun hc => hp (h p hc))
  · intro h p hp
    by_contra hzero
    have hs : p.start = target a := hp.1.symm
    exact ((is_bad_suffix_iff a p hs).mpr (h p hzero)) hp

theorem prefix_range (a : Arrow n s) (y : Coefficients K n s) :
    (∃ x : Coefficients K n s, (∀ p : Path n s, p.start ≠ target a → x p = 0) ∧ prefixMap a x = y) ↔
      ∀ r : Path n s, y r ≠ 0 → r.arrows.head? = some a := by
  classical
  constructor
  · rintro ⟨x, _, rfl⟩ r hr
    apply (Path.beginsWith_iff a r).mp
    by_contra hh
    exact hr (prefix_coeff_of_no_preimage a x r hh)
  · intro hy
    let : Fintype (Path n s) := Fintype.ofFinite _
    let x : Coefficients K n s := Finsupp.equivFunOnFinite.symm fun p =>
      ((Path.arrow a).mul p).elim 0 y
    have hx (p : Path n s) : x p = ((Path.arrow a).mul p).elim 0 y := by simp [x]
    refine ⟨x, fun p hp => ?_, ?_⟩
    · rw [hx, Path.mul_eq_none_of_not _ _ (fun h => hp h.1.symm)]
      rfl
    · apply Finsupp.ext
      intro r
      by_cases hr : ∃ p : Path n s, (Path.arrow a).mul p = some r
      · obtain ⟨p, hp⟩ := hr
        rw [prefix_coeff_of_some a x hp, hx, hp]
        rfl
      · rw [prefix_coeff_of_no_preimage a x r hr]
        by_contra h
        exact hr ((Path.beginsWith_iff a r).mpr (hy r (Ne.symm h)))


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open CategoryTheory Mo312427 MO312427ArrowChains
open scoped DirectSum

universe u

variable {K : Type u} [Field K] {n s : ℕ}

/-- Package the vertex projection as a projective cover once the arrow
submodules have been characterized by their first-arrow support. -/
noncomputable def vertexCoverBy
    (arrowIdeal : Arrow n s → Submodule ((Carrier K n s)ᵐᵒᵖ) ((Carrier K n s)ᵐᵒᵖ))
    (hArrow : ∀ (a : Arrow n s) (x : (Carrier K n s)ᵐᵒᵖ),
      x ∈ arrowIdeal a ↔ ∀ p : Path n s, x.unop p ≠ 0 → p.arrows.head? = some a)
    (hNontrivial : ∀ a, Nontrivial (arrowIdeal a))
    (v : Vertex s) :
    CoverBy (OutgoingArrow.{u} n v)
      (fun a => ModuleCat.of ((Carrier K n s)ᵐᵒᵖ) (arrowIdeal a.down.val))
      (coordinateSimple (opVertexCoeffs (K := K) (n := n) (s := s)) v) := by
  classical
  let R := (Carrier K n s)ᵐᵒᵖ
  let ι := OutgoingArrow.{u} n v
  let F (i : ι) := arrowIdeal i.down.val
  let E : R ≃+ Coefficients K n s := MulOpposite.opAddEquiv.symm
  let e : R := opVertex v
  let P := leftIdempotentIdeal e
  let f : P →ₗ[R] coordinateSimple (opVertexCoeffs (K := K) (n := n) (s := s)) v := vertexProjection v
  let block (i : ι) (p : Path n s) := p.arrows.head? = some i.down.val
  let kerImage := (LinearMap.ker f).map P.subtype
  have hdisj (i j : ι) (p : Path n s) (hi : block i p) (hj : block j p) : i = j := by
    apply ULift.ext
    apply Subtype.ext
    exact Option.some.inj (hi.symm.trans hj)
  have hK (x : R) : x ∈ kerImage ↔ ∀ p, E x p ≠ 0 → ∃ i, block i p := by
    change x ∈ kerImage ↔ ∀ p : Path n s, x.unop p ≠ 0 → ∃ i, block i p
    constructor
    · rintro ⟨y, hy, rfl⟩ p hp
      have hz := (vertexProjection_kernel_support v y).mp (LinearMap.mem_ker.mp hy)
      have hstart : p.start = v := by
        by_contra hh
        exact hp (hz p (Or.inl hh))
      cases h : p.arrows with
      | nil => exact (hp (hz p (Or.inr h))).elim
      | cons a rest =>
        have hhead : p.arrows.head? = some a := by simp [h]
        have ha : source a = v := (Path.source_of_head hhead).symm.trans hstart
        exact ⟨⟨⟨a,ha⟩⟩,hhead⟩
    · intro hx
      have hxP : x ∈ P := (mem_vertex_projective_iff v x).mpr (fun p hp => by
        by_contra hh
        obtain ⟨i,hi⟩ := hx p hh
        exact hp ((Path.source_of_head hi).trans i.down.property))
      refine ⟨⟨x,hxP⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      apply (vertexProjection_kernel_support v ⟨x,hxP⟩).mpr
      intro p hp
      by_contra hh
      obtain ⟨i,hi⟩ := hx p hh
      rcases hp with hp | hp
      · exact hp ((Path.source_of_head hi).trans i.down.property)
      · simp [block, hp] at hi
  have hF (i : ι) (x : R) : x ∈ F i ↔ ∀ p, E x p ≠ 0 → block i p :=
    hArrow i.down.val x
  letI : Fintype ι := Fintype.ofFinite ι
  let hker : LinearMap.ker f ≃ₗ[R] ⨁ i, F i :=
    (P.equivSubtypeMap (LinearMap.ker f)).trans
      (directSumOfSupportBlocks E kerImage F block hdisj hK hF)
  exact CoverBy.ofIdempotent e (opVertex_idempotent v) f
    (vertexProjection_surjective v) hker (vertexProjection_nil_kernel v)
    (fun i => hNontrivial i.down.val)


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open Mo312427 MO312427ArrowChains

universe u
variable {K : Type u} [Field K] {n s : ℕ}

noncomputable def opArrow (a : Arrow n s) : (Carrier K n s)ᵐᵒᵖ :=
  MulOpposite.op (basis (Path.arrow a) 1)

noncomputable def arrowMul (a : Arrow n s) :
    (Carrier K n s)ᵐᵒᵖ →ₗ[(Carrier K n s)ᵐᵒᵖ] (Carrier K n s)ᵐᵒᵖ :=
  LinearMap.mulRight _ (opArrow a)

noncomputable def arrowIdeal (a : Arrow n s) : Submodule (Carrier K n s)ᵐᵒᵖ (Carrier K n s)ᵐᵒᵖ :=
  LinearMap.range (arrowMul a)

theorem mem_arrowIdeal_iff (a : Arrow n s) (x : (Carrier K n s)ᵐᵒᵖ) :
    x ∈ arrowIdeal a ↔ ∀ r : Path n s, x.unop r ≠ 0 → r.arrows.head? = some a := by
  constructor
  · rintro ⟨z, rfl⟩ r hr
    apply (Path.beginsWith_iff a r).mp
    by_contra h
    exact hr (prefix_coeff_of_no_preimage a (toCoeffs z.unop) r h)
  · intro h
    obtain ⟨y, _, hy⟩ := (prefix_range a (toCoeffs x.unop)).mpr h
    refine ⟨MulOpposite.op (show Carrier K n s from y), MulOpposite.unop_injective ?_⟩
    exact hy

theorem opVertex_mul_opArrow (a : Arrow n s) :
    (opVertex (K := K) (n := n) (target a)) * opArrow a = opArrow a := by
  classical
  apply MulOpposite.unop_injective
  exact (basis_mul_vertex (Path.arrow a) (target a) (1 : K)).trans (if_pos rfl)

theorem opArrow_mem_arrowIdeal (a : Arrow n s) : opArrow (K := K) a ∈ arrowIdeal a := by
  refine ⟨1, ?_⟩
  exact one_mul _

instance arrowIdeal_nontrivial (a : Arrow n s) : Nontrivial (arrowIdeal (K := K) a) := by
  let x : arrowIdeal (K := K) a := ⟨opArrow a, opArrow_mem_arrowIdeal a⟩
  refine ⟨⟨x, 0, ?_⟩⟩
  intro hx
  have he := congrArg (fun y : arrowIdeal (K := K) a => y.val.unop (Path.arrow a)) hx
  change Finsupp.single (Path.arrow a) (1 : K) (Path.arrow a) = 0 at he
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using he)

noncomputable def arrowProjection (a : Arrow n s) :
    leftIdempotentIdeal (opVertex (K := K) (n := n) (target a)) →ₗ[(Carrier K n s)ᵐᵒᵖ]
      arrowIdeal (K := K) a :=
  LinearMap.codRestrict _ ((arrowMul a).domRestrict _) fun x => ⟨x, rfl⟩

theorem arrowProjection_surjective (a : Arrow n s) :
    Function.Surjective (arrowProjection (K := K) a) := by
  intro y
  obtain ⟨z, hz⟩ := y.property
  let e : (Carrier K n s)ᵐᵒᵖ := opVertex (target a)
  have he : IsIdempotentElem e := opVertex_idempotent (target a)
  let x : leftIdempotentIdeal e := ⟨z * e, by change (z * e) * e = z * e; rw [_root_.mul_assoc, he.eq]⟩
  refine ⟨x, Subtype.ext ?_⟩
  change (z * e) * opArrow a = y.val
  rw [_root_.mul_assoc, opVertex_mul_opArrow]
  exact hz

theorem arrowProjection_kernel_support (a : Arrow n s)
    (x : leftIdempotentIdeal (opVertex (K := K) (n := n) (target a))) :
    arrowProjection a x = 0 ↔
      ∀ p : Path n s, x.val.unop p ≠ 0 →
        ∃ b : Arrow n s, p.arrows.head? = some b ∧ target a = source b ∧ rank a < rank b := by
  have hx := (mem_vertex_projective_iff (target a) x.val).mp x.property
  have he : arrowProjection a x = 0 ↔ prefixMap a (toCoeffs x.val.unop) = 0 := by
    constructor
    · intro h
      exact congrArg (fun y : arrowIdeal (K := K) a => toCoeffs y.val.unop) h
    · intro h
      apply Subtype.ext
      apply MulOpposite.unop_injective
      exact h
  exact he.trans (prefix_kernel_of_start a (toCoeffs x.val.unop) hx)

theorem arrowProjection_nil_kernel (a : Arrow n s)
    (x : leftIdempotentIdeal (opVertex (K := K) (n := n) (target a)))
    (hx : arrowProjection a x = 0) : IsNilpotent x.val := by
  have hs := (arrowProjection_kernel_support a x).mp hx
  have hJ : x.val ∈ opVertexIdeal := (mem_opVertexIdeal_iff).2 fun p hp => by
    classical
    by_contra h
    obtain ⟨b, hb, _, _⟩ := hs p h
    have hnil : p.arrows = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [hnil] using hb
  obtain ⟨m, hm⟩ := opVertexIdeal_isNilpotent (K := K) (n := n) (s := s)
  refine ⟨m, ?_⟩
  have hpow := Ideal.pow_mem_pow hJ m
  rw [hm] at hpow
  exact Ideal.mem_bot.mp hpow

noncomputable def arrowKernelAmbient (a : Arrow n s) :
    Submodule (Carrier K n s)ᵐᵒᵖ (Carrier K n s)ᵐᵒᵖ :=
  (LinearMap.ker (arrowProjection (K := K) a)).map
    (leftIdempotentIdeal (opVertex (target a))).subtype

theorem arrowKernelAmbient_support (a : Arrow n s) (x : (Carrier K n s)ᵐᵒᵖ) :
    x ∈ arrowKernelAmbient a ↔ ∀ p : Path n s, x.unop p ≠ 0 →
      ∃ b : Arrow n s, p.arrows.head? = some b ∧ target a = source b ∧ rank a < rank b := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (arrowProjection_kernel_support a y).mp (LinearMap.mem_ker.mp hy)
  · intro h
    have hx : x ∈ leftIdempotentIdeal (opVertex (target a)) :=
      (mem_vertex_projective_iff (target a) x).2 fun p hp => by
        classical
        by_contra hn
        obtain ⟨b, hb, hb', _⟩ := h p hn
        exact hp ((Path.source_of_head hb).trans hb'.symm)
    let y : leftIdempotentIdeal (opVertex (target a)) := ⟨x, hx⟩
    exact ⟨y, LinearMap.mem_ker.mpr ((arrowProjection_kernel_support a y).2 h), rfl⟩

def opCoeffsEquiv : (Carrier K n s)ᵐᵒᵖ ≃+ Coefficients K n s where
  toFun x := toCoeffs x.unop
  invFun x := MulOpposite.op (show Carrier K n s from x)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' _ _ := rfl


end MO312427PathAlgebra

namespace MO312427PathAlgebra

open CategoryTheory Mo312427 MO312427ArrowChains
open scoped DirectSum

universe u
variable {K : Type u} [Field K] {n s : ℕ}

noncomputable def arrowModule (a : Arrow n s) : ModuleCat.{u} (Carrier K n s)ᵐᵒᵖ :=
  ModuleCat.of _ (arrowIdeal (K := K) a)

instance arrowModule_nontrivial (a : Arrow n s) : Nontrivial (arrowModule (K := K) a) :=
  arrowIdeal_nontrivial a

noncomputable def arrowCoverBy (a : Arrow n s) :
    CoverBy (ForbiddenFollower.{u} a) (fun b => arrowModule (K := K) b.down.val)
      (arrowModule (K := K) a) := by
  classical
  let R := (Carrier K n s)ᵐᵒᵖ
  let ι := ForbiddenFollower.{u} a
  let F (i : ι) := arrowIdeal (K := K) i.down.val
  let E : R ≃+ Coefficients K n s := opCoeffsEquiv
  let e : R := opVertex (target a)
  let P := leftIdempotentIdeal e
  let f : P →ₗ[R] arrowIdeal a := arrowProjection a
  let block (i : ι) (p : Path n s) := p.arrows.head? = some i.down.val
  have hdisj (i j : ι) (p : Path n s) (hi : block i p) (hj : block j p) : i = j := by
    apply ULift.ext
    apply Subtype.ext
    exact Option.some.inj (hi.symm.trans hj)
  have hK (x : R) : x ∈ arrowKernelAmbient a ↔ ∀ p, E x p ≠ 0 → ∃ i, block i p := by
    rw [arrowKernelAmbient_support]
    constructor
    · intro h p hp
      obtain ⟨b, hb, hcomp, hlt⟩ := h p hp
      exact ⟨⟨⟨b, hcomp, hlt⟩⟩, hb⟩
    · intro h p hp
      obtain ⟨i, hi⟩ := h p hp
      exact ⟨i.down.val, hi, i.down.property⟩
  have hF (i : ι) (x : R) : x ∈ F i ↔ ∀ p, E x p ≠ 0 → block i p :=
    mem_arrowIdeal_iff i.down.val x
  letI : Fintype ι := Fintype.ofFinite ι
  let hker : LinearMap.ker f ≃ₗ[R] ⨁ i, F i :=
    (P.equivSubtypeMap (LinearMap.ker f)).trans
      (directSumOfSupportBlocks E (arrowKernelAmbient a) F block hdisj hK hF)
  exact CoverBy.ofIdempotent e (opVertex_idempotent (target a)) f
    (arrowProjection_surjective a) hker (arrowProjection_nil_kernel a)
    fun i => arrowIdeal_nontrivial i.down.val


end MO312427PathAlgebra

open CategoryTheory Mo312427 MO312427ArrowChains MO312427PathAlgebra

universe u

private theorem monomial_solution : type_of% @_root_.OMA.S_mo_312427.main.{u} := by
  apply solution_from_profiles
  intro n s hn v
  let K := ULift.{u} (ZMod 2)
  exact vertex_projective_profile hn
    (arrowModule (K := K))
    (coordinateSimple (opVertexCoeffs (K := K) (n := n) (s := s)))
    (fun a => arrowIdeal_nontrivial a)
    (fun _ => show Nontrivial K from inferInstance)
    (fun a => arrowCoverBy (K := K) a)
    (vertexCoverBy (arrowIdeal (K := K)) mem_arrowIdeal_iff
      fun a => arrowIdeal_nontrivial a) v

theorem OMA.solution : type_of% @OMA.S_mo_312427.main := monomial_solution
