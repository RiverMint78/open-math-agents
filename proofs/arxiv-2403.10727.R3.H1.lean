import OMAReductions.R_arxiv_2403_10727_R3

/-!
# Transporting a Gorenstein projective precover across a projective presentation

Given a projective epimorphism P → M and a Gorenstein projective precover G → K
of its kernel, extend G → P to a projective Q containing G as a cycle in a
complete resolution. The induced map Q/G → M need only factor other maps up to
a projective error. The extra summand P accounts for that error.

For the split periodic summand compare @bigdegenenergy's projective case
in arxiv-2403.10727.R1. Here it is added to an arbitrary complete resolution.
-/

namespace OMA.P_arxiv_2403_10727_R3_H1

open OMA.S_arxiv_2403_10727

variable {R : Type} [Ring R]

/-- Move the origin of a complete resolution to an arbitrary cycle. -/
private theorem cycleGP (C : CompleteProjectiveResolution R) (t : ℤ) :
    letI := C.addCommGroup
    letI := C.module
    IsGorensteinProjective R (LinearMap.ker (C.d t)) := by
  let _ := C.addCommGroup
  let _ := C.module
  let _ := C.projective
  have transfer (a b : ℤ) (h : a = b) :
      ∃ e : C.P a ≃ₗ[R] C.P b, ∀ x,
        e x ∈ LinearMap.range (C.d b) ↔ x ∈ LinearMap.range (C.d a) := by
    subst b
    exact ⟨LinearEquiv.refl R _, fun _ => Iff.rfl⟩
  choose e he using fun n : ℤ => transfer (t + (n + 1)) (t + n + 1) (add_assoc t n 1).symm
  let D : CompleteProjectiveResolution R :=
    { P := fun n => C.P (t + n)
      addCommGroup := fun n => C.addCommGroup _
      module := fun n => C.module _
      projective := fun n => C.projective _
      d := fun n => (C.d (t + n)).comp (e n).toLinearMap
      exact := fun n => by
        ext x
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
          ← LinearMap.mem_ker, C.exact, he, LinearMap.mem_range, LinearMap.mem_range]
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨(e (n + 1)).symm y, ?_⟩
          simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply] using hy
        · rintro ⟨y, hy⟩
          exact ⟨e (n + 1) y, hy⟩
      hom_exact := fun Q _ _ _ n f hf => by
        have h : (f.comp (e n).symm.toLinearMap).comp (C.d (t + n + 1)) = 0 := by
          ext x
          have hx : (e n).symm (C.d (t + n + 1) x) ∈ LinearMap.range (C.d (t + (n + 1))) := by
            apply (he n _).mp
            rw [LinearEquiv.apply_symm_apply]
            exact ⟨x, rfl⟩
          obtain ⟨y, hy⟩ := hx
          have h' := LinearMap.congr_fun hf ((e (n + 1)).symm y)
          change f ((e n).symm (C.d (t + n + 1) x)) = 0
          rw [← hy]
          simpa using h'
        obtain ⟨g, hg⟩ := C.hom_exact Q (t + n) _ h
        refine ⟨g, ?_⟩
        ext x
        simpa using LinearMap.congr_fun hg (e n x) }
  have hs : IsGorensteinProjective R (LinearMap.ker (C.d (t + 0))) := by
    refine ⟨D, ⟨{
      toFun := fun x => ⟨(e 0).symm x, by
        change C.d (t + 0) (e 0 ((e 0).symm x)) = 0
        rw [LinearEquiv.apply_symm_apply]
        exact x.property⟩
      invFun := fun x => ⟨e 0 x, x.property⟩
      map_add' := fun x y => by ext; exact map_add (e 0).symm _ _
      map_smul' := fun r x => by ext; exact map_smul (e 0).symm _ _
      left_inv := fun x => Subtype.ext ((e 0).apply_symm_apply _)
      right_inv := fun x => Subtype.ext ((e 0).symm_apply_apply _) }⟩⟩
  exact (congrArg (fun m => IsGorensteinProjective R (LinearMap.ker (C.d m))) (add_zero t)).mp hs

/-- The next differential maps onto the cycle, with its own cycle as kernel. -/
private theorem cycleQuot (C : CompleteProjectiveResolution R) (n m : ℤ) (hm : n + 1 = m) :
    letI := C.addCommGroup
    letI := C.module
    ∃ q : C.P (m + 1) →ₗ[R] LinearMap.ker (C.d n),
      Function.Surjective q ∧ LinearMap.ker q = LinearMap.ker (C.d m) := by
  subst m
  let _ := C.addCommGroup
  let _ := C.module
  let q := (C.d (n + 1)).codRestrict (LinearMap.ker (C.d n)) (fun x => by
    rw [C.exact]
    exact ⟨x, rfl⟩)
  refine ⟨q, ?_, ?_⟩
  · intro x
    have hx := (C.exact n).le x.property
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  · ext x
    exact ⟨fun h => congrArg Subtype.val (LinearMap.mem_ker.mp h),
      fun h => LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp h))⟩

/-- Exactness against projectives lets a map out of a cycle extend across its inclusion. -/
private theorem extendCycle (C : CompleteProjectiveResolution R) (n : ℤ)
    {Q : Type} [AddCommGroup Q] [Module R Q] [Module.Projective R Q] :
    letI := C.addCommGroup
    letI := C.module
    ∀ f : LinearMap.ker (C.d n) →ₗ[R] Q, ∃ g : C.P (n + 1) →ₗ[R] Q,
      ∀ x : LinearMap.ker (C.d n), g x = f x := by
  let _ := C.addCommGroup
  let _ := C.module
  intro f
  let q := (C.d (n + 1)).codRestrict (LinearMap.ker (C.d n)) (fun x => by
    rw [C.exact]
    exact ⟨x, rfl⟩)
  have h : (f.comp q).comp (C.d (n + 1 + 1)) = 0 := by
    ext x
    have hx : C.d (n + 1 + 1) x ∈ LinearMap.ker (C.d (n + 1)) := by
      rw [C.exact]
      exact ⟨x, rfl⟩
    have hz : q (C.d (n + 1 + 1) x) = 0 := Subtype.ext (LinearMap.mem_ker.mp hx)
    simp only [LinearMap.comp_apply, hz, map_zero, LinearMap.zero_apply]
  obtain ⟨g, hg⟩ := C.hom_exact Q (n + 1) _ h
  refine ⟨g, fun x => ?_⟩
  have hx := (C.exact n).le x.property
  obtain ⟨y, hy⟩ := hx
  have hq : q y = x := Subtype.ext hy
  change g x.val = f x
  rw [← hy]
  exact (LinearMap.congr_fun hg y).trans (congrArg f hq)

/-- Factor a map that vanishes on the kernel through an epimorphism. -/
private theorem descend {A B D : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (p : A →ₗ[R] B) (hp : Function.Surjective p) (u : A →ₗ[R] D)
    (hu : ∀ x ∈ LinearMap.ker p, u x = 0) :
    ∃ v : B →ₗ[R] D, ∀ x, v (p x) = u x := by
  have h : LinearMap.ker p ≤ LinearMap.ker u := fun x hx => hu x hx
  refine ⟨((LinearMap.ker p).liftQ u h).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap,
    fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- Adjoin the split contractible complex on P to obtain the extra projective summand. -/
private theorem withProjective {G P : Type} [AddCommGroup G] [Module R G]
    [AddCommGroup P] [Module R P] [Module.Projective R P] (h : IsGorensteinProjective R G) :
    IsGorensteinProjective R (G × P) := by
  obtain ⟨C, ⟨e⟩⟩ := h
  let _ := C.addCommGroup
  let _ := C.module
  let _ := C.projective
  let δ : (P × P) →ₗ[R] (P × P) := (LinearMap.inl R P P).comp (LinearMap.snd R P P)
  let D : CompleteProjectiveResolution R :=
    { P := fun n => C.P n × (P × P)
      addCommGroup := fun _ => inferInstance
      module := fun _ => inferInstance
      projective := fun _ => inferInstance
      d := fun n => (C.d n).prodMap δ
      exact := fun n => by
        ext ⟨x, y, z⟩
        rw [LinearMap.mem_ker, LinearMap.mem_range]
        change (C.d n x, z, (0 : P)) = (0, 0, 0) ↔ _
        constructor
        · intro hx
          have h₁ : x ∈ LinearMap.ker (C.d n) := congrArg Prod.fst hx
          have h₂ : z = 0 := congrArg (fun w => w.2.1) hx
          rw [C.exact] at h₁
          obtain ⟨a, ha⟩ := h₁
          exact ⟨(a, 0, y), Prod.ext ha (Prod.ext rfl h₂.symm)⟩
        · rintro ⟨⟨a, b, c⟩, hh⟩
          change (C.d (n + 1) a, c, (0 : P)) = (x, y, z) at hh
          have h₁ : x ∈ LinearMap.ker (C.d n) := by
            rw [C.exact]
            exact ⟨a, congrArg Prod.fst hh⟩
          exact Prod.ext (LinearMap.mem_ker.mp h₁)
            (Prod.ext (congrArg (fun w => w.2.2) hh).symm rfl)
      hom_exact := fun Q _ _ _ n f hf => by
        let f₁ := f.comp (LinearMap.inl R (C.P (n + 1)) (P × P))
        have hz : f₁.comp (C.d (n + 1)) = 0 := by
          ext x
          exact LinearMap.congr_fun hf (x, 0, 0)
        obtain ⟨g, hg⟩ := C.hom_exact Q n _ hz
        let b := (f.comp (LinearMap.inr R (C.P (n + 1)) (P × P))).comp
          (LinearMap.inr R P P)
        refine ⟨g.coprod (b.comp (LinearMap.fst R P P)), ?_⟩
        apply LinearMap.ext
        rintro ⟨x, y, z⟩
        have hy : f (0, y, 0) = 0 := by
          have he := LinearMap.congr_fun hf (0, 0, y)
          change f (C.d (n + 1) 0, y, 0) = 0 at he
          simpa using he
        have hx : g (C.d n x) = f (x, 0, 0) := LinearMap.congr_fun hg x
        change g (C.d n x) + f (0, 0, z) = f (x, y, z)
        have he : (x, y, z) = (x, (0 : P), (0 : P)) + (0, y, 0) + (0, 0, z) := by simp
        rw [he, map_add, map_add, hy, add_zero, hx] }
  refine ⟨D, ⟨{
    toFun := fun x => ⟨((e x.1).val, x.2, 0), by
      exact Prod.ext (LinearMap.mem_ker.mp (e x.1).property) rfl⟩
    invFun := fun z => (e.symm ⟨z.val.1, by
      exact congrArg Prod.fst (LinearMap.mem_ker.mp z.property)⟩, z.val.2.1)
    map_add' := ?_
    map_smul' := ?_
    left_inv := ?_
    right_inv := ?_ }⟩⟩
  · intro x y
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (map_add e x.1 y.1))
      (Prod.ext rfl (zero_add (0 : P)).symm)
  · intro r x
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (map_smul e r x.1))
      (Prod.ext rfl (smul_zero r).symm)
  · intro x
    exact Prod.ext (e.symm_apply_apply x.1) rfl
  · intro z
    apply Subtype.ext
    have hz : z.val.2.2 = 0 :=
      congrArg (fun w : C.P 0 × (P × P) => w.2.1) (LinearMap.mem_ker.mp z.property)
    exact Prod.ext (congrArg Subtype.val (e.apply_symm_apply _)) (Prod.ext rfl hz.symm)

/-- Transfer across an arbitrary projective epimorphism, without smallness hypotheses. -/
private theorem transfer (P M : Type) [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup M] [Module R M] (p : P →ₗ[R] M)
    (hp : Function.Surjective p) (h : HasGorensteinProjectivePrecover R (LinearMap.ker p)) :
    HasGorensteinProjectivePrecover R M := by
  obtain ⟨G, _, _, ⟨C, ⟨e⟩⟩, u, hu⟩ := h
  let _ := C.addCommGroup
  let _ := C.module
  let _ := C.projective
  -- Extend G → ker p → P from the cycle G to the projective C₁.
  let a := (LinearMap.ker p).subtype.comp (u.comp e.symm.toLinearMap)
  obtain ⟨α, hα⟩ := extendCycle C 0 a
  obtain ⟨q, hq, kq⟩ := cycleQuot C (-1) 0 (by norm_num)
  have ha : ∀ x ∈ LinearMap.ker q, (p.comp α) x = 0 := by
    intro x hx
    rw [kq] at hx
    rw [LinearMap.comp_apply, hα ⟨x, hx⟩]
    exact (u (e.symm ⟨x, hx⟩)).property
  obtain ⟨v, hv⟩ := descend q hq (p.comp α) ha
  refine ⟨_, _, _, withProjective (P := P) (cycleGP C (-1)), v.coprod p, ?_⟩
  -- Resolve the source of any test map and lift its projective presentation.
  rintro X _ _ ⟨D, ⟨j⟩⟩ f
  let _ := D.addCommGroup
  let _ := D.module
  let _ := D.projective
  obtain ⟨s, hs, ks⟩ := cycleQuot D 0 1 (by norm_num)
  let F := f.comp j.symm.toLinearMap
  obtain ⟨β, hβ⟩ := Module.projective_lifting_property p (F.comp s) hp
  have bk (x : LinearMap.ker (D.d 1)) : β x ∈ LinearMap.ker p := by
    have hx : s x = 0 := LinearMap.mem_ker.mp (ks.symm.le x.property)
    change p (β x) = 0
    have hb : p (β x) = F (s x) := LinearMap.congr_fun hβ x
    rw [hb, hx, map_zero]
  -- On the syzygy, the lift factors through G by the given precover property.
  let b := (β.comp (LinearMap.ker (D.d 1)).subtype).codRestrict (LinearMap.ker p) bk
  obtain ⟨w, hw⟩ := hu _ (cycleGP D 1) b
  let c := (LinearMap.ker (C.d 0)).subtype.comp (e.toLinearMap.comp w)
  obtain ⟨γ, hγ⟩ := extendCycle D 1 c
  have hg (x : LinearMap.ker (D.d 1)) : γ x = (e (w x)).val := hγ x
  -- Both the induced map to the cosyzygy and the discrepancy to P descend.
  have hqγ : ∀ x ∈ LinearMap.ker s, (q.comp γ) x = 0 := by
    intro x hx
    have hx' : x ∈ LinearMap.ker (D.d 1) := ks.le hx
    rw [LinearMap.comp_apply, hg ⟨x, hx'⟩]
    exact LinearMap.mem_ker.mp (kq.symm.le (e (w ⟨x, hx'⟩)).property)
  have hdiff : ∀ x ∈ LinearMap.ker s, (β - α.comp γ) x = 0 := by
    intro x hx
    let y : LinearMap.ker (D.d 1) := ⟨x, ks.le hx⟩
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hg y, hα (e (w y))]
    change β x - (u (e.symm (e (w y)))).val = 0
    rw [LinearEquiv.symm_apply_apply]
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hw y)).symm
  obtain ⟨r, hr⟩ := descend s hs (q.comp γ) hqγ
  obtain ⟨t, ht⟩ := descend s hs (β - α.comp γ) hdiff
  refine ⟨(r.prod t).comp j.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := hs (j x)
  change v (r (j x)) + p (t (j x)) = f x
  rw [← hy, hr, ht, LinearMap.comp_apply, hv, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_sub]
  have hb : p (β y) = f (j.symm (s y)) := LinearMap.congr_fun hβ y
  rw [hb, hy, LinearEquiv.symm_apply_apply]
  abel

end OMA.P_arxiv_2403_10727_R3_H1

theorem OMA.solution : OMA.R_arxiv_2403_10727_R3.H1 := by
  intro R _ P M _ _ _ _ _ p hp h
  exact OMA.P_arxiv_2403_10727_R3_H1.transfer P M p hp h
