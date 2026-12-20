import OMAStatements.S_mo_409626

/-!
# A two-column bounded minimal derived model

Source: https://mathoverflow.net/questions/409626
Credit: @RiverMint78

Replace the *module* presentation of the representatives by the
evaluation of their multiplicative monoid algebra. The new kernel is
still projective, and now carries both actions with the required signs.
-/

open OMA.S_mo_409626

namespace OMA.P_mo_409626

variable {k : Type} [CommRing k]

/-- Change the presentation by exhibiting the new kernel as a retract.
No finiteness hypotheses on the modules or global dimension bound on k. -/
lemma projectiveKernel {P S : Type} [AddCommGroup P] [Module k P]
    [AddCommGroup S] [Module k S] [Module.Projective k P]
    (e : P →ₗ[k] S) (he : Function.Surjective e) (hs : PDAtMostOne k S) :
    Module.Projective k (LinearMap.ker e) := by
  obtain ⟨Q, addQ, modQ, q, hQ, hq, hK⟩ := hs
  obtain ⟨a, ha⟩ := Module.projective_lifting_property q e hq
  obtain ⟨b, hb⟩ := Module.projective_lifting_property e q he
  have qa (p : P) : q (a p) = e p := DFunLike.congr_fun ha p
  have eb (u : Q) : e (b u) = q u := DFunLike.congr_fun hb u
  let K := LinearMap.ker e
  let J := LinearMap.ker q
  let i : K →ₗ[k] J × P :=
    ((a.comp K.subtype).codRestrict J (by
      intro x
      change q (a (x : P)) = 0
      exact (qa x).trans x.property)).prod K.subtype
  let r : J × P →ₗ[k] P :=
    (b.comp J.subtype).coprod (LinearMap.id - b.comp a)
  have hr (z : J × P) : r z ∈ K := by
    change e (b (z.1 : Q) + (z.2 - b (a z.2))) = 0
    have hz : q (z.1 : Q) = 0 := z.1.property
    rw [map_add, map_sub, eb, eb, qa, hz, sub_self, add_zero]
  apply Module.Projective.of_split i (r.codRestrict K hr)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change b (a (x : P)) + ((x : P) - b (a (x : P))) = (x : P)
  exact add_sub_cancel _ _

variable {P S : Type} [Ring P] [Algebra k P] [Ring S] [Algebra k S]

/-- An algebra kernel is a bimodule. Its inclusion satisfies the
Leibniz rule on two degree-one elements because both terms are xy. -/
lemma kernelActions (e : P →ₐ[k] S) :
    ∃ (L : P →ₗ[k] LinearMap.ker e.toLinearMap →ₗ[k] LinearMap.ker e.toLinearMap)
      (R : LinearMap.ker e.toLinearMap →ₗ[k] P →ₗ[k] LinearMap.ker e.toLinearMap),
      BidgaLaws (LinearMap.ker e.toLinearMap).subtype L R := by
  let I := LinearMap.ker e.toLinearMap
  have kill (x : I) : e (x : P) = 0 := x.property
  have left (p : P) (x : I) : p * (x : P) ∈ I := by
    change e (p * (x : P)) = 0
    rw [map_mul, kill, mul_zero]
  have right (x : I) (p : P) : (x : P) * p ∈ I := by
    change e ((x : P) * p) = 0
    rw [map_mul, kill, zero_mul]
  let L : P →ₗ[k] I →ₗ[k] I :=
    LinearMap.mk₂ k (fun p x => (⟨p * (x : P), left p x⟩ : I))
      (fun p q x => Subtype.ext (add_mul p q (x : P)))
      (fun t p x => Subtype.ext (smul_mul_assoc t p (x : P)))
      (fun p x y => Subtype.ext (mul_add p (x : P) (y : P)))
      (fun t p x => Subtype.ext (mul_smul_comm t p (x : P)))
  let R : I →ₗ[k] P →ₗ[k] I :=
    LinearMap.mk₂ k (fun x p => (⟨(x : P) * p, right x p⟩ : I))
      (fun x y p => Subtype.ext (add_mul (x : P) (y : P) p))
      (fun t x p => Subtype.ext (smul_mul_assoc t (x : P) p))
      (fun x p q => Subtype.ext (mul_add (x : P) p q))
      (fun t x p => Subtype.ext (mul_smul_comm t (x : P) p))
  exact ⟨L, R, fun x => Subtype.ext (one_mul (x : P)),
    fun x => Subtype.ext (mul_one (x : P)),
    fun p q x => Subtype.ext (mul_assoc p q (x : P)),
    fun x p q => Subtype.ext (mul_assoc (x : P) p q),
    fun p x q => Subtype.ext (mul_assoc p (x : P) q),
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable {A : Type} [Ring A] [Algebra k A]

lemma buildModel (D : DGA k A) (h : Criterion D) : HasTwoColumnModel D := by
  obtain ⟨hoff, S, cycles, reps, unique, pd⟩ := h
  let e : MonoidAlgebra k S →ₐ[k] S := MonoidAlgebra.lift k S S (MonoidHom.id S)
  have onBasis (s : S) : e (MonoidAlgebra.of k S s) = s :=
    MonoidAlgebra.lift_of (MonoidHom.id S) s
  have he : Function.Surjective e.toLinearMap :=
    fun s => ⟨MonoidAlgebra.of k S s, onBasis s⟩
  let I := LinearMap.ker e.toLinearMap
  let f : MonoidAlgebra k S →ₐ[k] A := S.val.comp e
  let aug : MonoidAlgebra k S →ₐ[k] k := MonoidAlgebra.lift k k S (1 : S →* k)
  obtain ⟨L, R, laws⟩ := kernelActions e
  refine ⟨MonoidAlgebra k S, I, inferInstance, inferInstance, inferInstance, inferInstance,
    I.subtype, L, R, f, Module.Projective.of_free, projectiveKernel e.toLinearMap he pd,
    ⟨aug.toLinearMap, fun t => ?_⟩, laws, fun p => cycles _ (e p).property,
    ?_, I.subtype_injective, ?_, ?_, hoff⟩
  · exact aug.commutes t
  · intro x
    have hx : e (x : MonoidAlgebra k S) = 0 := x.property
    exact (congrArg S.val hx).trans (map_zero S.val)
  · intro x hx
    obtain ⟨s, hs, hb⟩ := reps x hx
    refine ⟨MonoidAlgebra.of k S ⟨s, hs⟩, ?_⟩
    change Boundary D 0 (x - S.val (e _))
    rw [onBasis]
    exact hb
  · intro p hp
    have hz : e p = 0 := Subtype.ext (unique _ (e p).property hp)
    exact ⟨⟨p, hz⟩, rfl⟩

lemma recover (D : DGA k A) (h : HasTwoColumnModel D) : Criterion D := by
  obtain ⟨P, I, ringP, algP, addI, modI, d, L, R, f, hp, hi, _, _,
    cycles, kill, inj, reps, exactness, hoff⟩ := h
  refine ⟨hoff, f.range, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := f.mem_range.mp hx
    exact cycles p
  · intro x hx
    obtain ⟨p, hrep⟩ := reps x hx
    exact ⟨f p, f.mem_range.mpr ⟨p, rfl⟩, hrep⟩
  · intro s hs hb
    obtain ⟨p, rfl⟩ := f.mem_range.mp hs
    obtain ⟨x, rfl⟩ := exactness p hb
    exact kill x
  · let q : P →ₗ[k] f.range := f.rangeRestrict.toLinearMap
    refine ⟨P, inferInstance, inferInstance, q, hp, ?_, ?_⟩
    · intro s
      obtain ⟨p, hps⟩ := f.mem_range.mp s.property
      exact ⟨p, Subtype.ext hps⟩
    · let K := LinearMap.ker q
      have hd (x : I) : d x ∈ K := by
        change q (d x) = 0
        exact Subtype.ext (kill x)
      let j : I →ₗ[k] K := d.codRestrict K hd
      have hj : Function.Bijective j := by
        constructor
        · intro x y hxy
          exact inj (congrArg K.subtype hxy)
        · intro p
          have hz : q p = 0 := p.property
          have hb : Boundary D 0 (f p) :=
            ⟨0, (D.part (0 + 1)).zero_mem, (map_zero D.d).trans
              (show f (p : P) = 0 from congrArg Subtype.val hz).symm⟩
          obtain ⟨x, hx⟩ := exactness p hb
          exact ⟨x, Subtype.ext hx⟩
      exact Module.Projective.of_equiv' (LinearEquiv.ofBijective j hj)

end OMA.P_mo_409626

theorem OMA.solution : type_of% @OMA.S_mo_409626.main := by
  intro k _ A _ _ D
  exact ⟨OMA.P_mo_409626.buildModel D, OMA.P_mo_409626.recover D⟩
