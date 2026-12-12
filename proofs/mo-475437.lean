import OMAStatements.S_mo_475437
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.ByContra

/-!
# The spectrum of minimal descriptions

An infinite minimal description gives continuum many classes by changing
orientations independently. A finite nonzero count forces a finite ground
basis with finite equivalence classes. It therefore determines a finite
diagram. Conversely, two finite test algebras detect when an arbitrary
description fails to generate the diagram, even if it uses an infinite
second part. This identifies its minimal descriptions with the minimal
generators of the diagram.
-/

namespace OMA.S_mo_475437

variable {S : Sig}

def Bel (V : Set (Alg S)) (s t : Tm S) : Prop := ∀ A ∈ V, Holds A (s, t)

def theory (E : Set (Law S)) : Set (Alg S) := {A | ∀ e ∈ E, Holds A e}

end OMA.S_mo_475437

/-! ## Closure under subalgebras, quotients and products -/

namespace OMA.S_mo_475437

variable {S : Sig} {A B : Alg S}

lemma Hom.eval {f : A.D → B.D} (h : Hom A B f) (v : ℕ → A.D) (t : Tm S) :
    f (val A v t) = val B (f ∘ v) t := by
  induction t with
  | var => rfl
  | func g a ih =>
    simp only [val]
    rw [h]
    exact congrArg _ (funext ih)

lemma Hom.inj {f : A.D → B.D} (h : Hom A B f) (hi : Function.Injective f)
    (e : Law S) (he : Holds B e) : Holds A e := by
  intro v
  apply hi
  rw [h.eval, h.eval]
  exact he _

lemma Hom.surj {f : A.D → B.D} (h : Hom A B f) (hs : Function.Surjective f)
    (e : Law S) (he : Holds A e) : Holds B e := by
  intro v
  choose u hu using fun i => hs (v i)
  have hv : f ∘ u = v := funext hu
  rw [← hv, ← h.eval, ← h.eval, he]

lemma product_holds (e : Law S) (hA : Holds A e) (hB : Holds B e) :
    Holds (product A B) e := by
  have ha : Hom (product A B) A Prod.fst := by intro n g a; rfl
  have hb : Hom (product A B) B Prod.snd := by intro n g a; rfl
  intro v
  apply Prod.ext
  · rw [ha.eval, ha.eval, hA]
  · rw [hb.eval, hb.eval, hB]

lemma model_transfer {d : Desc S} (h : ∀ e, Holds A e → Holds B e)
    (ha : A ∈ models d) : B ∈ models d :=
  ⟨fun e he => h e (ha.1 e he), ha.2.subset fun e he => ⟨he.1, fun p => he.2 (h e p)⟩⟩

lemma pseudo_models (d : Desc S) : IsPseudo (models d) := by
  refine ⟨?_, fun _ _ _ h hi => model_transfer (h.inj hi),
    fun _ _ _ h hs => model_transfer (h.surj hs), ?_⟩
  · let A : Alg S := ⟨Unit, inferInstance, inferInstance, fun _ _ => ()⟩
    have h : ∀ e : Law S, Holds A e := fun _ _ => by apply @Subsingleton.elim Unit inferInstance
    exact ⟨A, fun e _ => h e, Set.finite_empty.subset fun e he => (he.2 (h e)).elim⟩
  · intro A B ha hb
    refine ⟨fun e he => product_holds e (ha.1 e he) (hb.1 e he),
      (ha.2.union hb.2).subset ?_⟩
    intro e he
    by_cases h : Holds A e
    · exact Or.inr ⟨he.1, fun i => he.2 (product_holds e h i)⟩
    · exact Or.inl ⟨he.1, h⟩

end OMA.S_mo_475437

/-! ## Permutations preserving satisfaction act on minimal descriptions -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

def changeLaws (σ : Equiv.Perm (Law S)) (d : Desc S) : Desc S :=
  (σ ⁻¹' d.1, σ ⁻¹' d.2)

lemma change_models (σ : Equiv.Perm (Law S)) (ok : ∀ A e, Holds A (σ e) ↔ Holds A e)
    (p : Desc S) : models (changeLaws σ p) = models p := by
  ext A
  have eq : {e ∈ (changeLaws σ p).2 | ¬ Holds A e} =
      σ ⁻¹' {e ∈ p.2 | ¬ Holds A e} := by
    ext e
    simp [changeLaws,ok]
  unfold models
  simp only [mem_ofPred_eq,eq]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_, b.of_preimage σ.surjective⟩
    intro e he
    obtain ⟨x,rfl⟩ := σ.surjective e
    exact (ok A x).mpr (a x he)
  · rintro ⟨a,b⟩
    exact ⟨fun x h => (ok A x).mp (a (σ x) h), b.preimage σ.injective.injOn⟩

lemma change_min (σ : Equiv.Perm (Law S)) (ok : ∀ A e, Holds A (σ e) ↔ Holds A e)
    (h : IsMin V d) : IsMin V (changeLaws σ d) := by
  refine ⟨(change_models σ ok d).trans h.1, ?_⟩
  intro p e f m
  have hs : ∀ A x, Holds A (σ.symm x) ↔ Holds A x := by
    intro A x
    simpa using (ok A (σ.symm x)).symm
  have sub : (changeLaws σ.symm p).1 ⊆ d.1 := by
    intro x hx
    simpa using (show σ (σ.symm x) ∈ d.1 from e hx)
  have sub' : (changeLaws σ.symm p).2 ⊆ d.2 := by
    intro x hx
    simpa using (show σ (σ.symm x) ∈ d.2 from f hx)
  obtain ⟨a,b⟩ := h.2 _ sub sub' ((change_models σ.symm hs p).trans m)
  constructor
  · simpa [changeLaws,preimage_preimage,Function.comp_def] using congrArg (σ ⁻¹' ·) a
  · simpa [changeLaws,preimage_sdiff,preimage_preimage,Function.comp_def] using
      b.preimage (f := σ) σ.injective.injOn

end OMA.S_mo_475437

/-! ## Discarding redundant copies of an equation -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

lemma holds_swap (A : Alg S) (e : Law S) : Holds A e.swap ↔ Holds A e :=
  ⟨fun h v => (h v).symm, fun h v => (h v).symm⟩

noncomputable def representative (e : Law S) : Law S :=
  Classical.choose (show ∃ x : Law S, x = e ∨ x = e.swap from ⟨e,Or.inl rfl⟩)

lemma representative_eq (e : Law S) : representative e = e ∨ representative e = e.swap :=
  Classical.choose_spec (show ∃ x : Law S, x = e ∨ x = e.swap from ⟨e,Or.inl rfl⟩)

lemma representative_swap (e : Law S) : representative e.swap = representative e := by
  have hh : (fun x : Law S => x = e.swap ∨ x = e.swap.swap) =
      (fun x => x = e ∨ x = e.swap) := by ext x; simp [or_comm]
  let r (a : Law S) : {p : Law S → Prop // ∃ x, p x} :=
    ⟨fun x => x = a ∨ x = a.swap, a, Or.inl rfl⟩
  have he : r e.swap = r e := Subtype.ext hh
  exact congrArg (fun p : {p : Law S → Prop // ∃ x, p x} => Classical.choose p.2) he

def thin (P : Set (Law S)) : Set (Law S) :=
  {e ∈ P | e.swap ≠ e ∧ (e.swap ∈ P → representative e = e)}

def singles (P : Set (Law S)) : Set (Law S) := {e ∈ P | e.swap ∉ P}

lemma thin_cover (P : Set (Law S)) (e : Law S) (he : e ∈ P) (hn : e.swap ≠ e) :
    e ∈ thin P ∨ e.swap ∈ thin P := by
  by_cases k : e.swap ∈ P
  · rcases representative_eq e with r|r
    · exact .inl ⟨he,hn,fun _ => r⟩
    · exact .inr ⟨k, by simpa using Ne.symm hn,fun _ => (representative_swap e).trans r⟩
  · exact .inl ⟨he,hn,fun m => (k m).elim⟩

lemma thin_models (d : Desc S) : models (thin d.1,thin d.2) = models d := by
  ext A
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro e he
      by_cases eq : e.swap = e
      · have : e.2 = e.1 := congrArg Prod.fst eq
        exact fun v => by rw [this]
      exact (thin_cover _ _ he eq).elim (a _) (fun H => (holds_swap A e).mp (a _ H))
    · have hf : {x ∈ thin d.2 | ¬Holds A x}.Finite := b
      refine (hf.union (hf.image Prod.swap)).subset ?_
      rintro e ⟨he,ne⟩
      have hn : e.swap ≠ e := fun h' => ne (fun v => by
        rw [show e.2 = e.1 from congrArg Prod.fst h'])
      rcases thin_cover _ _ he hn with t|t
      · exact .inl ⟨t,ne⟩
      · exact .inr ⟨e.swap,⟨t,mt (holds_swap A e).mp ne⟩,rfl⟩
  · rintro ⟨a,b⟩
    exact ⟨fun e he => a e he.1, b.subset (fun e he => ⟨he.1.1,he.2⟩)⟩

lemma thin_min (h : IsMin V d) : thin d.1 = d.1 ∧ (d.2 \ thin d.2).Finite :=
  h.2 (thin d.1,thin d.2) (fun _ hx => hx.1) (fun _ hx => hx.1) ((thin_models d).trans h.1)

lemma no_mate (h : IsMin V d) {e : Law S} (he : e ∈ d.1) : e.swap ∉ d.1 := by
  intro ha
  have m : e ∈ thin d.1 := (thin_min h).1.symm ▸ he
  have n : e.swap ∈ thin d.1 := (thin_min h).1.symm ▸ ha
  exact m.2.1 (((n.2.2 he).symm.trans (representative_swap e)).trans (m.2.2 ha))

lemma singles_large (P : Set (Law S)) (hi : P.Infinite)
    (ht : (P \ thin P).Finite) : (singles P).Infinite := by
  intro hf
  apply hi
  refine ((hf.union ht).union (ht.image Prod.swap)).subset ?_
  intro e he
  by_cases hs : e.swap ∈ P
  · by_cases t : e ∈ thin P
    · refine .inr ⟨e.swap,⟨hs,fun q => ?_⟩,rfl⟩
      exact t.2.1 (((q.2.2 he).symm.trans (representative_swap e)).trans (t.2.2 hs))
    · exact .inl (.inr ⟨he,t⟩)
  · exact .inl (.inl ⟨he,hs⟩)

end OMA.S_mo_475437

/-! ## Independent changes of orientation -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

noncomputable section

def toggled (W : Set (Law S)) (e : Law S) : Law S := by
  classical
  exact if e ∈ W ∨ e.swap ∈ W then e.swap else e

lemma twice (W : Set (Law S)) : Function.Involutive (toggled W) := by
  intro e
  classical
  by_cases h : e ∈ W ∨ e.swap ∈ W
  · have h' : e.swap ∈ W ∨ e ∈ W := h.symm
    simp [toggled,h,h']
  · simp [toggled,h]

def switches (W : Set (Law S)) : Equiv.Perm (Law S) :=
  ⟨toggled W,toggled W,twice W,twice W⟩

lemma switches_min (W : Set (Law S)) (h : IsMin V d) :
    IsMin V (changeLaws (switches W) d) := by
  apply change_min _ _ h
  intro A e
  change Holds A (toggled W e) ↔ Holds A e
  unfold toggled
  split
  · exact holds_swap _ _
  · rfl

lemma same_class {x y : Desc S} (he : classOf x = classOf y) :
    x.1 = y.1 ∧ (x.2 \ y.2).Finite ∧ (y.2 \ x.2).Finite := by
  have : y ∈ classOf y := ⟨rfl, by simp, by simp⟩
  rwa [← he] at this

/-- Assign one whole infinite row of laws to each bit. -/
lemma row_switch (P : Set (Law S)) (h : (singles P).Infinite) :
    ∃ W : Set ℕ → Set (Law S), ∀ I J : Set ℕ,
      ((switches (W I) ⁻¹' P) \ (switches (W J) ⁻¹' P)).Finite → J ⊆ I := by
  let f (i j : ℕ) := (h.natEmbedding _ (Nat.pair i j)).val
  have good (i j) : f i j ∈ P ∧ (f i j).swap ∉ P :=
    (h.natEmbedding _ (Nat.pair i j)).property
  have inj (i j k l) (e : f i j = f k l) : i = k ∧ j = l :=
    Nat.pair_eq_pair.mp ((h.natEmbedding _).injective (Subtype.ext e))
  let W (I : Set ℕ) : Set (Law S) := {e | ∃ i ∈ I, ∃ j, f i j = e}
  have test (I : Set ℕ) (i j : ℕ) :
      f i j ∈ switches (W I) ⁻¹' P ↔ i ∉ I := by
    have e : f i j ∈ W I ↔ i ∈ I := by
      constructor
      · rintro ⟨k,hk,l,g⟩
        exact (inj _ _ _ _ g).1 ▸ hk
      · exact fun hi => ⟨i,hi,j,rfl⟩
    have n : (f i j).swap ∉ W I := by
      rintro ⟨k,_,l,g⟩
      exact (good i j).2 (g ▸ (good k l).1)
    change toggled (W I) (f i j) ∈ P ↔ _
    by_cases hi : i ∈ I <;> simp [toggled,e,n,hi,(good i j).1,(good i j).2]
  refine ⟨W,?_⟩
  intro I J fin i hj
  by_contra hi
  have inf := Set.infinite_range_of_injective (f := f i)
    (fun j l eq => (inj i j i l eq).2)
  apply inf
  refine fin.subset ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨(test I i j).mpr hi, fun g => (test J i j).mp g hj⟩

lemma infinite_tally (V : Set (Alg S)) (d : Desc S) (h : IsMin V d)
    (hi : d.1.Infinite ∨ d.2.Infinite) : 𝔠 ≤ tally V := by
  suffices hh : ∃ W : Set ℕ → Set (Law S), ∀ I J,
      classOf (changeLaws (switches (W I)) d) = classOf (changeLaws (switches (W J)) d) → I = J by
    obtain ⟨W,inj⟩ := hh
    let g : Set ℕ → classes V := fun I =>
      ⟨classOf (changeLaws (switches (W I)) d),_,switches_min (W I) h,rfl⟩
    rw [← mk_set_nat]
    exact mk_le_of_injective (f := g) (fun I J he => inj I J (congrArg Subtype.val he))
  rcases hi with h₁|h₂
  · obtain ⟨W,ok⟩ := row_switch _ (singles_large _ h₁ (by simp [(thin_min h).1]))
    refine ⟨W, fun I J he => Set.Subset.antisymm (ok J I ?_) (ok I J ?_)⟩
    · have : switches (W I) ⁻¹' d.1 = switches (W J) ⁻¹' d.1 := (same_class he).1
      simp [this]
    · have : switches (W I) ⁻¹' d.1 = switches (W J) ⁻¹' d.1 := (same_class he).1
      simp [this]
  · obtain ⟨W,ok⟩ := row_switch _ (singles_large _ h₂ (thin_min h).2)
    exact ⟨W, fun I J he => Set.Subset.antisymm
      (ok J I (same_class he).2.2) (ok I J (same_class he).2.1)⟩

lemma finite_desc (V : Set (Alg S)) (hf : tally V < ℵ₀) (d : Desc S) (h : IsMin V d) :
    d.1.Finite ∧ d.2.Finite := by
  by_contra! H
  exact (not_le_of_gt hf) (aleph0_le_continuum.trans
    (infinite_tally V d h (or_iff_not_imp_left.mpr fun he => H (not_not.mp he))))

end
end OMA.S_mo_475437

/-! ## The infinite spectrum -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

variable [Countable (Σ n, S n)]

lemma tally_upper (V : Set (Alg S)) : tally V ≤ 𝔠 := by
  have h : #(Set (Law S)) ≤ 𝔠 := by
    rw [mk_set, ← two_power_aleph0]
    exact power_le_power_left (two_ne_zero : (2 : Cardinal.{0}) ≠ 0) mk_le_aleph0
  calc
    tally V ≤ #(↥(Set.range (@classOf S))) := mk_le_mk_of_subset (by
      rintro _ ⟨d,_,rfl⟩
      exact ⟨d,rfl⟩)
    _ ≤ #(Desc S) := mk_range_le
    _ ≤ 𝔠 := by
      rw [Desc, mk_prod, lift_id]
      exact (mul_le_mul' h h).trans continuum_mul_self.le

lemma tally_countable (V : Set (Alg S))
    (hf : ∀ d, IsMin V d → d.1.Finite ∧ d.2.Finite) : tally V ≤ ℵ₀ := by
  let f (p : Finset (Law S) × Finset (Law S)) := @classOf S (↑p.1, ↑p.2)
  calc
    tally V ≤ #(↥(Set.range f)) := mk_le_mk_of_subset (by
      rintro _ ⟨d,h,rfl⟩
      exact ⟨((hf d h).1.toFinset,(hf d h).2.toFinset),by simp [f]⟩)
    _ ≤ _ := mk_range_le.trans mk_le_aleph0

lemma tally_trichotomy (V : Set (Alg S)) :
    tally V < ℵ₀ ∨ tally V = ℵ₀ ∨ tally V = 𝔠 := by
  by_cases hf : ∀ d, IsMin V d → d.1.Finite ∧ d.2.Finite
  · rcases (tally_countable V hf).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · push Not at hf
    obtain ⟨d,h,hi⟩ := hf
    refine Or.inr (Or.inr ((tally_upper V).antisymm (infinite_tally V d h ?_)))
    exact or_iff_not_imp_left.mpr (fun he => hi (not_not.mp he))

end OMA.S_mo_475437

/-! ## Reversing all equations rules out three classes -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

lemma fin_class {p : Desc S} (hd : d.2.Finite) (hp : p.2.Finite) (he : d.1 = p.1) :
    classOf d = classOf p := by
  ext x
  change (d.1 = x.1 ∧ _ ∧ _) ↔ (p.1 = x.1 ∧ _ ∧ _)
  rw [he]
  constructor
  · rintro ⟨e,_,h⟩
    refine ⟨e,hp.sdiff,(h.union hd).subset ?_⟩
    intro t ht
    exact (em (t ∈ d.2)).elim Or.inr (fun g => .inl ⟨ht.1,g⟩)
  · rintro ⟨e,_,h⟩
    refine ⟨e,hd.sdiff,(h.union hp).subset ?_⟩
    intro t ht
    exact (em (t ∈ p.2)).elim Or.inr (fun g => .inl ⟨ht.1,g⟩)

lemma three_fixed (f : Fin 3 → Fin 3) (h : Function.Involutive f) :
    ∃ i, f i = i := by
  by_contra! hn
  have a := hn 0
  have b := hn 1
  have c := hn 2
  have u := h 0
  have v := h 1
  have w := h 2
  have all (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases all (f 0) with i|i|i <;> rcases all (f 1) with j|j|j <;>
    rcases all (f 2) with k|k|k <;> simp_all

lemma no_three (V : Set (Alg S)) : tally V ≠ 3 := by
  intro ht
  have hfin := finite_desc V (by rw [ht]; exact_mod_cast (natCast_lt_aleph0 (n := 3)))
  have hm : #(Fin 3) = #(classes V) := by simpa [tally] using ht.symm
  let e := Classical.choice (Cardinal.eq.mp hm)
  choose d good repr using (fun i : Fin 3 => show ∃ d, IsMin V d ∧ (e i).val = classOf d
    from (e i).property)
  have inj : Function.Injective (fun i => (d i).1) := by
    intro i j h
    refine e.injective (Subtype.ext ?_)
    rw [repr i,repr j]
    exact fin_class (hfin _ (good _)).2 (hfin _ (good _)).2 h
  let t := switches (Set.univ : Set (Law S))
  let f (i : Fin 3) := e.symm ⟨classOf (changeLaws t (d i)),_,switches_min Set.univ (good i),rfl⟩
  have turn (i : Fin 3) : (d (f i)).1 = t ⁻¹' (d i).1 := by
    apply (same_class (x := d (f i)) (y := changeLaws t (d i)) ?_).1
    rw [← repr]
    simp [f]
  have invol : Function.Involutive f := by
    intro i
    apply inj
    change (d (f (f i))).1 = (d i).1
    rw [turn, turn]
    exact Set.ext (fun x => show t (t x) ∈ (d i).1 ↔ x ∈ (d i).1 from
      by rw [show t (t x) = x from twice _ _])
  obtain ⟨i,hi⟩ := three_fixed f invol
  have hem : (d i).1 = ∅ := by
    have h := turn i
    rw [hi] at h
    refine Set.eq_empty_of_forall_notMem fun x hx => no_mate (good i) hx ?_
    have hx' : t x ∈ (d i).1 := (show x ∈ t ⁻¹' (d i).1 from h ▸ hx)
    change toggled Set.univ x ∈ (d i).1 at hx'
    simpa [toggled] using hx'
  have hzero : models ((∅,∅) : Desc S) = V := by
    rw [← (good i).1]
    ext A
    constructor
    · exact fun _ => ⟨by simp [hem],(hfin _ (good i)).2.subset fun _ hx => hx.1⟩
    · exact fun _ => ⟨by simp,finite_empty.subset fun _ hx => hx.1⟩
  have hz (j : Fin 3) : ∅ = (d j).1 := ((good j).2 (∅,∅) (empty_subset _)
    (empty_subset _) hzero).1
  exact (show (0 : Fin 3) ≠ 1 by decide) (inj ((hz 0).symm.trans (hz 1)))

end OMA.S_mo_475437

/-! ## Finite tallies force ground equations in the first part -/

namespace OMA.S_mo_475437
open Cardinal Set FirstOrder.Language.Term
open scoped Cardinal

variable {S : Sig} {V : Set (Alg S)}

def basisPool (V : Set (Alg S)) : Set (Law S) := {e | ∃ d, IsMin V d ∧ e ∈ d.1}

lemma pool_finite (hf : tally V < ℵ₀) : (basisPool V).Finite := by
  let B (c : Set (Desc S)) := {e | ∃ d ∈ c, e ∈ d.1}
  have h : (classes V).Finite := lt_aleph0_iff_set_finite.mp hf
  have hB : ∀ c ∈ classes V, (B c).Finite := by
    rintro _ ⟨d, hd, rfl⟩
    refine (finite_desc V hf d hd).1.subset ?_
    rintro e ⟨q,hq,he⟩
    rwa [show d.1 = q.1 from hq.1]
  refine (h.biUnion hB).subset ?_
  rintro e ⟨d,hd,he⟩
  exact Set.mem_iUnion.mpr ⟨classOf d, Set.mem_iUnion.mpr ⟨⟨d,hd,rfl⟩,d,⟨rfl, by simp, by simp⟩,he⟩⟩

lemma val_subst (A : Alg S) (v : ℕ → A.D) (f : ℕ → ℕ) (t : Tm S) :
    val A v (t.relabel f) = val A (v ∘ f) t := by
  induction t with
  | var => rfl
  | func g a ih =>
    simp only [relabel,val]
    exact congrArg _ (funext ih)

lemma var_subst (t : Tm S) (f : ℕ → ℕ) (x : ℕ) (hx : x ∈ t.varFinset) :
    f x ∈ (t.relabel f).varFinset := by
  induction t with
  | var i =>
    simp only [varFinset,Finset.mem_singleton] at hx
    simp [hx,relabel,varFinset]
  | func g a ih =>
    rw [varFinset,Finset.mem_biUnion] at hx
    obtain ⟨i,hi,hx⟩ := hx
    rw [relabel,varFinset,Finset.mem_biUnion]
    exact ⟨i,hi,ih i hx⟩

def renamePair (S : Sig) (f : Equiv.Perm ℕ) : Equiv.Perm (Law S) :=
  Equiv.prodCongr (relabelEquiv f) (relabelEquiv f)

lemma holds_renamePair (f : Equiv.Perm ℕ) (A : Alg S) (e : Law S) :
    Holds A (renamePair S f e) ↔ Holds A e := by
  change (∀ v, val A v (e.1.relabel f) = val A v (e.2.relabel f)) ↔ _
  simp only [val_subst]
  constructor
  · intro h v
    have he : (v ∘ f.symm) ∘ f = v := by ext; simp
    simpa only [he] using h (v ∘ f.symm)
  · exact fun h v => h _

lemma ground_eq (hf : tally V < ℵ₀) : ∀ e ∈ basisPool V, Ground e.1 ∧ Ground e.2 := by
  let B (e : Law S) := ((e.1.varFinset ∪ e.2.varFinset : Finset ℕ) : Set ℕ)
  have hi : (⋃ e ∈ basisPool V, B e).Finite :=
    (pool_finite hf).biUnion fun e _ => Finset.finite_toSet _
  rintro e ⟨d,hd,he⟩
  have hB : ∀ x, x ∈ B e → False := by
    intro x hx
    apply Set.infinite_univ (α := ℕ)
    refine hi.subset fun y _ => ?_
    let f := Equiv.swap x y
    let e' : Law S := (e.1.relabel f,e.2.relabel f)
    have hs : e' ∈ basisPool V := by
      refine ⟨_,change_min _ (holds_renamePair f.symm) hd,?_⟩
      change renamePair S f.symm (renamePair S f e) ∈ d.1
      exact ((renamePair S f).symm_apply_apply e).symm ▸ he
    refine Set.mem_iUnion.mpr ⟨e',Set.mem_iUnion.mpr ⟨hs,?_⟩⟩
    have hxy : f x = y := Equiv.swap_apply_left _ _
    rw [← hxy]
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union.mpr (Or.inl (var_subst _ _ _ h))
    · exact Finset.mem_union.mpr (Or.inr (var_subst _ _ _ h))
  exact ⟨Finset.eq_empty_of_forall_notMem fun x hx => hB x (Finset.mem_union.mpr (Or.inl hx)),
    Finset.eq_empty_of_forall_notMem fun x hx => hB x (Finset.mem_union.mpr (Or.inr hx))⟩

end OMA.S_mo_475437

/-! ## Only generators inside the diagram are needed, even for arbitrary descriptions -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

lemma table_models (P : Set (Law S)) : models (P,∅) = theory P := by
  ext A
  exact ⟨fun h => h.1,fun h => ⟨h,finite_empty.subset fun _ hx => hx.1⟩⟩

lemma pseudo_theory (P : Set (Law S)) : IsPseudo (theory P) := by
  rw [← table_models]
  exact pseudo_models _

lemma table_entails (D : Diagram S) {P : Set (Law S)} (hp : P ⊆ D.R)
    (hg : Generates D P) : models (P,∅) = theory D.R := by
  rw [table_models]
  ext A
  refine ⟨fun ha e he => ?_,fun ha x hx => ha x (hp hx)⟩
  let Q := {x ∈ D.R | Holds A x}
  have hc : Compatible D.X Q := by
    refine ⟨fun h => D.ok.inside h.1,fun h => ⟨D.ok.refl h,fun _ => rfl⟩,
      fun h => ⟨D.ok.symm h.1,fun v => (h.2 v).symm⟩,
      fun h k => ⟨D.ok.trans h.1 k.1,fun v => (h.2 v).trans (k.2 v)⟩,?_⟩
    intro n f s t hs ht h
    refine ⟨D.ok.cong hs ht (fun i => (h i).1),fun v => ?_⟩
    exact congrArg (A.op f) (funext fun i => (h i).2 v)
  exact (hg Q (fun _ hx => hx.1) hc (fun x hx => ⟨hp hx,ha x hx⟩) he).2

section
variable (D : Diagram S)
variable (sep : ∀ (P : Set (Law S)), P ⊆ D.R → ¬ Generates D P →
  ∃ A B : Alg S, A ∈ theory P ∧ A ∉ theory D.R ∧ B ∈ theory D.R ∧
    ∀ e, Holds B e → ¬ Holds A e → e ∈ D.R)
include sep

/-- The cofinite component cannot hide a missing generator. The two test
algebras can disagree in the relevant direction only on the finite table. -/
lemma table_needed {p : Desc S} (hp : models p = theory D.R) :
    Generates D (p.1 ∩ D.R) := by
  by_contra hn
  obtain ⟨A,B,ha,na,hb,cut⟩ := sep _ inter_subset_right hn
  rw [← hp] at na hb
  have hR : D.R.Finite := (D.fin.prod D.fin).subset (by
    rintro ⟨s,t⟩ h
    exact D.ok.inside h)
  apply na
  refine ⟨fun e he => ?_, (hb.2.union hR).subset ?_⟩
  · by_contra hn'
    exact hn' (ha e ⟨he,cut e (hb.1 e he) hn'⟩)
  · rintro e ⟨he,hn'⟩
    by_cases h : Holds B e
    · exact .inr (cut e h hn')
    · exact .inl ⟨he,h⟩

lemma table_get (p : Desc S) (hp : IsMin (theory D.R) p) :
    p.1 ∈ bases D ∧ p.2.Finite := by
  have hg := table_needed D sep hp.1
  obtain ⟨he,hf⟩ := hp.2 (_,∅) (show p.1 ∩ D.R ⊆ p.1 from inter_subset_left)
    (empty_subset _) (table_entails D inter_subset_right hg)
  change p.1 ∩ D.R = p.1 at he
  rw [he] at hg
  have sub : p.1 ⊆ D.R := he ▸ (show p.1 ∩ D.R ⊆ D.R from inter_subset_right)
  refine ⟨⟨sub,hg,fun Q hq gq => ?_⟩,by simpa using hf⟩
  exact (hp.2 (Q,∅) hq (empty_subset _) (table_entails D (hq.trans sub) gq)).1

lemma table_put (P : Set (Law S)) (hP : P ∈ bases D) :
    IsMin (theory D.R) (P,∅) := by
  refine ⟨table_entails D hP.1 hP.2.1,fun q hq _ hm => ⟨?_,finite_empty.sdiff⟩⟩
  have h := table_needed D sep hm
  rw [inter_eq_self_of_subset_left (hq.trans hP.1)] at h
  exact hP.2.2 _ hq h

lemma tally_eq_bases : tally (theory D.R) = Cardinal.mk (bases D) := by
  let f : bases D → classes (theory D.R) :=
    fun P => ⟨classOf (P.val,∅),_,table_put D sep _ P.property,rfl⟩
  have inj : Function.Injective f := by
    intro P Q e
    exact Subtype.ext (same_class (x := (P.val,∅)) (y := (Q.val,∅)) (congrArg Subtype.val e)).1
  have sur : Function.Surjective f := by
    rintro ⟨c,p,hp,rfl⟩
    obtain ⟨hb,hf⟩ := table_get D sep p hp
    exact ⟨⟨_,hb⟩,Subtype.ext (fin_class (d := (p.1,∅)) (p := p) finite_empty hf rfl)⟩
  exact (mk_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm

end
end OMA.S_mo_475437

/-! ## Removing equations with infinitely many equivalent terms -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal
variable {S : Sig} {V : Set (Alg S)} {d : Desc S}

lemma finite_extract {E : Set (Law S)} (he : E.Finite) (hv : theory E = V) :
    ∃ P ⊆ E, IsMin V (P,∅) := by
  have h := he.powerset.sep (fun P => theory P = V)
  obtain ⟨P,⟨hp,hv'⟩,hm⟩ := h.exists_minimal ⟨E,mem_powerset Subset.rfl,hv⟩
  refine ⟨P,hp,(table_models P).trans hv',fun q hq hq' hqv => ⟨?_,finite_empty.sdiff⟩⟩
  have eq : q = (q.1,∅) := Prod.ext rfl (eq_empty_of_subset_empty hq')
  have eq' := (table_models q.1).symm.trans ((congrArg models eq.symm).trans hqv)
  exact Set.Subset.antisymm hq (hm ⟨mem_powerset (hq.trans hp),eq'⟩ hq)

/-- Replace a law by a path through a fresh term. Extracting any minimal
subbasis would have to discard both edges, contradicting minimality. -/
lemma pool_small_class (hf : tally V < ℵ₀) {e : Law S} (he : e ∈ basisPool V) :
    {t | Bel V e.1 t}.Finite := by
  obtain ⟨d,hd,he⟩ := he
  obtain ⟨h1,h2⟩ := finite_desc V hf d hd
  by_contra hi
  have hpool := pool_finite hf
  obtain ⟨u,hu,hfresh⟩ := Set.Infinite.exists_notMem_finite hi
    ((hpool.image Prod.fst).union (hpool.image Prod.snd))
  let E : Set (Law S) := insert (e.1,u) (insert (u,e.2) (d.1 \ {e}))
  have hE : E.Finite := ((h1.sdiff).insert _).insert _
  have hV : theory E = V := by
    ext A
    constructor
    · intro h
      rw [← hd.1]
      refine ⟨fun x hx => ?_,h2.subset (fun _ h => h.1)⟩
      by_cases g : x = e
      · subst x
        exact fun v => (h _ (Or.inl rfl) v).trans (h _ (Or.inr (Or.inl rfl)) v)
      · exact h _ (Or.inr (Or.inr ⟨hx,g⟩))
    · intro ha
      have h : A ∈ models d := hd.1.symm ▸ ha
      rintro x (rfl|rfl|hx)
      · exact hu A ha
      · exact fun v => (hu A ha v).symm.trans (h.1 e he v)
      · exact h.1 _ hx.1
  obtain ⟨P,hP,hmin⟩ := finite_extract hE hV
  have sub : P ⊆ d.1 \ {e} := by
    intro x hx
    have hp : x ∈ basisPool V := ⟨_,hmin,hx⟩
    rcases hP hx with rfl|rfl|h
    · exact (hfresh (Or.inr ⟨_,hp,rfl⟩)).elim
    · exact (hfresh (Or.inl ⟨_,hp,rfl⟩)).elim
    · exact h
  have eq : P = d.1 := (hd.2 _ (sub.trans sdiff_subset) (empty_subset _) hmin.1).1
  exact (sub (eq.symm ▸ he)).2 rfl

lemma clean_basis (V : Set (Alg S)) (hf : tally V < ℵ₀) (hne : tally V ≠ 0) :
    ∃ E : Set (Law S), E.Finite ∧ (∀ e ∈ E, Ground e.1 ∧ Ground e.2) ∧
      (∀ e ∈ E, {t | Bel V e.1 t}.Finite) ∧ theory E = V := by
  obtain ⟨⟨_,d,hd,rfl⟩⟩ := mk_ne_zero_iff.mp hne
  obtain ⟨h1,h2⟩ := finite_desc V hf d hd
  have sub : d.1 ⊆ basisPool V := fun _ he => ⟨d,hd,he⟩
  refine ⟨d.1,h1,fun e he => ground_eq hf _ (sub he),fun e he =>
    pool_small_class hf (sub he),?_⟩
  rw [← hd.1]
  ext A
  exact ⟨fun h => ⟨h,h2.subset (fun _ hx => hx.1)⟩, fun h => h.1⟩

end OMA.S_mo_475437

/-! ## A finite algebra recognizing a given term with only finitely many preimages -/

namespace OMA.S_mo_475437

open FirstOrder.Language.Term

variable {S : Sig}

lemma ground_func_iff {n : ℕ} {f : S n} {s : Fin n → Tm S} :
    Ground (.func f s) ↔ ∀ i, Ground (s i) := by
  simp [Ground, varFinset, Finset.ext_iff]
  exact forall_comm

lemma not_ground_var (i : ℕ) : ¬ Ground (S:=S) (.var i) := by
  simp [Ground, varFinset]

lemma eval_const (A : Alg S) (v w : ℕ → A.D) (t : Tm S) (h : Ground t) :
    val A v t = val A w t := by
  induction t with
  | var i => exact (not_ground_var i h).elim
  | func f s ih =>
    simp only [val]
    exact congrArg _ (funext fun i => ih i (ground_func_iff.mp h i))

private def subs : Tm S → Set (Tm S)
  | .var i => {.var i}
  | .func f s => insert (.func f s) (⋃ i, subs (s i))

private lemma has_subs (t : Tm S) : t ∈ subs t := by
  cases t <;> simp [subs]

private lemma finite_subs (t : Tm S) : (subs t).Finite := by
  induction t with
  | var => simp [subs]
  | func f s ih => rw [subs]; exact (Set.finite_iUnion ih).insert _

private lemma subs_subset {n : ℕ} {f : S n} {s : Fin n → Tm S}
    {X : Set (Tm S)} (h : subs (.func f s) ⊆ X) (i) : subs (s i) ⊆ X := by
  rw [subs] at h
  exact fun t ht => h (Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem i ht))

namespace SmallClasses

variable {V : Set (Alg S)} {X : Set (Tm S)} {x y z : Tm S}

def cls (V : Set (Alg S)) (x : Tm S) := {y | Bel V x y}

lemma brefl (V : Set (Alg S)) (x : Tm S) : Bel V x x := fun _ _ _ => rfl

lemma bsymm (h : Bel V x y) : Bel V y x := fun A hA v => (h A hA v).symm

lemma btrans (h : Bel V x y) (g : Bel V y z) : Bel V x z :=
  fun A hA v => (h A hA v).trans (g A hA v)

lemma cls_eq (h : Bel V x y) : cls V x = cls V y :=
  Set.ext fun _ => ⟨fun p => btrans (bsymm h) p, fun p => btrans h p⟩

lemma bcong {n} {f : S n} {s t : Fin n → Tm S} (h : ∀ i, Bel V (s i) (t i)) :
    Bel V (.func f s) (.func f t) := by
  intro A hA v
  change val A v (.func f s) = val A v (.func f t)
  simp only [val]
  exact congrArg _ (funext fun i => h i A hA v)

/-- States are subsets of a finite stock of terms. A node may be matched by
its syntax, or by equivalence if its class is finite. This allows recognition
of the basis equations without identifying infinitely many new inputs. -/
def parse (V : Set (Alg S)) (hX : X.Finite) : Alg S where
  D := Set X
  fin := by
    let _ : Finite X := hX
    infer_instance
  ne := ⟨∅⟩
  op {n} f a := {x | ∃ s : Fin n → X, (∀ i, s i ∈ a i) ∧
    (x.val = func f (fun i => (s i).val) ∨
     (cls V x.val).Finite ∧ Bel V x.val (.func f (fun i => (s i).val)))}

def input (X : Set (Tm S)) (i : ℕ) : Set X := {x | x.val = .var i}

def readTerm (V : Set (Alg S)) (hX : X.Finite) (t : Tm S) : Set X :=
  val (parse V hX) (input X) t

lemma read_func {hX : X.Finite} {x : X} {n} {f : S n} {t : Fin n → Tm S} :
    x ∈ readTerm V hX (.func f t) ↔ ∃ s : Fin n → X, (∀ i, s i ∈ readTerm V hX (t i)) ∧
      (x.val = func f (fun i => (s i).val) ∨
       (cls V x.val).Finite ∧ Bel V x.val (.func f (fun i => (s i).val))) := by
  unfold readTerm
  simp only [val]
  rfl

lemma read_sound {hX : X.Finite} {x : X} (h : x ∈ readTerm V hX y) : Bel V x.val y := by
  induction y generalizing x with
  | var i =>
    change x.val = .var i at h
    rw [h]
    exact brefl _ _
  | func f t ih =>
    rw [read_func] at h
    obtain ⟨s, hs, h⟩ := h
    have hb : Bel V (.func f (fun i => (s i).val)) (.func f t) :=
      bcong fun i => ih i (hs i)
    rcases h with h | h
    · rw [h]; exact hb
    · exact btrans h.2 hb

lemma read_self (V : Set (Alg S)) (hX : X.Finite) (t : Tm S) (h : subs t ⊆ X) :
    (⟨t, h (has_subs t)⟩ : X) ∈ readTerm V hX t := by
  induction t with
  | var i => rfl
  | func f t ih =>
    rw [read_func]
    exact ⟨fun i => ⟨t i, subs_subset h i (has_subs _)⟩, fun i => ih i (subs_subset h i), .inl rfl⟩

lemma read_closed (hX : X.Finite) {x : X} (h : subs y ⊆ X)
    (hg : Ground y) (hf : (cls V x.val).Finite) (hc : Bel V x.val y) :
    x ∈ readTerm V hX y := by
  cases y with
  | var i => exact (not_ground_var i hg).elim
  | func f t =>
    rw [read_func]
    exact ⟨fun i => ⟨t i, subs_subset h i (has_subs _)⟩,
      fun i => read_self V hX _ (subs_subset h i), .inr ⟨hf, hc⟩⟩

lemma read_eq (hX : X.Finite) (hx : subs x ⊆ X) (hy : subs y ⊆ X)
    (gx : Ground x) (gy : Ground y) (hf : (cls V x).Finite) (hc : Bel V x y) :
    Holds (parse V hX) (x, y) := by
  intro v
  change val (parse V hX) v x = val (parse V hX) v y
  rw [eval_const _ v (input X) _ gx, eval_const _ v (input X) _ gy]
  change readTerm V hX x = readTerm V hX y
  ext z
  constructor
  · intro h
    have hz := read_sound h
    exact read_closed hX hy gy (by rw [cls_eq hz]; exact hf) (btrans hz hc)
  · intro h
    have hz := btrans (read_sound h) (bsymm hc)
    exact read_closed hX hx gx (by rw [cls_eq hz]; exact hf) hz

lemma read_finite (V : Set (Alg S)) (hX : X.Finite) (x : Tm S) (hx : x ∈ X) :
    {t | (⟨x, hx⟩ : X) ∈ readTerm V hX t}.Finite := by
  induction x with
  | var i =>
    by_cases h : (cls V (.var i)).Finite
    · exact h.subset fun _ ht => read_sound ht
    refine (Set.finite_singleton (.var i : Tm S)).subset ?_
    rintro (j | ⟨f, t⟩) ht
    · exact Eq.symm (show (.var i : Tm S) = .var j from ht)
    · obtain ⟨s, _, he | hh⟩ := read_func.mp ht
      · cases he
      · exact (h hh.1).elim
  | @func n f s ih =>
    by_cases h : (cls V (.func f s)).Finite
    · exact h.subset fun _ ht => read_sound ht
    let W (i : Fin n) := {t | ∃ m : s i ∈ X, (⟨s i, m⟩ : X) ∈ readTerm V hX t}
    have hw : ∀ i, (W i).Finite := by
      intro i
      by_cases hm : s i ∈ X
      · exact (ih i hm).subset fun t ht => ht.choose_spec
      · exact Set.finite_empty.subset fun _ ht => (hm ht.choose).elim
    refine ((Set.Finite.pi' hw).image (fun t => func f t)).subset ?_
    intro t ht
    cases t with
    | var j =>
      change func f s = var j at ht
      cases ht
    | func g t =>
      obtain ⟨u, hu, he | hh⟩ := read_func.mp ht
      · change func f s = func g (fun i => (u i).val) at he
        cases he
        exact ⟨t, fun i => ⟨(u i).property, hu i⟩, rfl⟩
      · exact (h hh.1).elim

lemma finite_classes (E : Set (Law S)) (he : E.Finite)
    (hg : ∀ e ∈ E, Ground e.1 ∧ Ground e.2)
    (hc : ∀ e ∈ E, {t | Bel (theory E) e.1 t}.Finite) (t : Tm S) :
    {u | Bel (theory E) t u}.Finite := by
  let X := subs t ∪ ⋃ e ∈ E, subs e.1 ∪ subs e.2
  have hX : X.Finite := (finite_subs _).union
    (he.biUnion fun _ _ => (finite_subs _).union (finite_subs _))
  have h : parse (theory E) hX ∈ theory E := by
    intro e he'
    have hx : subs e.1 ∪ subs e.2 ⊆ X := fun _ hm =>
      Or.inr (Set.mem_biUnion he' hm)
    exact read_eq hX (Set.Subset.trans Set.subset_union_left hx)
      (Set.Subset.trans Set.subset_union_right hx) (hg _ he').1 (hg _ he').2 (hc _ he')
      (fun _ hA => hA e he')
  have ht : subs t ⊆ X := Set.subset_union_left
  refine (read_finite (theory E) hX t (ht (has_subs _))).subset ?_
  intro u hu
  have hy : readTerm (theory E) hX t = readTerm (theory E) hX u := hu _ h (input X)
  change _ ∈ readTerm (theory E) hX u
  rw [← hy]
  exact read_self _ _ _ ht
end SmallClasses
end OMA.S_mo_475437

/-! ## Saturate the basis under equivalence, then take all subterms -/

namespace OMA.S_mo_475437
namespace Build
open Set FirstOrder.Language.Term
variable {S : Sig} {V : Set (Alg S)} {t u v : Tm S}

private abbrev probe (S : Sig) : Alg S where
  D := Bool
  fin := inferInstance
  ne := inferInstance
  op _ a := decide (∀ i, a i = true)

private lemma probe_true (v : ℕ → (probe S).D) {s : Tm S} (hs : Ground s) :
    val (probe S) v s = true := by
  induction s with
  | var n => simp [Ground, varFinset] at hs
  | func f s ih =>
    rw [val]
    exact decide_eq_true (fun i => ih i (ground_func_iff.mp hs i))

private lemma test_ground (s : Tm S) :
    val (probe S) (fun _ => false) s = true → Ground s := by
  induction s with
  | var n => simp [val]
  | func f s ih =>
    intro h
    rw [val] at h
    apply ground_func_iff.mpr
    have hp : ∀ i, val (probe S) (fun _ => false) (s i) = true := of_decide_eq_true h
    exact fun i => ih i (hp i)

private lemma ground_bel {E : Set (Law S)} (hg : ∀ e ∈ E, Ground e.1 ∧ Ground e.2)
    (ht : Ground t) (h : Bel (theory E) t u) : Ground u := by
  have hm : probe S ∈ theory E := fun e he w =>
    (probe_true w (hg e he).1).trans (probe_true w (hg e he).2).symm
  apply test_ground
  exact (h _ hm (fun _ => false)).symm.trans (probe_true _ ht)

private lemma childBel {n : ℕ} {f : S n} {s : Fin n → Tm S} {i : Fin n} (h : Bel V (s i) u) :
    Bel V (.func f s) (.func f (Function.update s i u)) := by
  apply SmallClasses.bcong
  intro j
  by_cases hij : j = i
  · subst j
    simpa using h
  · rw [Function.update_of_ne hij]; exact SmallClasses.brefl _ _

private def tree : Tm S → Set (Tm S)
  | .var i => {.var i}
  | .func f s => insert (.func f s) (⋃ i, tree (s i))

private lemma mem_tree (t : Tm S) : t ∈ tree t := by
  cases t <;> simp [tree]

private lemma tree_fin (t : Tm S) : (tree t).Finite := by
  induction t with
  | var => simp [tree]
  | func f s ih => rw [tree]; exact (finite_iUnion ih).insert _

private lemma tree_ground (ht : Ground t) (hm : u ∈ tree t) : Ground u := by
  induction t with
  | var => simp [Ground, varFinset] at ht
  | func f s ih =>
    rw [tree] at hm
    rcases hm with rfl | hu
    · exact ht
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact ih i (ground_func_iff.mp ht i) hi

private lemma tree_sub (hm : u ∈ tree t) : tree u ⊆ tree t := by
  induction t with
  | var i =>
    rw [tree, mem_singleton_iff] at hm
    exact hm ▸ Subset.rfl
  | func f s ih =>
    rw [tree] at hm ⊢
    rcases hm with rfl | hu
    · rw [tree]
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact fun a ha => Or.inr (mem_iUnion.mpr ⟨i, ih i hi ha⟩)

/-- Replace one occurrence and propagate the equivalence up the path. -/
private lemma replacement (hm : u ∈ tree t) (h : Bel V u v) :
    ∃ t', Bel V t t' ∧ v ∈ tree t' := by
  induction t with
  | var i =>
    rw [tree, mem_singleton_iff] at hm
    subst u
    exact ⟨_, h, mem_tree _⟩
  | func f s ih =>
    rw [tree] at hm
    rcases hm with rfl | hu
    · exact ⟨_, h, mem_tree _⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      obtain ⟨q, hq, hv⟩ := ih i hi
      refine ⟨_, childBel (f:=f) hq, ?_⟩
      rw [tree]
      exact Or.inr (mem_iUnion.mpr ⟨i, by simpa using hv⟩)

private def ht : Tm S → ℕ
  | .var _ => 0
  | .func _ s => Finset.univ.sup (fun i => ht (s i)) + 1

private lemma depth_lt {n : ℕ} {f : S n} {s : Fin n → Tm S} (i : Fin n) :
    ht (s i) < ht (.func f s) := by
  rw [ht]
  exact Nat.lt_succ_of_le (Finset.le_sup (f:=fun i => ht (s i)) (Finset.mem_univ i))

private lemma rank_exists (V : Set (Alg S)) (hc : ∀ t : Tm S, {u | Bel V t u}.Finite) :
    ∃ rank : Tm S → ℕ, (∀ t u, Bel V t u → rank t = rank u) ∧
      ∀ {n : ℕ} {f : S n} {s : Fin n → Tm S}, ∀ i, rank (s i) < rank (.func f s) := by
  have ex (t : Tm S) : ∃ u, Bel V t u ∧ ∀ v, Bel V t v → ht v ≤ ht u :=
    Set.exists_max_image _ ht (hc t) ⟨t, SmallClasses.brefl _ _⟩
  choose w hw hmax using ex
  refine ⟨fun t => ht (w t), fun t u h => le_antisymm ?_ ?_, ?_⟩
  · exact hmax u (w t) (SmallClasses.btrans (SmallClasses.bsymm h) (hw t))
  · exact hmax t (w u) (SmallClasses.btrans h (hw u))
  · intro n f s i
    have hl := depth_lt (f:=f) (s:=Function.update s i (w (s i))) i
    rw [Function.update_self] at hl
    exact hl.trans_le (hmax _ _ (childBel (hw (s i))))

end Build

open Build Set FirstOrder.Language.Term

/-- Take every equivalent form of the left sides, then all their subterms.
Replacing a subterm preserves membership. The maximum heights in equivalence
classes give a rank strictly increasing from a child to its parent. -/
lemma make_diagram {S : Sig} (E : Set (Law S)) (hE : E.Finite)
    (hg : ∀ e ∈ E, Ground e.1 ∧ Ground e.2)
    (hc : ∀ t : Tm S, {u | Bel (theory E) t u}.Finite) :
    ∃ D : Diagram S, theory D.R = theory E := by
  let V := theory E
  let Y := ⋃ e ∈ E, {u | Bel V e.1 u}
  let X := ⋃ y ∈ Y, tree y
  let R := {e : Law S | e.1 ∈ X ∧ e.2 ∈ X ∧ Bel V e.1 e.2}
  have hY : Y.Finite := hE.biUnion (fun e _ => hc e.1)
  have hX : X.Finite := hY.biUnion (fun y _ => tree_fin y)
  have groundX : ∀ x ∈ X, Ground x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    obtain ⟨e, he, hey⟩ := mem_iUnion₂.mp hy
    exact tree_ground (ground_bel hg (hg e he).1 hey) hxy
  have includeY : Y ⊆ X := fun y hy => mem_iUnion₂.mpr ⟨y, hy, mem_tree y⟩
  have stable : ∀ {x y : Tm S}, x ∈ X → Bel V x y → y ∈ X := by
    intro x y hx hb
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    obtain ⟨u, hu, hyu⟩ := replacement hxt hb
    obtain ⟨e, he, het⟩ := mem_iUnion₂.mp ht
    exact mem_iUnion₂.mpr ⟨u, mem_iUnion₂.mpr ⟨e, he, SmallClasses.btrans het hu⟩, hyu⟩
  have hR : Compatible X R := by
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · exact fun hx => ⟨hx, hx, SmallClasses.brefl _ _⟩
    · exact fun h => ⟨h.2.1, h.1, SmallClasses.bsymm h.2.2⟩
    · exact fun h g => ⟨h.1, g.2.1, SmallClasses.btrans h.2.2 g.2.2⟩
    · exact fun h g he => ⟨h, g, SmallClasses.bcong (fun i => (he i).2.2)⟩
  have hsub : ∀ {n : ℕ} {f : S n} {s : Fin n → Tm S}, func f s ∈ X → ∀ i, s i ∈ X := by
    intro n f s hs i
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.mp hs
    refine mem_iUnion₂.mpr ⟨t, ht, tree_sub hst ?_⟩
    rw [tree]
    exact Or.inr (mem_iUnion.mpr ⟨i, mem_tree _⟩)
  obtain ⟨rank, level, lt⟩ := rank_exists V hc
  let D : Diagram S :=
    { X := X
      R := R
      rank := rank
      fin := hX
      ground := groundX
      ok := hR
      sub := hsub
      closed := fun h he => stable h (SmallClasses.bcong (fun i => (he i).2.2))
      level := fun h => level _ _ h.2.2
      lt := fun _ i => lt i }
  have hER : E ⊆ R := by
    intro e he
    have h₁ : e.1 ∈ X := includeY (mem_iUnion₂.mpr ⟨e, he, SmallClasses.brefl _ _⟩)
    have h₂ : Bel V e.1 e.2 := fun A hA => hA e he
    exact ⟨h₁, stable h₁ h₂, h₂⟩
  refine ⟨D, Set.Subset.antisymm ?_ ?_⟩
  · exact fun A hA e he => hA e (hER he)
  · exact fun A hA e he => he.2.2 A hA

end OMA.S_mo_475437

/-! ## A pair of finite algebras detecting a missing relation -/

namespace OMA.S_mo_475437

open FirstOrder.Language.Term

namespace Detector

variable {S : Sig}

structure Refinement (D : Diagram S) where
  M : Set (Law S)
  sub : M ⊆ D.R
  ok : Compatible D.X M
  freeze : ∀ {n} {f : S n} {s t : Fin n → Tm S}, func f s ∈ D.X →
    (∀ i, (s i, t i) ∈ D.R) → (func f s, func f t) ∈ M

variable {D : Diagram S}

/-- Split only at the lowest rank where the proposed relation misses a pair.
Thus all argument tuples with equivalent entries give M-equivalent results. -/
lemma find_refinement (P : Set (Law S)) (hp : P ⊆ D.R) (h : ¬ Generates D P) :
    ∃ M : Refinement D, P ⊆ M.M ∧ ¬ D.R ⊆ M.M := by
  unfold Generates at h
  push Not at h
  obtain ⟨Q, _hQ, q, pq, hn⟩ := h
  have ex : ∃ n, ∃ x y, (x,y) ∈ D.R ∧ D.rank x = n ∧ (x,y) ∉ Q := by
    by_contra h
    apply hn
    rintro ⟨x,y⟩ he
    exact by_contradiction fun hx => h ⟨_, x, y, he, rfl, hx⟩
  classical
  let k := Nat.find ex
  let M : Set (Law S) := {e ∈ D.R | D.rank e.1 = k → e ∈ Q}
  have hm : M ⊆ D.R := fun _ he => he.1
  have broad : ∀ {n} {f : S n} {s t : Fin n → Tm S}, func f s ∈ D.X →
      (∀ i, (s i, t i) ∈ D.R) → (func f s, func f t) ∈ M := by
    intro n f s t hs hst
    have ht := D.closed hs hst
    refine ⟨D.ok.cong hs ht hst, ?_⟩
    intro hk
    apply q.cong hs ht
    intro i
    by_contra hi
    have lt := D.lt hs i
    rw [show D.rank (func f s) = k from hk] at lt
    exact Nat.find_min ex lt ⟨s i, t i, hst i, rfl, hi⟩
  have hM : Compatible D.X M := {
    inside h := D.ok.inside h.1
    refl h := ⟨D.ok.refl h, fun _ => q.refl h⟩
    symm h := ⟨D.ok.symm h.1, fun he => q.symm (h.2 ((D.level h.1).trans he))⟩
    trans h j := ⟨D.ok.trans h.1 j.1, fun he =>
      q.trans (h.2 he) (j.2 ((D.level h.1).symm.trans he))⟩
    cong hs _ hst := broad hs fun i => (hst i).1 }
  refine ⟨⟨M, hm, hM, broad⟩, (fun _ he => ⟨hp he, fun _ => pq he⟩), ?_⟩
  obtain ⟨x, y, he, hk, hx⟩ := Nat.find_spec ex
  exact fun h => hx ((h he).2 hk)

variable (M : Refinement D)

def label (D : Diagram S) (P : Set (Law S)) (x : Tm S) : Set D.X := {z | (z.val, x) ∈ P}

def pool (D : Diagram S) (a : Set D.X) : Set (Tm S) := {x | ∃ z ∈ a, (z.val, x) ∈ D.R}

def paint (D : Diagram S) (a : Set D.X) : Set D.X := {z | z.val ∈ pool D a}

lemma le_paint (a : Set D.X) : a ⊆ paint D a :=
  fun z hz => ⟨z, hz, D.ok.refl z.property⟩

lemma pool_paint (a : Set D.X) : pool D (paint D a) = pool D a := by
  ext x
  constructor
  · rintro ⟨z, ⟨w, hw, hwz⟩, hzx⟩
    exact ⟨w, hw, D.ok.trans hwz hzx⟩
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, le_paint a hz, hzx⟩

lemma pool_label {x y : Tm S} (hx : x ∈ D.X) :
    y ∈ pool D (label D M.M x) ↔ (x,y) ∈ D.R := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact D.ok.trans (D.ok.symm (M.sub hz)) hzy
  · intro h
    exact ⟨⟨x,hx⟩, M.ok.refl hx, h⟩

lemma paint_label {x : Tm S} (hx : x ∈ D.X) :
    paint D (label D M.M x) = label D D.R x := by
  ext z
  exact (pool_label M hx).trans ⟨D.ok.symm, D.ok.symm⟩

/-- This operation tests the child states only up to R and outputs a finer
M-class. All nonempty states reached by ground terms come from the diagram. -/
def machine {n} (f : S n) (a : Fin n → Set D.X) : Set D.X :=
  {x | ∃ s : Fin n → Tm S, (∀ i, s i ∈ pool D (a i)) ∧ (x.val, func f s) ∈ M.M}

def A : Alg S where
  D := Set D.X
  fin := by
    let _ : Finite D.X := D.fin
    infer_instance
  ne := ⟨∅⟩
  op := machine M

def run (v : ℕ → Set D.X) (t : Tm S) : Set D.X := val (A M) v t

lemma run_func {n} {f : S n} {s : Fin n → Tm S} (v : ℕ → Set D.X) :
    run M v (.func f s) = machine M f (fun i => run M v (s i)) := by
  unfold run
  simp only [val]
  rfl

lemma run_label (v : ℕ → Set D.X) (t : Tm S) (ht : t ∈ D.X) :
    run M v t = label D M.M t := by
  induction t with
  | var i => exact (not_ground_var i (D.ground _ ht)).elim
  | func f s ih =>
    rw [run_func]
    ext z
    constructor
    · rintro ⟨u, hu, hzu⟩
      have hsu : ∀ i, (s i, u i) ∈ D.R := by
        intro i
        apply (pool_label M (D.sub ht i)).mp
        rw [← ih i (D.sub ht i)]
        exact hu i
      exact M.ok.trans hzu (M.ok.symm (M.freeze ht hsu))
    · intro hz
      refine ⟨s, ?_, hz⟩
      intro i
      change s i ∈ pool D (run M v (s i))
      rw [ih i (D.sub ht i)]
      exact (pool_label M (D.sub ht i)).mpr (D.ok.refl (D.sub ht i))

lemma inside (v : ℕ → Set D.X) (t : Tm S) (hg : Ground t)
    (h : (run M v t).Nonempty) : t ∈ D.X := by
  induction t with
  | var i => exact (not_ground_var i hg).elim
  | func f s ih =>
    rw [run_func] at h
    obtain ⟨z, u, hu, hzu⟩ := h
    apply D.closed (M.ok.inside hzu).2
    intro i
    have ht := ih i (ground_func_iff.mp hg i) (by
      obtain ⟨w, hw, _⟩ := hu i
      exact ⟨w,hw⟩)
    apply D.ok.symm
    apply (pool_label M ht).mp
    rw [← run_label M v _ ht]
    exact hu i

lemma proper_iff {x y : Tm S} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Holds (A M) (x,y) ↔ (x,y) ∈ M.M := by
  constructor
  · intro h
    let v : ℕ → Set D.X := fun _ => ∅
    have hl : run M v x = run M v y := h v
    rw [run_label M v x hx, run_label M v y hy] at hl
    have hmem : (⟨x,hx⟩ : D.X) ∈ label D M.M y := hl ▸
      (show (⟨x,hx⟩ : D.X) ∈ label D M.M x from M.ok.refl hx)
    exact hmem
  · intro h v
    change run M v x = run M v y
    rw [run_label M v x hx, run_label M v y hy]
    ext z
    exact ⟨fun hm => M.ok.trans hm h, fun hm => M.ok.trans hm (M.ok.symm h)⟩

noncomputable section
open scoped Classical

/-- In the second algebra, collapse M-classes to R-classes on unmarked inputs.
Marking every variable distinguishes terms containing a variable, and keeps
the uncollapsed output available for such terms. -/
def color (D : Diagram S) (g : Prop) (a : Set D.X) : Set D.X × Bool :=
  if g then (paint D a, false) else (a, true)

def B : Alg S where
  D := Set D.X × Bool
  fin := by
    let _ : Finite D.X := D.fin
    infer_instance
  ne := ⟨∅, false⟩
  op f s := color D (∀ i, (s i).2 = false) (machine M f fun i => (s i).1)

def colored (v : ℕ → Set D.X) (t : Tm S) : Set D.X × Bool :=
  val (B M) (fun i => (v i, true)) t

lemma color_pool {g} {a : Set D.X} : pool D (color D g a).1 = pool D a := by
  by_cases h : g <;> simp [color, h, pool_paint]

lemma color_flag {g} {a : Set D.X} : (color D g a).2 = false ↔ g := by
  by_cases h : g <;> simp [color, h]

lemma colored_run (v : ℕ → Set D.X) (t : Tm S) :
    colored M v t = color D (Ground t) (run M v t) := by
  induction t with
  | var i =>
    rw [color, if_neg (not_ground_var i)]
    rfl
  | func f s ih =>
    have hc : colored M v (.func f s) =
        color D (∀ i, (colored M v (s i)).2 = false)
          (machine M f fun i => (colored M v (s i)).1) := by
      unfold colored
      simp only [val]
      rfl
    have he : (∀ i, (colored M v (s i)).2 = false) ↔ Ground (.func f s) := by
      simp only [ih, color_flag, ground_func_iff]
    rw [hc, he, run_func]
    apply congrArg (color D _)
    ext x
    simp only [machine, Set.mem_ofPred_eq, ih, color_pool]

lemma good : B M ∈ theory D.R := by
  rintro ⟨x, y⟩ h v
  obtain ⟨hx, hy⟩ := D.ok.inside h
  have gx := D.ground _ hx
  have gy := D.ground _ hy
  let u : ℕ → Set D.X := fun _ => ∅
  change val (B M) v x = val (B M) v y
  rw [eval_const _ v (fun i => (u i,true)) _ gx, eval_const _ v (fun i => (u i,true)) _ gy]
  change colored M u x = colored M u y
  rw [colored_run, colored_run, color, if_pos gx, color, if_pos gy, run_label M u x hx,
    run_label M u y hy, paint_label M hx, paint_label M hy]
  apply congrArg (fun a : Set D.X => (a, false))
  ext z
  exact ⟨fun hz => D.ok.trans hz h, fun hz => D.ok.trans hz (D.ok.symm h)⟩

lemma paint_nonempty {a b : Set D.X} (h : paint D a = paint D b) (ne : a ≠ b) :
    a.Nonempty := by
  by_contra hn
  apply ne
  ext z
  constructor
  · exact fun hz => (hn ⟨z, hz⟩).elim
  · intro hz
    have hw := le_paint b hz
    rw [← h] at hw
    obtain ⟨w, hw', _⟩ := hw
    exact (hn ⟨w, hw'⟩).elim

lemma detect (e : Law S) (hb : Holds (B M) e) (ha : ¬ Holds (A M) e) : e ∈ D.R := by
  obtain ⟨x,y⟩ := e
  unfold Holds at ha
  push Not at ha
  obtain ⟨v, hv⟩ := ha
  change ℕ → Set D.X at v
  change run M v x ≠ run M v y at hv
  have he : colored M v x = colored M v y := hb (fun i => (v i, true))
  rw [colored_run, colored_run] at he
  have hg : Ground x ↔ Ground y := by
    rw [← color_flag (g := Ground x) (a := run M v x), he, color_flag]
  by_cases gx : Ground x
  · have gy := hg.mp gx
    rw [color, if_pos gx, color, if_pos gy] at he
    have hp := congrArg Prod.fst he
    change paint D (run M v x) = paint D (run M v y) at hp
    have hx := inside M v x gx (paint_nonempty hp hv)
    have hy := inside M v y gy (paint_nonempty hp.symm (Ne.symm hv))
    rw [run_label M v x hx, run_label M v y hy, paint_label M hx, paint_label M hy] at hp
    have hmem : (⟨x,hx⟩ : D.X) ∈ label D D.R y := hp ▸
      (show (⟨x,hx⟩ : D.X) ∈ label D D.R x from D.ok.refl hx)
    exact hmem
  · rw [color, if_neg gx, color, if_neg (mt hg.mpr gx)] at he
    exact (hv (congrArg Prod.fst he)).elim

end

end Detector

open Detector in
lemma separate {S : Sig} (D : Diagram S) (P : Set (Law S)) (hp : P ⊆ D.R)
    (h : ¬ Generates D P) :
    ∃ A B : Alg S, A ∈ theory P ∧ A ∉ theory D.R ∧ B ∈ theory D.R ∧
      ∀ e, Holds B e → ¬ Holds A e → e ∈ D.R := by
  obtain ⟨M, hm, hn⟩ := find_refinement P hp h
  refine ⟨A M, B M, ?_, ?_, good M, detect M⟩
  · rintro ⟨x,y⟩ he
    obtain ⟨hx, hy⟩ := D.ok.inside (hp he)
    exact (proper_iff M hx hy).mpr (hm he)
  · intro hr
    apply hn
    rintro ⟨x,y⟩ he
    obtain ⟨hx, hy⟩ := D.ok.inside he
    exact (proper_iff M hx hy).mp (hr _ he)

end OMA.S_mo_475437

/-! ## Witnesses for zero, countably infinite and continuum -/

noncomputable section
namespace OMA.S_mo_475437
open Cardinal Set
variable {S : Sig}

namespace Witness

/-- A universal countermodel detects failure on the entire complement of V. -/
def Detects (V : Set (Alg S)) (A : Alg S) : Prop :=
  A ∉ V ∧ ∀ B ∉ V, ∀ e, Holds B e → Holds A e

/-- A minimal description must exclude the detector using its first part.
Otherwise split the infinitely many second-part failures in two. Either
half still rules out all nonmembers, contradicting minimality. -/
lemma detected_law {V : Set (Alg S)} {A : Alg S} (h : Detects V A)
    {d : Desc S} (hd : IsMin V d) :
    ∃ e ∈ d.1, ¬ Holds A e := by
  by_contra! he
  let M := {e ∈ d.2 | ¬ Holds A e}
  have hi : M.Infinite := by
    intro hm
    exact h.1 (hd.1 ▸ (show A ∈ models d from ⟨he, hm⟩))
  obtain ⟨t, u, htu, hdis, hcard⟩ := hi.exists_union_disjoint_cardinal_eq_of_infinite
  have ht : t.Infinite := by
    intro htf
    have hu : u.Finite := lt_aleph0_iff_set_finite.mp
      (hcard ▸ lt_aleph0_iff_set_finite.mpr htf)
    exact hi (htu ▸ htf.union hu)
  have hu : u.Infinite := by
    intro huf
    exact ht (lt_aleph0_iff_set_finite.mp (hcard.symm ▸ lt_aleph0_iff_set_finite.mpr huf))
  have hsub : t ⊆ M := htu ▸ subset_union_left
  have husub : u ⊆ M := htu ▸ subset_union_right
  have ht2 : t ⊆ d.2 := fun e he => (hsub he).1
  have hm : models (d.1, t) = V := by
    ext B
    constructor
    · rintro ⟨_, hf⟩
      by_contra hb
      exact ht (hf.subset fun e he => ⟨he, fun hh => (hsub he).2 (h.2 B hb e hh)⟩)
    · intro hv
      have hB : B ∈ models d := hd.1.symm ▸ hv
      exact ⟨hB.1, hB.2.subset (fun e he => ⟨ht2 he.1, he.2⟩)⟩
  exact hu ((hd.2 (d.1, t) (Subset.refl _) ht2 hm).2.subset
    fun e he => ⟨(husub he).1, (disjoint_left.mp hdis.symm) he⟩)

lemma single_bad {V : Set (Alg S)} {A : Alg S} (h : Detects V A)
    {e : Law S} (he : ¬ Holds A e) (hv : ∀ B ∈ V, Holds B e) :
    IsMin V ({e}, ∅) := by
  have hm : models ({e}, ∅) = V := by
    ext B
    constructor
    · intro hb
      by_contra hB
      exact he (h.2 B hB e (hb.1 e (mem_singleton _)))
    · intro hb
      exact ⟨fun b he' => (mem_singleton_iff.mp he').symm ▸ hv B hb, by simp⟩
  refine ⟨hm, fun p hp hp' hpm => ⟨Subset.antisymm hp ?_, by simp⟩⟩
  apply singleton_subset_iff.mpr
  by_contra hn
  apply h.1
  rw [← hpm]
  refine ⟨fun b hb => ?_, finite_empty.subset fun b hb => hp' hb.1⟩
  exact (hn (mem_singleton_iff.mp (hp hb) ▸ hb)).elim

lemma min_finite {V : Set (Alg S)} {A : Alg S} (h : Detects V A)
    {d : Desc S} (hd : IsMin V d) : d.1.Finite ∧ d.2.Finite := by
  obtain ⟨e, he, hn⟩ := detected_law h hd
  have h' := single_bad h hn fun B hb => (show B ∈ models d from hd.1.symm ▸ hb).1 e he
  obtain ⟨h1,h2⟩ := hd.2 ({e}, ∅) (singleton_subset_iff.mpr he) (empty_subset _) h'.1
  exact ⟨h1 ▸ finite_singleton e, by simpa using h2⟩

/-- Only the nullary operations are used. Each equation identifies one
new constant with the distinguished one, independently of the rest. -/
private def constSig : Sig := fun _ => ℕ

private def ce (n : ℕ) : Law constSig :=
  (.func (l:=0) (n+1) Fin.elim0, .func (l:=0) (0:ℕ) Fin.elim0)

private def testC (n : ℕ) : Alg constSig where
  D := Bool
  fin := inferInstance
  ne := inferInstance
  op g _ := let i : ℕ := g; decide (i = n+1)

private lemma test_co (i j : ℕ) :
    Holds (testC i) (ce j) ↔ j ≠ i := by
  change (∀ _ : ℕ → Bool, decide (j+1 = i+1) = decide (0 = i+1)) ↔ j ≠ i
  simp

lemma continuum : Achievable 𝔠 := by
  let d : Desc constSig := (range ce, ∅)
  let : Countable (Σ n, constSig n) := by unfold constSig; infer_instance
  have hm : IsMin (models d) d := by
    refine ⟨rfl, fun q hq hq2 he => ⟨Subset.antisymm hq ?_, by simp [d]⟩⟩
    rintro e ⟨i, rfl⟩
    by_contra hn
    have hb : testC i ∈ models q := by
      refine ⟨fun b hb => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := hq hb
        exact (test_co i j).mpr (fun h => hn (h ▸ hb))
      · exact finite_empty.subset (fun b hb => hq2 hb.1)
    rw [he] at hb
    exact ((test_co i i).mp (hb.1 (ce i) (mem_range_self _))) rfl
  refine ⟨constSig, inferInstance, models d, pseudo_models d,
    le_antisymm (tally_upper _) (infinite_tally _ d hm (.inl ?_))⟩
  apply infinite_range_of_injective
  intro i j h
  by_contra hn
  have ht := (test_co j i).mpr hn
  rw [h] at ht
  exact ((test_co j j).mp ht) rfl

/-- In the empty language, any equation between distinct variables
axiomatizes the singleton class. -/
private def bare : Sig := fun _ => Empty

private def pairOnly : Alg bare where
  D := Bool
  fin := inferInstance
  ne := inferInstance
  op g := nomatch g

private def ones : Set (Alg bare) := {A | ∀ a b : A.D, a = b}

private def ve (n : ℕ) : Law bare := (.var (n+1), .var 0)

private lemma bare_var (t : Tm bare) : ∃ n : ℕ, t = .var n := by
  cases t with
  | var n => exact ⟨n, rfl⟩
  | func g _ => exact nomatch g

private lemma detect_bare : Detects ones pairOnly := by
  refine ⟨fun h => Bool.false_ne_true (h false true), fun B hb e he => ?_⟩
  obtain ⟨i, hi⟩ := bare_var e.1
  obtain ⟨j, hj⟩ := bare_var e.2
  have hij : i = j := by
    by_contra hn
    apply hb
    intro a b
    have hv := he (fun k => if k = i then a else b)
    rw [hi, hj] at hv
    simpa [val, Ne.symm hn] using hv
  intro v
  rw [hi, hj, hij]

private lemma ve_min (n : ℕ) : IsMin ones ({ve n}, ∅) := by
  refine single_bad detect_bare ?_ (fun B hb v => hb _ _)
  intro he
  have hv := he (fun k => decide (k = 0))
  simp [ve, val] at hv

lemma aleph : Achievable ℵ₀ := by
  let : Countable (Σ n, bare n) := by unfold bare; infer_instance
  have hp : IsPseudo ones := (ve_min 0).1 ▸ pseudo_models _
  refine ⟨bare, inferInstance, ones, hp, le_antisymm
    (tally_countable _ (fun _ => min_finite detect_bare)) ?_⟩
  let g : ℕ → classes ones := fun n => ⟨classOf ({ve n}, ∅), _, ve_min n, rfl⟩
  rw [← mk_nat]
  refine mk_le_of_injective (f:=g) ?_
  intro i j hij
  have he : classOf ({ve i}, ∅) = classOf ({ve j}, ∅) := congrArg Subtype.val hij
  have h : (({ve i}, ∅) : Desc bare) ∈ classOf ({ve j}, ∅) := by
    rw [← he]
    simp [classOf]
  have h' : ({ve j} : Set (Law bare)) = {ve i} := h.1
  simpa [ve] using h'.symm

private def unary : Sig := fun n => PLift (n = 1)
private def letter : unary 1 := ⟨rfl⟩
private def step (A : Alg unary) (a : A.D) : A.D := A.op letter (fun _ => a)

/-- The finite unary algebras in which some iterate is a constant map. -/
private def eventual : Set (Alg unary) :=
  {A | ∃ n : ℕ, ∀ a b, (step A)^[n] a = (step A)^[n] b}

private abbrev makeU (α : Type) [Finite α] [Nonempty α] (f : α → α) : Alg unary where
  D := α
  fin := inferInstance
  ne := inferInstance
  op g a := f (a ⟨0, by rw [(g : unary _).down]; decide⟩)

private abbrev idU := makeU Bool id

private def index : Tm unary → ℕ
  | .var i => i
  | .func g t => index (t ⟨0, by rw [(g : unary _).down]; decide⟩)

private def depth : Tm unary → ℕ
  | .var _ => 0
  | .func g t => depth (t ⟨0, by rw [(g : unary _).down]; decide⟩) + 1

private lemma val_iter (A : Alg unary) (v : ℕ → A.D) (t : Tm unary) :
    val A v t = (step A)^[depth t] (v (index t)) := by
  induction t with
  | var => rfl
  | @func n g t ih =>
    obtain ⟨rfl⟩ := (g : unary n)
    change A.op letter (fun i => val A v (t i)) = (step A)^[depth (t 0)+1] (v (index (t 0)))
    rw [Function.iterate_succ_apply', ← ih]
    refine congrArg (A.op letter) ?_
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

private lemma val_make {α : Type} [Finite α] [Nonempty α] (f : α → α)
    (v : ℕ → α) (t : Tm unary) : val (makeU α f) v t = f^[depth t] (v (index t)) := by
  exact val_iter (makeU α f) v t

/-- The identity on two points detects failure. A law rejected there must
involve different variables, so it forces some iterate to be constant. -/
private lemma detect_unary : Detects eventual idU := by
  constructor
  · rintro ⟨n, h⟩
    have he : id^[n] false = id^[n] true := h false true
    simp at he
  · intro A ha e he
    have hi : index e.1 = index e.2 := by
      by_contra hi
      apply ha
      refine ⟨depth e.1, fun a b => ?_⟩
      let z := A.ne.some
      have hh (x : A.D) : (step A)^[depth e.1] x = (step A)^[depth e.2] z := by
        have hv := he (fun i => if i = index e.1 then x else z)
        simpa [val_iter, Ne.symm hi] using hv
      exact (hh a).trans (hh b).symm
    intro v
    simp [val_make, hi]

/-- Arbitrarily long countdowns in the class separate any two variables
at the prescribed term depths. -/
private def tick (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  ⟨i.val - 1, by omega⟩

private lemma tick_iter (n k : ℕ) (i : Fin (n+2)) :
    ((tick n)^[k] i).val = i.val - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((tick n)^[k] i).val - 1 = _
    rw [ih]
    omega

private lemma tick_eventual (n : ℕ) :
    makeU (Fin (n+2)) (tick n) ∈ eventual := by
  refine ⟨n + 2, ?_⟩
  change ∀ a b, (tick n)^[n+2] a = (tick n)^[n+2] b
  intro a b
  apply Fin.ext
  rw [tick_iter, tick_iter]
  omega

private lemma identity_law (e : Law unary)
    (he : ∀ A ∈ eventual, Holds A e) : Holds idU e := by
  have hi : index e.1 = index e.2 := by
    by_contra hi
    let n := depth e.1
    let a : Fin (n+2) := ⟨n+1, by omega⟩
    let b : Fin (n+2) := ⟨0, by omega⟩
    have he' := he _ (tick_eventual n) (fun i => if i = index e.1 then a else b)
    rw [val_make, val_make, if_pos rfl, if_neg (Ne.symm hi)] at he'
    have hh := congrArg Fin.val he'
    rw [tick_iter, tick_iter] at hh
    dsimp [a,b,n] at hh
    omega
  intro v
  simp [val_make, hi]

private lemma hom_iter {A B : Alg unary} (f : A.D → B.D) (hf : Hom A B f)
    (n : ℕ) (a : A.D) : f ((step A)^[n] a) = (step B)^[n] (f a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact hf 1 letter (fun _ => _)

private lemma product_iter (A B : Alg unary) (n : ℕ) (a : A.D × B.D) :
    (step (product A B))^[n] a = ((step A)^[n] a.1, (step B)^[n] a.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (step A), Function.iterate_succ_apply' (step B)]
    exact (Function.iterate_succ_apply' (step (product A B)) n a).trans
      (congrArg (step (product A B)) ih)

private lemma pseudo_eventual : IsPseudo eventual := by
  refine ⟨⟨_, tick_eventual 0⟩, ?_, ?_, ?_⟩
  · rintro A B f hf hinj ⟨n, hn⟩
    refine ⟨n, fun a b => hinj ?_⟩
    rw [hom_iter f hf, hom_iter f hf, hn]
  · rintro A B f hf hsur ⟨n, hn⟩
    refine ⟨n, fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := hsur a
    obtain ⟨y, rfl⟩ := hsur b
    rw [← hom_iter f hf, ← hom_iter f hf, hn]
  · rintro A B ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m+n, ?_⟩
    change ∀ a b : A.D × B.D, (step (product A B))^[m+n] a = (step (product A B))^[m+n] b
    intro a b
    rw [product_iter, product_iter]
    congr 1
    · rw [Function.iterate_add_apply, Function.iterate_add_apply, hm]
    · rw [add_comm, Function.iterate_add_apply, Function.iterate_add_apply, hn]

lemma none_minimal : Achievable 0 := by
  let : ∀ n, Countable (unary n) := fun n => by unfold unary; infer_instance
  refine ⟨unary, inferInstance, eventual, pseudo_eventual, ?_⟩
  have hi : IsEmpty (classes eventual) := by
    constructor
    rintro ⟨c, d, hd, _⟩
    obtain ⟨e, he, hn⟩ := detected_law detect_unary hd
    exact hn (identity_law e (fun A hA => (show A ∈ models d from hd.1.symm ▸ hA).1 e he))
  exact mk_eq_zero _

end Witness

lemma zero_example : Achievable 0 := Witness.none_minimal
lemma aleph_example : Achievable ℵ₀ := Witness.aleph
lemma continuum_example : Achievable 𝔠 := Witness.continuum

end OMA.S_mo_475437
end

/-! ## The complete spectrum -/

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal

/-- The empty description of all finite algebras has no competing class. -/
theorem one_example : Achievable 1 := by
  let S : Sig := fun _ => Empty
  let : Countable (Σ n, S n) := by unfold S; infer_instance
  let d : Desc S := (∅,∅)
  have hd : IsMin (models d) d :=
    ⟨rfl, fun p hp _ _ => ⟨Subset.antisymm hp (empty_subset _), finite_empty.sdiff⟩⟩
  have h : classes (models d) = {classOf d} := by
    ext c
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := hp.2 d (empty_subset _) (empty_subset _) rfl
      exact mem_singleton_iff.mpr (fin_class (by simpa [d] using h2) finite_empty h1.symm)
    · rintro rfl
      exact ⟨_, hd, rfl⟩
  exact ⟨S, inferInstance, models d, pseudo_models _, by rw [tally, h, mk_singleton]⟩

theorem classification (κ : Cardinal) :
    Achievable κ ↔ κ = 0 ∨ κ = ℵ₀ ∨ κ = 𝔠 ∨ Tabulated κ := by
  constructor
  · rintro ⟨S,hS,V,_,rfl⟩
    rcases tally_trichotomy V with hf | ha | hc
    · by_cases hz : tally V = 0
      · exact .inl hz
      obtain ⟨E,hE,hg,hc,rfl⟩ := clean_basis V hf hz
      obtain ⟨D,hD⟩ := make_diagram E hE hg (SmallClasses.finite_classes E hE hg hc)
      refine .inr (.inr (.inr ⟨S,hS,D,?_⟩))
      rw [← hD, tally_eq_bases D (separate D)]
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl hc))
  · rintro (rfl | rfl | rfl | ⟨S,hS,D,rfl⟩)
    · exact zero_example
    · exact aleph_example
    · exact continuum_example
    · exact ⟨S,hS,theory D.R,pseudo_theory _,tally_eq_bases D (separate D)⟩

theorem not_three : ¬ Achievable 3 := by
  rintro ⟨S,_,V,_,he⟩
  exact no_three V he

theorem not_aleph_one (h : (ℵ₁ : Cardinal.{0}) ≠ 𝔠) : ¬ Achievable ℵ₁ := by
  rintro ⟨S,hS,V,_,he⟩
  have hl : ℵ₀ < ℵ₁ := aleph0_lt_aleph_one
  rcases tally_trichotomy V with hf | ha | hc
  · rw [he] at hf
    exact (not_lt.mpr hl.le) hf
  · exact hl.ne (ha.symm.trans he)
  · exact h (he.symm.trans hc)

end OMA.S_mo_475437

namespace OMA.S_mo_475437
open Cardinal Set
open scoped Cardinal

lemma table_bounds (κ : Cardinal) (h : Tabulated κ) : 0 < κ ∧ κ < ℵ₀ := by
  obtain ⟨S, _, D, rfl⟩ := h
  have hR : D.R.Finite := (D.fin.prod D.fin).subset (by
    rintro ⟨s,t⟩ h
    exact D.ok.inside h)
  constructor
  · let G := {P ∈ 𝒫 D.R | Generates D P}
    have hg : G.Finite := hR.powerset.subset fun _ h => h.1
    obtain ⟨P, hP, hm⟩ := hg.exists_minimal ⟨D.R, Subset.rfl, fun _ _ _ h => h⟩
    apply lt_of_le_of_ne zero_le
    apply Ne.symm
    apply Cardinal.mk_ne_zero_iff.mpr
    exact ⟨P, hP.1, hP.2, fun Q hQ hq =>
      Subset.antisymm hQ (hm ⟨hQ.trans hP.1, hq⟩ hQ)⟩
  · exact lt_aleph0_iff_set_finite.mpr (hR.powerset.subset fun _ h => h.1)

end OMA.S_mo_475437

open OMA.S_mo_475437 in
theorem OMA.solution : type_of% @OMA.S_mo_475437.main := by
  exact ⟨classification, table_bounds, not_three, not_aleph_one, one_example⟩
