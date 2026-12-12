import OMAStatements.S_mo_386403

/-!
A comparison between affine relations gives equal-sized blocks. On
the free sum use symmetric kernels on the labels. Irreducibility forces
each invariant kernel to act by a scalar on the scores. This identifies
the two unordered pair orbits by their indicator kernels. Conversely,
averaging the rank-one kernel of a vector in an invariant subspace
recovers all within-block coordinate differences.
-/

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι] {S : Scores ι} {G : Subgroup (Perm ι)} {m : ℕ}


/-- Transport scores and dependencies to reduce every test to the
coefficient of a single chosen vertex. -/
lemma relab (h : Invariant G S) {g : Perm ι} (hg : g ∈ G) {r} (hr : Relation S r) :
    Relation S (r ∘ g) := by
  refine ⟨(Equiv.sum_comp g r).trans hr.1,?_⟩
  intro x hx
  have e := Equiv.sum_comp g (fun i => r i * x (g.symm i))
  simpa using e.trans (hr.2 _ (h _ (G.inv_mem hg) x hx))

lemma star_test (h : Invariant G S) (ht : Trans G) (b : ι) :
    Simplicial S ↔ ∀ A, Face S A → b ∈ A →
      ∀ r, Relation S r → (∀ i ∉ A, r i = 0) → r b = 0 := by
  constructor
  · intro hs A hA _ r hr h0
    exact congrFun (hs A hA r hr h0) b
  intro hs A hA r hr h0
  ext i
  by_cases hi : i ∈ A
  · obtain ⟨g,hg,hi'⟩ := ht b i
    obtain ⟨_,hproper,x,hx,t,h1,h2⟩ := hA
    have hb : b ∈ g ⁻¹' A := by simpa [hi']
    have hf : Face S (g ⁻¹' A) := by
      refine ⟨⟨b,hb⟩,?_,_,h g hg x hx,t,fun j hj => h1 _ hj,fun j hj => h2 _ hj⟩
      intro e
      apply hproper
      ext j
      have hj : g.symm j ∈ g ⁻¹' A := e.symm ▸ Set.mem_univ _
      simpa using hj
    have hv := hs _ hf hb _ (relab h hg hr) (fun j hj => h0 _ hj)
    simpa [hi'] using hv
  · exact h0 _ hi

lemma relation_split (h : Invariant G S) (ht : Trans G) (h1 : OneRelation S) :
    Simplicial S ∧ ∃ b : ι → Bool, PreservesBlocks G b ∧
      (Finset.univ.filter fun i => b i = true).card =
        (Finset.univ.filter fun i => b i = false).card := by
  obtain ⟨r,hr,hn,hg⟩ := h1
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  change r p ≠ 0 at hp
  have sum_pos : 0 < ∑ i, (r i)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p,Finset.mem_univ _,sq_pos_of_ne_zero hp⟩
  have hs (i : ι) : r i = r p ∨ r i = -r p := by
    obtain ⟨g,hm,he⟩ := ht p i
    obtain ⟨t,ht⟩ := hg _ (relab h hm hr)
    have eq : ∑ j, (r j)^2 = t^2 * ∑ j, (r j)^2 := by
      rw [Finset.mul_sum,← Equiv.sum_comp g (fun j => (r j)^2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have ej : r (g j) = t * r j := congrFun ht j
      rw [ej,mul_pow]
    have ht' : t^2 = 1 := mul_right_cancel₀ sum_pos.ne' (eq.symm.trans (one_mul _).symm)
    have ep : r i = t*r p := he ▸ (show r (g p) = t*r p from congrFun ht p)
    rcases sq_eq_one_iff.mp ht' with h'|h' <;> simp [ep,h']
  have hz (i) : r i ≠ 0 := by
    rcases hs i with ei|ei <;> simp [ei,hp]
  constructor
  · intro A hA z hZ h0
    obtain ⟨t,rfl⟩ := hg z hZ
    obtain ⟨i,hi⟩ : ∃ i, i ∉ A := by
      by_contra! ha
      exact hA.2.1 (Set.eq_univ_of_forall ha)
    have e : t * r i = 0 := h0 _ hi
    rw [(mul_eq_zero.mp e).resolve_right (hz i), zero_smul]
  let b := fun i => decide (r i = r p)
  have eb : ∀ i j, b i = b j ↔ r i = r j := by
    intro i j
    have e (k) : r k = if b k then r p else -r p := by
      simp only [b,decide_eq_true_eq]
      split
      · assumption
      · exact (hs k).resolve_left (by assumption)
    constructor
    · intro hij
      rw [e i,e j,hij]
    · intro hij
      simp [b,hij]
  refine ⟨b,?_,?_⟩
  · intro g hm i j
    obtain ⟨t,et⟩ := hg _ (relab h hm hr)
    have e (k) : r (g k) = t*r k := congrFun et k
    have hn : t ≠ 0 := by
      intro h
      exact hz _ ((e p).trans (by rw [h, zero_mul]))
    rw [eb,eb,e,e,mul_right_inj' hn]
  · have hrep (i) : r i = (if b i = true then r p else 0) -
          (if b i = false then r p else 0) := by
      by_cases e : r i = r p
      · simp [b,e]
      · have hbi : b i = false := by simp [b,e]
        simp [hbi,(hs i).resolve_left e]
    have eq := hr.1
    rw [Finset.sum_congr rfl (fun i _ => hrep i),Finset.sum_sub_distrib,
      ←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,sub_eq_zero] at eq
    exact_mod_cast mul_right_cancel₀ hp eq

end
end OMA.S_mo_386403

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι] {S : Scores ι} {G : Subgroup (Perm ι)} {m : ℕ}


def spike (i : Label m) : Label m → ℝ := fun j => if j = i then 1 else 0

lemma spike_sub (b : Bool) (i j : Fin m) :
    spike (b,i) - spike (b,j) ∈ free m := by
  intro c
  by_cases h : c = b <;> simp [spike,h,Finset.sum_sub_distrib]

lemma free_centered (m : ℕ) : Centered (free m) := by
  intro x hx
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun b _ => hx b

lemma free_relation (hm : 3 ≤ m) : OneRelation (free m) := by
  let r : Label m → ℝ := fun i => if i.1 then 1 else -1
  let z : Fin m := ⟨0, by omega⟩
  refine ⟨r,⟨?_,?_⟩,?_,?_⟩
  · simp [Fintype.sum_prod_type,r]
  · intro x hx
    simp [Fintype.sum_prod_type,r,hx true,hx false]
  · intro e
    have h := congrFun e (true,z)
    simp [r] at h
  intro x hx
  have hconst (b : Bool) (i : Fin m) : x (b,i) = x (b,z) := by
    have eq := hx.2 _ (spike_sub b i z)
    simpa [spike,mul_sub,Finset.sum_sub_distrib,mul_ite,sub_eq_zero] using eq
  refine ⟨x (true,z),?_⟩
  have he : x (false,z) = -x (true,z) := by
    have h := hx.1
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
    have hfix (b : Bool) : ∑ i, x (b,i) = (m:ℝ) * x (b,z) := by
      rw [Finset.sum_congr rfl (fun i _ => hconst b i)]
      simp
    rw [hfix,hfix,←mul_add] at h
    have h' := (mul_eq_zero.mp h).resolve_left (by positivity)
    linarith
  ext ⟨b,i⟩
  rw [hconst b i]
  cases b <;> simp [r,he]

lemma free_face (hm : 3 ≤ m) (A : Set (Label m)) :
    Face (free m) A ↔ A.Nonempty ∧ ∀ b : Bool, ∃ i : Fin m, (b,i) ∉ A := by
  classical
  constructor
  · rintro ⟨hA,hn,x,hx,t,e,l⟩
    have ht : 0 < t := by
      obtain ⟨i,hi⟩ : ∃ i, i ∉ A := by
        by_contra! ha
        exact hn (Set.eq_univ_of_forall ha)
      have hp : ∑ j, x j < ∑ _ : Label m, t := by
        refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ i,l i hi⟩
        intro j _
        by_cases h : j ∈ A
        · exact (e j h).le
        · exact (l j h).le
      rw [free_centered m x hx] at hp
      by_contra! h
      exact hp.not_ge (Finset.sum_nonpos fun _ _ => h)
    refine ⟨hA,?_⟩
    intro b
    by_contra! h
    let i : Fin m := ⟨0,by omega⟩
    have hp : 0 < ∑ j, x (b,j) := by
      refine Finset.sum_pos' ?_ ⟨i,Finset.mem_univ _,?_⟩
      · intro j _
        rw [e _ (h j)]
        exact ht.le
      · rwa [e _ (h i)]
    exact hp.ne' (hx b)
  rintro ⟨hA,hn⟩
  let M (b : Bool) := Finset.univ.filter fun i : Fin m => (b,i) ∉ A
  have pos (b) : 0 < ((M b).card:ℝ) := by
    obtain ⟨i,hi⟩ := hn b
    exact_mod_cast Finset.card_pos.mpr (show (M b).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  let f (a : Label m) : ℝ := 1 - if a ∉ A then (m:ℝ) / (M a.1).card else 0
  refine ⟨hA,?_,f,?_,1,?_,?_⟩
  · obtain ⟨i,hi⟩ := hn true
    intro e
    exact hi (e.symm ▸ Set.mem_univ _)
  · intro b
    simp only [f,Finset.sum_sub_distrib, ← Finset.sum_filter,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change (m:ℝ) - (M b).card * ((m:ℝ)/(M b).card) = 0
    field_simp [(pos b).ne']
    ring
  · intro i hi
    simp [f,hi]
  · intro i hi
    simp only [f,hi,not_false_eq_true,↓reduceIte]
    exact sub_lt_self _ (div_pos (by positivity) (pos _))

lemma free_points (hm : 3 ≤ m) (a : Label m) : Face (free m) {a} := by
  rw [free_face hm]
  refine ⟨⟨a,rfl⟩,fun b => ?_⟩
  let i : Fin m := if a.2.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  refine ⟨i,?_⟩
  intro e
  have h : i.val = a.2.val := congrArg (fun q : Label m => q.2.val)
    (Set.mem_singleton_iff.mp e)
  unfold i at h
  split at h <;> simp at h <;> omega

lemma distinct_edges (hm : 3 ≤ m) : InequivalentEdges (free m) := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  let A : Set (Label m) := {(true,a),(false,a)}ᶜ
  have he : a ≠ b ∧ c ≠ a ∧ c ≠ b := by
    simp [Fin.ext_iff,a,b,c]
  have hf : Face (free m) A := by
    refine (free_face hm _).mpr ⟨⟨(true,c),?_⟩,fun t => ⟨a,?_⟩⟩
    · simp [A,he.2.1]
    · cases t <;> simp [A]
  refine ⟨(true,a),(true,b),(true,a),(false,a), by simp [he.1],by simp,
    (free_face hm _).mpr ⟨⟨(true,a),Or.inl rfl⟩,fun t => ⟨c,?_⟩⟩,
    (free_face hm _).mpr ⟨⟨(true,a),Or.inl rfl⟩,fun t => ⟨c,?_⟩⟩,?_⟩
  · simp [he.2.1,he.2.2]
  · simp [he.2.1]
  intro g hg h
  obtain ⟨j,hj⟩ := ((free_face hm _).mp ((hg A).mp hf)).2 false
  have e : g (false,j) = (true,a) ∨ g (false,j) = (false,a) := by
    apply or_iff_not_imp_left.mpr
    simpa [A] using hj
  have h₁ := g.injective.ne (show (false,j) ≠ (true,a) by simp)
  have h₂ := g.injective.ne (show (false,j) ≠ (true,b) by simp)
  rcases h with ⟨h,k⟩|⟨h,k⟩ <;> rw [h] at h₁ <;> rw [k] at h₂ <;> tauto

end
end OMA.S_mo_386403

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι] {S : Scores ι} {G : Subgroup (Perm ι)} {m : ℕ}


lemma sum_block (x : Label m → ℝ) (b : Bool) :
    (∑ i, if i.1 = b then x i else 0) = ∑ k, x (b,k) := by
  cases b <;> simp [Fintype.sum_prod_type]

lemma free_inv (hm : 3 ≤ m) {G : Subgroup (Perm (Label m))}
    (h : PreservesBlocks G Prod.fst) : Invariant G (free m) := by
  intro g hg x hx b
  let p : Label m := (b,⟨0,by omega⟩)
  rw [← sum_block]
  have e := Equiv.sum_comp g (fun i => if i.1 = (g p).1 then x i else 0)
  rw [sum_block,hx _] at e
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) e
  simp only [h g hg i p]
  rfl

lemma move_two {α : Type} (i j k l : α) (h : i = j ↔ k = l) :
    ∃ g : Perm α, g i = k ∧ g j = l := by
  classical
  by_cases h₀ : i = j
  · exact ⟨swap i k,swap_apply_left _ _,by rw [← h₀,← h.mp h₀,swap_apply_left]⟩
  let u := swap i k
  have h₁ : k ≠ u j := by
    rw [show k = u i from (swap_apply_left _ _).symm]
    exact u.injective.ne h₀
  refine ⟨swap (u j) l * u, ?_, ?_⟩
  · rw [Perm.mul_apply,show u i = k from swap_apply_left _ _]
    exact swap_apply_of_ne_of_ne h₁ (mt h.mpr h₀)
  · exact swap_apply_left _ _

def allBlock (m : ℕ) : Subgroup (Perm (Label m)) where
  carrier := {g | ∀ i j, (g i).1 = (g j).1 ↔ i.1 = j.1}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {g h} hg hh i j => (hg (h i) (h j)).trans (hh i j)
  inv_mem' := by
    intro g hg i j
    simpa using (hg (g⁻¹ i) (g⁻¹ j)).symm

def wr (p : Perm Bool) (u : Bool → Perm (Fin m)) : Perm (Label m) where
  toFun q := (p q.1,u q.1 q.2)
  invFun q := (p.symm q.1,(u (p.symm q.1)).symm q.2)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

lemma wr_ok (p : Perm Bool) (u : Bool → Perm (Fin m)) :
    wr p u ∈ allBlock m := fun _ _ => p.injective.eq_iff

lemma wr_trans (m : ℕ) : Trans (allBlock m) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact ⟨wr (swap i k) (fun _ => swap j l), wr_ok _ _,by simp [wr]⟩

lemma wr_pairs (m : ℕ) : TwoOrbits (allBlock m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨l,t⟩ hxy hzt hp
  change i = j ↔ k = l at hp
  obtain ⟨p,hi,hj⟩ := move_two i j k l hp
  by_cases h : i = j
  · subst j
    have := hp.mp rfl
    subst l
    obtain ⟨u,hu,hv⟩ := move_two x y z t (by simp_all)
    exact ⟨wr p (fun _ => u), wr_ok _ _, Or.inl (by simp [wr,hu,hv,hi])⟩
  · let u := fun b : Bool => if b = i then swap x z else swap y t
    exact ⟨wr p u, wr_ok _ _, Or.inl (by simp [wr,u,hi,hj,Ne.symm h])⟩

end
end OMA.S_mo_386403

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι] {S : Scores ι} {G : Subgroup (Perm ι)} {m : ℕ}


lemma generate_free (hm : 3 ≤ m) (W : Scores (Label m))
    (h : ∀ i j : Label m, i.1 = j.1 → spike i - spike j ∈ W) :
    free m ≤ W := by
  intro x hx
  let z : Fin m := ⟨0,by omega⟩
  have he : x = ∑ i, x i • (spike i - spike (i.1,z)) := by
    ext ⟨b,j⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,
      Finset.sum_sub_distrib]
    have h0 : (∑ i, x i * spike (i.1,z) (b,j)) = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro c _
      simp only [← Finset.sum_mul,hx c,zero_mul]
    rw [h0,sub_zero]
    simp [spike,mul_ite]
  rw [he]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _ _ rfl)

variable {Γ : Subgroup (Perm (Label m))}

open scoped Classical

def kernel (Γ : Subgroup (Perm (Label m))) (x : Label m → ℝ) (i j : Label m) : ℝ :=
  ∑ g : Γ, x (g.val i) * x (g.val j)

lemma k_symm (x : Label m → ℝ) (i j : Label m) : kernel Γ x i j = kernel Γ x j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma k_inv (x : Label m → ℝ) (g : Perm (Label m)) (hg : g ∈ Γ)
    (i j : Label m) : kernel Γ x (g i) (g j) = kernel Γ x i j := by
  let p : Γ := ⟨g,hg⟩
  exact Equiv.sum_comp (Equiv.mulRight p) (fun q : Γ => x (q.val i) * x (q.val j))

lemma k_same (x : Label m → ℝ) (ht : Trans Γ) (ho : TwoOrbits Γ)
    (i j k l : Label m) (h : i = j ↔ k = l) (e : i.1 = j.1 ↔ k.1 = l.1) :
    kernel Γ x i j = kernel Γ x k l := by
  by_cases hij : i = j
  · obtain ⟨g,hg,hg'⟩ := ht i k
    rw [← hij,← h.mp hij,←hg', k_inv x g hg]
  obtain ⟨g,hg,hg'⟩ := ho i j k l hij (mt h.mpr hij) e
  rw [← k_inv x g hg]
  rcases hg' with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,k_symm]

lemma k_gap {x : Label m → ℝ} (ht : Trans Γ) (p q : Label m) (hp : x p ≠ x q) :
    0 < kernel Γ x p p - kernel Γ x p q := by
  have hu : 0 < ∑ g : Γ, (x (g.val p) - x (g.val q))^2 := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1,Finset.mem_univ _,?_⟩
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  obtain ⟨g,hg,he⟩ := ht p q
  have hq : kernel Γ x q q = kernel Γ x p p := by rw [←he,k_inv x g hg]
  have hk : (∑ g : Γ, (x (g.val p) - x (g.val q))^2) =
      kernel Γ x p p - 2*kernel Γ x p q + kernel Γ x q q := by
    unfold kernel
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

lemma within_diff {x : Label m → ℝ} (hx : x ∈ free m) (hn : x ≠ 0) :
    ∃ p q, p.1 = q.1 ∧ x p ≠ x q := by
  obtain ⟨⟨b,i⟩,hi⟩ := Function.ne_iff.mp hn
  by_contra! h
  have he : ∑ j, x (b,j) = (m:ℝ) * x (b,i) := by
    rw [Finset.sum_congr rfl (fun j _ => h (b,j) (b,i) rfl)]
    simp
  rw [hx b] at he
  have hm := Fin.pos i
  exact hi ((mul_eq_zero.mp he.symm).resolve_left (by positivity))

lemma irred_of_two (hm : 3 ≤ m) (ht : Trans Γ) (ho : TwoOrbits Γ) :
    Irred Γ (free m) := by
  intro W hW hI hN
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨p,q,hpq,hneq⟩ := within_diff (hW hx) hne
  have hnepq : p ≠ q := fun e => hneq (congrArg x e)
  have hk (i) : kernel Γ x i ∈ W := by
    have e : kernel Γ x i = ∑ g : Γ, x (g.val i) • (x ∘ g.val) := by
      ext j
      simp [kernel]
    rw [e]
    exact W.sum_mem fun g _ => W.smul_mem _ (hI g.val g.property _ hx)
  let d := kernel Γ x p p - kernel Γ x p q
  have hd : d ≠ 0 := (k_gap ht p q hneq).ne'
  refine le_antisymm hW (generate_free hm W ?_)
  intro i j e
  by_cases h : i = j
  · rw [h,sub_self]
    exact W.zero_mem
  have ke : kernel Γ x i - kernel Γ x j = d • (spike i - spike j) := by
    ext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,spike]
    by_cases hi : k = i
    · subst k
      rw [if_pos rfl,if_neg h,sub_zero,mul_one,
        k_same x ht ho i i p p (by simp) (by simp),
        k_same x ht ho j i p q (by simp [Ne.symm h,hnepq]) (by simp [e,hpq])]
    by_cases hj : k = j
    · subst k
      rw [if_pos rfl,if_neg hi,
        k_same x ht ho j j p p (by simp) (by simp),
        k_same x ht ho i j p q (by simp [h,hnepq]) (by simp [e,hpq])]
      unfold d
      ring
    rw [if_neg hi,if_neg hj,k_same x ht ho i k j k (by simp [Ne.symm hi,Ne.symm hj])
      (by rw [e]), sub_self,sub_self,mul_zero]
  have hke := W.sub_mem (hk i) (hk j)
  rw [ke] at hke
  exact (W.smul_mem_iff hd).mp hke

end
end OMA.S_mo_386403

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι] {S : Scores ι} {G : Subgroup (Perm ι)} {m : ℕ}


def act (K : ι → ι → ℝ) : Module.End ℝ (ι → ℝ) where
  toFun x i := ∑ j, K i j * x j
  map_add' x y := by ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma act_def (K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    act K x i = ∑ j, K i j * x j := rfl

lemma act_symm {K : ι → ι → ℝ} (hs : ∀ i j, K i j = K j i) (x y : ι → ℝ) :
    ∑ i, (act K x i * y i) = ∑ i, (x i * act K y i) := by
  simp only [act_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j]; ring

lemma act_perm {K : ι → ι → ℝ} (g : Perm ι) (hg : ∀ i j, K (g i) (g j) = K i j)
    (x : ι → ℝ) : act K (x ∘ g) = act K x ∘ g := by
  ext i
  simp only [Function.comp_apply,act_def]
  rw [← Equiv.sum_comp g (fun j => K (g i) j * x j)]
  exact Finset.sum_congr rfl fun k _ => by simp [hg]

lemma eigen_on {K : ι → ι → ℝ} (hs : ∀ i j, K i j = K j i)
    (hv : ∀ x ∈ S, act K x ∈ S) (hn : S ≠ ⊥) :
    ∃ (t : ℝ) (x : ι → ℝ), x ∈ S ∧ x ≠ 0 ∧ act K x = t • x := by
  let L := (EuclideanSpace.equiv ι ℝ).toLinearEquiv
  let U := S.comap L.toLinearMap
  let F : Module.End ℝ (EuclideanSpace ℝ ι) :=
    L.symm.toLinearMap.comp ((act K).comp L.toLinearMap)
  have he (x) : L (F x) = act K (L x) := L.apply_symm_apply _
  have fs : F.IsSymmetric := by
    intro x y
    have hdot (x y : EuclideanSpace ℝ ι) : inner ℝ x y = ∑ i, L x i * L y i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.inner_apply]
        rfl
    rw [hdot,hdot,he,he]
    exact act_symm hs _ _
  have hf : ∀ x ∈ U, F x ∈ U := by
    intro x hx
    change L (F x) ∈ S
    rw [he]
    exact hv _ hx
  have ex : ∃ t, Module.End.eigenspace (F.restrict hf) t ≠ ⊥ := by
    by_contra! hn'
    have := (fs.restrict_invariant hf).subsingleton_of_no_eigenvalue_finiteDimensional hn'
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hu : L.symm x ∈ U := by
      change L (L.symm x) ∈ S
      rwa [L.apply_symm_apply]
    have h : L.symm x = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨L.symm x,hu⟩ : U) 0)
    exact hx' (L.symm.map_eq_zero_iff.mp h)
  obtain ⟨t,ht⟩ := ex
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  refine ⟨t,L x, x.property,?_,?_⟩
  · intro hz
    exact hx' (Subtype.ext (L.map_eq_zero_iff.mp hz))
  · have e : F x = t • (x : EuclideanSpace ℝ ι) :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    rw [← he,e,map_smul]

lemma scalar {K : ι → ι → ℝ} (hs : ∀ i j, K i j = K j i)
    (hk : ∀ g ∈ G, ∀ i j, K (g i) (g j) = K i j)
    (hv : ∀ x ∈ S, act K x ∈ S) (hi : Invariant G S) (hr : Irred G S) :
    ∃ t : ℝ, ∀ x ∈ S, act K x = t • x := by
  by_cases hn : S = ⊥
  · exact ⟨0,by simp [hn]⟩
  obtain ⟨t,x,hx,hx',he⟩ := eigen_on hs hv hn
  let W := S ⊓ Module.End.eigenspace (act K) t
  have hinv : Invariant G W := by
    intro g hg y hy
    exact ⟨hi _ hg _ hy.1, Module.End.mem_eigenspace_iff.mpr (by
      rw [act_perm g (hk _ hg),Module.End.mem_eigenspace_iff.mp hy.2]
      rfl)⟩
  have hw := hr W inf_le_left hinv ((W.ne_bot_iff).mpr
    ⟨x,⟨hx,Module.End.mem_eigenspace_iff.mpr he⟩,hx'⟩)
  refine ⟨t,fun y hy => ?_⟩
  have h : y ∈ W := hw.symm ▸ hy
  exact Module.End.mem_eigenspace_iff.mp h.2

end
end OMA.S_mo_386403

namespace OMA.S_mo_386403
open Equiv
noncomputable section

variable {ι : Type} [Fintype ι] {S : Scores ι} {G : Subgroup (Perm ι)} {m : ℕ}


variable {Γ : Subgroup (Perm (Label m))} {K : Label m → Label m → ℝ}

lemma same_bool {a b c : Bool} (h : a = c ↔ b = c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

def side (m : ℕ) (b : Bool) (i : Label m) : ℝ := if i.1 = b then 1 else 0

lemma fixed_side (hp : PreservesBlocks Γ Prod.fst) {g} (hg : g ∈ Γ)
    (p : Label m) (he : (g p).1 = p.1) (b) : side m b ∘ g = side m b := by
  ext i
  have hh := hp _ hg i p
  rw [he] at hh
  have hi : (g i).1 = i.1 := same_bool hh
  simp [side,hi]

lemma preserves_free (hm : 3 ≤ m) (ht : Trans Γ) (hp : PreservesBlocks Γ Prod.fst)
    (hs : ∀ i j, K i j = K j i) (hk : ∀ g ∈ Γ, ∀ i j, K (g i) (g j) = K i j) :
    ∀ x ∈ free m, act K x ∈ free m := by
  intro x hx b
  have hc (t : Bool) (i j : Fin m) : act K (side m b) (t,i) = act K (side m b) (t,j) := by
    obtain ⟨g,hg,he⟩ := ht (t,i) (t,j)
    have eq := act_perm g (hk g hg) (side m b)
    rw [fixed_side hp hg (t,i) (by rw [he]) b] at eq
    simpa [he] using congrFun eq (t,i)
  rw [← sum_block]
  have h := act_symm hs x (side m b)
  simp only [side,mul_ite,mul_one,mul_zero] at h
  rw [h,Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  let z : Fin m := ⟨0,by omega⟩
  change (∑ j, x (t,j) * act K (side m b) (t,j)) = 0
  have hc' (j) : x (t,j) * act K (side m b) (t,j) =
      x (t,j) * act K (side m b) (t,z) := by rw [hc t j z]
  rw [Finset.sum_congr rfl (fun j _ => hc' j),← Finset.sum_mul,hx t,zero_mul]

lemma spike_sub_general (i j : Label m) (h : i.1 = j.1) :
    spike i - spike j ∈ free m := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  change b = c at h
  subst c
  exact spike_sub _ _ _

lemma off_diag (hm : 3 ≤ m) (ht : Trans Γ) (hp : PreservesBlocks Γ Prod.fst)
    (hr : Irred Γ (free m))
    (hs : ∀ i j, K i j = K j i) (hk : ∀ g ∈ Γ, ∀ i j, K (g i) (g j) = K i j)
    (i j k l : Label m) (hij : i ≠ j) (hkl : k ≠ l)
    (h : i.1 = j.1 ↔ k.1 = l.1) : K i j = K k l := by
  obtain ⟨t,he⟩ := scalar hs hk (preserves_free hm ht hp hs hk) (free_inv hm hp) hr
  obtain ⟨g,hg,eg⟩ := ht i k
  rw [← hk g hg,eg]
  have h1 : k ≠ g j := by rw [← eg]; exact g.injective.ne hij
  have h2 : (g j).1 = l.1 := by
    have e := (hp g hg i j).trans h
    rw [eg] at e
    exact same_bool (eq_comm.trans (e.trans eq_comm))
  have h3 := congrFun (he _ (spike_sub_general (g j) l h2)) k
  simpa [act_def,spike,mul_sub,Finset.sum_sub_distrib,mul_ite,h1,hkl,sub_eq_zero] using h3

lemma two_of_irred (hm : 3 ≤ m) (ht : Trans Γ) (hp : PreservesBlocks Γ Prod.fst)
    (hr : Irred Γ (free m)) : TwoOrbits Γ := by
  classical
  intro i j k l hij hkl h
  let P := fun x y : Label m => ∃ g ∈ Γ,
    (g x = k ∧ g y = l) ∨ (g x = l ∧ g y = k)
  let K := fun x y => if P x y then (1:ℝ) else 0
  have hs : ∀ x y, K x y = K y x := by
    intro x y
    have e : P x y ↔ P y x := by
      unfold P
      exact exists_congr fun g => and_congr_right fun _ =>
        or_comm.trans (or_congr and_comm and_comm)
    simp only [K,e]
  have hk : ∀ g ∈ Γ, ∀ x y, K (g x) (g y) = K x y := by
    intro g hg x y
    have e : P (g x) (g y) ↔ P x y := by
      constructor
      · rintro ⟨p,hp',e⟩
        exact ⟨p*g,Γ.mul_mem hp' hg,e⟩
      · rintro ⟨p,hp',e⟩
        exact ⟨p*g⁻¹,Γ.mul_mem hp' (Γ.inv_mem hg),by simpa using e⟩
    simp only [K,e]
  have hkl' : P k l := ⟨1,Γ.one_mem,Or.inl ⟨rfl,rfl⟩⟩
  have eq := off_diag hm ht hp hr hs hk i j k l hij hkl h
  change P i j
  by_contra hn
  simp [K,hn,hkl'] at eq

end
end OMA.S_mo_386403

open OMA.S_mo_386403

theorem OMA.solution : type_of% @OMA.S_mo_386403.main := by
  refine ⟨fun _ _ _ _ h ht b => star_test h ht b,
    fun _ _ _ _ h ht h1 => relation_split h ht h1,?_,?_⟩
  · intro m hm G ht hp
    exact ⟨free_inv hm hp, two_of_irred hm ht hp, irred_of_two hm ht⟩
  · intro m hm
    have hp : PreservesBlocks (allBlock m) Prod.fst := fun _ h => h
    have hi := free_inv hm hp
    have hr := free_relation hm
    exact ⟨free_centered m,free_points hm,hr,
      (relation_split hi (wr_trans m) hr).1,distinct_edges hm,
      allBlock m, wr_trans m, hi, irred_of_two hm (wr_trans m) (wr_pairs m)⟩
