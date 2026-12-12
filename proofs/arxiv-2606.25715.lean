import OMAStatements.S_arxiv_2606_25715

/-!
# A complete search for two-sided gauges

Ramteke, arXiv:2606.25715v1, §9.3. The blind search uses only input
entries and real roots of univariate polynomials, first enumerating
candidate frames and then testing the square cores.

* Descent uses a maximal ring of convergent sequences with every identity
  of limits eventually exact. Lift a lowest-degree nonzero polynomial
  relation using the intermediate value theorem at a simple root.
  Leading-term elimination transfers the other relations as well.
* Complete frames in the column and row spaces of a factorization.
  Transfer the finite system, including signs, to real algebraic elements
  over the input field. A single finite search stage contains them all.
* The octagon example records an independent three-pivot calculation.
  The earlier desk examples by ZedingZhang (2309112–2309463) also
  discuss the octagon, projections and the algebraic approach.
-/

namespace BlindNMF.Descent
open Filter Polynomial
open scoped Topology

lemma real_lift (P : ℝ[X]) (Q : ℕ → ℝ[X]) (a : ℝ) (hP : P.eval a = 0)
    (hd : (derivative P).eval a ≠ 0)
    (h : ∀ x : ℝ, Tendsto (fun n => (Q n).eval x) atTop (𝓝 (P.eval x))) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 a) ∧
      ∀ᶠ n in atTop, (Q n).eval (f n) = 0 ∧ Q n ≠ 0 := by
  classical
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from hP)
  have hr : r.eval a ≠ 0 := by
    simpa [derivative_mul] using hd
  have hpos : ∀ᶠ x in 𝓝 a, 0 < r.eval x * r.eval a :=
    (r.continuous.continuousAt.tendsto.mul_const (r.eval a)).eventually
      (eventually_gt_nhds (mul_self_pos.mpr hr))
  obtain ⟨d, hd', hd⟩ := Metric.eventually_nhds_iff.mp hpos
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      Q n ≠ 0 ∧ ∃ z ∈ (Q n).roots.toFinset, dist z a < ε := by
    obtain ⟨b, hb, hbd⟩ := exists_between (lt_min hd' hε)
    have h₁ : (X - C a : ℝ[X]).eval (a - b) * r.eval (a - b) * r.eval a < 0 := by
      rw [eval_sub, eval_X, eval_C, mul_assoc]
      refine mul_neg_of_neg_of_pos (by linarith) (hd ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hbd.trans_le (min_le_left _ _)]
    have h₂ : 0 < (X - C a : ℝ[X]).eval (a + b) * r.eval (a + b) * r.eval a := by
      rw [eval_sub, eval_X, eval_C, mul_assoc]
      refine mul_pos (by linarith) (hd ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hbd.trans_le (min_le_left _ _)]
    rw [← eval_mul] at h₁ h₂
    filter_upwards [((h (a - b)).mul_const (r.eval a)).eventually (eventually_lt_nhds h₁),
      ((h (a + b)).mul_const (r.eval a)).eventually (eventually_gt_nhds h₂)] with n h₁' h₂'
    have hn : Q n ≠ 0 := by
      intro hz
      simp [hz] at h₁'
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := intermediate_value_Icc
      (show a - b ≤ a + b by linarith) ((Q n).continuous.mul
        (continuous_const (y := r.eval a))).continuousOn (show (0 : ℝ) ∈ _ from ⟨h₁'.le, h₂'.le⟩)
    refine ⟨hn, z, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr
      ((mul_eq_zero.mp hz).resolve_right hr)), ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hbd.trans_le (min_le_right _ _)]
  have hmin (n : ℕ) : ∃ z : ℝ, ∀ y ∈ (Q n).roots.toFinset,
      z ∈ (Q n).roots.toFinset ∧ dist z a ≤ dist y a := by
    by_cases hne : (Q n).roots.toFinset.Nonempty
    · obtain ⟨z, hz, hle⟩ := Finset.exists_min_image _ (fun y => dist y a) hne
      exact ⟨z, fun y hy => ⟨hz, hle y hy⟩⟩
    · exact ⟨a, fun y hy => (hne ⟨y, hy⟩).elim⟩
  choose f hf using hmin
  refine ⟨f, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [hnear ε hε] with n hn
    obtain ⟨y, hy, hy'⟩ := hn.2
    exact (hf n y hy).2.trans_lt hy'
  · filter_upwards [hnear 1 one_pos] with n hn
    obtain ⟨y, hy, _⟩ := hn.2
    exact ⟨(mem_roots hn.1).mp (Multiset.mem_toFinset.mp (hf n y hy).1), hn.1⟩

end BlindNMF.Descent

namespace BlindNMF
namespace Descent
open Filter Polynomial
open scoped Topology
noncomputable section

variable (L : Subfield ℝ)
abbrev Pair (L : Subfield ℝ) := (ℕ → L) × ℝ

/-- A subring of sequences with their prescribed limits. Limit zero forces
eventual equality to zero, so every polynomial identity is eventually exact. -/
def Good {L : Subfield ℝ} (S : Subring (Pair L)) : Prop :=
  ∀ z ∈ S, Tendsto (fun n => (z.1 n : ℝ)) atTop (𝓝 z.2) ∧
    (z.2 = 0 → ∀ᶠ n in atTop, (z.1 n : ℝ) = 0)

def diagonal : L →+* Pair L := (Pi.constRingHom ℕ L).prod L.subtype

lemma good_diag : Good (diagonal L).range := by
  rintro _ ⟨a,rfl⟩
  exact ⟨tendsto_const_nhds, fun h => Eventually.of_forall fun _ => h⟩

lemma maximal_good :
    ∃ S : Subring (Pair L), (diagonal L).range ≤ S ∧ Maximal Good S := by
  apply zorn_le_nonempty₀ {S : Subring (Pair L) | Good S} _ _ (good_diag L)
  intro c hc hd y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro z hz
  have dir : Directed (· ≤ ·) (fun i : c => i.val) := by
    intro i j
    obtain ⟨k,hk,hi,hj⟩ := hd.directedOn i i.2 j j.2
    exact ⟨⟨k,hk⟩,hi,hj⟩
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed dir).mp hz
  exact hc i.2 z hi

variable {L}
abbrev atLim (S : Subring (Pair L)) : S →+* ℝ := (RingHom.snd _ _).comp S.subtype
abbrev atIndex (S : Subring (Pair L)) (n : ℕ) : S →+* L :=
  ((Pi.evalRingHom (fun _ => L) n).comp (RingHom.fst _ _)).comp S.subtype
abbrev toReal (S : Subring (Pair L)) (n : ℕ) : S →+* ℝ :=
  L.subtype.comp (atIndex S n)

variable {S : Subring (Pair L)}

lemma tendsto_eval (hs : Good S) (P : S[X]) {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => (P.map (toReal S n)).eval (f n)) atTop (𝓝 ((P.map (atLim S)).eval a)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.map_add, eval_add] using hp.add hq
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, eval_mul, eval_C, eval_pow, eval_X]
    exact (hs c c.property).1.mul (hf.pow n)

lemma zero_mapping (hs : Good S) (P : S[X]) (h : P.map (atLim S) = 0) :
    ∀ᶠ n in atTop, P.map (toReal S n) = 0 := by
  have he : ∀ᶠ n in atTop, ∀ i ∈ P.support, toReal S n (P.coeff i) = 0 := by
    apply (eventually_all_finset P.support).mpr
    intro i _
    apply (hs (P.coeff i) (P.coeff i).property).2
    change atLim S (P.coeff i) = 0
    rw [← coeff_map, h, coeff_zero]
  filter_upwards [he] with n hn
  ext i
  rw [coeff_map, coeff_zero]
  by_cases hi : i ∈ P.support
  · exact hn i hi
  · rw [notMem_support_iff.mp hi, map_zero]

lemma ev_pair (P : S[X]) (z : Pair L) :
    (eval₂RingHom S.subtype z P).2 = (P.map (atLim S)).eval z.2 ∧
    ∀ n, ((eval₂RingHom S.subtype z P).1 n : ℝ) =
      (P.map (toReal S n)).eval (z.1 n : ℝ) := by
  constructor
  · exact (hom_eval₂ P S.subtype (RingHom.snd _ _) z).trans
      (eval₂_eq_eval_map _)
  · intro n
    let φ : Pair L →+* ℝ :=
      L.subtype.comp ((Pi.evalRingHom (fun _ => L) n).comp (RingHom.fst _ _))
    exact (hom_eval₂ P S.subtype φ z).trans (eval₂_eq_eval_map _)

lemma close_pair (hs : Maximal Good S) (z : Pair L)
    (ht : Tendsto (fun n => (z.1 n : ℝ)) atTop (𝓝 z.2))
    (he : ∀ P : S[X], (P.map (atLim S)).eval z.2 = 0 →
      ∀ᶠ n in atTop, (P.map (toReal S n)).eval (z.1 n : ℝ) = 0) : z ∈ S := by
  let e := eval₂RingHom S.subtype z
  have sub : S ≤ e.range := by
    intro x hx
    exact ⟨C (⟨x,hx⟩ : S), eval₂_C _ _⟩
  have hg : Good e.range := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨h₁,h₂⟩ := ev_pair p z
    change (e p).2 = _ at h₁
    change ∀ n, ((e p).1 n : ℝ) = _ at h₂
    simp only [h₁,h₂]
    exact ⟨tendsto_eval hs.1 p ht,he p⟩
  exact (hs.2 hg sub) (show z ∈ e.range from ⟨X,eval₂_X _ _⟩)

end
end Descent
end BlindNMF

namespace BlindNMF
namespace Descent
open Filter Polynomial
open scoped Topology
noncomputable section

variable {A : Type} [CommRing A] {σ : A →+* ℝ} {a : ℝ}

def Rel (σ : A →+* ℝ) (a : ℝ) (p : A[X]) : Prop :=
  p.map σ ≠ 0 ∧ (p.map σ).eval a = 0

lemma Rel.pos {p : A[X]} (hp : Rel σ a p) : 0 < (p.map σ).natDegree := by
  by_contra! h
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have h₁ := hp.2
  rw [he, eval_C] at h₁
  exact hp.1 (he.trans (by rw [h₁, map_zero]))

lemma lowest (hex : ∃ p, Rel σ a p) :
    ∃ p, Rel σ a p ∧ (∀ q, Rel σ a q → p.natDegree ≤ q.natDegree) ∧
      σ p.leadingCoeff ≠ 0 ∧ (derivative (p.map σ)).eval a ≠ 0 := by
  classical
  have h : ∃ n : ℕ, ∃ p, Rel σ a p ∧ p.natDegree = n := by
    obtain ⟨p,hp⟩ := hex
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,he⟩ := Nat.find_spec h
  have hm (q : A[X]) (hq : Rel σ a q) : p.natDegree ≤ q.natDegree := by
    rw [he]
    exact Nat.find_min' h ⟨q,hq,rfl⟩
  have hn : 0 < p.natDegree := lt_of_lt_of_le hp.pos natDegree_map_le
  refine ⟨p,hp,hm,?_,?_⟩
  · intro hz
    have heq := congrArg (fun v : A[X] => v.map σ) p.eraseLead_add_C_mul_X_pow
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hz, map_zero, zero_mul,
      add_zero] at heq
    have hr : Rel σ a p.eraseLead := by unfold Rel; rw [heq]; exact hp
    have := (hm _ hr).trans (eraseLead_natDegree_le p)
    omega
  · intro hd
    have hd' : Rel σ a (derivative p) := by
      unfold Rel
      rw [← derivative_map]
      exact ⟨fun h => hp.pos.ne' (derivative_eq_zero.mp h), hd⟩
    exact (not_lt_of_ge (hm _ hd')) (natDegree_derivative_lt hn.ne')

def eliminate (p q : A[X]) :=
  C p.leadingCoeff * q - C q.leadingCoeff * (p * X ^ (q.natDegree - p.natDegree))

lemma eliminate_lt [Nontrivial A] {p q : A[X]} (hp : 0 < p.natDegree) (hle : p.natDegree ≤ q.natDegree) :
    (eliminate p q).natDegree < q.natDegree := by
  have hb : (eliminate p q).natDegree ≤ q.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow]
    omega
  apply lt_of_le_of_ne hb
  intro he
  have hco : (eliminate p q).coeff q.natDegree = 0 := by
    unfold eliminate
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree]
    have hc := coeff_mul_X_pow p (q.natDegree - p.natDegree) p.natDegree
    rw [Nat.add_sub_of_le hle] at hc
    rw [hc, coeff_natDegree, mul_comm, sub_self]
  rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hco
  rw [hco,natDegree_zero] at he
  omega

lemma ev_eliminate (p q : A[X]) (φ : A →+* ℝ) (x : ℝ) (hp : (p.map φ).eval x = 0) :
    ((eliminate p q).map φ).eval x = φ p.leadingCoeff * (q.map φ).eval x := by
  simp only [eliminate, Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul,
    eval_C, hp, zero_mul, mul_zero, sub_zero]

end
end Descent
end BlindNMF

namespace BlindNMF
namespace Descent
open Filter Polynomial
open scoped Topology
noncomputable section

variable {L : Subfield ℝ} {S : Subring (Pair L)} {a : ℝ}

/-- Eliminating the highest coefficient in the sequence ring avoids any
field hypothesis on that ring. The leading coefficient used for clearing
denominators has nonzero limit. -/
lemma keep_relations (hs : Good S) {f : ℕ → ℝ} {p : S[X]}
    (hp : Rel (atLim S) a p)
    (hm : ∀ q, Rel (atLim S) a q → p.natDegree ≤ q.natDegree)
    (hc : atLim S p.leadingCoeff ≠ 0)
    (hr : ∀ᶠ n in atTop, (p.map (toReal S n)).eval (f n) = 0)
    (q : S[X]) (hq : (q.map (atLim S)).eval a = 0) :
    ∀ᶠ n in atTop, (q.map (toReal S n)).eval (f n) = 0 := by
  induction q using (measure (fun q : S[X] => q.natDegree)).wf.induction with
  | h q ih =>
    by_cases hz : q.map (atLim S) = 0
    · filter_upwards [zero_mapping hs q hz] with n hn
      rw [hn, eval_zero]
    have hle := hm q ⟨hz,hq⟩
    have hlt := eliminate_lt (lt_of_lt_of_le hp.pos natDegree_map_le) hle
    have he := ih (eliminate p q) hlt (by rw [ev_eliminate _ _ _ _ hp.2, hq, mul_zero])
    have ht : Tendsto (fun n => toReal S n p.leadingCoeff) atTop
        (𝓝 (atLim S p.leadingCoeff)) := (hs _ p.leadingCoeff.property).1
    filter_upwards [he,hr,ht.eventually_ne hc] with n hn hr' hne
    rw [ev_eliminate _ _ _ _ hr'] at hn
    exact (mul_eq_zero.mp hn).resolve_left hne

def ClosedReal (L : Subfield ℝ) : Prop :=
  ∀ (p : L[X]) (x : ℝ), p ≠ 0 → (p.map L.subtype).eval x = 0 → x ∈ L

lemma closed_alg (K : Subfield ℝ) : ClosedReal (algebraicClosure K ℝ).toSubfield := by
  intro p x hp hx
  apply mem_algebraicClosure_iff.mpr
  by_contra hn
  have ht : Transcendental K x := hn
  apply ht.algebraicClosure
  refine ⟨p,hp,?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  exact hx

lemma represent (hL : ClosedReal L) (hs : Maximal Good S) (a : ℝ) :
    ∃ f : ℕ → L, (f,a) ∈ S := by
  classical
  by_cases hex : ∃ p, Rel (atLim S) a p
  · obtain ⟨p,hp,hm,hc,hd⟩ := lowest hex
    obtain ⟨f,hf,hr⟩ := real_lift (p.map (atLim S)) (fun n => p.map (toReal S n)) a hp.2 hd
      (fun x => tendsto_eval hs.1 p (f := fun _ => x) tendsto_const_nhds)
    have hmem : ∀ᶠ n in atTop, f n ∈ L := by
      filter_upwards [hr] with n hn
      apply hL (p.map (atIndex S n))
      · intro he
        apply hn.2
        rw [toReal, ← Polynomial.map_map, he, Polynomial.map_zero]
      · rw [Polynomial.map_map]
        exact hn.1
    let g (n : ℕ) : L := if h : f n ∈ L then ⟨f n,h⟩ else 0
    have hg : f =ᶠ[atTop] (fun n => (g n : ℝ)) := by
      filter_upwards [hmem] with n hn
      simp [g,hn]
    refine ⟨g,close_pair hs (g,a) (hf.congr' hg) ?_⟩
    apply keep_relations hs.1 hp hm hc
    filter_upwards [hr,hg] with n hn he
    exact he ▸ hn.1
  · obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto a
    let f : ℕ → L := fun n => (u n : L)
    refine ⟨f,close_pair hs (f,a) hu ?_⟩
    intro p hp
    have hz : p.map (atLim S) = 0 := by
      by_contra hn
      exact hex ⟨p,hn,hp⟩
    filter_upwards [zero_mapping hs.1 p hz] with n hn
    rw [hn, eval_zero]

end
end Descent
end BlindNMF

namespace BlindNMF
open Descent Filter
open scoped Topology

/-- Approximate all real scalars by elements algebraic over the input field.
Every individual field identity below holds exactly from some point on. -/
theorem transfer (K : Subfield ℝ) :
    ∃ (f : ℝ → ℕ → ℝ), (∀ a ∈ K, ∀ᶠ n in atTop, f a n = a) ∧
      (∀ a, ∀ᶠ n in atTop, IsAlgebraic K (f a n)) ∧
      (∀ a b, ∀ᶠ n in atTop, f (a+b) n = f a n + f b n) ∧
      (∀ a b, ∀ᶠ n in atTop, f (a*b) n = f a n * f b n) ∧
      (∀ a, 0 ≤ a → ∀ᶠ n in atTop, 0 ≤ f a n) := by
  let L := (algebraicClosure K ℝ).toSubfield
  obtain ⟨S,hD,hS⟩ := maximal_good L
  choose f hf using represent (closed_alg K) hS
  have unique {a : ℝ} {g : ℕ → L} (hg : (g,a) ∈ S) :
      ∀ᶠ n in atTop, (f a n : ℝ) = (g n : ℝ) := by
    have he := (hS.1 _ (S.sub_mem (hf a) hg)).2 (sub_self _)
    filter_upwards [he] with n hn
    exact sub_eq_zero.mp hn
  have fixK (a : ℝ) (ha : a ∈ K) : ∀ᶠ n in atTop, (f a n : ℝ) = a := by
    have he : a ∈ L := (algebraicClosure K ℝ).algebraMap_mem (⟨a,ha⟩ : K)
    exact unique (a := a) (g := fun _ => ⟨a,he⟩) (hD ⟨⟨a,he⟩,rfl⟩)
  refine ⟨fun a n => (f a n : ℝ), fixK, fun a => Eventually.of_forall fun n =>
    mem_algebraicClosure_iff.mp (f a n).property, ?_, ?_, ?_⟩
  · intro a b
    exact unique (g := f a + f b) (S.add_mem (hf a) (hf b))
  · intro a b
    exact unique (g := f a * f b) (S.mul_mem (hf a) (hf b))
  · intro a ha
    rcases ha.eq_or_lt with rfl | hp
    · exact (fixK 0 K.zero_mem).mono fun _ h => h.ge
    · exact ((hS.1 _ (hf a)).1.eventually (lt_mem_nhds hp)).mono fun _ h => le_of_lt h

end BlindNMF

open OMA.S_arxiv_2606_25715

namespace BlindNMF
open Matrix Module Filter
open scoped Matrix RealInnerProductSpace
noncomputable section

variable {m n r d : ℕ}

open Polynomial

variable (s : Finset ℝ)

private lemma monoProgs : Monotone (programs s) := by
  apply monotone_nat_of_le_succ
  intro n p hp
  simp only [programs, Finset.mem_union]
  exact .inl (.inl (.inl (.inl hp)))

private def Built (p : ℝ[X]) := ∀ᶠ t in atTop, p ∈ programs s t

private lemma initial {p : ℝ[X]} (h : p ∈ programs s 0) : Built s p :=
  Eventually.of_forall (fun t => monoProgs s (Nat.zero_le t) h)

private lemma builtAdd {p q : ℝ[X]} (hp : Built s p) (hq : Built s q) : Built s (p+q) := by
  obtain ⟨t, h, k⟩ := (hp.and hq).exists
  filter_upwards [eventually_ge_atTop (t+1)] with u hu
  apply monoProgs s hu
  simp only [programs, Finset.mem_union]
  exact .inl (.inr (Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨h,k⟩, rfl⟩))

private lemma builtMul {p q : ℝ[X]} (hp : Built s p) (hq : Built s q) : Built s (p*q) := by
  obtain ⟨t, h, k⟩ := (hp.and hq).exists
  filter_upwards [eventually_ge_atTop (t+1)] with u hu
  apply monoProgs s hu
  simp only [programs, Finset.mem_union]
  exact .inr (Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨h,k⟩, rfl⟩)

def inputField : Subfield ℝ where
  carrier := {x | Built s (C x)}
  zero_mem' := by change Built _ _; rw [map_zero]; exact initial s (by simp [programs])
  one_mem' := by change Built _ _; rw [map_one]; exact initial s (by simp [programs])
  add_mem' := by
    intro a b ha hb
    change Built s (C (a+b))
    rw [map_add]
    exact builtAdd s ha hb
  mul_mem' := by
    intro a b ha hb
    change Built s (C (a*b))
    rw [map_mul]
    exact builtMul s ha hb
  neg_mem' := by
    intro a ha
    obtain ⟨t, h⟩ := (show Built s (C a) from ha).exists
    change Built s (C (-a))
    rw [map_neg]
    filter_upwards [eventually_ge_atTop (t+1)] with u hu
    apply monoProgs s hu
    simp only [programs, Finset.mem_union]
    exact .inl (.inl (.inl (.inr (Finset.mem_image.mpr ⟨C a,h,rfl⟩))))
  inv_mem' := by
    intro a ha
    obtain ⟨t, h⟩ := (show Built s (C a) from ha).exists
    change Built s (C a⁻¹)
    filter_upwards [eventually_ge_atTop (t+1)] with u hu
    apply monoProgs s hu
    simp only [programs, Finset.mem_union]
    exact .inl (.inl (.inr (Finset.mem_image.mpr ⟨C a,h,by simp⟩)))

lemma seeds {x : ℝ} (hx : x ∈ s) : x ∈ inputField s :=
  initial s (p := C x) (by simp [programs, hx])

private lemma builtMap (p : (inputField s)[X]) :
    Built s (p.map (algebraMap (inputField s) ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add]
    exact builtAdd s hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    apply builtMul s a.property
    induction n with
    | zero => rw [pow_zero]; exact initial s (by simp [programs])
    | succ n ih =>
      rw [pow_succ]
      exact builtMul s ih (initial s (by simp [programs]))

lemma algebraicPool {x : ℝ} (h : IsAlgebraic (inputField s) x) :
    ∀ᶠ t in atTop, x ∈ pool s t := by
  obtain ⟨p,hp,hx⟩ := h
  let f := algebraMap (inputField s) ℝ
  have hne : p.map f ≠ 0 := Polynomial.map_ne_zero hp
  filter_upwards [builtMap s p] with t ht
  apply Finset.mem_biUnion.mpr
  refine ⟨p.map f, ht, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_)⟩
  simpa only [IsRoot, eval_map, f, aeval_def] using hx

end
end BlindNMF

open OMA.S_arxiv_2606_25715

namespace BlindNMF
open Matrix Module Filter
open scoped Matrix RealInnerProductSpace
noncomputable section

variable {m n r d : ℕ}

/-- Enlarge a subspace to a prescribed dimension. -/
private lemma enlarge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℝ E) {k : ℕ}
    (h : finrank ℝ L ≤ k) (hk : k ≤ finrank ℝ E) :
    ∃ P : Submodule ℝ E, L ≤ P ∧ finrank ℝ P = k := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨L, le_rfl, rfl⟩
  | succ k _ ih =>
    obtain ⟨P, hp, hr⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := P.exists_of_finrank_lt (by omega)
    have hn : x ∉ P := by simpa using hx 1 one_ne_zero
    have hx0 : x ≠ 0 := by rintro rfl; exact hn P.zero_mem
    have hd : Disjoint P (ℝ ∙ x) :=
      Submodule.disjoint_span_singleton.mpr (fun H => (hn H).elim)
    refine ⟨P ⊔ ℝ ∙ x, hp.trans le_sup_left, ?_⟩
    have heq : P ⊓ ℝ ∙ x = ⊥ := disjoint_iff.mp hd
    have hv := P.finrank_sup_add_finrank_inf_eq (ℝ ∙ x)
    rw [heq, finrank_bot, Nat.add_zero, hr, finrank_span_singleton hx0] at hv
    exact hv

private lemma colInner {E : Submodule ℝ (EuclideanSpace ℝ (Fin m))} (x y : E) :
    ⟪x, y⟫ = ∑ i, x.val i * y.val i := by
  change ⟪x.val, y.val⟫ = _
  simp [PiLp.inner_apply, mul_comm]

/-- A prescribed orthonormal frame extends to one with k columns
whose span contains every column of W, even when W is rank deficient. -/
private lemma completeFrame
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin m) (Width r d) ℝ)
    (hu : Uᵀ * U = 1) (hk : r+d ≤ m)
    (hc : ∃ T, U = W * T) :
    ∃ A : Matrix (Fin m) (Width r d) ℝ, frame U A ∧ A * (Aᵀ * W) = W := by
  classical
  let L := LinearMap.range (W.toLpLin 2 2)
  have hL : finrank ℝ L ≤ r+d := by
    simpa [Width] using (W.toLpLin 2 2).finrank_range_le
  obtain ⟨E, hE, hdim⟩ := enlarge L hL (by simpa using hk)
  have huE : ∀ j, WithLp.toLp 2 (U.col j) ∈ E := by
    obtain ⟨T, ht⟩ := hc
    intro j
    apply hE
    refine ⟨WithLp.toLp 2 (T.col j), ?_⟩
    rw [toLpLin_apply, WithLp.ofLp_toLp, ht]
    rfl
  have hwE : ∀ j, WithLp.toLp 2 (W.col j) ∈ E := by
    intro j
    apply hE
    refine ⟨WithLp.toLp 2 (Pi.single j (1:ℝ)), ?_⟩
    rw [toLpLin_apply, WithLp.ofLp_toLp, mulVec_single]
    simp
  let u : Width r d → E := Sum.elim (fun j => ⟨_, huE j⟩) (fun _ => 0)
  let leading : Set (Width r d) := Set.range Sum.inl
  have hort : Orthonormal ℝ (leading.domRestrict u) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    rw [colInner]
    simpa [Matrix.mul_apply, Matrix.one_apply, Set.domRestrict, u, Matrix.col, Subtype.ext_iff]
      using congrFun (congrFun hu i) j
  have hdim' : finrank ℝ E = Fintype.card (Width r d) := by simpa [Width] using hdim
  obtain ⟨b,hb⟩ := hort.exists_orthonormalBasis_extension_of_card_eq hdim'
  let A := Matrix.of fun i j => (b j).val i
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simpa [A, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using
      (orthonormal_iff_ite.mp b.orthonormal i j)
  · intro i j
    change (b (.inl j)).val i = _
    rw [hb _ ⟨j,rfl⟩]
    rfl
  · ext i j
    let w : E := ⟨_,hwE j⟩
    have h := congrArg (fun v : E => v.val i) (b.sum_repr' w)
    simpa [A, Matrix.mul_apply, Submodule.coe_sum, PiLp.inner_apply, w,
      Matrix.col, mul_comm] using h

lemma padded {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (D : Matrix (Fin r) (Fin r) ℝ)
    {A : Matrix (Fin m) (Width r d) ℝ} {B : Matrix (Fin n) (Width r d) ℝ}
    (ha : frame U A) (hb : frame V B) :
    A * (fromBlocks D 0 0 0 : Matrix (Width r d) (Width r d) ℝ) * Bᵀ = U * D * Vᵀ := by
  have ea : A = fromCols U (A.submatrix id Sum.inr) := by
    ext i (j|j)
    · exact ha.2 i j
    · rfl
  have eb : B = fromCols V (B.submatrix id Sum.inr) := by
    ext i (j|j)
    · exact hb.2 i j
    · rfl
  rw [ea,eb, transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp

lemma feasibleFrames
    {M : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {D : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hm : r + d ≤ m) (hn : r + d ≤ n) (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (hd : IsUnit D) (hM : M = U * D * Vᵀ)
    (W : Matrix (Fin m) (Width r d) ℝ) (H : Matrix (Width r d) (Fin n) ℝ)
    (h : W * H = M) (hw : ∀ i j, 0 ≤ W i j) (hh : ∀ i j, 0 ≤ H i j) :
    ∃ A B Q P, frame U A ∧ frame V B ∧ passes (d:=d) D A B Q P := by
  obtain ⟨T,hDT,hTD⟩ : ∃ T, D * T = 1 ∧ T * D = 1 := by
    obtain ⟨a,rfl⟩ := hd
    exact ⟨↑a⁻¹,a.val_inv,a.inv_val⟩
  · have hU : U = W * (H * V * T) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hM, Matrix.mul_assoc _ Vᵀ, hv, Matrix.mul_one,
        Matrix.mul_assoc, hDT, Matrix.mul_one]
    have hV : V = Hᵀ * (Wᵀ * U * Tᵀ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, h, hM, transpose_mul,
        transpose_transpose, transpose_mul, Matrix.mul_assoc V, Matrix.mul_assoc Dᵀ, hu, Matrix.mul_one,
        Matrix.mul_assoc, ← transpose_mul, hTD, transpose_one, Matrix.mul_one]
    obtain ⟨A,ha,hA⟩ := completeFrame U W hu hm ⟨_,hU⟩
    obtain ⟨B,hb,hB⟩ := completeFrame V Hᵀ hv hn ⟨_,hV⟩
    have hB' : H * B * Bᵀ = H := by
      simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hB
    refine ⟨A, B, Aᵀ * W, H * B, ha, hb, ?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ, h, hM, ← padded D ha hb, ← Matrix.mul_assoc Aᵀ,
        ← Matrix.mul_assoc Aᵀ, ha.1, Matrix.one_mul, Matrix.mul_assoc, hb.1, Matrix.mul_one]
    · simpa only [hA] using hw
    · simpa only [hB'] using hh


end
end BlindNMF

open OMA.S_arxiv_2606_25715

namespace BlindNMF
open Matrix Module Filter
open scoped Matrix RealInnerProductSpace
noncomputable section

variable {m n r d : ℕ}

section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private lemma boxes_iff (s : Finset ℝ) (M : Matrix I J ℝ) :
    M ∈ boxes I J s ↔ ∀ i j, M i j ∈ s := by
  classical
  simp only [boxes, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact hf
  · intro h
    exact ⟨fun i j => M i j,h,rfl⟩

private lemma seedEntry (M : Matrix I J ℝ) (i : I) (j : J) :
    M i j ∈ entries M := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩

private lemma inBoxes {s : Finset ℝ} {M : Matrix I J ℝ}
    (h : ∀ i j, IsAlgebraic (inputField s) (M i j)) :
    ∀ᶠ t in atTop, M ∈ boxes I J (pool s t) := by
  simp only [boxes_iff, eventually_all]
  exact fun i j => algebraicPool s (h i j)

private def mapAt (f : ℝ → ℕ → ℝ) (M : Matrix I J ℝ) (t : ℕ) :
    Matrix I J ℝ := Matrix.of fun i j => f (M i j) t

private lemma mapProduct (f : ℝ → ℕ → ℝ)
    (hz : ∀ᶠ t in atTop, f 0 t = 0)
    (ha : ∀ a b, ∀ᶠ t in atTop, f (a+b) t = f a t + f b t)
    (hm : ∀ a b, ∀ᶠ t in atTop, f (a*b) t = f a t * f b t)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    ∀ᶠ t in atTop, mapAt f A t * mapAt f B t = mapAt f (A * B) t := by
  classical
  suffices H : ∀ i k, ∀ᶠ t in atTop, (mapAt f A t * mapAt f B t) i k =
      mapAt f (A * B) t i k from
    ((eventually_all.mpr fun i => eventually_all.mpr (H i))).mono fun t h => Matrix.ext h
  intro i k
  simp only [mapAt, Matrix.of_apply, Matrix.mul_apply]
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simpa using (hz.mono fun _ h => h.symm)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [ih, hm (A i j) (B j k),
      ha (A i j * B j k) (∑ x ∈ s, A i x * B x k)] with t hi ht ht'
    rw [hi, ht', ht]
end

/-- Only polynomial identities and weak signs are transported. The fixed
leading columns are entries of the initial alphabet. -/
private lemma mapFrame {U : Matrix (Fin m) (Fin r) ℝ}
    {A : Matrix (Fin m) (Width r d) ℝ}
    (f : ℝ → ℕ → ℝ) (hA : frame U A)
    (hz : ∀ᶠ t in atTop, f 0 t = 0) (ho : ∀ᶠ t in atTop, f 1 t = 1)
    (ha : ∀ a b, ∀ᶠ t in atTop, f (a+b) t = f a t + f b t)
    (hm : ∀ a b, ∀ᶠ t in atTop, f (a*b) t = f a t * f b t)
    (hu : ∀ i j, ∀ᶠ t in atTop, f (U i j) t = U i j) :
    ∀ᶠ t in atTop, frame U (mapAt f A t) := by
  have hU : ∀ᶠ t in atTop, ∀ i j, f (U i j) t = U i j := by
    simpa only [eventually_all] using hu
  filter_upwards [mapProduct f hz ha hm Aᵀ A, hz, ho, hU] with t ht h₀ h₁ htU
  constructor
  · change mapAt f Aᵀ t * mapAt f A t = _
    rw [ht, hA.1]
    ext i j
    simp [mapAt, Matrix.one_apply, apply_ite (fun z => f z t), h₀, h₁]
  · intro i j
    change f (A i (.inl j)) t = _
    rw [hA.2, htU]

private lemma mapSign {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    (f : ℝ → ℕ → ℝ) (hn : ∀ i j, 0 ≤ (A * B) i j)
    (hz : ∀ᶠ t in atTop, f 0 t = 0)
    (ha : ∀ a b, ∀ᶠ t in atTop, f (a+b) t = f a t + f b t)
    (hm : ∀ a b, ∀ᶠ t in atTop, f (a*b) t = f a t * f b t)
    (hp : ∀ a, 0 ≤ a → ∀ᶠ t in atTop, 0 ≤ f a t) :
    ∀ᶠ t in atTop, ∀ i j, 0 ≤ (mapAt f A t * mapAt f B t) i j := by
  simp only [eventually_all]
  intro i j
  filter_upwards [mapProduct f hz ha hm A B, hp _ (hn i j)] with t ht h
  rw [ht]
  exact h

private lemma mapCore {D : Matrix (Fin r) (Fin r) ℝ}
    {A : Matrix (Fin m) (Width r d) ℝ} {B : Matrix (Fin n) (Width r d) ℝ}
    {Q P : Matrix (Width r d) (Width r d) ℝ}
    (f : ℝ → ℕ → ℝ) (h : passes D A B Q P)
    (hz : ∀ᶠ t in atTop, f 0 t = 0)
    (ha : ∀ a b, ∀ᶠ t in atTop, f (a+b) t = f a t + f b t)
    (hm : ∀ a b, ∀ᶠ t in atTop, f (a*b) t = f a t * f b t)
    (hp : ∀ a, 0 ≤ a → ∀ᶠ t in atTop, 0 ≤ f a t)
    (hd : ∀ i j, ∀ᶠ t in atTop, f (D i j) t = D i j) :
    ∀ᶠ t in atTop, passes D (mapAt f A t) (mapAt f B t)
      (mapAt f Q t) (mapAt f P t) := by
  have hD : ∀ᶠ t in atTop, ∀ i j, f (D i j) t = D i j := by
    simpa only [eventually_all] using hd
  filter_upwards [mapProduct f hz ha hm Q P, hz, hD,
    mapSign f h.2.1 hz ha hm hp, mapSign f h.2.2 hz ha hm hp] with t ht h₀ htD hw hh
  refine ⟨?_,hw,hh⟩
  rw [ht,h.1]
  ext (i|i) (j|j) <;> simp [mapAt, htD, h₀]

private lemma eventuallyBox {I J : Type} [Fintype I] [Fintype J]
    {s : Finset ℝ} (f : ℝ → ℕ → ℝ)
    (hf : ∀ a, ∀ᶠ t in atTop, IsAlgebraic (inputField s) (f a t))
    (A : Matrix I J ℝ) :
    ∀ᶠ t in atTop, ∀ᶠ u in atTop, mapAt f A t ∈ boxes I J (pool s u) := by
  have h : ∀ᶠ t in atTop, ∀ i j, IsAlgebraic (inputField s) (f (A i j) t) := by
    simp only [eventually_all]
    exact fun _ _ => hf _
  exact h.mono fun _ ht => inBoxes ht

lemma finiteStage (M : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin r) ℝ} {D : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    {A : Matrix (Fin m) (Width r d) ℝ} {B : Matrix (Fin n) (Width r d) ℝ}
    {Q P : Matrix (Width r d) (Width r d) ℝ}
    (hA : frame U A) (hB : frame V B) (hp : passes D A B Q P) :
    ∃ t, (search d t M U D V).Nonempty := by
  let s := entries M ∪ entries U ∪ entries D ∪ entries V
  obtain ⟨f,hf,halg,ha,hm,hn⟩ := transfer (inputField s)
  have hz := hf 0 (inputField s).zero_mem
  have ho := hf 1 (inputField s).one_mem
  have hU := mapFrame f hA hz ho ha hm fun i j => hf _ (seeds s
    (by simp [s, seedEntry U i j]))
  have hV := mapFrame f hB hz ho ha hm fun i j => hf _ (seeds s
    (by simp [s, seedEntry V i j]))
  have hC := mapCore f hp hz ha hm hn fun i j => hf _ (seeds s
    (by simp [s, seedEntry D i j]))
  obtain ⟨t, htA, htB, htC, ht₁, ht₂, ht₃, ht₄⟩ :=
    (hU.and (hV.and (hC.and ((eventuallyBox f halg A).and ((eventuallyBox f halg B).and
      ((eventuallyBox f halg Q).and (eventuallyBox f halg P))))))).exists
  obtain ⟨u,hu₁,hu₂,hu₃,hu₄⟩ := (ht₁.and (ht₂.and (ht₃.and ht₄))).exists
  refine ⟨u, (mapAt f A t, mapAt f B t, mapAt f Q t, mapAt f P t), ?_⟩
  simp only [search, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨⟨hu₁,htA⟩, ⟨hu₂,htB⟩, hu₃, hu₄⟩,htC⟩

end
end BlindNMF

namespace BlindNMF.Octagon
open Matrix OMA.S_arxiv_2606_25715
open scoped Matrix
noncomputable section

private abbrev s : ℝ := Real.sqrt 2
private abbrev t : ℝ := 1 + s

/-- Cyclic slack matrix in units of the smallest positive slack. -/
def slack : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j =>
  ![0, 0, 1, t, 2+s, 2+s, t, 1] ((i-j : Fin 8))

/-- Three successive signed difference pivots found by blind search.
The left half of the index type stores the first three columns. -/
def left : Matrix (Fin 8) (Width 3 3) ℝ := Matrix.of fun i =>
  Sum.elim
    (!![1,0,t; 0,1,t; 0,t,1; 0,t,0; 0,1,0; 1,0,0; t,0,0; t,0,1] i)
    (!![0,1,0; 0,1,0; 0,0,1; 1,0,1; t,1,0; t,1,0; 1,0,1; 0,0,1] i)

def right : Matrix (Width 3 3) (Fin 8) ℝ := Matrix.fromRows
  !![0,1,s,1,0,0,0,0; 0,0,0,0,0,1,s,1; 0,0,0,1,s,1,0,0]
  !![s,1,0,0,0,0,0,1; 0,0,1,0,0,0,1,0; 1,0,0,0,1,0,0,0]

set_option maxHeartbeats 2600000 in
lemma product : left * right = slack := by
  ext i j
  rw [mul_apply,Fintype.sum_sum_type]
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [left, right, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, slack, Fin.sum_univ_succ, t, Fin.sub_def] <;> nlinarith

lemma nonneg_left (i : Fin 8) (j : Width 3 3) : 0 ≤ left i j := by
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  cases j with
  | inl j => fin_cases i <;> fin_cases j <;> norm_num [left,t] <;> linarith
  | inr j => fin_cases i <;> fin_cases j <;> norm_num [left,t] <;> linarith

lemma nonneg_right (i : Width 3 3) (j : Fin 8) : 0 ≤ right i j := by
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  cases i with
  | inl i => fin_cases i <;> fin_cases j <;> norm_num [right, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  | inr i => fin_cases i <;> fin_cases j <;> norm_num [right, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

end
end BlindNMF.Octagon

namespace BlindNMF.Octagon
open Matrix OMA.S_arxiv_2606_25715
open scoped Matrix
noncomputable section

/-- The normalized constant, cosine and sine columns on the eight vertices. -/
def fourier : Matrix (Fin 8) (Fin 3) ℝ :=
  let a := Real.sqrt 2 / 4
  !![a, 1/2, 0; a, a, a; a, 0, 1/2; a, -a, a;
     a, -1/2, 0; a, -a, -a; a, 0, -1/2; a, a, -a]

/-- In this common basis of both spaces the two-dimensional singular
block is a scalar times a rotation. -/
def block : Matrix (Fin 3) (Fin 3) ℝ :=
  let z := 2 * Real.sqrt 2
  !![8+2*z,0,0; 0,-4-z,z; 0,-z,-4-z]

lemma fourier_orthogonal : fourierᵀ * fourier = 1 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, fourier, Fin.sum_univ_succ] <;> nlinarith

lemma block_unit : IsUnit block := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h : block.det = (8 + 4 * Real.sqrt 2) *
      ((4 + 2 * Real.sqrt 2)^2 + (2 * Real.sqrt 2)^2) := by
    let z := 2 * Real.sqrt 2
    rw [Matrix.det_fin_three]
    change (8+2*z) * (-4-z) * (-4-z) - (8+2*z) * z * (-z) -
      0 * 0 * (-4-z) + 0 * z * 0 + 0 * 0 * (-z) - 0 * (-4-z) * 0 = _
    dsimp [z]
    ring
  rw [h]
  exact ne_of_gt (by positivity)

set_option maxHeartbeats 3800000 in
lemma slack_fourier : slack = fourier * block * fourierᵀ := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h' : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h]
  have hs (i j : Fin 8) : slack i j =
      (![0,0,1,1+Real.sqrt 2,2+Real.sqrt 2,2+Real.sqrt 2,1+Real.sqrt 2,1] : Fin 8 → ℝ)
        (i-j) := rfl
  ext i j
  rw [hs, Fin.sub_def]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, fourier, block, Fin.sum_univ_succ] <;>
    linarith

/-- The blind search terminates on the regular octagon with no premise.
The explicit factors enter the proof of feasibility only. -/
theorem octagon_recovery :
    ∃ t, (search 3 t slack fourier block fourier).Nonempty := by
  obtain ⟨A,B,Q,P,ha,hb,hp⟩ :=
    feasibleFrames (by decide) (by decide) fourier_orthogonal fourier_orthogonal
      block_unit slack_fourier left right product nonneg_left nonneg_right
  exact finiteStage slack ha hb hp

end
end BlindNMF.Octagon

open OMA.S_arxiv_2606_25715

open BlindNMF

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25715.main := by
  intro m n r d M U D V hm hn hu hv hd hM
  constructor
  · rintro ⟨W,H,h,hw,hh⟩
    obtain ⟨A,B,Q,P,ha,hb,hp⟩ := feasibleFrames hm hn hu hv hd hM W H h hw hh
    exact finiteStage M ha hb hp
  · intro t A B Q P hz
    simp only [search, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨⟨_,ha⟩,⟨_,hb⟩,_,_⟩,hp⟩ := hz
    refine ⟨ha,hb,hp,?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A, hp.1, padded D ha hb, hM]
