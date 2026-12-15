import OMAReductions.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H1_R1

/-! # Large C7 codes have a projection dense in every product of edges

A code of cardinality above twice (33/10)^n admits one common floor(n/26)-set
of coordinates on which every prescribed product of edges contains at least
(5/2)^n projected words, counted with multiplicity.

Expand words by the disjoint binary cubes anchored at them. The projection
recurrence is a weighted form of the Karpovsky–Milman bound (M. G. Karpovsky
and V. D. Milman, On subspaces contained in subsets of finite homogeneous
spaces, Discrete Mathematics 22, 1978). The cube interpretation is standard
for cycle powers, see also Casey-allard/shannon, ShannonC7/StructuralBounds.lean.
For the exponential multiplicity conclusion, delete one light box per
coordinate set. A binomial estimate controls all deletions simultaneously,
while the remaining code is bounded by the projection recurrence. -/

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped Classical

namespace SevenBoxes

def Covers {n : ℕ} (A : Finset (Fin n → Fin 7)) (k : ℕ) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧
    ∀ f : Fin n → Fin 7, ∃ x ∈ A, ∀ i ∈ I, x i = f i

/-- Project off the first coordinate. Ordinary fibers cost at most six words,
and the extra word can occur only above a fully extended tail. -/
lemma tail_count {n : ℕ} (A : Finset (Fin (n+1) → Fin 7)) :
    let tail := fun x : Fin (n+1) → Fin 7 => fun i : Fin n => x i.succ
    let B := A.image tail
    A.card ≤ 6 * B.card + (B.filter (fun y => ∀ a : Fin 7, Fin.cons a y ∈ A)).card := by
  intro tail B
  let full := fun y : Fin n → Fin 7 => ∀ a : Fin 7, Fin.cons a y ∈ A
  have hpoint : ∀ y ∈ B, (A.filter fun x => tail x = y).card ≤
      6 + if full y then 1 else 0 := by
    intro y _
    let T := (univ : Finset (Fin 7)).filter (fun a => Fin.cons a y ∈ A)
    have hinj : (A.filter fun x => tail x = y).card ≤ T.card := by
      apply card_le_card_of_injOn (fun x => x 0)
      · intro x hx
        obtain ⟨hxA,hxy⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change tail x = y at hxy
        subst y
        exact (Fin.cons_self_tail x).symm ▸ hxA
      · intro x hx z hz hxz
        have he : tail x = tail z := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
        calc
          x = Fin.cons (x 0) (tail x) := (Fin.cons_self_tail x).symm
          _ = Fin.cons (z 0) (tail z) := by change x 0 = z 0 at hxz; rw [he, hxz]
          _ = z := Fin.cons_self_tail z
    have hall : ((univ : Finset (Fin 7))).card = 7 := by simp
    split
    · have h := card_le_card (show T ⊆ univ from subset_univ _)
      omega
    · rename_i hfalse
      have hne : T ≠ univ := by
        intro h
        apply hfalse
        intro a
        exact (mem_filter.mp (show a ∈ T from h.symm ▸ mem_univ _)).2
      have := card_lt_card (show T ⊂ univ from ssubset_of_subset_of_ne (subset_univ _) hne)
      omega
  calc
    A.card = ∑ y ∈ B, (A.filter fun x => tail x = y).card := card_eq_sum_card_image tail A
    _ ≤ ∑ y ∈ B, (6 + if full y then 1 else 0) := sum_le_sum hpoint
    _ = _ := by rw [sum_add_distrib, sum_const, ← sum_filter]; simp [full, mul_comm]

/-- Exponential form of the Karpovsky–Milman projection bound.
Weight one full branch by 1/4 at each step. -/
lemma km : ∀ n k : ℕ, ∀ A : Finset (Fin n → Fin 7), ¬ Covers A k →
    4^n * A.card ≤ 25^n * 4^k := by
  intro n
  induction n with
  | zero =>
    intro k A _
    have h : A.card ≤ 1 := by simpa using (card_le_univ A)
    simpa using h.trans (show 1 ≤ 4^k by exact Nat.one_le_pow k 4 (by decide))
  | succ n ih =>
    intro k A h
    cases k with
    | zero =>
      have e : A = ∅ := by
        by_contra he
        obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
        exact h ⟨∅,by simp,fun f => ⟨x,hx,by simp⟩⟩
      simp [e]
    | succ k =>
      let tail := fun x : Fin (n+1) → Fin 7 => fun i : Fin n => x i.succ
      let B := A.image tail
      let D := B.filter (fun y => ∀ a : Fin 7, Fin.cons a y ∈ A)
      have hB : ¬ Covers B (k+1) := by
        rintro ⟨I,hI,hw⟩
        refine h ⟨I.image Fin.succ, ?_, ?_⟩
        · rw [card_image_of_injective _ (Fin.succ_injective _), hI]
        · intro f
          obtain ⟨y,hy,he⟩ := hw (tail f)
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          refine ⟨x,hx,?_⟩
          intro i hi
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          exact he j hj
      have hD : ¬ Covers D k := by
        rintro ⟨I,hI,hw⟩
        refine h ⟨insert 0 (I.image Fin.succ), ?_, ?_⟩
        · have hn : (0 : Fin (n+1)) ∉ I.image Fin.succ := by simp
          rw [card_insert_of_notMem hn, card_image_of_injective _ (Fin.succ_injective _), hI]
        · intro f
          obtain ⟨y,hy,he⟩ := hw (tail f)
          refine ⟨Fin.cons (f 0) y, (mem_filter.mp hy).2 (f 0), ?_⟩
          intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · simp
          · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
            rw [Fin.cons_succ]
            exact he j hj
      have hcount : A.card ≤ 6 * B.card + D.card := tail_count A
      have hone := Nat.mul_le_mul_left (4^(n+1)) hcount
      have htwo := ih (k+1) B hB
      have hthree := ih k D hD
      rw [pow_succ] at htwo
      rw [pow_succ] at hone
      rw [pow_succ,pow_succ,pow_succ]
      linarith only [hone, htwo, hthree]

/-- Unit cubes in the cyclic alphabet. -/
def grow {n : ℕ} (p : (Fin n → Fin 7) × (Fin n → Bool)) : Fin n → Fin 7 :=
  fun i => if p.2 i then p.1 i + 1 else p.1 i

def spread {n : ℕ} (C : Finset (Fin n → Fin 7)) :=
  (C ×ˢ (univ : Finset (Fin n → Bool))).image grow

/-- The independent set condition is precisely what prevents two binary
expansions at distinct codewords from agreeing everywhere. -/
lemma spread_card {n : ℕ} (C : Finset (Fin n → Fin 7))
    (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _)) :
    (spread C).card = C.card * 2^n := by
  have pair : ∀ a b : Fin 7, ∀ s t : Bool,
      (if s then a + 1 else a) = (if t then b + 1 else b) →
      (a = b ∨ (cycleGraph 7).Adj a b) ∧ (a = b → s = t) := by decide
  unfold spread
  rw [card_image_of_injOn]
  · simp
  · rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
    have hpoint := fun i => pair (x i) (y i) (s i) (t i) (congrFun he i)
    have hxy : x = y := by
      by_contra h
      exact hi (mem_product.mp hx).1 (mem_product.mp hy).1 h ⟨h,fun i => (hpoint i).1⟩
    have hst : s = t := funext fun i => (hpoint i).2 (congrFun hxy i)
    rw [hxy,hst]

lemma thin_bound {n k : ℕ} (C : Finset (Fin n → Fin 7))
    (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _))
    (h : ¬ Covers (spread C) k) :
    (C.card : ℝ) ≤ (25 / 8 : ℝ)^n * 4^k := by
  have hkm := km n k _ h
  rw [spread_card C hi] at hkm
  have hr : (4:ℝ)^n * (C.card * 2^n) ≤ 25^n * 4^k := by exact_mod_cast hkm
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [show (8:ℝ) = 4 * 2 by norm_num, mul_pow]
  linarith only [hr]

lemma layer_cost (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (5 / 4 : ℝ)^n * 4^k := by
  have hone : (1 / 4 : ℝ)^k * 1^(n-k) * n.choose k ≤ (1/4 + 1 : ℝ)^n := by
    rw [add_pow]
    exact single_le_sum (f := fun j => (1 / 4 : ℝ)^j * 1^(n-j) * n.choose j)
      (fun j _ => by positivity) (mem_range.mpr (by omega : k < n + 1))
  rw [one_pow, mul_one, one_div,inv_pow, inv_mul_le_iff₀ (by positivity)] at hone
  rw [mul_comm]
  rw [show (5/4 : ℝ) = 4⁻¹ + 1 by norm_num]
  exact hone

/-- Choosing a single small box at each k-set and removing those words
costs no more than the bound for the remaining family. -/
lemma robust {n k : ℕ} (C : Finset (Fin n → Fin 7))
    (hk : k ≤ n)
    (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _))
    (hbig : 2 * ((25 / 8 : ℝ)^n * 4^k) < C.card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ f : Fin n → Fin 7, (5 / 2 : ℝ)^n ≤
        ((C.filter (fun x => ∀ i ∈ I, f i = x i ∨ f i = x i + 1)).card : ℝ) := by
  by_contra! h
  let K := powersetCard k (univ : Finset (Fin n))
  let cell := fun (I : Finset (Fin n)) (f : Fin n → Fin 7) =>
    C.filter (fun x => ∀ i ∈ I, f i = x i ∨ f i = x i + 1)
  have hs : ∀ I : Finset (Fin n), ∃ f, I ∈ K → ((cell I f).card : ℝ) < (5/2 : ℝ)^n := by
    intro I
    by_cases e : I ∈ K
    · obtain ⟨f,hf⟩ := h I (mem_powersetCard.mp e).2
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => 0,fun he => (e he).elim⟩
  choose f hf using hs
  let Z := K.biUnion (fun I => cell I (f I))
  have hz : (Z.card : ℝ) ≤ (25 / 8 : ℝ)^n * 4^k := by
    have hu : Z.card ≤ ∑ I ∈ K, (cell I (f I)).card := card_biUnion_le
    calc
      (Z.card : ℝ) ≤ ∑ I ∈ K, ((cell I (f I)).card : ℝ) := by exact_mod_cast hu
      _ ≤ ∑ _I ∈ K, (5/2 : ℝ)^n := sum_le_sum (fun i hi => (hf i hi).le)
      _ = (n.choose k : ℝ) * (5/2 : ℝ)^n := by simp [K, card_powersetCard]
      _ ≤ ((5/4 : ℝ)^n * 4^k) * (5/2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right (layer_cost n k hk) (by positivity)
      _ = (25 / 8 : ℝ)^n * 4^k := by
        rw [show (25/8 : ℝ) = (5/4)*(5/2) by norm_num, mul_pow]
        ring
  have hthin : ¬ Covers (spread (C \ Z)) k := by
    rintro ⟨I,hI,hw⟩
    have hiK : I ∈ K := mem_powersetCard.mpr ⟨subset_univ _,hI⟩
    obtain ⟨y,hy,he⟩ := hw (f I)
    obtain ⟨⟨x,t⟩,hxt,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hxZ⟩ := mem_sdiff.mp (mem_product.mp hxt).1
    apply hxZ
    refine mem_biUnion.mpr ⟨I,hiK,mem_filter.mpr ⟨hx,?_⟩⟩
    intro i hi
    rw [← he i hi]
    simp only [grow]
    split <;> simp
  have hsmall := thin_bound (C \ Z) (fun _ hx _ hy =>
    hi (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1) hthin
  have hcard : C.card ≤ (C \ Z).card + Z.card := by
    rw [card_sdiff]
    have := card_le_card (inter_subset_left (s₁ := Z) (s₂ := C))
    omega
  have hreal : (C.card : ℝ) ≤ ((C \ Z).card : ℝ) + Z.card := by exact_mod_cast hcard
  linarith only [hz,hsmall,hbig,hreal]

lemma scale (n : ℕ) : (25 / 8 : ℝ)^n * 4^(n/26) ≤ (33/10 : ℝ)^n := by
  have h : 4 * (25/8 : ℝ)^26 ≤ (33/10 : ℝ)^26 := by norm_num
  have hbase : (25 / 8 : ℝ) ≤ 33 / 10 := by norm_num
  let k := n / 26
  let r := n % 26
  have hn : n = 26 * k + r := (Nat.div_add_mod n 26).symm
  calc
    (25 / 8 : ℝ)^n * 4^k = (4 * (25 / 8 : ℝ)^26)^k * (25/8)^r := by
      conv_lhs => lhs; rw [hn,pow_add,pow_mul]
      rw [mul_pow]
      ring
    _ ≤ ((33 / 10 : ℝ)^26)^k * (33/10)^r :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h k)
        (pow_le_pow_left₀ (by positivity) hbase r) (by positivity) (by positivity)
    _ = (33/10 : ℝ)^n := by rw [← pow_mul, ← pow_add, ← hn]

end SevenBoxes

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n C hi hbig
  apply SevenBoxes.robust C (Nat.div_le_self n 26) hi
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (SevenBoxes.scale n) (by norm_num)) hbig
