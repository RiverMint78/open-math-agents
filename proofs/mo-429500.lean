import OMAStatements.S_mo_429500
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Pointwise
open SemidirectProduct OMA.S_mo_429500

namespace PolyGrowth

variable {N G : Type*} [Group N] [Group G] [DecidableEq N] [DecidableEq G]
  {S : Finset N} {T : Finset G} {φ : G →* MulAut N}

private lemma joinWords {x y : N} {m n : ℕ} (hx : x ∈ S ^ m) (hy : y ∈ S ^ n) :
    x * y ∈ S ^ (m + n) := by
  rw [pow_add]
  exact Finset.mul_mem_mul hx hy

private lemma reverseWord (hS : Generators S) {x : N} {n : ℕ} (hx : x ∈ S ^ n) :
    x⁻¹ ∈ S ^ n := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
    rw [mul_inv_rev, pow_succ']
    exact Finset.mul_mem_mul (hS.symm v hv) (ih hu)

private lemma wordMap (f : N →* G) {k : ℕ} (hf : ∀ s ∈ S, f s ∈ T ^ k)
    {x : N} {m : ℕ} (hx : x ∈ S ^ m) : f x ∈ T ^ (m * k) := by
  induction m generalizing x with
  | zero =>
    have : x = 1 := by simpa using hx
    simp [this]
  | succ m ih =>
    rw [pow_succ] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
    rw [map_mul, Nat.succ_mul]
    exact joinWords (ih hu) (hf _ hv)

private lemma embedL {x : N} {n : ℕ} (hx : x ∈ S ^ n) :
    inl x ∈ expanded S T φ ^ n := by
  have h : ∀ s ∈ S, inl s ∈ expanded S T φ ^ 1 :=
    fun s hs => by rw [pow_one]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem inl hs)
  simpa using wordMap inl h hx

private lemma embedR {g : G} {n : ℕ} (hg : g ∈ T ^ n) :
    inr g ∈ expanded S T φ ^ n := by
  have h : ∀ t ∈ T, inr t ∈ expanded S T φ ^ 1 :=
    fun t ht => by rw [pow_one]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem inr ht)
  simpa using wordMap inr h hg

private lemma unitE (φ : G →* MulAut N) (T : Finset G) (hS : Generators S) :
    1 ∈ expanded S T φ :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, hS.unit, map_one _⟩)

private lemma generatorsE (φ : G →* MulAut N) (hS : Generators S) (hT : Generators T) :
    Generators (expanded S T φ) := by
  refine ⟨unitE φ T hS, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with imS | imT
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp imS
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hS.symm s hs, map_inv _ _⟩)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp imT
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hT.symm t ht, map_inv _ _⟩)
  · intro x
    obtain ⟨m, hm⟩ := hS.covers x.left
    obtain ⟨n, hn⟩ := hT.covers x.right
    refine ⟨m + n, ?_⟩
    rw [← inl_left_mul_inr_right x]
    exact joinWords (embedL hm) (embedR hn)

private lemma conjugateWord (hT : Generators T) {n : ℕ}
    {g : G} (hg : g ∈ T ^ n) {s : N} (hs : s ∈ S) :
    inl (φ g s) ∈ expanded S T φ ^ (2 * n + 1) := by
  rw [inl_aut, show 2 * n + 1 = n + 1 + n by omega]
  exact joinWords (joinWords (embedR hg) (embedL (by simpa using hs)))
    (embedR (reverseWord hT hg))

/-- Collecting a word moves each kernel letter by a prefix of its projection. -/
private lemma collect (hS : Generators S) (hT : Generators T) {n L : ℕ}
    (bound : ∀ g ∈ T ^ n, ∀ s ∈ S, φ g s ∈ S ^ L)
    {m : ℕ} (hm : m ≤ n) {x : N ⋊[φ] G} (hx : x ∈ expanded S T φ ^ m) :
    x.left ∈ S ^ (m * L) ∧ x.right ∈ T ^ m := by
  induction m generalizing x with
  | zero =>
    have : x = 1 := by simpa using hx
    simp [this]
  | succ m ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨a,b⟩ := ih (by omega) hy
    have hz' : z.left ∈ S ∧ z.right ∈ T := by
      rcases Finset.mem_union.mp hz with imS | imT
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp imS
        exact ⟨hs, hT.unit⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp imT
        exact ⟨hS.unit, ht⟩
    rw [mul_left, mul_right, Nat.succ_mul, pow_succ T]
    exact ⟨joinWords a (bound _ (Finset.pow_subset_pow_right hT.unit (by omega) b) _ hz'.1),
      Finset.mul_mem_mul b hz'.2⟩

private lemma upper (hS : Generators S) (hT : Generators T)
    (pS : PolynomialGrowth S) (pT : PolynomialGrowth T) (act : PolynomialAction S T φ) :
    PolynomialGrowth (expanded S T φ) := by
  obtain ⟨a, ha⟩ := pS
  obtain ⟨b, hb⟩ := pT
  obtain ⟨d, hd⟩ := act
  refine ⟨(d+1)*a + b, fun n => ?_⟩
  have h : n * (n + 2) ^ d + 2 ≤ (n + 2) ^ (d + 1) := by
    have hi : 0 < (n + 2) ^ d := by positivity
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ ((S ^ (n * (n + 2) ^ d)) ×ˢ (T ^ n)).card :=
      Finset.card_le_card_of_injOn (fun x => (x.left, x.right))
        (fun _ hx => Finset.mem_product.mpr (collect hS hT (hd n) le_rfl hx))
        (fun _ _ _ _ he => SemidirectProduct.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
    _ ≤ ((n + 2) ^ (d + 1)) ^ a * (n + 2) ^ b := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul ((ha _).trans (Nat.pow_le_pow_left h _)) (hb _)
    _ = _ := by rw [← pow_mul, ← pow_add]

omit [DecidableEq G] in
/-- A single action generator increases intrinsic lengths by a bounded factor. -/
private lemma dilation (φ : G →* MulAut N) (T : Finset G) (hS : Generators S) :
    ∃ K : ℕ, ∀ t ∈ T, ∀ s ∈ S, φ t s ∈ S ^ K := by
  choose f hf using hS.covers
  let lengths := (T ×ˢ S).image (fun p => f (φ p.1 p.2))
  obtain ⟨K, hK⟩ := lengths.exists_nat_subset_range
  refine ⟨K, fun t ht s hs => ?_⟩
  have hi : f (φ t s) ∈ lengths :=
    Finset.mem_image.mpr ⟨(t,s), Finset.mem_product.mpr ⟨ht,hs⟩, rfl⟩
  exact Finset.pow_subset_pow_right hS.unit (Finset.mem_range.mp (hK hi)).le (hf _)

/-- Locate the first crossing of an intrinsic length threshold along the orbit. -/
private lemma crossing (hS : Generators S) (hT : Generators T)
    {K L n : ℕ} (step : ∀ t ∈ T, ∀ s ∈ S, φ t s ∈ S ^ K) (pos : 1 ≤ L)
    {g : G} {s : N} (hg : g ∈ T ^ n) (hs : s ∈ S) (far : φ g s ∉ S ^ L) :
    ∃ u ∈ T ^ n, φ u s ∉ S ^ L ∧ φ u s ∈ S ^ (L * K) := by
  induction n generalizing g with
  | zero =>
    have h : g = 1 := by simpa using hg
    exact (far (Finset.pow_subset_pow_right hS.unit pos (by simpa [h] using hs))).elim
  | succ n ih =>
    rw [pow_succ'] at hg
    obtain ⟨t, ht, u, hu, rfl⟩ := Finset.mem_mul.mp hg
    by_cases h : φ u s ∈ S ^ L
    · refine ⟨t * u, by rw [pow_succ']; exact Finset.mul_mem_mul ht hu, far, ?_⟩
      rw [map_mul, MulAut.mul_apply]
      exact wordMap (φ t).toMonoidHom (step _ ht) h
    · obtain ⟨v, hv, a, b⟩ := ih hu h
      exact ⟨v, Finset.pow_subset_pow_right hT.unit (Nat.le_succ n) hv, a, b⟩

/-- Double a packing by translating beyond twice its intrinsic radius. -/
private lemma doublePacking (hS : Generators S) {r a b c : ℕ}
    {F : Finset N} (small : ∀ y ∈ F, y ∈ S ^ r ∧ inl y ∈ expanded S T φ ^ a)
    {x : N} (far : x ∉ S ^ (2 * r)) (near : x ∈ S ^ b)
    (cheap : inl x ∈ expanded S T φ ^ c) :
    ∃ D : Finset N, D.card = F.card * 2 ∧
      ∀ y ∈ D, y ∈ S ^ (b+r) ∧ inl y ∈ expanded S T φ ^ (c+a) := by
  let f : N → N := fun y => x * y
  have hd : Disjoint F (F.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz him
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
    apply far
    have h := joinWords (small _ hz).1 (reverseWord hS (small _ hy).1)
    simpa [f, two_mul] using h
  refine ⟨F ∪ F.image f, ?_, ?_⟩
  · have hi : Function.Injective f := fun _ _ h => mul_left_cancel h
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi, mul_two]
  · intro z hz
    rcases Finset.mem_union.mp hz with hz' | him
    · exact ⟨Finset.pow_subset_pow_right hS.unit (Nat.le_add_left _ _) (small _ hz').1,
        Finset.pow_subset_pow_right (unitE φ T hS) (Nat.le_add_left _ _) (small _ hz').2⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
      refine ⟨joinWords near (small _ hy).1, ?_⟩
      dsimp [f]
      rw [map_mul]
      exact joinWords cheap (small _ hy).2

/-- Crossing k geometric scales gives at least 2^k distinct short elements. -/
private lemma packing (hS : Generators S) (hT : Generators T)
    {K : ℕ} (step : ∀ t ∈ T, ∀ s ∈ S, φ t s ∈ S ^ K)
    {n k : ℕ} {g : G} {s : N} (hg : g ∈ T ^ n) (hs : s ∈ S)
    (far : φ g s ∉ S ^ ((2 * K + 1) ^ k)) :
    ∃ F : Finset N, F.card = 2 ^ k ∧
      ∀ y ∈ F, y ∈ S ^ ((2 * K + 1) ^ k) ∧ inl y ∈ expanded S T φ ^ (n * (2*n+1)) := by
  induction k generalizing n g with
  | zero =>
    refine ⟨{1}, by simp, ?_⟩
    intro y hy
    have : y = 1 := Finset.mem_singleton.mp hy
    rw [this, map_one]
    exact ⟨Finset.one_mem_pow hS.unit, Finset.one_mem_pow (unitE φ T hS)⟩
  | succ k ih =>
    let r := (2 * K + 1) ^ k
    have pos : 1 ≤ r := Nat.one_le_pow _ _ (by omega)
    have scale : (2 * K + 1) ^ (k+1) = 2 * r * K + r := by
      dsimp [r]
      rw [pow_succ]
      ring
    rw [scale] at far ⊢
    cases n with
    | zero =>
      have h : g = 1 := by simpa using hg
      exact (far (Finset.pow_subset_pow_right hS.unit (show 1 ≤ 2*r*K+r by omega)
        (by simpa [h] using hs))).elim
    | succ n =>
      rw [pow_succ'] at hg
      obtain ⟨t, ht, u, hu, rfl⟩ := Finset.mem_mul.mp hg
      have hu' : φ u s ∉ S ^ (2 * r) := by
        intro h
        apply far
        rw [map_mul, MulAut.mul_apply]
        exact Finset.pow_subset_pow_right hS.unit (Nat.le_add_right _ _)
          (wordMap (φ t).toMonoidHom (step _ ht) h)
      obtain ⟨F, hc, hF⟩ := ih hu
        (fun hj => hu' (Finset.pow_subset_pow_right hS.unit (show r ≤ 2*r by omega) hj))
      obtain ⟨v, hv, hfar, hnear⟩ := crossing hS hT step (by omega) hu hs hu'
      obtain ⟨D, hD, hY⟩ := doublePacking hS hF hfar hnear (conjugateWord hT hv hs)
      refine ⟨D, by rw [hD, hc, pow_succ], ?_⟩
      intro y hy
      refine ⟨(hY y hy).1, Finset.pow_subset_pow_right (unitE φ T hS) ?_ (hY y hy).2⟩
      nlinarith

private lemma lower (hS : Generators S) (hT : Generators T)
    (growth : PolynomialGrowth (expanded S T φ)) : PolynomialAction S T φ := by
  obtain ⟨d, hd⟩ := growth
  obtain ⟨K, step⟩ := dilation φ T hS
  let B := 2 * K + 1
  refine ⟨(3 * d + 1) * B, ?_⟩
  intro n g hg s hs
  let R := n * (2 * n + 1) + 2
  let k := Nat.log 2 (R ^ d) + 1
  have hR : R ≤ (n + 2) ^ 3 := by
    dsimp [R]
    nlinarith [Nat.zero_le (n ^ 3)]
  have hk : 2 ^ k ≤ (n + 2) ^ (3 * d + 1) := by
    rw [pow_succ (n + 2), pow_mul, pow_succ 2]
    have h : R ^ d ≠ 0 := by dsimp [R]; positivity
    exact Nat.mul_le_mul ((Nat.pow_log_le_self 2 h).trans (Nat.pow_le_pow_left hR d)) (by omega)
  have hi : B ^ k ≤ (n + 2) ^ ((3 * d + 1) * B) := by
    rw [pow_mul]
    calc
      _ ≤ (2 ^ B) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2 ^ k) ^ B := pow_right_comm _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hk B
  apply Finset.pow_subset_pow_right hS.unit hi
  by_contra far
  obtain ⟨F, hc, hF⟩ := packing hS hT step hg hs far
  have hcard : F.card ≤ (expanded S T φ ^ (n * (2 * n + 1))).card :=
    Finset.card_le_card_of_injOn inl (fun y hy => (hF y hy).2) inl_injective.injOn
  rw [hc] at hcard
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (R ^ d)).not_ge (hcard.trans (hd _))

lemma criterion (φ : G →* MulAut N) (hS : Generators S) (hT : Generators T) :
    Generators (expanded S T φ) ∧
    (PolynomialGrowth (expanded S T φ) ↔
      PolynomialGrowth S ∧ PolynomialGrowth T ∧ PolynomialAction S T φ) := by
  refine ⟨generatorsE φ hS hT, ?_, fun ⟨a,b,c⟩ => upper hS hT a b c⟩
  intro p
  have act := lower hS hT p
  obtain ⟨d, hd⟩ := p
  refine ⟨⟨d, fun n => ?_⟩, ⟨d, fun n => ?_⟩, act⟩
  · exact (Finset.card_le_card_of_injOn inl (fun _ h => embedL h)
      inl_injective.injOn).trans (hd n)
  · exact (Finset.card_le_card_of_injOn inr (fun _ h => embedR h)
      inr_injective.injOn).trans (hd n)

open Multiplicative

private lemma stepChar (x : Multiplicative ℤ) :
    x ∈ steps ↔ x.toAdd.natAbs ≤ 1 := by
  simp only [steps, Finset.mem_insert, Finset.mem_singleton, ← toAdd.injective.eq_iff]
  change (x.toAdd = 0 ∨ x.toAdd = 1 ∨ x.toAdd = -1) ↔ _
  omega

private lemma ballChar (n : ℕ) (x : Multiplicative ℤ) :
    x ∈ steps ^ n ↔ x.toAdd.natAbs ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Finset.mem_one, ← toAdd.injective.eq_iff]
    change (x.toAdd = 0) ↔ _
    omega
  | succ n ih =>
    rw [pow_succ, Finset.mem_mul]
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      change (y.toAdd + z.toAdd).natAbs ≤ _
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((ih y).mp hy) ((stepChar z).mp hz))
    · intro hx
      let i : ℤ := if 0 < x.toAdd then 1 else if x.toAdd < 0 then -1 else 0
      refine ⟨ofAdd (x.toAdd - i), (ih _).mpr ?_, ofAdd i, (stepChar _).mpr ?_, ?_⟩
      · change (x.toAdd - i).natAbs ≤ n
        dsimp [i]
        split_ifs <;> omega
      · change i.natAbs ≤ 1
        dsimp [i]
        split_ifs <;> omega
      · apply toAdd.injective
        change x.toAdd - i + i = x.toAdd
        omega

lemma cyclic : Generators steps ∧ PolynomialGrowth steps := by
  refine ⟨⟨by simp [steps], ?_, fun x => ⟨_, (ballChar _ x).mpr le_rfl⟩⟩, ⟨2, fun n => ?_⟩⟩
  · intro x hx
    apply (stepChar _).mpr
    change (-x.toAdd).natAbs ≤ 1
    rw [Int.natAbs_neg]
    exact (stepChar _).mp hx
  · let f : Multiplicative ℤ → ℕ := fun x => (x.toAdd + n).toNat
    calc
      _ ≤ (Finset.range (2*n+1)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro x hx
          have h := (ballChar _ _).mp hx
          apply Finset.mem_range.mpr
          dsimp [f]
          omega
        · intro x hx y hy he
          have h := (ballChar _ _).mp hx
          have h' := (ballChar _ _).mp hy
          dsimp [f] at he
          apply toAdd.injective
          omega
      _ ≤ _ := by rw [Finset.card_range]; nlinarith

lemma towerCriterion {H : Type} [Group H] [DecidableEq H] {A : Finset H} {P : Prop}
    (t : Tower H A P) : Generators A ∧ (PolynomialGrowth A ↔ P) := by
  induction t with
  | base => exact ⟨cyclic.1, iff_true_intro cyclic.2⟩
  | extend φ _ ih =>
    obtain ⟨h, e⟩ := criterion φ ih.1 cyclic.1
    rw [ih.2, iff_true_intro cyclic.2, true_and] at e
    exact ⟨h, e⟩

end PolyGrowth

theorem OMA.solution : type_of% @OMA.S_mo_429500.main := by
  constructor
  · intro N G _ _ _ _ S T φ hS hT
    exact PolyGrowth.criterion φ hS hT
  · intro H _ _ A P t
    exact PolyGrowth.towerCriterion t
