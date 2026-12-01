import OMAReductions.R_Erdos67_erdos_67_R2
import Mathlib.Combinatorics.Hindman
import Mathlib.Topology.Algebra.Semigroup

/-!
Proof of hypothesis H1 of reduction Erdos67.erdos_67.R2 via idempotent ultrafilters on PNat.
Credit: @RiverMint78
-/

namespace Erdos67R2H1Proof

open Filter

private lemma sum_Icc_one_one (g : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 1, g k = g 1 := by
  simp

private lemma sum_Icc_one_succ (g : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), g k = (∑ k ∈ Finset.Icc 1 m, g k) + g (m + 1) :=
  Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) g

private lemma finset_eventually_all {α β : Type*} [DecidableEq α] (l : Filter β)
    (s : Finset α) (p : α → β → Prop) (h : ∀ a ∈ s, ∀ᶠ x in l, p a x) :
    ∀ᶠ x in l, ∀ a ∈ s, p a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    filter_upwards [ha, hs] with x hxa hxs b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hxa
    · exact hxs b hbs

private lemma two_le_discrepancy (f : ℕ → Bool) (C : ℝ)
    (hf : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1)| ≤ C) :
    2 ≤ C := by
  by_contra hC
  have hC' : C < 2 := lt_of_not_ge hC
  let v : ℕ → ℤ := fun n => if f n then 1 else -1
  have hv_cast (n : ℕ) : ((v n : ℤ) : ℝ) = if f n then (1 : ℝ) else -1 := by
    dsimp [v]; split_ifs <;> norm_num
  have hv_pm (n : ℕ) : v n = 1 ∨ v n = -1 := by
    dsimp [v]; split_ifs <;> omega
  have hZ (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
      -1 ≤ ∑ k ∈ Finset.Icc 1 m, v (k * d) ∧ ∑ k ∈ Finset.Icc 1 m, v (k * d) ≤ 1 := by
    have hR := (hf d m hd hm).trans_lt hC'
    have hEq : (∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1)) =
        ((∑ k ∈ Finset.Icc 1 m, v (k * d) : ℤ) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ => (hv_cast (k * d)).symm
    rw [hEq] at hR
    have hlt : |∑ k ∈ Finset.Icc 1 m, v (k * d)| < (2 : ℤ) := by exact_mod_cast hR
    obtain ⟨hl, hu⟩ := abs_lt.mp hlt
    omega
  have s1_2 := hZ 1 2 (by omega) (by omega)
  have s2_2 := hZ 2 2 (by omega) (by omega)
  have s1_4 := hZ 1 4 (by omega) (by omega)
  have s3_2 := hZ 3 2 (by omega) (by omega)
  have s1_6 := hZ 1 6 (by omega) (by omega)
  have s4_2 := hZ 4 2 (by omega) (by omega)
  have s1_8 := hZ 1 8 (by omega) (by omega)
  have s6_2 := hZ 6 2 (by omega) (by omega)
  have s3_4 := hZ 3 4 (by omega) (by omega)
  have s5_2 := hZ 5 2 (by omega) (by omega)
  have s1_10 := hZ 1 10 (by omega) (by omega)
  simp only [sum_Icc_one_succ, sum_Icc_one_one] at s1_2 s2_2 s1_4 s3_2 s1_6 s4_2 s1_8 s6_2 s3_4 s5_2 s1_10
  norm_num at s1_2 s2_2 s1_4 s3_2 s1_6 s4_2 s1_8 s6_2 s3_4 s5_2 s1_10
  have p1 := hv_pm 1; have p2 := hv_pm 2; have p3 := hv_pm 3; have p4 := hv_pm 4
  have p5 := hv_pm 5; have p6 := hv_pm 6; have p7 := hv_pm 7; have p8 := hv_pm 8
  have p9 := hv_pm 9; have p10 := hv_pm 10; have p12 := hv_pm 12
  omega

private def divSet (k : ℕ) : Set ℕ+ :=
  {x : ℕ+ | 2 * (k + 1).factorial ∣ (x : ℕ)}

private lemma divSet_antitone {k : ℕ} : divSet (k + 1) ⊆ divSet k := by
  intro x hx
  exact (Nat.mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial (Nat.le_succ (k + 1)))).trans hx

private lemma exists_divisible_idempotent :
    ∃ U : Ultrafilter ℕ+,
      (letI : Mul (Ultrafilter ℕ+) := Ultrafilter.mul; U * U = U) ∧
      ∀ k : ℕ, divSet k ∈ U := by
  let _ : Semigroup (Ultrafilter ℕ+) := Ultrafilter.semigroup
  let S : Set (Ultrafilter ℕ+) := ⋂ k : ℕ, {U : Ultrafilter ℕ+ | divSet k ∈ U}
  have hS_nonempty : S.Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro k U hU
      exact mem_of_superset hU divSet_antitone
    · intro k
      exact ⟨pure ⟨2 * (k + 1).factorial, Nat.mul_pos (by omega) (Nat.factorial_pos _)⟩,
        mem_pure.mpr (dvd_refl _)⟩
    · exact (ultrafilter_isClosed_basic (divSet 0)).isCompact
    · intro k
      exact ultrafilter_isClosed_basic (divSet k)
  have hS_compact : IsCompact S :=
    (isClosed_iInter fun k => ultrafilter_isClosed_basic (divSet k)).isCompact
  have hS_mul : ∀ U ∈ S, ∀ V ∈ S, U * V ∈ S := by
    intro U hU V hV
    rw [Set.mem_iInter] at hU hV ⊢
    intro k
    change ∀ᶠ x in ↑(U * V), x ∈ divSet k
    rw [Ultrafilter.eventually_mul]
    refine Filter.Eventually.of_forall fun a => ?_
    filter_upwards [hV k] with b hb
    change 2 * (k + 1).factorial ∣ ((a * b : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    exact dvd_mul_of_dvd_right hb (a : ℕ)
  obtain ⟨U, hUS, hU_idem⟩ :=
    exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left S hS_nonempty hS_compact hS_mul
  exact ⟨U, hU_idem, fun k => Set.mem_iInter.mp hUS k⟩

private lemma eventually_dvd_and_ge (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (D M : ℕ) (hD : 0 < D) :
    ∀ᶠ x : ℕ+ in (U : Filter ℕ+), D ∣ (x : ℕ) ∧ M ≤ (x : ℕ) := by
  filter_upwards [hU (D + M)] with x hx
  have hdiv : 2 * (D + M + 1).factorial ∣ (x : ℕ) := hx
  have hdD : D ∣ (D + M + 1).factorial := Nat.dvd_factorial hD (by omega)
  have h1 : D + M + 1 ∣ (D + M + 1).factorial := Nat.dvd_factorial (by omega) (le_refl _)
  have hge1 : D + M + 1 ≤ (D + M + 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) h1
  have hge2 : 2 * (D + M + 1).factorial ≤ (x : ℕ) :=
    Nat.le_of_dvd x.pos hdiv
  refine ⟨(hdD.trans (dvd_mul_left _ 2)).trans hdiv, by omega⟩

private noncomputable def limitBool (U : Ultrafilter ℕ+) (f : ℕ → Bool) (n : ℕ) : Bool :=
  open Classical in decide ({x : ℕ+ | f (n * (x : ℕ)) = true} ∈ U)

private lemma eventually_eq_limitBool (U : Ultrafilter ℕ+) (f : ℕ → Bool) (n : ℕ) :
    ∀ᶠ x : ℕ+ in (U : Filter ℕ+), f (n * (x : ℕ)) = limitBool U f n := by
  classical
  by_cases h : {x : ℕ+ | f (n * (x : ℕ)) = true} ∈ U
  · have hb : limitBool U f n = true := by simp [limitBool, h]
    rw [hb]
    exact h
  · have hb : limitBool U f n = false := by simp [limitBool, h]
    rw [hb]
    have hc : ({x : ℕ+ | f (n * (x : ℕ)) = true})ᶜ ∈ U :=
      Ultrafilter.compl_mem_iff_notMem.mpr h
    filter_upwards [hc] with x hx
    change ¬ (f (n * (x : ℕ)) = true) at hx
    cases hfx : f (n * (x : ℕ)) <;> simp_all

private lemma eventually_limitBool_mul (U : Ultrafilter ℕ+)
    (hU_idem : (letI : Mul (Ultrafilter ℕ+) := Ultrafilter.mul; U * U = U))
    (f : ℕ → Bool) (n : ℕ) :
    ∀ᶠ a : ℕ+ in (U : Filter ℕ+), limitBool U f (n * (a : ℕ)) = limitBool U f n := by
  let _ : Mul (Ultrafilter ℕ+) := Ultrafilter.mul
  have h1 : ∀ᶠ x : ℕ+ in ↑(U * U), f (n * (x : ℕ)) = limitBool U f n := by
    rw [hU_idem]
    exact eventually_eq_limitBool U f n
  rw [Ultrafilter.eventually_mul] at h1
  filter_upwards [h1] with a ha
  have ha' : ∀ᶠ b : ℕ+ in (U : Filter ℕ+), f ((n * (a : ℕ)) * (b : ℕ)) = limitBool U f n := by
    filter_upwards [ha] with b hb
    simpa [PNat.mul_coe, mul_assoc] using hb
  have hb' := eventually_eq_limitBool U f (n * (a : ℕ))
  obtain ⟨b, hb1, hb2⟩ := (ha'.and hb').exists
  exact hb2.symm.trans hb1

private noncomputable def normLimit (U : Ultrafilter ℕ+) (f : ℕ → Bool) (n : ℕ) : Bool :=
  if limitBool U f 1 then limitBool U f n else !(limitBool U f n)

private lemma normLimit_one (U : Ultrafilter ℕ+) (f : ℕ → Bool) :
    normLimit U f 1 = true := by
  unfold normLimit
  cases limitBool U f 1 <;> rfl

private lemma eventually_normLimit_mul (U : Ultrafilter ℕ+)
    (hU_idem : (letI : Mul (Ultrafilter ℕ+) := Ultrafilter.mul; U * U = U))
    (f : ℕ → Bool) (n : ℕ) :
    ∀ᶠ a : ℕ+ in (U : Filter ℕ+), normLimit U f (n * (a : ℕ)) = normLimit U f n := by
  filter_upwards [eventually_limitBool_mul U hU_idem f n] with a ha
  simp [normLimit, ha]

private lemma normLimit_bound (U : Ultrafilter ℕ+) (f : ℕ → Bool) (C : ℝ)
    (hf : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1)| ≤ C) :
    ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if normLimit U f (k * d) then (1 : ℝ) else -1)| ≤ C := by
  intro d m hd hm
  have hev : ∀ᶠ x : ℕ+ in (U : Filter ℕ+),
      ∀ k ∈ Finset.Icc 1 m, f (k * d * (x : ℕ)) = limitBool U f (k * d) :=
    finset_eventually_all (U : Filter ℕ+) (Finset.Icc 1 m) _
      fun k _ => eventually_eq_limitBool U f (k * d)
  obtain ⟨x, hx⟩ := hev.exists
  have hdx : 0 < d * (x : ℕ) := Nat.mul_pos hd x.pos
  cases h1 : limitBool U f 1
  · have hsum : (∑ k ∈ Finset.Icc 1 m, (if normLimit U f (k * d) then (1 : ℝ) else -1)) =
        -(∑ k ∈ Finset.Icc 1 m, (if f (k * (d * (x : ℕ))) then (1 : ℝ) else -1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hxk := hx k hk
      rw [mul_assoc] at hxk
      simp only [normLimit, h1, Bool.false_eq_true, ↓reduceIte, ← hxk]
      cases f (k * (d * (x : ℕ))) <;> norm_num
    rw [hsum, abs_neg]
    exact hf (d * (x : ℕ)) m hdx hm
  · have hsum : (∑ k ∈ Finset.Icc 1 m, (if normLimit U f (k * d) then (1 : ℝ) else -1)) =
        (∑ k ∈ Finset.Icc 1 m, (if f (k * (d * (x : ℕ))) then (1 : ℝ) else -1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hxk := hx k hk
      rw [mul_assoc] at hxk
      simp only [normLimit, h1, ↓reduceIte, ← hxk]
    rw [hsum]
    exact hf (d * (x : ℕ)) m hdx hm

section SequenceBuilder

private noncomputable def targetsOf (F : Finset ℕ) (j : ℕ) (prev : ℕ → ℕ) : Finset ℕ :=
  let baseSet := F ∪ Finset.range (j + 2)
  let prods := (Finset.range j).powerset.image (fun I => ∏ i ∈ I, prev i)
  (baseSet ×ˢ prods).image (fun p => p.1 * p.2)

private lemma pickNext_exists (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (g : ℕ → Bool) (hg : ∀ m : ℕ, ∀ᶠ a : ℕ+ in (U : Filter ℕ+), g (m * (a : ℕ)) = g m)
    (F : Finset ℕ) (D : ℕ) (hD : 0 < D) (j : ℕ) (prev : ℕ → ℕ) :
    ∃ bval : ℕ,
      (D * (j + 1).factorial ∣ bval ∧ max 2 (2 * ∏ i ∈ Finset.range j, prev i) ≤ bval) ∧
      ∀ m ∈ targetsOf F j prev, g (m * bval) = g m := by
  have hev1 := eventually_dvd_and_ge U hU (D * (j + 1).factorial)
    (max 2 (2 * ∏ i ∈ Finset.range j, prev i)) (Nat.mul_pos hD (Nat.factorial_pos _))
  have hev2 : ∀ᶠ x : ℕ+ in (U : Filter ℕ+), ∀ m ∈ targetsOf F j prev, g (m * (x : ℕ)) = g m :=
    finset_eventually_all (U : Filter ℕ+) (targetsOf F j prev) _ fun m _ => hg m
  obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
  exact ⟨(x : ℕ), hx1, hx2⟩

private noncomputable def pickNext (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (g : ℕ → Bool) (hg : ∀ m : ℕ, ∀ᶠ a : ℕ+ in (U : Filter ℕ+), g (m * (a : ℕ)) = g m)
    (F : Finset ℕ) (D : ℕ) (hD : 0 < D) (j : ℕ) (prev : ℕ → ℕ) : ℕ :=
  Classical.choose (pickNext_exists U hU g hg F D hD j prev)

private noncomputable def buildPrefix (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (g : ℕ → Bool) (hg : ∀ m : ℕ, ∀ᶠ a : ℕ+ in (U : Filter ℕ+), g (m * (a : ℕ)) = g m)
    (F : Finset ℕ) (D : ℕ) (hD : 0 < D) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | j + 1 =>
    let prev := buildPrefix U hU g hg F D hD j
    Function.update prev j (pickNext U hU g hg F D hD j prev)

private noncomputable def buildSeq (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (g : ℕ → Bool) (hg : ∀ m : ℕ, ∀ᶠ a : ℕ+ in (U : Filter ℕ+), g (m * (a : ℕ)) = g m)
    (F : Finset ℕ) (D : ℕ) (hD : 0 < D) (j : ℕ) : ℕ :=
  pickNext U hU g hg F D hD j (buildPrefix U hU g hg F D hD j)

private lemma buildPrefix_eq_buildSeq (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (g : ℕ → Bool) (hg : ∀ m : ℕ, ∀ᶠ a : ℕ+ in (U : Filter ℕ+), g (m * (a : ℕ)) = g m)
    (F : Finset ℕ) (D : ℕ) (hD : 0 < D) :
    ∀ k i : ℕ, i < k → buildPrefix U hU g hg F D hD k i = buildSeq U hU g hg F D hD i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · simp [buildPrefix, buildSeq]
    · simp only [buildPrefix, Function.update_of_ne (by omega : i ≠ k)]
      exact ih i hlt

private lemma buildSeq_spec (U : Ultrafilter ℕ+) (hU : ∀ k : ℕ, divSet k ∈ U)
    (g : ℕ → Bool) (hg : ∀ m : ℕ, ∀ᶠ a : ℕ+ in (U : Filter ℕ+), g (m * (a : ℕ)) = g m)
    (F : Finset ℕ) (D : ℕ) (hD : 0 < D) :
    let b := buildSeq U hU g hg F D hD
    (∀ j : ℕ, 2 ≤ b j ∧ D ∣ b j ∧ (j + 1).factorial ∣ b j ∧
      2 * (∏ i ∈ Finset.range j, b i) ≤ b j) ∧
    (∀ (n : ℕ) (J : Finset ℕ),
      (∀ j ∈ J, n ∈ F ∪ Finset.range (j + 2)) → g (n * ∏ j ∈ J, b j) = g n) := by
  classical
  intro b
  have hstep (j : ℕ) :
      (D * (j + 1).factorial ∣ b j ∧
        max 2 (2 * ∏ i ∈ Finset.range j, buildPrefix U hU g hg F D hD j i) ≤ b j) ∧
      ∀ m ∈ targetsOf F j (buildPrefix U hU g hg F D hD j), g (m * b j) = g m :=
    Classical.choose_spec (pickNext_exists U hU g hg F D hD j (buildPrefix U hU g hg F D hD j))
  have hprod_eq (j : ℕ) (I : Finset ℕ) (hI : I ⊆ Finset.range j) :
      (∏ i ∈ I, buildPrefix U hU g hg F D hD j i) = ∏ i ∈ I, b i :=
    Finset.prod_congr rfl fun i hi =>
      buildPrefix_eq_buildSeq U hU g hg F D hD j i (Finset.mem_range.mp (hI hi))
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨⟨hdiv, hle⟩, _⟩ := hstep j
    rw [hprod_eq j (Finset.range j) (Finset.Subset.refl _)] at hle
    exact ⟨le_trans (le_max_left _ _) hle,
      (dvd_mul_right D _).trans hdiv,
      (dvd_mul_left _ D).trans hdiv,
      le_trans (le_max_right _ _) hle⟩
  · suffices hmain : ∀ (N : ℕ) (n : ℕ) (J : Finset ℕ),
        (∀ j ∈ J, j < N) → (∀ j ∈ J, n ∈ F ∪ Finset.range (j + 2)) →
        g (n * ∏ j ∈ J, b j) = g n by
      intro n J hJ
      exact hmain (J.sup id + 1) n J
        (fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hJ
    intro N
    induction N with
    | zero =>
      intro n J hJ _
      have hJ0 : J = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => Nat.not_lt_zero j (hJ j hj)
      simp [hJ0]
    | succ N ih =>
      intro n J hJN hJn
      by_cases hmem : N ∈ J
      · let J' := J.erase N
        have hJ'_sub : J' ⊆ Finset.range N := by
          intro i hi
          rcases Finset.mem_erase.mp hi with ⟨hne, hiJ⟩
          exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hJN i hiJ)) hne)
        have hsplit : (∏ j ∈ J, b j) = (∏ i ∈ J', b i) * b N := by
          rw [mul_comm]
          exact (Finset.mul_prod_erase J b hmem).symm
        rw [hsplit, ← mul_assoc]
        have hm_mem : n * (∏ i ∈ J', b i) ∈ targetsOf F N (buildPrefix U hU g hg F D hD N) := by
          unfold targetsOf
          refine Finset.mem_image.mpr ⟨(n, ∏ i ∈ J', b i), Finset.mem_product.mpr ⟨hJn N hmem, ?_⟩, rfl⟩
          refine Finset.mem_image.mpr ⟨J', Finset.mem_powerset.mpr hJ'_sub, ?_⟩
          exact hprod_eq N J' hJ'_sub
        rw [(hstep N).2 _ hm_mem]
        exact ih n J' (fun i hi => Finset.mem_range.mp (hJ'_sub hi))
          (fun i hi => hJn i (Finset.erase_subset N J hi))
      · refine ih n J (fun j hj => ?_) hJn
        have hne : j ≠ N := fun h => hmem (h ▸ hj)
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hJN j hj)) hne

end SequenceBuilder

end Erdos67R2H1Proof

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2.H1 := by
  intro f C hf
  refine ⟨Erdos67R2H1Proof.two_le_discrepancy f C hf, ?_⟩
  obtain ⟨U, hU_idem, hU_div⟩ := Erdos67R2H1Proof.exists_divisible_idempotent
  let g := Erdos67R2H1Proof.normLimit U f
  have hg_shift := Erdos67R2H1Proof.eventually_normLimit_mul U hU_idem f
  refine ⟨g, Erdos67R2H1Proof.normLimit_one U f,
    Erdos67R2H1Proof.normLimit_bound U f C hf, ?_, ?_⟩
  · intro F D hD
    have hspec := Erdos67R2H1Proof.buildSeq_spec U hU_div g hg_shift F D hD
    refine ⟨Erdos67R2H1Proof.buildSeq U hU_div g hg_shift F D hD,
      fun j => ⟨(hspec.1 j).1, (hspec.1 j).2.1⟩, ?_⟩
    intro J _ n hn
    exact hspec.2 n J (fun _ _ => Finset.mem_union_left _ hn)
  · have hspec := Erdos67R2H1Proof.buildSeq_spec U hU_div g hg_shift ∅ 1 (by omega)
    refine ⟨Erdos67R2H1Proof.buildSeq U hU_div g hg_shift ∅ 1 (by omega),
      fun j => ⟨(hspec.1 j).2.2.2, (hspec.1 j).2.2.1⟩, ?_⟩
    intro n J hJ
    refine hspec.2 n J (fun j hj => Finset.mem_union_right _ ?_)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ j hj))
