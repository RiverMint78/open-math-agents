import OMAStatements.S_mo_341732
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Testing the coefficient array by second differences
Credit: @RiverMint78

At each cyclic starting point the coefficient sum stops at the period.
The same cutoff still gives the right answer on powers since longer
blocks have a proper period. This proves homogeneity directly.

The main point is the converse in the test. In a fixed first-letter
class, products stay in the class. Write E(x,y) = f(xy) - f(x) - f(y).
Applying the two test inequalities to x, xy and to y, x²y gives
|E(x²,y²) - 4 E(x,y)| ≤ 3C. But the word lengths only double. Iterating
against the growth bound controls E, and a further second difference
then controls f(x⁻¹y) - f(y) + f(x).

To pass to unrestricted products, translate 1, x and xy simultaneously
on the left into one class. The three left quotients yield the desired
defect estimate even if the original product xy has arbitrary cancellation.
-/

namespace OMA.S_mo_341732
open FreeGroup
variable {n : ℕ}

private lemma circ_cancel (v u : Word n) :
    reduceCyclically (v ++ u ++ invRev v) = reduceCyclically u := by
  induction v with
  | nil => simp
  | cons b l ih =>
    rw [invRev_cons]
    simp only [List.cons_append, ← List.append_assoc]
    change reduceCyclically (b :: ((l ++ u ++ invRev l) ++ [(b.1, !b.2)])) = _
    rw [reduceCyclically.cons_append, if_pos ⟨rfl, Bool.not_not _⟩]
    exact ih

private lemma circ_fixed {u : Word n} (hu : IsCyclicallyReduced u) :
    reduceCyclically u = u := by
  induction u using List.bidirectionalRec with
  | nil => simp
  | singleton => simp
  | cons_append a L b =>
    have hu := (isCyclicallyReduced_cons_append_iff (L := L) (a := b) (b := a)).mp hu
    rw [reduceCyclically.cons_append, if_neg]
    · rfl
    rintro ⟨h, h'⟩
    rw [hu.2 h] at h'
    simp at h'

private lemma circ_pow (g : FG n) (m : ℕ) :
    circ (g^m) = (List.replicate m (circ g)).flatten := by
  unfold circ
  cases m with
  | zero => simp
  | succ m =>
    rw [toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord,
      circ_cancel, circ_fixed ((reduceCyclically.isCyclicallyReduced isReduced_toWord).flatten_replicate _)]

private lemma copies_length (u : Word n) (m : ℕ) :
    (List.replicate m u).flatten.length = m * u.length := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private lemma copies_letter (u : Word n) (hu : 0 < u.length) (m i : ℕ)
    (hi : i < (List.replicate m u).flatten.length) :
    (List.replicate m u).flatten[i] = u[i % u.length]'(Nat.mod_lt _ hu) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hi ⊢
    by_cases h : i < u.length
    · simp only [List.getElem_append_left h, Nat.mod_eq_of_lt h]
    rw [List.getElem_append_right (by omega : u.length ≤ i)]
    rw [ih _ (by omega)]
    simp only [Nat.mod_eq_sub_mod (by omega : u.length ≤ i)]

private lemma block_copies (u : Word n) (hu : 0 < u.length) {m : ℕ} (hm : 0 < m) (i k : ℕ) :
    block (List.replicate m u).flatten i k = block u i k := by
  have hpos : 0 < (List.replicate m u).flatten.length := by
    rw [copies_length]
    exact Nat.mul_pos hm hu
  have hd : u.length ∣ (List.replicate m u).flatten.length := by
    rw [copies_length]
    exact dvd_mul_left _ _
  rw [block, dif_pos hpos, block, dif_pos hu]
  congr 1
  funext j
  simp only [copies_letter _ hu, Nat.mod_mod_of_dvd _ hd]

private lemma vanish_long {a : Word n → ℝ} (ha : Supported a) (u : Word n)
    (hu : 0 < u.length) (i k : ℕ) (hk : u.length < k) : a (block u i k) = 0 := by
  by_contra h
  have he : (block u i k).length = k := by simp [block, hu]
  obtain ⟨j, hj, hn⟩ := (ha _ h).2 u.length hu (by omega)
  rw [he] at hj
  apply hn
  rw [block, dif_pos hu, List.getElem?_ofFn, List.getElem?_ofFn, dif_pos (by omega : j < k),
    dif_pos hj]
  simp only [← Nat.add_assoc, Nat.add_mod_right]

private lemma period_weight {a : Word n → ℝ} (u : Word n) (i : ℕ) :
    (∑ k ∈ Finset.range (u.length + 1), a (block u (u.length + i) k)) =
      ∑ k ∈ Finset.range (u.length + 1), a (block u i k) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [block, Nat.add_assoc, Nat.add_mod_left]

private lemma weight_copies {a : Word n → ℝ} (ha : Supported a) (u : Word n) (m : ℕ) :
    weight a (List.replicate m u).flatten = (m : ℝ) * weight a u := by
  by_cases hu : 0 < u.length
  · by_cases hm : 0 < m
    · unfold weight
      rw [copies_length]
      have hle : u.length ≤ m * u.length := Nat.le_mul_of_pos_left _ hm
      have he (i : ℕ) :
          (∑ k ∈ Finset.range (m * u.length + 1), a (block (List.replicate m u).flatten i k)) =
          ∑ k ∈ Finset.range (u.length + 1), a (block u i k) := by
        simp only [block_copies _ hu hm]
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hle 1)) ?_
        intro k _ hk
        exact vanish_long ha _ hu _ k (by simp only [Finset.mem_range] at hk; omega)
      simp_rw [he]
      clear he hm hle
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Nat.add_comm, Finset.sum_range_add]
        simp_rw [period_weight]
        rw [ih, Nat.cast_succ]
        ring
    · have : m = 0 := by omega
      simp [this, weight]
  · have : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, weight]

private lemma score_pow {a : Word n → ℝ} (ha : Supported a) (g : FG n) (m : ℕ) :
    score a (g^m) = (m : ℝ) * score a g := by
  rw [score, ← inv_pow, circ_pow, circ_pow, weight_copies ha, weight_copies ha, score, mul_sub]

private lemma score_inv (a : Word n → ℝ) (g : FG n) :
    score a g⁻¹ = -score a g := by simp [score]

private lemma score_zpow {a : Word n → ℝ} (ha : Supported a) (g : FG n) (m : ℤ) :
    score a (g^m) = (m : ℝ) * score a g := by
  cases m with
  | ofNat m => simpa using score_pow ha g m
  | negSucc m =>
    rw [zpow_negSucc, score_inv, score_pow ha, Int.cast_negSucc, neg_mul]

private lemma weight_short {a : Word n → ℝ} (ha : Supported a) (u : Word n) (hu : u.length ≤ 1) :
    weight a u = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_contra h
  have h₂ := (ha _ h).1
  unfold block at h₂
  split at h₂ <;> simp only [List.length_ofFn, List.length_nil] at h₂ <;> omega

private lemma score_of {a : Word n → ℝ} (ha : Supported a) (i : Fin n) :
    score a (FreeGroup.of i) = 0 := by
  rw [score, weight_short ha, weight_short ha, sub_zero]
  · simp [circ, invRev]
  · simp [circ]

private lemma cone_mul {b : Letter n} {x y : FG n} (hx : cone b x) (hy : cone b y) :
    cone b (x*y) := by
  have hxn : x.toWord ≠ [] := by intro h; simp [cone,h] at hx
  have hyn : y.toWord ≠ [] := by intro h; simp [cone,h] at hy
  have hred : FreeGroup.IsReduced (x.toWord ++ y.toWord) := by
    refine List.IsChain.append hx.1.1 hy.1.1 ?_
    rw [hy.2, ← hx.2]
    exact hx.1.2
  unfold cone
  rw [toWord_mul, hred.reduce_eq, List.head?_append_of_ne_nil _ hxn, hx.2]
  refine ⟨⟨hred,?_⟩, rfl⟩
  rw [List.getLast?_append_of_ne_nil _ hyn, List.head?_append_of_ne_nil _ hxn, hx.2, ← hy.2]
  exact hy.1.2

private lemma fresh (hn : 2 ≤ n) (x y z : Option (Letter n)) :
    ∃ a : Letter n, a ∉ x ∧ a ∉ y ∧ a ∉ z := by
  let s := x.toFinset ∪ y.toFinset ∪ z.toFinset
  have hc (v : Option (Letter n)) : v.toFinset.card ≤ 1 := by cases v <;> simp
  have hs : s.card ≤ 3 := by
    have h₁ := Finset.card_union_le x.toFinset y.toFinset
    have h₂ := Finset.card_union_le (x.toFinset ∪ y.toFinset) z.toFinset
    unfold s
    have := hc x
    have := hc y
    have := hc z
    omega
  have hl : s.card < (Finset.univ : Finset (Letter n)).card := by
    simp [Letter, Fintype.card_prod]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  exact ⟨a, by simpa [s, and_assoc] using ha⟩

private def revB (x : Letter n) : Letter n := (x.1, !x.2)

private lemma safe {x y : Letter n} (h : x ≠ revB y) (e : x.1 = y.1) : x.2 = y.2 := by
  by_contra hh
  exact h (Prod.ext e (Bool.eq_not_of_ne hh))

private lemma padCone (x : FG n) (b c : Letter n)
    (hb : b ∉ x.toWord.getLast?.map revB) (hc : c ∉ x.toWord.head?.map revB)
    (hbc : c ≠ revB b) : cone b (FreeGroup.mk [b,c] * x) := by
  have h₀ : FreeGroup.IsReduced [b,c] := by
    simp only [FreeGroup.IsReduced, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact fun h => (safe hbc h.symm).symm
  have h₁ : FreeGroup.IsReduced ([b,c] ++ x.toWord) := by
    refine List.IsChain.append h₀ isReduced_toWord ?_
    intro y hy z hz
    have ey : y = c := by simpa [eq_comm] using hy
    subst y
    exact safe (by intro he; apply hc; rw [Option.mem_def, Option.mem_def.mp hz, he]; rfl)
  have he : (FreeGroup.mk [b,c] * x).toWord = [b,c] ++ x.toWord := by
    rw [toWord_mul, toWord_mk, h₀.reduce_eq, h₁.reduce_eq]
  unfold cone
  rw [he]
  refine ⟨⟨h₁, ?_⟩,rfl⟩
  intro y hy z hz
  have ez : z = b := by simpa [eq_comm] using hz
  subst z
  by_cases h : x.toWord = []
  · have ey : y = c := by simpa [h, eq_comm] using hy
    subst y
    exact safe hbc
  rw [List.getLast?_append_of_ne_nil _ h] at hy
  have hby : b ≠ revB y := by
    intro h'
    apply hb
    rw [Option.mem_def, Option.mem_def.mp hy, h']
    rfl
  exact fun h' => (safe hby h'.symm).symm

private lemma triple_cone (hn : 2 ≤ n) (x y : FG n) :
    ∃ (u : FG n) (b : Letter n), cone b u ∧ cone b (u*x) ∧ cone b (u*y) := by
  obtain ⟨b,hb,hb',_⟩ := fresh hn (x.toWord.getLast?.map revB) (y.toWord.getLast?.map revB) none
  obtain ⟨c,hc,hc',hbc⟩ := fresh hn (x.toWord.head?.map revB) (y.toWord.head?.map revB) (some (revB b))
  have hcb : c ≠ revB b := by simpa [eq_comm] using hbc
  exact ⟨FreeGroup.mk [b,c], b, by simpa using padCone (1 : FG n) b c (by simp) (by simp) hcb,
    padCone x _ _ hb hc hcb, padCone y _ _ hb' hc' hcb⟩

private lemma growth (f : FG n → ℝ) (hf : InQ f) {D : ℝ}
    (hd : ∀ x y, |f (x*y) - f x - f y| ≤ D) (g : FG n) :
    |f g| ≤ D * (g.toWord.length : ℝ) := by
  have h₀ : f 1 = 0 := by simpa using hf.2.1 1 0
  have hletter (b : Letter n) : f (FreeGroup.mk [b]) = 0 := by
    rcases b with ⟨i, _ | _⟩
    · have hi := hf.2.1 (FreeGroup.of i) (-1)
      rw [zpow_neg_one, hf.1, mul_zero] at hi
      exact hi
    · exact hf.1 i
  have h (w : Word n) : |f (FreeGroup.mk w)| ≤ D * (w.length : ℝ) := by
    induction w with
    | nil => change |f 1| ≤ _; simp [h₀]
    | cons b w ih =>
      have hb := hd (FreeGroup.mk [b]) (FreeGroup.mk w)
      rw [FreeGroup.mul_mk, hletter, sub_zero] at hb
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact le_trans (abs_sub_abs_le_abs_sub (f (FreeGroup.mk (b :: w))) (f (FreeGroup.mk w)) |>.trans hb
        |> (sub_le_iff_le_add.mp)) (by linarith)
  simpa only [mk_toWord] using h g.toWord

private lemma forward_test {a : Word n → ℝ} (hf : InQ (score a)) : Test a := by
  obtain ⟨D, hD, hd⟩ := hf.2.2
  refine ⟨2*D, by positivity, fun g => ?_, fun x y _ => ?_⟩
  · exact (growth _ hf hd g).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · constructor
    · have h₁ := abs_le.mp (hd x y)
      have h₂ := abs_le.mp (hd x⁻¹ y)
      rw [score_inv] at h₂
      rw [abs_le]
      constructor <;> linarith
    · have h₁ := abs_le.mp (hd y x)
      have h₂ := abs_le.mp (hd y x⁻¹)
      rw [score_inv] at h₂
      rw [abs_le]
      constructor <;> linarith

private lemma amplification (f : FG n → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (grow : ∀ g, |f g| ≤ C * (g.toWord.length : ℝ))
    (h₂ : ∀ g, f (g * g) = 2 * f g)
    (V : FG n → Prop) (hm : ∀ {x y}, V x → V y → V (x*y))
    (hd : ∀ x y, V x → V y → |f (x*y) - 2*f y + f (x⁻¹*y)| ≤ C ∧
      |f (y*x) - 2*f y + f (y*x⁻¹)| ≤ C) :
    ∀ x y, V x → V y → |f (x⁻¹*y) - f y + f x| ≤ 3*C := by
  have hpow (k : ℕ) (x y : FG n) (hx : V x) (hy : V y) :
      (2:ℝ)^k * (|f (x*y) - f x - f y| - C) ≤
        2*C*((x.norm:ℝ) + y.norm) := by
    induction k generalizing x y with
    | zero =>
      rw [pow_zero, one_mul, sub_le_iff_le_add, abs_le]
      have hlen : ((x*y).norm : ℝ) ≤ (x.norm:ℝ) + y.norm := by exact_mod_cast norm_mul_le x y
      have hl := mul_le_mul_of_nonneg_left hlen hc
      have gx := abs_le.mp (grow x)
      have gy := abs_le.mp (grow y)
      have gxy := abs_le.mp (grow (x*y))
      unfold FreeGroup.norm at *
      constructor <;> linarith
    | succ k ih =>
      have hs (z w : FG n) (hz : V z) (hw : V w) :
          |f ((z*z)*w) - 2*f (z*w) + f w| ≤ C := by
        simpa only [mul_assoc, inv_mul_cancel_left] using (hd z (z*w) hz (hm hz hw)).1
      have h₁ := abs_le.mp (hs x y hx hy)
      have h₂' := abs_le.mp (hd y ((x*x)*y) hy (hm (hm hx hx) hy)).2
      rw [mul_inv_cancel_right, h₂ x, mul_assoc (x*x) y y] at h₂'
      have hh :
          4 * |f (x*y) - f x - f y| ≤ |f ((x*x)*(y*y)) - f (x*x) - f (y*y)| + 3*C := by
        have hab := le_abs_self (f ((x*x)*(y*y)) - 2*f x - 2*f y)
        have hba := neg_le_abs (f ((x*x)*(y*y)) - 2*f x - 2*f y)
        rw [h₂, h₂]
        rcases le_total 0 (f (x*y) - f x - f y) with h|h
        · rw [abs_of_nonneg h]
          linarith
        · rw [abs_of_nonpos h]
          linarith
      have hlen : ((x*x).norm:ℝ) + (y*y).norm ≤
          2 * ((x.norm:ℝ) + y.norm) := by
        have hxx : ((x*x).norm:ℝ) ≤ (x.norm:ℝ) + x.norm := by exact_mod_cast norm_mul_le x x
        have hyy : ((y*y).norm:ℝ) ≤ (y.norm:ℝ) + y.norm := by exact_mod_cast norm_mul_le y y
        linarith
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2^k by positivity),
        ih _ _ (hm hx hx) (hm hy hy), mul_le_mul_of_nonneg_left hlen (show 0 ≤ 2*C by positivity)]
  intro x y hx hy
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*((x.norm:ℝ) + y.norm)) (by norm_num : (1:ℝ) < 2)
  have hb : |f (x*y) - f x - f y| ≤ 2*C := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
    linarith only [hpow k x y hx hy, mul_le_mul_of_nonneg_right hk.le hc]
  have hs := abs_le.mp (hd x y hx hy).1
  rw [abs_le] at hb ⊢
  constructor <;> linarith

private lemma recover {a : Word n → ℝ} (ha : Supported a) (ht : Test a) : InQ (score a) := by
  obtain ⟨C,hc,grow,hd⟩ := ht
  refine ⟨score_of ha, score_zpow ha, 9*C, by positivity, fun x y => ?_⟩
  obtain ⟨u,V,hm,hcompat,hu,hx,hy⟩ :
      ∃ (u : FG n) (V : FG n → Prop),
      (∀ {z w}, V z → V w → V (z*w)) ∧
      (∀ z w, V z → V w → 2 ≤ n → ∃ b, cone b z ∧ cone b w) ∧
      V u ∧ V (u*x) ∧ V (u*(x*y)) := by
    by_cases hn : 2 ≤ n
    · obtain ⟨u,b,hu,hx,hy⟩ := triple_cone hn x (x*y)
      exact ⟨u, cone b, fun h k => cone_mul h k, fun _ _ h k _ => ⟨b,h,k⟩, hu,hx,hy⟩
    · exact ⟨1, fun _ => True, fun _ _ => trivial, fun _ _ _ _ h => False.elim (hn h),
        trivial,trivial,trivial⟩
  have h₂ (g : FG n) : score a (g*g) = 2 * score a g := by
    simpa [pow_two] using score_pow ha g 2
  have gap := amplification (score a) hc grow h₂ V hm
    (fun z w hz hw => hd z w (hcompat z w hz hw))
  have h₁ := abs_le.mp (gap u (u*x) hu hx)
  have h₂' := abs_le.mp (gap (u*x) (u*(x*y)) hx hy)
  have h₃ := abs_le.mp (gap u (u*(x*y)) hu hy)
  rw [inv_mul_cancel_left] at h₁ h₃
  rw [show (u*x)⁻¹ * (u*(x*y)) = y by group] at h₂'
  rw [abs_le]
  constructor <;> linarith

end OMA.S_mo_341732

open OMA.S_mo_341732

theorem OMA.solution : type_of% @OMA.S_mo_341732.main := by
  intro n a ha
  exact ⟨forward_test, recover ha⟩
