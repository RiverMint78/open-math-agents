import OMAReductions.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1

/-! # Large adjacent-pair projections of C7 codes

The factorial-block problem reduces to codes admitting a projection onto
floor(n/26) coordinates on which every product of edges carries at least
(5/2)^n codewords. The complementary case has exponential rate at most 3.3.
-/

namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped Classical

/-- Every sufficiently large independent code has an exponentially populated
projection on every edge box over one common set of coordinates. -/
def H1 : Prop :=
  ∀ (n : ℕ) (C : Finset (Fin n → Fin 7)),
    (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
    2 * (33 / 10 : ℝ)^n < C.card →
    ∃ I : Finset (Fin n), I.card = n / 26 ∧
      ∀ f : Fin n → Fin 7, (5 / 2 : ℝ)^n ≤
        ((C.filter (fun x => ∀ i ∈ I, f i = x i ∨ f i = x i + 1)).card : ℝ)

/-- It remains to prove the separation for codes with these projections. -/
def H2 : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∀ J : ℕ, ∃ j ≥ J,
    let n := m * j.factorial
    ∀ C : Finset (Fin n → Fin 7), (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
      (∃ I : Finset (Fin n), I.card = n / 26 ∧
        ∀ f : Fin n → Fin 7, (5 / 2 : ℝ)^n ≤
          ((C.filter (fun x => ∀ i ∈ I, f i = x i ∨ f i = x i + 1)).card : ℝ)) →
      C.card ≤ ⌊lovaszThetaOddCycle 7 ^ m⌋₊ ^ j.factorial

lemma theta_lower : (3317 / 1000 : ℝ) < lovaszThetaOddCycle 7 := by
  have ha : Real.pi / 28 < (3.1416 : ℝ) / 28 := by linarith [Real.pi_lt_d4]
  have hb : (Real.pi / 28)^2 < ((3.1416 : ℝ) / 28)^2 :=
    pow_lt_pow_left₀ ha (by positivity) (by decide)
  have hc : (9937 / 10000 : ℝ) ≤ Real.cos (Real.pi / 28) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 28)]
  have hd : (97487 / 100000 : ℝ) ≤ Real.cos (Real.pi / 14) := by
    rw [show Real.pi / 14 = 2 * (Real.pi / 28) by ring, Real.cos_two_mul]
    nlinarith
  have he : (9007 / 10000 : ℝ) ≤ Real.cos (Real.pi / 7) := by
    rw [show Real.pi / 7 = 2 * (Real.pi / 14) by ring, Real.cos_two_mul]
    nlinarith
  unfold lovaszThetaOddCycle
  push_cast
  apply (lt_div_iff₀ (by linarith : 0 < 1 + Real.cos (Real.pi / 7))).2
  linarith

lemma floor_slack (m : ℕ) (hm : 2 ≤ m) :
    (33 / 10 : ℝ)^m < (⌊lovaszThetaOddCycle 7 ^ m⌋₊ : ℝ) := by
  have low := pow_le_pow_left₀ (by norm_num) theta_lower.le m
  by_cases hm4 : m < 4
  · interval_cases m
    · have h : 11 ≤ ⌊lovaszThetaOddCycle 7 ^ 2⌋₊ :=
        Nat.le_floor (by norm_num at low ⊢; linarith)
      have h' : (11 : ℝ) ≤ (⌊lovaszThetaOddCycle 7 ^ 2⌋₊ : ℝ) := by exact_mod_cast h
      norm_num
      linarith
    · have h : 36 ≤ ⌊lovaszThetaOddCycle 7 ^ 3⌋₊ :=
        Nat.le_floor (by norm_num at low ⊢; linarith)
      have h' : (36 : ℝ) ≤ (⌊lovaszThetaOddCycle 7 ^ 3⌋₊ : ℝ) := by exact_mod_cast h
      norm_num
      linarith
  have hgap : (33/10 : ℝ)^m + 1 ≤ (3317/1000 : ℝ)^m := by
    have h4 : 4 ≤ m := by omega
    clear hm hm4 low
    induction m, h4 using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
      rw [pow_succ, pow_succ]
      nlinarith [show (0:ℝ) ≤ (33/10 : ℝ)^m by positivity]
  linarith [Nat.lt_floor_add_one (lovaszThetaOddCycle 7 ^ m)]

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1.H1 := by
  rintro hp ⟨m, hm, h⟩
  let F := ⌊lovaszThetaOddCycle 7 ^ m⌋₊
  let a := (33/10 : ℝ)^m
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 1 < (F : ℝ) / a := (one_lt_div ha).2 (floor_slack m hm)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr
  refine ⟨m,hm,?_⟩
  intro J
  obtain ⟨j,hj,hC⟩ := h (max J K)
  refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
  let n := m * j.factorial
  obtain ⟨C,hI,hcard⟩ := (strongPow (cycleGraph 7) n).exists_isNIndepSet_indepNum
  change (strongPow (cycleGraph 7) n).indepNum ≤ F ^ j.factorial
  rw [← hcard]
  by_cases big : 2 * (33 / 10 : ℝ)^n < C.card
  · exact hC C hI (hp n C hI big)
  have hjK : K ≤ j.factorial := by
    exact (le_trans (le_max_right _ _) hj).trans (Nat.self_le_factorial j)
  have hratio := hK.le.trans (pow_le_pow_right₀ hr.le hjK)
  rw [div_pow, le_div_iff₀ (pow_pos ha _)] at hratio
  have hsmall : (C.card : ℝ) ≤ (F : ℝ)^j.factorial := by
    apply (le_of_not_gt big).trans
    dsimp [n]
    rw [pow_mul]
    exact hratio
  exact_mod_cast hsmall

end OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H1_R1
