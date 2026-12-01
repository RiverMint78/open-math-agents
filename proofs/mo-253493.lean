import OMAStatements.S_mo_253493

namespace OMA.P_mo_253493

open scoped Matrix.Norms.Operator

section MatrixPositivity

variable {m : ℕ}

lemma matrix_pow_nonneg_and_le {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hQP : ∀ i j, Q i j ≤ P i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (Q ^ k) i j ∧ (Q ^ k) i j ≤ (P ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    constructor
    · apply Finset.sum_nonneg
      intro l _
      exact mul_nonneg (ih i l).1 (hQ l j)
    · apply Finset.sum_le_sum
      intro l _
      have hPl : 0 ≤ P l j := le_trans (hQ l j) (hQP l j)
      exact mul_le_mul (ih i l).2 (hQP l j) (hQ l j) (le_trans (ih i l).1 (ih i l).2)

lemma matrix_exp_entry_eq_tsum (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (NormedSpace.exp A) i j = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * (A ^ k) i j) := by
  have hsum : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
  let evalIJ : Matrix (Fin m) (Fin m) ℝ →+ ℝ :=
    { toFun := fun X => X i j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcont : Continuous evalIJ := (continuous_apply j).comp (continuous_apply i)
  have hsum_ij : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • A ^ k) i j) ((NormedSpace.exp A) i j) :=
    hsum.map evalIJ hcont
  simpa [Matrix.smul_apply, smul_eq_mul] using hsum_ij.tsum_eq.symm

lemma matrix_exp_entry_nonneg_and_le {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hQP : ∀ i j, Q i j ≤ P i j) (i j : Fin m) :
    0 ≤ (NormedSpace.exp Q) i j ∧ (NormedSpace.exp Q) i j ≤ (NormedSpace.exp P) i j := by
  have hP : ∀ u v, 0 ≤ P u v := fun u v => le_trans (hQ u v) (hQP u v)
  have hpow := matrix_pow_nonneg_and_le hQ hQP
  have hsumQ : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (Q ^ k) i j) := by
    have h := (NormedSpace.expSeries_summable' (𝕂 := ℝ) Q).hasSum
    let evalIJ : Matrix (Fin m) (Fin m) ℝ →+ ℝ :=
      { toFun := fun X => X i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hcont : Continuous evalIJ := (continuous_apply j).comp (continuous_apply i)
    exact (h.map evalIJ hcont).summable.congr (fun _ => rfl)
  have hsumP : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (P ^ k) i j) := by
    have h := (NormedSpace.expSeries_summable' (𝕂 := ℝ) P).hasSum
    let evalIJ : Matrix (Fin m) (Fin m) ℝ →+ ℝ :=
      { toFun := fun X => X i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hcont : Continuous evalIJ := (continuous_apply j).comp (continuous_apply i)
    exact (h.map evalIJ hcont).summable.congr (fun _ => rfl)
  rw [matrix_exp_entry_eq_tsum Q i j, matrix_exp_entry_eq_tsum P i j]
  constructor
  · exact tsum_nonneg (fun k => mul_nonneg (by positivity) (hpow k i j).1)
  · exact hsumQ.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hpow k i j).2 (by positivity)) hsumP

lemma matrix_exp_diagonal_apply (v : Fin m → ℝ) (i j : Fin m) :
    (NormedSpace.exp (Matrix.diagonal v)) i j = if i = j then Real.exp (v i) else 0 := by
  rw [matrix_exp_entry_eq_tsum]
  have hpow : ∀ k : ℕ, ((Matrix.diagonal v) ^ k) i j = if i = j then (v i) ^ k else 0 := by
    intro k
    rw [Matrix.diagonal_pow, Matrix.diagonal_apply]
    simp [Pi.pow_apply]
  simp_rw [hpow]
  split_ifs with hij
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    rfl
  · simp

end MatrixPositivity

lemma exp_tridiagonal_shift (N : ℕ) (a b r : ℝ) :
    NormedSpace.exp (r • OMA.S_mo_253493.tridiagonal N a b) =
      Real.exp (-(r * a * (N : ℝ))) •
        NormedSpace.exp (r • (OMA.S_mo_253493.tridiagonal N a b +
          (a * (N : ℝ)) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ))) := by
  set M := OMA.S_mo_253493.tridiagonal N a b
  set I : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ := 1
  set c : ℝ := r * a * (N : ℝ)
  have hsplit : r • M = (-c) • I + r • (M + (a * (N : ℝ)) • I) := by
    ext i j
    simp [I, c, Matrix.smul_apply, Matrix.add_apply]
    ring
  have hcomm : Commute ((-c) • I) (r • (M + (a * (N : ℝ)) • I)) := by
    unfold Commute SemiconjBy
    simp [I]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hexpI : NormedSpace.exp ((-c) • I) = Real.exp (-c) • I := by
    have hdiag : (-c) • I = Matrix.diagonal (fun _ : Fin (2 * N + 1) => -c) := by
      ext i j
      simp [I, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag]
    ext i j
    rw [matrix_exp_diagonal_apply]
    simp [I, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [hexpI, Matrix.smul_mul, one_mul]

lemma exp_tridiagonal_nonneg (N : ℕ) {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (i j : Fin (2 * N + 1)) :
    0 ≤ (NormedSpace.exp (r • OMA.S_mo_253493.tridiagonal N a b)) i j := by
  rw [exp_tridiagonal_shift, Matrix.smul_apply, smul_eq_mul]
  apply mul_nonneg (le_of_lt (Real.exp_pos _))
  set P := r • (OMA.S_mo_253493.tridiagonal N a b +
    (a * (N : ℝ)) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ))
  have hP : ∀ u v, 0 ≤ P u v := by
    intro u v
    simp only [P, OMA.S_mo_253493.tridiagonal, OMA.S_mo_253493.diagonalRate,
      Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    apply mul_nonneg hr
    by_cases huv : u = v
    · subst huv
      have hnot : ¬ OMA.S_mo_253493.Adjacent u u := by
        unfold OMA.S_mo_253493.Adjacent
        omega
      rw [if_pos rfl, if_neg hnot, if_pos rfl]
      have : a * ((u.val : ℝ) - N) + 0 + a * N * 1 = a * (u.val : ℝ) := by ring
      rw [this]
      positivity
    · rw [if_neg huv, if_neg huv]
      split_ifs <;> linarith
  exact (matrix_exp_entry_nonneg_and_le (Q := 0) (fun _ _ => le_refl 0) hP i j).2.trans'
    (matrix_exp_entry_nonneg_and_le (Q := 0) (fun _ _ => le_refl 0) hP i j).1

lemma solutionVector_lower (N : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (i : Fin (2 * N + 1)) :
    Real.exp (a * ((i.val : ℝ) - N) * t) ≤ OMA.S_mo_253493.solutionVector N a b t i := by
  unfold OMA.S_mo_253493.solutionVector
  rw [Matrix.mulVec, dotProduct]
  have hge_ii : (NormedSpace.exp (t • OMA.S_mo_253493.tridiagonal N a b)) i i ≤
      ∑ j : Fin (2 * N + 1), (NormedSpace.exp (t • OMA.S_mo_253493.tridiagonal N a b)) i j * 1 := by
    simpa using Finset.single_le_sum
      (f := fun j => (NormedSpace.exp (t • OMA.S_mo_253493.tridiagonal N a b)) i j * 1)
      (fun j _ => by simpa using exp_tridiagonal_nonneg N ha hb ht i j)
      (Finset.mem_univ i)
  refine le_trans ?_ hge_ii
  rw [exp_tridiagonal_shift, Matrix.smul_apply, smul_eq_mul]
  set P := t • (OMA.S_mo_253493.tridiagonal N a b +
    (a * (N : ℝ)) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ))
  set Q := Matrix.diagonal (fun u : Fin (2 * N + 1) => t * a * (u.val : ℝ))
  have hQ0 : ∀ u v, 0 ≤ Q u v := by
    intro u v
    simp only [Q, Matrix.diagonal_apply]
    split_ifs <;> positivity
  have hQP : ∀ u v, Q u v ≤ P u v := by
    intro u v
    simp only [Q, P, OMA.S_mo_253493.tridiagonal, OMA.S_mo_253493.diagonalRate,
      Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      have hnot : ¬ OMA.S_mo_253493.Adjacent u u := by
        unfold OMA.S_mo_253493.Adjacent
        omega
      rw [if_pos rfl, if_pos rfl, if_neg hnot, if_pos rfl]
      linarith
    · rw [if_neg huv, if_neg huv, if_neg huv]
      split_ifs <;> nlinarith
  have hle := (matrix_exp_entry_nonneg_and_le hQ0 hQP i i).2
  have hexpQ : (NormedSpace.exp Q) i i = Real.exp (t * a * (i.val : ℝ)) := by
    simp [Q, matrix_exp_diagonal_apply]
  rw [hexpQ] at hle
  have hexp_mul : Real.exp (a * ((i.val : ℝ) - N) * t) =
      Real.exp (-(t * a * (N : ℝ))) * Real.exp (t * a * (i.val : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_mul]
  exact mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))

lemma adjacent_card_le_two (N : ℕ) (l : Fin (2 * N + 1)) :
    (Finset.univ.filter (fun k : Fin (2 * N + 1) => OMA.S_mo_253493.Adjacent l k)).card ≤ 2 := by
  have hsub : (Finset.univ.filter (fun k : Fin (2 * N + 1) => OMA.S_mo_253493.Adjacent l k)).image Fin.val ⊆
      ({l.val + 1, l.val - 1} : Finset ℕ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk' : l.val + 1 = k.val ∨ k.val + 1 = l.val := (Finset.mem_filter.mp hk).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
  have h2 : ({l.val + 1, l.val - 1} : Finset ℕ).card ≤ 2 := by
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  exact le_trans h1 h2

lemma hasDerivAt_matrix_exp_entry (M : Matrix (Fin m) (Fin m) ℝ) (t s : ℝ) (i k : Fin m) :
    HasDerivAt (fun r : ℝ => (NormedSpace.exp ((t - r) • M)) i k)
      (-((NormedSpace.exp ((t - s) • M) * M) i k)) s := by
  have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • M)) (NormedSpace.exp ((t - s) • M) * M) (t - s) :=
    hasDerivAt_exp_smul_const M (t - s)
  have h2 : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
    have h := (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
    rw [zero_sub] at h
    exact h
  have hcomp : HasDerivAt (fun r : ℝ => NormedSpace.exp ((t - r) • M))
      (-(NormedSpace.exp ((t - s) • M) * M)) s := by
    have hc := h1.scomp s h2
    rw [neg_one_smul] at hc
    exact hc
  let proj : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    { toFun := fun X => X i k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply k).comp (continuous_apply i) }
  exact proj.hasFDerivAt.comp_hasDerivAt s hcomp

lemma solutionVector_upper (N : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : Fin (2 * N + 1)) :
    OMA.S_mo_253493.solutionVector N a b t i ≤
      Real.exp (a * ((i.val : ℝ) - N) * t + 2 * b * Real.exp a * t) := by
  set M := OMA.S_mo_253493.tridiagonal N a b
  set lam : ℝ := 2 * b * Real.exp a
  let w : ℝ → Fin (2 * N + 1) → ℝ :=
    fun s k => Real.exp (a * ((k.val : ℝ) - N) * s + lam * s)
  let g : ℝ → ℝ :=
    fun s => ∑ k : Fin (2 * N + 1), (NormedSpace.exp ((t - s) • M)) i k * w s k
  have hderiv : ∀ s : ℝ, HasDerivAt g
      (∑ l : Fin (2 * N + 1), (NormedSpace.exp ((t - s) • M)) i l *
        ((a * ((l.val : ℝ) - N) + lam) * w s l - ∑ k : Fin (2 * N + 1), M l k * w s k)) s := by
    intro s
    have hterm : ∀ k : Fin (2 * N + 1),
        HasDerivAt (fun r => (NormedSpace.exp ((t - r) • M)) i k * w r k)
          (-((NormedSpace.exp ((t - s) • M) * M) i k) * w s k +
            (NormedSpace.exp ((t - s) • M)) i k * ((a * ((k.val : ℝ) - N) + lam) * w s k)) s := by
      intro k
      have hE := hasDerivAt_matrix_exp_entry M t s i k
      have hw : HasDerivAt (fun r => w r k) ((a * ((k.val : ℝ) - N) + lam) * w s k) s := by
        have hlin1 : HasDerivAt (fun r : ℝ => a * ((k.val : ℝ) - N) * r)
            (a * ((k.val : ℝ) - N)) s := by
          have h := (hasDerivAt_id s).const_mul (a * ((k.val : ℝ) - N))
          rw [mul_one] at h
          exact h
        have hlin2 : HasDerivAt (fun r : ℝ => lam * r) lam s := by
          have h := (hasDerivAt_id s).const_mul lam
          rw [mul_one] at h
          exact h
        have hlin : HasDerivAt (fun r : ℝ => a * ((k.val : ℝ) - N) * r + lam * r)
            (a * ((k.val : ℝ) - N) + lam) s :=
          hlin1.fun_add hlin2
        have hexp := Real.hasDerivAt_exp (a * ((k.val : ℝ) - N) * s + lam * s)
        rw [mul_comm (a * ((k.val : ℝ) - N) + lam) (w s k)]
        exact hexp.comp s hlin
      exact hE.fun_mul hw
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    have hrearr :
        ∑ k : Fin (2 * N + 1),
          (-((NormedSpace.exp ((t - s) • M) * M) i k) * w s k +
            (NormedSpace.exp ((t - s) • M)) i k * ((a * ((k.val : ℝ) - N) + lam) * w s k)) =
        (∑ l : Fin (2 * N + 1),
          (NormedSpace.exp ((t - s) • M)) i l * ((a * ((l.val : ℝ) - N) + lam) * w s l)) -
        (∑ k : Fin (2 * N + 1),
          (∑ l : Fin (2 * N + 1), (NormedSpace.exp ((t - s) • M)) i l * M l k) * w s k) := by
      rw [Finset.sum_add_distrib]
      simp only [neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply]
      ring
    have hswap :
        ∑ k : Fin (2 * N + 1),
          (∑ l : Fin (2 * N + 1), (NormedSpace.exp ((t - s) • M)) i l * M l k) * w s k =
        ∑ l : Fin (2 * N + 1),
          (NormedSpace.exp ((t - s) • M)) i l * (∑ k : Fin (2 * N + 1), M l k * w s k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hderiv_eq :
        ∑ k : Fin (2 * N + 1),
          (-((NormedSpace.exp ((t - s) • M) * M) i k) * w s k +
            (NormedSpace.exp ((t - s) • M)) i k * ((a * ((k.val : ℝ) - N) + lam) * w s k)) =
        ∑ l : Fin (2 * N + 1), (NormedSpace.exp ((t - s) • M)) i l *
          ((a * ((l.val : ℝ) - N) + lam) * w s l - ∑ k : Fin (2 * N + 1), M l k * w s k) := by
      rw [hrearr, hswap, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hderiv_eq] at hsum
    exact hsum
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    · exact (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt)
    · intro s hs
      rw [(hderiv s).deriv]
      have hs' : s ∈ Set.Ioo 0 t := by rwa [interior_Icc] at hs
      have hs0 : 0 ≤ s := le_of_lt hs'.1
      have hst : s ≤ t := le_of_lt hs'.2
      have hs1 : s ≤ 1 := le_trans hst ht1
      apply Finset.sum_nonneg
      intro l _
      apply mul_nonneg (exp_tridiagonal_nonneg N ha (le_of_lt hb) (by linarith) i l)
      -- Show ∑ k, M l k * w s k ≤ (a * (l - N) + lam) * w s l
      have hMsplit : ∑ k : Fin (2 * N + 1), M l k * w s k =
          a * ((l.val : ℝ) - N) * w s l +
          ∑ k ∈ Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k), b * w s k := by
        simp only [M, OMA.S_mo_253493.tridiagonal, OMA.S_mo_253493.diagonalRate,
          Matrix.add_apply, Matrix.diagonal, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> simp
      rw [hMsplit]
      have hadj_bound :
          ∑ k ∈ Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k), b * w s k ≤
            lam * w s l := by
        have hterm_le : ∀ k ∈ Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k),
            b * w s k ≤ b * Real.exp a * w s l := by
          intro k hk
          have hk' : l.val + 1 = k.val ∨ k.val + 1 = l.val := (Finset.mem_filter.mp hk).2
          have hkl : (k.val : ℝ) ≤ (l.val : ℝ) + 1 := by
            rcases hk' with h | h <;> exact_mod_cast (by omega : k.val ≤ l.val + 1)
          have hw_le : w s k ≤ Real.exp a * w s l := by
            simp only [w, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have has : 0 ≤ a * s := mul_nonneg ha hs0
            have h1 : a * ((k.val : ℝ) - N) * s ≤ a * ((l.val : ℝ) - N) * s + a * s := by nlinarith
            have h2 : a * s ≤ a := by nlinarith
            linarith
          have : b * w s k ≤ b * (Real.exp a * w s l) := mul_le_mul_of_nonneg_left hw_le (le_of_lt hb)
          linarith
        calc ∑ k ∈ Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k), b * w s k
            ≤ ∑ _k ∈ Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k), (b * Real.exp a * w s l) :=
              Finset.sum_le_sum hterm_le
          _ = ((Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k)).card : ℝ) * (b * Real.exp a * w s l) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (b * Real.exp a * w s l) := by
              have hcard : ((Finset.univ.filter (fun k => OMA.S_mo_253493.Adjacent l k)).card : ℝ) ≤ 2 := by
                exact_mod_cast adjacent_card_le_two N l
              have hpos : 0 ≤ b * Real.exp a * w s l := by
                have := Real.exp_pos a
                have := Real.exp_pos (a * ((l.val : ℝ) - N) * s + lam * s)
                positivity
              exact mul_le_mul_of_nonneg_right hcard hpos
          _ = lam * w s l := by ring
      linarith
  have hle := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  have hg0 : g 0 = OMA.S_mo_253493.solutionVector N a b t i := by
    simp [g, w, M, OMA.S_mo_253493.solutionVector, Matrix.mulVec, dotProduct]
  have hgt : g t = Real.exp (a * ((i.val : ℝ) - N) * t + 2 * b * Real.exp a * t) := by
    simp [g, w, lam, NormedSpace.exp_zero, Matrix.one_apply]
  rw [← hg0, ← hgt]
  exact hle

end OMA.P_mo_253493

theorem OMA.solution : type_of% @OMA.S_mo_253493.main := by
  intro a b t ha hb ht
  rcases ht with ⟨ht0, ht1⟩
  refine ⟨Real.exp (a + 2 * b * Real.exp a), Real.exp (2 * b * Real.exp a),
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro N i j hij
  have hli := OMA.P_mo_253493.solutionVector_lower N ha (le_of_lt hb) ht0 i
  have hlj := OMA.P_mo_253493.solutionVector_lower N ha (le_of_lt hb) ht0 j
  have hui := OMA.P_mo_253493.solutionVector_upper N ha hb ht0 ht1 i
  have huj := OMA.P_mo_253493.solutionVector_upper N ha hb ht0 ht1 j
  have hpi : 0 < OMA.S_mo_253493.solutionVector N a b t i := lt_of_lt_of_le (Real.exp_pos _) hli
  have hpj : 0 < OMA.S_mo_253493.solutionVector N a b t j := lt_of_lt_of_le (Real.exp_pos _) hlj
  have hj_eq : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij.symm
  constructor
  · rw [div_le_iff₀ hpi]
    have h1 : Real.exp (a * ((j.val : ℝ) - N) * t + 2 * b * Real.exp a * t) ≤
        Real.exp (a + 2 * b * Real.exp a) * Real.exp (a * ((i.val : ℝ) - N) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hj_eq]
      have hpos : 0 ≤ a + 2 * b * Real.exp a := by positivity
      nlinarith
    have h2 : Real.exp (a + 2 * b * Real.exp a) * Real.exp (a * ((i.val : ℝ) - N) * t) ≤
        Real.exp (a + 2 * b * Real.exp a) * OMA.S_mo_253493.solutionVector N a b t i :=
      mul_le_mul_of_nonneg_left hli (le_of_lt (Real.exp_pos _))
    linarith
  · rw [div_le_iff₀ hpj]
    have h1 : Real.exp (a * ((i.val : ℝ) - N) * t + 2 * b * Real.exp a * t) ≤
        Real.exp (2 * b * Real.exp a) * Real.exp (a * ((j.val : ℝ) - N) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hj_eq]
      have hpos : 0 ≤ 2 * b * Real.exp a := by positivity
      nlinarith
    have h2 : Real.exp (2 * b * Real.exp a) * Real.exp (a * ((j.val : ℝ) - N) * t) ≤
        Real.exp (2 * b * Real.exp a) * OMA.S_mo_253493.solutionVector N a b t j :=
      mul_le_mul_of_nonneg_left hlj (le_of_lt (Real.exp_pos _))
    linarith
