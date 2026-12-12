import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1
import Mathlib

/-!
# Rigidity for separated roots

We prove the all-degrees closed-disk equality case of the critical-value
argument of G. Szegő, “Components of the set |(z−z₁)⋯(z−zₙ)| ≤ 1”,
Amer. Math. Monthly 58 (1951), 639. The application to the fixed-degree
problem was observed in Brean0's note #93730 on the parent. See also
the open-disk treatment in the OMA proof of the Erdős 1041 component lemma.
-/

open Polynomial Set Finset Erdos1044
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
namespace LemniscateRigidity

lemma surjective_component {p : ℂ[X]} (hd : 0 < p.natDegree) {z : ℂ} (hz : p.eval z = 0)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ x ∈ connectedComponentIn {t : ℂ | ‖p.eval t‖ < 1} z, p.eval x = w := by
  let S := {t : ℂ | ‖p.eval t‖ < 1}
  let U := connectedComponentIn S z
  have hs : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have hmem : z ∈ S := by simp [S, hz]
  have hU : z ∈ U := mem_connectedComponentIn hmem
  have hu : IsOpenMap p.eval := by
    apply ((p.differentiable.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap).resolve_left
    rintro ⟨c, hc⟩
    have hp : p = C c := Polynomial.funext fun x => (hc x).trans ((eval_C ..).symm)
    simp [hp] at hd
  have HB : IsPreconnected {w : ℂ | ‖w‖ < 1} := by
    simpa only [Metric.ball, dist_zero_right] using
      (convex_ball (0 : ℂ) 1).isPreconnected
  suffices {w : ℂ | ‖w‖ < 1} ⊆ p.eval '' U from this hw
  apply HB.subset_of_closure_inter_subset (hu U hs.connectedComponentIn)
    ⟨p.eval z, hmem, z, hU, rfl⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨x, hx, rfl⟩ := p.isClosedMap_eval.closure_image_subset U hy
  refine ⟨x, ?_, rfl⟩
  have hcc : IsPreconnected (closure U ∩ S) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset S z)) inter_subset_left
  exact hcc.subset_connectedComponentIn ⟨subset_closure hU, hmem⟩ inter_subset_right ⟨hx, hy'⟩

lemma critical_value {p : ℂ[X]} (hd : 0 < p.natDegree) (hn : p.roots.Nodup)
    (hs : Set.InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ))
    {c : ℂ} (hc : (derivative p).eval c = 0) : 1 ≤ ‖p.eval c‖ := by
  classical
  by_contra! hw
  let q := p - C (p.eval c)
  have hq : q.natDegree = p.natDegree := natDegree_sub_C
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (hq.symm ▸ hd)
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have h : ∀ z ∈ p.roots.toFinset, ∃ x ∈ q.roots.toFinset,
      connectedComponentIn S z = connectedComponentIn S x := by
    intro z hz
    have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
    obtain ⟨x,hx,hx'⟩ := surjective_component hd he hw
    exact ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hq0).mpr
      (by simp [q, IsRoot.def, hx'])), connectedComponentIn_eq hx⟩
  choose! f hf hg using h
  have hi : Set.InjOn f ↑p.roots.toFinset := by
    intro a ha b hb hab
    have hset : (↑p.roots.toFinset : Set ℂ) = p.rootSet ℂ := by
      simp [Polynomial.rootSet_def, aroots]
    apply hs (hset ▸ ha) (hset ▸ hb)
    exact (hg a ha).trans ((congrArg (connectedComponentIn S) hab).trans (hg b hb).symm)
  have hnod : q.roots.Nodup := by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    apply le_antisymm q.roots.toFinset_card_le
    rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots, hq,
      (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← Multiset.toFinset_card_of_nodup hn]
    exact Finset.card_le_card_of_injOn f hf hi
  obtain ⟨a, b, hab⟩ := (nodup_roots_iff_of_splits hq0 (IsAlgClosed.splits q)).mp hnod
  have he := congrArg (fun t : ℂ[X] => t.eval c) hab
  simp [q, hc] at he

lemma root_list {n : ℕ} (r : Fin n → ℂ) :
    (∏ i, (X - C (r i))).roots = (Finset.univ : Finset (Fin n)).val.map r := by
  simpa [Finset.prod, Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C ((Finset.univ : Finset (Fin n)).val.map r)

lemma vandermonde_formula {n : ℕ} (r : Fin n → ℂ) (p : ℂ[X])
    (hp : p = ∏ i, (X - C (r i))) :
    ‖(Matrix.vandermonde r).det‖ ^ 2 =
      ‖(p.roots.map (derivative p).eval).prod‖ := by
  classical
  have hs (i : Fin n) :
      (derivative p).eval (r i) = ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (r i - r j) := by
    rw [hp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), derivative_mul]
    have he : Finset.univ.erase i = ({i} : Finset (Fin n))ᶜ := by ext; simp
    simp [he, eval_prod]
  have hr : p.roots = (Finset.univ : Finset (Fin n)).val.map r := hp ▸ root_list r
  rw [hr, Multiset.map_map]
  change _ = ‖∏ i : Fin n, (derivative p).eval (r i)‖
  rw [Matrix.det_vandermonde, norm_prod, norm_prod, ← Finset.prod_pow]
  simp_rw [hs, norm_prod]
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => ‖r i - r j‖)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => by rw [norm_sub_rev (r i) (r j), sq]

lemma norm_multiset_lower (s : Multiset ℂ) (h : ∀ z ∈ s, 1 ≤ ‖z‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h _ (Multiset.mem_cons_self ..))
      (ih fun z hz => h _ (Multiset.mem_cons_of_mem hz))

lemma vandermonde_lower {n : ℕ} (r : Fin n → ℂ) (p : ℂ[X]) (hp : p = ∏ i, (X - C (r i)))
    (hd : p.natDegree = n) (hc : ∀ c : ℂ, (derivative p).eval c = 0 → 1 ≤ ‖p.eval c‖) :
    (n : ℝ)^n ≤ ‖(Matrix.vandermonde r).det‖ ^ 2 := by
  have hm : p.Monic := hp ▸ monic_prod_X_sub_C r Finset.univ
  have he := congrArg (fun z : ℂ => ‖z‖)
    (resultant_comm p (derivative p) p.natDegree (derivative p).natDegree)
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits p),
      resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits (derivative p))] at he
  simp only [leadingCoeff_derivative, hm.leadingCoeff, hd, one_pow, one_mul,
    norm_mul, norm_pow, norm_neg, norm_one, Complex.norm_natCast] at he
  rw [vandermonde_formula r p hp, he]
  apply le_mul_of_one_le_right (by positivity)
  apply norm_multiset_lower
  intro z hz
  obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.mp hz
  exact hc c (isRoot_of_mem_roots hc')

lemma eigen_rigidity {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (h0 : ∀ i, 0 ≤ e i)
    (ht : ∑ i, e i ≤ (n : ℝ) * n) (hd : (n : ℝ) ^ n ≤ ∏ i, e i) (i : Fin n) :
    e i = (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hp (j : Fin n) : 0 < e j := by
    refine (h0 j).lt_of_ne fun he => ?_
    have := (show 0 < (n : ℝ) ^ n by positivity).trans_le hd
    rw [Finset.prod_eq_zero (Finset.mem_univ j) he.symm] at this
    exact lt_irrefl _ this
  let f (j : Fin n) := e j / (n : ℝ)
  have hf (j) : 0 < f j := div_pos (hp j) hn'
  have hh : 0 ≤ ∑ j, Real.log (f j) := by
    rw [← Real.log_prod (fun j _ => (hf j).ne')]
    apply Real.log_nonneg
    simp [f, Finset.prod_div_distrib, le_div_iff₀ (show 0 < (n : ℝ) ^ n by positivity), hd]
  have hu : ∑ j, (f j - 1) ≤ 0 := by
    simp [f, Finset.sum_sub_distrib, ← Finset.sum_div, div_le_iff₀ hn', ht]
  by_contra hi
  have hi' : f i ≠ 1 := by simpa [f, div_eq_one_iff_eq hn'.ne'] using hi
  have hlt : ∑ j, Real.log (f j) < ∑ j, (f j - 1) :=
    Finset.sum_lt_sum (fun j _ => Real.log_le_sub_one_of_pos (hf j))
      ⟨i, Finset.mem_univ _, Real.log_lt_sub_one_of_pos (hf i) hi'⟩
  exact (not_lt.mpr (hu.trans hh)) hlt

lemma gram_eq {n : ℕ} (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ)
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (hd : (n : ℝ) ^ n ≤ ‖V.det‖ ^ 2) :
    V * Vᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let G := V * Vᴴ
  have hg : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  let e := hg.isHermitian.eigenvalues
  have hp (i) : 0 ≤ e i := hg.eigenvalues_nonneg i
  have he (i : Fin n) : e i = (n : ℝ) := by
    refine eigen_rigidity hn e hp ?_ ?_ i
    · have ht : (∑ j, e j) = ‖G.trace‖ := by
        rw [hg.isHermitian.trace_eq_sum_eigenvalues]
        change _ = ‖∑ j, (e j : ℂ)‖
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg (fun j _ => hp j))]
      rw [ht]
      calc
        _ ≤ ∑ j, ‖G j j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [show G = V * Vᴴ from rfl, Matrix.mul_apply]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
          exact mul_le_one₀ (hv j k) (norm_nonneg _) (hv j k)
        _ = _ := by simp
    · have hdet : (∏ j, e j) = ‖G.det‖ := by
        rw [hg.isHermitian.det_eq_prod_eigenvalues]
        change _ = ‖∏ j, (e j : ℂ)‖
        rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg
          (Finset.prod_nonneg (fun j _ => hp j))]
      rw [hdet]
      simpa [G, Matrix.det_mul, norm_mul, Matrix.det_conjTranspose, sq] using hd
  have hm : Matrix.diagonal (RCLike.ofReal ∘ e : Fin n → ℂ) =
      (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, he]
  change G = _
  rw [hg.isHermitian.spectral_theorem, show hg.isHermitian.eigenvalues = e from rfl, hm,
    map_smul, map_one]

lemma unit_orbit {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℂ) (hr : ∀ i, ‖r i‖ ≤ 1)
    (h : (n : ℝ) ^ n ≤ ‖(Matrix.vandermonde r).det‖ ^ 2) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, (r i) ^ n = a ^ n := by
  have hv := gram_eq (by omega : 0 < n) (Matrix.vandermonde r)
    (fun i j => by rw [Matrix.vandermonde_apply, norm_pow]
                   exact pow_le_one₀ (norm_nonneg _) (hr i)) h
  let i : Fin n := ⟨0, by omega⟩
  have hk (j : Fin n) (hj : j ≠ i) : (r j * conj (r i)) ^ n = 1 := by
    have hji := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) hv
    have hs : (∑ k ∈ Finset.range n, (r j * conj (r i))^k) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vandermonde_apply,
        Matrix.one_apply, hj, mul_pow, Complex.star_def] using hji
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hs, zero_mul]
  have hu : ‖r i‖ = 1 := by
    let j : Fin n := ⟨1, by omega⟩
    have he := congrArg norm (hk j (by intro hij; have := congrArg Fin.val hij;
                                         change 1 = 0 at this; omega))
    rw [norm_pow, norm_mul, Complex.norm_conj, norm_one] at he
    refine (hr i).antisymm (le_of_not_gt fun hi => ?_)
    have ht : ‖r j‖ * ‖r i‖ < 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (hr j)).trans_lt hi
    exact (pow_lt_one₀ (by positivity) ht (by omega : n ≠ 0)).ne he
  refine ⟨r i, hu, fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj]
  · have je := hk j hj
    rw [mul_pow] at je
    calc
      _ = (r j)^n * (conj (r i) * r i)^n := by
        rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
        simp
      _ = _ := by rw [mul_pow, ← mul_assoc, je, one_mul]

lemma equal_length (n : ℕ) {a : ℂ} (ha : ‖a‖ = 1) :
    maxBoundaryLength (X ^ n - C (a ^ n)) = maxBoundaryLength (X ^ n - 1) := by
  let R := Homeomorph.mulLeft₀ a (norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero))
  have hi : Isometry R := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (a * x) (a * y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]
  let S := {z : ℂ | ‖(X ^ n - 1 : ℂ[X]).eval z‖ < 1}
  have him : {z : ℂ | ‖(X ^ n - C (a ^ n)).eval z‖ < 1} = R '' S := by
    ext z
    obtain ⟨x, rfl⟩ := R.surjective z
    rw [R.injective.mem_set_image]
    change ‖(X ^ n - C (a ^ n)).eval (a * x)‖ < 1 ↔ ‖(X ^ n - 1 : ℂ[X]).eval x‖ < 1
    rw [eval_sub, eval_C, eval_pow, eval_X, mul_pow, show a^n*x^n-a^n = a^n*(x^n-1) by ring, norm_mul, norm_pow, ha]
    simp
  unfold maxBoundaryLength
  rw [him, iSup_image]
  refine iSup_congr fun z => iSup_congr fun hz => ?_
  rw [← R.image_connectedComponentIn hz, ← R.image_frontier]
  exact hi.hausdorffMeasure_image (.inl (by norm_num)) _

theorem rigidity {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : IsAdmissible p)
    (hd : p.natDegree = n) (hroot : p.roots.Nodup)
    (hs : Set.InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ p = X ^ n - C (a ^ n) := by
  obtain ⟨m, _, r, hr, hprod⟩ := hp
  have hm : n = m := by
    rw [← hd, (IsAlgClosed.splits p).natDegree_eq_card_roots, hprod, root_list]
    simp
  subst m
  have hc (c : ℂ) := critical_value (c := c) (show 0 < p.natDegree by omega) hroot hs
  have hdet := vandermonde_lower r p hprod hd hc
  obtain ⟨a, ha, he⟩ := unit_orbit hn r hr hdet
  refine ⟨a, ha, ?_⟩
  have hp' : p.Monic := hprod ▸ monic_prod_X_sub_C r _
  have hq := monic_X_pow_sub_C (a ^ n) (by omega : n ≠ 0)
  refine (eq_of_monic_of_dvd_of_natDegree_le hp' hq ?_
    (by rw [natDegree_X_pow_sub_C, hd])).symm
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp',
    Multiset.prod_X_sub_C_dvd_iff_le_roots hq.ne_zero, Multiset.le_iff_subset hroot]
  intro z hz
  rw [hprod, root_list] at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact (mem_roots hq.ne_zero).mpr (by simp [IsRoot.def, he])

end LemniscateRigidity

theorem OMA.solution :
    OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1.H2 := by
  intro n hn p hp hd
  dsimp only
  rintro ⟨hroot, hs⟩
  obtain ⟨a, ha, rfl⟩ := LemniscateRigidity.rigidity (by omega) hp hd hroot hs
  exact LemniscateRigidity.equal_length n ha

end
