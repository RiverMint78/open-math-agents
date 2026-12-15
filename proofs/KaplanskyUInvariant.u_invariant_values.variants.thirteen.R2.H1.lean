import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2

/-!
# A quotient-set criterion for anisotropic dimension bounds

For normalized diagonal forms A and B of dimensions p and q, the equation
A(x) = c B(y) is an isotropy test in dimension p + q. The subtle point is
to insist on B(y) ≠ 0. If either block is isotropic it represents every
scalar, so we can always realize a genuine quotient in that case.

Conversely, any anisotropic form of dimension at least p + q gives a missing
quotient after diagonalization, restriction and independent normalization
of the two blocks.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2_H1

open QuadraticForm

variable {F : Type} [Field F] {m n : ℕ}

private def valQ (a x : Fin n → F) : F := ∑ i, a i * x i ^ 2

private def covers (F : Type) [Field F] (m n : ℕ) : Prop :=
  ∀ (a : Fin (m + 1) → F) (b : Fin (n + 1) → F),
    a 0 = 1 → b 0 = 1 → (∀ i, a i ≠ 0) → (∀ j, b j ≠ 0) →
    ∀ c : F, c ≠ 0 → ∃ (x : Fin (m + 1) → F) (y : Fin (n + 1) → F),
      valQ b y ≠ 0 ∧ valQ a x = c * valQ b y

private theorem valQ_zero (a : Fin n → F) : valQ a 0 = 0 := by
  simp [valQ]

private theorem valQ_basis (a : Fin n → F) (i : Fin n) :
    valQ a (fun j => if j = i then 1 else 0) = a i := by
  simp [valQ, ite_pow]

private theorem valQ_append (w : Fin (m + n) → F) (x : Fin m → F) (y : Fin n → F) :
    valQ w (Fin.append x y) =
      valQ (fun i => w (Fin.castAdd n i)) x + valQ (fun i => w (Fin.natAdd m i)) y := by
  simp only [valQ, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem valQ_scale (s : F) (w x : Fin n → F) :
    valQ (fun i => s * w i) x = s * valQ w x := by
  simp only [valQ, Finset.mul_sum, mul_assoc]

private theorem split_anisotropic (w : Fin (m + n) → F)
    (h : ∀ z, valQ w z = 0 → z = 0) (x : Fin m → F) (y : Fin n → F)
    (hxy : valQ (fun i => w (Fin.castAdd n i)) x +
      valQ (fun i => w (Fin.natAdd m i)) y = 0) : x = 0 ∧ y = 0 := by
  have hz := h _ ((valQ_append w x y).trans hxy)
  exact ⟨funext fun i => by simpa using congrFun hz (Fin.castAdd n i),
    funext fun j => by simpa using congrFun hz (Fin.natAdd m j)⟩

private theorem coeff_ne_zero (w : Fin n → F) (h : ∀ z, valQ w z = 0 → z = 0)
    (i : Fin n) : w i ≠ 0 := by
  intro hi
  have hv := h _ ((valQ_basis w i).trans hi)
  simpa using congrFun hv i

variable [NeZero (2 : F)]

/-- On a line through a basis vector parallel to an isotropic vector,
the quadratic term drops out and the linear coefficient is nonzero. -/
private theorem represents_all (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (x : Fin n → F) (hx : valQ a x = 0) (hne : x ≠ 0) (t : F) :
    ∃ y, valQ a y = t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  change x i ≠ 0 at hi
  let s := (t - a i) / (2 * a i * x i)
  have hs : s * (2 * a i * x i) = t - a i :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (NeZero.ne _) (ha i)) hi)
  refine ⟨fun j => s * x j + if j = i then 1 else 0, ?_⟩
  calc
    _ = ∑ j, (s ^ 2 * (a j * x j ^ 2) + if j = i then t else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp only [if_true]
        linear_combination hs
      · simp only [if_neg hj]
        ring
    _ = s ^ 2 * valQ a x + t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [valQ]
    _ = t := by rw [hx, mul_zero, zero_add]

private theorem diagonal {r : ℕ} (hr : r ∈ anisotropicDims F) :
    ∃ w : Fin r → F, ∀ x, valQ w x = 0 → x = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨Q, hQ, _⟩ := hr
  have hd : ∃ w : Fin (Module.finrank F (Fin r → F)) → F, ∀ x, valQ w x = 0 → x = 0 := by
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    refine ⟨w, fun x hx => ?_⟩
    apply e.symm.toLinearEquiv.map_eq_zero_iff.mp
    apply hQ
    change Q (e.symm x) = 0
    rw [e.symm.map_app]
    simpa only [valQ, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two] using hx
  have he : Module.finrank F (Fin r → F) = r := by simp
  exact (congrArg (fun k => ∃ w : Fin k → F, ∀ x, valQ w x = 0 → x = 0) he).mp hd

omit [NeZero (2 : F)] in
/-- Independent scaling of the two blocks reduces arbitrary diagonal coefficients
to normalized ones. The excluded ratio is minus the ratio of the leading coefficients. -/
private theorem excludes_sum (hc : covers F m n)
    (w : Fin ((m + 1) + (n + 1)) → F) (hw : ∀ z, valQ w z = 0 → z = 0) : False := by
  let a (i : Fin (m + 1)) := w (Fin.castAdd (n + 1) i)
  let b (j : Fin (n + 1)) := w (Fin.natAdd (m + 1) j)
  have ha (i) : a i ≠ 0 := coeff_ne_zero w hw _
  have hb (j) : b j ≠ 0 := coeff_ne_zero w hw _
  obtain ⟨x, y, hy, hxy⟩ := hc (fun i => (a 0)⁻¹ * a i) (fun j => (b 0)⁻¹ * b j)
    (inv_mul_cancel₀ (ha 0)) (inv_mul_cancel₀ (hb 0))
    (fun i => mul_ne_zero (inv_ne_zero (ha 0)) (ha i))
    (fun j => mul_ne_zero (inv_ne_zero (hb 0)) (hb j))
    (-(b 0) / (a 0)) (div_ne_zero (neg_ne_zero.mpr (hb 0)) (ha 0))
  rw [valQ_scale, valQ_scale] at hxy
  have hz : valQ a x + valQ b y = 0 := by
    have ha₀ := ha 0
    have hb₀ := hb 0
    field_simp at hxy
    linear_combination hxy
  have hy₀ := (split_anisotropic w hw x y hz).2
  exact hy (by rw [hy₀, valQ_zero])

private theorem upper (hc : covers F m n) :
    ∀ r ∈ anisotropicDims F, r < (m + 1) + (n + 1) := by
  intro r hr
  by_contra! h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨w, hw⟩ := diagonal hr
  refine excludes_sum hc (fun i => w (Fin.castAdd k i)) ?_
  intro x hx
  exact (split_anisotropic w hw x 0 (by rw [hx, valQ_zero, add_zero])).1

/-- In dimension p+q, a zero of A ⊥ (-c)B gives a nonzero quotient unless
one of the two blocks already has an isotropic vector. -/
private theorem coverage (h : ∀ r ∈ anisotropicDims F, r < (m + 1) + (n + 1)) :
    covers F m n := by
  intro a b ha₀ hb₀ ha hb c hc
  let w := Fin.append a (fun j => -c * b j)
  have hi : ¬ (QuadraticMap.weightedSumSquares F w).Anisotropic := by
    intro hani
    exact lt_irrefl _ (h _ (mem_anisotropicDims_iff.mpr ⟨_, hani⟩))
  unfold QuadraticMap.Anisotropic at hi
  push Not at hi
  obtain ⟨z, hz, hne⟩ := hi
  let x := fun i => z (Fin.castAdd (n + 1) i)
  let y := fun j => z (Fin.natAdd (m + 1) j)
  have happ : Fin.append x y = z := Fin.append_castAdd_natAdd
  have hz' : valQ w z = 0 := by
    simpa only [valQ, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two] using hz
  have hxy : valQ a x = c * valQ b y := by
    rw [← happ, valQ_append] at hz'
    simp only [w, Fin.append_left, Fin.append_right] at hz'
    rw [valQ_scale, neg_mul] at hz'
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hz')
  by_cases hy : valQ b y = 0
  · by_cases hx : x = 0
    · have hy' : y ≠ 0 := by
        intro he
        apply hne
        rw [← happ, hx, he]
        ext i
        cases i using Fin.addCases <;> simp
      obtain ⟨y', hy'⟩ := represents_all b hb y hy hy' c⁻¹
      refine ⟨fun i => if i = 0 then 1 else 0, y', ?_, ?_⟩
      · rw [hy']
        exact inv_ne_zero hc
      · rw [valQ_basis, ha₀, hy', mul_inv_cancel₀ hc]
    · have hx' : valQ a x = 0 := by rw [hxy, hy, mul_zero]
      obtain ⟨x', hx''⟩ := represents_all a ha x hx' hx c
      refine ⟨x', fun j => if j = 0 then 1 else 0, ?_, ?_⟩
      · rw [valQ_basis]
        exact hb 0
      · rw [hx'', valQ_basis, hb₀, mul_one]
  · exact ⟨x, y, hy, hxy⟩

theorem criterion (F : Type) [Field F] [NeZero (2 : F)] (m n : ℕ) :
    covers F m n ↔ ∀ r ∈ anisotropicDims F, r < (m + 1) + (n + 1) :=
  ⟨upper, coverage⟩

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2_H1

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2.H1 := by
  intro F _ _ _ m n
  exact OMA.P_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R2_H1.criterion F m n
