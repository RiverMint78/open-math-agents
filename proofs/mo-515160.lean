import OMAStatements.S_mo_515160

/-!
# Weak convergence for a q-commuting unitary calculus

Averaging gauge rotations against a circle kernel gives cutoffs with
uniformly bounded norm in every representation. The kernel is the product
of character sums of lengths N and 3N, with the longer one conjugated and
with normalization by N. Orthogonality gives Fourier weights equal to 1
below N and equal to 0 from 3N onwards; the integral of its absolute value
is at most 2.

Applying the cutoffs in both variables leaves a fixed finite box, whose
coefficientwise convergence is immediate, and two tails. Each tail can
be right-factored by the corresponding unitary power, with the q-factor
included when moving the first generator past the second. The weak power
decay hypothesis bounds each tail uniformly. Finally, the pure powers of
a unitary show why the strong conclusion fails for unitary pairs.
-/

section

open AddCircle MeasureTheory Filter
open scoped ComplexConjugate Topology

namespace ApostolCircleKernel

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

abbrev Angle := AddCircle (1:ℝ)
abbrev μ : Measure Angle := haarAddCircle

abbrev χ (j : ℤ) (t : Angle) : ℂ := fourier j t

theorem χ_pow (j : ℕ) (t : Angle) : χ 1 t ^ j = χ j t := by
  induction j with
  | zero => simp only [pow_zero, Nat.cast_zero, fourier_zero]
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    exact (fourier_add (m := (j:ℤ)) (n := 1) (x := t)).symm

theorem χ_norm (j : ℤ) (t : Angle) : ‖χ j t‖ = 1 := Circle.norm_coe _

theorem integral_pair (i j : ℤ) :
    ∫ t, conj (χ j t) * χ i t ∂μ = if j=i then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) j i
  rw [ContinuousMap.inner_toLp μ (fourier j) (fourier i)] at h
  simpa only [RCLike.inner_apply, mul_comm] using h

def D (n : ℕ) (t : Angle) : ℂ := ∑ i ∈ Finset.range n, χ i t

theorem continuous_D (n : ℕ) : Continuous (D n) := by
  unfold D
  exact continuous_finsetSum _ fun i hi => (fourier (T := (1:ℝ)) i).continuous

def kernel (n : ℕ) (t : Angle) : ℂ :=
  ((n : ℂ)⁻¹) * (conj (D (3*n) t) * D n t)

theorem continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  exact continuous_const.mul ((Complex.continuous_conj.comp (continuous_D _)).mul (continuous_D _))

def weight (n m : ℕ) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ i ∈ Finset.range n, if i+m < 3*n then 1 else 0

theorem weight_one {n m : ℕ} (hn : 0 < n) (hm : m < n) : weight n m = 1 := by
  unfold weight
  have hterm : ∀ i ∈ Finset.range n, (if i+m < 3*n then (1:ℂ) else 0) = 1 := by
    intro i hi
    rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
  rw [Finset.sum_congr rfl hterm]
  simp [ne_of_gt hn]

theorem weight_zero {n m : ℕ} (h : 3*n ≤ m) : weight n m = 0 := by
  unfold weight
  have hs : (∑ i ∈ Finset.range n, if i+m < 3*n then (1:ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by omega)]
  rw [hs,mul_zero]

theorem integral_kernel_mul_χ (n m : ℕ) :
    ∫ t, kernel n t * χ m t ∂μ = weight n m := by
  classical
  have hsum (t : Angle) : kernel n t * χ m t =
      ((n : ℂ)⁻¹) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (3*n),
        conj (χ j t) * χ (i+m:ℕ) t := by
    unfold kernel D
    rw [map_sum, mul_comm (∑ j ∈ Finset.range (3*n), _), Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, Nat.cast_add, fourier_add, χ]
    exact Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by ring))
  simp_rw [hsum]
  rw [show (fun t : Angle => ((n : ℂ)⁻¹) * _) = fun t =>
      ((n : ℂ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (3*n),
        conj (χ j t) * χ (i+m:ℕ) t from rfl, integral_smul]
  rw [integral_finsetSum]
  · simp only [weight, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp_rw [integral_pair, Int.natCast_inj]
      simp only [Finset.sum_ite_eq', Finset.mem_range]
    · intro j hj
      exact ((Complex.continuous_conj.comp (fourier (T := (1:ℝ)) j).continuous).mul
        (fourier (T := (1:ℝ)) (i+m:ℕ)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro i hi
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ fun j hj => (Complex.continuous_conj.comp
      (fourier (T := (1:ℝ)) j).continuous).mul (fourier (T := (1:ℝ)) (i+m:ℕ)).continuous

theorem integral_D_norm_sq (n : ℕ) : ∫ t, ‖D n t‖ ^ 2 ∂μ = n := by
  classical
  have hcomplex : ∫ t, conj (D n t) * D n t ∂μ = (n : ℂ) := by
    unfold D
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum]
    · trans ∑ i ∈ Finset.range n, (1 : ℂ)
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum]
        · simp_rw [integral_pair, Int.natCast_inj]
          simp [Finset.sum_ite_eq, hi]
        · intro j hj
          exact ((Complex.continuous_conj.comp (fourier (T := (1:ℝ)) i).continuous).mul
            (fourier (T := (1:ℝ)) j).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      · simp
    · intro i hi
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      exact continuous_finsetSum _ fun j hj => (Complex.continuous_conj.comp
        (fourier (T := (1:ℝ)) i).continuous).mul (fourier (T := (1:ℝ)) j).continuous
  have hcast : (fun t : Angle => conj (D n t) * D n t) =
      fun t => ((‖D n t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    rw [mul_comm]
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (D n t)
  rw [hcast, integral_complex_ofReal] at hcomplex
  exact_mod_cast hcomplex

theorem integral_kernel_norm_le {n : ℕ} (hn : 0 < n) :
    ∫ t, ‖kernel n t‖ ∂μ ≤ 2 := by
  have hi : Integrable (fun t : Angle => ‖kernel n t‖) μ :=
    (continuous_kernel n).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (k : ℕ) : Integrable (fun t : Angle => ‖D k t‖ ^ 2) μ :=
    ((continuous_D k).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ∫ t, ‖kernel n t‖ ∂μ ≤
        ∫ t, ((n:ℝ)⁻¹ / 2) * (‖D (3*n) t‖ ^ 2 + ‖D n t‖ ^ 2) ∂μ := by
      apply integral_mono hi (((hc (3*n)).add (hc n)).const_mul _)
      intro t
      simp only [kernel, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_conj]
      have hnonneg : 0 ≤ (n:ℝ)⁻¹ := by positivity
      have h := mul_le_mul_of_nonneg_left
        (show ‖D (3*n) t‖ * ‖D n t‖ ≤ (‖D (3*n) t‖ ^ 2 + ‖D n t‖ ^ 2) / 2 by
          nlinarith [sq_nonneg (‖D (3*n) t‖ - ‖D n t‖)]) hnonneg
      change _ ≤ ((n:ℝ)⁻¹ / 2) * (‖D (3*n) t‖ ^ 2 + ‖D n t‖ ^ 2)
      simpa only [div_mul_eq_mul_div, mul_div_assoc] using h
    _ = 2 := by
      rw [integral_const_mul, integral_add (hc _) (hc _), integral_D_norm_sq, integral_D_norm_sq]
      push_cast
      field_simp
      ring

end

end ApostolCircleKernel

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace ApostolPolynomialCutoff

open OMA.S_mo_515160 ApostolCircleKernel

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def degreeAt (first : Bool) (e : ℕ × ℕ) : ℕ := if first then e.1 else e.2

def monomial (U V : unitary (Operators H)) (e : ℕ × ℕ) : Operators H :=
  (U : Operators H) ^ e.1 * (V : Operators H) ^ e.2

def evalL (U V : unitary (Operators H)) : AnalyticPolynomial →ₗ[ℂ] Operators H :=
  Finsupp.linearCombination ℂ (monomial U V)

@[simp] theorem evalL_apply (U V : unitary (Operators H)) (p : AnalyticPolynomial) :
    evalL U V p = evaluate U V p := rfl

def coefficientMultiplier (f : (ℕ × ℕ) → ℂ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  Finsupp.onFinset p.support (fun e => f e * p e) fun e h => by
    apply Finsupp.mem_support_iff.mpr
    intro hp
    simp [hp] at h

@[simp] theorem coefficientMultiplier_apply (f : (ℕ × ℕ) → ℂ) (p : AnalyticPolynomial)
    (e : ℕ × ℕ) : coefficientMultiplier f p e = f e * p e := rfl

theorem evaluate_multiplier (U V : unitary (Operators H)) (f : (ℕ × ℕ) → ℂ)
    (p : AnalyticPolynomial) : evaluate U V (coefficientMultiplier f p) =
      ∑ e ∈ p.support, (f e * p e) • monomial U V e := by
  exact Finsupp.sum_of_support_subset (coefficientMultiplier f p)
    (Finsupp.support_onFinset_subset) (fun e (a : ℂ) => a • monomial U V e)
    (fun e he => zero_smul ℂ (monomial U V e))

def cut (first : Bool) (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  coefficientMultiplier (fun e => weight N (degreeAt first e)) p

theorem scalar_unitary (z : ℂ) (hz : ‖z‖ = 1) : z ∈ unitary ℂ := by
  rw [Unitary.mem_iff_self_mul_star]
  change z * conj z = 1
  rw [Complex.mul_conj', hz]
  norm_num

def phase (t : Angle) : unitary ℂ :=
  ⟨χ 1 t, scalar_unitary _ (χ_norm 1 t)⟩

def rotateU (first : Bool) (t : Angle) (U : unitary (Operators H)) :
    unitary (Operators H) := if first then phase t • U else U

def rotateV (first : Bool) (t : Angle) (V : unitary (Operators H)) :
    unitary (Operators H) := if first then V else phase t • V

theorem rotated_qCommutes {q : ℂ} {U V : unitary (Operators H)} (h : QCommutes q U V)
    (first : Bool) (t : Angle) : QCommutes q (rotateU first t U) (rotateV first t V) := by
  have he := h
  unfold QCommutes at he ⊢
  cases first <;> simp only [rotateU, rotateV, Bool.false_eq_true, if_false, if_true, Unitary.coe_smul]
  · change (U : Operators H) * (χ 1 t • (V : Operators H)) =
      q • ((χ 1 t • (V : Operators H)) * (U : Operators H))
    rw [mul_smul_comm, smul_mul_assoc, he, smul_comm]
  · change (χ 1 t • (U : Operators H)) * (V : Operators H) =
      q • ((V : Operators H) * (χ 1 t • (U : Operators H)))
    rw [smul_mul_assoc, mul_smul_comm, he, smul_comm]

theorem rotated_monomial (first : Bool) (t : Angle) (U V : unitary (Operators H))
    (e : ℕ × ℕ) : monomial (rotateU first t U) (rotateV first t V) e =
      χ (degreeAt first e) t • monomial U V e := by
  cases first <;> simp only [degreeAt, monomial, rotateU, rotateV, Bool.false_eq_true, if_false, if_true,
    Unitary.coe_smul]
  · change (U : Operators H)^e.1 * (χ 1 t • (V : Operators H))^e.2 = _
    rw [smul_pow, mul_smul_comm, χ_pow]
  · change (χ 1 t • (U : Operators H))^e.1 * (V : Operators H)^e.2 = _
    rw [smul_pow, smul_mul_assoc, χ_pow]

theorem rotated_evaluate (first : Bool) (t : Angle) (U V : unitary (Operators H))
    (p : AnalyticPolynomial) :
    evaluate (rotateU first t U) (rotateV first t V) p =
      ∑ e ∈ p.support, χ (degreeAt first e) t • (p e • monomial U V e) := by
  change (∑ e ∈ p.support, p e • monomial (rotateU first t U) (rotateV first t V) e) = _
  apply Finset.sum_congr rfl
  intro e he
  rw [rotated_monomial, smul_comm]

theorem evaluate_cut_as_integral (first : Bool) (U V : unitary (Operators H))
    (N : ℕ) (p : AnalyticPolynomial) :
    evaluate U V (cut first N p) =
      ∫ t, kernel N t • evaluate (rotateU first t U) (rotateV first t V) p ∂μ := by
  unfold cut
  rw [evaluate_multiplier]
  simp_rw [rotated_evaluate, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e he
    have heq (t : Angle) : (kernel N t * (χ (degreeAt first e) t * p e)) • monomial U V e =
        (kernel N t * χ (degreeAt first e) t) • (p e • monomial U V e) := by
      rw [smul_smul, mul_assoc]
    simp_rw [heq]
    rw [integral_smul_const, integral_kernel_mul_χ, smul_smul]
  · intro e he
    exact ((continuous_kernel N).mul
      ((fourier (T := (1:ℝ)) (degreeAt first e)).continuous.mul continuous_const) |>.smul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bound_cut (q : ℂ) (first : Bool) {N : ℕ} (hN : 0 < N)
    {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B) (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (cut first N p) (2 * B) := by
  intro K _ _ _ U V huv
  rw [evaluate_cut_as_integral]
  have hi : Integrable (fun t : Angle => ‖kernel N t‖ * B) μ :=
    ((continuous_kernel N).norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ‖∫ t, kernel N t • evaluate (rotateU first t U) (rotateV first t V) p ∂μ‖ ≤
        ∫ t, ‖kernel N t‖ * B ∂μ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [] with t
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (hp K (rotateU first t U) (rotateV first t V) (rotated_qCommutes huv first t)) (norm_nonneg _)
    _ ≤ 2 * B := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_kernel_norm_le hN) hB

@[simp] theorem evaluate_sub (U V : unitary (Operators H)) (p q : AnalyticPolynomial) :
    evaluate U V (p-q) = evaluate U V p - evaluate U V q := (evalL U V).map_sub p q

@[simp] theorem evaluate_add (U V : unitary (Operators H)) (p q : AnalyticPolynomial) :
    evaluate U V (p+q) = evaluate U V p + evaluate U V q := (evalL U V).map_add p q

@[simp] theorem evaluate_smul (U V : unitary (Operators H)) (a : ℂ) (p : AnalyticPolynomial) :
    evaluate U V (a • p) = a • evaluate U V p := (evalL U V).map_smul a p

theorem bound_sub (q : ℂ) {p r : AnalyticPolynomial} {B C : ℝ}
    (hp : UniversalNormLE.{u} q p B) (hr : UniversalNormLE.{u} q r C) :
    UniversalNormLE.{u} q (p-r) (B+C) := by
  intro K _ _ _ U V huv
  rw [evaluate_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hp K U V huv) (hr K U V huv))

theorem tail_support (first : Bool) {N : ℕ} (hN : 0 < N)
    (p : AnalyticPolynomial) {e : ℕ × ℕ} (he : degreeAt first e < N) :
    (p - cut first N p) e = 0 := by
  simp [cut, weight_one hN he]

theorem evaluate_cut_box (U V : unitary (Operators H)) (N : ℕ) (p : AnalyticPolynomial) :
    evaluate U V (cut true N (cut false N p)) =
      ∑ e ∈ (Finset.range (3*N)).product (Finset.range (3*N)),
        (weight N e.1 * (weight N e.2 * p e)) • monomial U V e := by
  have hsupport : (cut true N (cut false N p)).support ⊆
      (Finset.range (3*N)).product (Finset.range (3*N)) := by
    intro e he
    have hne := Finsupp.mem_support_iff.mp he
    change weight N e.1 * (weight N e.2 * p e) ≠ 0 at hne
    have h₁ : e.1 < 3*N := by
      by_contra! h
      simp [weight_zero h] at hne
    have h₂ : e.2 < 3*N := by
      by_contra! h
      simp [weight_zero h] at hne
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁,Finset.mem_range.mpr h₂⟩
  exact Finsupp.sum_of_support_subset (cut true N (cut false N p)) hsupport
    (fun e (a : ℂ) => a • monomial U V e) (fun e he => zero_smul ℂ (monomial U V e))

end

end ApostolPolynomialCutoff

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace ApostolPolynomialTail

open OMA.S_mo_515160 ApostolCircleKernel ApostolPolynomialCutoff

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem commute_power_right (q : ℂ) (A B : Operators H) (h : A*B = q • (B*A))
    (n : ℕ) : A*B^n = q^n • (B^n*A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      A*B^(n+1) = (A*B^n)*B := by simp [pow_succ, mul_assoc]
      _ = q^n • (B^n*(A*B)) := by rw [ih, smul_mul_assoc, mul_assoc]
      _ = q^(n+1) • (B^(n+1)*A) := by
        rw [h, mul_smul_comm, smul_smul, pow_succ q, pow_succ B, mul_assoc]

omit [CompleteSpace H] in
theorem commute_powers (q : ℂ) (A B : Operators H) (h : A*B = q • (B*A))
    (m n : ℕ) : A^m*B^n = q^(m*n) • (B^n*A^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      A^(m+1)*B^n = A^m*(A*B^n) := by rw [pow_succ, mul_assoc]
      _ = q^n • ((A^m*B^n)*A) := by
        rw [commute_power_right q A B h n,mul_smul_comm, mul_assoc]
      _ = q^((m+1)*n) • (B^n*A^(m+1)) := by
        rw [ih, smul_mul_assoc, smul_smul, Nat.add_mul, pow_add, one_mul,
          pow_succ, mul_assoc, mul_comm (q^n) (q^(m*n))]

def down (first : Bool) (N : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  if first then (e.1-N,e.2) else (e.1,e.2-N)

def adjustment (q : ℂ) (first : Bool) (N : ℕ) (e : ℕ × ℕ) : ℂ :=
  if first then q^(N*e.2) else 1

def power (first : Bool) (U V : unitary (Operators H)) (N : ℕ) : unitary (Operators H) :=
  if first then U^N else V^N

def shiftDown (q : ℂ) (first : Bool) (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  ∑ e ∈ p.support, Finsupp.single (down first N e) (adjustment q first N e * p e)

theorem evaluate_single (U V : unitary (Operators H)) (e : ℕ × ℕ) (c : ℂ) :
    evaluate U V (Finsupp.single e c) = c • monomial U V e := by
  unfold evaluate
  rw [Finsupp.sum_single_index (by simp)]
  rfl

theorem factor_monomial {q : ℂ} {U V : unitary (Operators H)}
    (huv : QCommutes q U V) (first : Bool) (N : ℕ) (e : ℕ × ℕ)
    (h : N ≤ degreeAt first e) :
    (adjustment q first N e • monomial U V (down first N e)) * (power first U V N : Operators H) =
      monomial U V e := by
  cases first <;> simp only [degreeAt, down, adjustment, power, monomial, Bool.false_eq_true,
    if_true, if_false, one_smul, SubmonoidClass.coe_pow] at h ⊢
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  · rw [smul_mul_assoc, mul_assoc, ← mul_smul_comm, ← commute_powers q _ _ huv,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem factor_tail (q : ℂ) (U V : unitary (Operators H)) (huv : QCommutes q U V)
    (first : Bool) (N : ℕ) (p : AnalyticPolynomial)
    (hp : ∀ e ∈ p.support, N ≤ degreeAt first e) :
    evaluate U V (shiftDown q first N p) * (power first U V N : Operators H) = evaluate U V p := by
  unfold shiftDown
  rw [← evalL_apply, map_sum, Finset.sum_mul]
  change (∑ e ∈ p.support,
      evalL U V (Finsupp.single (down first N e) (adjustment q first N e * p e)) *
        (power first U V N : Operators H)) = ∑ e ∈ p.support, p e • monomial U V e
  apply Finset.sum_congr rfl
  intro e he
  rw [evalL_apply, evaluate_single, mul_comm (adjustment q first N e), ← smul_smul,
    smul_mul_assoc, factor_monomial huv first N e (hp e he)]

theorem bound_shift_down (q : ℂ) (first : Bool) (N : ℕ) (p : AnalyticPolynomial)
    (hp : ∀ e ∈ p.support, N ≤ degreeAt first e) {B : ℝ}
    (hB : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (shiftDown q first N p) B := by
  intro K _ _ _ U V huv
  have hf := factor_tail q U V huv first N p hp
  calc
    ‖evaluate U V (shiftDown q first N p)‖ =
        ‖evaluate U V (shiftDown q first N p) * (power first U V N : Operators K)‖ :=
      (CStarRing.norm_mul_coe_unitary (evaluate U V (shiftDown q first N p))
        (power first U V N)).symm
    _ = ‖evaluate U V p‖ := congrArg norm hf
    _ ≤ B := hB K U V huv

theorem bound_relax (q : ℂ) {p : AnalyticPolynomial} {B C : ℝ} (h : B ≤ C)
    (hp : UniversalNormLE.{u} q p B) : UniversalNormLE.{u} q p C := by
  intro K _ _ _ U V huv
  exact (hp K U V huv).trans h

theorem decompose (q : ℂ) (first : Bool) {N : ℕ} (hN : 0 < N)
    {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B) (hp : UniversalNormLE.{u} q p B) :
    ∃ p₁ p₂ : AnalyticPolynomial,
      UniversalNormLE.{u} q p₁ (3*B) ∧ UniversalNormLE.{u} q p₂ (6*B) ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (U V : unitary (Operators K)), QCommutes q U V →
        evaluate U V p = evaluate U V (cut first N (cut (!first) N p)) +
          evaluate U V p₁ * (power first U V N : Operators K) +
          evaluate U V p₂ * (power (!first) U V N : Operators K) := by
  let h₁ := p - cut first N p
  let h₂ := cut first N p - cut first N (cut (!first) N p)
  have hs₁ (e : ℕ × ℕ) (he : e ∈ h₁.support) : N ≤ degreeAt first e := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp he) (tail_support first hN p h)
  have hs₂ (e : ℕ × ℕ) (he : e ∈ h₂.support) : N ≤ degreeAt (!first) e := by
    by_contra! h
    apply (Finsupp.mem_support_iff.mp he)
    simp [h₂, cut, weight_one hN h]
  have hb₁ : UniversalNormLE.{u} q h₁ (3*B) := by
    simpa only [show B+2*B = 3*B by ring] using bound_sub q hp (bound_cut q first hN hB hp)
  have hb₂ : UniversalNormLE.{u} q h₂ (6*B) := by
    have hb := bound_cut q first hN hB hp
    have hb' := bound_cut q first hN (by positivity)
      (bound_cut q (!first) hN hB hp)
    simpa only [show 2*B + 2*(2*B) = 6*B by ring] using bound_sub q hb hb'
  refine ⟨shiftDown q first N h₁, shiftDown q (!first) N h₂,
    bound_shift_down q first N h₁ hs₁ hb₁, bound_shift_down q (!first) N h₂ hs₂ hb₂,
    fun K _ _ _ U V huv => ?_⟩
  rw [factor_tail q U V huv first N h₁ hs₁, factor_tail q U V huv (!first) N h₂ hs₂]
  simp only [h₁, h₂, evaluate_sub]
  abel

end

end ApostolPolynomialTail

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace ApostolWeak

open OMA.S_mo_515160 ApostolCircleKernel ApostolPolynomialCutoff ApostolPolynomialTail

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def evaluateBox (U V : unitary (Operators H)) (N : ℕ) (coeff : ℕ × ℕ → ℂ) :
    Operators H :=
  ∑ e ∈ (Finset.range (3*N)).product (Finset.range (3*N)),
    (weight N e.1 * (weight N e.2 * coeff e)) • monomial U V e

theorem box_tendsto {c : ℕ → ℕ × ℕ → ℂ} {b : ℕ × ℕ → ℂ}
    (U V : unitary (Operators H)) (N : ℕ) (h : ∀ e, Tendsto (fun j => c j e) atTop (𝓝 (b e))) :
    Tendsto (fun j => evaluateBox U V N (c j)) atTop (𝓝 (evaluateBox U V N b)) := by
  unfold evaluateBox
  apply tendsto_finsetSum
  intro e he
  have hs : Tendsto (fun j => weight N e.1 * (weight N e.2 * c j e)) atTop
      (𝓝 (weight N e.1 * (weight N e.2 * b e))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (h e))
  exact hs.smul tendsto_const_nhds

def vectorEntry (x y : H) : Operators H →L[ℂ] ℂ :=
  (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)

omit [CompleteSpace H] in
@[simp] theorem vectorEntry_apply (x y : H) (T : Operators H) :
    vectorEntry x y T = inner ℂ y (T x) := rfl

theorem norm_test_tail (q : ℂ) (U V : unitary (Operators H)) (x y : H)
    {C ε : ℝ} (hC : 0 < C) {N : ℕ}
    (htest : ∀ p : AnalyticPolynomial, UniversalNormLE.{u} q p 1 →
      ‖inner ℂ (evaluate U V p (((U : Operators H) ^ N) x)) y‖ < ε ∧
      ‖inner ℂ (evaluate U V p (((V : Operators H) ^ N) x)) y‖ < ε)
    (first : Bool) (p : AnalyticPolynomial) (hp : UniversalNormLE.{u} q p C) :
    ‖vectorEntry x y (evaluate U V p * (power first U V N : Operators H))‖ < C * ε := by
  let s : ℂ := (C : ℂ)⁻¹
  have hs : ‖s‖ = C⁻¹ := by simp [s, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
  have hb : UniversalNormLE.{u} q (s • p) 1 := by
    intro K _ _ _ A B hab
    rw [evaluate_smul, norm_smul, hs, ← inv_mul_cancel₀ hC.ne']
    exact mul_le_mul_of_nonneg_left (hp K A B hab) (by positivity)
  have ht := htest (s • p) hb
  have ht' : ‖inner ℂ (evaluate U V (s • p) (((power first U V N : Operators H)) x)) y‖ < ε := by
    cases first with
    | false => simpa only [power, Bool.false_eq_true, if_false, SubmonoidClass.coe_pow] using ht.2
    | true => simpa only [power, if_true, SubmonoidClass.coe_pow] using ht.1
  rw [vectorEntry_apply, mul_apply_eq_comp, norm_inner_symm]
  rw [evaluate_smul, smul_apply, inner_smul_left, norm_mul, Complex.norm_conj, hs] at ht'
  rw [mul_comm C ε]
  apply (div_lt_iff₀ hC).mp
  simpa only [div_eq_mul_inv, mul_comm] using ht'

theorem weak_limit (q : ℂ) (U V : unitary (Operators H)) (p : ℕ → ℕ → AnalyticPolynomial)
    (coeff : ℕ → ℕ × ℕ → ℂ) (huv : QCommutes q U V) (hdec : HasWeakPowerDecay q U V)
    (hbound : ∃ B : ℝ, 0 < B ∧ ∀ n j, UniversalNormLE.{u} q (p n j) B)
    (hCauchy : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, UniversalNormLE.{u} q (p n j - p n k) ε)
    (hcoeff : ∀ n e, Tendsto (fun j => p n j e) atTop (𝓝 (coeff n e)))
    (hnull : ∀ e, Tendsto (fun n => coeff n e) atTop (𝓝 0)) :
    ∃ A : ℕ → Operators H,
      (∀ n, Tendsto (fun j => evaluate U V (p n j)) atTop (𝓝 (A n))) ∧
      ∀ x y : H, Tendsto (fun n => inner ℂ (A n x) y) atTop (𝓝 0) := by
  have hcauchy (n : ℕ) : CauchySeq (fun j => evaluate U V (p n j)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hCauchy n (ε/2) (by positivity)
    refine ⟨N,fun j hj k hk => ?_⟩
    rw [dist_eq_norm, ← evaluate_sub]
    exact (hN j hj k hk H U V huv).trans_lt (by linarith)
  choose A hA using fun n => cauchySeq_tendsto_of_complete (hcauchy n)
  refine ⟨A,hA,fun x y => ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B,hB,hPB⟩ := hbound
  have h6B : 0 < 6*B := by positivity
  let δ : ℝ := ε / (4*(6*B))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₀,hN₀⟩ := hdec x y δ hδ
  let N := max N₀ 1
  have hN : 0 < N := (Nat.zero_lt_one.trans_le (le_max_right _ _))
  have htest := hN₀ N (le_max_left _ _)
  let L (n : ℕ) := evaluateBox U V N (coeff n)
  have hL (n : ℕ) : Tendsto (fun j => evaluate U V (cut true N (cut false N (p n j))))
      atTop (𝓝 (L n)) := by
    simp_rw [evaluate_cut_box]
    exact box_tendsto U V N (hcoeff n)
  have hL0 : Tendsto L atTop (𝓝 0) := by
    simpa [L, evaluateBox] using box_tendsto (b := fun _ => 0) U V N hnull
  let F := vectorEntry x y
  have hsmall : Tendsto (fun n => F (L n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (F.continuous.tendsto (0 : Operators H)).comp hL0
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hsmall (ε/2) (by positivity)
  refine ⟨M,fun n hn => ?_⟩
  have hrem (j : ℕ) : ‖F (evaluate U V (p n j) -
      evaluate U V (cut true N (cut false N (p n j))))‖ ≤ ε/2 := by
    obtain ⟨r,s,hr,hs,hEq⟩ := decompose q true hN hB.le (hPB n j)
    have he := hEq H U V huv
    change evaluate U V (p n j) = evaluate U V (cut true N (cut false N (p n j))) +
          evaluate U V r * (power true U V N : Operators H) +
          evaluate U V s * (power false U V N : Operators H) at he
    rw [he]
    have hadd : ∀ T R S : Operators H, T+R+S-T = R+S := by intros; abel
    rw [hadd, map_add]
    have hR := norm_test_tail q U V x y h6B htest true r
      (bound_relax q (by linarith) hr)
    have hS := norm_test_tail q U V x y h6B htest false s hs
    change ‖vectorEntry x y (evaluate U V r * (power true U V N : Operators H)) +
      vectorEntry x y (evaluate U V s * (power false U V N : Operators H))‖ ≤ ε/2
    have hδε : 6*B*δ = ε/4 := by
      dsimp [δ]
      field_simp
    rw [hδε] at hR hS
    exact (norm_add_le _ _).trans (by linarith)
  have hlim : Tendsto (fun j => ‖F (evaluate U V (p n j) -
      evaluate U V (cut true N (cut false N (p n j))))‖) atTop (𝓝 ‖F (A n - L n)‖) :=
    ((F.continuous.tendsto _).comp ((hA n).sub (hL n))).norm
  have hrem' : ‖F (A n - L n)‖ ≤ ε/2 := le_of_tendsto hlim (Eventually.of_forall hrem)
  rw [dist_zero_right, norm_inner_symm]
  change ‖F (A n)‖ < ε
  have hMn := hM n hn
  rw [dist_zero_right] at hMn
  rw [← show F (A n - L n) + F (L n) = F (A n) by simp]
  exact (norm_add_le _ _).trans_lt (by linarith)

end

end ApostolWeak

open Filter
open scoped Topology

namespace ApostolStrong

open OMA.S_mo_515160 ApostolPolynomialCutoff

noncomputable section

universe u

def monomialSequence (n : ℕ) : AnalyticPolynomial :=
  Finsupp.single (n,0) 1

theorem evaluate_monomialSequence {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U V : unitary (Operators H)) (n : ℕ) :
    evaluate U V (monomialSequence n) = (U : Operators H)^n := by
  unfold monomialSequence evaluate
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem strong_obstruction :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (q : ℂ) (U V : unitary (Operators H)) (x : H), x ≠ 0 →
      ∃ p : ℕ → AnalyticPolynomial,
        (∀ n, UniversalNormLE.{u} q (p n) 1) ∧
        (∀ e, Tendsto (fun n => p n e) atTop (𝓝 0)) ∧
        ¬ Tendsto (fun n => evaluate U V (p n) x) atTop (𝓝 0) := by
  intro H _ _ _ q U V x hx
  refine ⟨monomialSequence,?_,?_,?_⟩
  · intro n K _ _ _ S T hST
    rw [evaluate_monomialSequence]
    cases subsingleton_or_nontrivial (Operators K) with
    | inl h => rw [Subsingleton.elim ((S : Operators K)^n) 0, norm_zero]; norm_num
    | inr h => simpa only [SubmonoidClass.coe_pow] using (CStarRing.norm_coe_unitary (S^n)).le
  · intro e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop e.1] with n hn
    have he : e ≠ (n,0) := by
      intro h
      exact (ne_of_lt hn) (congrArg Prod.fst h)
    simp [monomialSequence, he]
  · intro h
    have hn (n : ℕ) : ‖evaluate U V (monomialSequence n) x‖ = ‖x‖ := by
      rw [evaluate_monomialSequence, ← SubmonoidClass.coe_pow]
      change ‖Unitary.linearIsometryEquiv (U^n) x‖ = _
      exact (Unitary.linearIsometryEquiv (U^n)).norm_map x
    have ht := h.norm
    simp only [hn, norm_zero] at ht
    exact hx (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht))

end

end ApostolStrong

theorem OMA.solution : type_of% @OMA.S_mo_515160.main := by
  constructor
  · intro H _ _ _ q U V p coeff _ hUV hdec hbound hCauchy hcoeff hnull
    exact ApostolWeak.weak_limit q U V p coeff hUV hdec hbound hCauchy hcoeff hnull
  · exact ApostolStrong.strong_obstruction

end
