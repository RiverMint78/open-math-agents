import OMAStatements.S_mo_352615

/-!
# Binomial continuation on the ordinary locus and the obstruction at two

Credit: @RiverMint78
-/
open OMA.S_mo_352615
noncomputable section
open Polynomial Finset Filter IsUltrametricDist
open scoped Topology
namespace TeichSeries

private lemma central_moment (n : ℕ) :
    2 * (∑ k ∈ range (n+1), k * k.centralBinom * (n-k).centralBinom) =
    n * (∑ k ∈ range (n+1), k.centralBinom * (n-k).centralBinom) := by
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← sum_range_reflect]
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hk']
  conv_rhs => lhs; rw [← Nat.add_sub_of_le hk']
  ring

private lemma central_convolution (n : ℕ) :
    ∑ k ∈ range (n+1), k.centralBinom * (n-k).centralBinom = 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [← central_moment, sum_range_succ', zero_mul, zero_mul, add_zero]
    have hm := central_moment n
    rw [ih] at hm
    have h : ∀ i : ℕ, (i+1) * (i+1).centralBinom * (n+1-(i+1)).centralBinom =
        4 * (i * i.centralBinom * (n-i).centralBinom) +
          2 * (i.centralBinom * (n-i).centralBinom) := by
      intro i
      rw [Nat.succ_mul_centralBinom_succ, Nat.add_sub_add_right]
      ring
    simp_rw [h]
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih]
    rw [show 4 * (∑ k ∈ range (n+1), k * k.centralBinom * (n-k).centralBinom) =
        2 * (n * 4^n) by rw [← hm]; ring]
    rw [Nat.succ_eq_add_one]
    ring

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma series_sq [CompleteSpace K] {z : K} (hz : ‖z‖ < 1) :
    ∃ S : K, HasSum (fun n : ℕ => (n.centralBinom : K) * z^n) S ∧
      S^2 * (1 - 4*z) = 1 := by
  have hs : Summable fun n : ℕ => ‖(n.centralBinom : K) * z^n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (norm_nonneg _) hz)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)
  refine ⟨_, hs.of_norm.hasSum, ?_⟩
  have hz4 : ‖4*z‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa using norm_natCast_le_one K 4)) hz
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hs]
  have h : ∀ n : ℕ, (∑ k ∈ range (n + 1),
      (k.centralBinom : K) * z ^ k * ((n - k).centralBinom * z ^ (n-k))) = (4*z)^n := by
    intro n
    rw [mul_pow, show (4:K)^n = ((∑ k ∈ range (n+1),
        k.centralBinom * (n-k).centralBinom : ℕ) : K) by rw [central_convolution]; push_cast; rfl]
    push_cast
    rw [Finset.sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have he : z^n = z^k * z^(n-k) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [he]
    ring
  simp_rw [h]
  rw [(hasSum_geometric_of_norm_lt_one hz4).tsum_eq, inv_mul_cancel₀]
  exact sub_ne_zero.mpr (by intro he; rw [← he, norm_one] at hz4; exact lt_irrefl _ hz4)

private lemma submax (x y : K) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

private lemma unit_close {x y : K} (hy : ‖y‖ = 1) (h : ‖x-y‖ < 1) : ‖x‖ = 1 := by
  have h₁ := norm_add_le_max (x-y) y
  rw [sub_add_cancel, hy, max_eq_right h.le] at h₁
  have h₂ := submax x (x-y)
  rw [sub_sub_cancel, hy] at h₂
  exact le_antisymm h₁ ((le_max_iff.mp h₂).resolve_right (not_le.mpr h))

private def bound (a : K[X]) (C : ℝ) := ∀ i, ‖a.coeff i‖ ≤ C

private lemma bound.plus {a b : K[X]} {r : ℝ} (ha : bound a r) (hb : bound b r) :
    bound (a+b) r := by
  intro i
  rw [coeff_add]
  exact (norm_add_le_max _ _).trans (max_le (ha i) (hb i))

private lemma bound.minus {a b : K[X]} {r : ℝ} (ha : bound a r) (hb : bound b r) :
    bound (a-b) r := by
  intro i
  rw [coeff_sub]
  exact (submax _ _).trans (max_le (ha i) (hb i))

omit [IsUltrametricDist K] in
private lemma bound.mono {a : K[X]} {r s : ℝ} (ha : bound a r) (h : r ≤ s) :
    bound a s := fun i => (ha i).trans h

private lemma bound.times {a b : K[X]} {r s : ℝ} (ha : bound a r) (hb : bound b s) :
    bound (a*b) (r*s) := by
  intro i
  rw [coeff_mul]
  have hr := (norm_nonneg _).trans (ha 0)
  have hs := (norm_nonneg _).trans (hb 0)
  refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) hr

omit [IsUltrametricDist K] in
private lemma bc (a : K) : bound (C a) ‖a‖ := by
  intro i
  rw [coeff_C]
  split <;> simp

omit [IsUltrametricDist K] in
private lemma bOne : bound (1 : K[X]) 1 := by simpa using bc (1:K)

omit [IsUltrametricDist K] in
private lemma bX : bound (X : K[X]) 1 := by
  intro i
  rw [coeff_X]
  split <;> simp

private lemma bound.power {a : K[X]} {r : ℝ} (ha : bound a r) (n : ℕ) :
    bound (a^n) (r^n) := by
  induction n with
  | zero => simpa using (bOne (K:=K))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.times ha

private lemma bound.atPoint {a : K[X]} {r : ℝ} (ha : bound a r) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖a.eval x‖ ≤ r := by
  rw [eval_eq_sum_range]
  refine norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (ha 0)) fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (ha i)

variable {p : ℕ} [Fact (Nat.Prime p)]

private lemma ext_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  simpa using PadicComplex.norm_extends' p (n : ℚ_[p])

private lemma np (p : ℕ) [Fact (Nat.Prime p)] : ‖(p : ℂ_[p])‖ = (p:ℝ)⁻¹ := by
  rw [ext_nat, Padic.norm_p]

private lemma nf (hp : p ≠ 2) : ‖(4:ℂ_[p])‖ = 1 := by
  have h : Nat.Coprime p 2 :=
    (Nat.coprime_primes (Fact.out : Nat.Prime p) Nat.prime_two).mpr hp
  have hh := Padic.norm_natCast_eq_one_iff (p:=p) (n:=2) |>.mpr h
  have h2 : ‖(2:ℂ_[p])‖ = 1 := by simpa using (ext_nat (p:=p) 2).trans hh
  rw [show (4:ℂ_[p]) = 2^2 by norm_num, norm_pow, h2, one_pow]

private def H (p : ℕ) [Fact (Nat.Prime p)] : ℂ_[p][X] := ∑ i ∈ range p, X^i
private def B (p : ℕ) [Fact (Nat.Prime p)] : ℂ_[p][X] := (1-X)^(p/2)
private def D (p : ℕ) [Fact (Nat.Prime p)] : ℂ_[p][X] := H p - B p ^ 2

private lemma eH (x : ℂ_[p]) : (H p).eval x = ∑ i ∈ range p, x^i := by
  simp [H, eval_finsetSum]

private lemma bH (p : ℕ) [Fact (Nat.Prime p)] : bound (H p) 1 := by
  intro k
  rw [H, finsetSum_coeff]
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one
    (fun i _ => by simpa using (bX (K := ℂ_[p])).power i k)

private lemma bB (p : ℕ) [Fact (Nat.Prime p)] : bound (B p) 1 := by
  simpa [B] using ((bOne (K := ℂ_[p])).minus bX).power (p/2)

private lemma bD (hp : p ≠ 2) : bound (D p) (p:ℝ)⁻¹ := by
  let E : ℤ[X] := (∑ i ∈ range p, X^i) - ((1-X)^(p/2))^2
  have he : E.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [E, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, map_X, Polynomial.map_one]
    rw [sub_eq_zero]
    apply mul_right_cancel₀ (show (1 - X : (ZMod p)[X]) ≠ 0 by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this)
    obtain ⟨k,hk⟩ := ((Fact.out : Nat.Prime p).odd_of_ne_two hp)
    rw [geom_sum_mul_neg, ← pow_mul, ← pow_succ,
      show p/2*2+1=p by omega, sub_pow_char, one_pow]
  have hd : E.map (Int.castRingHom ℂ_[p]) = D p := by
    simp [E, D, B, H, Polynomial.map_sum]
  intro i
  have hi := congrArg (fun a : (ZMod p)[X] => a.coeff i) he
  simp only [coeff_map, Int.coe_castRingHom, coeff_zero] at hi
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  simp only [← hd, coeff_map, Int.coe_castRingHom, hk, Int.cast_mul, Int.cast_natCast, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one _ _)).trans (np p).le

private lemma rho (p : ℕ) [Fact (Nat.Prime p)] :
    0 < (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ < 1 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩

private lemma unitH (hp : p ≠ 2) {x : ℂ_[p]} (hx : ordinary p x) :
    ‖(H p).eval x‖ = 1 := by
  apply unit_close (y:=((B p).eval x)^2)
  · simp [B, norm_pow, hx.2]
  · have h := ((bD hp).atPoint hx.1).trans_lt (rho p).2
    simpa only [D, eval_sub, eval_pow] using h

private lemma teich_ordinary {x : ℂ_[p]} (hx : teich p x) (h : x ≠ 1) :
    ordinary p x := by
  obtain ⟨r, hr, hrx⟩ := hx
  by_cases hx0 : x = 0
  · simp [ordinary, hx0]
  have hp := (Fact.out : Nat.Prime p)
  have hq : 1 < p^r := one_lt_pow₀ hp.one_lt hr.ne'
  have hpow : x^(p^r-1) = 1 := by
    apply mul_right_cancel₀ hx0
    rw [← pow_succ, Nat.sub_add_cancel hq.le, hrx, one_mul]
  have hnorm : ‖x‖ ≤ 1 := by
    by_contra! hx
    have he := one_lt_pow₀ hx (show p^r-1 ≠ 0 by omega)
    rw [← norm_pow, hpow, norm_one] at he
    exact (lt_irrefl _ he)
  refine ⟨hnorm, le_antisymm ((submax _ _).trans (max_le norm_one.le hnorm)) ?_⟩
  by_contra! hx1
  have hpows : ∀ i : ℕ, ‖x^i - 1‖ ≤ ‖1-x‖ := by
    intro i
    rw [← geom_sum_mul, norm_mul, norm_sub_rev x 1]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun j _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hnorm)
  have hd : (∑ i ∈ range (p^r-1), x^i) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul, hpow, sub_self, zero_mul]
  have hu : ‖((p^r-1:ℕ) : ℂ_[p])‖ = 1 := by
    rw [ext_nat, Padic.norm_natCast_eq_one_iff]
    refine Nat.Coprime.of_dvd_left (dvd_pow_self p hr.ne') ?_
    exact (Nat.coprime_self_sub_right hq.le).mpr (Nat.coprime_one_right _)
  have ht : ‖∑ i ∈ range (p^r-1), (x^i - 1)‖ ≤ ‖1-x‖ :=
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ => hpows i)
  rw [sum_sub_distrib, hd] at ht
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, zero_sub, norm_neg, hu] at ht
  exact (not_le.mpr hx1) ht

/-- The second summand telescopes to zero after including the constant c
on the ordinary locus. It allows an independent value c at 1. -/
private def A (c : ℂ_[p]) : ℕ → ℂ_[p][X]
  | 0 => C c
  | n+1 => C (n.centralBinom : ℂ_[p]) * B p * (C (4:ℂ_[p])⁻¹ * D p)^n +
      C c * (C (p:ℂ_[p]) - H p) * C ((p:ℂ_[p])^n)

private lemma bA (hp : p ≠ 2) (c : ℂ_[p]) (n : ℕ) :
    bound (A c n) ((max 1 ‖c‖ * (p:ℝ)) * (p:ℝ)⁻¹ ^ n) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  cases n with
  | zero =>
    rw [A, pow_zero, mul_one]
    exact (bc c).mono ((le_max_right _ _).trans
      (le_mul_of_one_le_right (by positivity) hp1.le))
  | succ n =>
    rw [A, pow_succ', ← mul_assoc, mul_assoc (max _ _), mul_inv_cancel₀ (by positivity), mul_one]
    have hd : bound (C (4:ℂ_[p])⁻¹ * D p) (p:ℝ)⁻¹ := by
      simpa [norm_inv, nf hp] using (bc (4:ℂ_[p])⁻¹).times (bD hp)
    have ht : bound (C (n.centralBinom : ℂ_[p]) * B p) 1 := by
      simpa using ((bc (n.centralBinom : ℂ_[p])).mono
        (norm_natCast_le_one _ _)).times (bB p)
    have hh : bound (C (p:ℂ_[p]) - H p) 1 :=
      ((bc (p:ℂ_[p])).mono (norm_natCast_le_one _ _)).minus (bH p)
    apply bound.plus
    · exact (ht.mono (le_max_left 1 ‖c‖)).times (hd.power n)
    · have hc : bound (C c * (C (p:ℂ_[p]) - H p)) (max 1 ‖c‖) := by
        simpa using ((bc c).mono (le_max_right 1 ‖c‖)).times hh
      exact hc.times (by simpa [norm_pow, np] using bc ((p:ℂ_[p])^n))

private lemma binomial_point (hp : p ≠ 2) {x : ℂ_[p]} (hx : ordinary p x) (c : ℂ_[p]) :
    ∃ y : ℂ_[p], HasSum (fun n => (A c n).eval x / ((H p).eval x)^n) y ∧
      y^2 * (H p).eval x = 1 ∧ (x = 0 → y = 1) := by
  let h := (H p).eval x
  let b := (B p).eval x
  let z := (4:ℂ_[p])⁻¹ * (D p).eval x / h
  have hh : ‖h‖ = 1 := unitH hp hx
  have hn : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_div, hh, div_one, norm_mul, norm_inv, nf hp, inv_one, one_mul]
    exact ((bD hp).atPoint hx.1).trans_lt (rho p).2
  have hi : ‖(p:ℂ_[p])/h‖ < 1 := by rw [norm_div, hh, div_one, np]; exact (rho p).2
  obtain ⟨s, hs, hsq⟩ := series_sq hz
  refine ⟨b/h*s, ?_, ?_, ?_⟩
  · have sum := (hs.mul_left (b/h)).add
      ((hasSum_geometric_of_norm_lt_one hi).mul_left (c * ((p:ℂ_[p])-h) / h))
    have ht : 1 - (p:ℂ_[p])/h ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he |>.symm, norm_one] at hi
      exact lt_irrefl _ hi
    have he : c * ((p:ℂ_[p])-h) / h * (1 - (p:ℂ_[p])/h)⁻¹ = -c := by
      rw [← div_eq_mul_inv, div_eq_iff ht]
      field_simp
      ring
    rw [he, ← sub_eq_add_neg] at sum
    apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one, A, eval_C, eval_sub, eval_add, eval_mul, eval_pow, pow_zero, div_one]
    convert sum using 1 <;> try rfl
    funext n
    dsimp [b,h,z]
    rw [pow_succ, div_pow]
    ring
  · have e : 1 - 4*z = b^2/h := by
      dsimp [z, D]
      rw [eval_sub, eval_pow]
      change 1 - 4 * ((4:ℂ_[p])⁻¹ * (h - b^2) / h) = b^2/h
      field_simp
      ring
    rw [e] at hsq
    change (b/h*s)^2 * h = 1
    rw [← hsq]
    field_simp
  · intro hx0
    have he : h = 1 := by
      dsimp [h]
      rw [hx0, eH]
      simp [(Fact.out : Nat.Prime p).ne_zero]
    have hb : b = 1 := by simp [b, B, hx0]
    have hz0 : z = 0 := by simp [z, D, show (H p).eval x = h from rfl, he, show (B p).eval x = b from rfl, hb]
    have h0 : s = 1 := by
      rw [← hs.tsum_eq, tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hz0, zero_pow hn]
    rw [he, hb, h0, div_one, mul_one]

private lemma expansion_odd (hp : p ≠ 2) (c : ℂ_[p]) (hc : c^2*(p:ℂ_[p])=1) :
    expansion p c := by
  let f := fun x => ∑' n : ℕ, (A c n).eval x / ((H p).eval x)^n
  have hp2 := (Fact.out : Nat.Prime p).two_le
  have h1 : (H p).eval 1 = (p:ℂ_[p]) := by simp [eH]
  have hb : (B p).eval 1 = 0 := by simp [B, zero_pow (show p/2 ≠ 0 by omega)]
  have he : HasSum (fun n : ℕ => (A c n).eval 1 / ((H p).eval 1)^n) c := by
    apply (hasSum_nat_add_iff' 1).mp
    simp [A, h1, hb]
  have hf : f 1 = c := he.tsum_eq
  have hz : f 0 = 1 := by
    obtain ⟨y, hy, _, hy0⟩ := binomial_point hp (x:=0) (by simp [ordinary]) c
    exact hy.tsum_eq.trans (hy0 rfl)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  refine ⟨H p, A c, fun _ => 0, f, max 1 ‖c‖ * p, (p:ℝ)⁻¹, by positivity,
    (rho p).1, (rho p).2, bH p, fun _ => unitH hp, fun n => ⟨?_, bA hp c n⟩,
    hz, hf, fun x hx => ?_⟩
  · rw [norm_zero]; positivity
  · simp only [zero_mul, zero_add, ← eH]
    by_cases hx1 : x = 1
    · subst x
      rw [hf]
      refine ⟨by rw [h1]; exact_mod_cast (Fact.out : Nat.Prime p).ne_zero, he, ?_⟩
      rw [h1, hc]
    · have ho := hx.elim id (fun h => teich_ordinary h hx1)
      have hn := norm_ne_zero_iff.mp (show ‖(H p).eval x‖ ≠ 0 by rw [unitH hp ho]; norm_num)
      obtain ⟨y, hy, hy2, _⟩ := binomial_point hp ho c
      rw [show f x = y from hy.tsum_eq]
      exact ⟨hn, hy, hy2⟩

/-- A polynomial with no zero on the open disk has normalized variation
at most |x| from the center. Factor into constants and linear terms. -/
private lemma poly_lip [IsAlgClosed K] (P : K[X])
    (hP : ∀ y : K, ‖y‖ < 1 → P.eval y ≠ 0) {x : K} (hx : ‖x‖ < 1) :
    ‖P.eval x - P.eval 0‖ ≤ ‖x‖ * ‖P.eval 0‖ := by
  have hs := IsAlgClosed.splits P
  induction hs using Submonoid.closure_induction with
  | mem p hp =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hp
    · simp
      positivity
    · have ha : 1 ≤ ‖a‖ := by
        by_contra! h
        exact hP (-a) (by simpa using h) (by simp)
      simpa using (le_mul_of_one_le_right (norm_nonneg x) ha)
  | one => simp
  | mul u v _ _ hu hv =>
    have hu' := hu (by
      intro y hy he
      exact hP y hy (by rw [eval_mul, he, zero_mul]))
    have hv' := hv (by
      intro y hy he
      exact hP y hy (by rw [eval_mul, he, mul_zero]))
    have hvx : ‖v.eval x‖ ≤ ‖v.eval 0‖ := by
      have h := norm_add_le_max (v.eval x - v.eval 0) (v.eval 0)
      rw [sub_add_cancel] at h
      exact h.trans (max_le (hv'.trans (mul_le_of_le_one_left (norm_nonneg _) hx.le)) le_rfl)
    rw [eval_mul, eval_mul, norm_mul,
      show u.eval x * v.eval x - u.eval 0 * v.eval 0 =
        (u.eval x - u.eval 0) * v.eval x + u.eval 0 * (v.eval x - v.eval 0) by ring]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul hu' hvx (norm_nonneg _) (by positivity)
    · rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hv' (norm_nonneg _)

private lemma poly_unit_lip [IsAlgClosed K] (P : K[X])
    (hP : ∀ y : K, ‖y‖ < 1 → ‖P.eval y‖ = 1) {x : K} (hx : ‖x‖ < 1) :
    ‖P.eval x - P.eval 0‖ ≤ ‖x‖ := by
  have h := poly_lip P (fun y hy => norm_ne_zero_iff.mp (by rw [hP y hy]; norm_num)) hx
  rwa [hP 0 (by simp), mul_one] at h

private lemma norm_bound_sub {x y z : K} {r : ℝ} (h : ‖x-y‖ ≤ r) (g : ‖y-z‖ ≤ r) :
    ‖x-z‖ ≤ r := by
  have h' := (norm_add_le_max _ _).trans (max_le h g)
  rwa [sub_add_sub_cancel] at h'

private lemma rational_approx
    (h : K[X]) (a : ℕ → K[X]) (g : ℕ → K)
    {M ρ : ℝ} (hm : 0 < M) (hr : 0 < ρ) (hr1 : ρ < 1)
    (ha : ∀ n, ‖g n‖ ≤ M * ρ^n ∧ bound (a n) (M * ρ^n))
    (F : K → K) (hh : ∀ x, ‖x‖ < 1 → ‖h.eval x‖ = 1)
    (hf : ∀ x, ‖x‖ < 1 →
      HasSum (fun n => g n * x^n + (a n).eval x / (h.eval x)^n) (F x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : K[X], ∀ x, ‖x‖ < 1 →
      ‖Q.eval x‖ = 1 ∧ ‖F x * Q.eval x - P.eval x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hm) hr1
  have he : M * ρ^N ≤ ε := by rw [mul_comm]; exact ((lt_div_iff₀ hm).mp hN).le
  refine ⟨∑ i ∈ range N, (C (g i) * X^i * h^N + a i * h^(N-i)), h^N, ?_⟩
  intro x hx
  have hn : ‖h.eval x ^ N‖ = 1 := by rw [norm_pow, hh x hx, one_pow]
  have h0 : h.eval x ≠ 0 := norm_ne_zero_iff.mp (by rw [hh x hx]; norm_num)
  let u := fun n : ℕ => g n * x^n + (a n).eval x / (h.eval x)^n
  have hu (n : ℕ) : ‖u (n+N)‖ ≤ ε := by
    have hu' : M * ρ^(n+N) ≤ ε := by
      rw [pow_add, mul_left_comm]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.le hr1.le)).trans he
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le)).trans
        ((ha _).1.trans hu')
    · rw [norm_div, norm_pow, hh x hx, one_pow, div_one]
      exact ((ha _).2.atPoint hx.le).trans hu'
  have hv : ‖F x - ∑ i ∈ range N, u i‖ ≤ ε := by
    have ht : HasSum (fun n => u (n+N)) (F x - ∑ i ∈ range N, u i) :=
      (hasSum_nat_add_iff' N).mpr (hf x hx)
    rw [← ht.tsum_eq]
    exact norm_tsum_le_of_forall_le hu
  rw [eval_pow, eval_finsetSum]
  refine ⟨hn, ?_⟩
  have eq : (∑ i ∈ range N, eval x (C (g i) * X^i * h^N + a i * h^(N-i))) =
      (∑ i ∈ range N, u i) * h.eval x ^ N := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    dsimp [u]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, add_mul]
    rw [pow_sub₀ _ h0 (mem_range.mp hi).le]
    ring
  rw [eq, ← sub_mul, norm_mul, hn, mul_one]
  exact hv

private lemma no_two {c : ℂ_[2]} (hc : expansion 2 c) : False := by
  obtain ⟨h, a, g, f, M, ρ, hm, hr, hr1, _, hunit, ha, hf0, _, hs⟩ := hc
  have ho (x : ℂ_[2]) (hx : ‖x‖ < 1) : ordinary 2 x :=
    ⟨hx.le, unit_close (y:=1) norm_one (by simpa using hx)⟩
  have he (x : ℂ_[2]) (hx : ‖x‖ < 1) : (f x)^2 * (1+x) = 1 := by
    simpa [sum_range_succ] using (hs x (.inl (ho x hx))).2.2
  have hu (x : ℂ_[2]) (hx : ‖x‖ < 1) : ‖f x‖ = 1 := by
    have hu' : ‖1+x‖ = 1 := unit_close (y:=1) norm_one (by simpa using hx)
    have he' := congrArg (fun z => ‖z‖) (he x hx)
    simp only [norm_mul, norm_pow, hu', mul_one, norm_one] at he'
    nlinarith [norm_nonneg (f x)]
  obtain ⟨P, Q, hPQ⟩ := rational_approx h a g hm hr hr1 ha f
    (fun x hx => hunit x (ho x hx))
    (fun x hx => (hs x (.inl (ho x hx))).2.1)
    (show (0:ℝ) < 1/2 by norm_num)
  have hQ := fun x hx => (hPQ x hx).1
  have hP (x : ℂ_[2]) (hx : ‖x‖ < 1) : ‖P.eval x‖ = 1 := by
    apply unit_close (y:=f x * Q.eval x)
    · rw [norm_mul, hQ x hx, hu x hx, one_mul]
    · rw [norm_sub_rev]; exact (hPQ x hx).2.trans_lt (by norm_num)
  have ht : ‖(2:ℂ_[2])‖ = 1/2 := by simpa [one_div] using np 2
  have ht1 : ‖(2:ℂ_[2])‖ < 1 := ht.trans_lt (by norm_num)
  have h0 : ‖P.eval 0 - Q.eval 0‖ ≤ 1/2 := by
    rw [norm_sub_rev]
    simpa only [hf0, one_mul] using (hPQ 0 (by simp)).2
  have hminus : ‖f 2 - 1‖ ≤ 1/2 := by
    have h' := norm_bound_sub (hPQ 2 ht1).2 (norm_bound_sub
      ((poly_unit_lip P hP ht1).trans ht.le)
      (norm_bound_sub h0 (show ‖Q.eval 0 - Q.eval 2‖ ≤ 1/2 by
        rw [norm_sub_rev]; exact (poly_unit_lip Q hQ ht1).trans ht.le)))
    rw [← sub_one_mul, norm_mul, hQ 2 ht1, mul_one] at h'
    exact h'
  have hplus : ‖f 2 + 1‖ ≤ 1/2 := by
    rw [show f 2 + 1 = f 2 - 1 + 2 by ring]
    exact (norm_add_le_max _ _).trans (max_le hminus ht.le)
  have hsmall : ‖(f 2)^2-1‖ ≤ 1/2 * (1/2:ℝ) := by
    rw [show (f 2)^2 - 1 = (f 2-1)*(f 2+1) by ring, norm_mul]
    exact mul_le_mul hminus hplus (norm_nonneg _) (by norm_num)
  have he2 : (f 2)^2 - 1 = -(f 2)^2 * 2 := by linear_combination he 2 ht1
  rw [he2, norm_mul, norm_neg, norm_pow, hu 2 ht1, ht] at hsmall
  norm_num at hsmall

end TeichSeries

open TeichSeries

theorem OMA.solution : type_of% @OMA.S_mo_352615.main := by
  intro p hp c
  constructor
  · intro he
    constructor
    · intro heq
      subst p
      exact no_two he
    · obtain ⟨h, a, g, f, M, ρ, _, _, _, _, _, _, _, hf, hs⟩ := he
      have ht : teich p 1 := ⟨1, by decide, by simp⟩
      simpa [hf] using (hs 1 (.inr ht)).2.2
  · rintro ⟨h, hc⟩
    exact expansion_odd h c hc

end
