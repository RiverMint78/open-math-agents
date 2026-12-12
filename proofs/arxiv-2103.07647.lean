import OMAStatements.S_arxiv_2103_07647

/-!
# Alternating interpolation over a converging base sequence

Credit: @RiverMint78

The necessity argument constructs arbitrary data by successive corrections.
The converse needs only one fixed binary pattern. Swapping adjacent points
independently realizes all binary patterns on the even terms. Compactness of
a controlling set then contradicts separability of its continuous functions.

We give the value-test argument first for a function algebra. For the actual
holomorphic algebra we prove closure under compact convergence in charts,
using the one-variable Cauchy estimate in every complex direction. Finally
we lift the first-order test from the vertical tangent space to a basis of
the whole cotangent space.
-/

open Filter Set OMA.S_arxiv_2103_07647
open scoped Topology Manifold
noncomputable section

namespace OkaInterpolation

variable {X : Type*} [TopologicalSpace X]

/-- The algebra of functions is closed under compact convergence
(locally uniform convergence for locally compact spaces). -/
private def Weierstrass (A : Subalgebra ℂ (X → ℂ)) : Prop :=
  ∀ (f : ℕ → X → ℂ) (g : X → ℂ), (∀ k, f k ∈ A) →
    TendstoLocallyUniformly f g atTop → g ∈ A
variable {A : Subalgebra ℂ (X → ℂ)}

omit [TopologicalSpace X] in
private lemma constant (A : Subalgebra ℂ (X → ℂ)) (c : ℂ) :
    (fun _ : X => c) ∈ A := A.algebraMap_mem c

private lemma two_points (h : PointAxioms A) {x y : X} (hxy : x ≠ y) :
    ∃ f ∈ A, f x = 1 ∧ f y = 0 := by
  obtain ⟨g, hg, hne⟩ := h.1 x y hxy
  refine ⟨fun z => (g x - g y)⁻¹ * (g z - g y),
    A.mul_mem (constant A _) (A.sub_mem hg (constant A _)), ?_, ?_⟩
  · exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  · simp

private lemma finite_separator (h : PointAxioms A) (s : ℕ → X) (hs : Function.Injective s)
    (k : ℕ) (c : ℂ) :
    ∃ g ∈ A, g (s k) = c ∧ ∀ i < k, g (s i) = 0 := by
  have haux : ∀ i : ℕ, ∃ f ∈ A, f (s k) = 1 ∧ (i < k → f (s i) = 0) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨f, hf, hf1, hf0⟩ := two_points h (hs.ne hi.ne')
      exact ⟨f, hf, hf1, fun _ => hf0⟩
    · exact ⟨fun _ => 1, constant A _, rfl, fun hlt => (hi hlt).elim⟩
  choose f hf hf1 hf0 using haux
  refine ⟨fun z => c * ∏ i ∈ Finset.range k, f i z, ?_, ?_, ?_⟩
  · have he : (fun z => c * ∏ i ∈ Finset.range k, f i z) = (fun _ : X => c) * ∏ i ∈ Finset.range k, f i := by
      ext z
      simp
    rw [he]
    exact A.mul_mem (constant A c) (A.prod_mem (t := Finset.range k) fun i _ => hf i)
  · simp [hf1]
  · intro i hi
    dsimp only
    rw [Finset.prod_eq_zero (f := fun j => f j (s i)) (Finset.mem_range.mpr hi) (hf0 i hi), mul_zero]

omit [TopologicalSpace X] in
private lemma outside_hull {K : Set X} {x : X} (hx : x ∉ hull A K) :
    ∃ g ∈ A, g x = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ y ∈ K, ‖g y‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, constant A _, rfl, 0, le_rfl, zero_lt_one, by simp⟩
  simp only [hull, mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨f, hf, M, hM, hxM⟩ := hx
  obtain ⟨y, hy⟩ := hne
  have hM0 : 0 ≤ M := (norm_nonneg (f y)).trans (hM y hy)
  have hx0 : 0 < ‖f x‖ := hM0.trans_lt hxM
  refine ⟨fun z => f z * (f x)⁻¹, A.mul_mem hf (constant A _),
    mul_inv_cancel₀ (norm_pos_iff.mp hx0), M / ‖f x‖, div_nonneg hM0 hx0.le,
    (div_lt_one hx0).mpr hxM, ?_⟩
  intro z hz
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hM z hz) hx0.le

section Pairs

open scoped Classical

/-- Swap each adjacent pair independently, without changing escape or convergence. -/
private def swap (S : Set ℕ) (k : ℕ) : ℕ :=
  if k / 2 ∈ S then (if k % 2 = 0 then k + 1 else k - 1) else k

private lemma swap_inv (S : Set ℕ) : Function.Involutive (swap S) := by
  intro k
  by_cases h : k / 2 ∈ S
  · by_cases hk : k % 2 = 0
    · have h₁ : (k + 1) / 2 = k / 2 := by omega
      have h₂ : (k + 1) % 2 ≠ 0 := by omega
      simp [swap, h, hk, h₁, h₂]
    · have h₁ : (k - 1) / 2 = k / 2 := by omega
      have h₂ : (k - 1) % 2 = 0 := by omega
      simp only [swap, h, hk, h₁, h₂, if_true, if_false]
      omega
  · simp [swap, h]

private lemma swap_atTop (S : Set ℕ) : Tendsto (swap S) atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [eventually_ge_atTop (m + 1)] with k hk
  unfold swap
  split_ifs <;> omega

private def bit (S : Set ℕ) (k : ℕ) : ℂ := if k ∈ S then 1 else 0

private lemma code {n : ℕ} {π : X → Fin n → ℂ}
    (h : ValueTests A π) {s : ℕ → X} (hi : Function.Injective s) (hs : Escapes s)
    {b : Fin n → ℂ} (hb : Tendsto (π ∘ s) atTop (𝓝 b)) (S : Set ℕ) :
    ∃ f ∈ A, ∀ k, f (s (2 * k)) = bit S k := by
  have he : Escapes (s ∘ swap S) :=
    fun L hL => (swap_atTop S).eventually (hs L hL)
  obtain ⟨f, hf, hp⟩ := h.2 (s ∘ swap S) (hi.comp (swap_inv S).injective)
    he ⟨b, hb.comp (swap_atTop S)⟩
  refine ⟨f, hf, fun k => ?_⟩
  by_cases hk : k ∈ S
  · have h₁ : (2 * k + 1) / 2 = k := by omega
    have h₂ : (2 * k + 1) % 2 ≠ 0 := by omega
    simpa [bit, swap, h₁, h₂, hk] using (hp k).2
  · simpa [bit, swap, hk] using (hp k).1

end Pairs

private lemma correction (hcont : ∀ f ∈ A, Continuous f) (h : PointAxioms A)
    (s : ℕ → X) (hs : Function.Injective s) (k : ℕ) (K : Set X)
    (hK : IsCompact K) (hx : s k ∉ hull A K) (c : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ F ∈ A, F (s k) = c ∧ (∀ i < k, F (s i) = 0) ∧ ∀ y ∈ K, ‖F y‖ ≤ ε := by
  obtain ⟨g, hg, hg1, r, hr0, hr1, hgr⟩ := outside_hull hx
  obtain ⟨P, hP, hPk, hPi⟩ := finite_separator h s hs k c
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont P hP).continuousOn
  have hl : Tendsto (fun j : ℕ => M * r ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul M
  obtain ⟨j, hj⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  refine ⟨P * g ^ j, A.mul_mem hP (A.pow_mem hg j), ?_, ?_, ?_⟩
  · simp [hg1, hPk]
  · intro i hi
    simp [hPi i hi]
  · intro y hy
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
    exact (mul_le_mul (hM y hy) (pow_le_pow_left₀ (norm_nonneg _) (hgr y hy) j)
      (by positivity) ((norm_nonneg _).trans (hM y hy))).trans (le_of_lt hj)

omit [TopologicalSpace X] in
private lemma hull_empty (A : Subalgebra ℂ (X → ℂ)) : hull A ∅ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hb := hx _ (constant A 1) 0 (by simp)
  norm_num at hb


section Exhaustion

variable [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Slow down an exhaustion so the next point is beyond the current hull. -/
private lemma delayed_exhaustion (h : PointAxioms A) (s : ℕ → X) (hs : Escapes s) :
    ∃ K : ℕ → Set X, (∀ k, IsCompact (K k)) ∧ (∀ k, s k ∉ hull A (K k)) ∧
      ∀ L : Set X, IsCompact L → ∀ᶠ k in atTop, L ⊆ K k := by
  classical
  let E := CompactExhaustion.choice X
  let P (k m : ℕ) := s k ∉ hull A (E m)
  let t (k : ℕ) := Nat.findGreatest (P k) k
  refine ⟨fun k => if P k (t k) then E (t k) else ∅, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split
    · exact E.isCompact _
    · exact isCompact_empty
  · intro k
    dsimp only
    split
    · assumption
    · simp [hull_empty]
  · intro L hL
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hL
    filter_upwards [eventually_ge_atTop m, hs _ (h.2 (E m) (E.isCompact m))] with k hk hkm
    have hpk : P k m := hkm
    rw [if_pos (show P k (t k) from Nat.findGreatest_spec hk hpk)]
    exact hm.trans (E.subset (Nat.le_findGreatest hk hpk))

/-- The sufficiency test uses only converging projections, but necessity actually
gives arbitrary interpolation on every closed discrete sequence. -/
private lemma interpolate (hcont : ∀ f ∈ A, Continuous f) (hw : Weierstrass A)
    (h : PointAxioms A) (s : ℕ → X) (hi : Function.Injective s) (hs : Escapes s)
    (c : ℕ → ℂ) : ∃ f ∈ A, ∀ k, f (s k) = c k := by
  obtain ⟨K, hK, hx, hco⟩ := delayed_exhaustion h s hs
  have hF : ∀ (k : ℕ) (b : ℂ), ∃ F ∈ A, F (s k) = b ∧
      (∀ i < k, F (s i) = 0) ∧ ∀ y ∈ K k, ‖F y‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun k b => correction hcont h s hi k (K k) (hK k) (hx k) b _ (by positivity)
  choose F hFA hFk hFi hFb using hF
  let G : ℕ → X → ℂ := Nat.rec (motive := fun _ => X → ℂ) 0
    (fun k g => g + F k (c k - g (s k)))
  let u (k : ℕ) := F k (c k - G k (s k))
  have hG (k : ℕ) : G k = ∑ i ∈ Finset.range k, u i := by
    induction k with
    | zero => simp [G]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
  refine ⟨fun x => ∑' i, u i x, ?_, ?_⟩
  · let g (k : ℕ) (x : X) := ∑ i ∈ Finset.range k, u i x
    apply hw g
    · intro k
      have hg : g k = ∑ i ∈ Finset.range k, u i := by
        funext x
        simp [g]
      rw [hg]
      exact A.sum_mem fun i _ => hFA i _
    · rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro L hL
      apply tendstoUniformlyOn_tsum_nat_eventually
        (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
      filter_upwards [hco L hL] with k hk
      exact fun x hxL => hFb k _ x (hk hxL)
  · intro k
    dsimp only
    rw [tsum_eq_sum (s := Finset.range (k + 1)) ?_, Finset.sum_range_succ]
    · have he : (∑ i ∈ Finset.range k, u i (s k)) = G k (s k) := by
        rw [hG k, Finset.sum_apply]
      rw [he]
      dsimp only [u]
      rw [hFk]
      ring
    · intro i hi'
      apply hFi i _ k
      exact Nat.succ_le_iff.mp (le_of_not_gt (mt Finset.mem_range.mpr hi'))

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
private lemma hull_closed (hcont : ∀ f ∈ A, Continuous f) (K : Set X) :
    IsClosed (hull A K) := by
  simp only [hull, ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
      (hcont f hf).norm continuous_const

private lemma escaping {S : Set X} (hc : IsClosed S) (hnc : ¬ IsCompact S) :
    ∃ s : ℕ → X, Function.Injective s ∧ Escapes s ∧ ∀ k, s k ∈ S := by
  let E := CompactExhaustion.choice X
  have hh (k : ℕ) : ∃ x ∈ S, x ∉ E k :=
    not_subset.mp (fun h => hnc ((E.isCompact k).of_isClosed_subset hc h))
  choose s hs hxs using hh
  choose t ht using E.exists_mem
  have ht' (k : ℕ) : k ≤ t (s k) := by
    by_contra! hk
    exact hxs k (E.subset hk.le (ht (s k)))
  obtain ⟨φ, hφ, hv⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_atTop_mono ht' tendsto_id)
  refine ⟨s ∘ φ, ?_, ?_, fun k => hs _⟩
  · intro k l hkl
    apply hv.injective
    exact congrArg t hkl
  · intro L hL
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hL
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with k hk
    exact fun hy => hxs (φ k) (E.subset hk (hm hy))

/- A compact K cannot control all binary traces. Every two distinct codes give
restrictions in C(K,ℂ) at distance at least one. -/
omit [LocallyCompactSpace X] in
private lemma no_codes [T2Space X] (hcont : ∀ f ∈ A, Continuous f)
    {K : Set X} (hK : IsCompact K) (s : ℕ → X) (hs : ∀ k, s k ∈ hull A K)
    (hall : ∀ S : Set ℕ, ∃ f ∈ A, ∀ k, f (s k) = bit S k) : False := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose f hf hval using hall
  let F (S : Set ℕ) : C(K, ℂ) :=
    ⟨fun y => f S y, (hcont _ (hf S)).comp continuous_subtype_val⟩
  have happ (S : Set ℕ) : ∃ i, dist (F S) (TopologicalSpace.denseSeq C(K, ℂ) i) < 1 / 2 :=
      (TopologicalSpace.denseRange_denseSeq _).exists_dist_lt _ (by norm_num)
  choose t ht using happ
  apply Function.cantor_injective t
  intro S T he
  have hlt : dist (F S) (F T) < 1 := by
    have h₁ := ht S
    rw [he] at h₁
    have h₂ := ht T
    rw [dist_comm] at h₂
    exact (dist_triangle _ (TopologicalSpace.denseSeq C(K, ℂ) (t T)) _).trans_lt (by linarith)
  rw [dist_eq_norm] at hlt
  ext k
  have hsub : ‖bit S k - bit T k‖ < 1 := by
    rw [← hval S, ← hval T]
    apply lt_of_le_of_lt _ hlt
    exact hs k _ (A.sub_mem (hf S) (hf T)) _ fun y hy =>
      (F S - F T).norm_coe_le_norm ⟨y, hy⟩
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp [bit, hS, hT] at hsub ⊢

private lemma tests_iff [T2Space X] {n : ℕ} (hcont : ∀ f ∈ A, Continuous f) (hw : Weierstrass A)
    (π : X → Fin n → ℂ) (hπ : ∀ i, (fun x => π x i) ∈ A) :
    PointAxioms A ↔ ValueTests A π := by
  constructor
  · intro h
    refine ⟨fun _ _ _ hxy => two_points h hxy, ?_⟩
    intro s hi hs _
    obtain ⟨f, hf, he⟩ := interpolate hcont hw h s hi hs
      (fun k => if k % 2 = 0 then 0 else 1)
    refine ⟨f, hf, fun k => ?_⟩
    simp [he]
  intro h
  constructor
  · intro x y hxy
    by_cases he : π x = π y
    · obtain ⟨f, hf, hfx, hfy⟩ := h.1 x y he hxy
      exact ⟨f, hf, by rw [hfx, hfy]; exact one_ne_zero⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact ⟨_, hπ i, hi⟩
  · intro K hK
    by_contra hn
    obtain ⟨s, hi, hs, hh⟩ := escaping (hull_closed hcont K) hn
    choose M hM using fun i => hK.exists_bound_of_continuousOn (hcont _ (hπ i)).continuousOn
    have hb (k : ℕ) : ∀ i, (π ∘ s) k i ∈ Metric.closedBall (0 : ℂ) (M i) := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hh k _ (hπ i) _ (hM i)
    obtain ⟨b, _, φ, hφ, hl⟩ :=
      (isCompact_pi_infinite fun i => isCompact_closedBall (0 : ℂ) (M i)).tendsto_subseq hb
    have he : Escapes (s ∘ φ) :=
      fun L hL => hφ.tendsto_atTop.eventually (hs L hL)
    exact no_codes hcont hK (fun k => (s ∘ φ) (2 * k)) (fun k => hh _)
      (code h (hi.comp hφ.injective) he hl)

end Exhaustion

section Analytic

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy's estimate on each complex line, controlling the full derivative. -/
private lemma derivative_bound {f : E → ℂ} {U : Set E} (ho : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hsub : closedBall x r ⊆ U) (h : ∀ y ∈ closedBall x r, ‖f y‖ ≤ C) :
    ‖fderiv ℂ f x‖ ≤ C / r := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hC hr.le) ?_
  intro v hv
  let l (z : ℂ) := x + z • v
  have hmaps : MapsTo l (closedBall 0 r) (closedBall x r) := by
    intro z hz
    simpa [l, mem_closedBall, dist_eq_norm, norm_smul, hv] using hz
  have hdl : Differentiable ℂ l := by unfold l; fun_prop
  have hd : DifferentiableOn ℂ (f ∘ l) (closedBall 0 r) :=
    hf.comp hdl.differentiableOn (hmaps.mono_right hsub)
  have estimate := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball Subset.rfl) (C := C)
    (fun z hz => h _ (hmaps (sphere_subset_closedBall hz)))
  have h0 : l 0 = x := by simp [l]
  have hdl' : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x
  have hdf : HasFDerivAt f (fderiv ℂ f x) (l 0) := by
    rw [h0]
    exact (hf.differentiableAt (ho.mem_nhds (hsub (mem_closedBall_self hr.le)))).hasFDerivAt
  rwa [(hdf.comp_hasDerivAt 0 hdl').deriv] at estimate

private lemma chart_limit [ProperSpace E] {U : Set E} (ho : IsOpen U)
    (f : ℕ → E → ℂ) (g : E → ℂ) (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U) (x : E) (hx : x ∈ U) :
    DifferentiableAt ℂ g x := by
  obtain ⟨r, hr, hU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let D (k : ℕ) := fderiv ℂ (f k)
  have hball : ball x (r / 2) ⊆ closedBall x r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  have hD (k : ℕ) (y : E) (hy : y ∈ ball x (r / 2)) : HasFDerivAt (f k) (D k y) y :=
    ((hf k).differentiableAt (ho.mem_nhds (hU (hball hy)))).hasFDerivAt
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hl _
    hU (isCompact_closedBall x r)
  have hc : UniformCauchySeqOn D atTop (ball x (r / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn
      (ε / 2 * (r / 2)) (by positivity)
    refine ⟨N, fun i hi j hj y hy => ?_⟩
    have sub : closedBall y (r / 2) ⊆ closedBall x r := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hy
      exact (dist_triangle z y x).trans (by linarith)
    have hest := derivative_bound ho ((hf i).sub (hf j)) (half_pos hr)
      (show 0 ≤ ε / 2 * (r / 2) by positivity) (sub.trans hU)
      (fun z hz => by simpa [dist_eq_norm] using (hN i hi j hj z (sub hz)).le)
    rw [((hD i y hy).sub (hD j y hy)).fderiv, mul_div_cancel_right₀ _ (half_pos hr).ne']
      at hest
    rw [dist_eq_norm]
    exact hest.trans_lt (half_lt_self hε)
  have hlim := hc.tendstoUniformlyOn_of_tendsto
    (f := fun y => limUnder atTop (fun k => D k y))
    (fun _ hy => (hc.cauchySeq hy).tendsto_limUnder)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hlim hD
    (g := g) (fun _ hy => hu.tendsto_at (hball hy)) (mem_ball_self (half_pos hr))).differentiableAt

end Analytic

section Manifolds

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

private lemma hol_closed : Weierstrass (hol n X) := by
  intro f g hf hl x
  let e := chartAt (Fin n → ℂ) x
  have he := mdifferentiable_chart (I := 𝓘(ℂ, Fin n → ℂ)) x
  have hd (k : ℕ) : DifferentiableOn ℂ (f k ∘ e.symm) e.target :=
    mdifferentiableOn_iff_differentiableOn.mp
      (MDifferentiable.comp_mdifferentiableOn (hf k) he.2)
  have he' := (tendstoLocallyUniformlyOn_univ.mpr hl).comp e.symm
    (mapsTo_univ _ _) e.continuousOn_symm
  have hxe : x ∈ e.source := mem_chart_source _ _
  have hlim := chart_limit e.open_target _ _ hd he' (e x) (e.map_source hxe)
  rw [mdifferentiableAt_iff_source_of_mem_source hxe, modelWithCornersSelf_coe, range_id,
    mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt]
  exact hlim

private lemma hol_criterion [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (π : X → Fin n → ℂ) (hπ : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) π) :
    PointAxioms (hol n X) ↔ ValueTests (hol n X) π := by
  refine tests_iff (A := hol n X) (fun _ hf => MDifferentiable.continuous hf) hol_closed π ?_
  intro i
  let P : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  exact (mdifferentiable_iff_differentiable.mpr P.differentiable).comp hπ

end Manifolds

section Tangent

variable {n : ℕ} [ChartedSpace (V n) X]

private lemma basis_separates {L : Fin n → Module.Dual ℂ (V n)}
    (h : LinearIndependent ℂ L) {v : V n} (hv : v ≠ 0) :
    ∃ i, L i v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have : Nonempty (Fin n) := ⟨i⟩
  by_contra! hn
  have htop : Submodule.span ℂ (range L) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank (by simp [V, Subspace.dual_finrank_eq])
  let T := Module.Dual.eval ℂ (V n) v
  have hsub : Submodule.span ℂ (range L) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hn i)
  apply hi
  exact LinearMap.mem_ker.mp (hsub (show (LinearMap.proj i : Module.Dual ℂ (V n)) ∈
    Submodule.span ℂ (range L) by rw [htop]; trivial))

private lemma coordinates_iff (π : X → V n)
    (hπ : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) π) :
    Coordinates n X ↔ Vertical π := by
  constructor
  · intro h x v hv _
    obtain ⟨F, hF, hL⟩ := h x
    obtain ⟨i, hi⟩ := basis_separates hL hv
    exact ⟨F i, hF i, hi⟩
  · intro h x
    let S : Set (Module.Dual ℂ (V n)) := {L | ∃ f ∈ hol n X, df n f x = L}
    have htop : Submodule.span ℂ S = ⊤ := by
      apply Submodule.span_eq_top_of_ne_zero
      intro v hv
      by_cases he : (mfderiv 𝓘(ℂ, V n) 𝓘(ℂ, V n) π x) v = 0
      · obtain ⟨f, hf, hne⟩ := h x v hv he
        exact ⟨df n f x, ⟨f, hf, rfl⟩, hne⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
        let P : V n →L[ℂ] ℂ := ContinuousLinearMap.proj i
        have hp := mdifferentiable_iff_differentiable.mpr P.differentiable
        refine ⟨df n (P ∘ π) x, ⟨_, hp.comp hπ, rfl⟩, ?_⟩
        change (mfderiv 𝓘(ℂ, V n) 𝓘(ℂ) (P ∘ π) x) v ≠ 0
        rw [mfderiv_comp x (hp _) (hπ x), mfderiv_eq_fderiv, P.fderiv]
        exact hi
    have hex := Submodule.exists_fun_fin_finrank_span_eq ℂ S
    have hn : Module.finrank ℂ (Submodule.span ℂ S) = n := by
      rw [htop, finrank_top, Subspace.dual_finrank_eq]
      simp [V]
    rw [hn] at hex
    obtain ⟨L, hL, _, hind⟩ := hex
    change ∀ i, ∃ f ∈ hol n X, df n f x = L i at hL
    choose F hF he using hL
    exact ⟨F, hF, by simpa only [he] using hind⟩

end Tangent

end OkaInterpolation

open OkaInterpolation

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07647.main := by
  intro n Y _ _ _ _ _ π hπ
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (V n) Y
  rw [Stein, hol_criterion π hπ, coordinates_iff π hπ]
  exact and_iff_right inferInstance

end
