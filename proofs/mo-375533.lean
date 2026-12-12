import OMAStatements.S_mo_375533

/-!
A finite subgroup cannot have a very small nontrivial element next to a
gap in its distances from the identity. Squaring would give a larger
element still on the near side of the gap. The sampling argument obtains
a robust version of this observation from approximate residuals.
The quartic example establishes why a fixed precision cannot suffice.
-/

namespace MO375533
open OMA.S_mo_375533 Filter
open scoped Topology
noncomputable section

variable {G X A : Type*} [Group G] [MetricSpace G] [MetricSpace X] [MulAction G X]
  {m : ℕ}

variable [IsIsometricSMul G G] [NormedRing A] [NormedAlgebra ℝ A]

omit [IsIsometricSMul G G] in
/-- Close to the identity, squaring strictly increases operator distance. -/
private lemma squareIncreases {ι : G →* A} (hι : Isometry ι) {g : G}
    (hp : 0 < dist g 1) (hu : dist g 1 < 1) :
    dist g 1 < dist (g*g) 1 := by
  have hd (x : G) : dist x 1 = ‖ι x - 1‖ := by
    rw [← hι.dist_eq, map_one, dist_eq_norm]
  rw [hd] at hp hu
  rw [hd, hd, map_mul]
  have he : (2:ℝ) • (ι g - 1) =
      ι g * ι g - 1 - (ι g - 1) * (ι g - 1) := by
    rw [two_smul]
    noncomm_ring
  have hb := norm_sub_le (ι g * ι g - 1) ((ι g - 1) * (ι g - 1))
  rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
  nlinarith [norm_mul_le (ι g - 1) (ι g - 1)]

/-- A missing annulus rules out small nonidentity subgroup elements.
The subgroup is unknown to the algorithm. -/
lemma separate {ι : G →* A} (hι : Isometry ι) (H : Subgroup G) [Finite H]
    {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/8)
    (hgap : ∀ h : H, dist h.val 1 < 3*r/2 ∨ 3*r < dist h.val 1)
    (a b : H) (hab : a ≠ b) : 3*r < dist a.val b.val := by
  classical
  let _ := Fintype.ofFinite H
  let small := Finset.univ.filter fun h : H => dist h.val 1 < 3*r/2
  have h1 : (1 : H) ∈ small := by simp [small]; linarith
  obtain ⟨y,hy,hmax⟩ := small.exists_max_image (fun h => dist h.val 1) ⟨1,h1⟩
  have hyv := (Finset.mem_filter.mp hy).2
  have hz : dist y.val 1 ≤ 0 := by
    by_contra! h
    have hb : dist (y*y).val 1 < 3*r := by
      have ht := dist_triangle (y.val*y.val) y.val 1
      have hd : dist (y.val*y.val) y.val = dist y.val 1 := by
        simpa using dist_mul_left y.val y.val 1
      change dist (y.val*y.val) 1 < _
      linarith
    have hs : y*y ∈ small :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgap (y*y)).resolve_right (not_lt.mpr hb.le)⟩
    exact (squareIncreases hι h (by linarith)).not_ge (hmax _ hs)
  have hd : dist (b⁻¹*a).val 1 = dist a.val b.val := by
    simpa using (dist_mul_left b.val (b.val⁻¹*a.val) 1).symm
  rw [← hd]
  rcases hgap (b⁻¹*a) with h | h
  · have hm := hmax (b⁻¹*a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hne : a.val ≠ b.val := by exact fun hh => hab (Subtype.ext hh)
    exact ((dist_pos.mpr hne).not_ge (hd ▸ hm.trans hz)).elim
  · exact h

end
end MO375533

namespace MO375533
open OMA.S_mo_375533 Filter
open scoped Topology
noncomputable section

variable {G X A : Type*} [Group G] [MetricSpace G] [MetricSpace X] [MulAction G X]
  {m : ℕ}

/-- Each cluster has a unique selected member, namely its least index. -/
lemma cluster {n : ℕ} {s : Fin m → G} {v : X} {H : Subgroup G}
    {r τ : ℝ} (hr : gap n s v = r) (hτ : 2*τ ≤ r)
    (hsep : ∀ a b : H, a ≠ b → 3*r < dist a.val b.val)
    (hc : ∀ i ∈ candidates n s v, ∃ a : H, dist (s i) a.val < τ)
    (hh : ∀ a : H, ∃ i ∈ candidates n s v, dist (s i) a.val < τ)
    (a : H) : ∃! i : ↥(selected n s v), dist (s i.val) a.val < τ := by
  classical
  let K := (candidates n s v).filter fun i => dist (s i) a.val < τ
  have hK : K.Nonempty := by
    obtain ⟨i,h,h'⟩ := hh a
    exact ⟨i,Finset.mem_filter.mpr ⟨h,h'⟩⟩
  let i := K.min' hK
  obtain ⟨hci,hia⟩ := Finset.mem_filter.mp (K.min'_mem hK)
  have hi : i ∈ selected n s v := by
    apply Finset.mem_filter.mpr
    refine ⟨hci, ?_⟩
    intro j hj hd
    rw [hr] at hd
    obtain ⟨b,hjb⟩ := hc j hj
    have hba : b = a := by
      by_contra hne
      have hpos : 0 < τ := dist_nonneg.trans_lt hjb
      have hbig := hsep b a hne
      have ht := dist_triangle b.val (s j) a.val
      have ht' := dist_triangle (s j) (s i) a.val
      rw [dist_comm b.val (s j)] at ht
      rw [dist_comm (s j) (s i)] at ht'
      change dist (s i) a.val < τ at hia
      linarith
    rw [hba] at hjb
    exact K.min'_le _ (Finset.mem_filter.mpr ⟨hj,hjb⟩)
  refine ⟨⟨i,hi⟩, hia, ?_⟩
  intro j hj
  obtain ⟨hjc,hmin⟩ := Finset.mem_filter.mp j.property
  apply Subtype.ext
  change j.val = i
  apply le_antisymm
  · apply hmin i hci
    rw [hr]
    change dist (s i) a.val < τ at hia
    have ht := dist_triangle (s j.val) a.val (s i)
    rw [dist_comm a.val] at ht
    linarith
  · exact K.min'_le _ (Finset.mem_filter.mpr ⟨hjc,hj⟩)

lemma matching {n : ℕ} {s : Fin m → G} {v : X} {H : Subgroup G}
    {τ : ℝ} (hτ : 2*τ ≤ gap n s v)
    (hsep : ∀ a b : H, a ≠ b → 3*gap n s v < dist a.val b.val)
    (hc : ∀ i ∈ candidates n s v, ∃ a : H, dist (s i) a.val < τ)
    (hh : ∀ a : H, ∃ i ∈ candidates n s v, dist (s i) a.val < τ) :
    ∃ e : ↥(selected n s v) ≃ ↥H, ∀ i : ↥(selected n s v), dist (s i.val) (e i).val < τ := by
  classical
  have h : ∀ i : ↥(selected n s v), ∃ a : H, dist (s i.val) a.val < τ :=
    fun i => hc i.val (Finset.mem_filter.mp i.property).1
  choose f hf using h
  have unique (i : ↥(selected n s v)) (a : H) (ha : dist (s i.val) a.val < τ) :
      f i = a := by
    by_contra hne
    have ht := dist_triangle (f i).val (s i.val) a.val
    rw [dist_comm (f i).val (s i.val)] at ht
    have hpos : 0 < τ := dist_nonneg.trans_lt ha
    linarith [hsep (f i) a hne, hf i]
  have hcl (a : H) := cluster rfl hτ hsep hc hh a
  have hinj : Function.Injective f := by
    intro i j he
    exact (hcl (f j)).unique (he ▸ hf i) (hf j)
  have hsur : Function.Surjective f := by
    intro a
    obtain ⟨i,hi,_⟩ := hcl a
    exact ⟨i, unique i a hi⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩, hf⟩

end
end MO375533

namespace MO375533
open OMA.S_mo_375533 Filter
open scoped Topology
noncomputable section

variable {G X A : Type*} [Group G] [MetricSpace G] [MetricSpace X] [MulAction G X]
  {m : ℕ}

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma small_scale : Tendsto scale atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) + 8) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ) + 8 by linarith) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

lemma scale_mul_lt (C : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, C * scale n < τ := by
  have h : Tendsto (fun n => C * scale n) atTop (𝓝 0) := by
    simpa using small_scale.const_mul C
  exact h.eventually (gt_mem_nhds hτ)

lemma orbit_continuous (x : X) {C : ℝ}
    (hl : ∀ a b : G, dist (a • x) (b • x) ≤ C * dist a b) :
    Continuous (fun g : G => g • x) := by
  have h : LipschitzWith C.toNNReal (fun g : G => g • x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    exact (hl a b).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) dist_nonneg)
  exact h.continuous

variable [CompactSpace G]

lemma finiteStab {x : X} (hc : Continuous (fun g : G => g • x))
    (hd : DiscreteTopology (MulAction.stabilizer G x)) :
    Finite (MulAction.stabilizer G x) := by
  have hcl : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_eq hc continuous_const
  let _ : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.mp hcl.isCompact
  exact finite_of_compact_of_discrete

private lemma near_zero {x : X} (hc : Continuous (fun g : G => g • x))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : G, dist (a • x) x < δ →
      ∃ h : MulAction.stabilizer G x, dist a h.val < τ := by
  let F := {g : G | ∀ h : MulAction.stabilizer G x, τ ≤ dist g h.val}
  have hclosed : IsClosed F := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_id.dist continuous_const)
  rcases F.eq_empty_or_nonempty with he | he
  · refine ⟨1, one_pos, fun a _ => ?_⟩
    by_contra! hf
    have ha : a ∈ F := hf
    simp [he] at ha
  obtain ⟨b,hb,hm⟩ := hclosed.isCompact.exists_isMinOn he
    (hc.dist (continuous_const (y:=x))).continuousOn
  refine ⟨dist (b • x) x, ?_, ?_⟩
  · apply dist_pos.mpr
    intro h
    exact hτ.not_ge (by simpa using hb (⟨b,h⟩ : MulAction.stabilizer G x))
  · intro a ha
    by_contra! hn
    exact ha.not_ge (hm hn)

variable [IsIsometricSMul G X]

omit [MetricSpace G] [CompactSpace G] in
private lemma residual (a : G) (v x : X) :
    |dist (a • v) v - dist (a • x) x| ≤ 2 * dist v x := by
  simpa [Real.dist_eq, dist_smul, two_mul] using dist_dist_dist_le (a • v) v (a • x) x

lemma candidates_close {x : X} (hc : Continuous (fun g : G => g • x))
    {τ : ℝ} (hτ : 0 < τ)
    {v : ℕ → X} (hv : ∀ n, dist (v n) x ≤ scale n)
    {m : ℕ → ℕ} (s : ∀ n, Fin (m n) → G) :
    ∀ᶠ n in atTop, ∀ i ∈ candidates n (s n) (v n),
      ∃ h : MulAction.stabilizer G x, dist (s n i) h.val < τ := by
  obtain ⟨δ,hδ,hn⟩ := near_zero hc hτ
  filter_upwards [scale_mul_lt 5 hδ] with n he
  intro i hi
  apply hn
  have hb := (abs_le.mp (residual (s n i) (v n) x)).1
  have ht := (Finset.mem_filter.mp hi).2
  linarith [hv n]

omit [CompactSpace G] in
lemma candidates_cover {x : X} {C : ℝ}
    (hl : ∀ a b : G, dist (a • x) (b • x) ≤ C * dist a b)
    {τ : ℝ} (hτ : 0 < τ)
    {v : ℕ → X} (hv : ∀ n, dist (v n) x ≤ scale n)
    {m : ℕ → ℕ} {s : ∀ n, Fin (m n) → G}
    (hs : ∀ n (g : G), ∃ i, dist (s n i) g ≤ scale n ^ 2) :
    ∀ᶠ n in atTop, ∀ h : MulAction.stabilizer G x,
      ∃ i ∈ candidates n (s n) (v n), dist (s n i) h.val < τ := by
  have hh : Tendsto (fun n => scale n ^ 2) atTop (𝓝 0) := by
    simpa using small_scale.pow 2
  filter_upwards [scale_mul_lt |C| one_pos, hh.eventually (gt_mem_nhds hτ)] with n hC he
  intro h
  obtain ⟨i,hi⟩ := hs n h.val
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi.trans_lt he⟩
  have hh := hl (s n i) h.val
  rw [show h.val • x = x from h.property] at hh
  have hb := (abs_le.mp (residual (s n i) (v n) x)).2
  have hd := (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg).trans
    (mul_le_mul_of_nonneg_left hi (abs_nonneg C))
  have h' : |C| * scale n ^ 2 ≤ scale n := by
    nlinarith [mul_le_mul_of_nonneg_right hC.le (scale_pos n).le]
  linarith [hv n]

end
end MO375533

/-!
Fixed precision cannot guarantee the exact order, even for the concrete
orthogonal action on symmetric traceless tensors of degree four. We use
the equivalent homogeneous harmonic quartics in three real variables.
-/
namespace MO375533.Quartic
open scoped RealInnerProductSpace
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev O := V ≃ₗᵢ[ℝ] V

def base (x : V) : ℝ := 5 * (∑ i, x i ^ 4) - 3 * (‖x‖^2)^2

def zonal (x : V) : ℝ := 35 * x 2 ^ 4 - 30 * x 2 ^ 2 * ‖x‖^2 + 3 * (‖x‖^2)^2

def perturbed (c : ℝ) (x : V) := base x + c * zonal x

def fixes (p : V → ℝ) : Set O := {g | ∀ x, p (g x) = p x}

open MvPolynomial in
def harmonicForm (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  let r := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
  5 * (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4) - 3 * r^2 +
    C c * (35 * X 2 ^ 4 - 30 * X 2 ^ 2 * r + 3 * r^2)

open MvPolynomial in
lemma evaluate (c : ℝ) (x : V) :
    eval (fun i => x i) (harmonicForm c) = perturbed c x := by
  simp [harmonicForm, perturbed, base, zonal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  ring

open MvPolynomial in
set_option maxHeartbeats 800000 in
lemma harmonic (c : ℝ) :
    (∑ i : Fin 3, pderiv i (pderiv i (harmonicForm c))) = 0 := by
  have h2 (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv (R:=ℝ) i).map_natCast 2
  have h3 (i : Fin 3) : pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv (R:=ℝ) i).map_natCast 3
  have h4 (i : Fin 3) : pderiv i (4 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv (R:=ℝ) i).map_natCast 4
  have h5 (i : Fin 3) : pderiv i (5 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv (R:=ℝ) i).map_natCast 5
  have h30 (i : Fin 3) : pderiv i (30 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv (R:=ℝ) i).map_natCast 30
  have h35 (i : Fin 3) : pderiv i (35 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv (R:=ℝ) i).map_natCast 35
  simp [harmonicForm, Fin.sum_univ_succ, pderiv_X, Pi.single_apply, h2, h3, h4, h5, h30, h35]
  ring

def axis (i : Fin 3) : V := EuclideanSpace.single i 1

@[simp] lemma norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

@[simp] lemma base_axis (i : Fin 3) : base (axis i) = 2 := by
  unfold base
  rw [norm_axis]
  fin_cases i <;> norm_num [axis, Fin.sum_univ_succ, PiLp.single_apply]

@[simp] lemma zonal_axis : zonal (axis 2) = 8 := by
  unfold zonal
  rw [norm_axis]
  norm_num [axis]

lemma coord_bound {x : V} (hx : ‖x‖ = 1) (i : Fin 3) : x i ^ 2 ≤ 1 := by
  have h := Finset.single_le_sum (f:= fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [← EuclideanSpace.real_norm_sq_eq, hx, one_pow] using h

lemma base_bound {x : V} (hx : ‖x‖ = 1) : base x ≤ 2 := by
  have h : (∑ i, x i ^ 4) ≤ ∑ i, x i ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      nlinarith [mul_le_mul_of_nonneg_left (coord_bound hx i) (sq_nonneg (x i))]
  rw [← EuclideanSpace.real_norm_sq_eq,hx] at h
  unfold base
  rw [hx]
  linarith

lemma coord_cases {x : V} (hx : ‖x‖ = 1) (hb : base x = 2) (i : Fin 3) :
    x i = -1 ∨ x i = 0 ∨ x i = 1 := by
  have h : (∑ j, x j ^ 4) = ∑ j, x j ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq,hx]
    unfold base at hb
    rw [hx] at hb
    linarith
  have he : x i ^ 4 = x i ^ 2 := (Finset.sum_eq_sum_iff_of_le
    (fun j _ => show x j ^ 4 ≤ x j ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left (coord_bound hx j) (sq_nonneg (x j))])).mp h i
        (Finset.mem_univ _)
  have hz : (x i + 1) * x i * x i * (x i - 1) = 0 := by nlinarith
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hz
  tauto

end
end MO375533.Quartic

namespace MO375533.Quartic
open scoped RealInnerProductSpace
noncomputable section

lemma finite_base : (fixes base).Finite := by
  classical
  let S : Finset ℝ := {-1,0,1}
  let f : ↥(fixes base) → (Fin 3 → Fin 3 → ↥S) := fun g i j =>
    ⟨(g.val (axis i)) j, by
      have hn : ‖g.val (axis i)‖ = 1 := by simp
      have hb : base (g.val (axis i)) = 2 := (g.property _).trans (base_axis i)
      simpa [S] using coord_cases hn hb j⟩
  have hi : Function.Injective f := by
    intro g h he
    have hb (i : Fin 3) : g.val (axis i) = h.val (axis i) := by
      ext j
      exact congrArg Subtype.val (congrFun (congrFun he i) j)
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro x
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← b.sum_repr x, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    have hax : b i = axis i := EuclideanSpace.basisFun_apply _ _ i
    rw [hax, hb]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hi)

private lemma axial {c : ℝ} (hc : 0 < c) {g : O} (hg : g ∈ fixes (perturbed c)) :
    (g (axis 2)) 2 ^ 2 = 1 := by
  let y := g (axis 2)
  have hy : ‖y‖ = 1 := by simp [y]
  have hb : base y ≤ 2 := base_bound hy
  have h : base y + c * zonal y = 2 + c * 8 := by
    simpa [perturbed,y] using hg (axis 2)
  have hu := coord_bound hy 2
  have hz : 8 ≤ zonal y := by nlinarith
  unfold zonal at hz
  rw [hy] at hz
  change y 2 ^ 2 = _
  by_contra he
  nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hu he))
    (show 0 < 7 * y 2 ^ 2 + 1 by positivity)]

private lemma zonal_fixed {c : ℝ} (hc : 0 < c) {g : O}
    (hg : g ∈ fixes (perturbed c)) (x : V) : zonal (g x) = zonal x := by
  let y := g (axis 2)
  have h : y 2 ^ 2 = 1 := axial hc hg
  have hy := EuclideanSpace.real_norm_sq_eq y
  rw [show ‖y‖ = 1 by simp [y], Fin.sum_univ_succ] at hy
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero] at hy
  have h₀ : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
  have h₁ : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
  have hm : y 2 * g x 2 = x 2 := by
    have he : ⟪y,g x⟫ = x 2 := by
      rw [show y = g (axis 2) from rfl,g.inner_map_map]
      simp [axis,EuclideanSpace.inner_single_left]
    simpa [PiLp.inner_apply, Fin.sum_univ_succ,h₀,h₁,mul_comm] using he
  have he : g x 2 ^ 2 = x 2 ^ 2 := by
    have hh := congrArg (fun t : ℝ => t^2) hm
    simpa [mul_pow, h] using hh
  unfold zonal
  rw [g.norm_map, he]
  nlinarith [congrArg (fun t : ℝ => t^2) he]

lemma strictly_smaller {c : ℝ} (hc : 0 < c) : fixes (perturbed c) ⊂ fixes base := by
  constructor
  · intro g hg x
    have he := hg x
    unfold perturbed at he
    rw [zonal_fixed hc hg] at he
    exact add_right_cancel he
  · intro h
    let σ := Equiv.swap (0 : Fin 3) 2
    let g : O := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    have hg : g ∈ fixes base := by
      intro x
      unfold base
      rw [g.norm_map]
      have hx (i : Fin 3) : g x i = x (σ.symm i) := rfl
      simp_rw [hx]
      rw [Equiv.sum_comp σ.symm (fun i => x i ^ 4)]
    have hh := axial hc (h hg)
    have hzero : g (axis 2) 2 = 0 := by
      change axis 2 (σ.symm 2) = 0
      simp [σ, axis]
    rw [hzero] at hh
    norm_num at hh

/-- Arbitrarily close tensor data with distinct finite stabilizer orders. -/
theorem uncertain_order (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      (∀ x : V, ‖x‖ = 1 → |perturbed c x - base x| < ε) ∧
      (fixes (perturbed c)).Finite ∧ (fixes base).Finite ∧
        (fixes (perturbed c)).ncard < (fixes base).ncard := by
  let c := ε / 100
  have hc : 0 < c := by unfold c; positivity
  have h := strictly_smaller hc
  refine ⟨c,hc,?_,finite_base.subset h.1,finite_base,Set.ncard_lt_ncard h finite_base⟩
  intro x hx
  have hb : |zonal x| ≤ 68 := by
    have ht := coord_bound hx 2
    have he : x 2 ^ 4 ≤ 1 := by nlinarith [sq_nonneg (x 2)]
    unfold zonal
    rw [hx]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2 ^ 2)], by nlinarith [sq_nonneg (x 2)]⟩
  rw [perturbed,add_sub_cancel_left,abs_mul,abs_of_pos hc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hc.le) (by unfold c; linarith)

end
end MO375533.Quartic

namespace MO375533
open OMA.S_mo_375533 Filter
open scoped Topology
noncomputable section

variable {G X A : Type*} [Group G] [MetricSpace G] [MetricSpace X] [MulAction G X]
  {m : ℕ}

lemma splitScale (H : Subgroup G) [Finite H] :
    ∃ j, ∀ h : H, h = 1 ∨ 5 * scale j < dist h.val 1 := by
  suffices h : ∀ᶠ j in atTop, ∀ h : H, h = 1 ∨ 5 * scale j < dist h.val 1 from h.exists
  rw [eventually_all]
  intro h
  by_cases he : h = 1
  · exact Eventually.of_forall fun _ => Or.inl he
  · have hn : h.val ≠ 1 := fun e => he (Subtype.ext e)
    exact (scale_mul_lt 5 (dist_pos.mpr hn)).mono fun _ l => .inr l

lemma gap_control {s : Fin m → G} {n j : ℕ} {v : X} {H : Subgroup G}
    {τ : ℝ} (hp : 0 < τ) (hτ : 4*τ ≤ scale j)
    (hle : j ≤ n) (hstep : ∀ h : H, h = 1 ∨ 5 * scale j < dist h.val 1)
    (hc : ∀ i ∈ candidates n s v, ∃ a : H, dist (s i) a.val < τ)
    (hh : ∀ a : H, ∃ i ∈ candidates n s v, dist (s i) a.val < τ) :
    4 * τ ≤ gap n s v ∧ gap n s v ≤ 1/8 ∧
      ∀ a : H, dist a.val 1 < 3 * gap n s v / 2 ∨ 3 * gap n s v < dist a.val 1 := by
  have hmem : scale j ∈ radii n s v := by
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega), rfl⟩
    intro i hi
    obtain ⟨a,ha⟩ := hc i hi
    rcases hstep a with he | he
    · subst a
      change dist (s i) 1 < τ at ha
      exact .inl (by linarith)
    · have h := dist_triangle a.val (s i) 1
      rw [dist_comm a.val (s i)] at h
      exact .inr (by linarith)
  have hlo : 4 * τ ≤ gap n s v := hτ.trans ((radii n s v).le_max' _ hmem)
  have hmg : gap n s v ∈ radii n s v := Finset.max'_mem _ _
  rw [radii, Finset.mem_insert] at hmg
  rcases hmg with hz | hg
  · linarith
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hg
  refine ⟨hlo, ?_, ?_⟩
  · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    rw [← hk, scale, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by simp)
  · intro a
    obtain ⟨i,hi,ha⟩ := hh a
    rcases he i hi with h | h
    · have ht := dist_triangle a.val (s i) 1
      rw [dist_comm a.val (s i)] at ht
      exact .inl (by linarith)
    · exact .inr (by linarith [dist_triangle (s i) a.val 1])

end
end MO375533

open MO375533 OMA.S_mo_375533 Filter

theorem OMA.solution : type_of% @OMA.S_mo_375533.main := by
  intro G X A _ _ _ _ _ _ _ _ _ ι hι x hd hl v m s hv hs ε hε
  obtain ⟨C,hl⟩ := hl
  have hc := orbit_continuous x hl
  let H := MulAction.stabilizer G x
  let _ : Finite H := finiteStab hc hd
  obtain ⟨j,hj⟩ := splitScale H
  let τ := min ε (scale j / 4)
  have hτ : 0 < τ := lt_min hε (div_pos (scale_pos j) (by norm_num))
  have ht : 4 * τ ≤ scale j := by linarith [show τ ≤ scale j / 4 from min_le_right _ _]
  filter_upwards [eventually_ge_atTop j, candidates_close hc hτ hv s,
    candidates_cover hl hτ hv hs] with n hn ht₁ ht₂
  obtain ⟨hlo,hup,hgap⟩ := gap_control hτ ht hn hj ht₁ ht₂
  have hsep := separate hι H (by linarith) hup hgap
  obtain ⟨e,he⟩ := matching (by linarith) hsep ht₁ ht₂
  exact ⟨by simpa [H] using Nat.card_congr e, e, fun i => (he i).trans_le (min_le_left _ _)⟩
