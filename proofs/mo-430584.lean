import OMAStatements.S_mo_430584

section Mo430584Block

open Filter Matrix Matrix.SpecialLinearGroup Topology
open scoped Topology

namespace MO430584

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalElement (D : ι → ℝ) (hD : (Matrix.diagonal D).det = 1) :
    Matrix.SpecialLinearGroup ι ℝ := ⟨Matrix.diagonal D, hD⟩

private theorem diagonal_shear {D : ι → ℝ} (hD : (Matrix.diagonal D).det = 1)
    {i j : ι} (hij : i ≠ j) (hj : D j ≠ 0) (c : ℝ) :
    diagonalElement D hD * transvection hij c =
      transvection hij (c * (D i / D j)) * diagonalElement D hD := by
  apply Subtype.ext
  change Matrix.diagonal D * (1 + Matrix.single i j c) =
    (1 + Matrix.single i j (c * (D i / D j))) * Matrix.diagonal D
  simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul]
  congr 1
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb]
  subst a
  subst b
  field_simp

private theorem continuous_shear {i j : ι} (hij : i ≠ j) :
    Continuous (fun c : ℝ => transvection hij c) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun c : ℝ => (1 : Matrix ι ι ℝ) + Matrix.single i j c)
  apply continuous_const.add
  apply continuous_pi fun a => continuous_pi fun b => ?_
  by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h] <;> fun_prop

private theorem shear_fixed {X : Type*} [MetricSpace X]
    [MulAction (Matrix.SpecialLinearGroup ι ℝ) X]
    [ContinuousSMul (Matrix.SpecialLinearGroup ι ℝ) X]
    [IsIsometricSMul (Matrix.SpecialLinearGroup ι ℝ) X]
    {D : ι → ℝ} (hD : (Matrix.diagonal D).det = 1) (hpos : ∀ i, 0 < D i)
    {x : X} (hfix : diagonalElement D hD • x = x)
    {i j : ι} (hij : i ≠ j) (hneq : D i ≠ D j) (c : ℝ) :
    transvection hij c • x = x := by
  let r := D i / D j
  have hr : 0 < r := div_pos (hpos i) (hpos j)
  have hr1 : r ≠ 1 := by
    intro h
    apply hneq
    exact (div_eq_one_iff_eq (hpos j).ne').mp h
  let d := diagonalElement D hD
  have hstep (b : ℝ) :
      dist (transvection hij b • x) x = dist (transvection hij (b * r) • x) x := by
    calc
      _ = dist (d • (transvection hij b • x)) (d • x) :=
        ((isometry_smul X d).dist_eq _ _).symm
      _ = _ := by
        dsimp only [d, r]
        rw [← mul_smul, diagonal_shear hD hij (hpos j).ne', mul_smul, hfix]
  have hzero (q : ℝ) (hq : 0 ≤ q) (hqlt : q < 1)
      (heq : ∀ b : ℝ,
        dist (transvection hij b • x) x = dist (transvection hij (b * q) • x) x) :
      transvection hij c • x = x := by
    have hconst : ∀ k : ℕ,
        dist (transvection hij (c * q ^ k) • x) x = dist (transvection hij c • x) x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ← heq, ih]
    have ht : Tendsto (fun k : ℕ => c * q ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hqlt).const_mul c
    have hcont : Continuous (fun b : ℝ => dist (transvection hij b • x) x) :=
      ((continuous_shear hij).smul continuous_const).dist continuous_const
    have hl := hcont.continuousAt.tendsto.comp ht
    change Tendsto (fun k : ℕ => dist (transvection hij (c * q ^ k) • x) x)
      atTop (𝓝 (dist (transvection hij 0 • x) x)) at hl
    simp only [hconst, transvection_coeff_zero, one_smul, dist_self] at hl
    exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl)
  rcases hr1.lt_or_gt with h | h
  · exact hzero r hr.le h hstep
  · apply hzero r⁻¹ (inv_nonneg.mpr hr.le) ((inv_lt_one₀ hr).mpr h)
    intro b
    have hb := hstep (b * r⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at hb
    exact hb.symm

private theorem shear_commute_up_to {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (a : ℝ) :
    transvection hik a * transvection hkj (1 : ℝ) =
      transvection hij a * (transvection hkj (1 : ℝ) * transvection hik a) := by
  apply Subtype.ext
  simp only [coe_mul, transvection_coe, Matrix.add_mul, Matrix.mul_add, mul_one, one_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm, add_zero]
  abel

private theorem diag_factor {i j : ι} (hij : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a =
      diag2n hij a ha *
        (transvection hij (1 : ℝ) * transvection hij.symm (-1 : ℝ) *
          transvection hij (1 : ℝ)) := by
  have hW (b : ℝ) (hb : b ≠ 0) :
      (((transvection hij b * transvection hij.symm (-b⁻¹) * transvection hij b :
          Matrix.SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)) =
        1 + Matrix.single i i (-1) + Matrix.single j j (-1) +
            Matrix.single i j b + Matrix.single j i (-b⁻¹) := by
    simp only [coe_mul, transvection_coe, Matrix.add_mul, Matrix.mul_add, mul_one, one_mul,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, mul_neg, mul_inv_cancel₀ hb, neg_mul, inv_mul_cancel₀ hb, ← Matrix.single_neg]
    abel
  apply Subtype.ext
  rw [hW a ha, coe_mul, diag2n_coe]
  have hw := hW (1 : ℝ) one_ne_zero
  simp only [inv_one] at hw
  rw [hw]
  ext u v
  rw [Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i = u
  · subst u
    by_cases vi : i = v
    · subst v
      simp [hij.symm]
    · by_cases vj : j = v
      · subst v
        simp [hij, hij.symm]
      · simp [vi, vj, hij.symm]
  · by_cases hj : j = u
    · subst u
      by_cases vj : j = v
      · subst v
        simp [hij, hij.symm]
      · by_cases vi : i = v
        · subst v
          simp [hij, hij.symm]
        · simp [vi, vj, hij, hij.symm]
    · simp [hi, hj, Ne.symm hi, Ne.symm hj]

theorem fixed_of_positive_nonconstant_diagonal {X : Type*} [MetricSpace X]
    [MulAction (Matrix.SpecialLinearGroup ι ℝ) X]
    [ContinuousSMul (Matrix.SpecialLinearGroup ι ℝ) X]
    [IsIsometricSMul (Matrix.SpecialLinearGroup ι ℝ) X]
    {D : ι → ℝ} (hD : (Matrix.diagonal D).det = 1) (hpos : ∀ i, 0 < D i)
    (hsep : ∃ i j, D i ≠ D j)
    {x : X} (hfix : diagonalElement D hD • x = x) :
    ∀ g : Matrix.SpecialLinearGroup ι ℝ, g • x = x := by
  obtain ⟨i₀, j₀, hsep⟩ := hsep
  let : Nontrivial ι := ⟨⟨i₀, j₀, fun h => hsep (congrArg D h)⟩⟩
  have ht (i j : ι) (hij : i ≠ j) (a : ℝ) : transvection hij a • x = x := by
    by_cases h : D i = D j
    · have hex : ∃ k, D i ≠ D k := by
        by_cases hi : D i = D i₀
        · exact ⟨j₀, hi.trans_ne hsep⟩
        · exact ⟨i₀, hi⟩
      obtain ⟨k, hk⟩ := hex
      have hik : i ≠ k := fun h => hk (congrArg D h)
      have hkj : k ≠ j := fun h' => hk (h.trans (congrArg D h').symm)
      have h₁ := shear_fixed hD hpos hfix hik hk a
      have h₂ := shear_fixed hD hpos hfix hkj (hk.symm.trans_eq h) 1
      have hc := congrArg (fun g : Matrix.SpecialLinearGroup ι ℝ => g • x)
        (shear_commute_up_to hij hik hkj a)
      simpa only [mul_smul, h₁, h₂] using hc.symm
    · exact shear_fixed hD hpos hfix hij h a
  intro g
  apply diagonal_transvection_induction' (fun g => g • x = x) g
  · intro i j hij a ha
    have h := congrArg (fun g : Matrix.SpecialLinearGroup ι ℝ => g • x) (diag_factor hij ha)
    simpa only [mul_smul, ht] using h.symm
  · exact ht
  · intro A B hA hB
    simpa only [mul_smul, hB] using hA

end MO430584

end Mo430584Block

section Mo430584Transitive

open Filter MeasureTheory Measure Set

namespace MO430584

/-- S-finite invariant measures for a jointly measurable transitive action are
ergodic when the group has a nonzero S-finite left invariant measure. -/
theorem ergodicSMul_of_transitive {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    [MulAction.IsPretransitive G X]
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulLeftInvariant]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] :
    ErgodicSMul G X μ := by
  refine ⟨fun {s} hsm hs ↦ ?_⟩
  suffices (∃ᵐ x ∂μ, x ∈ s) → ∀ᵐ x ∂μ, x ∈ s by
    simp only [eventuallyConst_set, ← not_frequently]
    exact or_not_of_imp this
  intro hμs
  have hgood : ∀ᵐ x ∂μ, ∀ᵐ g ∂ν, (g • x ∈ s ↔ x ∈ s) := by
    rw [ae_ae_comm]
    · exact ae_of_all _ fun g ↦ (hs g).mem_iff
    · exact ((hsm.preimage <| measurable_snd.smul measurable_fst).mem.iff
        (hsm.preimage measurable_fst).mem).setOf
  obtain ⟨a, ha, ha_good⟩ := (hμs.and_eventually hgood).exists
  have ha_orbit : ∀ᵐ g ∂ν, g • a ∈ s := ha_good.mono fun _ hg ↦ hg.mpr ha
  filter_upwards [hgood] with x hx
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G a x
  have hx_orbit : ∀ᵐ g ∂ν, g • x ∈ s := by
    simpa only [mul_smul, hk] using
      (quasiMeasurePreserving_mul_right ν k).ae ha_orbit
  obtain ⟨g, hg, hgs⟩ := (hx.and hx_orbit).exists
  exact hg.mp hgs

end MO430584

end Mo430584Transitive

section Mo430584Quotient

open Matrix MeasureTheory Topology

namespace MO430584

open MeasureTheory.Measure

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]

theorem ergodicSMul_cosets (μ : Measure (G ⧸ Γ)) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G (G ⧸ Γ) μ] : ErgodicSMul G (G ⧸ Γ) μ := by
  have : MeasurableSMul₂ G (G ⧸ Γ) := ⟨continuous_smul.measurable⟩
  exact ergodicSMul_of_transitive (haar : Measure G) μ

end Quotient

section Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev SLReal (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  SpecialLinearGroup ι ℝ

local instance slMeasurableSpace : MeasurableSpace (SLReal ι) := borel _
local instance slBorelSpace : BorelSpace (SLReal ι) := ⟨rfl⟩

local instance slLocallyCompact : LocallyCompactSpace (SLReal ι) :=
  letI : LocallyCompactSpace (Matrix ι ι ℝ) := inferInstanceAs (LocallyCompactSpace (ι → ι → ℝ))
  SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

local instance slSecondCountable : SecondCountableTopology (SLReal ι) :=
  letI : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

/-- The image of the integral special linear group in the real group. -/
def integralSubgroup : Subgroup (SLReal ι) :=
  (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

instance integralSubgroup_closed : IsClosed (integralSubgroup (ι := ι) : Set (SLReal ι)) :=
  Int.isClosedEmbedding_coe_real.specialLinearGroup_map.isClosed_range

theorem ergodicSMul_specialLinearCosets (Γ : Subgroup (SLReal ι))
    {mX : MeasurableSpace (SLReal ι ⧸ Γ)} [BorelSpace (SLReal ι ⧸ Γ)]
    (μ : Measure (SLReal ι ⧸ Γ)) [IsFiniteMeasure μ]
    [SMulInvariantMeasure (SLReal ι) (SLReal ι ⧸ Γ) μ] :
    ErgodicSMul (SLReal ι) (SLReal ι ⧸ Γ) μ :=
  ergodicSMul_cosets Γ μ

theorem innerRegularCompactLTTop_specialLinearCosets (Γ : Subgroup (SLReal ι))
    [IsClosed (Γ : Set (SLReal ι))] {mX : MeasurableSpace (SLReal ι ⧸ Γ)}
    [BorelSpace (SLReal ι ⧸ Γ)] (μ : Measure (SLReal ι ⧸ Γ)) [IsFiniteMeasure μ] :
    μ.InnerRegularCompactLTTop :=
  inferInstance

end Topology

end MO430584

end Mo430584Quotient

section Mo430584Flow

open Matrix Topology MeasureTheory

namespace MO430584

noncomputable def flowEntry (m n : ℕ) (t : ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun _ ↦ Real.exp (t / m)) (fun _ ↦ Real.exp (-t / n))

theorem flowEntry_pos (m n : ℕ) (t : ℝ) (i : Fin m ⊕ Fin n) :
    0 < flowEntry m n t i := by
  cases i <;> exact Real.exp_pos _

theorem flowEntry_ne (m n : ℕ) (hm : 0 < m) (hn : 0 < n) {t : ℝ} (ht : t ≠ 0)
    (i : Fin m) (j : Fin n) :
    flowEntry m n t (Sum.inl i) ≠ flowEntry m n t (Sum.inr j) := by
  intro h
  have he : t / (m : ℝ) = -t / (n : ℝ) := Real.exp_injective h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · exact (div_neg_of_neg_of_pos hneg hm').not_gt
      (he.symm ▸ div_pos (neg_pos.mpr hneg) hn')
  · exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hn').not_gt
      (he ▸ div_pos hpos hm')

noncomputable def flowMatrix (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    SpecialLinearGroup (Fin m ⊕ Fin n) ℝ :=
  ⟨diagonal (flowEntry m n t), by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (diagonal (flowEntry m n t)).det = 1
    rw [det_diagonal, Fintype.prod_sum_type]
    simp only [flowEntry, Sum.elim_inl, Sum.elim_inr, Fin.prod_const, ← Real.exp_nat_mul,
      ← Real.exp_add]
    have hl : (m : ℝ) * (t / m) = t := by field_simp
    have hr : (n : ℝ) * (-t / n) = -t := by field_simp
    rw [hl, hr, add_neg_cancel, Real.exp_zero]⟩

end MO430584

end Mo430584Flow

section Mo430584Ergodic

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace MO430584

private def koopmanHom (G : Type*) [Group G] : G →* DomMulAct G where
  toFun g := DomMulAct.mk g⁻¹
  map_one' := by simp [DomMulAct.mk_one]
  map_mul' g h := by simp only [_root_.mul_inv_rev, DomMulAct.mk_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem ergodic_positive_diagonal {X : Type*} [TopologicalSpace X] [R1Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction (Matrix.SpecialLinearGroup ι ℝ) X] [ContinuousSMul (Matrix.SpecialLinearGroup ι ℝ) X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [ErgodicSMul (Matrix.SpecialLinearGroup ι ℝ) X μ]
    {D : ι → ℝ} (hD : (Matrix.diagonal D).det = 1) (hpos : ∀ i, 0 < D i)
    (hsep : ∃ i j, D i ≠ D j) :
    Ergodic (fun x : X => diagonalElement D hD • x) μ := by
  classical
  let d := diagonalElement D hD
  refine ⟨measurePreserving_smul d μ, ?_⟩
  refine ⟨fun {s} hs hds => ?_⟩
  let E := Lp ℝ 2 μ
  let f : E := indicatorConstLp 2 hs (measure_ne_top μ s) 1
  have hind (g : (Matrix.SpecialLinearGroup ι ℝ)) :
      DomMulAct.mk g • f = f ↔ (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s := by
    have hf : ⇑f =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hg : ⇑(DomMulAct.mk g • f) =ᵐ[μ]
        ((fun x : X => g • x) ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
      rw [DomMulAct.mk_smul_indicatorConstLp]
      exact indicatorConstLp_coeFn
    constructor
    · intro h
      rw [h] at hg
      filter_upwards [hg.symm.trans hf] with x hx
      have : (x ∈ ((fun x : X => g • x) ⁻¹' s)) =
          (x ∈ s) := by
        by_cases hi : x ∈ ((fun x : X => g • x) ⁻¹' s) <;> by_cases hj : x ∈ s <;>
          simp_all
      exact this
    · intro h
      exact Lp.ext
        (hg.trans ((indicator_ae_eq_of_ae_eq_set h).trans hf.symm))
  have hd : DomMulAct.mk d • f = f := (hind d).mpr (Filter.EventuallyEq.of_eq hds)
  have hd' : DomMulAct.mk d⁻¹ • f = f := by
    rw [DomMulAct.mk_inv, inv_smul_eq_iff]
    exact hd.symm
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : MeasurableSpace (Matrix.SpecialLinearGroup ι ℝ) := borel (Matrix.SpecialLinearGroup ι ℝ)
  let : BorelSpace (Matrix.SpecialLinearGroup ι ℝ) := ⟨rfl⟩
  letI : MulAction (Matrix.SpecialLinearGroup ι ℝ) E := MulAction.compHom E (koopmanHom (Matrix.SpecialLinearGroup ι ℝ))
  let : IsIsometricSMul (Matrix.SpecialLinearGroup ι ℝ) E := ⟨fun g => isometry_smul E (koopmanHom (Matrix.SpecialLinearGroup ι ℝ) g)⟩
  let : ContinuousSMul (Matrix.SpecialLinearGroup ι ℝ) E :=
    ⟨by
      have hK : Continuous (koopmanHom (Matrix.SpecialLinearGroup ι ℝ)) :=
        DomMulAct.continuous_mk.comp continuous_inv
      exact (hK.comp continuous_fst).smul continuous_snd⟩
  have hfull := fixed_of_positive_nonconstant_diagonal hD hpos hsep (X := E) hd'
  refine MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq (Matrix.SpecialLinearGroup ι ℝ) hs.nullMeasurableSet ?_
  intro g
  apply (hind g).mp
  have h := hfull g⁻¹
  change DomMulAct.mk (g⁻¹)⁻¹ • f = f at h
  simpa only [inv_inv] using h

end MO430584

end Mo430584Ergodic

section Mo430584Final

open Matrix MeasureTheory OMA

theorem OMA.solution : type_of% @OMA.S_mo_430584.main := by
  intro m n hm hn Γ hΓ mX hBorel μ hProb hInv t ht
  have : IsClosed (Γ : Set (S_mo_430584.SL m n)) := hΓ
  have : ErgodicSMul (S_mo_430584.SL m n) (S_mo_430584.SL m n ⧸ Γ) μ :=
    MO430584.ergodicSMul_specialLinearCosets Γ μ
  have : μ.InnerRegularCompactLTTop :=
    MO430584.innerRegularCompactLTTop_specialLinearCosets Γ μ
  have hD : (diagonal (S_mo_430584.flowEntry m n t)).det = 1 :=
    (S_mo_430584.flowMatrix m n hm hn t).property
  exact MO430584.ergodic_positive_diagonal μ hD
    (MO430584.flowEntry_pos m n t)
    ⟨Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hn⟩, MO430584.flowEntry_ne m n hm hn ht _ _⟩

end Mo430584Final
