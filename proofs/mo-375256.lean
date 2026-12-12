import OMAStatements.S_mo_375256

/-!
# A testing theorem for iterated Hardy kernels

Credit: @RiverMint78

Tonelli writes the operator as a nondecreasing primitive. Its largest
values are at the right-hand end of the interval. On the half-line every
nonempty strict superlevel has infinite measure. This makes the top mass
of the output a positive linear expression in the initial integrals of
the input. Layer-cake then reduces all inequalities to initial intervals.
-/

namespace HardyTesting
open OMA.S_mo_375256
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

variable {L r : ℝ≥0∞} {w v k h : ℝ → ℝ≥0∞}
private instance (a : ℝ≥0∞) : SigmaFinite (μ a) :=
  inferInstanceAs (SigmaFinite (volume.restrict (cut a)))


private lemma cut_top : cut ⊤ = Ioi 0 := by
  ext x
  simp [cut, ENNReal.ofReal_lt_top]

private lemma cut_finite (hr : r ≠ ⊤) : cut r = Ioo 0 r.toReal := by
  ext x
  simp only [cut, mem_ofPred_eq, mem_Ioo]
  exact and_congr_right fun hx => by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le, ENNReal.ofReal_toReal hr]

private lemma mcut (r : ℝ≥0∞) : MeasurableSet (cut r) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id.ennreal_ofReal measurable_const)

private lemma length_cut (r : ℝ≥0∞) : volume (cut r) = r := by
  by_cases hr : r = ⊤
  · rw [hr,cut_top,Real.volume_Ioi]
  rw [cut_finite hr, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hr]

private lemma length_piece (L r : ℝ≥0∞) : μ L (cut r) = min r L := by
  rw [μ, Measure.restrict_apply (mcut r)]
  have h : cut r ∩ cut L = cut (min r L) := by
    ext x
    simp [cut,and_assoc,and_left_comm]
  rw [h,length_cut]

private lemma length_total (L : ℝ≥0∞) : μ L univ = L := by
  rw [μ,Measure.restrict_apply_univ,length_cut]

private lemma length_initial (L : ℝ≥0∞) (s : ℝ) :
    μ L (Iio s) = min (ENNReal.ofReal s) L := by
  rw [← length_piece,μ,Measure.restrict_apply measurableSet_Iio,
    Measure.restrict_apply (mcut _)]
  congr 1
  ext x
  by_cases hx : 0 < x
  · simp only [mem_inter_iff,mem_Iio,cut,mem_ofPred_eq,hx,true_and,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le]
  · simp [cut,hx]

private lemma layer (ν : Measure ℝ) [SFinite ν] (hh : Measurable h) :
    (∫⁻ x, h x ∂ν) =
      ∫⁻ u in Ioi (0:ℝ), ν {x | ENNReal.ofReal u < h x} := by
  let F (x u : ℝ) := if ENNReal.ofReal u < h x then (1 : ℝ≥0∞) else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd.ennreal_ofReal (hh.comp measurable_fst))
      measurable_const measurable_const
  have hx (x : ℝ) : h x = ∫⁻ u in Ioi (0:ℝ), F x u := by
    have hi := lintegral_indicator_const (μ := volume.restrict (Ioi (0 : ℝ)))
      (s := {v | ENNReal.ofReal v < h x})
      (measurableSet_lt measurable_id.ennreal_ofReal measurable_const) 1
    rw [one_mul,Measure.restrict_apply' measurableSet_Ioi,inter_comm] at hi
    simpa [F,Set.indicator] using ((length_cut (h x)).symm.trans hi.symm)
  calc
    _ = ∫⁻ x, (∫⁻ u in Ioi (0:ℝ), F x u) ∂ν := lintegral_congr_ae (Eventually.of_forall hx)
    _ = ∫⁻ u in Ioi (0:ℝ), ∫⁻ x, F x u ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      refine Eventually.of_forall fun u => ?_
      simpa [F,Set.indicator] using lintegral_indicator_const (μ := ν)
        (s := {x | ENNReal.ofReal u < h x}) (measurableSet_lt measurable_const hh) 1

private lemma switch (ρ ν : Measure ℝ) [SFinite ρ] [SFinite ν]
    (hh : Measurable h) (hk : Measurable k) :
    (∫⁻ y, h y * (∫⁻ s in Ioi y, k s ∂ν) ∂ρ) =
      ∫⁻ s, k s * (∫⁻ y in Iio s, h y ∂ρ) ∂ν := by
  let F (y s : ℝ) := if y < s then h y * k s else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hh.comp measurable_fst).mul (hk.comp measurable_snd)) measurable_const
  calc
    _ = ∫⁻ y, ∫⁻ s, F y s ∂ν ∂ρ := by
      apply lintegral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change _ = ∫⁻ s, (Ioi y).indicator (fun s => h y * k s) s ∂ν
      rw [lintegral_indicator measurableSet_Ioi,lintegral_const_mul _ hk]
    _ = ∫⁻ s, ∫⁻ y, F y s ∂ρ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      refine Eventually.of_forall fun s => ?_
      change (∫⁻ y, (Iio s).indicator (fun y => h y * k s) y ∂ρ) = _
      rw [lintegral_indicator measurableSet_Iio,lintegral_mul_const _ hh,mul_comm]

private def H (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) (s : ℝ) := ∫⁻ y in Iio s, h y ∂μ L

private lemma Hmono (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) : Monotone (H L h) := by
  intro a b hab
  exact lintegral_mono' (Measure.restrict_mono (Iio_subset_Iio hab) le_rfl) le_rfl

private lemma rewritten (L : ℝ≥0∞) (hh : Measurable h) (hk : Measurable k) :
    hardy L k h = H L (fun s => k s * H L h s) := by
  ext1 t
  unfold hardy
  have hs := switch (μ L) ((μ L).restrict (Iio t)) hh hk
  simp only [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iio] at hs
  exact hs

private lemma length_right (hL : L ≠ ⊤) (t : ℝ) :
    μ L (Ioi (L.toReal-t)) = min (ENNReal.ofReal t) L := by
  rw [μ,Measure.restrict_apply measurableSet_Ioi,cut_finite hL,
    Ioi_inter_Ioo,Real.volume_Ioo]
  by_cases ht : t ≤ L.toReal
  · rw [max_eq_left (by linarith), sub_sub_cancel,
      min_eq_left ((ENNReal.ofReal_le_ofReal ht).trans_eq (ENNReal.ofReal_toReal hL))]
  rw [max_eq_right (by linarith), sub_zero, ENNReal.ofReal_toReal hL, min_eq_right]
  exact (ENNReal.ofReal_toReal hL).symm.le.trans (ENNReal.ofReal_le_ofReal (le_of_not_ge ht))

private lemma right_slice (hL : L ≠ ⊤) (t : ℝ) {A : Set ℝ} (ha : IsUpperSet A) :
    (μ L).restrict (Ioi (L.toReal - t)) A = min (ENNReal.ofReal t) (μ L A) := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hl : μ L A ≤ L := (measure_mono (subset_univ _)).trans_eq (length_total L)
  have he : μ L (A ∩ Ioi (L.toReal - t)) =
      min (μ L A) (μ L (Ioi (L.toReal - t))) := by
    rcases ha.total (isUpperSet_Ioi (a := L.toReal-t)) with h|h
    · rw [inter_eq_self_of_subset_left h,min_eq_left (measure_mono h)]
    · rw [inter_eq_self_of_subset_right h,min_eq_right (measure_mono h)]
  rw [he,length_right hL,min_comm, min_assoc, min_eq_right hl]

private lemma top_fin (hL : L ≠ ⊤) (hh : Measurable h) (t : ℝ) :
    topMass L (H L h) t =
      ∫⁻ s, h s * min (ENNReal.ofReal t) (μ L (Ioi s)) ∂μ L := by
  let ν := (μ L).restrict (Ioi (L.toReal - t))
  have he : topMass L (H L h) t = ∫⁻ x, H L h x ∂ν := by
    rw [layer ν (Hmono L h).measurable]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun u =>
      (right_slice hL t (A := {x | ENNReal.ofReal u < H L h x})
        (fun _ _ hx hlt => hlt.trans_le (Hmono L h hx))).symm
  rw [he]
  have Hs := switch (μ L) ν hh (measurable_const (a := (1:ℝ≥0∞)))
  simp only [setLIntegral_const, one_mul] at Hs
  simp_rw [← right_slice hL t (isUpperSet_Ioi _)]
  exact Hs.symm

private lemma top_inf (h : ℝ → ℝ≥0∞) (t : ℝ) :
    topMass ⊤ (H ⊤ h) t =
      ∫⁻ s, h s * min (ENNReal.ofReal t) (μ ⊤ (Ioi s)) ∂μ ⊤ := by
  let A := ∫⁻ y, h y ∂μ ⊤
  have hi (s : ℝ) : μ ⊤ (Ioi s) = ⊤ := by
    rw [μ,cut_top,Measure.restrict_apply measurableSet_Ioi,Ioi_inter_Ioi,Real.volume_Ioi]
  have he : A = ⨆ n : ℕ, H ⊤ h n := by
    have hm : Monotone (fun n : ℕ => Iio (n:ℝ)) := fun i j hij =>
      Iio_subset_Iio (Nat.cast_le.mpr hij)
    have hall : (⋃ n : ℕ, Iio (n:ℝ)) = univ := by
      exact eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_gt x)
    have hv := setLIntegral_iUnion_of_directed (μ := μ ⊤) h hm.directed_le
    rw [hall,setLIntegral_univ] at hv
    exact hv
  have hf (u : ℝ) (hu : 0 < u) :
      min (ENNReal.ofReal t) (mass ⊤ (H ⊤ h) u) =
        (cut A).indicator (fun _ => ENNReal.ofReal t) u := by
    by_cases hx : ENNReal.ofReal u < A
    · rw [indicator_of_mem (show u ∈ cut A from ⟨hu,hx⟩)]
      rw [he,lt_iSup_iff] at hx
      obtain ⟨n,hn⟩ := hx
      have hm : mass ⊤ (H ⊤ h) u = ⊤ := by
        apply top_unique
        refine (hi n).ge.trans ?_
        unfold mass
        exact measure_mono fun x hxn => hn.trans_le (Hmono _ _ (le_of_lt hxn))
      rw [hm,min_eq_left le_top]
    · rw [indicator_of_notMem (show u ∉ cut A from fun h => hx h.2)]
      have hz : {x | ENNReal.ofReal u < H ⊤ h x} = ∅ := by
        ext x
        exact iff_false_intro fun h' => hx (lt_of_lt_of_le h'
          (lintegral_mono' Measure.restrict_le_self le_rfl))
      unfold mass
      rw [hz, measure_empty, min_eq_right zero_le]
  unfold topMass
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hf),
    lintegral_indicator_const (mcut A), Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_self_of_subset_left (show cut A ⊆ Ioi 0 from fun x hx => hx.1),length_cut]
  simp_rw [hi,min_eq_left le_top]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,mul_comm]

private lemma mmass (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) : Measurable (mass L h) :=
  Antitone.measurable (show Antitone (mass L h) from
    fun _ _ hle => measure_mono fun _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hx)

private lemma mass_le (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) (u : ℝ) : mass L h u ≤ L :=
  (measure_mono (subset_univ _)).trans_eq (length_total L)

private lemma bounded (L : ℝ≥0∞) (hh : Measurable h) (s : ℝ) :
    H L h s ≤ topMass L h s := by
  unfold H topMass
  rw [layer _ hh]
  apply lintegral_mono
  intro u
  dsimp only
  rw [Measure.restrict_apply' measurableSet_Iio]
  exact le_min ((measure_mono inter_subset_right).trans
    ((length_initial L s).le.trans (min_le_left _ _))) (measure_mono inter_subset_left)

private lemma assemble {F : ℝ → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry F))
    (hw : Measurable w) (L : ℝ≥0∞) :
    (∫⁻ t, w t * (∫⁻ u in Ioi (0:ℝ), F t u) ∂μ L) =
      ∫⁻ u in Ioi (0:ℝ), ∫⁻ t, w t * F t u ∂μ L := by
  have hmu (t : ℝ) : Measurable (F t) :=
    hm.comp (measurable_const.prodMk measurable_id)
  simp_rw [← lintegral_const_mul _ (hmu _)]
  exact lintegral_lintegral_swap (f := fun t u => w t * F t u)
    ((hw.comp measurable_fst).mul hm).aemeasurable

private lemma input_eq (L : ℝ≥0∞) (h : ℝ → ℝ≥0∞) (hw : Measurable w) :
    gamma L w h = ∫⁻ u in Ioi (0:ℝ), input L w (mass L h u) := by
  exact assemble (F := fun t u => min (ENNReal.ofReal t) (mass L h u))
    (measurable_fst.ennreal_ofReal.min ((mmass L h).comp measurable_snd))
    (hw.div measurable_id.ennreal_ofReal) L

private lemma right_meas (L : ℝ≥0∞) :
    Measurable (fun s : ℝ => μ L (Ioi s)) :=
  Antitone.measurable (show Antitone (fun s : ℝ => μ L (Ioi s)) from
    fun _ _ hle => measure_mono (Ioi_subset_Ioi hle))

private lemma evaluated (L : ℝ≥0∞) (hh : Measurable h) (hk : Measurable k) (t : ℝ) :
    topMass L (hardy L k h) t =
      ∫⁻ s, k s * H L h s * min (ENNReal.ofReal t) (μ L (Ioi s)) ∂μ L := by
  rw [rewritten L hh hk]
  by_cases hL : L = ⊤
  · subst L
    exact top_inf _ t
  exact top_fin hL (hk.mul (Hmono L h).measurable) t

private lemma estimate (L : ℝ≥0∞) (hh : Measurable h) (hk : Measurable k)
    (hv : Measurable v) :
    gamma L v (hardy L k h) ≤ ∫⁻ u in Ioi (0:ℝ), output L v k (mass L h u) := by
  let F (t u : ℝ) :=
    ∫⁻ s, k s * min (ENNReal.ofReal s) (mass L h u) *
      min (ENNReal.ofReal t) (μ L (Ioi s)) ∂μ L
  have hF : Measurable (Function.uncurry F) := by
    refine Measurable.lintegral_prod_right ?_
    exact ((hk.comp measurable_snd).mul
      (measurable_snd.ennreal_ofReal.min ((mmass L h).comp measurable_fst.snd))).mul
        (measurable_fst.fst.ennreal_ofReal.min ((right_meas L).comp measurable_snd))
  unfold gamma
  change _ ≤ ∫⁻ u in Ioi (0:ℝ), ∫⁻ t, v t / ENNReal.ofReal t * F t u ∂μ L
  rw [← assemble (w := fun t => v t / ENNReal.ofReal t) hF (hv.div measurable_id.ennreal_ofReal) L]
  apply lintegral_mono
  intro t
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [evaluated L hh hk]
  let w' (s : ℝ) := k s * min (ENNReal.ofReal t) (μ L (Ioi s))
  have hw' : Measurable w' := hk.mul (measurable_const.min (right_meas L))
  apply le_trans (b := ∫⁻ s, w' s * topMass L h s ∂μ L)
  · apply lintegral_mono
    intro s
    dsimp only
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (bounded L hh s) zero_le
  unfold topMass
  rw [assemble (F := fun s u => min (ENNReal.ofReal s) (mass L h u))
    (measurable_fst.ennreal_ofReal.min ((mmass L h).comp measurable_snd)) hw' L]
  apply lintegral_mono
  intro u
  apply lintegral_mono
  intro s
  dsimp only [w']
  rw [mul_right_comm]

private def test (r : ℝ≥0∞) : ℝ → ℝ≥0∞ := (cut r).indicator (fun _ => 1)

private lemma test_meas (r : ℝ≥0∞) : Measurable (test r) :=
  measurable_const.indicator (mcut _)

private lemma test_H (hr : r ≤ L) (s : ℝ) :
    H L (test r) s = min (ENNReal.ofReal s) r := by
  unfold H test
  rw [lintegral_indicator_const (mcut _),one_mul,Measure.restrict_apply' measurableSet_Iio]
  have ha : cut r ∩ Iio s = cut (min (ENNReal.ofReal s) r) := by
    ext x
    by_cases hx : 0 < x
    · simp [cut,hx,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le,and_comm]
    · simp [cut,hx]
  rw [ha,length_piece,min_eq_left ((min_le_right _ _).trans hr)]

private lemma test_top (hr : r ≤ L) (t : ℝ) :
    topMass L (test r) t = min (ENNReal.ofReal t) r := by
  have hi (u : ℝ) (hu : 0 < u) :
      min (ENNReal.ofReal t) (mass L (test r) u) =
      (cut 1).indicator (fun _ => min (ENNReal.ofReal t) r) u := by
    by_cases ht : ENNReal.ofReal u < 1
    · rw [indicator_of_mem (show u ∈ cut 1 from ⟨hu,ht⟩)]
      have he : {x | ENNReal.ofReal u < test r x} = cut r := by
        ext x
        by_cases hx : x ∈ cut r <;> simp [test,hx,ht]
      unfold mass
      rw [he,length_piece,min_eq_left hr]
    · rw [indicator_of_notMem (show u ∉ cut 1 from fun h => ht h.2)]
      have he : {x | ENNReal.ofReal u < test r x} = ∅ := by
        ext x
        by_cases hx : x ∈ cut r <;> simp [test,hx,ht]
      unfold mass
      rw [he,measure_empty,min_eq_right zero_le]
  unfold topMass
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hi),
    lintegral_indicator_const (mcut _), Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_self_of_subset_left (show cut 1 ⊆ Ioi 0 from fun x hx => hx.1),length_cut,mul_one]

private lemma tests (hr : r ≤ L) (hk : Measurable k) (w v : ℝ → ℝ≥0∞) :
    gamma L w (test r) = input L w r ∧ gamma L v (hardy L k (test r)) = output L v k r := by
  constructor
  · unfold gamma input
    simp_rw [test_top hr]
  · unfold gamma output
    simp_rw [evaluated L (test_meas r) hk, test_H hr]

private lemma sufficient (L : ℝ≥0∞) (hw : Measurable w) (hv : Measurable v)
    (hk : Measurable k) (C : ℝ≥0∞)
    (hc : ∀ r : ℝ≥0∞, r ≤ L → output L v k r ≤ C * input L w r)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    gamma L v (hardy L k h) ≤ C * gamma L w h := by
  have hi : Monotone (input L w) := by
    intro r s hrs
    exact lintegral_mono fun t => mul_le_mul_of_nonneg_left (min_le_min le_rfl hrs) zero_le
  have hm : Measurable (fun u => input L w (mass L h u)) :=
    hi.measurable.comp (mmass L h)
  rw [input_eq L h hw, ← lintegral_const_mul C hm]
  exact (estimate L hh hk hv).trans (lintegral_mono fun u => hc _ (mass_le L h u))

end

end HardyTesting

open HardyTesting OMA.S_mo_375256

theorem OMA.solution : type_of% @OMA.S_mo_375256.main := by
  intro L w v k hw hv hk C
  refine ⟨?_, sufficient L hw hv hk C⟩
  intro hc r hr
  obtain ⟨e₁,e₂⟩ := tests hr hk w v
  rw [← e₁,← e₂]
  exact hc _ (test_meas r)
