import OMAStatements.S_mo_445592

/-!
# Concentration at a prescribed point without changing Hausdorff measure

At stage n, the compact set Cₙ consists of the original null compactum
and finitely many added points. Choose tₙ smaller than ρₙ = 1/(n+1) so
that its tube has area at most ρₙ times the area of the ball B(p,ρₙ₊₁).
Then form Cₙ₊₁ by adding a finite tₙ-net of the closed ball B(p,ρₙ).

For tₙ₊₁ ≤ r ≤ tₙ the final r-tube covers B(p,ρₙ₊₁), but outside the
2ρₙ-ball it comes entirely from the tₙ-tube of Cₙ. The relative mass
there is at most ρₙ. This works at every sufficiently small radius, so
the portmanteau criterion gives weak convergence to the Dirac measure.
-/

open OMA.S_mo_445592
open Filter Topology Metric MeasureTheory Set
open scoped ENNReal NNReal

namespace TubeProof

noncomputable section

def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_anti : Antitone scale := by
  intro m n h
  unfold scale
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma scale_lim : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma vol_pos (p : Plane) {r : ℝ} (hr : 0 < r) : 0 < volume (closedBall p r) :=
  lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨p,mem_ball_self hr⟩)
    (measure_mono ball_subset_closedBall)

def Stage (K : Set Plane) :=
  {C : Set Plane // IsCompact C ∧ volume C = 0 ∧ K ⊆ C ∧ (C \ K).Finite}

/-- At step n choose the mesh so small that even the volume from all the
earlier points and the original compact set is negligible relative to the
ball that will be covered by the *next* mesh. -/
lemma stage_step {K : Set Plane} (p : Plane) (n : ℕ) (S : Stage K) :
    ∃ (t : ℝ) (T : Stage K), 0 < t ∧ t < scale n ∧
      S.val ⊆ T.val ∧ T.val ⊆ S.val ∪ closedBall p (scale n) ∧
      closedBall p (scale n) ⊆ cthickening t T.val ∧
      volume (cthickening t S.val) ≤
        volume (closedBall p (scale (n+1))) * ENNReal.ofReal (scale n) := by
  have hlim := tendsto_measure_cthickening_of_isCompact (μ := volume) S.property.1
  rw [S.property.2.1] at hlim
  have hpos := ENNReal.mul_pos (vol_pos p (scale_pos (n+1))).ne'
    (ENNReal.ofReal_pos.mpr (scale_pos n)).ne'
  have hb := (hlim.eventually (eventually_lt_nhds hpos)).and
    (eventually_lt_nhds (scale_pos n))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hvol,hts⟩ := (hp.and (hb.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨D,hD,hfin,hcov⟩ := finite_approx_of_totallyBounded
    (isCompact_closedBall p (scale n)).totallyBounded t ht
  have hfk : ((S.val ∪ D) \ K).Finite :=
    (S.property.2.2.2.union hfin).subset (by
      intro x hx
      rcases hx with ⟨h|h,hk⟩
      · exact Or.inl ⟨h,hk⟩
      · exact Or.inr h)
  let T : Stage K := ⟨S.val ∪ D, S.property.1.union hfin.isCompact,
    measure_union_null S.property.2.1 (hfin.countable.measure_zero volume),
    S.property.2.2.1.trans subset_union_left, hfk⟩
  refine ⟨t,T,ht,hts,subset_union_left,union_subset_union_right _ hD,?_,hvol.le⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_cthickening_of_dist_le x y t T.val (Or.inr hy) (mem_ball.mp hxy).le

lemma stages {K : Set Plane} (hK : IsCompact K) (h0 : volume K = 0) (p : Plane) :
    ∃ (C : ℕ → Stage K) (t : ℕ → ℝ), ∀ n, 0 < t n ∧ t n < scale n ∧
      (C n).val ⊆ (C (n+1)).val ∧ (C (n+1)).val ⊆ (C n).val ∪ closedBall p (scale n) ∧
      closedBall p (scale n) ⊆ cthickening (t n) (C (n+1)).val ∧
      volume (cthickening (t n) (C n).val) ≤
        volume (closedBall p (scale (n+1))) * ENNReal.ofReal (scale n) := by
  choose t T good using fun n (S : Stage K) => stage_step p n S
  let C : ℕ → Stage K := Nat.rec ⟨K,hK,h0,Subset.rfl,by simp⟩ T
  exact ⟨C,fun n => t n (C n),fun n => good n (C n)⟩

lemma cloud {K : Set Plane} {p : Plane} (hp : p ∈ K) (C : ℕ → Stage K)
    (hmono : ∀ n, (C n).val ⊆ (C (n+1)).val)
    (hnew : ∀ n, (C (n+1)).val ⊆ (C n).val ∪ closedBall p (scale n)) :
    ∃ F : Set Plane, K ⊆ F ∧ IsCompact F ∧ (F \ K).Countable ∧
      ∀ n, (C n).val ⊆ F ∧ F ⊆ (C n).val ∪ closedBall p (scale n) := by
  let B := fun n => (C n).val ∪ closedBall p (scale n)
  let F := ⋂ n, B n
  have hB (n) : IsCompact (B n) :=
    (C n).property.1.union (isCompact_closedBall _ _)
  have hA : Antitone B := by
    apply antitone_nat_of_succ_le
    intro n
    exact union_subset (hnew n)
      ((closedBall_subset_closedBall (scale_anti (Nat.le_succ n))).trans subset_union_right)
  have hC : Monotone (fun n => (C n).val) := monotone_nat_of_le_succ hmono
  have inc (n) : (C n).val ⊆ F := by
    apply subset_iInter
    intro m
    rcases le_total n m with h | h
    · exact (hC h).trans subset_union_left
    · exact subset_union_left.trans (hA h)
  have small (n) : F ⊆ B n := iInter_subset B n
  refine ⟨F, (C 0).property.2.2.1.trans (inc 0),
    (hB 0).of_isClosed_subset (isClosed_iInter fun n => (hB n).isClosed) (small 0),
    ?_, fun n => ⟨inc n, small n⟩⟩
  apply (countable_iUnion fun n => (C n).property.2.2.2.countable).mono
  rintro x ⟨hx,hk⟩
  have hxp : x ≠ p := fun h => hk (h.symm ▸ hp)
  obtain ⟨n,hn⟩ := (scale_lim.eventually (eventually_lt_nhds
    (dist_pos.mpr hxp))).exists
  refine mem_iUnion.mpr ⟨n, ?_, hk⟩
  exact (small n hx).resolve_right (fun hm => hn.not_ge (mem_closedBall.mp hm))

/-- The cutoffs need not be decreasing. Use the first crossing after N. -/
lemma bracket (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hs : ∀ n, t n < scale n)
    (N : ℕ) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ ∃ n ≥ N, t (n+1) ≤ r ∧ r ≤ t n := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hr,(eventually_lt_nhds (ht N)).filter_mono nhdsWithin_le_nhds] with r h hN
  have hex : ∃ m, N ≤ m ∧ t m ≤ r := by
    obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop N).and
      (scale_lim.eventually (eventually_lt_nhds h))).exists
    exact ⟨m,hm,((hs m).trans hm').le⟩
  have hfind := Nat.find_spec hex
  have hne : Nat.find hex ≠ N := by
    intro e
    exact hN.not_ge (e ▸ hfind.2)
  let n := Nat.find hex - 1
  have hn : N ≤ n := by unfold n; omega
  have e : n + 1 = Nat.find hex := by unfold n; omega
  refine ⟨h,n,hn,by rw [e]; exact hfind.2,?_⟩
  exact le_of_not_gt (fun hl => Nat.find_min hex (m := n) (by omega) ⟨hn,hl.le⟩)

lemma tube_bound {F : Set Plane} {p : Plane} (hF : IsCompact F) (hp : p ∈ F)
    {r : ℝ} (hr : 0 < r) {U : Set Plane} {b : ℝ≥0∞}
    (h : volume (cthickening r F ∩ U) ≤ volume (cthickening r F) * b) :
    (tube F r : Measure Plane) U ≤ b := by
  have hpos := (vol_pos p hr).trans_le (measure_mono (closedBall_subset_cthickening hp r))
  have hfin : volume (cthickening r F) ≠ ∞ := hF.cthickening.measure_lt_top.ne
  erw [tube, dif_pos (And.intro hpos.ne' hfin)]
  change ProbabilityTheory.cond volume (cthickening r F) U ≤ b
  rw [ProbabilityTheory.cond_apply isClosed_cthickening.measurableSet]
  exact (ENNReal.inv_mul_le_iff hpos.ne' hfin).mpr h

lemma plane_null {K : Set Plane} (h : dimH K < 2) : volume K = 0 := by
  have hz : (Measure.hausdorffMeasure (2 : ℕ)) K = 0 := by
    have hx : dimH K < ((2 : ℝ≥0) : ℝ≥0∞) := by simpa using h
    simpa using hausdorffMeasure_of_dimH_lt hx
  have he := Measure.isAddLeftInvariant_eq_smul (volume : Measure Plane)
    (Measure.hausdorffMeasure (2 : ℕ))
  rw [he, Measure.smul_apply, hz, smul_zero]

lemma measure_facts {K F : Set Plane} {d : ℝ≥0} {p : Plane}
    (hd : dimH K = d) (hd₁ : 1 < d)
    (hi : K ⊆ F) (hcount : (F \ K).Countable) :
    dimH F = d ∧
    (Measure.hausdorffMeasure d).restrict F = (Measure.hausdorffMeasure d).restrict K ∧
    ¬ (Measure.dirac p ≪ (Measure.hausdorffMeasure d).restrict F) := by
  have null (s : Set Plane) (hs : s.Countable) : (Measure.hausdorffMeasure d) s = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d := d)
    rw [dimH_countable hs]
    exact ENNReal.coe_pos.mpr (lt_trans zero_lt_one hd₁)
  refine ⟨?_,?_,?_⟩
  · have hFK : F = K ∪ (F \ K) := by
      ext x
      constructor
      · intro hx
        by_cases hk : x ∈ K
        · exact Or.inl hk
        · exact Or.inr ⟨hx,hk⟩
      · rintro (hk|hx)
        · exact hi hk
        · exact hx.1
    calc
      dimH F = dimH (K ∪ (F \ K)) := congrArg dimH hFK
      _ = _ := by rw [dimH_union,hd,dimH_countable hcount,max_eq_left zero_le]
  · apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (null _ hcount)] with x hx
    exact propext ⟨fun hf => Classical.byContradiction (fun hk => hx ⟨hf,hk⟩),fun hk => hi hk⟩
  · intro hac
    have h0 : ((Measure.hausdorffMeasure d).restrict F) {p} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton p)]
      exact measure_mono_null inter_subset_left (null _ (countable_singleton p))
    simpa using hac h0

lemma convergence {K : Set Plane} {p : Plane} (hK : IsCompact K) (hp : p ∈ K)
    (h0 : volume K = 0) :
    ∃ F : Set Plane, K ⊆ F ∧ IsCompact F ∧ (F \ K).Countable ∧
      Tendsto (tube F) (𝓝[>] 0) (𝓝 (atom p)) := by
  obtain ⟨C,t,h⟩ := stages hK h0 p
  obtain ⟨F,hKF,hF,hct,hn⟩ := cloud hp C
    (fun n => (h n).2.2.1) (fun n => (h n).2.2.2.1)
  refine ⟨F,hKF,hF,hct,tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro U hU
  by_cases hpu : p ∈ U
  · have he : (atom p : Measure Plane) U = 1 := by
      change Measure.dirac p U = 1
      simp [hpu]
    rw [he]
    exact limsup_le_of_le (h := Eventually.of_forall (fun r => prob_le_one))
  have hneigh : Uᶜ ∈ 𝓝 p := hU.isOpen_compl.mem_nhds hpu
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hneigh
  rw [Filter.limsup_le_iff]
  intro b hb
  have hb' := lt_of_le_of_lt zero_le hb
  have htend : Tendsto (fun n => ENNReal.ofReal (scale n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal scale_lim
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((scale_lim.eventually (eventually_lt_nhds (half_pos hδ))).and
      (htend.eventually (eventually_lt_nhds hb')))
  filter_upwards [bracket t (fun n => (h n).1) (fun n => (h n).2.1) N]
    with r hr
  obtain ⟨hr,n,hnN,hlo,hhi⟩ := hr
  obtain ⟨hnδ,hnb⟩ := hN n hnN
  refine lt_of_le_of_lt (tube_bound hF (hKF hp) hr ?_) hnb
  have up : cthickening r F ∩ U ⊆ cthickening (t n) (C n).val := by
    rintro z ⟨hz,hzu⟩
    rw [hF.cthickening_eq_biUnion_closedBall hr.le] at hz
    obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp hz
    have hdist := mem_closedBall.mp hzw
    rcases (hn n).2 hw with hw|hw
    · exact mem_cthickening_of_dist_le _ _ _ _ hw (hdist.trans hhi)
    · exfalso
      apply (fun h' => hsub h' hzu)
      rw [mem_ball]
      linarith [dist_triangle z w p, mem_closedBall.mp hw, (h n).2.1]
  have low : closedBall p (scale (n+1)) ⊆ cthickening r F :=
    (h (n+1)).2.2.2.2.1.trans ((cthickening_mono hlo _).trans
      (cthickening_subset_of_subset _ (hn (n+1+1)).1))
  exact (measure_mono up).trans ((h n).2.2.2.2.2.trans
    (mul_le_mul_of_nonneg_right (measure_mono low) zero_le))

end
end TubeProof

open TubeProof in
theorem OMA.solution : type_of% @OMA.S_mo_445592.main := by
  intro K hK d hd hd₁ hd₂ p hp
  have hlt : dimH K < 2 := by
    rw [hd]
    exact_mod_cast hd₂
  obtain ⟨F,hi,hF,hcount,ht⟩ := convergence hK hp (plane_null hlt)
  obtain ⟨h1,h2,h3⟩ := measure_facts (p := p) hd hd₁ hi hcount
  exact ⟨F,hi,hF,hcount,h1,h2,h3,ht⟩

