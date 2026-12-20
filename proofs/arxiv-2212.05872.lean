-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2212_05872
import Mathlib

/-!
# A counterexample to minimal amplitude for a continuous layered coefficient

We construct a single positive weight with arbitrarily high mixed-boundary
modes whose right endpoint slopes tend to zero. Near a constant terminal
segment, an explicit periodic perturbation attenuates the slope at each
half-wave while preserving the endpoint zero. Baire's theorem gives one
weight that works at arbitrarily high frequencies. Even reflection and a
Liouville change of variables then give Dirichlet modes with transverse
eigenvalue 1 and uniformly positive mass before normalization.
-/

section

namespace Arxiv221205872Baire

open Set

abbrev Interval := Icc (0 : ℝ) 1

/-- The continuous weights used in the mixed-boundary construction. -/
def admissible : Set C(Interval, ℝ) :=
  {r | (∀ x : Interval, r x ∈ Icc (3 / 4 : ℝ) (5 / 4 : ℝ)) ∧
    ∀ x : Interval, (x : ℝ) ≤ 1 / 4 → r x = 1}

abbrev Weight := admissible

theorem isClosed_admissible : IsClosed admissible := by
  have hbounds : IsClosed {r : C(Interval, ℝ) | ∀ x : Interval,
      r x ∈ Icc (3 / 4 : ℝ) (5 / 4 : ℝ)} := by
    have hEq : {r : C(Interval, ℝ) | ∀ x : Interval,
        r x ∈ Icc (3 / 4 : ℝ) (5 / 4 : ℝ)} =
        ⋂ x : Interval, {r : C(Interval, ℝ) | r x ∈ Icc (3 / 4 : ℝ) (5 / 4 : ℝ)} := by
      ext r
      simp only [mem_ofPred_eq, mem_iInter]
    rw [hEq]
    exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval_const x)
  have hconstant : IsClosed {r : C(Interval, ℝ) | ∀ x : Interval,
      (x : ℝ) ≤ 1 / 4 → r x = 1} := by
    have hEq : {r : C(Interval, ℝ) | ∀ x : Interval, (x : ℝ) ≤ 1 / 4 → r x = 1} =
        ⋂ x : {x : Interval // (x : ℝ) ≤ 1 / 4}, {r : C(Interval, ℝ) | r x.val = 1} := by
      ext r
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval_const x.val) continuous_const
  exact hbounds.inter hconstant

instance : Nonempty Weight := by
  refine ⟨⟨ContinuousMap.const _ 1, ?_⟩⟩
  constructor
  · intro _
    constructor <;> norm_num
  · intros
    rfl

instance : CompleteSpace Weight := isClosed_admissible.isComplete.completeSpace_coe

theorem positive (r : Weight) (x : Interval) : 0 < r.val x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (r.property.1 x).1

theorem exists_weight_of_open_dense (U : ℕ → Set Weight)
    (hopen : ∀ n, IsOpen (U n)) (hdense : ∀ n, Dense (U n)) :
    ∃ r : Weight, ∀ n, r ∈ U n := by
  obtain ⟨r, hr⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  exact ⟨r, mem_iInter.mp hr⟩

end Arxiv221205872Baire

end

section

namespace LayeredPhase

open Set Filter MeasureTheory
open scoped NNReal Topology Interval

abbrev unitInterval : Set ℝ := Icc 0 1

noncomputable def phaseField (r : ℝ → ℝ) (k t x : ℝ) : ℝ :=
  k * (Real.sin x ^ 2 + r t * Real.cos x ^ 2)

def IsPhase (r : ℝ → ℝ) (k : ℝ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = 0 ∧ ∀ t ∈ unitInterval,
    HasDerivWithinAt θ (phaseField r k t (θ t)) unitInterval t

theorem IsPhase.continuousOn {r θ : ℝ → ℝ} {k : ℝ} (h : IsPhase r k θ) :
    ContinuousOn θ unitInterval := fun t ht => (h.2 t ht).continuousWithinAt

private theorem phaseFactor_bounds {a x : ℝ} (ha : a ∈ Icc (3/4 : ℝ) (5/4)) :
    3/4 ≤ Real.sin x ^ 2 + a * Real.cos x ^ 2 ∧
      Real.sin x ^ 2 + a * Real.cos x ^ 2 ≤ 5/4 := by
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x),
      mul_nonneg (sub_nonneg.mpr ha.1) (sq_nonneg (Real.cos x))]
  · nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x),
      mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg (Real.cos x))]

private theorem cosSq_sub_bound (x y : ℝ) :
    |Real.cos x ^ 2 - Real.cos y ^ 2| ≤ 2 * |x - y| := by
  rw [show Real.cos x ^ 2 - Real.cos y ^ 2 =
    (Real.cos x - Real.cos y) * (Real.cos x + Real.cos y) by ring, abs_mul]
  have hsum : |Real.cos x + Real.cos y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
  rw [mul_comm 2]
  exact mul_le_mul (Real.abs_cos_sub_cos_le x y) hsum (abs_nonneg _) (abs_nonneg (x - y))

private theorem phaseField_lipschitz {r : ℝ → ℝ} {t k : ℝ}
    (hr : r t ∈ Icc (3/4 : ℝ) (5/4)) : LipschitzWith (2 * ‖k‖₊) (phaseField r k t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hadd : |r t - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hident : phaseField r k t x - phaseField r k t y =
      k * (r t - 1) * (Real.cos x ^ 2 - Real.cos y ^ 2) := by
    have hx : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    have hy : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    unfold phaseField
    rw [hx, hy]
    ring
  rw [hident, abs_mul, abs_mul]
  calc
    _ ≤ (|k| * 1) * (2 * |x - y|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hadd (abs_nonneg k))
        (cosSq_sub_bound x y) (abs_nonneg _) (by positivity)
    _ = ((2 * ‖k‖₊ : ℝ≥0) : ℝ) * |x - y| := by
      simp [Real.norm_eq_abs]
      ring

theorem exists_phase {r : ℝ → ℝ} (k : ℝ) (hr : ContinuousOn r unitInterval)
    (hrange : ∀ t ∈ unitInterval, r t ∈ Icc (3/4 : ℝ) (5/4)) :
    ∃ θ, IsPhase r k θ := by
  let L : ℝ≥0 := 2 * ‖k‖₊
  let t₀ : unitInterval := ⟨0, by norm_num [unitInterval]⟩
  have h : IsPicardLindelof (phaseField r k) t₀ (0 : ℝ) L 0 L L := by
    refine ⟨fun t ht => (phaseField_lipschitz (hrange t ht)).lipschitzOnWith,
      fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · exact continuousOn_const.mul (continuousOn_const.add (hr.mul continuousOn_const))
    · unfold phaseField
      have hb := phaseFactor_bounds (x := x) (hrange t ht)
      have hn : 0 ≤ Real.sin x ^ 2 + r t * Real.cos x ^ 2 := by linarith [hb.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
      calc
        |k| * (Real.sin x ^ 2 + r t * Real.cos x ^ 2) ≤ |k| * 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hb.2]) (abs_nonneg k)
        _ = (L : ℝ) := by simp [L, Real.norm_eq_abs, mul_comm]
    · simp [t₀]
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem derivWithin_right_from_unit {f : ℝ → ℝ} {d t : ℝ}
    (h : HasDerivWithinAt f d unitInterval t) (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt f d (Ici t) t := by
  have hs : Icc t 1 ⊆ unitInterval := Icc_subset_Icc_left ht.1
  apply (h.mono hs).congr_set
  filter_upwards [Iio_mem_nhds ht.2] with x hx
  apply propext
  change (t ≤ x ∧ x ≤ 1) ↔ t ≤ x
  exact and_iff_left (le_of_lt (mem_Iio.mp hx))

private theorem phaseField_dist_bound {r s : ℝ → ℝ} {k ℓ δ t x : ℝ}
    (hr : r t ∈ Icc (3/4 : ℝ) (5/4)) (hrs : |r t - s t| ≤ δ) :
    dist (phaseField r k t x) (phaseField s ℓ t x) ≤ 2 * |k - ℓ| + |ℓ| * δ := by
  rw [Real.dist_eq, show phaseField r k t x - phaseField s ℓ t x =
    (k - ℓ) * (Real.sin x ^ 2 + r t * Real.cos x ^ 2) +
      ℓ * (r t - s t) * Real.cos x ^ 2 by unfold phaseField; ring]
  have hb := phaseFactor_bounds (x := x) hr
  have hn : 0 ≤ Real.sin x ^ 2 + r t * Real.cos x ^ 2 := by linarith [hb.1]
  have hc : Real.cos x ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
  calc
    _ ≤ |(k - ℓ) * (Real.sin x ^ 2 + r t * Real.cos x ^ 2)| +
        |ℓ * (r t - s t) * Real.cos x ^ 2| := abs_add_le _ _
    _ ≤ 2 * |k - ℓ| + |ℓ| * δ := by
      rw [abs_mul, abs_of_nonneg hn, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos x))]
      apply add_le_add
      · rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith [hb.2]) (abs_nonneg _)
      · calc
          |ℓ| * |r t - s t| * Real.cos x ^ 2 ≤ |ℓ| * |r t - s t| * 1 :=
            mul_le_mul_of_nonneg_left hc (by positivity)
          _ ≤ |ℓ| * δ := by simpa using mul_le_mul_of_nonneg_left hrs (abs_nonneg ℓ)

theorem phase_dist {r s θ η : ℝ → ℝ} {k ℓ δ : ℝ}
    (hr : ∀ t ∈ unitInterval, r t ∈ Icc (3/4 : ℝ) (5/4))
    (hrs : ∀ t ∈ unitInterval, |r t - s t| ≤ δ)
    (hθ : IsPhase r k θ) (hη : IsPhase s ℓ η) :
    ∀ t ∈ unitInterval, dist (θ t) (η t) ≤
      gronwallBound 0 (2 * |k|) (2 * |k - ℓ| + |ℓ| * δ) t := by
  have hi : Ico (0 : ℝ) 1 ⊆ unitInterval := Ico_subset_Icc_self
  have hp := dist_le_of_approx_trajectories_ODE_of_mem
    (v := phaseField r k) (s := fun _ => univ) (K := 2 * ‖k‖₊)
    (f' := fun t => phaseField r k t (θ t)) (g' := fun t => phaseField s ℓ t (η t))
    (εf := 0) (εg := 2 * |k - ℓ| + |ℓ| * δ) (δ := 0)
    (fun t ht => (phaseField_lipschitz (hr t (hi ht))).lipschitzOnWith)
    hθ.continuousOn
    (fun t ht => derivWithin_right_from_unit (hθ.2 t (hi ht)) ht)
    (fun t ht => by simp) (fun _ _ => Set.mem_univ _)
    hη.continuousOn
    (fun t ht => derivWithin_right_from_unit (hη.2 t (hi ht)) ht)
    (fun t ht => by rw [dist_comm]; exact phaseField_dist_bound (hr t (hi ht)) (hrs t (hi ht)))
    (fun _ _ => Set.mem_univ _) (by simp [hθ.1, hη.1])
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs,
    zero_add, sub_zero] using hp

private theorem sin_eq_sinc_mul (x : ℝ) : Real.sin x = Real.sinc x * x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

private theorem phaseFactor_difference (r u v : ℝ) :
    (Real.sin u ^ 2 + r * Real.cos u ^ 2) - (Real.sin v ^ 2 + r * Real.cos v ^ 2) =
      (1 - r) * Real.sin (u + v) * Real.sinc (u - v) * (u - v) := by
  have htrig := Real.two_mul_sin_mul_sin (u + v) (u - v)
  rw [show u + v - (u - v) = 2 * v by ring, show u + v + (u - v) = 2 * u by ring,
    Real.cos_two_mul, Real.cos_two_mul] at htrig
  rw [show (1 - r) * Real.sin (u + v) * Real.sinc (u - v) * (u - v) =
    (1 - r) * Real.sin (u + v) * (Real.sinc (u - v) * (u - v)) by ring, ← sin_eq_sinc_mul]
  calc
    _ = (1 - r) * (Real.cos v ^ 2 - Real.cos u ^ 2) := by
      have hu : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
      have hv : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
      rw [hu, hv]
      ring
    _ = _ := by rw [show Real.cos v ^ 2 - Real.cos u ^ 2 =
      Real.sin (u + v) * Real.sin (u - v) by linarith]; ring

theorem phase_strictly_increases {r θ η : ℝ → ℝ} {k ℓ : ℝ}
    (hr : ContinuousOn r unitInterval) (hrange : ∀ t ∈ unitInterval, r t ∈ Icc (3/4 : ℝ) (5/4))
    (hkℓ : k < ℓ) (hθ : IsPhase r k θ) (hη : IsPhase r ℓ η) :
      ∀ t ∈ Ioc (0 : ℝ) 1, θ t < η t := by
  let g : ℝ → ℝ := fun t => η t - θ t
  let A : ℝ → ℝ := fun t => k * (1 - r t) * Real.sin (η t + θ t) * Real.sinc (g t)
  let B : ℝ → ℝ := fun t => (ℓ - k) * (Real.sin (η t) ^ 2 + r t * Real.cos (η t) ^ 2)
  let integralA : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, A x
  have hg : ContinuousOn g unitInterval := hη.continuousOn.sub hθ.continuousOn
  have hA : ContinuousOn A unitInterval :=
    (((continuousOn_const.mul (continuousOn_const.sub hr)).mul
      (Real.continuous_sin.comp_continuousOn (hη.continuousOn.add hθ.continuousOn))).mul
        (Real.continuous_sinc.comp_continuousOn hg))
  have hI : ContinuousOn integralA unitInterval := by
    have hd : ContinuousOn A (uIcc (0 : ℝ) 1) := by simpa [uIcc_of_le, unitInterval] using hA
    simpa [integralA, uIcc_of_le, unitInterval] using
      (intervalIntegral.continuousOn_primitive_interval' hd.intervalIntegrable left_mem_uIcc)
  have hg' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (A t * g t + B t) t := by
    intro t ht
    have ht' : t ∈ unitInterval := mem_Icc_of_Ioo ht
    have h1 := (hθ.2 t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h2 := (hη.2 t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have heq : phaseField r ℓ t (η t) - phaseField r k t (θ t) = A t * g t + B t := by
      unfold phaseField A B g
      have hphase := phaseFactor_difference (r t) (η t) (θ t)
      calc
        _ = k * ((Real.sin (η t) ^ 2 + r t * Real.cos (η t) ^ 2) -
          (Real.sin (θ t) ^ 2 + r t * Real.cos (θ t) ^ 2)) +
          (ℓ - k) * (Real.sin (η t) ^ 2 + r t * Real.cos (η t) ^ 2) := by ring
        _ = _ := by rw [hphase]; ring
    rw [← heq]
    exact h2.sub h1
  have hI' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt integralA (A t) t := by
    intro t ht
    have htn : unitInterval ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hAI : IntervalIntegrable A volume 0 t :=
      ((hA.mono (Icc_subset_Icc_right ht.2.le))).intervalIntegrable_of_Icc ht.1.le
    exact intervalIntegral.integral_hasDerivAt_right hAI
      ⟨unitInterval, htn, hA.aestronglyMeasurable measurableSet_Icc⟩
      ((hA t (mem_Icc_of_Ioo ht)).continuousAt htn)
  have hm : StrictMonoOn (fun t => Real.exp (-integralA t) * g t) unitInterval := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((Real.continuous_exp.comp_continuousOn hI.neg).mul hg) ?_
    intro t ht
    change t ∈ interior (Icc (0 : ℝ) 1) at ht
    rw [interior_Icc] at ht
    have hderiv : HasDerivAt (fun t => Real.exp (-integralA t) * g t)
        (Real.exp (-integralA t) * B t) t := by
      convert (((hI' t ht).neg.exp).mul (hg' t ht)) using 1 <;>
        first | rfl | simp only [Pi.neg_apply]; ring
    rw [hderiv.deriv]
    exact mul_pos (Real.exp_pos _) (mul_pos (sub_pos.mpr hkℓ)
      (by linarith [(phaseFactor_bounds (x := η t) (hrange t (mem_Icc_of_Ioo ht))).1]))
  intro t ht
  have hpos := hm (show (0 : ℝ) ∈ unitInterval by norm_num [unitInterval])
    ⟨ht.1.le, ht.2⟩ ht.1
  have hp : 0 < Real.exp (-integralA t) * (η t - θ t) := by
    simpa [g, hη.1, hθ.1] using hpos
  exact sub_pos.mp (pos_of_mul_pos_right hp (Real.exp_pos _).le)

theorem phase_lower {r θ : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hrange : ∀ t ∈ unitInterval, r t ∈ Icc (3/4 : ℝ) (5/4)) (hθ : IsPhase r k θ) :
    ∀ t ∈ unitInterval, (3/4) * k * t ≤ θ t := by
  let f : ℝ → ℝ := fun t => θ t - (3/4) * k * t
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (phaseField r k t (θ t) - (3/4) * k) t := by
    intro t ht
    exact ((hθ.2 t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      (hasDerivAt_const_mul ((3/4) * k))
  have hf : MonotoneOn f unitInterval := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hθ.continuousOn.sub (by fun_prop)) ?_ ?_
    · intro t ht
      change t ∈ interior (Icc (0 : ℝ) 1) at ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      change t ∈ interior (Icc (0 : ℝ) 1) at ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      unfold phaseField
      nlinarith [mul_le_mul_of_nonneg_left
        ((phaseFactor_bounds (x := θ t) (hrange t (mem_Icc_of_Ioo ht))).1) hk]
  intro t ht
  have h0 := hf (show (0 : ℝ) ∈ unitInterval by norm_num [unitInterval]) ht ht.1
  simpa [f, hθ.1, sub_nonneg] using h0

theorem phase_zero {r : ℝ → ℝ} : IsPhase r 0 (fun _ => 0) := by
  exact ⟨rfl, fun t ht => by simpa [phaseField] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩

end LayeredPhase

end

section

namespace LayeredPhaseParam

open Set Filter
open scoped Topology
open LayeredPhase
open Arxiv221205872Baire (Weight)

noncomputable def weightFunction (r : Weight) (t : ℝ) : ℝ :=
  r.val (Set.projIcc 0 1 zero_le_one t)

theorem weightFunction_continuous (r : Weight) : Continuous (weightFunction r) :=
  r.val.continuous.comp continuous_projIcc

theorem weightFunction_range (r : Weight) (t : ℝ) :
    weightFunction r t ∈ Icc (3/4 : ℝ) (5/4) := r.property.1 _

theorem weightFunction_dist (r s : Weight) (t : ℝ) :
    |weightFunction r t - weightFunction s t| ≤ dist r s := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

theorem weightFunction_eq_one (r : Weight) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/4)) :
    weightFunction r t = 1 := by
  have ht' : t ∈ LayeredPhase.unitInterval := ⟨ht.1, by linarith [ht.2]⟩
  unfold weightFunction
  rw [Set.projIcc_of_mem zero_le_one ht']
  exact r.property.2 ⟨t, ht'⟩ ht.2

noncomputable def phase (r : Weight) (k : ℝ) : ℝ → ℝ :=
  Classical.choose (exists_phase k (weightFunction_continuous r).continuousOn
    (fun t _ => weightFunction_range r t))

theorem phase_spec (r : Weight) (k : ℝ) : IsPhase (weightFunction r) k (phase r k) :=
  Classical.choose_spec (exists_phase k (weightFunction_continuous r).continuousOn
    (fun t _ => weightFunction_range r t))

noncomputable def phaseCurve (p : Weight × ℝ) : C(LayeredPhase.unitInterval, ℝ) :=
  ⟨fun t => phase p.1 p.2 t, (phase_spec p.1 p.2).continuousOn.domRestrict⟩

theorem phaseCurve_dist (p q : Weight × ℝ) : dist (phaseCurve p) (phaseCurve q) ≤
    gronwallBound 0 (2 * |p.2|) (2 * |p.2 - q.2| + |q.2| * dist p.1 q.1) 1 := by
  let : Nonempty LayeredPhase.unitInterval := ⟨⟨0, by norm_num [LayeredPhase.unitInterval]⟩⟩
  refine ContinuousMap.dist_le_iff_of_nonempty.2 fun t => ?_
  have hp := phase_dist (fun x _ => weightFunction_range p.1 x)
    (fun x _ => weightFunction_dist p.1 q.1 x) (phase_spec p.1 p.2) (phase_spec q.1 q.2)
  exact (hp t t.property).trans
    (gronwallBound_mono (by norm_num) (by positivity) (by positivity) t.property.2)

theorem continuous_phaseCurve : Continuous phaseCurve := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hε : ContinuousAt (fun q : Weight × ℝ =>
       2 * |p.2 - q.2| + |q.2| * dist p.1 q.1) p := by fun_prop
  have hbound : Tendsto (fun q : Weight × ℝ => gronwallBound 0 (2 * |p.2|)
      (2 * |p.2 - q.2| + |q.2| * dist p.1 q.1) 1) (𝓝 p) (𝓝 0) := by
    have hh := (gronwallBound_continuous_ε 0 (2 * |p.2|) 1).continuousAt.comp hε
    simpa [ContinuousAt, Function.comp_def, gronwallBound_ε0_δ0] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => dist_nonneg) fun q => ?_
  rw [dist_comm]
  exact phaseCurve_dist p q

noncomputable def endpoint (p : Weight × ℝ) : ℝ := phase p.1 p.2 1

theorem continuous_endpoint : Continuous endpoint := by
  have ht : (1 : ℝ) ∈ LayeredPhase.unitInterval := by norm_num [LayeredPhase.unitInterval]
  exact (continuous_eval_const ⟨1, ht⟩).comp continuous_phaseCurve

theorem endpoint_strictMono (r : Weight) : StrictMono fun k => endpoint (r,k) := by
  intro k l hkl
  exact phase_strictly_increases (weightFunction_continuous r).continuousOn
    (fun t _ => weightFunction_range r t) hkl (phase_spec r k) (phase_spec r l) 1 (by norm_num)

theorem endpoint_zero (r : Weight) : endpoint (r,0) = 0 := by
  have hp := phase_dist (r := weightFunction r) (s := weightFunction r) (δ := 0)
    (fun t _ => weightFunction_range r t) (fun _ _ => by simp) (phase_spec r 0) phase_zero
    1 (by norm_num [LayeredPhase.unitInterval])
  exact dist_eq_zero.mp (le_antisymm (by simpa [endpoint, gronwallBound_ε0_δ0] using hp) dist_nonneg)

theorem exists_frequency (r : Weight) {y : ℝ} (hy : 0 ≤ y) :
    ∃ k : ℝ, 0 ≤ k ∧ endpoint (r,k) = y := by
  let K : ℝ := 2 * y + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h1 : y ≤ endpoint (r,K) := by
    have h := phase_lower hK (fun t _ => weightFunction_range r t) (phase_spec r K)
      1 (by norm_num [LayeredPhase.unitInterval])
    change y ≤ phase r K 1
    dsimp [K] at h
    nlinarith
  have hc : Continuous fun k : ℝ => endpoint (r,k) :=
    continuous_endpoint.comp (continuous_const.prodMk continuous_id)
  have hy' : y ∈ Icc (endpoint (r,0)) (endpoint (r,K)) := ⟨by rwa [endpoint_zero], h1⟩
  obtain ⟨k, hk, hky⟩ := intermediate_value_Icc hK hc.continuousOn hy'
  exact ⟨k, hk.1, hky⟩

noncomputable def frequency (y : ℝ) (hy : 0 ≤ y) (r : Weight) : ℝ :=
  Classical.choose (exists_frequency r hy)

theorem frequency_spec {y : ℝ} (hy : 0 ≤ y) (r : Weight) :
    0 ≤ frequency y hy r ∧ endpoint (r, frequency y hy r) = y :=
  Classical.choose_spec (exists_frequency r hy)

theorem continuous_frequency {y : ℝ} (hy : 0 ≤ y) : Continuous (frequency y hy) := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [Metric.continuousAt_iff']
  intro ε hε
  let k₀ := frequency y hy r
  have hl : endpoint (r, k₀ - ε) < y :=
    ((endpoint_strictMono r) (by dsimp [k₀]; linarith)).trans_eq (frequency_spec hy r).2
  have hu : y < endpoint (r, k₀ + ε) :=
    (frequency_spec hy r).2.symm.trans_lt ((endpoint_strictMono r) (by dsimp [k₀]; linarith))
  have hl' : ∀ᶠ s in 𝓝 r, endpoint (s,k₀ - ε) < y :=
    (isOpen_lt (continuous_endpoint.comp (continuous_id.prodMk continuous_const))
      continuous_const).mem_nhds hl
  have hu' : ∀ᶠ s in 𝓝 r, y < endpoint (s,k₀ + ε) :=
    (isOpen_lt continuous_const
      (continuous_endpoint.comp (continuous_id.prodMk continuous_const))).mem_nhds hu
  filter_upwards [hl', hu'] with s hs₁ hs₂
  have hs := (frequency_spec hy s).2
  have hlow : k₀ - ε < frequency y hy s :=
    (endpoint_strictMono s).lt_iff_lt.mp (hs₁.trans_eq hs.symm)
  have hhigh : frequency y hy s < k₀ + ε :=
    (endpoint_strictMono s).lt_iff_lt.mp (hs.trans_lt hs₂)
  rw [Real.dist_eq, abs_lt]
  change -ε < frequency y hy s - k₀ ∧ frequency y hy s - k₀ < ε
  exact ⟨by linarith, by linarith⟩

theorem continuous_eigenphase {y : ℝ} (hy : 0 ≤ y) :
    Continuous fun r : Weight => phaseCurve (r, frequency y hy r) :=
  continuous_phaseCurve.comp (continuous_id.prodMk (continuous_frequency hy))

end LayeredPhaseParam

end

section

namespace LayeredMode

open Set Filter MeasureTheory
open scoped Topology
open Arxiv221205872Baire (Weight)
open LayeredPhase (IsPhase phaseField)
open LayeredPhaseParam

private abbrev phaseInterval := LayeredPhase.unitInterval

/-- Constant extension of the selected phase off the spatial interval. -/
noncomputable def phaseExt (p : Weight × ℝ) (t : ℝ) : ℝ :=
  phaseCurve p (Set.projIcc 0 1 zero_le_one t)

theorem phaseExt_eq (p : Weight × ℝ) {t : ℝ} (ht : t ∈ phaseInterval) :
    phaseExt p t = phase p.1 p.2 t := by
  rw [phaseExt, Set.projIcc_of_mem zero_le_one ht]
  rfl

theorem continuous_phaseExt (p : Weight × ℝ) : Continuous (phaseExt p) :=
  (phaseCurve p).continuous.comp continuous_projIcc

theorem continuous_phaseExt_fixed (t : ℝ) : Continuous fun p => phaseExt p t :=
  (continuous_eval_const _).comp continuous_phaseCurve

theorem phaseExt_spec (p : Weight × ℝ) : IsPhase (weightFunction p.1) p.2 (phaseExt p) := by
  refine ⟨(phaseExt_eq p (by norm_num [LayeredPhase.unitInterval])).trans
    (phase_spec p.1 p.2).1, fun t ht => ?_⟩
  rw [phaseExt_eq p ht]
  exact ((phase_spec p.1 p.2).2 t ht).congr (fun _ hx => phaseExt_eq p hx) (phaseExt_eq p ht)

noncomputable def growth (p : Weight × ℝ) (t : ℝ) : ℝ :=
  p.2 * (weightFunction p.1 t - 1) * Real.sin (phaseExt p t) * Real.cos (phaseExt p t)

theorem continuous_growth (p : Weight × ℝ) : Continuous (growth p) := by
  unfold growth
  exact (((continuous_const.mul ((weightFunction_continuous p.1).sub continuous_const)).mul
    (Real.continuous_sin.comp (continuous_phaseExt p))).mul
      (Real.continuous_cos.comp (continuous_phaseExt p)))

theorem continuous_growth_fixed (t : ℝ) : Continuous fun p => growth p t := by
  unfold growth
  have hw : Continuous fun p : Weight × ℝ => weightFunction p.1 t :=
    (continuous_eval_const _).comp (continuous_subtype_val.comp continuous_fst)
  exact (((continuous_snd.mul (hw.sub continuous_const)).mul
    (Real.continuous_sin.comp (continuous_phaseExt_fixed t))).mul
      (Real.continuous_cos.comp (continuous_phaseExt_fixed t)))

theorem norm_growth_le (p : Weight × ℝ) (t : ℝ) : ‖growth p t‖ ≤ ‖p.2‖ := by
  have hr := weightFunction_range p.1 t
  have hr' : |weightFunction p.1 t - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  unfold growth
  simp only [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |p.2| * 1 * 1 * 1 := by
      gcongr
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    _ = _ := by ring

noncomputable def radius (p : Weight × ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ x in 0..t, growth p x)

theorem radius_pos (p : Weight × ℝ) (t : ℝ) : 0 < radius p t := Real.exp_pos _

theorem radius_zero (p : Weight × ℝ) : radius p 0 = 1 := by simp [radius]

theorem radius_deriv (p : Weight × ℝ) (t : ℝ) :
    HasDerivAt (radius p) (radius p t * growth p t) t := by
  have h := continuous_growth p
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).exp

theorem continuous_radius_fixed (t : ℝ) : Continuous fun p => radius p t := by
  unfold radius
  apply Real.continuous_exp.comp
  rw [continuous_iff_continuousAt]
  intro p
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => ‖p.2‖ + 1)
  · exact Eventually.of_forall fun q => (continuous_growth q).aestronglyMeasurable
  · have h : ∀ᶠ q : Weight × ℝ in 𝓝 p, ‖q.2‖ < ‖p.2‖ + 1 :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖p.2‖ < ‖p.2‖ + 1 from lt_add_of_pos_right _ zero_lt_one)
    filter_upwards [h] with q hq
    exact Eventually.of_forall fun x _ => (norm_growth_le q x).trans hq.le
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ => (continuous_growth_fixed x).continuousAt

noncomputable def mode (p : Weight × ℝ) (t : ℝ) : ℝ := radius p t * Real.cos (phaseExt p t)

noncomputable def slope (p : Weight × ℝ) (t : ℝ) : ℝ :=
  -p.2 * radius p t * Real.sin (phaseExt p t)

theorem mode_zero (p : Weight × ℝ) : mode p 0 = 1 := by
  simp [mode, radius_zero, (phaseExt_spec p).1]

theorem slope_zero (p : Weight × ℝ) : slope p 0 = 0 := by
  simp [slope, (phaseExt_spec p).1]

theorem mode_deriv (p : Weight × ℝ) {t : ℝ} (ht : t ∈ phaseInterval) :
    HasDerivWithinAt (mode p) (slope p t) phaseInterval t := by
  have hθ := (phaseExt_spec p).2 t ht
  have h := (radius_deriv p t).hasDerivWithinAt.mul hθ.cos
  refine h.congr_deriv ?_
  unfold growth phaseField slope
  linear_combination (-p.2 * radius p t * Real.sin (phaseExt p t)) *
    Real.sin_sq_add_cos_sq (phaseExt p t)

theorem slope_deriv (p : Weight × ℝ) {t : ℝ} (ht : t ∈ phaseInterval) :
    HasDerivWithinAt (slope p) (-(p.2 ^ 2 * weightFunction p.1 t) * mode p t) phaseInterval t := by
  have hθ := (phaseExt_spec p).2 t ht
  have h := ((radius_deriv p t).hasDerivWithinAt.const_mul (-p.2)).mul hθ.sin
  refine h.congr_deriv ?_
  unfold growth phaseField mode
  linear_combination (-p.2 ^ 2 * radius p t * Real.cos (phaseExt p t) * weightFunction p.1 t) *
    Real.sin_sq_add_cos_sq (phaseExt p t)

theorem continuous_mode_fixed (t : ℝ) : Continuous fun p => mode p t :=
  (continuous_radius_fixed t).mul (Real.continuous_cos.comp (continuous_phaseExt_fixed t))

theorem continuous_slope_fixed (t : ℝ) : Continuous fun p => slope p t :=
  (continuous_snd.neg.mul (continuous_radius_fixed t)).mul
    (Real.continuous_sin.comp (continuous_phaseExt_fixed t))

noncomputable def targetAngle (j : ℕ) : ℝ := Real.pi / 2 + j * Real.pi

theorem targetAngle_nonneg (j : ℕ) : 0 ≤ targetAngle j := by
  unfold targetAngle
  positivity

theorem targetAngle_pos (j : ℕ) : 0 < targetAngle j := by
  unfold targetAngle
  positivity

noncomputable def eigPair (j : ℕ) (r : Weight) : Weight × ℝ :=
  (r, frequency (targetAngle j) (targetAngle_nonneg j) r)

theorem continuous_eigPair (j : ℕ) : Continuous (eigPair j) :=
  continuous_id.prodMk (continuous_frequency (targetAngle_nonneg j))

theorem eigPair_freq_pos (j : ℕ) (r : Weight) : 0 < (eigPair j r).2 := by
  have hs := frequency_spec (targetAngle_nonneg j) r
  have hne : frequency (targetAngle j) (targetAngle_nonneg j) r ≠ 0 := by
    intro he
    rw [he, endpoint_zero] at hs
    exact (targetAngle_pos j).ne' hs.2.symm
  exact hs.1.lt_of_ne hne.symm

theorem mode_one (j : ℕ) (r : Weight) : mode (eigPair j r) 1 = 0 := by
  have hθ : phaseExt (eigPair j r) 1 = targetAngle j := by
    rw [phaseExt_eq _ (by norm_num [LayeredPhase.unitInterval])]
    exact (frequency_spec (targetAngle_nonneg j) r).2
  simp [mode, hθ, targetAngle, Real.cos_add_nat_mul_pi]

theorem eq_eigPair_of_mode_one (r : Weight) {k : ℝ} (hk : 0 ≤ k)
    (hz : mode (r,k) 1 = 0) : ∃ j : ℕ, (r,k) = eigPair j r := by
  have hmem : (1 : ℝ) ∈ phaseInterval := by norm_num [LayeredPhase.unitInterval]
  have hcos : Real.cos (endpoint (r,k)) = 0 := by
    simpa [mode, phaseExt_eq _ hmem, endpoint, (radius_pos (r,k) 1).ne'] using hz
  obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.mp hcos
  have hp := LayeredPhase.phase_lower hk (fun t _ => weightFunction_range r t)
    (phase_spec r k) 1 hmem
  have hj' : 0 ≤ j := by
    by_contra! hn
    have hi : j ≤ -1 := by omega
    have hr : (j : ℝ) ≤ -1 := by exact_mod_cast hi
    have hneg : (2 * (j : ℝ) + 1) * Real.pi / 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · exact mul_neg_of_neg_of_pos (by linarith) Real.pi_pos
      · norm_num
    have hp' : 0 ≤ endpoint (r,k) := (by positivity : 0 ≤ 3/4 * k * 1).trans hp
    exact (not_lt_of_ge hp') (hj.trans_lt hneg)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj'
  have hn : endpoint (r,k) = targetAngle n := by
    rw [hj, targetAngle]
    push_cast
    ring
  exact ⟨n, Prod.ext rfl ((endpoint_strictMono r).injective
    (hn.trans (frequency_spec (targetAngle_nonneg n) r).2.symm))⟩

theorem continuous_eigenSlope (j : ℕ) : Continuous fun r => slope (eigPair j r) 1 :=
  (continuous_slope_fixed 1).comp (continuous_eigPair j)

theorem exists_eigPair_frequency_gt (r : Weight) (T : ℝ) :
    ∃ j : ℕ, T < (eigPair j r).2 := by
  obtain ⟨j, hj⟩ := exists_nat_gt ((endpoint (r,T) - Real.pi / 2) / Real.pi)
  have hj' := (div_lt_iff₀ Real.pi_pos).mp hj
  have ht : endpoint (r,T) < targetAngle j := by
    unfold targetAngle
    linarith
  exact ⟨j, (endpoint_strictMono r).lt_iff_lt.mp
    (ht.trans_eq (frequency_spec (targetAngle_nonneg j) r).2.symm)⟩

def Good (n : ℕ) : Set Weight :=
  {r | ∃ j : ℕ, (n : ℝ) + 4 < (eigPair j r).2 ∧
    |slope (eigPair j r) 1| < 1 / ((n : ℝ) + 1)}

theorem isOpen_good (n : ℕ) : IsOpen (Good n) := by
  have h : Good n = ⋃ j : ℕ,
      {r : Weight | (n : ℝ) + 4 < (eigPair j r).2} ∩
      {r : Weight | |slope (eigPair j r) 1| < 1 / ((n : ℝ) + 1)} := by
    ext r
    simp [Good]
  rw [h]
  apply isOpen_iUnion
  intro j
  exact (isOpen_lt continuous_const (continuous_snd.comp (continuous_eigPair j))).inter
    (isOpen_lt (continuous_abs.comp (continuous_eigenSlope j)) continuous_const)

theorem mem_good_of_mode (r : Weight) {n : ℕ} {k : ℝ} (hk : (n : ℝ) + 4 < k)
    (hz : mode (r,k) 1 = 0) (hs : |slope (r,k) 1| < 1 / ((n : ℝ) + 1)) :
    r ∈ Good n := by
  have hnonneg : 0 ≤ k := (by positivity : 0 ≤ (n : ℝ) + 4).trans hk.le
  obtain ⟨j, hj⟩ := eq_eigPair_of_mode_one r hnonneg hz
  refine ⟨j, ?_⟩
  rw [← hj]
  exact ⟨hk, hs⟩


end LayeredMode

end

section

open Filter Set
open scoped ContDiff Topology

namespace LayeredGluing

noncomputable section

/-- Join functions at the dividing point, taking the common value from the left. -/
def splice (b : ℝ) (left right : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ b then left x else right x

theorem splice_eq_left {b x : ℝ} {f g : ℝ → ℝ} (h : x ≤ b) :
    splice b f g x = f x := if_pos h

theorem splice_eq_right {b x : ℝ} {f g : ℝ → ℝ} (h : b ≤ x) (heq : f b = g b) :
    splice b f g x = g x := by
  rcases h.eq_or_lt with h | h
  · subst x
    rw [splice_eq_left le_rfl, heq]
  · exact if_neg (not_le_of_gt h)

theorem continuousOn_splice {a b c : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc b c)) (heq : f b = g b) :
    ContinuousOn (splice b f g) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact (hf.congr (fun _ hx => splice_eq_left hx.2)).union_of_isClosed
    (hg.congr (fun _ hx => splice_eq_right hx.1 heq)) isClosed_Icc isClosed_Icc

theorem hasDerivWithinAt_splice {a b c : ℝ} {f g df dg : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (df x) (Icc a b) x)
    (hg : ∀ x ∈ Icc b c, HasDerivWithinAt g (dg x) (Icc b c) x)
    (heq : f b = g b) (hdeq : df b = dg b) :
    ∀ x ∈ Icc a c, HasDerivWithinAt (splice b f g) (splice b df dg x) (Icc a c) x := by
  intro x hx
  have hl : ∀ t ∈ Icc a b, HasDerivWithinAt (splice b f g) (df t) (Icc a b) t :=
    fun t ht => (hf t ht).congr_of_mem (fun _ hy => splice_eq_left hy.2) ht
  have hr : ∀ t ∈ Icc b c, HasDerivWithinAt (splice b f g) (dg t) (Icc b c) t :=
    fun t ht => (hg t ht).congr_of_mem (fun _ hy => splice_eq_right hy.1 heq) ht
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · rw [splice_eq_left hxb.le]
    refine (hl x ⟨hx.1, hxb.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)] with t ht ht'
    exact ⟨ht.1, ht'.le⟩
  · subst x
    rw [splice_eq_left le_rfl, ← Icc_union_Icc_eq_Icc hab hbc]
    exact (hl b ⟨hab, le_rfl⟩).union ((hr b ⟨le_rfl,hbc⟩).congr_deriv hdeq.symm)
  · rw [splice_eq_right hbx.le hdeq]
    refine (hr x ⟨hbx.le, hx.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbx)] with t ht ht'
    exact ⟨ht'.le, ht.2⟩

/-- `u'' = -q u` on the closed interval, including the one-sided endpoint derivatives. -/
def SolvesOn (a c : ℝ) (q u du : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a c, HasDerivWithinAt u (du x) (Icc a c) x ∧
    HasDerivWithinAt du (-(q x) * u x) (Icc a c) x

theorem SolvesOn.derivWithin_eq {a c : ℝ} {q u du : ℝ → ℝ}
    (h : SolvesOn a c q u du) (hac : a < c) :
    EqOn (derivWithin u (Icc a c)) du (Icc a c) :=
  fun x hx => (h x hx).1.derivWithin (uniqueDiffOn_Icc hac x hx)

theorem SolvesOn.contDiffOn_two {a c : ℝ} {q u du : ℝ → ℝ}
    (h : SolvesOn a c q u du) (hac : a < c) (hq : ContinuousOn q (Icc a c)) :
    ContDiffOn ℝ 2 u (Icc a c) := by
  have hDiff := uniqueDiffOn_Icc hac
  have hCont : ContinuousOn u (Icc a c) := fun x hx => (h x hx).1.continuousWithinAt
  have hSlope : ContDiffOn ℝ 1 du (Icc a c) := by
    rw [contDiffOn_one_iff_derivWithin hDiff]
    refine ⟨fun x hx => (h x hx).2.differentiableWithinAt, ?_⟩
    exact (hq.neg.mul hCont).congr (fun x hx => (h x hx).2.derivWithin (hDiff x hx))
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_derivWithin hDiff]
  refine ⟨fun x hx => (h x hx).1.differentiableWithinAt, by simp, ?_⟩
  exact hSlope.congr (h.derivWithin_eq hac)

/-- Two modes with matching value and slope can be glued if their second derivatives
also agree at the joint. At a joint where both values vanish, this last condition is automatic. -/
theorem SolvesOn.splice_of_match {a b c : ℝ} {qLeft qRight uLeft uRight duLeft duRight : ℝ → ℝ}
    (hLeft : SolvesOn a b qLeft uLeft duLeft) (hRight : SolvesOn b c qRight uRight duRight)
    (hab : a ≤ b) (hbc : b ≤ c) (hu : uLeft b = uRight b) (hdu : duLeft b = duRight b)
    (hsecond : -(qLeft b) * uLeft b = -(qRight b) * uRight b) :
    SolvesOn a c (splice b qLeft qRight) (splice b uLeft uRight) (splice b duLeft duRight) := by
  intro x hx
  refine ⟨hasDerivWithinAt_splice hab hbc (fun t ht => (hLeft t ht).1)
    (fun t ht => (hRight t ht).1) hu hdu x hx, ?_⟩
  have h := hasDerivWithinAt_splice hab hbc (fun t ht => (hLeft t ht).2)
    (fun t ht => (hRight t ht).2) hdu hsecond x hx
  simpa only [splice, apply_ite₂ (fun (q u : ℝ) => -q * u)] using h

theorem SolvesOn.splice_at_node {a b c : ℝ} {qLeft qRight uLeft uRight duLeft duRight : ℝ → ℝ}
    (hLeft : SolvesOn a b qLeft uLeft duLeft) (hRight : SolvesOn b c qRight uRight duRight)
    (hab : a ≤ b) (hbc : b ≤ c) (huLeft : uLeft b = 0) (huRight : uRight b = 0)
    (hdu : duLeft b = duRight b) :
    SolvesOn a c (splice b qLeft qRight) (splice b uLeft uRight) (splice b duLeft duRight) :=
  hLeft.splice_of_match hRight hab hbc (huLeft.trans huRight.symm) hdu (by simp [huLeft, huRight])

def evenReflect (u : ℝ → ℝ) : ℝ → ℝ := splice 0 (fun x => u (-x)) u

def oddReflect (u : ℝ → ℝ) : ℝ → ℝ := splice 0 (fun x => -u (-x)) u

theorem evenReflect_eq_abs (u : ℝ → ℝ) (x : ℝ) : evenReflect u x = u |x| := by
  unfold evenReflect splice
  split_ifs with h
  · rw [abs_of_nonpos h]
  · rw [abs_of_nonneg (le_of_not_ge h)]

theorem continuousOn_evenReflect {b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 b)) : ContinuousOn (evenReflect u) (Icc (-b) b) := by
  have hmaps : MapsTo abs (Icc (-b) b) (Icc 0 b) :=
    fun _ hx => ⟨abs_nonneg _, abs_le.mpr hx⟩
  exact (hu.comp continuous_abs.continuousOn hmaps).congr (fun x _ => evenReflect_eq_abs u x)

/-- Even reflection of a Neumann mode across the origin gives an ordinary
second-order mode on the doubled interval. Its derivative is reflected oddly. -/
theorem SolvesOn.evenReflect {b : ℝ} {q u du : ℝ → ℝ}
    (hu : SolvesOn 0 b q u du) (hb : 0 ≤ b) (hdu : du 0 = 0) :
    SolvesOn (-b) b (evenReflect q) (evenReflect u) (oddReflect du) := by
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc (-b) 0) (Icc 0 b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hleft : SolvesOn (-b) 0 (fun t => q (-t)) (fun t => u (-t)) (fun t => -du (-t)) := by
    intro x hx
    have hh := hu (-x) (hmaps hx)
    have hn := hasDerivWithinAt_neg x (Icc (-b) 0)
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, mul_neg, mul_one] using hh.1.comp x hn hmaps
    · have hz := (hh.2.comp x hn hmaps).fun_neg
      simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using hz
  exact hleft.splice_of_match hu (by linarith) hb (by simp) (by simp [hdu]) (by simp)


end

end LayeredGluing

end

section

namespace LayeredCell

noncomputable section

open Real

def phase (t : ℝ) : ℝ := t - sin t * cos t

def profile (γ t : ℝ) : ℝ := exp (γ * phase t) * sin t

def slope (γ t : ℝ) : ℝ := exp (γ * phase t) * (2 * γ * sin t ^ 3 + cos t)

def weight (γ t : ℝ) : ℝ := 1 - 8 * γ * sin t * cos t - 4 * γ ^ 2 * sin t ^ 4

private theorem phase_hasDeriv (t : ℝ) : HasDerivAt phase (2 * sin t ^ 2) t := by
  have h : HasDerivAt phase (1 - (cos t * cos t + sin t * -sin t)) t :=
    (hasDerivAt_id t).sub ((hasDerivAt_sin t).mul (hasDerivAt_cos t))
  have he : 1 - (cos t * cos t + sin t * -sin t) = 2 * sin t ^ 2 := by
    nlinarith [sin_sq_add_cos_sq t]
  simpa only [he] using h
private theorem envelope_hasDeriv (γ t : ℝ) :
    HasDerivAt (fun x => exp (γ * phase x))
      (exp (γ * phase t) * (γ * (2 * sin t ^ 2))) t := by
  exact ((phase_hasDeriv t).const_mul γ).exp

theorem profile_hasDeriv (γ t : ℝ) : HasDerivAt (profile γ) (slope γ t) t := by
  unfold profile slope
  convert (envelope_hasDeriv γ t).mul (hasDerivAt_sin t) using 1 <;> first | rfl | ring

theorem slope_hasDeriv (γ t : ℝ) :
    HasDerivAt (slope γ) (-weight γ t * profile γ t) t := by
  have hpoly : HasDerivAt (fun x => 2 * γ * sin x ^ 3 + cos x)
      (2 * γ * (3 * sin t ^ 2 * cos t) + -sin t) t :=
    (((hasDerivAt_sin t).pow 3).const_mul (2 * γ)).add (hasDerivAt_cos t)
  unfold slope weight profile
  convert (envelope_hasDeriv γ t).mul hpoly using 1 <;> first | rfl | ring
theorem weight_periodic (γ : ℝ) : Function.Periodic (weight γ) π := by
  intro t
  unfold weight
  rw [sin_add_pi, cos_add_pi]
  ring

theorem weight_at_zero (γ : ℝ) : weight γ 0 = 1 := by simp [weight]

theorem slope_at_zero (γ : ℝ) : slope γ 0 = 1 := by simp [slope, phase]

theorem profile_shift (γ t : ℝ) : profile γ (t + π) = -exp (γ * π) * profile γ t := by
  have hphase : phase (t + π) = phase t + π := by simp [phase, sin_add_pi, cos_add_pi]; ring
  have hγ : γ * (phase t + π) = γ * phase t + γ * π := by ring
  rw [profile, hphase, hγ, exp_add, sin_add_pi]
  unfold profile
  ring

theorem slope_shift (γ t : ℝ) : slope γ (t + π) = -exp (γ * π) * slope γ t := by
  have hphase : phase (t + π) = phase t + π := by simp [phase, sin_add_pi, cos_add_pi]; ring
  have hγ : γ * (phase t + π) = γ * phase t + γ * π := by ring
  rw [slope, hphase, hγ, exp_add, sin_add_pi, cos_add_pi]
  unfold slope
  ring

theorem weight_bound (γ t : ℝ) : |weight γ t - 1| ≤ 8 * |γ| + 4 * γ ^ 2 := by
  have hs : |sin t| ≤ 1 := abs_sin_le_one _
  have hc : |cos t| ≤ 1 := abs_cos_le_one _
  have hs4 : |sin t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) hs
  have hsc : |sin t| * |cos t| ≤ 1 := mul_le_one₀ hs (abs_nonneg _) hc
  have he : weight γ t - 1 = -(8 * γ * sin t * cos t) + -(4 * γ ^ 2 * sin t ^ 4) := by
    unfold weight
    ring
  rw [he]
  calc
    _ ≤ |-(8 * γ * sin t * cos t)| + |-(4 * γ ^ 2 * sin t ^ 4)| := abs_add_le _ _
    _ = (8 * |γ|) * (|sin t| * |cos t|) + (4 * γ ^ 2) * |sin t| ^ 4 := by
      simp only [abs_neg, abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num), sq_abs]
      ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (by positivity) hsc)
      (mul_le_of_le_one_right (by positivity) hs4)


end

end LayeredCell

end

section

open Set Real LayeredGluing

namespace LayeredPatch

noncomputable section

private theorem profile_nat_mul_pi (γ : ℝ) (n : ℕ) :
    LayeredCell.profile γ ((n : ℝ) * π) = 0 := by
  induction n with
  | zero => simp [LayeredCell.profile]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, LayeredCell.profile_shift, ih, mul_zero]

private theorem slope_nat_mul_pi (γ : ℝ) (n : ℕ) :
    LayeredCell.slope γ ((n : ℝ) * π) = (-exp (γ * π)) ^ n := by
  induction n with
  | zero => simp [LayeredCell.slope_at_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, LayeredCell.slope_shift, ih, pow_succ']

def cellCoefficient (b w γ x : ℝ) : ℝ := w ^ 2 * LayeredCell.weight γ (w * (x - b))

def cellValue (b w γ p x : ℝ) : ℝ := p / w * LayeredCell.profile γ (w * (x - b))

def cellSlope (b w γ p x : ℝ) : ℝ := p * LayeredCell.slope γ (w * (x - b))

theorem cellCoefficient_continuous (b w γ : ℝ) : Continuous (cellCoefficient b w γ) := by
  unfold cellCoefficient LayeredCell.weight
  fun_prop

private theorem cell_solve {b c w γ p : ℝ} (hw : w ≠ 0) :
    SolvesOn b c (cellCoefficient b w γ) (cellValue b w γ p) (cellSlope b w γ p) := by
  intro x _
  have hcoord : HasDerivAt (fun t => w * (t - b)) w x := by
    simpa using ((hasDerivAt_id x).sub_const b).const_mul w
  constructor
  · apply HasDerivAt.hasDerivWithinAt
    have h : HasDerivAt (cellValue b w γ p)
        (p / w * (LayeredCell.slope γ (w * (x - b)) * w)) x :=
      ((LayeredCell.profile_hasDeriv γ (w * (x - b))).comp x hcoord).const_mul (p / w)
    have he : p / w * (LayeredCell.slope γ (w * (x - b)) * w) = cellSlope b w γ p x := by
      unfold cellSlope
      field_simp [hw]
    simpa only [he] using h
  · apply HasDerivAt.hasDerivWithinAt
    have h : HasDerivAt (cellSlope b w γ p)
        (p * ((-LayeredCell.weight γ (w * (x - b)) *
          LayeredCell.profile γ (w * (x - b))) * w)) x :=
      by
        have hc := (LayeredCell.slope_hasDeriv γ (w * (x - b))).comp x hcoord
        unfold cellSlope
        exact (hasDerivAt_const_mul p).comp x hc
    have he : p * ((-LayeredCell.weight γ (w * (x - b)) *
          LayeredCell.profile γ (w * (x - b))) * w) =
        -(cellCoefficient b w γ x) * cellValue b w γ p x := by
      unfold cellCoefficient cellValue
      field_simp [hw]
    simpa only [he] using h
/-- Replace the terminal segment with whole damping cells starting at a node.
The solution and its derivative are unchanged on the prefix. -/
theorem splice_periodic_tail {a b c w γ : ℝ} {n : ℕ} {q u du : ℝ → ℝ}
    (hLeft : SolvesOn a b q u du) (hab : a ≤ b) (hbc : b ≤ c) (hw : w ≠ 0)
    (hnode : u b = 0) (hwave : w * (c - b) = (n : ℝ) * π) :
    let qNew := splice b q (cellCoefficient b w γ)
    let uNew := splice b u (cellValue b w γ (du b))
    let duNew := splice b du (cellSlope b w γ (du b))
    SolvesOn a c qNew uNew duNew ∧ EqOn uNew u (Icc a b) ∧ EqOn duNew du (Icc a b) ∧
      uNew c = 0 ∧ duNew c = du b * (-exp (γ * π)) ^ n := by
  dsimp only
  have hv : cellValue b w γ (du b) b = 0 := by simp [cellValue, LayeredCell.profile]
  have hdv : cellSlope b w γ (du b) b = du b := by simp [cellSlope, LayeredCell.slope_at_zero]
  refine ⟨hLeft.splice_at_node (cell_solve hw) hab hbc hnode hv hdv.symm,
    fun x hx => splice_eq_left hx.2, fun x hx => splice_eq_left hx.2, ?_, ?_⟩
  · rw [splice_eq_right hbc (hnode.trans hv.symm), cellValue, hwave, profile_nat_mul_pi, mul_zero]
  · rw [splice_eq_right hbc hdv.symm, cellSlope, hwave, slope_nat_mul_pi]

theorem continuousOn_splice_cellCoefficient {a b c w γ : ℝ} {q : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hq : ContinuousOn q (Icc a b)) (hmatch : q b = w ^ 2) :
    ContinuousOn (splice b q (cellCoefficient b w γ)) (Icc a c) :=
  continuousOn_splice hab hbc hq (cellCoefficient_continuous b w γ).continuousOn
    (by simp [cellCoefficient, LayeredCell.weight_at_zero, hmatch])

/-- The perturbed physical weight, with the spectral factor kept outside. -/
def patchedWeight (b w γ β : ℝ) (r : ℝ → ℝ) : ℝ → ℝ :=
  splice b r (fun x => β * LayeredCell.weight γ (w * (x - b)))

theorem patchedWeight_continuousOn {a b c w γ β : ℝ} {r : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hr : ContinuousOn r (Icc a b)) (hmatch : r b = β) :
    ContinuousOn (patchedWeight b w γ β r) (Icc a c) := by
  refine continuousOn_splice hab hbc hr ?_ ?_
  · unfold LayeredCell.weight
    fun_prop
  · simp [hmatch, LayeredCell.weight_at_zero]

theorem patchedWeight_closeness {a b c w γ β : ℝ} {r : ℝ → ℝ}
    (hβ : 0 ≤ β) (hconst : ∀ x ∈ Icc b c, r x = β) :
    ∀ x ∈ Icc a c, |patchedWeight b w γ β r x - r x| ≤ β * (8 * |γ| + 4 * γ ^ 2) := by
  intro x hx
  by_cases hxb : x ≤ b
  · simp [patchedWeight, splice_eq_left hxb, mul_nonneg hβ (by positivity : 0 ≤ 8 * |γ| + 4 * γ ^ 2)]
  · have hxc : r x = β := hconst x ⟨(le_of_not_ge hxb), hx.2⟩
    rw [patchedWeight, splice, if_neg hxb, hxc, ← mul_sub_one, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (LayeredCell.weight_bound γ _) hβ

theorem splice_periodic_tail_weighted {a b c k β γ : ℝ} {n : ℕ} {r u du : ℝ → ℝ}
    (hLeft : SolvesOn a b (fun x => k ^ 2 * r x) u du) (hab : a ≤ b) (hbc : b ≤ c)
    (hk : 0 < k) (hβ : 0 < β) (hnode : u b = 0)
    (hwave : (k * sqrt β) * (c - b) = (n : ℝ) * π) :
    let w := k * sqrt β
    let rNew := patchedWeight b w γ β r
    let uNew := splice b u (cellValue b w γ (du b))
    let duNew := splice b du (cellSlope b w γ (du b))
    SolvesOn a c (fun x => k ^ 2 * rNew x) uNew duNew ∧ EqOn uNew u (Icc a b) ∧
      EqOn duNew du (Icc a b) ∧ uNew c = 0 ∧ duNew c = du b * (-exp (γ * π)) ^ n := by
  dsimp only
  have hw : k * sqrt β ≠ 0 := (mul_pos hk (sqrt_pos.2 hβ)).ne'
  have h := splice_periodic_tail (γ := γ) hLeft hab hbc hw hnode hwave
  dsimp only at h
  have he : splice b (fun x => k ^ 2 * r x) (cellCoefficient b (k * sqrt β) γ) =
      fun x => k ^ 2 * patchedWeight b (k * sqrt β) γ β r x := by
    funext x
    by_cases hx : x ≤ b <;>
      simp [splice, patchedWeight, cellCoefficient, hx, mul_pow, sq_sqrt hβ.le, mul_assoc]
  simpa only [he] using h

theorem slope_bound_of_periodic_tail {v p w b c d k C γ : ℝ} {n : ℕ}
    (hwave : w * (c - b) = (n : ℝ) * π) (hγ : γ ≤ 0) (hw : 0 ≤ w)
    (hd : d ≤ c - b) (hp : |p| ≤ C * k) (hv : v = p * (-exp (γ * π)) ^ n) :
    |v| ≤ C * k * exp (γ * (w * d)) := by
  rw [hv, abs_mul, abs_pow, abs_neg, abs_of_pos (exp_pos _), ← exp_nat_mul]
  have he : (n : ℝ) * (γ * π) = γ * (w * (c - b)) := by rw [hwave]; ring
  rw [he]
  exact mul_le_mul hp (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hd hw) hγ))
    (exp_nonneg _) ((abs_nonneg _).trans hp)

end

end LayeredPatch

end

section

open Set Real LayeredGluing

namespace LayeredNodes

private theorem zero_of_constant_mode_zero_Cauchy {a c w : ℝ} {u du : ℝ → ℝ}
    (h : SolvesOn a c (fun _ => w ^ 2) u du) (hac : a < c) (hw : w ≠ 0)
    (huc : u c = 0) (hduc : du c = 0) : EqOn u (fun _ => 0) (Icc a c) := by
  let E : ℝ → ℝ := du ^ 2 + fun x => w ^ 2 * (u ^ 2) x
  have hE (x) (hx : x ∈ Icc a c) : HasDerivWithinAt E 0 (Icc a c) x := by
    have hd := ((h x hx).2.pow 2).add (((h x hx).1.pow 2).const_mul (w ^ 2))
    have he : (↑(2 : ℕ) : ℝ) * du x ^ (2 - 1) * (-(w ^ 2) * u x) +
        w ^ 2 * ((↑(2 : ℕ) : ℝ) * u x ^ (2 - 1) * du x) = 0 := by
      norm_num
      ring
    rw [he] at hd
    exact hd
  intro x hx
  have hEconst : E x = E c := (convex_Icc a c).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx => (hE x hx).differentiableWithinAt) (fun x hx => by
      rw [(hE x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hac x hx)]
      simp) hx ⟨hac.le, le_rfl⟩
  have hEx : E x = 0 := hEconst.trans (by simp [E, Pi.add_apply, Pi.pow_apply, huc, hduc])
  change (du x) ^ 2 + w ^ 2 * (u x) ^ 2 = 0 at hEx
  by_contra! hneq
  have hpos : 0 < w ^ 2 * u x ^ 2 := mul_pos (sq_pos_of_ne_zero hw) (sq_pos_of_ne_zero hneq)
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (du x)) hpos)) hEx
/-- A terminal interval with constant coefficient admits an exact sinusoidal profile. -/
theorem constant_mode_eq_sine {a c w : ℝ} {u du : ℝ → ℝ}
    (h : SolvesOn a c (fun _ => w ^ 2) u du) (hac : a < c) (hw : w ≠ 0) (huc : u c = 0) :
    EqOn u (fun x => du c / w * sin (w * (x - c))) (Icc a c) := by
  let v := fun x => du c / w * sin (w * (x - c))
  let dv := fun x => du c * cos (w * (x - c))
  have hv : SolvesOn a c (fun _ => w ^ 2) v dv := by
    intro x _
    have hc : HasDerivAt (fun t => w * (t - c)) w x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul w
    have h₁ : HasDerivAt v (du c / w * (cos (w * (x - c)) * w)) x := by
      unfold v
      have hsin := (hasDerivAt_sin (w * (x - c))).comp x hc
      exact (hasDerivAt_const_mul (du c / w)).comp x hsin
    have h₂ : HasDerivAt dv (du c * (-sin (w * (x - c)) * w)) x := by
      unfold dv
      have hcos := (hasDerivAt_cos (w * (x - c))).comp x hc
      exact (hasDerivAt_const_mul (du c)).comp x hcos
    refine ⟨h₁.hasDerivWithinAt.congr_deriv ?_, h₂.hasDerivWithinAt.congr_deriv ?_⟩
    · unfold dv
      field_simp [hw]
    · unfold v
      field_simp [hw]
  have hdiff : SolvesOn a c (fun _ => w ^ 2) (fun x => u x - v x) (fun x => du x - dv x) := by
    intro x hx
    refine ⟨(h x hx).1.sub (hv x hx).1, ((h x hx).2.sub (hv x hx).2).congr_deriv ?_⟩
    ring
  have hzero := zero_of_constant_mode_zero_Cauchy hdiff hac hw (by simp [v,huc]) (by simp [dv])
  exact fun x hx => sub_eq_zero.mp (hzero hx)

theorem constant_mode_node {a b c w : ℝ} {u du : ℝ → ℝ} {n : ℕ}
    (h : SolvesOn a c (fun _ => w ^ 2) u du) (hac : a < c) (hw : w ≠ 0)
    (huc : u c = 0) (hb : b ∈ Icc a c) (hwave : w * (c - b) = (n : ℝ) * π) : u b = 0 := by
  have hsin := constant_mode_eq_sine h hac hw huc hb
  have hphase : w * (b - c) = -((n : ℝ) * π) := calc
    _ = -(w * (c - b)) := by ring
    _ = _ := by rw [hwave]
  simpa [hphase, sin_nat_mul_pi] using hsin
/-- A sufficiently long terminal constant segment contains a node at least `d` from the
endpoint, with an integer number of half-waves between the node and the endpoint. -/
theorem terminal_node {a c w d : ℝ} {u du : ℝ → ℝ}
    (h : SolvesOn a c (fun _ => w ^ 2) u du) (hac : a < c) (hw : 0 < w) (hd : 0 ≤ d)
    (hwidth : π ≤ w * (c - a - d)) (huc : u c = 0) :
    ∃ b ∈ Icc a c, ∃ n : ℕ, u b = 0 ∧ d ≤ c - b ∧ w * (c - b) = (n : ℝ) * π := by
  let n := ⌈w * d / π⌉₊
  let b := c - (n : ℝ) * π / w
  have hnlo : w * d / π ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) < w * d / π + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo : w * d ≤ (n : ℝ) * π := (div_le_iff₀ pi_pos).1 hnlo
  have hhi : (n : ℝ) * π < w * d + π := by
    have h' := mul_lt_mul_of_pos_right hnhi pi_pos
    have he : (w * d / π + 1) * π = w * d + π := by field_simp
    rwa [he] at h'
  have hb : w * (c - b) = (n : ℝ) * π := by
    unfold b
    field_simp [hw.ne']
    ring
  have hleft : a ≤ b := by
    have hwb : w * (c - b) ≤ w * (c - a) := by rw [hb]; nlinarith only [hhi, hwidth]
    have hsub := le_of_mul_le_mul_left hwb hw
    linarith
  have hdist : d ≤ c - b := le_of_mul_le_mul_left (by rw [hb]; exact hlo) hw
  have hright : b ≤ c := by linarith
  exact ⟨b, ⟨hleft,hright⟩, n, constant_mode_node h hac hw.ne' huc ⟨hleft,hright⟩ hb, hdist, hb⟩


end LayeredNodes

end

section

open Set MeasureTheory
open scoped Interval

namespace LayeredBaseline

noncomputable section

/-- The one-sided moving average retains any constant initial segment. -/
def average (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (∫ t in (x - h)..x, f t) / h

theorem average_bounds {h x lower upper : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : Continuous f) (hb : ∀ t ∈ Icc (x - h) x, f t ∈ Icc lower upper) :
    average h f x ∈ Icc lower upper := by
  have hle : x - h ≤ x := by linarith
  have hc (c : ℝ) : (∫ _ in (x - h)..x, c) = h * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show x - (x - h) = h by ring]
  constructor
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hle
      (intervalIntegrable_const (c := lower)) (hf.intervalIntegrable _ _) (fun t ht => (hb t ht).1)
    rw [hc] at hi
    exact (le_div_iff₀ hh).mpr (by simpa [mul_comm] using hi)
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hle
      (hf.intervalIntegrable _ _) (intervalIntegrable_const (c := upper)) (fun t ht => (hb t ht).2)
    rw [hc] at hi
    exact (div_le_iff₀ hh).mpr (by simpa [mul_comm] using hi)

theorem average_eq_const {h x c : ℝ} {f : ℝ → ℝ} (hh : 0 < h) (hf : Continuous f)
    (hc : ∀ t ∈ Icc (x - h) x, f t = c) : average h f x = c := by
  have h := average_bounds (x := x) (lower := c) (upper := c) hh hf
    fun t ht => ⟨(hc t ht).ge, (hc t ht).le⟩
  exact le_antisymm h.2 h.1

theorem hasDerivAt_average {h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (average h f) ((f x - f (x - h)) / h) x := by
  let F : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, f t
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hshift : HasDerivAt (fun t : ℝ => t - h) 1 x := (hasDerivAt_id x).sub_const h
  have hformula : average h f = fun t => (F t - F (t - h)) / h := by
    funext t
    unfold average F
    congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (t - h)) (hf.intervalIntegrable (t - h) t)
    linarith
  rw [hformula]
  simpa only [mul_one, Pi.sub_apply, Function.comp_apply] using
    ((hd x).sub ((hd (x - h)).comp x hshift)).div_const h

theorem average_deriv_bound {h lo hi : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : ∀ x, f x ∈ Icc lo hi) (x : ℝ) :
    |(f x - f (x - h)) / h| ≤ (hi - lo) / h := by
  rw [abs_div, abs_of_pos hh, div_le_div_iff_of_pos_right hh, abs_le]
  constructor <;> linarith [(hf x).1, (hf x).2, (hf (x - h)).1, (hf (x - h)).2]

abbrev Interval := Icc (0 : ℝ) 1

def clamp (h : ℝ) (hh : 0 < h) (hsmall : h < 1 / 4) (t : ℝ) : Interval :=
  ⟨min (max 0 t) (1 - 2 * h), ⟨le_min (le_max_left _ _) (by linarith),
    (min_le_right _ _).trans (by linarith)⟩⟩

theorem continuous_clamp {h : ℝ} (hh : 0 < h) (hsmall : h < 1 / 4) :
    Continuous (clamp h hh hsmall) :=
  ((continuous_const.max continuous_id).min continuous_const).subtype_mk _

theorem clamp_near {h : ℝ} (hh : 0 < h) (hsmall : h < 1 / 4) {x : Interval}
    {t : ℝ} (ht : t ∈ Icc ((x : ℝ) - h) x) :
    dist (clamp h hh hsmall t) x ≤ 2 * h := by
  change dist (min (max 0 t) (1 - 2 * h)) (x : ℝ) ≤ 2 * h
  rw [Real.dist_eq, abs_le]
  constructor
  · have ht' : (x : ℝ) - 2 * h ≤ t := by linarith [ht.1]
    have he : (x : ℝ) - 2 * h ≤ 1 - 2 * h := by linarith [x.property.2]
    have := le_min (ht'.trans (le_max_right 0 t)) he
    linarith
  · have := (min_le_left (max 0 t) (1 - 2 * h)).trans (max_le x.property.1 ht.2)
    linarith

/-- A bounded weight can be approximated by a differentiable weight with a bounded
derivative and a constant terminal interval. Convolution is only used in one dimension. -/
theorem exists_baseline {r : C(Interval, ℝ)} {lo hi η : ℝ}
    (hr : ∀ x, r x ∈ Icc lo hi)
    (hprefix : ∀ x : Interval, (x : ℝ) ≤ 1 / 4 → r x = 1) (hη : 0 < η) :
    ∃ (q dq : ℝ → ℝ) (h : ℝ), 0 < h ∧ h < 1 / 4 ∧
      (∀ x, HasDerivAt q (dq x) x) ∧ (∀ x, |dq x| ≤ (hi - lo) / h) ∧
      (∀ x, q x ∈ Icc lo hi) ∧ (∀ x ≤ 1 / 4, q x = 1) ∧
      (∀ x ≥ 1 - h, q x = q 1) ∧ (∀ x : Interval, |q x - r x| ≤ η / 2) := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous r.continuous) (η / 2) (by positivity)
  let h := min (δ / 4) (1 / 8)
  have hh : 0 < h := lt_min (by positivity) (by norm_num)
  have heighth : h ≤ 1 / 8 := min_le_right _ _
  have hsmall : h < 1 / 4 := by linarith
  have hδh : 2 * h < δ := by linarith [min_le_left (δ / 4) (1 / 8 : ℝ)]
  let f := fun t : ℝ => r (clamp h hh hsmall t)
  have hf : Continuous f := r.continuous.comp (continuous_clamp hh hsmall)
  have hfb (t : ℝ) : f t ∈ Icc lo hi := hr _
  refine ⟨average h f, fun x => (f x - f (x - h)) / h, h, hh, hsmall,
    hasDerivAt_average hf, average_deriv_bound hh hfb, ?_, ?_, ?_, ?_⟩
  · exact fun x => average_bounds hh hf (fun t _ => hfb t)
  · intro x hx
    apply average_eq_const hh hf
    intro t ht
    apply hprefix
    change min (max 0 t) (1 - 2 * h) ≤ 1 / 4
    exact (min_le_left _ _).trans (max_le (by norm_num) (ht.2.trans hx))
  · have htail (x : ℝ) (hx : 1 - h ≤ x) :
        average h f x = r (clamp h hh hsmall 1) := by
      apply average_eq_const hh hf
      intro t ht
      have ht' : 1 - 2 * h ≤ t := by linarith [ht.1]
      have hc : clamp h hh hsmall t = clamp h hh hsmall 1 := by
        apply Subtype.ext
        change min (max 0 t) (1 - 2 * h) = min (max 0 1) (1 - 2 * h)
        rw [min_eq_right (ht'.trans (le_max_right _ _)),
          min_eq_right ((show 1 - 2 * h ≤ 1 by linarith).trans (le_max_right _ _))]
      exact congrArg r hc
    intro x hx
    rw [htail x hx, htail 1 (by linarith)]
  · intro x
    apply abs_le.mpr
    have hb := average_bounds hh hf (x := (x : ℝ)) (lower := r x - η / 2)
      (upper := r x + η / 2) (fun t ht => by
        have hclose := hmod ((clamp_near hh hsmall ht).trans_lt hδh)
        rw [Real.dist_eq, abs_lt] at hclose
        exact ⟨by linarith [hclose.1], by linarith [hclose.2]⟩)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

end

end LayeredBaseline

end

section

open Set

namespace LayeredEnergy

open LayeredGluing

noncomputable section

/-- For a fixed positive, differentiable weight the normalized initial value problem
has slope bounded by a fixed multiple of the frequency. -/
theorem slope_bound {r dr u du : ℝ → ℝ} {k L : ℝ}
    (hk : 0 < k) (hL : 0 ≤ L) (hr : ∀ x ∈ Icc (0 : ℝ) 1, 3 / 4 ≤ r x)
    (hdr : ∀ x, HasDerivAt r (dr x) x)
    (hdrbound : ∀ x ∈ Icc (0 : ℝ) 1, |dr x| ≤ L)
    (hode : SolvesOn 0 1 (fun x => k ^ 2 * r x) u du)
    (hr0 : r 0 = 1) (hu0 : u 0 = 1) (hdu0 : du 0 = 0)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |du x| ≤ Real.exp ((4 / 3 : ℝ) * L) * k := by
  let a : ℝ := (4 / 3) * L
  let Q : ℝ → ℝ := fun t => du t ^ 2 + k ^ 2 * r t * u t ^ 2
  let F : ℝ → ℝ := fun t => Real.exp (-(a * t)) * Q t
  have ha : 0 ≤ a := mul_nonneg (by norm_num) hL
  have hu : ContinuousOn u (Icc 0 1) := fun t ht => (hode t ht).1.continuousWithinAt
  have hdu : ContinuousOn du (Icc 0 1) := fun t ht => (hode t ht).2.continuousWithinAt
  have hc : Continuous r := continuous_iff_continuousAt.mpr fun t => (hdr t).continuousAt
  have hcontQ : ContinuousOn Q (Icc 0 1) :=
    (hdu.pow 2).add ((continuousOn_const.mul hc.continuousOn).mul (hu.pow 2))
  have hcontF : ContinuousOn F (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hcontQ
  have hdiffQ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt Q (k ^ 2 * dr t * u t ^ 2) t := by
    have hm := Ioo_subset_Icc_self ht
    have hn := Icc_mem_nhds ht.1 ht.2
    have hdu1 := ((hode t hm).1.hasDerivAt hn).pow 2
    have hdu2 := ((hode t hm).2.hasDerivAt hn).pow 2
    have hp := (((hdr t).const_mul (k ^ 2)).mul hdu1)
    have h := hdu2.add hp
    convert h using 1 <;> first | rfl |
      (simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]; ring)
  have hdiffF (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (Real.exp (-(a * t)) * (k ^ 2 * dr t * u t ^ 2 - a * Q t)) t := by
    have he := (((hasDerivAt_id t).const_mul a).neg).exp
    have h := he.mul (hdiffQ t ht)
    convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply, id_eq]; ring)
  have hQnonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ k ^ 2 * r t * u t ^ 2 := by
    have hrp : 0 ≤ r t := by linarith [hr t ht]
    positivity
  have hmono : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcontF
    · rw [interior_Icc]
      exact fun t ht => (hdiffF t ht).hasDerivWithinAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdiffF t ht).deriv]
      have hm := Ioo_subset_Icc_self ht
      have hb : dr t ≤ a * r t := by
        calc
          dr t ≤ |dr t| := le_abs_self _
          _ ≤ L := hdrbound t hm
          _ = a * (3 / 4) := by dsimp [a]; ring
          _ ≤ a * r t := mul_le_mul_of_nonneg_left (hr t hm) ha
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg k))
        (sq_nonneg (u t))
      have hv := mul_nonneg ha (sq_nonneg (du t))
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by dsimp [Q]; nlinarith only [hp, hv])
  have hF0 : F 0 = k ^ 2 := by simp [F, Q, hr0, hu0, hdu0]
  have hsmall := hmono (show 0 ∈ Icc (0 : ℝ) 1 by norm_num) hx hx.1
  rw [hF0] at hsmall
  have hQbound : Q x ≤ Real.exp (a * x) * k ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos (a * x)).le
    have he : Real.exp (a * x) * Real.exp (-(a * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simpa only [F, ← mul_assoc, he, one_mul] using hp
  have hle : a * x ≤ a := by simpa using mul_le_mul_of_nonneg_left hx.2 ha
  have hbig : Real.exp (a * x) * k ^ 2 ≤ (Real.exp a * k) ^ 2 := by
    calc
      Real.exp (a * x) * k ^ 2 ≤ Real.exp a * k ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (sq_nonneg k)
      _ ≤ (Real.exp a * k) ^ 2 := by
        have he : 1 ≤ Real.exp a := by simpa using Real.exp_le_exp.mpr ha
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg k)
        nlinarith [sq_nonneg (Real.exp a - 1)]
  have hsq : du x ^ 2 ≤ (Real.exp a * k) ^ 2 :=
    (le_add_of_nonneg_right (hQnonneg x hx)).trans (hQbound.trans hbig)
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le hk.le)

/-- Uniqueness for the bounded continuous-coefficient initial value problem, in
the form needed to identify patched modes with the phase construction. -/
theorem same_initial {q u du v dv : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, |q x| ≤ B)
    (hu : SolvesOn 0 1 q u du) (hv : SolvesOn 0 1 q v dv)
    (h0 : u 0 = v 0) (hd0 : du 0 = dv 0) :
    EqOn u v (Icc 0 1) ∧ EqOn du dv (Icc 0 1) := by
  let a := 1 + B
  let z := fun x : ℝ => u x - v x
  let dz := fun x : ℝ => du x - dv x
  let Q := fun x : ℝ => z x ^ 2 + dz x ^ 2
  let F := fun x : ℝ => Real.exp (-(a * x)) * Q x
  have hsol : SolvesOn 0 1 q z dz := by
    intro x hx
    refine ⟨(hu x hx).1.sub (hv x hx).1, ?_⟩
    have h := (hu x hx).2.sub (hv x hx).2
    convert h using 1 <;> first | rfl | (dsimp [z]; ring)
  have hcontz : ContinuousOn z (Icc 0 1) := fun x hx => (hsol x hx).1.continuousWithinAt
  have hcontdz : ContinuousOn dz (Icc 0 1) := fun x hx => (hsol x hx).2.continuousWithinAt
  have hcontF : ContinuousOn F (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      ((hcontz.pow 2).add (hcontdz.pow 2))
  have hdiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (Real.exp (-(a * x)) * (2 * ((1 - q x) * z x * dz x) - a * Q x)) x := by
    have hm := Ioo_subset_Icc_self hx
    have hn := Icc_mem_nhds hx.1 hx.2
    have hz := ((hsol x hm).1.hasDerivAt hn).pow 2
    have hdz := ((hsol x hm).2.hasDerivAt hn).pow 2
    have he := (((hasDerivAt_id x).const_mul a).neg).exp
    have h := he.mul (hz.add hdz)
    convert h using 1 <;> first | rfl |
      (simp only [Q, Pi.add_apply, Pi.pow_apply, Pi.neg_apply, id_eq, Nat.cast_ofNat]; ring)
  have hmono : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcontF
    · rw [interior_Icc]
      exact fun x hx => (hdiff x hx).hasDerivWithinAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hdiff x hx).deriv]
      have hq' : |1 - q x| ≤ a := calc
        |1 - q x| ≤ |(1 : ℝ)| + |q x| := abs_sub _ _
        _ ≤ a := by simpa [a] using add_le_add_left (hq x (Ioo_subset_Icc_self hx)) 1
      have hprod : (1 - q x) * z x * dz x ≤ a * (|z x| * |dz x|) := calc
        _ ≤ |(1 - q x) * z x * dz x| := le_abs_self _
        _ = |1 - q x| * (|z x| * |dz x|) := by simp only [abs_mul, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hq' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hsq' : 2 * (|z x| * |dz x|) ≤ Q x := by
        have hs := sq_nonneg (|z x| - |dz x|)
        rw [sub_sq, sq_abs, sq_abs] at hs
        dsimp [Q]
        linarith
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb := mul_le_mul_of_nonneg_left hsq' ha
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hprod, hb])
  have hzero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : z x = 0 ∧ dz x = 0 := by
    have hf0 : F 0 = 0 := by simp [F, Q, z, dz, h0, hd0]
    have hF := hmono (show 0 ∈ Icc (0 : ℝ) 1 by norm_num) hx hx.1
    rw [hf0] at hF
    have hQ : Q x ≤ 0 := nonpos_of_mul_nonpos_right hF (Real.exp_pos _)
    have h1 := sq_nonneg (z x)
    have h2 := sq_nonneg (dz x)
    dsimp [Q] at hQ
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨fun x hx => sub_eq_zero.mp (hzero x hx).1, fun x hx => sub_eq_zero.mp (hzero x hx).2⟩

end

end LayeredEnergy

end

section

open Filter Set
open scoped Topology

namespace LayeredDensity

open Arxiv221205872Baire LayeredGluing LayeredPatch LayeredPhaseParam

noncomputable section

/-- The mixed initial-value normalization is fixed for every weight and every
frequency. The right endpoint is a node of the mode. -/
def MixedMode (r : Weight) (k : ℝ) (u du : ℝ → ℝ) : Prop :=
  SolvesOn 0 1 (fun x => k ^ 2 * weightFunction r x) u du ∧
    u 0 = 1 ∧ du 0 = 0 ∧ u 1 = 0

def good (n : ℕ) : Set Weight :=
  {r | ∃ k > (n : ℝ) + 4, ∃ u du, MixedMode r k u du ∧ |du 1| < 1 / ((n : ℝ) + 1)}

theorem weight_extension_eq {r : Weight} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    weightFunction r x = r.val ⟨x, hx⟩ := by
  unfold weightFunction
  rw [Set.projIcc_of_mem zero_le_one hx]

theorem continuousOn_weight (r : Weight) : ContinuousOn (weightFunction r) (Icc (0 : ℝ) 1) :=
  (weightFunction_continuous r).continuousOn

theorem weight_bounds (r : Weight) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    weightFunction r x ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  rw [weight_extension_eq hx]
  exact r.property.1 ⟨x, hx⟩

theorem weight_prefix (r : Weight) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x ≤ 1 / 4) :
    weightFunction r x = 1 := by
  rw [weight_extension_eq hx]
  exact r.property.2 ⟨x, hx⟩ hx'

theorem SolvesOn.restrict_weight {a b c d : ℝ} {q q' u du : ℝ → ℝ}
    (h : SolvesOn a b q u du) (hs : Icc c d ⊆ Icc a b)
    (he : EqOn q q' (Icc c d)) : SolvesOn c d q' u du := by
  intro x hx
  refine ⟨(h x (hs hx)).1.mono hs, ?_⟩
  rw [← he hx]
  exact (h x (hs hx)).2.mono hs

/-- Every admissible weight can be approximated, uniformly, by admissible
weights with a high mixed mode and an arbitrarily small endpoint slope. -/
theorem dense_good (n : ℕ)
    (hlarge : ∀ (r : Weight) (T : ℝ), ∃ k > T, ∃ u du, MixedMode r k u du) :
    Dense (good n) := by
  apply Metric.dense_iff.mpr
  intro r ε hε
  let ρ : ℝ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρle : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hρε : ρ ≤ ε / 2 := min_le_left _ _
  let mid : C(Interval, ℝ) := ⟨fun x => (1 - ρ) * r.val x + ρ, by fun_prop⟩
  have hmid (x : Interval) : mid x ∈ Icc ((3 / 4 : ℝ) + ρ / 4) (5 / 4 - ρ / 4) := by
    have h1 := mul_le_mul_of_nonneg_left (r.property.1 x).1 (sub_nonneg.mpr hρle)
    have h2 := mul_le_mul_of_nonneg_left (r.property.1 x).2 (sub_nonneg.mpr hρle)
    change 3 / 4 + ρ / 4 ≤ (1 - ρ) * r.val x + ρ ∧
      (1 - ρ) * r.val x + ρ ≤ 5 / 4 - ρ / 4
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hmidPrefix (x : Interval) (hx : (x : ℝ) ≤ 1 / 4) : mid x = 1 := by
    change (1 - ρ) * r.val x + ρ = 1
    rw [r.property.2 x hx]
    ring
  have hmidNear (x : Interval) : |mid x - r.val x| ≤ ε / 8 := by
    have hb : |1 - r.val x| ≤ 1 / 4 := by
      rw [abs_le]
      exact ⟨by linarith [(r.property.1 x).2], by linarith [(r.property.1 x).1]⟩
    change |(1 - ρ) * r.val x + ρ - r.val x| ≤ ε / 8
    rw [show (1 - ρ) * r.val x + ρ - r.val x = ρ * (1 - r.val x) by ring,
      abs_mul, abs_of_pos hρ]
    calc
      _ ≤ ρ * (1 / 4) := mul_le_mul_of_nonneg_left hb hρ.le
      _ ≤ _ := by linarith
  obtain ⟨q, dq, h, hh, hsmall, hdq, hdqb, hqb, hqprefix, hqtail, hqnear⟩ :=
    LayeredBaseline.exists_baseline hmid hmidPrefix hε
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun x => (hdq x).continuousAt
  let base : Weight := ⟨⟨fun x => q x, hqc.comp continuous_subtype_val⟩, by
    constructor
    · intro x
      change q x ∈ Icc (3 / 4 : ℝ) (5 / 4)
      exact ⟨by linarith [(hqb x).1], by linarith [(hqb x).2]⟩
    · intro x hx
      exact hqprefix x hx⟩
  have hbase (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : weightFunction base x = q x :=
    weight_extension_eq hx
  let β := q 1
  have hβ : 0 < β := by dsimp [β]; linarith [(hqb 1).1]
  have hβmax : β ≤ 5 / 4 := by dsimp [β]; linarith [(hqb 1).2]
  have hsβ := Real.sqrt_pos.2 hβ
  let gap : ℝ := min (ρ / 4) (ε / 4)
  have hgap : 0 < gap := lt_min (by positivity) (by positivity)
  let γ : ℝ := -min (1 / 2) (gap / 32)
  have hγ : γ < 0 := neg_neg_of_pos (lt_min (by norm_num) (by positivity))
  have hγlarge : |γ| ≤ 1 := by
    rw [abs_of_neg hγ]
    change -(-min (1 / 2) (gap / 32)) ≤ 1
    rw [neg_neg]
    exact (min_le_left _ _).trans (by norm_num)
  have hγsmall : |γ| ≤ gap / 32 := by
    rw [abs_of_neg hγ]
    change -(-min (1 / 2) (gap / 32)) ≤ gap / 32
    rw [neg_neg]
    exact min_le_right _ _
  have hγsq : γ ^ 2 ≤ |γ| := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (abs_nonneg γ) (sub_nonneg.mpr hγlarge)]
  have hpatchSmall : β * (8 * |γ| + 4 * γ ^ 2) ≤ gap := calc
    _ ≤ (5 / 4 : ℝ) * (8 * |γ| + 4 * γ ^ 2) :=
      mul_le_mul_of_nonneg_right hβmax (by positivity)
    _ ≤ 15 * |γ| := by linarith
    _ ≤ gap := by linarith
  let a := 1 - h
  let d := h / 2
  let L := ((5 / 4 - ρ / 4) - (3 / 4 + ρ / 4)) / h
  have hL : 0 ≤ L := by
    apply div_nonneg _ hh.le
    linarith
  let C := Real.exp ((4 / 3 : ℝ) * L)
  let ω := -(γ * (Real.sqrt β * d))
  have hω : 0 < ω := neg_pos.mpr (mul_neg_of_neg_of_pos hγ (mul_pos hsβ (by dsimp [d]; positivity)))
  have hexp : Tendsto (fun k : ℝ => C * k * Real.exp (-ω * k)) atTop (𝓝 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ω hω
    simpa only [Real.rpow_one, mul_zero, mul_assoc] using tendsto_const_nhds.mul ht
  have hsmall' : ∀ᶠ k : ℝ in atTop, C * k * Real.exp (-ω * k) < 1 / ((n : ℝ) + 1) :=
    hexp.eventually_lt_const (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall'
  obtain ⟨k, hkT, u, du, hmode, hu0, hdu0, hu1⟩ :=
    hlarge base (max (max T ((n : ℝ) + 4)) (Real.pi / (Real.sqrt β * d)))
  have hkT' : T ≤ k := le_of_lt ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hkT))
  have hkn : (n : ℝ) + 4 < k := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hkT)
  have hk : 0 < k := lt_trans (by positivity) hkn
  have hkπ : Real.pi / (Real.sqrt β * d) < k := (le_max_right _ _).trans_lt hkT
  have hwidth : Real.pi ≤ k * Real.sqrt β * (1 - a - d) := by
    have h := (div_lt_iff₀ (mul_pos hsβ (by dsimp [d]; positivity))).mp hkπ
    have he : 1 - a - d = d := by dsimp [a, d]; ring
    rw [he, mul_assoc]
    exact h.le
  have hqb' (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 3 / 4 ≤ q x := by
    linarith [(hqb x).1]
  have hqsol : SolvesOn 0 1 (fun x => k ^ 2 * q x) u du :=
    SolvesOn.restrict_weight hmode (fun _ hx => hx) (fun _ hx => by rw [hbase _ hx])
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have htailsol : SolvesOn a 1 (fun _ => (k * Real.sqrt β) ^ 2) u du := by
    apply SolvesOn.restrict_weight hqsol (Icc_subset_Icc_left ha0)
    intro x hx
    change k ^ 2 * q x = (k * Real.sqrt β) ^ 2
    rw [hqtail x hx.1, mul_pow, Real.sq_sqrt hβ.le]
  obtain ⟨b, hb, N, hub, hlength, hwave⟩ :=
    LayeredNodes.terminal_node htailsol ha1 (mul_pos hk hsβ) (by dsimp [d]; positivity) hwidth hu1
  have hb0 : 0 ≤ b := ha0.trans hb.1
  have hb1 : b ≤ 1 := hb.2
  have hrTail (x : ℝ) (hx : x ∈ Icc b 1) : q x = β := hqtail x (hb.1.trans hx.1)
  let w := k * Real.sqrt β
  let R := patchedWeight b w γ β q
  have hRcont : ContinuousOn R (Icc (0 : ℝ) 1) :=
    patchedWeight_continuousOn hb0 hb1 (hqc.continuousOn) (hqtail b hb.1)
  have hRnear (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |R x - q x| ≤ gap :=
    (patchedWeight_closeness hβ.le hrTail x hx).trans hpatchSmall
  have hRrange (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      R x ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hRnear x hx)
    have hg : gap ≤ ρ / 4 := min_le_left _ _
    exact ⟨by linarith [(hqb x).1], by linarith [(hqb x).2]⟩
  let new : Weight := ⟨⟨fun x => R x, continuousOn_iff_continuous_domRestrict.mp hRcont⟩, by
    constructor
    · intro x
      exact hRrange x x.property
    · intro x hx
      have hxb : (x : ℝ) ≤ b := by dsimp [a] at hb; linarith [hb.1]
      change R x = 1
      rw [show R x = q x from splice_eq_left hxb, hqprefix x hx]⟩
  have hnew (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : weightFunction new x = R x :=
    weight_extension_eq hx
  have hmetric : dist new r < ε := by
    have h₀ : 0 ≤ ε / 4 + ε / 2 + ε / 8 := by positivity
    have hd : dist new.val r.val ≤ ε / 4 + ε / 2 + ε / 8 := (ContinuousMap.dist_le h₀).mpr (fun x => by
      change dist (R x) (r.val x) ≤ _
      rw [Real.dist_eq, show R x - r.val x = (R x - q x) + (q x - mid x) + (mid x - r.val x) by ring]
      have hh := (hRnear x x.property).trans (min_le_right _ _)
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hh (hqnear x)))
        (hmidNear x)))
    exact hd.trans_lt (by linarith)
  have hleft : SolvesOn 0 b (fun x => k ^ 2 * q x) u du :=
    SolvesOn.restrict_weight hqsol (Icc_subset_Icc_right hb1) (fun _ _ => rfl)
  obtain ⟨hpatch, hleftu, hleftdu, hrendu, hrenddu⟩ :=
    splice_periodic_tail_weighted (γ := γ) hleft hb0 hb1 hk hβ hub hwave
  have hslope := LayeredEnergy.slope_bound hk hL hqb' hdq (fun x _ => hdqb x) hqsol
    (hqprefix 0 (by norm_num)) hu0 hdu0 b ⟨hb0, hb1⟩
  have hdecay := slope_bound_of_periodic_tail hwave hγ.le (mul_pos hk hsβ).le hlength hslope hrenddu
  have hex : γ * (w * d) = -ω * k := by dsimp [ω, w]; ring
  rw [hex] at hdecay
  let newU := splice b u (cellValue b w γ (du b))
  let newDU := splice b du (cellSlope b w γ (du b))
  refine ⟨new, hmetric, k, hkn, newU, newDU, ?_, hdecay.trans_lt (hT k hkT')⟩
  refine ⟨SolvesOn.restrict_weight hpatch (fun _ hx => hx) ?_, ?_, ?_, hrendu⟩
  · intro x hx
    change k ^ 2 * R x = k ^ 2 * weightFunction new x
    rw [hnew _ hx]
  · exact (hleftu ⟨le_rfl, hb0⟩).trans hu0
  · exact (hleftdu ⟨le_rfl, hb0⟩).trans hdu0

end

end LayeredDensity

end

section

open Set

namespace LayeredWeight

open Arxiv221205872Baire LayeredGluing LayeredPhaseParam
  LayeredMode LayeredDensity

private theorem rebuilt_solves (r : Weight) (k : ℝ) :
    SolvesOn 0 1 (fun x => k ^ 2 * weightFunction r x) (mode (r, k)) (slope (r, k)) :=
  fun _ hx => ⟨mode_deriv (r, k) hx, slope_deriv (r, k) hx⟩

private theorem rebuilt_mixed (r : Weight) (j : ℕ) :
    MixedMode r (eigPair j r).2 (mode (eigPair j r)) (slope (eigPair j r)) :=
  ⟨rebuilt_solves r (eigPair j r).2, mode_zero _, slope_zero _, mode_one j r⟩

private theorem good_eq (n : ℕ) : good n = Good n := by
  ext r
  constructor
  · rintro ⟨k, hk, u, du, hmode, hslope⟩
    obtain ⟨hsol, hu0, hdu0, hu1⟩ := hmode
    have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        |k ^ 2 * weightFunction r x| ≤ k ^ 2 * (5 / 4) := by
      have hp : 0 ≤ weightFunction r x := by linarith [(weight_bounds r hx).1]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg k) hp)]
      exact mul_le_mul_of_nonneg_left (weight_bounds r hx).2 (sq_nonneg k)
    obtain ⟨heq, heq'⟩ := LayeredEnergy.same_initial (by positivity) hb (rebuilt_solves r k)
      hsol ((mode_zero _).trans hu0.symm) ((slope_zero _).trans hdu0.symm)
    have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
    exact mem_good_of_mode r hk ((heq h1).trans hu1) (by rwa [heq' h1])
  · rintro ⟨j, hk, hslope⟩
    exact ⟨(eigPair j r).2, hk, mode (eigPair j r), slope (eigPair j r), rebuilt_mixed r j, hslope⟩

theorem exists_good_weight : ∃ r : Weight, ∀ n, r ∈ good n := by
  apply exists_weight_of_open_dense
  · intro n
    rw [good_eq]
    exact isOpen_good n
  · intro n
    apply dense_good
    intro r T
    obtain ⟨j, hj⟩ := exists_eigPair_frequency_gt r T
    exact ⟨(eigPair j r).2, hj, mode _, slope _, rebuilt_mixed r j⟩

end LayeredWeight

end

section

namespace Arxiv221205872Liouville

open Set MeasureTheory
open scoped ContDiff Interval Topology

noncomputable section

def scale : ℝ := 4 / (1 - Real.exp (-2))

def coordinate (z : ℝ) : ℝ := -1 + (scale / 2) * (1 - Real.exp (-2 * z))

def speed (z : ℝ) : ℝ := scale * Real.exp (-2 * z)

def lift (y : ℝ → ℝ) (z : ℝ) : ℝ := Real.exp z * y (coordinate z)

def liftFirst (y dy : ℝ → ℝ) (z : ℝ) : ℝ :=
  lift y z + Real.exp z * speed z * dy (coordinate z)

def coefficient (r : ℝ → ℝ) (z : ℝ) : ℝ := (speed z ^ 2 * r (coordinate z))⁻¹

theorem scale_pos : 0 < scale := by
  apply div_pos (by norm_num)
  rw [sub_pos, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by norm_num)

theorem speed_pos (z : ℝ) : 0 < speed z := mul_pos scale_pos (Real.exp_pos _)

theorem hasDerivAt_coordinate (z : ℝ) : HasDerivAt coordinate (speed z) z := by
  have h := (hasDerivAt_id z).const_mul (-2 : ℝ)
  have h' : HasDerivAt coordinate
      (0 + scale / 2 * (0 - Real.exp (-2 * z) * (-2 * 1))) z :=
    (hasDerivAt_const z (-1 : ℝ)).add
      (((hasDerivAt_const z (1 : ℝ)).sub h.exp).const_mul (scale / 2))
  convert h' using 1
  unfold speed
  ring

theorem hasDerivAt_speed (z : ℝ) : HasDerivAt speed (-2 * speed z) z := by
  have h : HasDerivAt speed (scale * (Real.exp (-2 * z) * (-2 * 1))) z :=
    ((hasDerivAt_id z).const_mul (-2 : ℝ)).exp.const_mul scale
  convert h using 1
  unfold speed
  ring

@[simp] theorem coordinate_zero : coordinate 0 = -1 := by simp [coordinate]

@[simp] theorem coordinate_one : coordinate 1 = 1 := by
  have hne : 1 - Real.exp (-2) ≠ 0 := by
    have : Real.exp (-2) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  simp only [coordinate, scale, mul_one]
  field_simp; ring

theorem strictMono_coordinate : StrictMono coordinate := by
  intro a b hab
  have he : Real.exp (-2 * b) < Real.exp (-2 * a) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_left he 1) (div_pos scale_pos (by norm_num : (0 : ℝ) < 2))
  unfold coordinate
  linarith

theorem mapsTo_coordinate : MapsTo coordinate (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  intro z hz
  exact ⟨by simpa using strictMono_coordinate.monotone hz.1,
    by simpa using strictMono_coordinate.monotone hz.2⟩

theorem mapsTo_coordinate_Ioo : MapsTo coordinate (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1) := by
  intro z hz
  exact ⟨by simpa using strictMono_coordinate hz.1, by simpa using strictMono_coordinate hz.2⟩

theorem coefficient_pos {r : ℝ → ℝ} (hr : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < r x)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < coefficient r z :=
  inv_pos.mpr (mul_pos (pow_pos (speed_pos z) 2) (hr _ (mapsTo_coordinate hz)))

theorem coefficient_zero_lt_one {r : ℝ → ℝ} (heven : r (-1) = r 1)
    (hpos : 0 < r 1) : coefficient r 0 < coefficient r 1 := by
  simp only [coefficient, coordinate_zero, coordinate_one, heven]
  apply (inv_lt_inv₀ (mul_pos (pow_pos (speed_pos 0) 2) hpos)
    (mul_pos (pow_pos (speed_pos 1) 2) hpos)).2
  apply mul_lt_mul_of_pos_right _ hpos
  apply pow_lt_pow_left₀ _ (speed_pos 1).le (by decide : (2 : ℕ) ≠ 0)
  apply mul_lt_mul_of_pos_left _ scale_pos
  exact Real.exp_lt_exp.mpr (by norm_num)

theorem continuousOn_coefficient {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc (-1 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < r x) : ContinuousOn (coefficient r) (Icc (0 : ℝ) 1) := by
  have hs : Continuous speed := by unfold speed; fun_prop
  have hx : Continuous coordinate := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_coordinate z).continuousAt
  apply ((hs.continuousOn.pow 2).mul (hr.comp hx.continuousOn mapsTo_coordinate)).inv₀
  intro z hz
  exact (mul_pos (pow_pos (speed_pos z) 2) (hpos _ (mapsTo_coordinate hz))).ne'

theorem exp_sq_mul_speed (z : ℝ) : Real.exp z ^ 2 * speed z = scale := by
  rw [speed, show -2 * z = -(z + z) by ring, Real.exp_neg, Real.exp_add, ← pow_two]
  field_simp [Real.exp_ne_zero]

theorem integral_lift_sq_div_coefficient {y r : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1 : ℝ) 1)) (hr : ContinuousOn r (Icc (-1 : ℝ) 1)) :
    (∫ z in (0 : ℝ)..1, lift y z ^ 2 / coefficient r z) =
      scale * ∫ x in (-1 : ℝ)..1, y x ^ 2 * r x := by
  have hs : Continuous speed := by unfold speed; fun_prop
  have hg : ContinuousOn (fun x => y x ^ 2 * r x) (coordinate '' [[(0 : ℝ), 1]]) := by
    apply ((hy.pow 2).mul hr).mono
    rw [uIcc_of_le zero_le_one]
    exact mapsTo_coordinate.image_subset
  have h := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := 1) (fun z _ => hasDerivAt_coordinate z) hs.continuousOn hg
  simp only [coordinate_zero, coordinate_one] at h
  calc
    _ = ∫ z in (0 : ℝ)..1, scale * ((y (coordinate z) ^ 2 * r (coordinate z)) * speed z) := by
      apply intervalIntegral.integral_congr
      intro z _
      change lift y z ^ 2 / coefficient r z =
        scale * ((y (coordinate z) ^ 2 * r (coordinate z)) * speed z)
      rw [coefficient, div_inv_eq_mul, lift, mul_pow]
      calc
        _ = (Real.exp z ^ 2 * speed z) * ((y (coordinate z) ^ 2 * r (coordinate z)) * speed z) := by ring
        _ = _ := by rw [exp_sq_mul_speed]
    _ = _ := by rw [intervalIntegral.integral_const_mul, ← h]; rfl

theorem lift_zero {y : ℝ → ℝ} (hy : y (-1) = 0) : lift y 0 = 0 := by simp [lift, hy]

theorem lift_one {y : ℝ → ℝ} (hy : y 1 = 0) : lift y 1 = 0 := by simp [lift, hy]

theorem contDiffOn_lift {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc (-1 : ℝ) 1)) :
    ContDiffOn ℝ 2 (lift y) (Icc (0 : ℝ) 1) := by
  have hx : ContDiff ℝ 2 coordinate := by unfold coordinate; fun_prop
  exact Real.contDiff_exp.contDiffOn.mul (hy.comp hx.contDiffOn mapsTo_coordinate)

theorem hasDerivWithinAt_lift_one {y : ℝ → ℝ} {dy : ℝ}
    (hy : HasDerivWithinAt y dy (Icc (-1 : ℝ) 1) 1) (hzero : y 1 = 0) :
    HasDerivWithinAt (lift y) (Real.exp 1 * speed 1 * dy) (Icc (0 : ℝ) 1) 1 := by
  have hcomp : HasDerivWithinAt (y ∘ coordinate) (dy * speed 1) (Icc (0 : ℝ) 1) 1 :=
    hy.comp_of_eq 1 (hasDerivAt_coordinate 1).hasDerivWithinAt mapsTo_coordinate coordinate_one.symm
  have h : HasDerivWithinAt (lift y)
      (Real.exp 1 * y (coordinate 1) + Real.exp 1 * (dy * speed 1)) (Icc (0 : ℝ) 1) 1 :=
    (Real.hasDerivAt_exp (1 : ℝ)).hasDerivWithinAt.mul hcomp
  simpa [hzero, mul_assoc, mul_comm dy] using h

theorem derivWithin_lift_one {y : ℝ → ℝ} {dy : ℝ}
    (hy : HasDerivWithinAt y dy (Icc (-1 : ℝ) 1) 1) (hzero : y 1 = 0) :
    derivWithin (lift y) (Icc (0 : ℝ) 1) 1 = Real.exp 1 * speed 1 * dy :=
  (hasDerivWithinAt_lift_one hy hzero).derivWithin
    (uniqueDiffOn_Icc_zero_one 1 (right_mem_Icc.mpr zero_le_one))

theorem hasDerivAt_lift {y dy : ℝ → ℝ} {z : ℝ}
    (hy : HasDerivAt y (dy (coordinate z)) (coordinate z)) :
    HasDerivAt (lift y) (liftFirst y dy z) z := by
  have hx := hasDerivAt_coordinate z
  have h : HasDerivAt (lift y)
      (Real.exp z * y (coordinate z) + Real.exp z * (dy (coordinate z) * speed z)) z :=
    (Real.hasDerivAt_exp z).mul (hy.comp z hx)
  convert h using 1
  unfold liftFirst lift
  ring

theorem hasDerivAt_liftFirst {y dy : ℝ → ℝ} {ddy z : ℝ}
    (hy : HasDerivAt y (dy (coordinate z)) (coordinate z))
    (hdy : HasDerivAt dy ddy (coordinate z)) :
    HasDerivAt (liftFirst y dy) (lift y z + Real.exp z * speed z ^ 2 * ddy) z := by
  have hm : HasDerivAt (fun z => Real.exp z * speed z) (- (Real.exp z * speed z)) z := by
    have hm' : HasDerivAt (fun z => Real.exp z * speed z)
        (Real.exp z * speed z + Real.exp z * (-2 * speed z)) z :=
      (Real.hasDerivAt_exp z).mul (hasDerivAt_speed z)
    convert hm' using 1
    ring
  have h : HasDerivAt (liftFirst y dy)
      (liftFirst y dy z + (-(Real.exp z * speed z) * dy (coordinate z) +
        Real.exp z * speed z * (ddy * speed z))) z :=
    (hasDerivAt_lift hy).add (hm.mul (hdy.comp z (hasDerivAt_coordinate z)))
  convert h using 1
  unfold liftFirst
  ring

/-- The scalar equation on the target slab, with its exact endpoint-compatible derivative. -/
theorem lift_mode_equation {y dy r : ℝ → ℝ} {eigenvalue : ℝ}
    (hr : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < r x)
    (hy : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt y (dy x) x)
    (hdy : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt dy (-eigenvalue * r x * y x) x)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    coefficient r z * (lift y z -
      derivWithin (fun t => derivWithin (lift y) (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) z) =
      eigenvalue * lift y z := by
  have hnear : (fun t => derivWithin (lift y) (Icc (0 : ℝ) 1) t) =ᶠ[𝓝 z] liftFirst y dy := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (hasDerivAt_lift (hy _ (mapsTo_coordinate_Ioo ht))).deriv
  have hz' := mapsTo_coordinate_Ioo hz
  have hsec := hasDerivAt_liftFirst (hy _ hz') (hdy _ hz')
  rw [hnear.derivWithin_eq_of_nhds, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2), hsec.deriv]
  have hr' := (hr _ (mapsTo_coordinate (Ioo_subset_Icc_self hz))).ne'
  have hs' := (speed_pos z).ne'
  unfold coefficient lift
  field_simp; ring

end

end Arxiv221205872Liouville

end

section

namespace Arxiv221205872Liouville

open Set MeasureTheory
open scoped ContDiff Interval

theorem exists_normalized_mode {y dy r : ℝ → ℝ} {eigenvalue M : ℝ}
    (hr : ContinuousOn r (Icc (-1 : ℝ) 1)) (hpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < r x)
    (hy : ContDiffOn ℝ 2 y (Icc (-1 : ℝ) 1))
    (hleft : y (-1) = 0) (hright : y 1 = 0)
    (hdy : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt y (dy x) x)
    (hddy : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt dy (-eigenvalue * r x * y x) x)
    (hend : HasDerivWithinAt y (dy 1) (Icc (-1 : ℝ) 1) 1)
    (hM : 0 < M) (hbound : M ≤ ∫ x in (-1 : ℝ)..1, y x ^ 2 * r x) :
    ∃ u, OMA.S_arxiv_2212_05872.IsNormalizedMode 1 (coefficient r) 1 eigenvalue u ∧
      |derivWithin u (Icc (0 : ℝ) 1) 1| ≤
        (Real.exp 1 * speed 1 / Real.sqrt (scale * M)) * |dy 1| := by
  let mass := ∫ x in (-1 : ℝ)..1, y x ^ 2 * r x
  let norm := Real.sqrt (scale * mass)
  let v : ℝ → ℝ := fun x => norm⁻¹ * y x
  let dv : ℝ → ℝ := fun x => norm⁻¹ * dy x
  have hm : 0 < mass := lt_of_lt_of_le hM hbound
  have hn : 0 < norm := Real.sqrt_pos.2 (mul_pos scale_pos hm)
  have hn_sq : norm ^ 2 = scale * mass := Real.sq_sqrt (mul_nonneg scale_pos.le hm.le)
  have hv : ContDiffOn ℝ 2 v (Icc (-1 : ℝ) 1) := contDiffOn_const.mul hy
  have hvleft : v (-1) = 0 := by simp [v, hleft]
  have hvright : v 1 = 0 := by simp [v, hright]
  have hdv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt v (dv x) x := fun x hx =>
    (hdy x hx).const_mul _
  have hddv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt dv (-eigenvalue * r x * v x) x := by
    intro x hx
    have h : HasDerivAt dv (norm⁻¹ * (-eigenvalue * r x * y x)) x :=
      (hddy x hx).const_mul _
    convert h using 1
    unfold v
    ring
  have hvend : HasDerivWithinAt v (dv 1) (Icc (-1 : ℝ) 1) 1 := hend.const_mul _
  refine ⟨lift v, ?_, ?_⟩
  · refine ⟨contDiffOn_lift hv, lift_zero hvleft, lift_one hvright, ?_, ?_⟩
    · rw [integral_lift_sq_div_coefficient hv.continuousOn hr]
      have hsum : (∫ x in (-1 : ℝ)..1, v x ^ 2 * r x) = (norm⁻¹) ^ 2 * mass := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        change (norm⁻¹ * y x) ^ 2 * r x = (norm⁻¹) ^ 2 * (y x ^ 2 * r x)
        ring
      rw [hsum]
      calc
        _ = (norm ^ 2)⁻¹ * (scale * mass) := by rw [inv_pow]; ring
        _ = 1 := by rw [hn_sq, inv_mul_cancel₀ (mul_pos scale_pos hm).ne']
    · intro z hz
      simpa only [one_mul] using lift_mode_equation hpos hdv hddv hz
  · rw [derivWithin_lift_one hvend hvright]
    have hbase : 0 < Real.sqrt (scale * M) := Real.sqrt_pos.2 (mul_pos scale_pos hM)
    have hle : Real.sqrt (scale * M) ≤ norm :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbound scale_pos.le)
    have hnum : 0 ≤ Real.exp 1 * speed 1 := mul_nonneg (Real.exp_pos _).le (speed_pos _).le
    calc
      _ = (Real.exp 1 * speed 1 / norm) * |dy 1| := by
        rw [show Real.exp 1 * speed 1 * dv 1 = (Real.exp 1 * speed 1 / norm) * dy 1 by
          simp only [dv, div_eq_mul_inv, mul_assoc] ]
        rw [abs_mul, abs_of_nonneg (div_nonneg hnum hn.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hnum hbase hle) (abs_nonneg _)

open LayeredGluing in
theorem exists_normalized_mode_of_mixed {y dy r : ℝ → ℝ} {eigenvalue M : ℝ}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1)) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < r x)
    (hsol : SolvesOn 0 1 (fun x => eigenvalue * r x) y dy)
    (hneumann : dy 0 = 0) (hdirichlet : y 1 = 0)
    (hM : 0 < M) (hbound : M ≤ ∫ x in (0 : ℝ)..1, y x ^ 2 * r x) :
    ∃ u, OMA.S_arxiv_2212_05872.IsNormalizedMode 1 (coefficient (evenReflect r)) 1 eigenvalue u ∧
      |derivWithin u (Icc (0 : ℝ) 1) 1| ≤
        (Real.exp 1 * speed 1 / Real.sqrt (scale * M)) * |dy 1| := by
  let R := evenReflect r
  let Y := evenReflect y
  let D := oddReflect dy
  have hnegone : (-1 : ℝ) < 1 := by norm_num
  have hR : ContinuousOn R (Icc (-1 : ℝ) 1) := continuousOn_evenReflect hr
  have hRpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < R x := by
    intro x hx
    rw [show R x = r |x| from evenReflect_eq_abs r x]
    exact hpos _ ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hcoeff : evenReflect (fun x => eigenvalue * r x) = (fun x => eigenvalue * R x) := by
    funext x
    simp [R, evenReflect_eq_abs]
  have hS : SolvesOn (-1) 1 (fun x => eigenvalue * R x) Y D := by
    rw [← hcoeff]
    exact hsol.evenReflect zero_le_one hneumann
  have hY : ContDiffOn ℝ 2 Y (Icc (-1 : ℝ) 1) :=
    hS.contDiffOn_two hnegone (continuousOn_const.mul hR)
  have hYleft : Y (-1) = 0 := by simp [Y, evenReflect_eq_abs, hdirichlet]
  have hYright : Y 1 = 0 := by simp [Y, evenReflect_eq_abs, hdirichlet]
  have hDright : D 1 = dy 1 := by
    simp [D, oddReflect, splice, show ¬ (1 : ℝ) ≤ 0 by norm_num]
  have hend := (hS 1 (right_mem_Icc.mpr hnegone.le)).1
  have hYder : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Y (D x) x := by
    intro x hx
    exact (hS x (Ioo_subset_Icc_self hx)).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hDder : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt D (-eigenvalue * R x * Y x) x := by
    intro x hx
    simpa only [neg_mul] using (hS x (Ioo_subset_Icc_self hx)).2.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hcont : ContinuousOn (fun x => Y x ^ 2 * R x) (Icc (-1 : ℝ) 1) :=
    (hY.continuousOn.pow 2).mul hR
  have hleft : ContinuousOn (fun x => Y x ^ 2 * R x) [[(-1 : ℝ), 0]] := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact hcont.mono (Icc_subset_Icc_right zero_le_one)
  have hright : ContinuousOn (fun x => Y x ^ 2 * R x) [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]
    exact hcont.mono (Icc_subset_Icc_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    hleft.intervalIntegrable hright.intervalIntegrable
  have hleft_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..0, Y x ^ 2 * R x := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    exact mul_nonneg (sq_nonneg _) (hRpos x (Icc_subset_Icc_right zero_le_one hx)).le
  have hright_eq : (∫ x in (0 : ℝ)..1, Y x ^ 2 * R x) = ∫ x in (0 : ℝ)..1, y x ^ 2 * r x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    change Y x ^ 2 * R x = y x ^ 2 * r x
    simp [R, Y, evenReflect_eq_abs, abs_of_nonneg hx.1]
  have hbound' : M ≤ ∫ x in (-1 : ℝ)..1, Y x ^ 2 * R x := by
    rw [← hsplit, hright_eq]
    linarith
  simpa only [hDright] using
    exists_normalized_mode hR hRpos hY hYleft hYright hYder hDder hend hM hbound'

end Arxiv221205872Liouville

end

section

namespace Arxiv221205872InitialMass

open Set MeasureTheory LayeredGluing
open scoped Interval

theorem eq_cos_on_initial_quarter {r u du : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (hsol : SolvesOn 0 1 (fun x => k ^ 2 * r x) u du)
    (hr : ∀ x ∈ Icc (0 : ℝ) (1 / 4), r x = 1) (hu0 : u 0 = 1) (hdu0 : du 0 = 0) :
    EqOn u (fun x => Real.cos (k * x)) (Icc (0 : ℝ) (1 / 4)) := by
  let U : ℝ → ℝ := fun x => u x - Real.cos (k * x)
  let V : ℝ → ℝ := fun x => du x + k * Real.sin (k * x)
  let energy : ℝ → ℝ := fun x => V x ^ 2 + k ^ 2 * U x ^ 2
  have hu : ContinuousOn u (Icc (0 : ℝ) 1) := fun x hx => (hsol x hx).1.continuousWithinAt
  have hdu : ContinuousOn du (Icc (0 : ℝ) 1) := fun x hx => (hsol x hx).2.continuousWithinAt
  have hU : ContinuousOn U (Icc (0 : ℝ) 1) := hu.sub (by fun_prop)
  have hV : ContinuousOn V (Icc (0 : ℝ) 1) := hdu.add (by fun_prop)
  have hE : ContinuousOn energy (Icc (0 : ℝ) 1) := (hV.pow 2).add (continuousOn_const.mul (hU.pow 2))
  have hE0 : energy 0 = 0 := by simp [energy, U, V, hu0, hdu0]
  have hEder : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), HasDerivAt energy 0 x := by
    intro x hx
    have hx1 : x < 1 := by linarith [hx.2]
    obtain ⟨hxU, hxV⟩ := hsol x ⟨hx.1.le, hx1.le⟩
    have hu' := hxU.hasDerivAt (Icc_mem_nhds hx.1 hx1)
    have hv' := hxV.hasDerivAt (Icc_mem_nhds hx.1 hx1)
    change HasDerivAt du (-(k ^ 2 * r x) * u x) x at hv'
    rw [hr x (Ioo_subset_Icc_self hx), mul_one] at hv'
    have hkx := (hasDerivAt_id x).const_mul k
    have hUd : HasDerivAt U (V x) x := by
      have h : HasDerivAt U (du x - (-Real.sin (k * x) * (k * 1))) x := hu'.sub hkx.cos
      convert h using 1
      unfold V
      ring
    have hVd : HasDerivAt V (-(k ^ 2) * U x) x := by
      have h : HasDerivAt V (-(k ^ 2) * u x + k * (Real.cos (k * x) * (k * 1))) x :=
        hv'.add (hkx.sin.const_mul k)
      convert h using 1
      unfold U
      ring
    have h : HasDerivAt energy
        (2 * V x ^ 1 * (-(k ^ 2) * U x) + k ^ 2 * (2 * U x ^ 1 * V x)) x := by
      exact (hVd.fun_pow 2).fun_add ((hUd.fun_pow 2).const_mul (k ^ 2))
    convert h using 1
    ring
  intro x hx
  rcases hx.1.eq_or_lt with hx0 | hx0
  · subst x
    simp [hu0]
  have hx1 : x ≤ 1 := by linarith [hx.2]
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope energy (fun _ => 0) hx0
    (hE.mono (Icc_subset_Icc_right hx1)) (fun t ht => hEder t ⟨ht.1, ht.2.trans_le hx.2⟩)
  have hEx : energy x = 0 := by
    rw [hE0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hslope
    exact hslope.resolve_right hx0.ne'
  have hprod : k ^ 2 * U x ^ 2 = 0 := by
    unfold energy at hEx
    have hp := mul_nonneg (sq_nonneg k) (sq_nonneg (U x))
    linarith [sq_nonneg (V x)]
  have hUx : U x = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hk.ne'))
  exact sub_eq_zero.mp hUx

theorem integral_cos_sq_quarter {k : ℝ} (hk : 0 < k) :
    (∫ x in (0 : ℝ)..(1 / 4), Real.cos (k * x) ^ 2) =
      1 / 8 + Real.sin (k / 2) / (4 * k) := by
  let F : ℝ → ℝ := fun x => x / 2 + Real.sin (2 * k * x) / (4 * k)
  have hF (x : ℝ) : HasDerivAt F (Real.cos (k * x) ^ 2) x := by
    have hs := ((hasDerivAt_id x).const_mul (2 * k)).sin
    have h : HasDerivAt F (1 / 2 + Real.cos (2 * k * x) * (2 * k * 1) / (4 * k)) x :=
      ((hasDerivAt_id x).div_const 2).add (hs.div_const _)
    convert h using 1
    rw [show 2 * k * x = 2 * (k * x) by ring, Real.cos_two_mul]
    field_simp; ring
  have hi : IntervalIntegrable (fun x => Real.cos (k * x) ^ 2) volume 0 (1 / 4) :=
    (show Continuous (fun x => Real.cos (k * x) ^ 2) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hi]
  simp only [F, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  rw [show 2 * k * (1 / 4) = k / 2 by ring]
  norm_num

theorem initial_quarter_mass {r u du : ℝ → ℝ} {k : ℝ}
    (hk : 4 ≤ k) (hsol : SolvesOn 0 1 (fun x => k ^ 2 * r x) u du)
    (hr : ContinuousOn r (Icc (0 : ℝ) 1)) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < r x)
    (hr1 : ∀ x ∈ Icc (0 : ℝ) (1 / 4), r x = 1) (hu0 : u 0 = 1) (hdu0 : du 0 = 0) :
    (1 / 16 : ℝ) ≤ ∫ x in (0 : ℝ)..1, u x ^ 2 * r x := by
  have hkpos : 0 < k := by linarith
  have hcos := eq_cos_on_initial_quarter hkpos hsol hr1 hu0 hdu0
  have hu : ContinuousOn u (Icc (0 : ℝ) 1) := fun x hx => (hsol x hx).1.continuousWithinAt
  have hi : IntervalIntegrable (fun x => u x ^ 2 * r x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hu.pow 2).mul hr
  have hnegative : -(1 / 16 : ℝ) ≤ Real.sin (k / 2) / (4 * k) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith [Real.neg_one_le_sin (k / 2)]
  calc
    _ ≤ 1 / 8 + Real.sin (k / 2) / (4 * k) := by linarith
    _ = ∫ x in (0 : ℝ)..(1 / 4), Real.cos (k * x) ^ 2 := (integral_cos_sq_quarter hkpos).symm
    _ = ∫ x in (0 : ℝ)..(1 / 4), u x ^ 2 * r x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      intro x hx
      change Real.cos (k * x) ^ 2 = u x ^ 2 * r x
      rw [hcos hx, hr1 x hx, mul_one]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num) _ hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (sq_nonneg _) (hpos x (Ioc_subset_Icc_self hx)).le

end Arxiv221205872InitialMass

end

section

open Set MeasureTheory
open scoped ContDiff Interval Laplacian

namespace LayeredTransverse

open OMA.S_arxiv_2212_05872

noncomputable section

def coord : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' := by
    intro x
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

@[simp] theorem coord_apply (x : Space 1) : coord x = x 0 := rfl

abbrev coordCLM : Space 1 →L[ℝ] ℝ := coord.toLinearIsometry.toContinuousLinearMap

def omega : Set (Space 1) := coord ⁻¹' Ioo 0 Real.pi

private theorem omega_mem (x : Space 1) : x ∈ omega ↔ 0 < coord x ∧ coord x < Real.pi :=
  Iff.rfl

private theorem coord_boundary {x : Space 1} (hx : x ∈ frontier omega) :
    coord x = 0 ∨ coord x = Real.pi := by
  have heq : coord ⁻¹' frontier (Ioo 0 Real.pi) = frontier omega :=
    coord.toHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage coord.continuous _
  rw [← heq] at hx
  change coord x ∈ frontier (Ioo 0 Real.pi) at hx
  rw [frontier_Ioo Real.pi_pos] at hx
  simpa only [mem_insert_iff, mem_singleton_iff] using hx

theorem omega_smooth : IsSmoothDomain omega := by
  have hcont : ContDiff ℝ ∞ (fun x : Space 1 => coord x) := coordCLM.contDiff
  refine ⟨isOpen_Ioo.preimage coord.continuous, ?_, ?_,
    fun x => coord x * (coord x - Real.pi), hcont.mul (hcont.sub contDiff_const), ?_, ?_⟩
  · have hi := (isConnected_Ioo (a := (0 : ℝ)) (b := Real.pi) Real.pi_pos)
    have himage := hi.image coord.symm coord.symm.continuous.continuousOn
    have hset : coord.symm '' Ioo 0 Real.pi = omega := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [omega, mem_preimage, LinearIsometryEquiv.apply_symm_apply] using hy
      · intro hx
        exact ⟨coord x, hx, coord.symm_apply_apply x⟩
    exact hset ▸ himage
  · apply (Metric.isBounded_ball (x := (0 : Space 1)) (r := Real.pi)).subset
    intro x hx
    have h := (omega_mem x).mp hx
    rw [Metric.mem_ball, dist_zero_right, ← coord.norm_map x, Real.norm_eq_abs, abs_of_pos h.1]
    exact h.2
  · ext x
    rw [omega_mem, mem_ofPred_eq]
    constructor
    · intro hx
      exact mul_neg_of_pos_of_neg hx.1 (sub_neg.mpr hx.2)
    · intro hx
      rcases mul_neg_iff.mp hx with h | h
      · exact ⟨h.1, sub_neg.mp h.2⟩
      · linarith [Real.pi_pos, h.1, h.2]
  · intro x hx hz
    have hd := (coordCLM.hasFDerivAt (x := x)).mul
      ((coordCLM.hasFDerivAt (x := x)).sub_const Real.pi)
    have hv := congrArg (fun A : (Space 1 →L[ℝ] ℝ) => A (coord.symm 1))
      (hd.fderiv.symm.trans hz)
    have hiso : coordCLM (coord.symm 1) = 1 := coord.apply_symm_apply 1
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hv
    change coord x * coordCLM (coord.symm 1) +
      (coord x - Real.pi) * coordCLM (coord.symm 1) = 0 at hv
    rw [hiso] at hv
    rcases coord_boundary hx with h | h <;> linarith [Real.pi_pos]

def amplitude : ℝ := (Real.sqrt (Real.pi / 2))⁻¹

def eigenfunction (x : Space 1) : ℝ := amplitude * Real.sin (coord x)

private theorem norm_sin :
    (∫ x in Ioo (0 : ℝ) Real.pi, (amplitude * Real.sin x) ^ 2) = 1 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_self, sub_zero, zero_add]
  unfold amplitude
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (ne_of_gt (show 0 < Real.pi / 2 by positivity))

private theorem phi_smooth : ContDiff ℝ ∞ eigenfunction :=
  contDiff_const.mul (Real.contDiff_sin.comp coordCLM.contDiff)

private theorem laplacian_phi (x : Space 1) : (Δ eigenfunction) x = -eigenfunction x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis eigenfunction
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Fin.sum_univ_one]
  have hfun : eigenfunction = (amplitude • Real.sin) ∘ coordCLM := rfl
  have hs : ContDiff ℝ ∞ (amplitude • Real.sin) := by
    change ContDiff ℝ ∞ (fun t => amplitude * Real.sin t)
    exact contDiff_const.mul Real.contDiff_sin
  have htwo : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)
  rw [hfun, coordCLM.iteratedFDeriv_comp_right hs x htwo]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, EuclideanSpace.basisFun_apply]
  simp [Fin.prod_univ_two, iteratedDeriv_succ', Real.deriv_sin]

theorem omega_eigenvalue : IsTransverseEigenvalue omega 1 := by
  refine ⟨zero_lt_one, eigenfunction, phi_smooth.contDiffOn, phi_smooth.continuous.continuousOn,
    ?_, ?_, ?_⟩
  · intro x hx
    rcases coord_boundary hx with h | h <;> simp [eigenfunction, h]
  · let g : ℝ → ℝ := fun t => (amplitude * Real.sin t) ^ 2
    have h := (LinearIsometryEquiv.measurePreserving coord).setIntegral_preimage_emb
      coord.toHomeomorph.measurableEmbedding g (Ioo 0 Real.pi)
    change (∫ x in coord ⁻¹' Ioo 0 Real.pi, g (coord x)) = 1
    rw [h]
    exact norm_sin
  · intro x _
    rw [laplacian_phi]
    simp

end

end LayeredTransverse

end

section

open Set

namespace LayeredRootBridge

open OMA.S_arxiv_2212_05872

/-- A sequence of high modes with vanishing Dirichlet endpoint derivative prevents
a uniform positive lower bound. The hypotheses refer to the exact catalog normalization. -/
theorem no_minimal_amplitude_of_small_endpoints {d : ℕ} {Ω : Set (Space d)}
    {H m : ℝ} {c : ℝ → ℝ} (hH : 0 < H) (hm : IsTransverseEigenvalue Ω m)
    (hsmall : ∀ threshold : ℝ, ∀ δ > 0, ∃ eigenvalue : ℝ, ∃ u : ℝ → ℝ,
      threshold ≤ eigenvalue ∧ IsNormalizedMode H c m eigenvalue u ∧
        (derivWithin u (Icc 0 H) H) ^ 2 < δ) (ε : ℝ) :
    ¬ MinimalAmplitude Ω H c ε := by
  rintro ⟨lower, hpos, hbound⟩
  obtain ⟨eigenvalue, u, heigenvalue, hu, hδ⟩ := hsmall ((sSup (c '' Icc 0 H) + ε) * m) lower hpos
  have hb := hbound m eigenvalue u hm heigenvalue hu H (right_mem_Icc.mpr hH.le)
  have hend : u H = 0 := hu.2.2.1
  rw [hend, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hb
  exact (not_lt_of_ge hb) hδ

/-- The catalog conjecture is false if such a sequence exists on any admissible slab. -/
theorem disproof_of_small_endpoints {d : ℕ} {Ω : Set (Space d)} {H m : ℝ}
    {c : ℝ → ℝ}
    (hd : 0 < d) (hΩ : IsSmoothDomain Ω) (hH : 0 < H)
    (hc : ContinuousOn c (Icc 0 H)) (hpos : ∀ y ∈ Icc 0 H, 0 < c y)
    (hnc : ∃ y ∈ Icc 0 H, ∃ z ∈ Icc 0 H, c y < c z)
    (hm : IsTransverseEigenvalue Ω m)
    (hsmall : ∀ threshold : ℝ, ∀ δ > 0, ∃ eigenvalue : ℝ, ∃ u : ℝ → ℝ,
      threshold ≤ eigenvalue ∧ IsNormalizedMode H c m eigenvalue u ∧
        (derivWithin u (Icc 0 H) H) ^ 2 < δ) :
    ¬ (type_of% @OMA.S_arxiv_2212_05872.main) := by
  intro h
  exact no_minimal_amplitude_of_small_endpoints hH hm hsmall 1
    (h d hd Ω hΩ H hH c hc hpos hnc 1 zero_lt_one)

end LayeredRootBridge

end

section

namespace Arxiv221205872MixedContradiction

open Set LayeredGluing Arxiv221205872Liouville

/-- A fixed weight that admits the specified mixed modes refutes the exact
minimal amplitude conjecture through the one-dimensional transverse mode. -/
theorem disproof_of_mixed_modes {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < r x)
    (hquarter : ∀ x ∈ Icc (0 : ℝ) (1 / 4), r x = 1)
    (hmixed : ∀ n : ℕ, ∃ k : ℝ, (n : ℝ) + 4 < k ∧ ∃ u du : ℝ → ℝ,
      SolvesOn 0 1 (fun x => k ^ 2 * r x) u du ∧
        u 0 = 1 ∧ du 0 = 0 ∧ u 1 = 0 ∧ |du 1| < 1 / ((n : ℝ) + 1)) :
    ¬ (type_of% @OMA.S_arxiv_2212_05872.main) := by
  have hEven : ContinuousOn (evenReflect r) (Icc (-1 : ℝ) 1) := continuousOn_evenReflect hr
  have hEvenPos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < evenReflect r x := by
    intro x hx
    rw [evenReflect_eq_abs]
    exact hpos _ ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hne : coefficient (evenReflect r) 0 < coefficient (evenReflect r) 1 := by
    apply coefficient_zero_lt_one
    · simp only [evenReflect_eq_abs, abs_neg]
    · exact hEvenPos 1 (by norm_num)
  refine LayeredRootBridge.disproof_of_small_endpoints (by decide : 0 < 1)
    LayeredTransverse.omega_smooth zero_lt_one (continuousOn_coefficient hEven hEvenPos)
    (fun _ hx => coefficient_pos hEvenPos hx) ⟨0, by norm_num, 1, by norm_num, hne⟩
    LayeredTransverse.omega_eigenvalue ?_
  intro threshold δ hδ
  let C := Real.exp 1 * speed 1 / Real.sqrt (scale * (1 / 16))
  have hC : 0 < C := by
    apply div_pos (mul_pos (Real.exp_pos _) (speed_pos _))
    exact Real.sqrt_pos.2 (mul_pos scale_pos (by norm_num))
  have hδsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (max threshold (C / Real.sqrt δ))
  have hn_ge : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_pos : 0 < (n : ℝ) + 1 := by linarith
  obtain ⟨k, hk, u, du, hsol, hu0, hdu0, hu1, hdu1⟩ := hmixed n
  have hk4 : 4 ≤ k := by linarith
  have hmass := Arxiv221205872InitialMass.initial_quarter_mass hk4 hsol hr hpos hquarter hu0 hdu0
  obtain ⟨v, hv, hEndpoint⟩ := exists_normalized_mode_of_mixed hr hpos hsol hdu0 hu1
    (by norm_num : (0 : ℝ) < 1 / 16) hmass
  have hUpper : C * (1 / ((n : ℝ) + 1)) < Real.sqrt δ := by
    rw [mul_one_div]
    have hN : C / Real.sqrt δ < (n : ℝ) + 1 :=
      (lt_of_le_of_lt (le_max_right threshold (C / Real.sqrt δ)) hn).trans (lt_add_one _)
    apply (div_lt_iff₀ hn_pos).2
    simpa only [mul_comm] using (div_lt_iff₀ hδsqrt).1 hN
  have hEndpoint' : |derivWithin v (Icc (0 : ℝ) 1) 1| < Real.sqrt δ :=
    (hEndpoint.trans (mul_le_mul_of_nonneg_left hdu1.le hC.le)).trans_lt hUpper
  refine ⟨k ^ 2, v, ?_, hv, ?_⟩
  · have hN := lt_of_le_of_lt (le_max_left threshold (C / Real.sqrt δ)) hn
    have hsq : k ≤ k ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ k - 1) (by linarith : 0 ≤ k)]
    exact (show threshold ≤ k from by linarith).trans hsq
  · rw [← Real.sq_sqrt hδ.le]
    exact sq_lt_sq.2 (by simpa only [abs_of_nonneg hδsqrt.le] using hEndpoint')

end Arxiv221205872MixedContradiction

end

open Set

/-- A positive continuous layered coefficient can force the endpoint amplitudes
of high non-guided modes to approach zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_05872.main) := by
  obtain ⟨r, hr⟩ := LayeredWeight.exists_good_weight
  apply Arxiv221205872MixedContradiction.disproof_of_mixed_modes
    (LayeredDensity.continuousOn_weight r)
  · intro x hx
    exact lt_of_lt_of_le (by norm_num) (LayeredDensity.weight_bounds r hx).1
  · intro x hx
    exact LayeredPhaseParam.weightFunction_eq_one r hx
  · intro n
    obtain ⟨k, hk, u, du, hmode, hslope⟩ := hr n
    obtain ⟨hsol, hu0, hdu0, hu1⟩ := hmode
    exact ⟨k, hk, u, du, hsol, hu0, hdu0, hu1, hslope⟩
