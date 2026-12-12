import OMAStatements.S_mo_11865
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reconstruction on arbitrary measure spaces

Credit: @RiverMint78

Only finite-window diagonal matrix elements enter the reconstruction.
Scalar density representatives can be chosen independently. We find a
single measurable regular set where they can be combined, use polarization
to read off all the matrix entries and prove stability directly from bounds
on the measurements. The argument works on every finite-measure window,
so no semifiniteness or differentiation basis is required.
-/

namespace Fibres

open OMA.S_mo_11865
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma quadratic_bound (D : H →L[ℂ] H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ w, ‖inner ℂ (D w) w‖ ≤ δ * ‖w‖ ^ 2) : ‖D‖ ≤ 2 * δ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  apply le_trans (Complex.re_le_norm _)
  have hid : inner ℂ (D x) y =
      (inner ℂ (D (y + x)) (y + x) - inner ℂ (D (y - x)) (y - x) +
        Complex.I * inner ℂ (D (y + Complex.I • x)) (y + Complex.I • x) -
        Complex.I * inner ℂ (D (y - Complex.I • x)) (y - Complex.I • x)) / 4 :=
    inner_map_polarization D.toLinearMap y x
  rw [hid, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
  refine le_trans (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _) ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  have h₁ := parallelogram_law_with_norm ℂ y x
  have h₂ := parallelogram_law_with_norm ℂ y (Complex.I • x)
  rw [hx,hy] at h₁
  rw [hy,norm_smul,Complex.norm_I,hx] at h₂
  linarith only [hq (y+x), hq (y-x), hq (y + Complex.I • x), hq (y - Complex.I • x),
    congrArg (δ * ·) h₁, congrArg (δ * ·) h₂]

private lemma dense_bound (e : ℕ → H) (he : Dense (range e))
    (D : H →L[ℂ] H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ i, ‖inner ℂ (D (e i)) (e i)‖ ≤ δ * ‖e i‖ ^ 2) :
    ‖D‖ ≤ 2 * δ := by
  apply quadratic_bound D δ hδ
  have hc : IsClosed {w | ‖inner ℂ (D w) w‖ ≤ δ * ‖w‖ ^ 2} :=
    isClosed_le (D.continuous.inner continuous_id).norm
      (continuous_const.mul (continuous_norm.pow 2))
  intro x
  exact closure_minimal (show range e ⊆ _ by rintro _ ⟨i,rfl⟩; exact hq i) hc (he x)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    {e : ℕ → ∀ x, E x} {v : Set X → ℕ → H} {T U : H →L[ℂ] H}
    {F G : ∀ x, E x →L[ℂ] E x} {q : ℕ → X → ℂ} {S : Set X}

private lemma unique (hd : Direct μ e v) {x : X} {L M : E x →L[ℂ] E x}
    (h : Fits e q x L) (h' : Fits e q x M) : L = M := by
  have h0 := dense_bound (fun i => e i x) (hd.1 x) (L-M) 0 le_rfl (by
    intro i
    rw [sub_apply, inner_sub_left, h i, h' i, sub_self,
      norm_zero, zero_mul])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

private lemma diagonal (hF : Represents μ e v T F) :
    Densities μ v T (fun i x => inner ℂ (F x (e i x)) (e i x)) := by
  intro i
  refine ⟨hF.2.1 i i, ?_⟩
  intro A hA
  obtain ⟨hi,he⟩ := hF.2.2 A hA A hA i i
  rw [inter_self] at hi he
  exact ⟨hi,he.symm⟩

private lemma agree (hF : Represents μ e v T F) (hq : Densities μ v T q)
    (A : Set X) (hA : Window μ A) : ∀ᵐ x ∂μ.restrict A, Fits e q x (F x) := by
  unfold Fits
  rw [ae_all_iff]
  intro i
  have hd := diagonal hF i
  exact ae_eq_restrict_of_forall_setIntegral_eq
    (fun B h₁ h₂ => (hd.2 B ⟨h₁,h₂⟩).1)
    (fun B h₁ h₂ => ((hq i).2 B ⟨h₁,h₂⟩).1)
    (fun B h₁ h₂ => (hd.2 B ⟨h₁,h₂⟩).2.trans (((hq i).2 B ⟨h₁,h₂⟩).2.symm))
    hA.1 hA.2.ne

private lemma regular (hF : Represents μ e v T F) (hq : Densities μ v T q) :
    ∃ S, Regular μ e q S := by
  obtain ⟨C,hC⟩ := hF.1
  refine ⟨{x | Fits e q x (F x)}, ?_, agree hF hq, C,
    fun x hx => ⟨F x,hx,hC x⟩⟩
  unfold Fits
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hF.2.1 i i) (hq i).1

private lemma valid (hS : Regular μ e q S) {x : X} (hx : x ∈ S) :
    Fits e q x (rebuild e q S x) := by
  obtain ⟨_,h⟩ := hS.2.2
  obtain ⟨L,hL,_⟩ := h x hx
  have h' : ∃ M : E x →L[ℂ] E x, x ∈ S ∧ Fits e q x M := ⟨L,hx,hL⟩
  rw [rebuild, dif_pos h']
  exact h'.choose_spec.2

omit [MeasurableSpace X] in
private lemma outside (e : ℕ → ∀ x, E x) (q : ℕ → X → ℂ) {x : X}
    (hx : x ∉ S) : rebuild e q S x = 0 :=
  dif_neg (fun h => hx h.choose_spec.1)

private lemma matrix_entry (hd : Direct μ e v) (hq : Densities μ v T q)
    (hS : Regular μ e q S) (i j : ℕ) :
    Measurable fun x => inner ℂ (rebuild e q S x (e i x)) (e j x) := by
  classical
  let d (k : ℕ) (x : X) := inner ℂ (rebuild e q S x (e k x)) (e k x)
  have hm (k : ℕ) : Measurable (d k) := by
    have he : d k = S.indicator (q k) := by
      ext1 x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact valid hS hx k
      · simp [d, outside e q hx, hx]
    rw [he]
    exact (hq k).1.indicator hS.1
  obtain ⟨k₁,h₁⟩ := hd.2.1 j i 1 (by simp)
  obtain ⟨k₂,h₂⟩ := hd.2.1 j i (-1) (by simp)
  obtain ⟨k₃,h₃⟩ := hd.2.1 j i Complex.I (by simp)
  obtain ⟨k₄,h₄⟩ := hd.2.1 j i (-Complex.I) (by simp)
  have he : (fun x => inner ℂ (rebuild e q S x (e i x)) (e j x)) =
      fun x => (d k₁ x - d k₂ x + Complex.I * d k₃ x - Complex.I * d k₄ x) / 4 := by
    ext1 x
    simp only [d, h₁, h₂, h₃, h₄, one_smul, neg_smul, ← sub_eq_add_neg]
    exact inner_map_polarization (rebuild e q S x).toLinearMap (e j x) (e i x)
  rw [he]
  exact ((((hm k₁).sub (hm k₂)).add ((hm k₃).const_mul Complex.I)).sub
    ((hm k₄).const_mul Complex.I)).div_const 4

private lemma recovered (hd : Direct μ e v) (hF : Represents μ e v T F)
    (hq : Densities μ v T q) (hS : Regular μ e q S) :
    Represents μ e v T (rebuild e q S) := by
  refine ⟨?_, matrix_entry hd hq hS, ?_⟩
  · obtain ⟨C,hC⟩ := hS.2.2
    refine ⟨max C 0, ?_⟩
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨L,hL,h⟩ := hC x hx
      rw [unique hd (valid hS hx) hL]
      exact h.trans (le_max_left _ _)
    · rw [outside e q hx, norm_zero]
      exact le_max_right _ _
  · intro A hA B hB i j
    have hAB : Window μ (A ∩ B) :=
      ⟨hA.1.inter hB.1, lt_of_le_of_lt (measure_mono inter_subset_left) hA.2⟩
    have he : (fun x => inner ℂ (F x (e i x)) (e j x)) =ᵐ[μ.restrict (A ∩ B)]
        fun x => inner ℂ (rebuild e q S x (e i x)) (e j x) := by
      filter_upwards [agree hF hq _ hAB, hS.2.1 _ hAB] with x hx hx'
      rw [unique hd hx (valid hS hx')]
    obtain ⟨hint, hgram⟩ := hF.2.2 A hA B hB i j
    exact ⟨hint.congr he, hgram.trans (integral_congr_ae he)⟩

private lemma bound_scalar {f : X → ℂ} {g : X → ℝ}
    (hf : ∀ A, Window μ A → IntegrableOn f A μ)
    (hg : ∀ A, Window μ A → IntegrableOn g A μ)
    (h0 : ∀ x, 0 ≤ g x)
    (hb : ∀ A, Window μ A → ‖∫ x in A, f x ∂μ‖ ≤ ∫ x in A, g x ∂μ)
    (B : Set X) (hB : Window μ B) : ∀ᵐ x ∂μ.restrict B, ‖f x‖ ≤ g x := by
  have hdir (z : ℂ) : ∀ᵐ x ∂μ.restrict B, (z * f x).re ≤ ‖z‖ * g x := by
    have hi (A : Set X) (hA : Window μ A) :
        IntegrableOn (fun x => ‖z‖ * g x - (z * f x).re) A μ :=
      ((hg A hA).const_mul ‖z‖).sub ((hf A hA).const_mul z).re
    have hn (A : Set X) (hA : Window μ A) :
        0 ≤ ∫ x in A, ‖z‖ * g x - RCLike.re (z * f x) ∂μ := by
      rw [integral_sub ((hg A hA).const_mul ‖z‖) ((hf A hA).const_mul z).re,
        integral_const_mul, integral_re ((hf A hA).const_mul z), integral_const_mul]
      apply sub_nonneg.mpr
      apply le_trans (Complex.re_le_norm _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb A hA) (norm_nonneg _)
    have hv := ae_nonneg_restrict_of_forall_setIntegral_nonneg
      (fun A hm ha => hi A ⟨hm,ha⟩) (fun A hm ha => hn A ⟨hm,ha⟩) hB.1 hB.2.ne
    filter_upwards [hv] with x hx
    exact sub_nonneg.mp hx
  obtain ⟨s,hc,hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hs : ∀ᵐ x ∂μ.restrict B, ∀ z ∈ s, (z * f x).re ≤ ‖z‖ * g x :=
    (ae_ball_iff hc).mpr fun z _ => hdir z
  filter_upwards [hs] with x hx
  by_cases hz : f x = 0
  · rw [hz, norm_zero]
    exact h0 x
  have hclosed : IsClosed {z : ℂ | (z * f x).re ≤ ‖z‖ * g x} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.mul continuous_const))
      (continuous_norm.mul continuous_const)
  have hconj : (conj (f x) * f x).re ≤ ‖conj (f x)‖ * g x :=
    closure_minimal (fun z hz => hx z hz) hclosed (hd _)
  rw [mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.norm_conj, sq] at hconj
  exact le_of_mul_le_mul_left hconj (norm_pos_iff.mpr hz)

private lemma energy (hd : Direct μ e v) (i : ℕ) (A : Set X) (hA : Window μ A) :
    IntegrableOn (fun x => ‖e i x‖ ^ 2) A μ ∧
      ∫ x in A, ‖e i x‖ ^ 2 ∂μ = ‖v A i‖ ^ 2 := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hA.2.ne
  obtain ⟨C,hC⟩ := hd.2.2.2.1 i
  have hi : Integrable (fun x => inner ℂ (e i x) (e i x)) (μ.restrict A) := by
    refine Integrable.of_bound (hd.2.2.1 i i).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall ?_)
    intro x
    exact (norm_inner_le_norm _ _).trans (by
      rw [sq]
      exact mul_self_le_mul_self (norm_nonneg _) (hC x))
  have he := hd.2.2.2.2.2 A hA A hA i i
  rw [inter_self] at he
  constructor
  · simpa only [IntegrableOn, inner_self_eq_norm_sq] using hi.re
  · have h := integral_re hi
    rw [← he, inner_self_eq_norm_sq] at h
    simpa only [inner_self_eq_norm_sq] using h

private lemma stable (hd : Direct μ e v) (hF : Represents μ e v T F)
    (hG : Represents μ e v U G) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ A, Window μ A → ∀ i,
      ‖inner ℂ (T (v A i)) (v A i) - inner ℂ (U (v A i)) (v A i)‖ ≤
        δ * ‖v A i‖ ^ 2)
    (B : Set X) (hB : Window μ B) : ∀ᵐ x ∂μ.restrict B, ‖F x - G x‖ ≤ 2 * δ := by
  have hdiag : ∀ᵐ x ∂μ.restrict B, ∀ i,
      ‖inner ℂ (F x (e i x)) (e i x) - inner ℂ (G x (e i x)) (e i x)‖ ≤
        δ * ‖e i x‖ ^ 2 := by
    rw [ae_all_iff]
    intro i
    have h₁ := (diagonal hF i).2
    have h₂ := (diagonal hG i).2
    refine bound_scalar
      (fun A hA => (h₁ A hA).1.sub (h₂ A hA).1)
      (fun A hA => (energy hd i A hA).1.const_mul δ)
      (fun x => mul_nonneg hδ (sq_nonneg _)) ?_ B hB
    intro A hA
    simp only [Pi.sub_apply]
    rw [integral_sub (h₁ A hA).1 (h₂ A hA).1, (h₁ A hA).2,
      (h₂ A hA).2, integral_const_mul, (energy hd i A hA).2]
    exact hb A hA i
  filter_upwards [hdiag] with x hx
  apply dense_bound (fun i => e i x) (hd.1 x) _ δ hδ
  intro i
  rw [sub_apply, inner_sub_left]
  exact hx i

end

end Fibres

open Fibres OMA.S_mo_11865

theorem OMA.solution : type_of% @OMA.S_mo_11865.main := by
  intro X _ μ E _ _ _ K _ _ _ e v hd T hT
  obtain ⟨F,hF⟩ := hT
  refine ⟨⟨_, diagonal hF⟩, ?_, fun _ _ _ hF' hG => stable hd hF' hG⟩
  intro q hq
  refine ⟨regular hF hq, ?_⟩
  intro S hS
  refine ⟨recovered hd hF hq hS, ?_⟩
  intro x hx L
  exact ⟨fun hL => Fibres.unique hd hL (valid hS hx),
    fun he => he.symm ▸ valid hS hx⟩
