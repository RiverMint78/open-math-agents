import OMAStatements.S_mo_490841

/-!
# A continuum of independent orthogonal words

Products admit faster finite-rank approximation than the diagonals
used here. Prefix coding makes the diagonals linearly independent
modulo the square ideal. Alternate two fixed buffers after a variable
diagonal. Adjacent products around the word vanish. Signed cyclic
tests on the quotient by products separate all the resulting classes.
-/

namespace OMA.S_mo_490841
noncomputable section

def Sq := Submodule.span ℂ {x : E | ∃ a b : E, TC a ∧ TC b ∧ a*b = x}

def Rapid (T : E) : Prop := ∃ C : ℕ, ∃ B : ℝ,
  ∀ n : ℕ, ∃ F : E, Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ ↑(C * 4^n) ∧
    ‖T - F‖ ≤ B / (16:ℝ)^n

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841

private def errors (T : E) (m : ℕ) : Set ℝ :=
  {r : ℝ | ∃ F : E, F.toLinearMap.rank ≤ ↑m ∧ ‖T - F‖ = r}

private lemma errors_nonempty (T : E) (m : ℕ) : (errors T m).Nonempty := by
  refine ⟨_, 0, ?_, rfl⟩
  change LinearMap.rank (0 : H →ₗ[ℂ] H) ≤ _
  simp

private lemma errors_lb (T : E) (m : ℕ) : 0 ∈ lowerBounds (errors T m) := by
  rintro _ ⟨F, _, rfl⟩
  exact norm_nonneg _

private lemma quarter_condense {f : ℕ → ℝ} (pos : ∀ n, 0 ≤ f n) (anti : Antitone f) :
    (Summable fun n : ℕ => (4:ℝ)^n * f (4^n)) ↔ Summable f := by
  have gap : SuccDiffBounded 4 ((4:ℕ) ^ ·) := by
    intro n
    simp only [pow_succ, smul_eq_mul]
    omega
  have hc := summable_schlomilch_iff_of_nonneg pos (fun _ _ _ h => anti h)
    (pow_pos (by decide : 0 < (4:ℕ))) (pow_right_strictMono₀ (by decide : 1 < (4:ℕ)))
    (by decide : 4 ≠ (0:ℕ)) gap
  rw [← hc]
  constructor
  · intro h
    apply (h.mul_left 3).congr
    intro n
    push_cast
    rw [pow_succ]
    ring
  · intro h
    apply (h.mul_left (1/3)).congr
    intro n
    push_cast
    rw [pow_succ]
    ring

lemma tc_iff_traceClass (T : E) : TC T ↔ TraceClass T := by
  let f (m : ℕ) := sInf (errors T m)
  have pos (m : ℕ) : 0 ≤ f m := le_csInf (errors_nonempty T m) (errors_lb T m)
  have anti : Antitone f := by
    intro m n h
    refine le_csInf (errors_nonempty T m) ?_
    rintro _ ⟨F, hF, rfl⟩
    exact csInf_le (show BddBelow (errors T n) from ⟨0, errors_lb T n⟩)
      ⟨F, hF.trans (Nat.cast_le.mpr h), rfl⟩
  change TC T ↔ Summable f
  rw [← quarter_condense pos anti]
  constructor
  · rintro ⟨C,a,ha,h⟩
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by decide : 1 < (4:ℕ))
    rw [← summable_nat_add_iff k]
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (pos _))
      ?_ (ha.mul_right ((4:ℝ)^k))
    intro n
    obtain ⟨F, hF, he⟩ := h n
    have ht : C * 4^n ≤ 4^(n+k) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hk.le
    have hn : f (4^(n+k)) ≤ a n :=
      (csInf_le (show BddBelow (errors T (4^(n+k))) from ⟨0, errors_lb _ _⟩)
        ⟨F, hF.trans (Nat.cast_le.mpr ht), rfl⟩).trans he
    exact (mul_le_mul_of_nonneg_left hn (pow_nonneg (by norm_num : 0 ≤ (4:ℝ)) (n+k))).trans
      (le_of_eq (by rw [pow_add]; ring))
  · intro hs
    refine ⟨1, fun n => f (4^n) + (1/8:ℝ)^n, ?_, ?_⟩
    · have hg : Summable (fun n : ℕ => (4:ℝ)^n * (1/8:ℝ)^n) := by
        simp_rw [← mul_pow]
        exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hs.add hg).congr fun n => by simp [mul_add]
    · intro n
      have hl : f (4^n) < f (4^n) + (1/8:ℝ)^n := lt_add_of_pos_right _ (by positivity)
      obtain ⟨_, ⟨F, hF, rfl⟩, he⟩ := exists_lt_of_csInf_lt (errors_nonempty T _) hl
      rw [one_mul]
      exact ⟨F, hF, he.le⟩

end OMA.S_mo_490841

namespace OMA.S_mo_490841

private def nearFinite (T : E) (C n : ℕ) (e : ℝ) : Prop :=
  ∃ F : E, F.toLinearMap.rank ≤ ↑(C * 4^n : ℕ) ∧ ‖T-F‖ ≤ e

private lemma near_zero (n : ℕ) : nearFinite 0 0 n 0 := by
  refine ⟨0, ?_, by simp⟩
  change LinearMap.rank (0 : H →ₗ[ℂ] H) ≤ _
  simp

variable {T U : E} {C D n : ℕ} {e d : ℝ}

private lemma near_nonneg (ht : nearFinite T C n e) : 0 ≤ e := by
  obtain ⟨F, _, h⟩ := ht
  exact (norm_nonneg _).trans h

private lemma near_add (ht : nearFinite T C n e) (hu : nearFinite U D n d) :
    nearFinite (T+U) (C+D) n (e+d) := by
  obtain ⟨F, hf, he⟩ := ht
  obtain ⟨G, hg, hd⟩ := hu
  refine ⟨F + G, ?_, ?_⟩
  · rw [add_mul, Nat.cast_add]
    exact (LinearMap.rank_add_le F.toLinearMap G.toLinearMap).trans (add_le_add hf hg)
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add he hd)

private lemma near_smul (c : ℂ) (ht : nearFinite T C n e) :
    nearFinite (c • T) C n (‖c‖*e) := by
  obtain ⟨F, hf, he⟩ := ht
  refine ⟨c • F, ?_, ?_⟩
  · rw [show c • F = (c • (1 : E)) * F from by rw [smul_mul_assoc, one_mul]]
    exact (LinearMap.rank_comp_le_right F.toLinearMap (c • (1 : E)).toLinearMap).trans hf
  · rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

private lemma near_left (U : E) (ht : nearFinite T C n e) :
    nearFinite (U * T) C n (‖U‖*e) := by
  obtain ⟨F, hf, he⟩ := ht
  refine ⟨U * F, (LinearMap.rank_comp_le_right F.toLinearMap U.toLinearMap).trans hf, ?_⟩
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

private lemma near_right (U : E) (ht : nearFinite T C n e) :
    nearFinite (T * U) C n (e*‖U‖) := by
  obtain ⟨F, hf, he⟩ := ht
  refine ⟨F * U, (LinearMap.rank_comp_le_left U.toLinearMap F.toLinearMap).trans hf, ?_⟩
  rw [← sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

private lemma near_product (ht : nearFinite T C n e) (hu : nearFinite U D n d) :
    nearFinite (T * U) (C+D) n (e*d) := by
  have hn := near_nonneg ht
  obtain ⟨F,hf,he⟩ := ht
  obtain ⟨G,hg,hd⟩ := hu
  refine ⟨F * U + (T - F) * G, ?_, ?_⟩
  · rw [add_mul, Nat.cast_add]
    exact (LinearMap.rank_add_le (F * U).toLinearMap ((T-F) * G).toLinearMap).trans
      (add_le_add ((LinearMap.rank_comp_le_left U.toLinearMap F.toLinearMap).trans hf)
        ((LinearMap.rank_comp_le_right G.toLinearMap (T-F).toLinearMap).trans hg))
  · rw [← sub_sub, ← sub_mul, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul he hd (norm_nonneg _) hn)

lemma tc_zero : TC 0 :=
  ⟨0, fun _ => 0, by simp, near_zero⟩

lemma TC.add (ha : TC T) (hb : TC U) : TC (T + U) := by
  obtain ⟨C,a,ha,h⟩ := ha
  obtain ⟨D,b,hb,k⟩ := hb
  exact ⟨C + D, fun n => a n + b n,
    (ha.add hb).congr (fun i => by simp [mul_add]), fun i => near_add (h i) (k i)⟩

lemma TC.smul (ha : TC T) (c : ℂ) : TC (c • T) := by
  obtain ⟨C,a,ha,h⟩ := ha
  exact ⟨C, fun n => ‖c‖ * a n,
    (ha.mul_left ‖c‖).congr (fun i => by ring), fun i => near_smul c (h i)⟩

lemma TC.mul_left (ha : TC T) (U : E) : TC (U * T) := by
  obtain ⟨C,a,ha,h⟩ := ha
  exact ⟨C, fun n => ‖U‖ * a n,
    (ha.mul_left ‖U‖).congr (fun i => by ring), fun i => near_left U (h i)⟩

lemma TC.mul_right (ha : TC T) (U : E) : TC (T * U) := by
  obtain ⟨C,a,ha,h⟩ := ha
  exact ⟨C, fun n => a n * ‖U‖,
    (ha.mul_right ‖U‖).congr (fun i => by ring), fun i => near_right U (h i)⟩

lemma TC.mul (ha : TC T) (_hb : TC U) : TC (T * U) := ha.mul_right _

private lemma fast (ha : TC T) :
    ∃ C : ℕ, ∃ B : ℝ, ∀ n, nearFinite T C n (B / (4:ℝ)^n) := by
  obtain ⟨C,a,ha,h⟩ := ha
  refine ⟨C, ∑' n, (4:ℝ)^n * a n, fun n => ?_⟩
  obtain ⟨F,hf,he⟩ := h n
  refine ⟨F,hf,he.trans ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact ha.le_tsum n fun j _ => mul_nonneg (by positivity) (near_nonneg (h j))

private lemma rapid_zero : Rapid 0 := by
  refine ⟨0,0, fun n => ?_⟩
  rw [zero_div]
  exact near_zero n

private lemma rapid_add (h : Rapid T) (k : Rapid U) : Rapid (T+U) := by
  obtain ⟨C,a,h⟩ := h
  obtain ⟨D,b,k⟩ := k
  refine ⟨C + D, a + b, fun n => ?_⟩
  rw [add_div]
  exact near_add (h n) (k n)

private lemma rapid_smul (c : ℂ) (h : Rapid T) : Rapid (c • T) := by
  obtain ⟨C,a,h⟩ := h
  refine ⟨C, ‖c‖ * a, fun n => ?_⟩
  rw [mul_div_assoc]
  exact near_smul c (h n)

private lemma rapid_product (h : TC T) (k : TC U) : Rapid (T * U) := by
  obtain ⟨C,a,h⟩ := fast h
  obtain ⟨D,b,k⟩ := fast k
  refine ⟨C + D, a*b, fun n => ?_⟩
  have h₁ := near_product (h n) (k n)
  rw [div_mul_div_comm, ← mul_pow, show (4:ℝ) * 4 = 16 by norm_num] at h₁
  exact h₁

lemma rapid_sq (h : T ∈ Sq) : Rapid T := by
  apply Submodule.span_induction (p := fun x _ => Rapid x) _ rapid_zero
    (fun _ _ _ _ => rapid_add) (fun c _ _ => rapid_smul c) h
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact rapid_product ha hb

end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Cardinal
noncomputable section

private def multiplier (w : ℕ × ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) : E :=
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨fun i => w i * x i, (lp.memℓp x).mono' (fun i => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw i))⟩
      map_add' := fun x y => lp.ext (funext fun i => mul_add (w i) (x i) (y i))
      map_smul' := fun a x => lp.ext (funext fun i => mul_left_comm (w i) a (x i)) }
  L.mkContinuous 1 (fun x => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖w i * x i‖ ≤ ‖x i‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i))

private def entry (f : ℕ → ℕ) (i : ℕ × ℕ) : ℂ :=
  if 0 < i.2 ∧ i.1 = f (Nat.log 4 i.2) then (1/8:ℂ)^(Nat.log 4 i.2) else 0

private lemma entry_le (f : ℕ → ℕ) (i : ℕ × ℕ) :
    ‖entry f i‖ ≤ (1/8:ℝ)^(Nat.log 4 i.2) := by
  unfold entry
  split
  · simp [norm_pow]
  · rw [norm_zero]; positivity

private lemma entry_one (f : ℕ → ℕ) (i : ℕ × ℕ) : ‖entry f i‖ ≤ 1 :=
  (entry_le f i).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- The n-th block has 3 ⋅ 4^n coordinates, each of weight 8⁻ⁿ. -/
def diag (f : ℕ → ℕ) : E := multiplier (entry f) (entry_one f)

private lemma diag_apply (f : ℕ → ℕ) (x : H) (i : ℕ × ℕ) :
    diag f x i = entry f i * x i := rfl

lemma diag_coord (f : ℕ → ℕ) (x : H) (n j : ℕ) (h : 4^n ≤ j) (h' : j < 4^(n+1)) :
    diag f x (f n,j) = ((1/8 : ℂ)^n) * x (f n,j) := by
  have hj : 0 < j := lt_of_lt_of_le (by positivity) h
  simp [diag_apply, entry, hj, Nat.log_eq_of_pow_le_of_lt_pow h h']

lemma diag_zero (f : ℕ → ℕ) (x : H) (n j i : ℕ) (h : 4^n ≤ j)
    (h' : j < 4^(n+1)) (hf : i ≠ f n) : diag f x (i,j) = 0 := by
  simp [diag_apply, entry, hf, Nat.log_eq_of_pow_le_of_lt_pow h h']

lemma diag_mul {f g : ℕ → ℕ} (h : ∀ n, f n ≠ g n) : diag f * diag g = 0 := by
  ext x i
  change diag f (diag g x) i = 0
  rw [diag_apply, diag_apply, entry, entry]
  split
  · next hi =>
    rw [if_neg (fun hj => h _ (hi.2.symm.trans hj.2)), zero_mul, mul_zero]
  · rw [zero_mul]

private def window (f : ℕ → ℕ) (n : ℕ) : E :=
  multiplier (fun i => if i.2 < 4^n then entry f i else 0)
    (fun i => by split; exact entry_one _ _; simp)

private lemma window_apply (f : ℕ → ℕ) (n : ℕ) (x : H) (i : ℕ × ℕ) :
    window f n x i = (if i.2 < 4^n then entry f i else 0) * x i := rfl

private lemma window_rank (f : ℕ → ℕ) (n : ℕ) :
    Module.rank ℂ (LinearMap.range (window f n).toLinearMap) ≤ ↑(1 * 4^n : ℕ) := by
  let P : LinearMap.range (window f n).toLinearMap →ₗ[ℂ] (Fin (4^n) → ℂ) :=
    { toFun := fun x j => x.val (f (Nat.log 4 j.val), j.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : Function.Injective P := by
    rintro ⟨x, u, rfl⟩ ⟨y, v, rfl⟩ he
    apply Subtype.ext
    apply lp.ext
    funext i
    change window f n u i = window f n v i
    by_cases hi : i.2 < 4^n
    · by_cases h : i.1 = f (Nat.log 4 i.2)
      · rw [show i = (f (Nat.log 4 i.2), i.2) from Prod.ext h rfl]
        exact congrFun he ⟨i.2,hi⟩
      · simp [window_apply, entry, h]
    · simp [window_apply, hi]
  simpa only [rank_fun', Fintype.card_fin, one_mul] using P.rank_le_of_injective hin

private lemma window_tail (f : ℕ → ℕ) (n : ℕ) :
    ‖diag f - window f n‖ ≤ (1/8:ℝ)^n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have ht : ‖((1/8:ℂ)^n) • x‖ = (1/8:ℝ)^n * ‖x‖ := by simp [norm_smul, norm_pow]
  rw [← ht]
  apply lp.norm_mono (by norm_num)
  intro i
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, diag_apply,
    window_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split
  · rw [sub_self, norm_zero]; exact norm_nonneg _
  · next hi =>
    rw [zero_mul, sub_zero, norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (entry_le f i).trans ?_
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 4) (le_of_not_gt hi)
    simpa [norm_pow] using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/8 by norm_num)
      (by norm_num) hlog

lemma tc_diag (f : ℕ → ℕ) : TC (diag f) := by
  refine ⟨1, fun n => (1/8:ℝ)^n, ?_, fun n => ⟨window f n, window_rank f n, window_tail f n⟩⟩
  simp_rw [← mul_pow]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Filter
noncomputable section


def unitAt (i : ℕ × ℕ) : H :=
  lp.single (E := fun _ : ℕ × ℕ => ℂ) 2 i 1

lemma unit_sum {N : ℕ} (w : Fin N → ℕ × ℕ) (hw : Function.Injective w)
    (a : Fin N → ℂ) (i : Fin N) : (∑ b, a b • unitAt (w b)) (w i) = a i := by
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, unitAt, lp.coeFn_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [lp.single_apply_ne _ _ _ (hw.ne (Ne.symm hb))]
    simp
  · simp

lemma unit_off {N : ℕ} (w : Fin N → ℕ × ℕ) (a : Fin N → ℂ)
    (j : ℕ × ℕ) (hj : j ∉ Set.range w) :
    (∑ b, a b • unitAt (w b)) j = 0 := by
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, unitAt, lp.coeFn_smul, Pi.smul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [lp.single_apply_ne _ _ _ (show j ≠ w b from fun h => hj ⟨b,h.symm⟩)]
  simp

/-- If a diagonal coordinate block is exact on all input vectors, then
any closer finite-rank approximation is injective on that block. -/
lemma block_rank {N : ℕ} (w : Fin N → ℕ × ℕ) (hw : Function.Injective w)
    (T F : E) (d : ℂ) (he : ∀ i, ∀ x : H, T x (w i) = d * x (w i))
    (hF : ‖T - F‖ < ‖d‖) :
    (N : Cardinal) ≤ Module.rank ℂ (LinearMap.range F.toLinearMap) := by
  let v : Fin N → LinearMap.range F.toLinearMap :=
    fun i => F.toLinearMap.rangeRestrict (unitAt (w i))
  have hi : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let x : H := ∑ i, a i • unitAt (w i)
    have hz : F x = 0 := by
      have h := congrArg (fun u : LinearMap.range F.toLinearMap => (u : H)) ha
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at h
      simp only [x,map_sum,map_smul]
      exact h
    have hn : ‖d • x‖ ≤ ‖T x‖ := by
      refine lp.norm_mono (by norm_num) fun j => ?_
      rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
      by_cases hj : j ∈ Set.range w
      · obtain ⟨b,rfl⟩ := hj
        rw [he b x]
      · have e : x j = 0 := unit_off w a j hj
        rw [e,mul_zero,norm_zero]
        exact norm_nonneg _
    have hx : x = 0 := by
      by_contra h
      have hlt := mul_lt_mul_of_pos_right hF (norm_pos_iff.mpr h)
      have hle := (T-F).le_opNorm x
      rw [sub_apply,hz,sub_zero] at hle
      rw [norm_smul] at hn
      exact hlt.not_ge (hn.trans hle)
    have ht : x (w i) = a i := unit_sum w hw a i
    rw [←ht,hx]
    rfl
  simpa only [Cardinal.mk_fin] using hi.cardinal_le_rank

lemma scale_gap {c : ℂ} (hc : c ≠ 0) (B : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, B / (16:ℝ)^n < ‖c * (1/8 : ℂ)^(n+k)‖ := by
  have hn := norm_pos_iff.mpr hc
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (B * 8^k / ‖c‖))] with n h
  rw [div_lt_iff₀ hn] at h
  rw [norm_mul,norm_pow,norm_div,norm_one]
  norm_num
  rw [show (16:ℝ)^n = 2^n * 8^n by rw [←mul_pow]; norm_num, pow_add, one_div, inv_pow, inv_pow]
  field_simp
  linarith

lemma no_block {T : E} (h : Rapid T) (f : ℕ → ℕ) (c : ℂ) (hc : c ≠ 0)
    (ht : ∀ᶠ n : ℕ in Filter.atTop, ∀ j : ℕ, 4^n ≤ j → j < 4^(n+1) →
      ∀ x : H, T x (f n,j) = c * ((1/8 : ℂ)^n * x (f n,j))) : False := by
  obtain ⟨C,B,hF⟩ := h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (show (1:ℕ) < 4 by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 4^(n+k) ≤ j → j < 4^(n+k+1) →
      ∀ x : H, T x (f (n+k),j) = c * ((1/8 : ℂ)^(n+k) * x (f (n+k),j)) := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 ht
    exact eventually_atTop.2 ⟨m, fun n hn => hm (n+k) (by omega)⟩
  obtain ⟨n,htn,hgap⟩ := (hs.and (scale_gap hc B k)).exists
  obtain ⟨F,hr,hn⟩ := hF n
  let w : Fin (4^(n+k)) → ℕ × ℕ := fun i => (f (n+k), 4^(n+k) + i.val)
  have hw : Function.Injective w := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Prod.snd e))
  have he (i) (x : H) : T x (w i) = c * (1/8 : ℂ)^(n+k) * x (w i) := by
    rw [mul_assoc]
    apply htn _ (by omega)
    rw [pow_succ]
    omega
  have hle := (block_rank w hw T F _ he (hn.trans_lt hgap)).trans hr
  have hl : 4^(n+k) ≤ C * 4^n := by exact_mod_cast hle
  rw [pow_add,mul_comm] at hl
  exact (Nat.mul_lt_mul_of_pos_right hk (show 0 < 4^n by positivity)).not_ge hl

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Filter
noncomputable section


/-- Eventually different diagonal schedules have independent images
modulo operators satisfying the faster approximation bound. -/
lemma diag_coeff {ι : Type*} (f : ι → ℕ → ℕ)
    (ha : ∀ i j, i ≠ j → ∀ᶠ n in Filter.atTop, f i n ≠ f j n)
    (s : Finset ι) (a : ι → ℂ) (h : Rapid (∑ i ∈ s, a i • diag (f i))) :
    ∀ i ∈ s, a i = 0 := by
  classical
  intro i hi
  by_contra hc
  apply no_block h (f i) (a i) hc
  have hl : ∀ᶠ n in atTop, ∀ k ∈ s.erase i, f i n ≠ f k n :=
    (s.erase i).eventually_all.mpr (fun k hk => ha i k (Finset.mem_erase.mp hk).1.symm)
  filter_upwards [hl] with n hn
  intro j hj hj' x
  rw [sum_apply,lp.coeFn_sum,Finset.sum_apply]
  simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [diag_coord _ _ _ _ hj hj']
  · intro k hk hki
    rw [diag_zero _ x n j _ hj hj' (hn k (Finset.mem_erase.mpr ⟨hki,hk⟩)),mul_zero]

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841

noncomputable section

open Filter
open scoped Classical

private abbrev Branch := Set ℕ ⊕ Bool

private def address : Branch → ℕ → ℕ
  | .inr false, _ => 0
  | .inr true, _ => 1
  | .inl s, n => Encodable.encode ((Finset.range n).filter fun i => i ∈ s) + 2

private lemma branch_separation (i j : Branch) (h : i ≠ j) :
    ∀ᶠ n in atTop, address i n ≠ address j n := by
  rcases i with s | (_|_) <;> rcases j with t | (_|_)
  · have hs : s ≠ t := fun he => h (congrArg Sum.inl he)
    rw [ne_eq, Set.ext_iff] at hs
    obtain ⟨k, hk⟩ := not_forall.mp hs
    filter_upwards [eventually_gt_atTop k] with n hn
    intro e
    simp only [address, add_left_inj] at e
    have hf := Encodable.encode_injective e
    apply hk
    simpa [Finset.mem_filter, Finset.mem_range, hn] using
      (Iff.of_eq (congrArg (fun X : Finset ℕ => k ∈ X) hf))
  all_goals
    apply Eventually.of_forall
    intro n
    simp [address] at h ⊢

private lemma branch_dual :
    ∃ ψ : Branch → (E →ₗ[ℂ] ℂ), (∀ i j, ψ i (diag (address j)) = if i = j then 1 else 0) ∧
      ∀ i x, x ∈ Sq → ψ i x = 0 := by
  let w : Branch → E ⧸ Sq := fun i => Sq.mkQ (diag (address i))
  have hi : LinearIndependent ℂ w := by
    rw [linearIndependent_iff']
    intro s a h
    apply diag_coeff address branch_separation s a
    apply rapid_sq
    rw [← Submodule.Quotient.mk_eq_zero]
    change Sq.mkQ _ = 0
    rw [map_sum]
    simp only [map_smul]
    exact h
  obtain ⟨g, hg⟩ := hi.repr.exists_extend
  let ψ (i : Branch) := (Finsupp.lapply i : (Branch →₀ ℂ) →ₗ[ℂ] ℂ).comp (g.comp Sq.mkQ)
  refine ⟨ψ, ?_, ?_⟩
  · intro i j
    let x : Submodule.span ℂ (Set.range w) := ⟨w j, Submodule.subset_span (Set.mem_range_self j)⟩
    have h : g (w j) = Finsupp.single j 1 :=
      (LinearMap.congr_fun hg x).trans (hi.repr_eq_single j x rfl)
    change (g (w j)) i = _
    simp [h, Finsupp.single_apply, eq_comm]
  · intro i x hx
    have h : Sq.mkQ x = 0 := by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simp [ψ, h]

lemma dual_pack : ∃ (d : Set ℕ → E) (u v : E) (ψ : Set ℕ → (E →ₗ[ℂ] ℂ)) (χ : E →ₗ[ℂ] ℂ),
    (∀ i, TC (d i)) ∧ TC u ∧ TC v ∧
    (∀ i, d i * u = 0 ∧ d i * v = 0 ∧ u * d i = 0 ∧ v * d i = 0) ∧
    u * v = 0 ∧ v * u = 0 ∧
    (∀ i j, ψ i (d j) = if i = j then 1 else 0) ∧
    (∀ i, ψ i u = 0 ∧ ψ i v = 0) ∧
    χ u = 1 ∧ χ v = 1 ∧ (∀ i, χ (d i) = 0) ∧
    (∀ i x, x ∈ Sq → ψ i x = 0) ∧ (∀ x, x ∈ Sq → χ x = 0) := by
  obtain ⟨ψ, hp, hs⟩ := branch_dual
  refine ⟨fun i => diag (address (.inl i)), diag (address (.inr false)),
    diag (address (.inr true)), fun i => ψ (.inl i), ψ (.inr false) + ψ (.inr true),
    fun _ => tc_diag _, tc_diag _, tc_diag _, ?_, diag_mul ?_, diag_mul ?_,
    ?_, ?_, ?_, ?_, ?_, fun _ => hs _, ?_⟩
  · intro i
    exact ⟨diag_mul fun n => by simp [address], diag_mul fun n => by simp [address],
      diag_mul fun n => by simp [address], diag_mul fun n => by simp [address]⟩
  · simp [address]
  · simp [address]
  · intro i j
    simp [hp]
  · intro i
    simp [hp]
  · simp [hp]
  · simp [hp]
  · intro i
    simp [hp]
  · intro x hx
    simp [hs _ _ hx]

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Set Cardinal
noncomputable section

/- Mark exactly one position and retain the sign of rotating it to
the front. The common functional reads all unmarked positions. -/
variable (ψ χ : E →ₗ[ℂ] ℂ) (s : ℂ)

def unmarked (χ : E →ₗ[ℂ] ℂ) (w : List E) := (w.map χ).prod

@[simp] lemma unmarked_nil : unmarked χ [] = 1 := by simp [unmarked]

@[simp] lemma unmarked_cons (x : E) (w : List E) :
    unmarked χ (x::w) = χ x * unmarked χ w := by simp [unmarked]

def mark (ψ χ : E →ₗ[ℂ] ℂ) (s : ℂ) : List E → ℂ
  | [] => 0
  | x::q => ψ x * unmarked χ q + s * χ x * mark ψ χ s q

lemma mark_join (p q : List E) :
    mark ψ χ s (p ++ q) = mark ψ χ s p * unmarked χ q +
      s^p.length * unmarked χ p * mark ψ χ s q := by
  induction p with
  | nil => simp [mark]
  | cons x p ih =>
      have u : unmarked χ (p ++ q) = unmarked χ p * unmarked χ q := by
        simp [unmarked]
      simp only [List.cons_append,mark,unmarked_cons,List.length_cons,pow_succ,ih,u]
      ring

lemma mark_split (p q : List E) (x : E) :
    mark ψ χ s (p ++ x::q) = mark ψ χ s p * (χ x * unmarked χ q) +
      s^p.length * unmarked χ p * (ψ x * unmarked χ q + s * χ x * mark ψ χ s q) := by
  rw [mark_join,unmarked_cons]
  rfl

lemma mark_cyclic (p : List E) (x : E) :
    mark ψ χ ((-1)^p.length) (p ++ [x]) =
      (-1)^p.length * mark ψ χ ((-1)^p.length) (x::p) := by
  let t := (-1:ℂ)^p.length
  have h : t^p.length = t := by
    dsimp [t]
    rw [← pow_mul]
    rcases Nat.even_or_odd p.length with e|e
    · rw [(e.mul_right _).neg_one_pow,e.neg_one_pow]
    · rw [(e.mul e).neg_one_pow,e.neg_one_pow]
  have ht : t * t = 1 := by
    dsimp [t]
    rw [← mul_pow]
    simp
  change mark ψ χ t _ = t * mark ψ χ t _
  rw [mark_join,h]
  simp only [mark,unmarked_nil,unmarked_cons]
  linear_combination -(χ x * mark ψ χ t p) * ht
end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Set Cardinal
noncomputable section

variable (ψ χ : E →ₗ[ℂ] ℂ)

def reader : Words →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun p : ℕ × List E => if p.1 = 0 then
    mark ψ χ ((-1)^ (p.2.length-1)) p.2 else 0)

lemma read_bar (k : ℕ) (w : List E) : reader ψ χ (bar k w) =
    if k = 0 then mark ψ χ ((-1)^(w.length-1)) w else 0 := by
  simp [reader,bar]

lemma rel_kernel : relations ≤ LinearMap.ker (reader ψ χ) := by
  apply Submodule.span_le.mpr
  intro x hx
  change reader ψ χ x = 0
  change TensorRel x at hx
  cases hx with
  | add k p q x y =>
    simp only [map_sub,read_bar,List.length_append,List.length_cons]
    split
    · rw [mark_split ψ χ _ p q (x+y),mark_split ψ χ _ p q x,mark_split ψ χ _ p q y,
        map_add,map_add]
      ring
    · simp
  | scale k p q c x =>
    simp only [map_sub,map_smul,read_bar,List.length_append,List.length_cons]
    split
    · rw [mark_split ψ χ _ p q (c • x),mark_split ψ χ _ p q x,map_smul,map_smul]
      simp only [smul_eq_mul]
      ring
    · simp
  | zero k p q =>
    rw [read_bar]
    split
    · rw [mark_split ψ χ _ p q 0]
      simp
    · rfl

lemma read_shift (k : ℕ) (w : List E) :
    reader ψ χ (shiftBar k w) = reader ψ χ (bar k w) := by
  cases w using List.reverseRecOn with
  | nil => simp [shiftBar,read_bar,stepRot]
  | append_singleton p x =>
    have h : stepRot (p ++ [x]) = x::p := by simp [stepRot]
    simp only [shiftBar,h,map_smul,read_bar,List.length_append,List.length_cons,
      List.length_nil,Nat.add_sub_cancel,smul_eq_mul]
    split
    · exact (mark_cyclic ψ χ p x).symm
    · simp

lemma diff_bar (k : ℕ) (w : List E) : diff (bar k w) = columnD k w := by
  simp [bar,diff]

lemma read_inner {k : ℕ} (p w : List E)
    (h : k ≠ 0 ∨ ((∀ x, x ∈ Sq → ψ x = 0) ∧ (∀ x, x ∈ Sq → χ x = 0) ∧ ∀ x ∈ w, TC x)) :
    reader ψ χ (innerFaces k p w) = 0 := by
  induction w generalizing p with
  | nil => simp [innerFaces]
  | cons x w ih =>
    cases w with
    | nil => simp [innerFaces]
    | cons y q =>
      rw [innerFaces,map_sub,ih (p ++ [x]) (h.imp_right (fun h' =>
        ⟨h'.1,h'.2.1,fun z hz => h'.2.2 z (List.mem_cons_of_mem _ hz)⟩)),sub_zero,read_bar]
      split
      next hk =>
        obtain ⟨a,b,g⟩ := h.resolve_left (not_not.mpr hk)
        have m : x*y ∈ Sq := Submodule.subset_span ⟨x,y,g _ (by simp),g _ (by simp),rfl⟩
        rw [mark_split ψ χ _ p q (x*y)]
        simp [a _ m,b _ m]
      next => rfl


lemma read_last {k : ℕ} (w : List E)
    (h : k ≠ 0 ∨ ((∀ x, x ∈ Sq → ψ x = 0) ∧ (∀ x, x ∈ Sq → χ x = 0) ∧ ∀ x ∈ w, TC x)) :
    reader ψ χ (lastFace k w) = 0 := by
  cases w with
  | nil => simp [lastFace]
  | cons x q =>
    rw [lastFace]
    cases e : q.reverse with
    | nil => simp
    | cons y p =>
      rw [map_smul,read_bar]
      split
      next hk =>
        obtain ⟨a,b,g⟩ := h.resolve_left (not_not.mpr hk)
        have hy : y ∈ q := by rw [← List.mem_reverse,e]; simp
        have m : y*x ∈ Sq :=
          Submodule.subset_span ⟨y,x,g _ (by simp [hy]),g _ (by simp),rfl⟩
        simp [mark,a _ m,b _ m]
      next => simp

lemma read_norm {k : ℕ} (hk : k ≠ 0) (w : List E) :
    reader ψ χ (normBar k w) = 0 := by
  simp [normBar,map_sum,read_bar,hk]

lemma ignored (hψ : ∀ x, x ∈ Sq → ψ x = 0) (hχ : ∀ x, x ∈ Sq → χ x = 0)
    (k : ℕ) (w : List E) (hw : ∀ x ∈ w, TC x) :
    reader ψ χ (columnD k w) = 0 := by
  unfold columnD
  split
  · rw [map_sub,map_sub,read_shift,read_inner ψ χ _ _ (Or.inr ⟨hψ,hχ,hw⟩)]
    simp
  next he =>
    rw [map_add,map_add,read_inner ψ χ _ _ (Or.inr ⟨hψ,hχ,hw⟩),
      read_last ψ χ _ (Or.inr ⟨hψ,hχ,hw⟩),zero_add,zero_add]
    split
    · exact map_zero _
    · exact read_norm ψ χ (by omega) w

lemma bound_ker (hψ : ∀ x, x ∈ Sq → ψ x = 0) (hχ : ∀ x, x ∈ Sq → χ x = 0)
    (cyclic : Bool) (n : ℕ) :
    boundaries cyclic n ≤ LinearMap.ker (reader ψ χ) := by
  refine sup_le (rel_kernel ψ χ) (Submodule.map_le_iff_le_comap.mpr ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,w,_,_,_,hw,rfl⟩
  change reader ψ χ (diff (bar k w)) = 0
  rw [diff_bar]
  exact ignored ψ χ hψ hχ k w hw

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Filter
noncomputable section


def train (u v : E) : ℕ → List E
  | 0 => []
  | n+1 => u :: train v u n

lemma train_length (u v : E) (n : ℕ) : (train u v n).length = n := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp [train,ih]

lemma train_letters {u v x : E} {n : ℕ} (hx : x ∈ train u v n) :
    x = u ∨ x = v := by
  induction n generalizing u v with
  | zero => simp [train] at hx
  | succ n ih =>
    rw [train, List.mem_cons] at hx
    exact hx.elim Or.inl (fun h => (ih h).symm)

lemma train_inner (k : ℕ) (p : List E) (n : ℕ) (d u v : E)
    (hdu : d*u = 0) (huv : u*v = 0) (hvu : v*u = 0) :
    innerFaces k p (d :: train u v n) ∈ relations := by
  induction n generalizing p d u v with
  | zero => simp [train,innerFaces]
  | succ n ih =>
    rw [train,innerFaces,hdu]
    exact relations.sub_mem (Submodule.subset_span (TensorRel.zero k p (train v u n)))
      (ih (p ++ [d]) u v u huv hvu huv)

lemma train_last (k n : ℕ) (d u v : E) (hud : u*d = 0) (hvd : v*d = 0) :
    lastFace k (d :: train u v n) ∈ relations := by
  rw [lastFace]
  cases e : (train u v n).reverse with
  | nil => exact relations.zero_mem
  | cons y p =>
    have hy : y ∈ train u v n := List.mem_reverse.mp (by simp [e])
    have h : y*d = 0 := (train_letters hy).elim (fun a => a.symm ▸ hud)
      (fun a => a.symm ▸ hvd)
    simp only [h]
    exact relations.smul_mem _ (Submodule.subset_span (TensorRel.zero k [] p.reverse))

lemma train_cycle (cyclic : Bool) (n : ℕ) (d u v : E) (hd : TC d)
    (hu : TC u) (hv : TC v) (hdu : d * u = 0) (hud : u * d = 0)
    (hvd : v * d = 0) (huv : u * v = 0) (hvu : v * u = 0) :
    bar 0 (d :: train u v n) ∈ cycles cyclic n := by
  constructor
  · refine Submodule.subset_span ⟨0, d :: train u v n, Or.inr (by decide),
      List.cons_ne_nil _ _, by simp [train_length], ?_, rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact hd
    rcases train_letters ht with rfl|rfl
    · exact hu
    · exact hv
  · change diff (bar 0 _) ∈ relations
    have e (w : List E) : diff (bar 0 w) = columnD 0 w := by simp [diff,bar]
    rw [e,columnD]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte,add_zero]
    exact relations.add_mem (train_inner _ _ _ _ _ _ hdu huv hvu)
      (train_last _ _ _ _ _ hud hvd)

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Cardinal
noncomputable section

/-- A bounded operator is determined by the countable array of its matrix entries. -/
private lemma card_op : #E ≤ 𝔠 := by
  let record : E → ((ℕ × ℕ) × (ℕ × ℕ) → ℂ) := fun T ij =>
    T (lp.single 2 ij.1 (1:ℂ)) ij.2
  have hi : Function.Injective record := by
    intro T U he
    apply lp.ext_continuousLinearMap (E:=fun _ : ℕ × ℕ => ℂ) (by norm_num)
    intro i
    apply ContinuousLinearMap.ext
    intro x
    have h1 : T (lp.single 2 i (1:ℂ)) = U (lp.single 2 i (1:ℂ)) :=
      lp.ext (funext fun j => congrFun he (i,j))
    have hs : (lp.single 2 i x : H) = x • (lp.single 2 i (1:ℂ) : H) := by
      simpa using (lp.single_smul (E:=fun _ : ℕ × ℕ => ℂ) 2 i x (1:ℂ))
    change T (lp.single 2 i x) = U (lp.single 2 i x)
    rw [hs, map_smul, h1, map_smul]
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, mk_complex, mk_eq_aleph0, lift_id, lift_id, continuum_power_aleph0]

lemma dim_upper (cyclic : Bool) (n : ℕ) : Module.rank ℂ (Homology cyclic n) ≤ 𝔠 := by
  refine (Homology cyclic n).rank_le.trans
    ((rank_quotient_le (R:=ℂ) (M:=Words) (boundaries cyclic n)).trans ?_)
  change Module.rank ℂ ((ℕ × List E) →₀ ℂ) ≤ 𝔠
  rw [rank_finsupp_self', mk_prod, mk_nat, lift_id, lift_id]
  exact (mul_le_mul' aleph0_le_continuum
    ((mk_list_le_max E).trans (max_le aleph0_le_continuum card_op))).trans continuum_mul_self.le

end
end OMA.S_mo_490841

namespace OMA.S_mo_490841
open scoped lp Cardinal
open Set Cardinal
noncomputable section

open scoped Classical

lemma train_one (n : ℕ) (χ : E →ₗ[ℂ] ℂ) (u v : E) (hu : χ u = 1) (hv : χ v = 1) :
    unmarked χ (train u v n) = 1 := by
  induction n generalizing u v with
  | zero => simp [train]
  | succ n ih => rw [train,unmarked_cons,hu,ih v u hv hu,one_mul]

/-- The cyclic tests give a dual system. In particular the argument
does not require a countable Hamel basis or continuous cochains. -/
lemma dim_lower (cyclic : Bool) (n : ℕ) : 𝔠 ≤ Module.rank ℂ (Homology cyclic n) := by
  obtain ⟨d,u,v,ψ,χ,hd,hu,hv,horth,huv,hvu,hδ,_,hχu,hχv,hχd,hψ,hχ⟩ := dual_pack
  let K := boundaries cyclic n
  let vec (i : Set ℕ) : Homology cyclic n :=
    ⟨K.mkQ (bar 0 (d i :: train u v n)),_,train_cycle cyclic n _ u v (hd i) hu hv
      (horth i).1 (horth i).2.2.1 (horth i).2.2.2 huv hvu,rfl⟩
  let test (i : Set ℕ) : Homology cyclic n →ₗ[ℂ] ℂ :=
    (K.liftQ (reader (ψ i) χ) (bound_ker (ψ i) χ (hψ i) hχ cyclic n)).comp
      (Homology cyclic n).subtype
  have h (i j : Set ℕ) : test i (vec j) = if i = j then 1 else 0 := by
    change reader (ψ i) χ (bar 0 (d j :: train u v n)) = _
    simp [read_bar,mark,hδ,hχd,train_one n χ u v hχu hχv]
  have li : LinearIndependent ℂ vec := by
    refine linearIndependent_iff'.mpr ?_
    intro s a e i hi
    have g := congrArg (test i) e
    simpa [map_sum,h,smul_eq_mul,hi] using g
  rw [← mk_set_nat]
  exact li.cardinal_le_rank

lemma dimensions : ∀ (cyclic : Bool) (n : ℕ), Module.rank ℂ (Homology cyclic n) = 𝔠 :=
  fun c n => le_antisymm (dim_upper c n) (dim_lower c n)

end
end OMA.S_mo_490841

open OMA.S_mo_490841

theorem OMA.solution : type_of% @OMA.S_mo_490841.main :=
  ⟨tc_iff_traceClass,dimensions⟩
