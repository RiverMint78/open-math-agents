import OMAStatements.S_mo_291073

open Set OMA.S_mo_291073

namespace MO291073

private def target : Set ℝ := Ioo 0 2 ∪ Ioo 4 6

private theorem not_convex : ¬ Convex ℝ target := by
  intro h
  have h1 : (1 : ℝ) ∈ target := by norm_num [target]
  have h5 : (5 : ℝ) ∈ target := by norm_num [target]
  have hmid := h h1 h5 (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [target] at hmid

/-- The open intervals with endpoints i and i+2 cover (0,k+2). -/
private theorem close_index {k : ℕ} {t : ℝ} (ht : 0 < t) (hu : t < (k:ℝ)+2) :
    ∃ i : Fin (k+1), (i.val:ℝ) < t ∧ t < (i.val:ℝ)+2 := by
  by_cases h : t < 2
  · exact ⟨0, by simpa using ht, by simpa using h⟩
  · let m := ⌊t⌋₊
    have hm : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
    have hlow : (m:ℝ) ≤ t := Nat.floor_le ht.le
    have hhigh : t < (m:ℝ)+1 := Nat.lt_floor_add_one t
    have hm' : m < k+2 := by exact_mod_cast (hlow.trans_lt hu)
    have he : ((m-1 : ℕ):ℝ)+1 = m := by exact_mod_cast Nat.sub_add_cancel hm
    exact ⟨⟨m-1, by omega⟩, by change ((m-1 : ℕ):ℝ)<t; linarith,
      by change t < ((m-1 : ℕ):ℝ)+2; linarith⟩

private theorem grid (a r : ℝ) (hr : 0 < r) (k : ℕ) :
    (⋃ i : Fin (k+1), Metric.ball (a + ((i.val:ℝ)+1)*r) r) =
      Ioo a (a + ((k:ℝ)+2)*r) := by
  ext x
  simp only [mem_iUnion, Real.ball_eq_Ioo, mem_Ioo]
  constructor
  · rintro ⟨i, hl, hu⟩
    have h0 : 0 ≤ (i.val:ℝ)*r := mul_nonneg (by positivity) hr.le
    have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hk := mul_le_mul_of_nonneg_right hi hr.le
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have ht : 0 < (x-a)/r := div_pos (by linarith) hr
    have ht' : (x-a)/r < (k:ℝ)+2 := (div_lt_iff₀ hr).mpr (by linarith)
    obtain ⟨i, hi, hi'⟩ := close_index ht ht'
    have low := (lt_div_iff₀ hr).mp hi
    have high := (div_lt_iff₀ hr).mp hi'
    exact ⟨i, by linarith, by linarith⟩

private noncomputable def rad (m : ℕ) : ℝ := 2 / (2*(m:ℝ)+5)

private theorem layer (m : ℕ) : HasLayer (Ioo (0:ℝ) 3) target (rad m) (1/2) := by
  classical
  let k := 2*m+3
  let r := rad m
  let g (a : ℝ) (i : Fin (k+1)) := a + ((i.val:ℝ)+1)*r
  have hr : 0 < r := by dsimp [r, rad]; positivity
  have scale : ((k:ℝ)+2)*r = 2 := by
    dsimp [k, r, rad]
    push_cast
    field_simp
    <;> ring
  have cover (a : ℝ) : (⋃ i, Metric.ball (g a i) r) = Ioo a (a+2) := by
    change (⋃ i : Fin (k+1), Metric.ball (a + ((i.val:ℝ)+1)*r) r) = _
    rw [grid a r hr k, scale]
  refine ⟨Fin (k+1) ⊕ Fin (k+1), inferInstance, Sum.elim (g 0) (g 1),
    Sum.elim (g 0) (g 4), {0,3}, ∅, ?_, ?_, ?_, ?_⟩
  · rw [iUnion_sum]
    change Ioo (0:ℝ) 3 = (⋃ i, Metric.ball (g 0 i) r) ∪ (⋃ i, Metric.ball (g 1 i) r)
    rw [cover, cover]
    ext x
    simp only [Set.mem_union, mem_Ioo]
    constructor
    · rintro ⟨h0, h3⟩
      by_cases hx : x < 2
      · exact Or.inl ⟨h0, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨h0,h2⟩ | ⟨h1,h3⟩) <;> constructor <;> linarith
  · rw [iUnion_sum]
    change target = (⋃ i, Metric.ball (g 0 i) r) ∪ (⋃ i, Metric.ball (g 4 i) r)
    rw [cover, cover]
    norm_num [target]
  · rintro (i | i)
    · exact Or.inl ⟨0, by simp, by simp⟩
    · exact Or.inl ⟨3, by simp, by change 4 + _ = (1 + _) + 3; ring⟩
  · rw [← Real.sqrt_eq_rpow]
    norm_num [Fintype.card_sum, Fintype.card_fin, k]
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

end MO291073

open MO291073

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291073.main) := by
  intro h
  have hanti : StrictAnti rad := by
    intro m n hmn
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    have : (m:ℝ) < n := by exact_mod_cast hmn
    linarith
  have hpos (m : ℕ) : 0 < rad m := by unfold rad; positivity
  have hc : Convex ℝ (Ioo (0:ℝ) 3) := convex_Ioo _ _
  rcases h ℝ (Ioo 0 3) target rad hanti hpos
      ⟨1/2, by norm_num, by norm_num, layer⟩ with ⟨d, hd⟩ | ⟨s, hs⟩
  · apply not_convex
    rw [hd]
    exact hc.translate d
  · apply not_convex
    rw [hs]
    exact hc.smul s

