import OMAReductions.R_Erdos1221_erdos_1221_parts_i_R1

-- Credit: @RiverMint78

private lemma pts_fract (a : ℕ → ℝ) (n : ℕ) :
    Erdos1221.pts (fun k => Int.fract (a k)) n = Erdos1221.pts a n := by
  funext j
  simp [Erdos1221.pts, Int.fract_fract]

private lemma rSpan_fract (a : ℕ → ℝ) (n r i : ℕ) :
    Erdos1221.rSpan (fun k => Int.fract (a k)) n r i = Erdos1221.rSpan a n r i := by
  simp only [Erdos1221.rSpan, Erdos1221.unrolled, Erdos1221.sortedPoint, pts_fract]

private lemma add_lt_cast_succ (r M : ℕ) (K : ℝ) (hKM : K ≤ (M : ℝ)) :
    (r : ℝ) + K < ((r + M + 1 : ℕ) : ℝ) := by
  push_cast
  linarith

theorem OMA.solution : OMA.R_Erdos1221_erdos_1221_parts_i_R1.H1 := by
  intro h2 K
  set M : ℕ := Nat.ceil K
  obtain ⟨R, hR⟩ := h2 M
  refine Filter.eventually_atTop.mpr ⟨R, fun r hr => ?_⟩
  have hpos : (0 : ℝ) < ((r + M + 1 : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hlt : ENNReal.ofReal ((r : ℝ) + K) < ENNReal.ofReal ((r + M + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (add_lt_cast_succ r M K (Nat.le_ceil K))
  refine lt_of_lt_of_le hlt ?_
  unfold Erdos1221.bigLambda
  refine le_iInf₂ fun a hinj => ?_
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N => ?_)
  have hbnds : ∀ k, 0 ≤ Int.fract (a k) ∧ Int.fract (a k) < 1 :=
    fun k => ⟨Int.fract_nonneg (a k), Int.fract_lt_one (a k)⟩
  obtain ⟨n, hnN, i, hi⟩ := hR r hr (fun k => Int.fract (a k)) hbnds hinj N
  rw [rSpan_fract] at hi
  have hmax : Erdos1221.rSpan a n r i ≤ Erdos1221.maxSpan a n r := by
    unfold Erdos1221.maxSpan
    exact le_ciSup (Set.finite_range (fun j : Fin n => Erdos1221.rSpan a n r j)).bddAbove i
  have hmul : ((r + M + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Erdos1221.maxSpan a n r :=
    le_trans hi (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg n))
  exact ⟨n, hnN, ENNReal.ofReal_le_ofReal hmul⟩
