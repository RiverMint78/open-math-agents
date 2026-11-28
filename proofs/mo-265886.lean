import OMAStatements.S_mo_265886

/-!
For `T = 2`, take the coefficient pairs (3,4), (4,3) in the first
matrix and (5,7), (7,5) in the second. Their respective row sums are
three and five times the same integer vector (1,0,-1).
-/

open OMA.S_mo_265886

namespace OMA.RowSpaceCounterexample

private def v : Fin 3 → ℤ := ![1, 0, -1]

private theorem swapped_rows (p q : ℤ) :
    bidiagonalRows ![p,q] ![q,p] =
      ![![(p : ℝ), -(q : ℝ), 0], ![0, (q : ℝ), -(p : ℝ)]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem independent (p q : ℤ) (hp : (p : ℝ) ≠ 0) :
    LinearIndependent ℝ (bidiagonalRows ![p,q] ![q,p]) := by
  rw [swapped_rows, Fintype.linearIndependent_iff]
  intro g h i
  have ha := congrFun h 0
  have hb := congrFun h 2
  simp [Fin.sum_univ_two] at ha hb
  fin_cases i
  · exact ha.resolve_right (by exact_mod_cast hp)
  · exact hb.resolve_right (by exact_mod_cast hp)

private theorem in_span (p q : ℤ) (hp : (p : ℝ) ≠ 0) :
    (fun i => (v i : ℝ)) ∈
      Submodule.span ℝ (Set.range (bidiagonalRows ![p,q] ![q,p])) := by
  let R := bidiagonalRows ![p,q] ![q,p]
  have h0 : R 0 ∈ Submodule.span ℝ (Set.range R) := Submodule.subset_span ⟨0, rfl⟩
  have h1 : R 1 ∈ Submodule.span ℝ (Set.range R) := Submodule.subset_span ⟨1, rfl⟩
  have hv : (fun i => (v i : ℝ)) = (p : ℝ)⁻¹ • (R 0 + R 1) := by
    funext i
    fin_cases i <;> simp [R, swapped_rows, v, hp]
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h0 h1)

end OMA.RowSpaceCounterexample

open OMA.RowSpaceCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265886.main) := by
  intro h
  obtain ⟨i, hi⟩ := h 2 2 ![3,4] ![4,3] ![5,7] ![7,5]
    (independent 3 4 (by norm_num)) (independent 5 7 (by norm_num))
    (by intro j; fin_cases j <;> norm_num)
    (by decide) (by decide) v
    (by intro hv; have h0 := congrFun hv 0; norm_num [v] at h0)
    (in_span 3 4 (by norm_num)) (in_span 5 7 (by norm_num))
  fin_cases i <;> norm_num [v] at hi
