import OMAStatements.S_mo_463783

namespace MO463783

private noncomputable def z : ℂ := ⟨-1 / 4, Real.sqrt 15 / 4⟩

private theorem unit_norm : ‖z‖ = 1 := by
  have h := Real.sq_sqrt (show 0 ≤ (15 : ℝ) by norm_num)
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (-1/4 : ℝ) * (-1/4) + (Real.sqrt 15 / 4) * (Real.sqrt 15 / 4) = 1
    nlinarith
  nlinarith [norm_nonneg z]

private theorem quadratic : 2 * z ^ 2 + z + 2 = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ (15 : ℝ) by norm_num)
  apply Complex.ext <;>
    norm_num [z, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem not_fifth : z ^ 5 ≠ 1 := by
  intro h
  have hr : 16 * z ^ 5 = 5 * z - 14 := by
    linear_combination (8*z^3 - 4*z^2 - 6*z + 7) * quadratic
  rw [h] at hr
  have hz : z = 6 := by linear_combination (-1/5 : ℂ) * hr
  have hq := quadratic
  rw [hz] at hq
  norm_num at hq

end MO463783

open MO463783

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463783.main) := by
  intro h
  apply not_fifth
  apply h (Polynomial.X ^ 2 + 1) 5 (by decide) z unit_norm
  norm_num [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_pow]
  simp only [show (2 : ℤ).toNat = 2 from rfl]
  linear_combination quadratic

