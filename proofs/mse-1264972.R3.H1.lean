import OMAReductions.R_mse_1264972_R3

/-!
# An exact exponential test for rational sums of shifted reciprocal quadratics

We use the complex cotangent expansion from R1. It works for real roots
as well as purely imaginary ones. The period condition justifies cancellation
in the reverse direction. All finite head terms are kept over ℚ.
-/

namespace QuadSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/85ad5ef064f680d956f8441ec44650301c93ee15/reductions/mse-1264972.R1.lean#L105-L119 (via LTS Wiki)
theorem cot_identity (z : ℂ) (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    HasSum (fun n : ℕ => (1 : ℂ) / (((n : ℂ) + 1)^2 - z^2))
      (1 / (2 * z^2) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) / (2 * z)) := by
  have hx : z ∈ Complex.integerComplement :=
    Complex.mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hz n hn.symm
  have h : HasSum (cotTerm z) ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) := by
    rw [cot_series_rep' hx]
    exact (summable_cotTerm hx).hasSum
  have hz0 := Complex.integerComplement.ne_zero hx
  convert! h.mul_left (-1 / (2 * z)) using 1
  · funext n
    rw [cotTerm_identity hx]
    have hden : (z + ((n : ℂ) + 1)) * (z - ((n : ℂ) + 1)) = -(((n : ℂ) + 1)^2 - z^2) := by
      ring
    rw [hden, div_neg]
    field_simp [hz0]
  · field_simp [hz0]
    ring


/-- Cross-multiply only after excluding all integral periods. -/
theorem criterion (z : ℂ) (hn : ∀ n : ℤ, z ≠ (n : ℂ)) (t : ℂ) :
    let w := (Real.pi : ℂ) * Complex.I * z
    1 / (2 * z^2) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) / (2 * z) = t ↔
    w * (Complex.exp (2 * w) + 1) = (1 - 2 * z^2 * t) * (Complex.exp (2 * w) - 1) := by
  intro w
  let E := Complex.exp (2 * w)
  let c := Complex.cot ((Real.pi : ℂ) * z)
  have hz : z ≠ 0 := by simpa using hn 0
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : E ≠ 1 := by
    intro e
    obtain ⟨n,hn'⟩ := Complex.exp_eq_one_iff.mp e
    apply hn n
    apply mul_left_cancel₀ (show 2 * (Real.pi : ℂ) * Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
    dsimp [w] at hn'
    linear_combination hn'
  have hc : c * (Complex.I * (1 - E)) = E + 1 := by
    apply (eq_div_iff (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (Ne.symm he)))).mp
    dsimp [E,w,c]
    rw [show 2 * ((Real.pi : ℂ) * Complex.I * z) =
      2 * (Real.pi : ℂ) * Complex.I * z by ring]
    exact Complex.cot_pi_eq_exp_ratio z
  have hw : w * (E + 1) = (Real.pi : ℂ) * z * c * (E - 1) := by
    calc
      _ = w * (c * (Complex.I * (1 - E))) := by rw [hc]
      _ = -((Real.pi : ℂ) * z * c * (E - 1)) * Complex.I^2 := by dsimp [w]; ring
      _ = _ := by rw [Complex.I_sq]; ring
  have ht : 1 / (2 * z ^ 2) - (Real.pi : ℂ) * c / (2 * z) =
      (1 - (Real.pi : ℂ) * z * c) / (2 * z ^ 2) := by
    field_simp
  change 1 / (2 * z^2) - (Real.pi : ℂ) * c / (2 * z) = t ↔
      w * (E + 1) = (1 - 2 * z^2 * t) * (E - 1)
  rw [hw, ht, mul_left_inj' (sub_ne_zero.mpr he),
    div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (pow_ne_zero _ hz))]
  constructor <;> intro h <;> linear_combination -h

end QuadSeries

theorem OMA.solution : OMA.R_mse_1264972_R3.H1 := by
  intro a b ha _ z hz hn q D T w
  let f (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1)^2 - z^2)
  have hs : (fun n : ℕ => f (n + (a - 1))) =
      fun n : ℕ => (1 : ℂ) / ((n : ℂ)^2 + 2 * (a : ℂ) * (n : ℂ) + (b : ℂ)) := by
    funext n
    unfold f
    rw [hz, Nat.cast_add, Nat.cast_sub ha]
    push_cast
    ring
  have hD : (D : ℂ) = z^2 := by
    rw [hz]
    dsimp [D]
    push_cast
    rfl
  have hT : (T : ℂ) = (q : ℂ) + ∑ j ∈ Finset.range (a - 1), f j := by
    dsimp [T, f]
    push_cast
    rw [hD]
  have hr : ((1 - 2 * D * T : ℚ) : ℂ) = 1 - 2 * z^2 * (T : ℂ) := by
    push_cast
    rw [hD]
  rw [hr]
  refine Iff.trans ?_ (QuadSeries.criterion z hn (T : ℂ))
  rw [hT]
  rw [← Complex.hasSum_ofReal]
  push_cast
  rw [← hs, hasSum_nat_add_iff]
  have hsum := QuadSeries.cot_identity z hn
  constructor
  · exact fun h => hsum.unique h
  · intro h
    rw [← h]
    exact hsum
