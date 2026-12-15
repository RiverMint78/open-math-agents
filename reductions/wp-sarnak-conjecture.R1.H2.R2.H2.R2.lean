import OMAReductions.R_wp_sarnak_conjecture_R1_H2_R2

-- Reduction wp-sarnak-conjecture.R1.H2.R2.H2.R2
-- Credit: @RiverMint78

/-!
A one-sided sequence criterion for the centered Sarnak bound.

H1 concerns topological dynamics alone. Coding each point by its future observations
cannot increase the entropy of its orbit closure. The alphabet can be any Hausdorff
uniform space.

H2 asks for cancellation against individual sequences with values in the unit interval,
using the fixed shift on real sequences. Its test set is the closure of all tails of one
sequence. No choice of a dynamical system or an observable remains in the criterion.

We apply the criterion separately to the positive and negative parts. Both vanish at
the base point, and subtraction recovers the original average without a constant term.
-/

open ArithmeticFunction Filter Topology

namespace OMA.R_wp_sarnak_conjecture_R1_H2_R2_H2_R2

/-- The one-sided coding of a single orbit has at most the entropy of its orbit closure. -/
def H1 : Prop :=
  ∀ (X Y : Type) [UniformSpace X] [CompactSpace X] [UniformSpace Y] [T2Space Y]
    (T : X → X), Continuous T → ∀ g : X → Y, Continuous g → ∀ x : X,
      Dynamics.coverEntropy (fun b : ℕ → Y => fun n => b (n + 1))
        (closure (Set.range fun k : ℕ => fun n : ℕ => g (T^[n + k] x))) ≤
      Dynamics.coverEntropy T (closure (Set.range fun k : ℕ => T^[k] x))

/-- Möbius cancellation for a nonnegative scalar sequence with a zero-entropy tail hull. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, a 0 = 0 → (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) →
    Dynamics.coverEntropy (fun b : ℕ → ℝ => fun n => b (n + 1))
      (closure (Set.range fun k : ℕ => fun n : ℕ => a (n + k))) ≤ 0 →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * a n) / (N : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_wp_sarnak_conjecture_R1_H2_R2.H2 := by
  intro hcode hseq X _ _ T hT hent h hh hb x hx m _
  have lift (g : X → ℝ) (hg : Continuous g) (hgx : g x = 0)
      (hgb : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)) / (N : ℝ)) atTop (𝓝 0) := by
    apply hseq (fun n => g (T^[n] x)) hgx (fun n => hgb _)
    exact (hcode X ℝ T hT g hg x).trans
      (((Dynamics.coverEntropy_monotone T) (Set.subset_univ _)).trans_eq hent)
  have hp := lift (fun y => max (h y) 0) (hh.max continuous_const) (by simp [hx])
    (fun y => ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hb y)) zero_le_one⟩)
  have hn := lift (fun y => max (-h y) 0) (hh.neg.max continuous_const) (by simp [hx])
    (fun y => ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hb y)) zero_le_one⟩)
  have hlim : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h (T^[n] x)) / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_zero, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub,
      max_zero_sub_max_neg_zero_eq_self] using hp.sub hn
  have hsmall := Metric.tendsto_nhds.mp hlim (1 / (3 * ((m : ℝ) + 1))) (by positivity)
  apply eventually_atTop.1
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hpos
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN'] at hN
  simpa only [div_mul_eq_mul_div, one_mul] using ((div_lt_iff₀ hN').mp hN).le

end OMA.R_wp_sarnak_conjecture_R1_H2_R2_H2_R2
