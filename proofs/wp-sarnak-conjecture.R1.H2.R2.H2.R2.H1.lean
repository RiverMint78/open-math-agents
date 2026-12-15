import OMAReductions.R_wp_sarnak_conjecture_R1_H2_R2_H2_R2

-- Credit: @RiverMint78

/-!
The orbit map into the one-sided shift is a continuous semiconjugacy. Its image of the
source orbit closure is precisely the closure of the tails, since that source closure is
compact and the sequence space is Hausdorff. We can therefore apply entropy monotonicity
under uniformly continuous semiconjugacies on this particular closed orbit.
-/

theorem OMA.solution : OMA.R_wp_sarnak_conjecture_R1_H2_R2_H2_R2.H1 := by
  intro X Y _ _ _ _ T hT g hg x
  let code : X → ℕ → Y := fun y n => g (T^[n] y)
  let shift : (ℕ → Y) → ℕ → Y := fun b n => b (n + 1)
  let orbit : Set X := Set.range fun k : ℕ => T^[k] x
  have hc : Continuous code :=
    continuous_pi fun n => hg.comp (hT.iterate n)
  have hsemi : Function.Semiconj code T shift := by
    intro y
    funext n
    exact congrArg g (Function.iterate_succ_apply T n y).symm
  have himage : code '' orbit = Set.range (fun k : ℕ => fun n : ℕ => g (T^[n + k] x)) := by
    rw [show orbit = Set.range (fun k : ℕ => T^[k] x) from rfl, ← Set.range_comp]
    congr 1
    funext k n
    exact congrArg g (Function.iterate_add_apply T n k x).symm
  have hclosed : code '' closure orbit = closure (code '' orbit) :=
    image_closure_of_isCompact isClosed_closure.isCompact hc.continuousOn
  rw [← himage, ← hclosed]
  exact Dynamics.coverEntropy_image_le_of_uniformContinuous hsemi
    (CompactSpace.uniformContinuous_of_continuous hc) (closure orbit)
