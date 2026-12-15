import OMAStatements.S_arxiv_2403_10727

/-!
# Gorenstein projective precovers from first syzygies

For the question in V. Becerril, arXiv:2403.10727, one can restrict the target
modules to submodules of free modules. The transfer in H1 holds even for a
projective presentation. It concerns ordinary precovers, with no special
condition on their kernels.
-/

namespace OMA.R_arxiv_2403_10727_R3

open OMA.S_arxiv_2403_10727

/-- A precover of a first syzygy gives a precover of the quotient. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] (P M : Type) [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup M] [Module R M] (p : P →ₗ[R] M),
    Function.Surjective p → HasGorensteinProjectivePrecover R (LinearMap.ker p) →
    HasGorensteinProjectivePrecover R M

/-- The remaining existence question, restricted to submodules of free modules. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] (ι : Type) (N : Submodule R (ι →₀ R)),
    HasGorensteinProjectivePrecover R N

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_10727.main := by
  intro transfer submodules R _ M _ _
  let p := Finsupp.linearCombination R (id : M → M)
  have hp : Function.Surjective p := fun m => ⟨Finsupp.single m 1, by simp [p]⟩
  exact transfer R _ M p hp (submodules R M (LinearMap.ker p))

end OMA.R_arxiv_2403_10727_R3
