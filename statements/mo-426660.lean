import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# A total left derived functor with no point-set lift

Source: https://mathoverflow.net/questions/426660 (carciofo21, CC BY-SA).
Credit: @RiverMint78

We address the explicit counterexample question in the model-category setting of
the post. See M. Shulman, Homotopy limits and colimits and enriched homotopy
theory, Definitions 2.3–2.5. The comparison goes from the proposed lift to
the given functor. After localization it must exhibit the right Kan extension.
Allowing a natural isomorphism to the factorization through the source localization
avoids demanding strict equality of functors. We also ask whether every model
category lacking functorial factorizations can serve as the source of such an
example, and whether the failure of functorial factorization precludes functorial
cofibrant replacement. We prove relative constructions and give actual witnesses.
We use Mathlib's model category axioms with finite limits and colimits. The two
relative constructions preserve small completeness and cocompleteness when given
them. The concrete examples for the last two questions use finite (co)limits.
-/

namespace OMA.S_mo_426660
open CategoryTheory HomotopicalAlgebra

def HasPointSetLeftDerived {C D HC HD : Type*}
    [Category* C] [Category* D] [Category* HC] [Category* HD]
    (F : C ⥤ D) (γ : C ⥤ HC) (δ : D ⥤ HD) : Prop :=
  ∃ (G : C ⥤ D) (a : G ⟶ F) (L : HC ⥤ HD) (e : γ ⋙ L ≅ G ⋙ δ),
    L.IsRightKanExtension (e.hom ≫ Functor.whiskerRight a δ)

def Functorial (C : Type*) [Category* C] [ModelCategory C] : Prop :=
  MorphismProperty.HasFunctorialFactorization (trivialCofibrations C) (fibrations C) ∧
    MorphismProperty.HasFunctorialFactorization (cofibrations C) (trivialFibrations C)

/-- On any category admitting a model structure without functorial
factorizations, there is also such a structure from which *all* functors
admit a point-set left derived functor, for any source localization.
The target comparison functor need not even be a localization. -/
def NoUniversalSource : Prop :=
  ∀ (C : Type*) [c : Category* C] (m : ModelCategory C), ¬ @Functorial C c m →
    ∃ m' : ModelCategory C, ¬ @Functorial C c m' ∧
      ∀ (D HC HD : Type*) [Category* D] [Category* HC] [Category* HD]
        (F : C ⥤ D) (γ : C ⥤ HC) (δ : D ⥤ HD),
        γ.IsLocalization (@weakEquivalences C c m'.categoryWithWeakEquivalences) →
          HasPointSetLeftDerived F γ δ

/-- A functorial cofibrant replacement means a natural trivial fibration
from a functor taking values in cofibrant objects. -/
def HasCofRepl (D : Type*) [Category* D] [ModelCategory D] : Prop :=
  ∃ (o : D) (ho : Limits.IsInitial o) (Q : D ⥤ D) (q : Q ⟶ 𝟭 D),
    ∀ X : D, cofibrations D (ho.to (Q.obj X)) ∧ trivialFibrations D (q.app X)

/-- From any model category lacking functorial factorization produce one
with that same failure but with functorial cofibrant replacement. -/
def CofReplWithoutFactorization : Prop :=
  ∀ (C : Type*) [Category* C] [ModelCategory C], ¬ Functorial C →
    ∃ _ : ModelCategory (WithInitial C), ¬ Functorial (WithInitial C) ∧
      HasCofRepl (WithInitial C)

/-- A concrete source with nonfunctorial factorization from which every
functor admits a point-set left derived functor. -/
def FirstWitness : Prop :=
  ∃ _ : ModelCategory (FGModuleCat.{0} ℤ), ¬ Functorial (FGModuleCat.{0} ℤ) ∧
    ∀ (D HC HD : Type*) [Category* D] [Category* HC] [Category* HD]
      (F : FGModuleCat.{0} ℤ ⥤ D) (γ : FGModuleCat.{0} ℤ ⥤ HC) (δ : D ⥤ HD),
      γ.IsLocalization (weakEquivalences (FGModuleCat.{0} ℤ)) →
        HasPointSetLeftDerived F γ δ

/-- A concrete example with a functorial cofibrant replacement even
though factorization cannot be made functorial. -/
def SecondWitness : Prop :=
  ∃ _ : ModelCategory (WithInitial (FGModuleCat.{0} ℤ)),
    ¬ Functorial (WithInitial (FGModuleCat.{0} ℤ)) ∧
      HasCofRepl (WithInitial (FGModuleCat.{0} ℤ))

universe u v

/-- The counterexample and the two constructions for the follow-up questions. -/
theorem main :
    NoUniversalSource ∧ CofReplWithoutFactorization ∧ FirstWitness ∧ SecondWitness ∧
    ∃ (C D HC HD : Type) (_ : SmallCategory C) (_ : SmallCategory D)
      (_ : SmallCategory HC) (_ : SmallCategory HD)
      (_ : ModelCategory C) (_ : ModelCategory D)
      (F : C ⥤ D) (γ : C ⥤ HC) (δ : D ⥤ HD),
      Functorial C ∧ Functorial D ∧
      γ.IsLocalization (weakEquivalences C) ∧ δ.IsLocalization (weakEquivalences D) ∧
      (∃ (L : HC ⥤ HD) (a : γ ⋙ L ⟶ F ⋙ δ), L.IsRightKanExtension a ∧
        ∀ (A : Type u) (_ : Category.{v} A) (K : HD ⥤ A),
          (L ⋙ K).IsRightKanExtension (Functor.whiskerRight a K)) ∧
      ¬ HasPointSetLeftDerived F γ δ := by
  sorry

end OMA.S_mo_426660
