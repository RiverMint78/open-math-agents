import OMAStatements.S_mo_426660
import Mathlib

/-
A related example for homotopical categories using a cospan appeared in
amp2600's closed PR https://github.com/lefttosolve2/open-math-agents/pull/195077
(commit c96b089846e603806c408e68c80b3004f0305eb9). We use a different
construction with two functorial model structures on one complete lattice,
then treat the two general questions about nonfunctorial factorization.
-/

namespace OMA.P_mo_426660

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_426660

section General
variable {P Q : Type} [CompleteLattice P] [PartialOrder Q] {l : P → Q} {r : Q → P}
   (h : GaloisConnection l r)

private lemma stable (W : MorphismProperty P) : W.IsStableUnderRetracts := by
  constructor
  intro x y z w f g u hg
  obtain rfl : x = z := le_antisymm u.i.left.le u.r.left.le
  obtain rfl : y = w := le_antisymm u.i.right.le u.r.right.le
  rwa [Subsingleton.elim f g]

def weak (l : P → Q) : MorphismProperty P := fun {x y} _ => l x = l y

def fib (l : P → Q) (r : Q → P) : MorphismProperty P :=
  fun {x y} _ => r (l x) ⊓ y ≤ x

include h in
private lemma clos (x y : P) (xy : x ≤ y) : l (r (l x) ⊓ y) = l x :=
  le_antisymm ((h _ _).mpr inf_le_left) (h.monotone_l (le_inf (h.le_u_l x) xy))

include h in
theorem fac : MorphismProperty.HasFunctorialFactorization
    ((⊤ : MorphismProperty P) ⊓ weak l) (fib l r) := by
  let Z : Arrow P ⥤ P :=
    { obj := fun f => r (l f.left) ⊓ f.right
      map := fun a => homOfLE (inf_le_inf (h.monotone_u (h.monotone_l a.left.le)) a.right.le)
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  refine ⟨⟨{
    Z := Z
    i := { app := fun f => homOfLE (le_inf (h.le_u_l f.left) f.hom.le)
           naturality := by intros; apply Subsingleton.elim }
    p := { app := fun _ => homOfLE inf_le_right
           naturality := by intros; apply Subsingleton.elim }
    fac := by ext; apply Subsingleton.elim
    hi := fun f => ⟨trivial, (clos h _ _ f.hom.le).symm⟩
    hp := ?_ }⟩⟩
  intro f
  change r (l (r (l f.left) ⊓ f.right)) ⊓ f.right ≤ r (l f.left) ⊓ f.right
  rw [clos h _ _ f.hom.le]

omit [PartialOrder Q] in
theorem factrivial (l : P → Q) (r : Q → P) :
    MorphismProperty.HasFunctorialFactorization (⊤ : MorphismProperty P)
      (fib l r ⊓ weak l) := by
  exact ⟨⟨{ Z := Arrow.rightFunc
            i := Arrow.leftToRight
            p := 𝟙 _
            fac := by simp
            hi := fun _ => trivial
            hp := fun _ => ⟨inf_le_right, rfl⟩ }⟩⟩

/-- Every Galois connection from a complete lattice supplies a model structure.
The fibrant replacement is the closure, and both factorizations are functorial. -/
abbrev model (h : GaloisConnection l r) : ModelCategory P where
  categoryWithFibrations := ⟨fib l r⟩
  categoryWithWeakEquivalences := ⟨weak l⟩
  categoryWithCofibrations := ⟨⊤⟩
  cm2 := {
    comp_mem := fun {_ _ _} _ _ a b => Eq.trans a b
    of_postcomp := fun {_ _ _} _ _ b c => Eq.trans c (Eq.symm b)
    of_precomp := fun {_ _ _} _ _ a c => Eq.trans (Eq.symm a) c }
  cm3a := stable _
  cm3b := stable _
  cm3c := stable _
  cm4a := by
    intro a b x y i p _ hi hp
    have e : l a = l b := hi.mem
    have u : r (l x) ⊓ y ≤ x := hp.mem
    constructor
    intro f g sq
    refine ⟨⟨⟨homOfLE ((le_inf ?_ g.le).trans u), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
    apply (h _ _).mp
    rw [← e]
    exact h.monotone_l f.le
  cm4b := by
    intro a b x y i p _ hp he
    have e : l x = l y := he.mem
    have u : r (l x) ⊓ y ≤ x := hp.mem
    rw [e] at u
    have yx := (le_inf (h.le_u_l y) le_rfl).trans u
    constructor
    intro f g sq
    exact ⟨⟨⟨homOfLE (g.le.trans yx), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  cm5a := by
    let := fac h
    exact inferInstanceAs (MorphismProperty.HasFactorization
      ((⊤ : MorphismProperty P) ⊓ weak l) (fib l r))
  cm5b := by
    let := factrivial l r
    exact inferInstanceAs (MorphismProperty.HasFactorization (⊤ : MorphismProperty P)
      (fib l r ⊓ weak l))

include h in
lemma localization (hr : ∀ y, l (r y) = y) :
    h.monotone_l.functor.IsLocalization (weak l) := by
  let : h.monotone_u.functor.Full := ⟨fun {a b} f => ⟨homOfLE (by
    have e : l (r a) ≤ l (r b) := h.monotone_l f.le
    rwa [hr, hr] at e), Subsingleton.elim _ _⟩⟩
  let : h.monotone_u.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have eq : weak l = (MorphismProperty.isomorphisms Q).inverseImage h.monotone_l.functor := by
    funext x y f
    exact propext (PartialOrder.isIso_iff_eq (h.monotone_l.functor.map f)).symm
  rw [eq]
  exact h.adjunction.isLocalization_leftAdjoint'

end General
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra CategoryTheory.Functor
open OMA.S_mo_426660

/-- The same square will carry two different model structures. -/
def Square := Bool × Bool

noncomputable instance : CompleteLattice Square :=
  Fintype.toCompleteLattice (Bool × Bool)

lemma sqLe (a b : Square) : a ≤ b ↔ (a.1 ≤ b.1 ∧ a.2 ≤ b.2) := Iff.rfl

noncomputable section

def join (x : Square) := x.1 || x.2
def up (b : Bool) : Square := (b, b)
def rank (x : Square) : Fin 3 := if x.1 then 2 else if x.2 then 1 else 0
def back (i : Fin 3) : Square := (decide (i = 2), decide (i ≠ 0))

lemma gc1 : GaloisConnection join up := by
  intro x y
  rw [sqLe]
  rcases x with ⟨(_|_), (_|_)⟩ <;> cases y <;> decide

lemma gc2 : GaloisConnection rank back := by
  intro x y
  rw [sqLe]
  rcases x with ⟨(_|_), (_|_)⟩ <;> fin_cases y <;> decide

def γ : Square ⥤ Bool := gc1.monotone_l.functor
def δ : Square ⥤ Fin 3 := gc2.monotone_l.functor

def pick (x : Bool) : Square := (false, x)

def σ : Bool ⥤ Square := Monotone.functor (f := pick) (by
  intro x y
  rw [sqLe]
  cases x <;> cases y <;> decide)

def R := σ ⋙ δ

def cmp : γ ⋙ R ⟶ 𝟭 Square ⋙ δ where
  app x := homOfLE (by
    change rank ((false, join x) : Square) ≤ rank x
    rcases x with ⟨(_|_), (_|_)⟩ <;> decide)
  naturality := by intros; apply Subsingleton.elim

lemma loc1 : γ.IsLocalization (weak join) :=
  localization gc1 (by intro x; cases x <;> rfl)

lemma loc2 : δ.IsLocalization (weak rank) :=
  localization gc2 (by intro x; fin_cases x <;> rfl)

lemma no_comparison :
    ¬ HasPointSetLeftDerived (𝟭 Square) γ δ := by
  rintro ⟨G, a, L, e, hL⟩
  let k := L.liftOfIsRightKanExtension (e.hom ≫ whiskerRight a δ) R cmp
  let x : Square := (true, false)
  have i := (k.app true ≫ e.hom.app x).le
  have b : G.obj x ≤ x := (a.app x).le
  have one : (1 : Fin 3) ≤ rank (G.obj x) := i
  have two : rank (G.obj x) ≤ (1 : Fin 3) := by
    let y : Square := (false, true)
    exact (e.inv.app x ≫ e.hom.app y ≫ δ.map (a.app y)).le
  have bad : ∀ w : Square, w ≤ x → (1 : Fin 3) ≤ rank w → rank w ≤ 1 → False := by
    intro w
    rw [sqLe]
    rcases w with ⟨(_|_), (_|_)⟩ <;> decide
  exact bad _ b one two

end
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra CategoryTheory.Functor
open OMA.S_mo_426660
noncomputable section

variable {A : Type*} [Category* A] (K : Fin 3 ⥤ A)

private def lift (T : Bool ⥤ A) (φ : γ ⋙ T ⟶ (𝟭 Square ⋙ δ) ⋙ K) :
    T ⟶ R ⋙ K where
  app b := φ.app (σ.obj b)
  naturality := fun {_ _} f => φ.naturality (σ.map f)

private lemma facσ (T : Bool ⥤ A) (φ : γ ⋙ T ⟶ (𝟭 Square ⋙ δ) ⋙ K) (b : Bool) :
    (lift K T φ).app (γ.obj (σ.obj b)) ≫ (whiskerRight cmp K).app (σ.obj b) =
      φ.app (σ.obj b) := by
  have e : cmp.app (σ.obj b) = 𝟙 (δ.obj (σ.obj b)) := Subsingleton.elim _ _
  change φ.app (σ.obj b) ≫ K.map (cmp.app (σ.obj b)) = _
  erw [e, K.map_id, Category.comp_id]

private lemma factors (T : Bool ⥤ A) (φ : γ ⋙ T ⟶ (𝟭 Square ⋙ δ) ⋙ K) :
    whiskerLeft γ (lift K T φ) ≫ whiskerRight cmp K = φ := by
  let a : Square := (true, false)
  let b : Square := (false, true)
  let t : Square := (true, true)
  let j : b ⟶ t := homOfLE (by rw [sqLe]; decide)
  let i : a ⟶ t := homOfLE (by rw [sqLe]; decide)
  have ht : φ.app b ≫ K.map (cmp.app t) = φ.app t := by
    have e : γ.map j = 𝟙 true := Subsingleton.elim _ _
    have h := φ.naturality j
    change T.map (γ.map j) ≫ φ.app t = φ.app b ≫ K.map (cmp.app t) at h
    erw [e, T.map_id, Category.id_comp] at h
    exact h.symm
  have ha : φ.app t = φ.app a := by
    have e : γ.map i = 𝟙 true := Subsingleton.elim _ _
    have h := φ.naturality i
    change T.map (γ.map i) ≫ φ.app t = φ.app a ≫ K.map (𝟙 (2 : Fin 3)) at h
    erw [e, T.map_id, Category.id_comp, K.map_id, Category.comp_id] at h
    exact h
  ext x
  rcases x with ⟨(_|_), (_|_)⟩
  · exact facσ K T φ false
  · exact facσ K T φ true
  · exact ht.trans ha
  · exact ht

theorem absolute : (R ⋙ K).IsRightKanExtension (whiskerRight cmp K) := by
  refine ⟨⟨IsTerminal.ofUniqueHom
    (fun X => CostructuredArrow.homMk (lift K X.left X.hom) (factors K X.left X.hom)) ?_⟩⟩
  intro X f
  ext b
  have h := NatTrans.congr_app (CostructuredArrow.w f) (σ.obj b)
  change f.left.app b ≫ K.map (cmp.app (σ.obj b)) = X.hom.app (σ.obj b) at h
  have e : cmp.app (σ.obj b) = 𝟙 (δ.obj (σ.obj b)) := Subsingleton.elim _ _
  erw [e, K.map_id, Category.comp_id] at h
  exact h

end
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_426660
open CategoryTheory.MorphismProperty
open WithInitial (of star down incl false_of_to_star)

section Initial
variable {C : Type*} [Category* C]

def spread (W : MorphismProperty C) (b : Prop) : MorphismProperty (WithInitial C) :=
  fun {x y} f => match x,y,f with
    | of _, of _, g => W (down g)
    | of _, WithInitial.star, _ => False
    | WithInitial.star, of _, _ => b
    | WithInitial.star, WithInitial.star, _ => True

lemma spreadStable (W : MorphismProperty C) [W.IsStableUnderRetracts] (b : Prop) :
    (spread W b).IsStableUnderRetracts := by
  constructor
  rintro (a|_) (c|_) (x|_) (y|_) f g h hg
  all_goals first
    | exact False.elim (false_of_to_star h.i.left)
    | exact False.elim (false_of_to_star h.i.right)
    | exact False.elim (false_of_to_star h.r.left)
    | exact False.elim (false_of_to_star h.r.right)
    | exact False.elim (false_of_to_star f)
    | exact hg
    | skip
  have r : RetractArrow (down f) (down g) :=
    { i := Arrow.homMk (down h.i.left) (down h.i.right) (by exact h.i.w)
      r := Arrow.homMk (down h.r.left) (down h.r.right) (by exact h.r.w)
      retract := by
        ext
        · exact congrArg (fun k => down k.left) h.retract
        · exact congrArg (fun k => down k.right) h.retract }
  exact W.of_retract r hg

variable (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]

lemma spreadFactor : HasFactorization (spread L False) (spread R True) := by
  constructor
  rintro (a|_) (b|_) f
  · let e := factorizationData L R (down f)
    exact ⟨⟨of e.Z, incl.map e.i, incl.map e.p, e.fac, e.hi, e.hp⟩⟩
  · exact False.elim (false_of_to_star f)
  · exact ⟨⟨WithInitial.star, 𝟙 _, f, Category.id_comp _, trivial, trivial⟩⟩
  · exact ⟨⟨WithInitial.star, 𝟙 _, f, Category.id_comp _, trivial, trivial⟩⟩

lemma spreadSystem : IsWeakFactorizationSystem (spread L False) (spread R True) := by
  have : L.IsStableUnderRetracts := by rw [← llp_eq_of_wfs L R]; infer_instance
  have : R.IsStableUnderRetracts := by rw [← rlp_eq_of_wfs L R]; infer_instance
  have := spreadStable L False
  have := spreadStable R True
  have := spreadFactor L R
  apply IsWeakFactorizationSystem.mk'
  rintro (a|_) (b|_) x y i p hi hp
  · constructor
    intro f g sq
    cases x with
    | star => exact False.elim (false_of_to_star f)
    | of x =>
      cases y with
      | star => exact False.elim (false_of_to_star g)
      | of y =>
        have := hasLiftingProperty_of_wfs (W₁ := L) (W₂ := R) (down i) (down p) hi hp
        have h : CommSq (down f) (down i) (down p) (down g) := ⟨sq.w⟩
        exact ⟨⟨⟨incl.map h.lift, h.fac_left, h.fac_right⟩⟩⟩
  · exact False.elim (false_of_to_star i)
  · exact False.elim hi
  · infer_instance

end Initial
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_426660
open CategoryTheory.MorphismProperty
open WithInitial (of down incl false_of_to_star)

section Restrict
variable {C : Type*} [Category* C] [HasInitial C]
variable (L R : MorphismProperty C)

noncomputable def squash : WithInitial C ⥤ C := WithInitial.liftToInitial (𝟭 C) initialIsInitial

lemma backLeft {x : C} {z : WithInitial C} (i : of x ⟶ z) (hi : spread L False i) :
    L (squash.map i) := by
  cases z with
  | star => exact False.elim (false_of_to_star i)
  | of z => exact hi

lemma backRight {x y : C} {z : WithInitial C} (i : of x ⟶ z) (p : z ⟶ of y)
    (hp : spread R True p) : R (squash.map p) := by
  cases z with
  | star => exact False.elim (false_of_to_star i)
  | of z => exact hp

lemma restrictFunctorial
    (h : HasFunctorialFactorization (spread L False) (spread R True)) :
    HasFunctorialFactorization L R := by
  let t := functorialFactorizationData (spread L False) (spread R True)
  let J : Arrow C ⥤ Arrow (WithInitial C) := incl.mapArrow
  refine ⟨⟨{
    Z := J ⋙ t.Z ⋙ squash
    i := { app := fun f => squash.map (t.i.app (J.obj f))
           naturality := ?_ }
    p := { app := fun f => squash.map (t.p.app (J.obj f))
           naturality := ?_ }
    fac := ?_
    hi := fun f => backLeft L _ (t.hi (J.obj f))
    hp := fun f => backRight R (t.i.app (J.obj f)) _ (t.hp (J.obj f)) }⟩⟩
  · intro f g k
    have e := congrArg squash.map (t.i.naturality (J.map k))
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e
  · intro f g k
    have e := congrArg squash.map (t.p.naturality (J.map k))
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e
  · ext f
    have e := congrArg squash.map (NatTrans.congr_app t.fac (J.obj f))
    rw [NatTrans.comp_app, Functor.map_comp] at e
    exact e

end Restrict
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory Limits WithInitial
noncomputable section
variable {C : Type*} [Category* C] [HasInitial C]
  {J : Type*} [Category* J]

private abbrev collapseStar (C : Type*) [Category* C] [HasInitial C] : WithInitial C ⥤ C :=
  liftToInitial (𝟭 C) initialIsInitial

private lemma wi_faithful {X Y : WithInitial C} {f g : X ⟶ Y}
    (h : (collapseStar C).map f = (collapseStar C).map g) : f = g := by
  cases X with
  | star => exact Subsingleton.elim _ _
  | of x =>
    cases Y with
    | star => exact (false_of_to_star f).elim
    | of y => exact h

private lemma wi_exists {X Y : WithInitial C} (h : Y ≠ star)
    (f : (collapseStar C).obj X ⟶ (collapseStar C).obj Y) :
    ∃ g : X ⟶ Y, (collapseStar C).map g = f := by
  cases Y with
  | star => exact (h rfl).elim
  | of y =>
    cases X with
    | star => exact ⟨default, initial.hom_ext _ _⟩
    | of x => exact ⟨f, rfl⟩

private def wi_up {X Y : WithInitial C} (h : Y ≠ star)
    (f : (collapseStar C).obj X ⟶ (collapseStar C).obj Y) : X ⟶ Y :=
  (wi_exists h f).choose

private lemma wi_map_up {X Y : WithInitial C} (h : Y ≠ star)
    (f : (collapseStar C).obj X ⟶ (collapseStar C).obj Y) :
    (collapseStar C).map (wi_up h f) = f := (wi_exists h f).choose_spec

omit [HasInitial C] in
private lemma wi_star {X Y : WithInitial C} (f : X ⟶ Y) (h : Y = star) : X = star := by
  subst Y
  cases X with
  | star => rfl
  | of x => exact (false_of_to_star f).elim

omit [HasInitial C] in
private lemma wi_unique {X Y : WithInitial C} (hx : X = star) (f g : X ⟶ Y) : f = g := by
  subst X
  exact Subsingleton.elim _ _

/-- This works for diagrams of arbitrary size. If the new initial object
occurs in the diagram, it must itself be the limiting vertex. -/
lemma wi_limit (F : J ⥤ WithInitial C) [HasLimit (F ⋙ collapseStar C)] : HasLimit F := by
  by_cases h : ∀ j, F.obj j ≠ star
  · let T := F ⋙ collapseStar C
    have hp : of (limit T) ≠ star := by simp
    let t : Cone F :=
      { pt := of (limit T)
        π := {
          app := fun j => wi_up (X := of (limit T)) (h j) (limit.π T j)
          naturality := by
            intro i j f
            change 𝟙 _ ≫ _ = wi_up _ _ ≫ _
            rw [Category.id_comp]
            apply wi_faithful
            erw [Functor.map_comp, wi_map_up, wi_map_up]
            exact (limit.w T f).symm } }
    refine HasLimit.mk ⟨t, IsLimit.mk
      (fun s => wi_up hp (limit.lift T ((collapseStar C).mapCone s))) ?_ ?_⟩
    · intro s j
      apply wi_faithful
      dsimp only [t]
      erw [Functor.map_comp, wi_map_up, wi_map_up]
      exact limit.lift_π ((collapseStar C).mapCone s) j
    · intro s m w
      apply wi_faithful
      erw [wi_map_up]
      apply limit.hom_ext (F := T)
      intro j
      erw [limit.lift_π]
      have he := congrArg (collapseStar C).map (w j)
      dsimp only [t] at he
      erw [Functor.map_comp, wi_map_up] at he
      exact he
  · push Not at h
    obtain ⟨j,hj⟩ := h
    let t : Cone F := ⟨star, {
      app := fun i => starInitial.to (F.obj i)
      naturality := fun _ _ _ => wi_unique (X := star) rfl _ _ }⟩
    have he (s : Cone F) : s.pt = star := wi_star (s.π.app j) hj
    exact HasLimit.mk ⟨t, IsLimit.mk (fun s => eqToHom (he s))
      (fun s _ => wi_unique (he s) _ _) (fun s _ _ => wi_unique (he s) _ _)⟩

/-- For colimits, the new initial object serves only when no old object
occurs. Otherwise the target of every cocone is an old object. -/
lemma wi_colimit (F : J ⥤ WithInitial C) [HasColimit (F ⋙ collapseStar C)] : HasColimit F := by
  by_cases h : ∀ j, F.obj j = star
  · let t : Cocone F := ⟨star, {
      app := fun j => eqToHom (h j)
      naturality := fun i _ _ => wi_unique (h i) _ _ }⟩
    exact HasColimit.mk ⟨t, IsColimit.mk (fun s => starInitial.to s.pt)
      (fun _ j => wi_unique (h j) _ _) (fun _ _ _ => wi_unique (X := star) rfl _ _)⟩
  · push Not at h
    obtain ⟨k,hk⟩ := h
    let T := F ⋙ collapseStar C
    have hp : of (colimit T) ≠ star := by simp
    have he (s : Cocone F) : s.pt ≠ star := fun e => hk (wi_star (s.ι.app k) e)
    let t : Cocone F :=
      { pt := of (colimit T)
        ι := {
          app := fun j => wi_up (X := F.obj j) hp (colimit.ι T j)
          naturality := by
            intro i j f
            change _ ≫ wi_up _ _ = _ ≫ 𝟙 _
            rw [Category.comp_id]
            apply wi_faithful
            erw [Functor.map_comp, wi_map_up, wi_map_up]
            exact colimit.w T f } }
    refine HasColimit.mk ⟨t, IsColimit.mk
      (fun s => wi_up (X := of (colimit T)) (he s)
        (colimit.desc T ((collapseStar C).mapCocone s))) ?_ ?_⟩
    · intro s j
      apply wi_faithful
      dsimp only [t]
      erw [Functor.map_comp, wi_map_up, wi_map_up]
      exact colimit.ι_desc ((collapseStar C).mapCocone s) j
    · intro s m w
      apply wi_faithful
      erw [wi_map_up]
      apply colimit.hom_ext (F := T)
      intro j
      erw [colimit.ι_desc]
      have hw := congrArg (collapseStar C).map (w j)
      dsimp only [t] at hw
      erw [Functor.map_comp, wi_map_up] at hw
      exact hw

lemma wiLimits (C : Type*) [Category* C] [HasFiniteLimits C] [HasFiniteColimits C] :
    HasFiniteLimits (WithInitial C) ∧ HasFiniteColimits (WithInitial C) :=
  ⟨⟨fun _ _ _ => ⟨fun F => wi_limit F⟩⟩, ⟨fun _ _ _ => ⟨fun F => wi_colimit F⟩⟩⟩

end
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_426660

section
variable {C : Type*} [c : Category* C]

private lemma choose_indiscrete [HasFiniteLimits C] [HasFiniteColimits C]
    (A B : MorphismProperty C) [MorphismProperty.IsWeakFactorizationSystem A B]
    (h : ¬ MorphismProperty.HasFunctorialFactorization A B) :
    ∃ m' : ModelCategory C, ¬ @Functorial C c m' ∧
      @weakEquivalences C c m'.categoryWithWeakEquivalences = ⊤ ∧
      @cofibrations C c m'.categoryWithCofibrations = A ∧
      @fibrations C c m'.categoryWithFibrations = B := by
  let : CategoryWithCofibrations C := ⟨A⟩
  let : CategoryWithFibrations C := ⟨B⟩
  let : CategoryWithWeakEquivalences C := ⟨⊤⟩
  have ht : weakEquivalences C = ⊤ := rfl
  have ha : trivialCofibrations C = A := by rw [trivialCofibrations, ht, inf_top_eq]; rfl
  have hb : trivialFibrations C = B := by rw [trivialFibrations, ht, inf_top_eq]; rfl
  let : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    { comp_mem := fun _ _ _ _ => trivial
      of_precomp := fun _ _ _ _ => trivial
      of_postcomp := fun _ _ _ _ => trivial }
  let : MorphismProperty.IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    rw [ha]; exact inferInstanceAs (MorphismProperty.IsWeakFactorizationSystem A B)
  let : MorphismProperty.IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    rw [hb]; exact inferInstanceAs (MorphismProperty.IsWeakFactorizationSystem A B)
  refine ⟨ModelCategory.mk' C, fun hf => h ?_, rfl, rfl, rfl⟩
  rw [← ha]
  exact hf.1

private lemma indiscrete [m : ModelCategory C] (h : ¬ Functorial C) :
    ∃ m' : ModelCategory C, ¬ @Functorial C c m' ∧
      @weakEquivalences C c m'.categoryWithWeakEquivalences = ⊤ := by
  have useW (A B : MorphismProperty C) [MorphismProperty.IsWeakFactorizationSystem A B]
      (hh : ¬ MorphismProperty.HasFunctorialFactorization A B) :
      ∃ m' : ModelCategory C, ¬ @Functorial C c m' ∧
        @weakEquivalences C c m'.categoryWithWeakEquivalences = ⊤ := by
    obtain ⟨m', hm, hw, _⟩ := choose_indiscrete A B hh
    exact ⟨m', hm, hw⟩
  by_cases ht : MorphismProperty.HasFunctorialFactorization (trivialCofibrations C) (fibrations C)
  · exact useW (cofibrations C) (trivialFibrations C) (fun hb => h ⟨ht, hb⟩)
  · exact useW _ _ ht

end
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_426660
section
variable {C E B : Type*} [Category* C] [Category* E] [Category* B] [HasInitial C]
  (γ : C ⥤ B) [γ.IsLocalization (⊤ : MorphismProperty C)]

/-- Such a localization inverts every initial arrow. Hence a cone over
the localized variable is already determined by its component at the initial object. -/
private lemma initial_ext (K : B ⥤ E) {T : C ⥤ E} (a b : γ ⋙ K ⟶ T)
    (h : a.app (⊥_ C) = b.app (⊥_ C)) : a = b := by
  ext X
  have : IsIso (γ.map (initial.to X)) := Localization.inverts γ ⊤ _ trivial
  apply (cancel_epi (K.map (γ.map (initial.to X)))).mp
  change (γ ⋙ K).map (initial.to X) ≫ a.app X = (γ ⋙ K).map (initial.to X) ≫ b.app X
  rw [a.naturality, b.naturality, h]

private lemma initial_extension (T : C ⥤ E)
    (a : γ ⋙ (Functor.const B).obj (T.obj (⊥_ C)) ⟶ T)
    (ha : a.app (⊥_ C) = 𝟙 (T.obj (⊥_ C))) :
    ((Functor.const B).obj (T.obj (⊥_ C))).IsRightKanExtension a := by
  let L := (Functor.const B).obj (T.obj (⊥_ C))
  let ff := Localization.fullyFaithfulWhiskeringLeft γ ⊤ E
  have unique_lift (K : B ⥤ E) (b : γ ⋙ K ⟶ T) :
      ∃! k : K ⟶ L, Functor.whiskerLeft γ k ≫ a = b := by
    have h (X : C) : IsIso ((γ ⋙ K).map (initial.to X)) := by
      have : IsIso (γ.map (initial.to X)) := Localization.inverts γ ⊤ _ trivial
      exact inferInstanceAs (IsIso (K.map (γ.map (initial.to X))))
    let d : γ ⋙ K ⟶ γ ⋙ L :=
      { app := fun X => inv ((γ ⋙ K).map (initial.to X)) ≫ b.app (⊥_ C)
        naturality := by
          intro X Y f
          change (γ ⋙ K).map f ≫ _ = _ ≫ 𝟙 _
          rw [Category.comp_id]
          apply (cancel_epi ((γ ⋙ K).map (initial.to X))).mp
          rw [← Category.assoc, ← Functor.map_comp, initial.hom_ext (initial.to X ≫ f)
            (initial.to Y), IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc] }
    let k := ff.preimage (X := K) (Y := L) d
    have hk : Functor.whiskerLeft γ k = d := ff.map_preimage (X := K) (Y := L) d
    have hk0 : Functor.whiskerLeft γ k ≫ a = b := by
      rw [hk]
      apply initial_ext γ K
      erw [NatTrans.comp_app, ha, Category.comp_id]
      change inv ((γ ⋙ K).map (initial.to (⊥_ C))) ≫ _ = _
      simp [initial.hom_ext (initial.to (⊥_ C)) (𝟙 _)]
    refine ⟨k, hk0, fun j hj => ?_⟩
    apply ff.map_injective
    change Functor.whiskerLeft γ j = Functor.whiskerLeft γ k
    apply initial_ext γ K
    have hh := NatTrans.congr_app (hj.trans hk0.symm) (⊥_ C)
    erw [NatTrans.comp_app, NatTrans.comp_app, ha, Category.comp_id, Category.comp_id] at hh
    exact hh
  refine ⟨⟨IsTerminal.ofUniqueHom (fun y =>
    CostructuredArrow.homMk (unique_lift y.left y.hom).choose
      (unique_lift y.left y.hom).choose_spec.1) ?_⟩⟩
  intro y m
  apply CostructuredArrow.hom_ext
  exact (unique_lift y.left y.hom).choose_spec.2 _ (CostructuredArrow.w m)

include γ in
private theorem initial_pointset {D : Type*} [Category* D] (F : C ⥤ D) (δ : D ⥤ E) :
    HasPointSetLeftDerived F γ δ := by
  let G := (Functor.const C).obj (F.obj (⊥_ C))
  let a : G ⟶ F :=
    { app := fun X => F.map (initial.to X)
      naturality := by
        intro X Y f
        change 𝟙 _ ≫ _ = _ ≫ _
        rw [Category.id_comp, ← F.map_comp, initial.hom_ext (initial.to X ≫ f) (initial.to Y)] }
  let L := (Functor.const B).obj ((F ⋙ δ).obj (⊥_ C))
  let e : γ ⋙ L ≅ G ⋙ δ := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    simp [G, L])
  refine ⟨G, a, L, e, initial_extension γ (F ⋙ δ) _ ?_⟩
  simp [e, a, L, G, initial.hom_ext (initial.to (⊥_ C)) (𝟙 _)]

end

theorem noUniversalSource : NoUniversalSource := by
  intro C c m h
  obtain ⟨m', h', he⟩ := indiscrete (m := m) h
  refine ⟨m', h', ?_⟩
  intro D HC HD _ _ _ F γ δ hγ
  rw [he] at hγ
  exact initial_pointset γ F δ

end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_426660
open CategoryTheory.MorphismProperty

/-- Adjoining a strict initial object puts every arrow from it in the
right class. On the original objects a functorial factorization would
restrict to one for the original weak factorization system. -/
lemma cofrepl : CofReplWithoutFactorization := by
  intro C c m h
  obtain ⟨hl, hc⟩ := wiLimits C
  have useW (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
      (hn : ¬ HasFunctorialFactorization L R) :
      ∃ _ : ModelCategory (WithInitial C), ¬ Functorial (WithInitial C) ∧
        HasCofRepl (WithInitial C) := by
    have := spreadSystem L R
    obtain ⟨m', no, all, left, right⟩ :=
      choose_indiscrete (spread L False) (spread R True) (fun h' => hn (restrictFunctorial L R h'))
    let o : WithInitial C := WithInitial.star
    let ho : IsInitial o := WithInitial.starInitial
    let Q := (Functor.const (WithInitial C)).obj o
    let q : Q ⟶ 𝟭 (WithInitial C) :=
      { app := fun x => ho.to x
        naturality := fun {_ _} _ => ho.hom_ext _ _ }
    refine ⟨m', no, o, ho, Q, q, ?_⟩
    intro X
    rw [trivialFibrations, all, inf_top_eq, left, right]
    constructor
    · trivial
    · cases X <;> trivial
  by_cases ht : HasFunctorialFactorization (trivialCofibrations C) (fibrations C)
  · exact useW (cofibrations C) (trivialFibrations C) (fun hb => h ⟨ht, hb⟩)
  · exact useW _ _ ht

end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.MorphismProperty

section Groups
variable {A : Type} [CommRing A]

private abbrev Gr (A : Type) [CommRing A] := FGModuleCat.{0} A

private def onto (A : Type) [CommRing A] : MorphismProperty (Gr A) := fun {_ _} f => Function.Surjective f

private lemma addFree (X : Gr A) (n : ℕ) :
    (onto A).llp (FGModuleCat.ofHom (LinearMap.inl A X (Fin n → A))) := by
  intro Y Z p hp
  constructor
  intro f g sq
  let u := g.hom.hom.comp (LinearMap.inr A X (Fin n → A))
  obtain ⟨v, hv⟩ := Module.projective_lifting_property p.hom.hom u hp
  let b := FGModuleCat.ofHom (f.hom.hom.coprod v)
  refine ⟨⟨⟨b, ?_, ?_⟩⟩⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom.hom x + v 0 = f.hom.hom x
    rw [map_zero, add_zero]
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change p.hom.hom (f.hom.hom x + v y) = g.hom.hom (x,y)
    have h : p.hom.hom (f.hom.hom x) = g.hom.hom (x,0) :=
      ConcreteCategory.congr_hom sq.w x
    have h' : p.hom.hom (v y) = g.hom.hom (0,y) := LinearMap.congr_fun hv y
    rw [map_add, h, h', ← map_add]
    simp

private lemma fgFactor (A : Type) [CommRing A] : HasFactorization (onto A).llp (onto A) := by
  constructor
  intro X Y f
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin' A Y
  let i := FGModuleCat.ofHom (LinearMap.inl A X (Fin n → A))
  let p := FGModuleCat.ofHom (f.hom.hom.coprod e)
  refine ⟨⟨FGModuleCat.of A (X × (Fin n → A)), i, p, ?_, addFree X n, ?_⟩⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom.hom x + e 0 = f.hom.hom x
    rw [map_zero, add_zero]
  · intro y
    obtain ⟨z, hz⟩ := he y
    refine ⟨(0,z), ?_⟩
    change f.hom.hom 0 + e z = y
    rw [map_zero, zero_add, hz]

private lemma fgWFS (A : Type) [CommRing A] : IsWeakFactorizationSystem (onto A).llp (onto A) where
  llp := rfl
  hasFactorization := fgFactor A
  rlp := by
    have := fgFactor A
    apply le_antisymm
    · intro X Y f hf
      let a := factorizationData (onto A).llp (onto A) f
      have := hf a.i a.hi
      have s : CommSq (𝟙 X) a.i f a.p := ⟨by rw [Category.id_comp, a.fac]⟩
      intro y
      obtain ⟨x, hx⟩ := a.hp y
      exact ⟨s.lift x, (ConcreteCategory.congr_hom s.fac_right x).trans hx⟩
    · intro X Y f hf A B i hi
      exact hi f hf

private lemma fg_sep {X Y : Gr A} (i : X ⟶ Y) (hX : Subsingleton X)
    (hi : (onto A).llp i) (x y : Y) (h : ∀ a : Y →ₗ[A] A, a x = a y) : x = y := by
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin' A Y
  let p := FGModuleCat.ofHom e
  have := hi p he
  have s : CommSq 0 i p (𝟙 Y) := by
    constructor
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rw [Subsingleton.elim a 0, map_zero, map_zero]
  have eq : s.lift.hom.hom x = s.lift.hom.hom y := by
    funext j
    exact h ((LinearMap.proj j).comp s.lift.hom.hom)
  exact (ConcreteCategory.congr_hom s.fac_right x).symm.trans
    ((congrArg e eq).trans (ConcreteCategory.congr_hom s.fac_right y))

lemma fg_data : ∃ (L R : MorphismProperty (FGModuleCat.{0} ℤ)),
    MorphismProperty.IsWeakFactorizationSystem L R ∧
    (∀ {X Y : FGModuleCat.{0} ℤ} (f : X ⟶ Y), R f → Function.Surjective f) ∧
    (∀ {X Y : FGModuleCat.{0} ℤ} (i : X ⟶ Y), Subsingleton X → L i →
      ∀ x y : Y, (∀ a : Y →ₗ[ℤ] ℤ, a x = a y) → x = y) :=
  ⟨(onto ℤ).llp, onto ℤ, fgWFS ℤ, fun _ h => h, fg_sep⟩
end Groups
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory
noncomputable section

private abbrev Ab := FGModuleCat.{0} ℤ
private abbrev Zobj := FGModuleCat.of ℤ ℤ
private abbrev ZeroSrc := FGModuleCat.of ℤ (Fin 0 → ℤ)

-- For the related obstruction using rational representations, see
-- R. van Dobben de Bruyn, https://mathoverflow.net/questions/356635 .
-- We use stationary ascending chains of submodules of the integer dual.

/-- All maps out of the zero group, viewed as a diagram of arrows. -/
private def fromZero : Ab ⥤ Arrow Ab where
  obj X := Arrow.mk (0 : ZeroSrc ⟶ X)
  map {X Y} g := Arrow.homMk (𝟙 ZeroSrc) g (by simp)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

private def step : ℕ → ℕ
  | 0 => 2
  | n+1 => step n * step n

private lemma step_ge (n : ℕ) : 2 ≤ step n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [step]; nlinarith

private def multZ (n : ℕ) : Zobj ⟶ Zobj :=
  FGModuleCat.ofHom (LinearMap.mul ℤ ℤ (step n : ℤ))

private lemma multZ_succ (n : ℕ) : multZ (n+1) = multZ n ≫ multZ n := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (step (n+1) : ℤ) * x = (step n : ℤ) * (step n * x)
  rw [step, Nat.cast_mul, mul_assoc]

/-- Any two successive powers can be distinguished on a suitable finite
cyclic group. Modulo k²−1 the square acts as the identity, but k does not. -/
private lemma finite_test (n : ℕ) :
    ∃ (Y : Ab) (q : Zobj ⟶ Y), multZ (n+1) ≫ q = q ∧ multZ n ≫ q ≠ q := by
  let k := step n
  let m := k*k-1
  have hk : 2 ≤ k := step_ge n
  have hkm : k < m := by
    unfold m
    have : k+2 ≤ k*k := by nlinarith
    omega
  let : NeZero m := ⟨by omega⟩
  let q : Zobj ⟶ FGModuleCat.of ℤ (ZMod m) :=
    FGModuleCat.ofHom (Int.castAddHom (ZMod m)).toIntLinearMap
  refine ⟨_, q, ?_, ?_⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((step (n+1) : ℤ) * x : ℤ) : ZMod m) = (x : ZMod m)
    have hh : step (n+1) = m+1 := by
      rw [step]
      change k*k = _
      unfold m
      have : 1 ≤ k*k := by nlinarith
      omega
    rw [hh]
    push_cast
    rw [ZMod.natCast_self, zero_add, one_mul]
  · intro h
    have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
    change (((k : ℤ)*1 : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) at h1
    have hk1 : (k : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h1
    have hv := congrArg ZMod.val hk1
    rw [ZMod.val_natCast_of_lt hkm, ZMod.val_natCast_of_lt (by omega : 1 < m)] at hv
    omega

private def fixedForms (V : Ab) (s : V ⟶ V) : Submodule ℤ (V →ₗ[ℤ] ℤ) where
  carrier := {a | ∀ x : V, a (s x) = a x}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb x
    exact congrArg₂ (· + ·) (ha x) (hb x)
  smul_mem' := by
    intro r a ha x
    exact congrArg (r • ·) (ha x)

/-- A natural surjection from finitely generated groups with separating
integer duals cannot exist. No additivity of the proposed functor is used. -/
private theorem no_fg_cover (Q : Ab ⥤ Ab) (p : Q ⟶ 𝟭 Ab)
    (hs : Function.Surjective (p.app Zobj))
    (he : ∀ Y : Ab, ∀ x y : Q.obj Y, (∀ a : Q.obj Y →ₗ[ℤ] ℤ, a x = a y) → x = y) :
    False := by
  let V := Q.obj Zobj
  let H := fun n => fixedForms V (Q.map (multZ n))
  have hm : Monotone H := by
    apply monotone_nat_of_le_succ
    intro n a ha x
    rw [multZ_succ, Q.map_comp]
    exact (ha (Q.map (multZ n) x)).trans (ha x)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ (V →ₗ[ℤ] ℤ)) ⟨H, hm⟩
  have hstab : H n = H (n+1) := hn _ n.le_succ
  obtain ⟨Y, q, h₂, h₁⟩ := finite_test n
  have hQ : Q.map (multZ n) ≫ Q.map q = Q.map q := by
    apply ConcreteCategory.hom_ext
    intro x
    apply he Y
    intro a
    let b := a.comp (Q.map q).hom.hom
    have hb : b ∈ H (n+1) := by
      intro y
      have e : Q.map (multZ (n+1)) ≫ Q.map q = Q.map q := by rw [← Q.map_comp, h₂]
      exact congrArg a (ConcreteCategory.congr_hom e y)
    rw [← hstab] at hb
    exact hb x
  apply h₁
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y,rfl⟩ := hs x
  have e : p.app Zobj ≫ (multZ n ≫ q) = p.app Zobj ≫ q := by
    rw [← Category.assoc]
    have h (X : Ab) (f : Zobj ⟶ X) : Q.map f ≫ p.app X = p.app Zobj ≫ f := p.naturality f
    rw [← h, Category.assoc, ← h, ← Category.assoc, hQ, h]
  exact ConcreteCategory.congr_hom e y

theorem nonfunctorial_fg (L R : MorphismProperty (FGModuleCat.{0} ℤ))
    (hs : ∀ {X Y : FGModuleCat.{0} ℤ} (f : X ⟶ Y), R f → Function.Surjective f)
    (he : ∀ {X Y : FGModuleCat.{0} ℤ} (i : X ⟶ Y), Subsingleton X → L i → ∀ x y : Y,
      (∀ a : Y →ₗ[ℤ] ℤ, a x = a y) → x = y) :
    ¬ MorphismProperty.HasFunctorialFactorization L R := by
  rintro ⟨⟨d⟩⟩
  let Q := fromZero ⋙ d.Z
  let p : Q ⟶ 𝟭 Ab :=
    { app := fun X => d.p.app (fromZero.obj X)
      naturality := fun _ _ f => d.p.naturality (fromZero.map f) }
  apply no_fg_cover Q p
  · exact hs _ (d.hp _)
  · intro Y
    exact he _ (inferInstanceAs (Subsingleton (Fin 0 → ℤ))) (d.hi (fromZero.obj Y))

end
end OMA.P_mo_426660

namespace OMA.P_mo_426660
open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_426660

theorem witnesses : FirstWitness ∧ SecondWitness := by
  obtain ⟨L, R, hw, hs, he⟩ := fg_data
  obtain ⟨m, hn, _⟩ := choose_indiscrete L R (nonfunctorial_fg L R hs he)
  obtain ⟨m', h', ok⟩ := noUniversalSource (FGModuleCat.{0} ℤ) m hn
  exact ⟨⟨m', h', ok⟩, cofrepl (FGModuleCat.{0} ℤ) h'⟩

end OMA.P_mo_426660

open CategoryTheory HomotopicalAlgebra OMA.P_mo_426660

theorem OMA.solution : type_of% @OMA.S_mo_426660.main := by
  refine ⟨noUniversalSource, cofrepl, witnesses.1, witnesses.{0,0,0,0,0,0}.2,
    Square, Square, Bool, Fin 3, inferInstance, inferInstance,
    inferInstance, inferInstance, model gc1, model gc2, 𝟭 Square, γ, δ,
    ⟨fac gc1, factrivial join up⟩, ⟨fac gc2, factrivial rank back⟩, loc1, loc2,
    ⟨R, cmp, ?_, fun _ _ K => absolute K⟩, no_comparison⟩
  exact absolute (𝟭 (Fin 3))
