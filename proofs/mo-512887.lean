import OMAStatements.S_mo_512887

-- Problem: MathOverflow 512887, the second question about the lamplighter group.
-- Credit: @RiverMint78
-- The negative answer is witnessed by a transitive action with six ends.

noncomputable section

namespace Mo512887Tails

abbrev Bits := ZMod 2 × ZMod 2
abbrev V := Bits × ℤ

def graph : SimpleGraph V where
  Adj u v := (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) ∨
    (u.2 = v.2 ∧ ((u.2 < 0 ∧ u.1.2 = v.1.2 ∧ u.1.1 ≠ v.1.1) ∨
      (u.2 = 0 ∧ u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2)))
  symm := by
    constructor
    intro u v h
    rcases h with ⟨hb, hm⟩ | ⟨hm, ⟨hn, hb, ha⟩ | ⟨hz, ha, hb⟩⟩
    · exact Or.inl ⟨hb.symm, hm.elim Or.inr Or.inl⟩
    · exact Or.inr ⟨hm.symm, Or.inl ⟨by omega, hb.symm, Ne.symm ha⟩⟩
    · exact Or.inr ⟨hm.symm, Or.inr ⟨by omega, ha.symm, Ne.symm hb⟩⟩
  loopless := by
    constructor
    intro u h
    rcases h with ⟨_, hn | hn⟩ | ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
    · omega
    · omega
    · exact h rfl
    · exact h rfl

def outside (n : ℕ) : Set V := {x | x.2 < -(n : ℤ) ∨ (n : ℤ) < x.2}

abbrev Tail (n : ℕ) := {x : V // x ∈ outside n}

abbrev Labels := ZMod 2 ⊕ Bits

def tailLabel {n : ℕ} (x : Tail n) : Labels :=
  if x.val.2 < -(n : ℤ) then .inl x.val.1.2 else .inr x.val.1

private theorem adj_preserves_tailLabel {n : ℕ} {u v : Tail n}
    (h : (graph.induce (outside n)).Adj u v) : tailLabel u = tailLabel v := by
  have hu : u.val.2 < -(n : ℤ) ∨ (n : ℤ) < u.val.2 := u.property
  have hv : v.val.2 < -(n : ℤ) ∨ (n : ℤ) < v.val.2 := v.property
  change graph.Adj u.val v.val at h
  rcases h with ⟨hb, hm | hm⟩ | ⟨hm, ⟨hn, hb, ha⟩ | ⟨hz, ha, hb⟩⟩
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · simp [tailLabel, hu, hv, hb]
    · omega
    · omega
    · simpa [tailLabel, show ¬ u.val.2 < -(n : ℤ) by omega,
        show ¬ v.val.2 < -(n : ℤ) by omega] using hb
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · simp [tailLabel, hu, hv, hb]
    · omega
    · omega
    · simpa [tailLabel, show ¬ u.val.2 < -(n : ℤ) by omega,
        show ¬ v.val.2 < -(n : ℤ) by omega] using hb
  · have hul : u.val.2 < -(n : ℤ) := by omega
    have hvl : v.val.2 < -(n : ℤ) := by omega
    simp [tailLabel, hul, hvl, hb]
  · omega

private theorem vertical {s : Set V} (p : Bits) {a b : ℤ} (hab : a ≤ b)
    (hm : ∀ m, a ≤ m → m ≤ b → (p, m) ∈ s) :
    (graph.induce s).Reachable ⟨(p,a), hm a le_rfl hab⟩ ⟨(p,b), hm b hab le_rfl⟩ := by
  have hstep : ∀ (k : ℕ) (hk : a + (k : ℤ) ≤ b),
      (graph.induce s).Reachable ⟨(p,a), hm a le_rfl hab⟩
        ⟨(p,a + (k : ℤ)), hm _ (by omega) hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      change graph.Adj (p,a + (k : ℤ)) (p,a + ((k+1 : ℕ) : ℤ))
      exact Or.inl ⟨rfl, Or.inl (by omega)⟩
  have he : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [he] using hstep (b-a).toNat (by omega)

private def leftBase (n : ℕ) (p : Bits) : Tail n :=
  ⟨(p,-(n : ℤ)-1), Or.inl (by omega)⟩

private def rightBase (n : ℕ) (p : Bits) : Tail n :=
  ⟨(p,(n : ℤ)+1), Or.inr (by omega)⟩

private theorem reaches_leftBase {n : ℕ} (u : Tail n) (hu : u.val.2 < -(n : ℤ)) :
    (graph.induce (outside n)).Reachable u (leftBase n u.val.1) := by
  obtain ⟨⟨p,m⟩, hm⟩ := u
  change m < -(n : ℤ) at hu
  exact vertical p (show m ≤ -(n : ℤ)-1 by omega) (fun k _ hk => Or.inl (by omega))

private theorem reaches_rightBase {n : ℕ} (u : Tail n) (hu : (n : ℤ) < u.val.2) :
    (graph.induce (outside n)).Reachable (rightBase n u.val.1) u := by
  obtain ⟨⟨p,m⟩, hm⟩ := u
  change (n : ℤ) < m at hu
  exact vertical p (show (n : ℤ)+1 ≤ m by omega) (fun k hk _ => Or.inr (by omega))

private theorem leftBase_reachable (n : ℕ) {p q : Bits} (h : p.2 = q.2) :
    (graph.induce (outside n)).Reachable (leftBase n p) (leftBase n q) := by
  by_cases hpq : p.1 = q.1
  · have heq : p = q := Prod.ext hpq h
    subst q
    exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    change graph.Adj (p,-(n : ℤ)-1) (q,-(n : ℤ)-1)
    exact Or.inr ⟨rfl, Or.inl ⟨by omega, h, hpq⟩⟩

/-- Slab removal leaves two connected components on the left and four on the right. -/
theorem reachable_iff_tailLabel_eq {n : ℕ} (u v : Tail n) :
    (graph.induce (outside n)).Reachable u v ↔ tailLabel u = tailLabel v := by
  constructor
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (adj_preserves_tailLabel h)
  · intro h
    have hu : u.val.2 < -(n : ℤ) ∨ (n : ℤ) < u.val.2 := u.property
    have hv : v.val.2 < -(n : ℤ) ∨ (n : ℤ) < v.val.2 := v.property
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · have hb : u.val.1.2 = v.val.1.2 := by simpa [tailLabel, hu, hv] using h
      exact (reaches_leftBase u hu).trans ((leftBase_reachable n hb).trans
        (reaches_leftBase v hv).symm)
    · simp [tailLabel, hu, show ¬ v.val.2 < -(n : ℤ) by omega] at h
    · simp [tailLabel, hv, show ¬ u.val.2 < -(n : ℤ) by omega] at h
    · have hb : u.val.1 = v.val.1 := by
        simpa [tailLabel, show ¬ u.val.2 < -(n : ℤ) by omega,
          show ¬ v.val.2 < -(n : ℤ) by omega] using h
      exact (reaches_rightBase u hu).symm.trans ((hb ▸ reaches_rightBase v hv))

/-- Each of the six labels occurs after any finite slab is removed. -/
theorem tailLabel_surjective (n : ℕ) : Function.Surjective (@tailLabel n) := by
  intro l
  cases l with
  | inl b =>
    exact ⟨leftBase n (0,b), by simp [tailLabel, leftBase, show -(n : ℤ)-1 < -(n : ℤ) by omega]⟩
  | inr p =>
    exact ⟨rightBase n p, by simp [tailLabel, rightBase, show ¬(n : ℤ)+1 < -(n : ℤ) by omega]⟩


end Mo512887Tails

namespace Mo512887Tails

/-- The change in the two lamp bits at a given position. -/
def moveWeight (m : ℤ) : Bits :=
  if m < 0 then (1, 0) else if m = 0 then (0, 1) else (0, 0)

private theorem bit_eq_add_one_iff (a b : ZMod 2) : b = a + 1 ↔ a ≠ b := by
  fin_cases a <;> fin_cases b
  · change ((0 : ZMod 2) = 0 + 1 ↔ (0 : ZMod 2) ≠ 0)
    decide
  · change ((1 : ZMod 2) = 0 + 1 ↔ (0 : ZMod 2) ≠ 1)
    decide
  · change ((0 : ZMod 2) = 1 + 1 ↔ (1 : ZMod 2) ≠ 0)
    decide
  · change ((1 : ZMod 2) = 1 + 1 ↔ (1 : ZMod 2) ≠ 1)
    decide

private theorem toggle_adj_iff (x y : V) :
    (x ≠ y ∧ y = (x.1 + moveWeight x.2, x.2)) ↔
      (x.2 = y.2 ∧ ((x.2 < 0 ∧ x.1.2 = y.1.2 ∧ x.1.1 ≠ y.1.1) ∨
        (x.2 = 0 ∧ x.1.1 = y.1.1 ∧ x.1.2 ≠ y.1.2))) := by
  obtain ⟨⟨a,b⟩,m⟩ := x
  obtain ⟨⟨c,d⟩,n⟩ := y
  change ((((a,b),m) : V) ≠ ((c,d),n) ∧ ((c,d),n) = ((a,b) + moveWeight m,m)) ↔
    (m = n ∧ ((m < 0 ∧ b = d ∧ a ≠ c) ∨ (m = 0 ∧ a = c ∧ b ≠ d)))
  by_cases hm : m < 0
  · have hz : m ≠ 0 := ne_of_lt hm
    have he : (((c,d),n) : V) = ((a,b) + (1,0),m) ↔ (a ≠ c ∧ d = b) ∧ n = m := by
      change (((c,d),n) : V) = ((a+1,b+0),m) ↔ (a ≠ c ∧ d = b) ∧ n = m
      simp only [add_zero, Prod.mk.injEq, bit_eq_add_one_iff]
    rw [moveWeight, if_pos hm, he]
    simp only [hm, hz, true_and, false_and, or_false, ne_eq, Prod.mk.injEq]
    exact ⟨fun ⟨_, ⟨⟨h0,h1⟩,hn⟩⟩ => ⟨hn.symm,h1.symm,h0⟩,
      fun ⟨hn,h1,h0⟩ => ⟨fun h => h0 h.1.1, ⟨⟨h0,h1.symm⟩,hn.symm⟩⟩⟩
  · by_cases hz : m = 0
    · have he : (((c,d),n) : V) = ((a,b) + (0,1),m) ↔ (c = a ∧ b ≠ d) ∧ n = m := by
        change (((c,d),n) : V) = ((a+0,b+1),m) ↔ (c = a ∧ b ≠ d) ∧ n = m
        simp only [add_zero, Prod.mk.injEq, bit_eq_add_one_iff]
      rw [moveWeight, if_neg hm, if_pos hz, he]
      have hm' : (m < 0) = False := eq_false hm
      have hz' : (m = 0) = True := eq_true hz
      rw [hm', hz']
      simp only [false_and, true_and, false_or, ne_eq, Prod.mk.injEq]
      exact ⟨fun ⟨_, ⟨⟨h0,h1⟩,hn⟩⟩ => ⟨hn.symm,h0.symm,h1⟩,
        fun ⟨hn,h0,h1⟩ => ⟨fun h => h1 h.1.2, ⟨⟨h0.symm,h1⟩,hn.symm⟩⟩⟩
    · simp [moveWeight, hm, hz, eq_comm]
/-- The induced undirected simple graph of the two lamplighter moves is exactly
`graph`. Right-tail toggle loops are discarded by `SimpleGraph.fromRel`. -/
theorem graph_fromRel_moves (T A : V → V)
    (hT : ∀ x, T x = (x.1, x.2 - 1)) (hA : ∀ x, A x = (x.1 + moveWeight x.2, x.2)) :
    SimpleGraph.fromRel (fun x y => y = T x ∨ y = A x) = graph := by
  ext x y
  rw [SimpleGraph.fromRel_adj, hT x, hT y, hA x, hA y]
  constructor
  · rintro ⟨hne, (hm | ha) | (hm | ha)⟩
    · obtain ⟨hp,hn⟩ := Prod.mk.inj (y.eta.symm.trans hm)
      exact Or.inl ⟨hp.symm, Or.inr (by omega)⟩
    · exact Or.inr ((toggle_adj_iff x y).mp ⟨hne,ha⟩)
    · obtain ⟨hp,hn⟩ := Prod.mk.inj (x.eta.symm.trans hm)
      exact Or.inl ⟨hp, Or.inl (by omega)⟩
    · exact (show graph.Adj y x from Or.inr ((toggle_adj_iff y x).mp ⟨hne.symm,ha⟩)).symm
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases h with ⟨hp, hm | hm⟩ | h
    · exact Or.inr (Or.inl (Prod.ext hp (by simp; omega)))
    · exact Or.inl (Or.inl (Prod.ext hp.symm (by simp; omega)))
    · exact Or.inl (Or.inr ((toggle_adj_iff x y).mpr h).2)


end Mo512887Tails

open CategoryTheory

namespace Mo512887CofinalEnds

variable {V : Type*} (G : SimpleGraph V)

/-- A cofinal family of finite deletions with a coherent fixed set of component labels
identifies the ends of the graph with those labels. -/
noncomputable def endEquivOfCofinalComponents {I : Type*} (K : ℕ → Finset V)
    (hmono : Monotone K) (hcofinal : ∀ B : Finset V, ∃ n, B ⊆ K n)
    (label : ∀ n, I ≃ G.ComponentCompl (K n : Set V))
    (hlabel : ∀ {m n : ℕ} (hmn : m ≤ n) (i : I),
      (label n i).hom (Finset.coe_subset.mpr (hmono hmn)) = label m i) : G.end ≃ I := by
  classical
  let index (B : Finset V) : ℕ := (hcofinal B).choose
  have hindex (B : Finset V) : (B : Set V) ⊆ (K (index B) : Set V) :=
    Finset.coe_subset.mpr (hcofinal B).choose_spec
  let restrict (i : I) (B : Finset V) : G.ComponentCompl (B : Set V) :=
    (label (index B) i).hom (hindex B)
  have restrict_eq (i : I) (B : Finset V) (n : ℕ)
      (h : (B : Set V) ⊆ (K n : Set V)) : restrict i B = (label n i).hom h := by
    have hi := hlabel (le_max_left (index B) n) i
    have hn := hlabel (le_max_right (index B) n) i
    dsimp [restrict]
    rw [← hi, ← hn, ← SimpleGraph.ComponentCompl.hom_trans,
      ← SimpleGraph.ComponentCompl.hom_trans]
  let extend (i : I) : G.end := ⟨fun B => restrict i B.unop, by
    intro A B f
    have h : B.unop ⊆ A.unop := le_of_op_hom f
    change (restrict i A.unop).hom (Finset.coe_subset.mpr h) = restrict i B.unop
    rw [restrict_eq i B.unop (index A.unop) ((Finset.coe_subset.mpr h).trans (hindex A.unop))]
    exact (SimpleGraph.ComponentCompl.hom_trans _ _ _).symm⟩
  let classify (e : G.end) : I := (label 0).symm (e.val (Opposite.op (K 0)))
  have classify_spec (e : G.end) (n : ℕ) : e.val (Opposite.op (K n)) = label n (classify e) := by
    have h : K 0 ⊆ K n := hmono (Nat.zero_le n)
    have he := e.prop (opHomOfLE h)
    change (e.val (Opposite.op (K n))).hom (Finset.coe_subset.mpr h) =
      e.val (Opposite.op (K 0)) at he
    obtain ⟨j, hj⟩ := (label n).surjective (e.val (Opposite.op (K n)))
    rw [← hj, hlabel (Nat.zero_le n)] at he
    exact hj.symm.trans (congrArg (label n) ((Equiv.eq_symm_apply (label 0)).2 he))
  refine ⟨classify, extend, ?_, ?_⟩
  · intro e
    apply Subtype.ext
    funext B
    change restrict (classify e) B.unop = e.val B
    have he := e.prop (opHomOfLE (Finset.coe_subset.mp (hindex B.unop)))
    change (e.val (Opposite.op (K (index B.unop)))).hom (hindex B.unop) = e.val B at he
    rw [classify_spec] at he
    exact he
  · intro i
    apply (label 0).injective
    change label 0 ((label 0).symm (restrict i (K 0))) = label 0 i
    rw [Equiv.apply_symm_apply, restrict_eq i (K 0) 0 (fun _ hx => hx),
      SimpleGraph.ComponentCompl.hom_refl]

/-- Component labels may be supplied in the direction towards the label type. -/
noncomputable def endEquivOfCofinalComponentLabels {I : Type*} (K : ℕ → Finset V)
    (hmono : Monotone K) (hcofinal : ∀ B : Finset V, ∃ n, B ⊆ K n)
    (label : ∀ n, G.ComponentCompl (K n : Set V) ≃ I)
    (hlabel : ∀ {m n : ℕ} (hmn : m ≤ n) (C : G.ComponentCompl (K n : Set V)),
      label m (C.hom (Finset.coe_subset.mpr (hmono hmn))) = label n C) : G.end ≃ I := by
  refine endEquivOfCofinalComponents G K hmono hcofinal (fun n => (label n).symm) ?_
  intro m n hmn i
  apply (label m).injective
  rw [hlabel hmn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Mo512887CofinalEnds

open Mo512887Tails

namespace Mo512887SixEnds

noncomputable def slab (n : ℕ) : Finset V :=
  Finset.univ.product (Finset.Icc (-(n : ℤ)) (n : ℤ))

@[simp] theorem mem_slab (n : ℕ) (v : V) :
    v ∈ slab n ↔ -(n : ℤ) ≤ v.2 ∧ v.2 ≤ (n : ℤ) := by
  simp [slab]

theorem slab_mono : Monotone slab := by
  intro m n hmn v hv
  rw [mem_slab] at hv ⊢
  constructor <;> omega

theorem slab_cofinal (B : Finset V) : ∃ n, B ⊆ slab n := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert v B hv ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n v.2.natAbs, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · rw [mem_slab]
      have he : v.2 = (v.2.natAbs : ℤ) ∨ v.2 = -(v.2.natAbs : ℤ) := Int.natAbs_eq v.2
      constructor <;> omega
    · exact hn.trans (slab_mono (le_max_left _ _))

theorem slab_notMem_iff (n : ℕ) (v : V) : v ∉ (slab n : Set V) ↔ v ∈ outside n := by
  change v ∉ slab n ↔ _
  rw [mem_slab]
  change (¬ (-(n : ℤ) ≤ v.2 ∧ v.2 ≤ (n : ℤ))) ↔ _ ∨ _
  omega

private def componentLabel (n : ℕ) : graph.ComponentCompl (slab n : Set V) → Labels :=
  SimpleGraph.ComponentCompl.lift
    (fun {v} hv => tailLabel ⟨v, (slab_notMem_iff n v).mp hv⟩)
    (fun {v w} hv hw h =>
      (reachable_iff_tailLabel_eq ⟨v, (slab_notMem_iff n v).mp hv⟩
        ⟨w, (slab_notMem_iff n w).mp hw⟩).mp (SimpleGraph.Adj.reachable h))

private theorem componentLabel_mk (n : ℕ) {v : V} (hv : v ∉ (slab n : Set V)) :
    componentLabel n (graph.componentComplMk hv) =
      tailLabel ⟨v, (slab_notMem_iff n v).mp hv⟩ := rfl

private theorem componentLabel_injective (n : ℕ) : Function.Injective (componentLabel n) := by
  intro C D h
  obtain ⟨v, hv, rfl⟩ := C.exists_eq_mk
  obtain ⟨w, hw, rfl⟩ := D.exists_eq_mk
  rw [componentLabel_mk, componentLabel_mk] at h
  apply SimpleGraph.ConnectedComponent.eq.mpr
  have ht := (reachable_iff_tailLabel_eq _ _).mpr h
  exact ht.map (SimpleGraph.induceHom SimpleGraph.Hom.id
    (fun u hu => (slab_notMem_iff n u).mpr hu))

private theorem componentLabel_surjective (n : ℕ) : Function.Surjective (componentLabel n) := by
  intro i
  obtain ⟨⟨v, hv⟩, hi⟩ := tailLabel_surjective n i
  exact ⟨graph.componentComplMk ((slab_notMem_iff n v).mpr hv), hi⟩

noncomputable def slabLabels (n : ℕ) : graph.ComponentCompl (slab n : Set V) ≃ Labels :=
  Equiv.ofBijective (componentLabel n) ⟨componentLabel_injective n, componentLabel_surjective n⟩

theorem slabLabels_hom {m n : ℕ} (hmn : m ≤ n) (C : graph.ComponentCompl (slab n : Set V)) :
    slabLabels m (C.hom (Finset.coe_subset.mpr (slab_mono hmn))) = slabLabels n C := by
  obtain ⟨v, hv, rfl⟩ := C.exists_eq_mk
  change componentLabel m ((graph.componentComplMk hv).hom
      (Finset.coe_subset.mpr (slab_mono hmn))) =
    componentLabel n (graph.componentComplMk hv)
  rw [SimpleGraph.ComponentCompl.hom_mk, componentLabel_mk, componentLabel_mk]
  have hu : v.2 < -(n : ℤ) ∨ (n : ℤ) < v.2 := (slab_notMem_iff n v).mp hv
  rcases hu with hu | hu
  · simp [tailLabel, hu, show v.2 < -(m : ℤ) by omega]
  · simp [tailLabel, show ¬v.2 < -(m : ℤ) by omega, show ¬v.2 < -(n : ℤ) by omega]

noncomputable def sixEndsEquiv : graph.end ≃ Labels :=
  Mo512887CofinalEnds.endEquivOfCofinalComponentLabels graph slab slab_mono slab_cofinal
    slabLabels slabLabels_hom

theorem card_end : Nat.card graph.end = 6 := by
  rw [Nat.card_congr sixEndsEquiv, Nat.card_eq_fintype_card]
  decide

end Mo512887SixEnds

namespace LamplighterWitness

open OMA.S_mo_512887

abbrev V := (Bit × Bit) × ℤ

theorem shift_apply (n : ℤ) (f : Lamps) (j : ℤ) :
    shift n f j = f (j - n) := by
  rfl

@[simp] theorem shift_single (n j : ℤ) (b : Bit) :
    shift n (Finsupp.single j b) = Finsupp.single (j + n) b := by
  simp [shift, Finsupp.domCongr]

def weight (m : ℤ) : Bit × Bit :=
  if m < 0 then (1, 0) else if m = 0 then (0, 1) else (0, 0)

def charge (m : ℤ) : Lamps →+ Bit × Bit :=
  Finsupp.liftAddHom fun j => (smulAddHom Bit (Bit × Bit)).flip (weight (m + j))

@[simp] theorem charge_single (m j : ℤ) (b : Bit) :
    charge m (Finsupp.single j b) = b • weight (m + j) := by
  simp [charge]

theorem charge_shift (m n : ℤ) (f : Lamps) :
    charge m (shift n f) = charge (m + n) f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single j b => simp [add_left_comm, add_comm]

def flips : Multiplicative Lamps →* Equiv.Perm V where
  toFun := fun f =>
    { toFun := fun x => (x.1 + charge x.2 f.toAdd, x.2)
      invFun := fun x => (x.1 - charge x.2 f.toAdd, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := by
    apply Equiv.ext
    intro x
    change (x.1 + charge x.2 0, x.2) = x
    simp
  map_mul' := by
    intro f g
    apply Equiv.ext
    intro x
    change (x.1 + charge x.2 (f.toAdd + g.toAdd), x.2) =
      (x.1 + charge x.2 g.toAdd + charge x.2 f.toAdd, x.2)
    simp only [map_add]
    ac_rfl

def walks : Multiplicative ℤ →* Equiv.Perm V where
  toFun := fun n =>
    { toFun := fun x => (x.1, x.2 - n.toAdd)
      invFun := fun x => (x.1, x.2 + n.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := by
    apply Equiv.ext
    intro x
    change (x.1, x.2 - 0) = x
    simp
  map_mul' := by
    intro n k
    apply Equiv.ext
    intro x
    change (x.1, x.2 - (n.toAdd + k.toAdd)) = (x.1, x.2 - k.toAdd - n.toAdd)
    rw [Prod.mk.injEq]
    exact ⟨rfl, by omega⟩

def actions : GroupType →* Equiv.Perm V :=
  SemidirectProduct.lift flips walks (by
    intro n
    apply MonoidHom.ext
    intro f
    apply Equiv.ext
    intro x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Equiv.Perm.mul_apply]
    change (x.1 + charge x.2 (shift n.toAdd f.toAdd), x.2) =
      (x.1 + charge (x.2 + n.toAdd) f.toAdd, x.2 + n.toAdd - n.toAdd)
    simp [charge_shift])

theorem inr_eq_move_zpow (n : ℤ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd n) : GroupType) = move ^ n := by
  rw [move, ← map_zpow]
  congr 1
  change n = n • (1 : ℤ)
  simp

set_option maxHeartbeats 800000 in
theorem generate : Subgroup.closure ({toggle, move} : Set GroupType) = ⊤ := by
  let K := Subgroup.closure ({toggle, move} : Set GroupType)
  have ht : toggle ∈ K := Subgroup.subset_closure (by simp)
  have hm : move ∈ K := Subgroup.subset_closure (by simp)
  have hinr (n : ℤ) : (SemidirectProduct.inr (Multiplicative.ofAdd n) : GroupType) ∈ K := by
    rw [inr_eq_move_zpow]
    exact K.zpow_mem hm _
  have hinl (f : Lamps) :
      (SemidirectProduct.inl (Multiplicative.ofAdd f) : GroupType) ∈ K := by
    induction f using Finsupp.induction_linear with
    | zero => exact K.one_mem
    | add f g hf hg =>
      change (SemidirectProduct.inl (Multiplicative.ofAdd f * Multiplicative.ofAdd g) :
        GroupType) ∈ K
      rw [map_mul]
      exact K.mul_mem hf hg
    | single j b =>
      have allBits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      have hb := allBits b
      rcases hb with rfl | rfl
      · rw [Finsupp.single_zero]
        exact K.one_mem
      · have heq : shift j (Finsupp.single 0 (1 : Bit)) = Finsupp.single j 1 := by simp
        have h := SemidirectProduct.inl_aut (φ := shifts) (Multiplicative.ofAdd j)
          (Multiplicative.ofAdd (Finsupp.single 0 (1 : Bit)))
        change (SemidirectProduct.inl (Multiplicative.ofAdd (shift j (Finsupp.single 0 1))) :
          GroupType) = SemidirectProduct.inr (Multiplicative.ofAdd j) * toggle *
            SemidirectProduct.inr (Multiplicative.ofAdd (-j)) at h
        rw [heq] at h
        rw [h]
        exact K.mul_mem (K.mul_mem (hinr j) ht) (hinr (-j))
  change K = ⊤
  apply top_unique
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact K.mul_mem (hinl x.left.toAdd) (hinr x.right.toAdd)

theorem toggle_apply (x : V) : actions toggle x = (x.1 + weight x.2, x.2) := by
  simp [toggle, actions, flips]

theorem move_apply (x : V) : actions move x = (x.1, x.2 - 1) := by
  simp [move, actions, walks]

theorem moves_transitive (x y : V) : ∃ g : GroupType, actions g x = y := by
  let n := x.2 - y.2
  let j : ℤ := -1 - y.2
  let k : ℤ := -y.2
  let f := Finsupp.single j (y.1.1 - x.1.1) + Finsupp.single k (y.1.2 - x.1.2)
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd f) *
    SemidirectProduct.inr (Multiplicative.ofAdd n), ?_⟩
  rw [map_mul, Equiv.Perm.mul_apply]
  simp only [actions, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
  change (x.1 + charge (x.2 - n) f, x.2 - n) = y
  have hn : x.2 - n = y.2 := by dsimp [n]; omega
  have hj : y.2 + j = -1 := by dsimp [j]; omega
  have hk : y.2 + k = 0 := by dsimp [k]; omega
  rw [hn]
  simp only [f, map_add, charge_single, hj, hk]
  rcases x with ⟨⟨a,b⟩,m⟩
  rcases y with ⟨⟨c,d⟩,l⟩
  norm_num [weight, Prod.smul_mk]

end LamplighterWitness

theorem OMA.solution : type_of% @OMA.S_mo_512887.main := by
  refine ⟨LamplighterWitness.generate, LamplighterWitness.V,
    LamplighterWitness.actions, LamplighterWitness.moves_transitive, ?_⟩
  unfold OMA.S_mo_512887.schreier
  rw [Mo512887Tails.graph_fromRel_moves _ _
    LamplighterWitness.move_apply LamplighterWitness.toggle_apply]
  exact Mo512887SixEnds.card_end
