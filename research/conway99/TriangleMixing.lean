import Mathlib

/-!
The six mate pairs in a triangle fiber can be labeled by a signed six-element
set. If all three four-row partitions of the far vertices coincide, incidence
counting gives the two oddness hypotheses of no_uniform_triangle_parities.
This file proves that those hypotheses are incompatible. The accompanying
README derives them from the common-neighbor counts of a potential 99-graph.
-/

namespace Conway99TriangleMixing

abbrev Signed := Fin 6 × Bool

def flip (x : Signed) : Signed := (x.1, !x.2)

@[simp] theorem flip_flip (x : Signed) : flip (flip x) = x := by
  rcases x with ⟨i,a⟩
  cases a <;> rfl

@[simp] theorem flip_ne (x : Signed) : flip x ≠ x := by
  rcases x with ⟨i,a⟩
  cases a <;> simp [flip]

def selected (s : Fin 6 → Bool) (x : Signed) : ℕ := if s x.1 = x.2 then 1 else 0

def pairSum (s : Fin 6 → Bool) (x y : Signed) : ℕ := selected s x + selected s y

private theorem different_pairs_give_two_choices (x y : Signed) (hxy : x.1 ≠ y.1) :
    ∃ s t : Fin 6 → Bool, pairSum s x y = 2 ∧ pairSum t x y = 1 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change i ≠ j at hxy
  refine ⟨fun k => if k = i then a else b, fun k => if k = i then !a else b, ?_, ?_⟩
  · simp [pairSum, selected, Ne.symm hxy]
  · cases a <;> simp [pairSum, selected, Ne.symm hxy]

/-- If the sum is odd under every independent choice of one sign per matched
pair, one pointer pair coincides and the other consists of mates. -/
theorem all_choices_odd (u v x y : Signed)
    (h : ∀ s t, (pairSum s u v + pairSum t x y) % 2 = 1) :
    (u = v ∧ x = flip y) ∨ (u = flip v ∧ x = y) := by
  have huv : u.1 = v.1 := by
    by_contra hn
    obtain ⟨s,t,hs,ht⟩ := different_pairs_give_two_choices u v hn
    have h1 := h s (fun _ => false)
    have h2 := h t (fun _ => false)
    rw [hs] at h1
    rw [ht] at h2
    omega
  have hxy : x.1 = y.1 := by
    by_contra hn
    obtain ⟨s,t,hs,ht⟩ := different_pairs_give_two_choices x y hn
    have h1 := h (fun _ => false) s
    have h2 := h (fun _ => false) t
    rw [hs] at h1
    rw [ht] at h2
    omega
  have h0 := h (fun _ => false) (fun _ => false)
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  rcases x with ⟨k,c⟩
  rcases y with ⟨l,d⟩
  change i = j at huv
  change k = l at hxy
  subst j
  subst l
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [flip,pairSum,selected]

variable {α : Type}

def mate (lab : α ≃ Signed) (u : α) : α := lab.symm (flip (lab u))

private theorem mate_invol (lab : α ≃ Signed) : Function.Involutive (mate lab) := by
  intro x
  simp [mate]

private theorem mate_ne (lab : α ≃ Signed) (x : α) : mate lab x ≠ x := by
  intro h
  have e := congrArg (fun i => lab i) h
  simp [mate] at e

private theorem pair_conditions (l r : α ≃ Signed) (m a b : α)
    (h : ∀ s t, (pairSum s (l m) (l a) + pairSum t (r m) (r b)) % 2 = 1) :
    (m = a ∨ m = b) ∧ (m = b → mate l m = a) := by
  rcases all_choices_odd _ _ _ _ h with ⟨heq, hop⟩ | ⟨hop, heq⟩
  · refine ⟨Or.inl (l.injective heq), ?_⟩
    intro e
    subst b
    exact (flip_ne _ hop.symm).elim
  · refine ⟨Or.inr (r.injective heq), fun _ => ?_⟩
    apply l.injective
    simp [mate, hop]

private theorem incompatible_pairings (x₀ : α) (p : α ≃ α) (ma mb : α → α)
    (invA : Function.Involutive ma) (fixA : ∀ x, ma x ≠ x) (fixB : ∀ x, mb x ≠ x)
    (nearA : ∀ i, ma i = p i ∨ ma i = p.symm i)
    (nearB : ∀ i, mb i = p i ∨ mb i = p.symm i)
    (carry : ∀ i, ma i = p i → mb (ma i) = p.symm i) : False := by
  have forward : ∃ u, ma u = p u := by
    rcases nearA x₀ with h | h
    · exact ⟨x₀,h⟩
    · refine ⟨ma x₀, ?_⟩
      rw [invA x₀, h, p.apply_symm_apply]
  obtain ⟨u,hu⟩ := forward
  let v := ma u
  let w := p.symm u
  have pu : p u = v := hu.symm
  have pw : p w = u := p.apply_symm_apply _
  have mAv : ma v = u := invA u
  have mBv : mb v = w := carry u hu
  have hvu : v ≠ u := fixA u
  have hwv : w ≠ v := fun he => fixB v (mBv.trans he)
  have hwu : w ≠ u := by
    intro he
    exact hvu (pw.symm.trans ((congrArg (fun i => p i) he).trans pu)).symm
  rcases nearB v with h | h
  · have pv : p v = w := h.symm.trans mBv
    have prev : p.symm w = v := by rw [← pv, p.symm_apply_apply]
    rcases nearA w with hw | hw
    · have e := congrArg ma (hw.trans pw)
      rw [invA w] at e
      exact hwv e
    · have e := congrArg ma (hw.trans prev)
      rw [invA w, mAv] at e
      exact hwu e
  · have prev : w = p.symm v := mBv.symm.trans h
    exact hvu (pw.symm.trans ((congrArg (fun i => p i) prev).trans (p.apply_symm_apply v))).symm

/-- There is no triangle fiber configuration whose A and B four-row partitions
both make all five star contributions odd for every choice of sign. The B-to-C
matching is p after the A-to-B and A-to-C matchings are normalized to the identity. -/
theorem no_uniform_triangle_parities (x₀ : α) (p : α ≃ α) (la lb lc : α ≃ Signed)
    (ha : ∀ i s t, (pairSum s (lb (mate la i)) (lb (p.symm i)) +
        pairSum t (lc (mate la i)) (lc (p i))) % 2 = 1)
    (hb : ∀ i s t, (pairSum s (la (mate lb i)) (la (p i)) +
        pairSum t (lc (p (mate lb i))) (lc (p (p.symm i)))) % 2 = 1) : False := by
  have a (i : α) := pair_conditions lb lc (mate la i) (p.symm i) (p i) (ha i)
  have b (i : α) := pair_conditions la (p.trans lc) (mate lb i) (p i) (p.symm i) (hb i)
  exact incompatible_pairings x₀ p (mate la) (mate lb)
    (mate_invol la) (mate_ne la) (mate_ne lb)
    (fun i => (a i).1.symm) (fun i => (b i).1) (fun i => (a i).2)

#print axioms Conway99TriangleMixing.no_uniform_triangle_parities
end Conway99TriangleMixing
