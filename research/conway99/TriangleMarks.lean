import Conway99.TriangleMixing

/-! Local obstructions at the mate pairs whose five incident four-row blocks
are all common to the three partitions of the far vertices. -/

namespace Conway99TriangleMarks
open Conway99TriangleMixing

variable {α : Type}

def OddAt (p : α ≃ α) (la lb lc : α ≃ Signed) (i : α) : Prop :=
  ∀ s t, (pairSum s (lb (mate la i)) (lb (p.symm i)) +
          pairSum t (lc (mate la i)) (lc (p i))) % 2 = 1

private theorem of_flip (lab : α ≃ Signed) {x y : α} (h : lab x = flip (lab y)) :
    mate lab x = y := by
  apply lab.injective
  simp [mate,h]

/-- Goodness at one endpoint has two possible orientations, with a forced
mate in the next or previous fiber respectively. -/
theorem oriented (p : α ≃ α) (la lb lc : α ≃ Signed) {i : α}
    (h : OddAt p la lb lc i) :
    (mate la i = p.symm i ∧ mate lc (mate la i) = p i) ∨
    (mate la i = p i ∧ mate lb (mate la i) = p.symm i) := by
  rcases all_choices_odd _ _ _ _ h with ⟨heq,hopp⟩ | ⟨hopp,heq⟩
  · exact Or.inl ⟨lb.injective heq, of_flip lc hopp⟩
  · exact Or.inr ⟨lc.injective heq, of_flip lb hopp⟩

private theorem fixed_mate_absurd (lab : α ≃ Signed) {x : α} (h : mate lab x = x) : False := by
  have q := congrArg (fun u => lab u) h
  simp [mate] at q

/-- On a forward good pair (u, p u), both distant chords are forced and the
return permutation has neither a fixed point nor a two-cycle at u. -/
theorem forces_chords (p : α ≃ α) (la lb lc : α ≃ Signed) {u : α}
    (hu : OddAt p la lb lc u) (hv : OddAt p la lb lc (p u))
    (forward : mate la u = p u) :
    mate lb (p u) = p.symm u ∧ mate lc u = p (p u) ∧ p u ≠ u ∧ p (p u) ≠ u := by
  have reverse : mate la (p u) = u := by rw [← forward]; simp [mate]
  have hb : mate lb (p u) = p.symm u := by
    rcases oriented p la lb lc hu with ⟨_,h⟩ | ⟨_,h⟩
    · exact (fixed_mate_absurd lc (by simpa [forward] using h)).elim
    · simpa [forward] using h
  have hc : mate lc u = p (p u) := by
    rcases oriented p la lb lc hv with ⟨_,h⟩ | ⟨_,h⟩
    · simpa [reverse] using h
    · have q : mate lb u = u := by simpa [reverse] using h
      exact (fixed_mate_absurd lb q).elim
  exact ⟨hb,hc, fun e => fixed_mate_absurd la (forward.trans e),
                fun e => fixed_mate_absurd lc (hc.trans e)⟩

def links (d j : ℕ) : List (ℕ × ℕ) :=
  let L := 3*d
  [(j % L, (j+3) % L),
   ((j+L-2) % L, (j+4) % L),
   ((j+L-1) % L, (j+5) % L)]

def edgesFit (e f : ℕ × ℕ) : Bool :=
  (e.1 == f.1 && e.2 == f.2) || (e.1 == f.2 && e.2 == f.1) ||
  (e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2)

def fitsAt (d j : ℕ) : Bool :=
  (links d 0).all fun e => (links d j).all (edgesFit e)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

/-- All cyclic distances between distinct compatible marks, for every
possible near-cycle length. The only half-density case is a 12-cycle. -/
theorem checked_gaps : ∀ (d : Fin 13) (j : Fin 36),
    3 ≤ d.val → 0 < j.val → j.val < 3*d.val → fitsAt d.val j.val = true →
    (d.val = 4 ∧ j.val = 6) ∨
    (5 ≤ d.val ∧ 8 ≤ j.val ∧ j.val + 8 ≤ 3*d.val) := by
  decide +kernel

/-- Four groups with different direct and indirect counts use all four
available images of a two-point mate group. -/
theorem four_disagreements (a b c d e f u v w x y z : ℕ)
    (hs : a+b+c+d+e+f = 2) (ht : u+v+w+x+y+z = 2)
    (h1 : a ≠ u) (h2 : b ≠ v) (h3 : c ≠ w) (h4 : d ≠ x) :
    e+f+y+z = 0 := by omega

#print axioms forces_chords
#print axioms checked_gaps
#print axioms four_disagreements

end Conway99TriangleMarks
