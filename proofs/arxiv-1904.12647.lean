import OMAStatements.S_arxiv_1904_12647

/-!
# An order obstruction at the free and classical ends

On the H side we give a word proof of the common fat crossing
(Raum–Weber, arXiv:1312.3857, Proposition 3.7). Merge neighbors
up to the next return of a block. Two compositions with adjoints
produce the same eight-point witness in every strict extension.

On the U side use color distance modulo two and three (Banica §6,
Mang–Weber, arXiv:1809.06948). We check the category rules and
generate a crossing, then every matching, inside any common upper
bound. Thus even a contravariant bijection with the stated endpoints
and no assumption of functorial constructions would be impossible.
-/

namespace OMA.S_arxiv_1904_12647.H

variable {C : Set W} (h : IsCat C)
include h

lemma four (z : ℕ) : [z,z,z,z] ∈ C := by
  apply h.lower
  constructor
  · intro a
    by_cases e : z = a
    · subst a
      exact ⟨2,by simp⟩
    · simp [List.count_eq_zero_of_not_mem (show a ∉ [z,z,z,z] by simp [Ne.symm e])]
  · rintro ⟨a,b,hab,s⟩
    have ha := s.subset (show a ∈ [a,b,a,b] by simp)
    have hb := s.subset (show b ∈ [a,b,a,b] by simp)
    simp at ha hb
    exact hab (ha.trans hb.symm)

lemma grow (u v : W) (a : ℕ) (e : u ++ a::v ∈ C) : u ++ a::a::a::v ∈ C := by
  let z := (u ++ a::v).toFinset.sup id + 1
  have fresh : z ∉ u ++ a::v := by
    intro m
    exact (Nat.not_succ_le_self _) (Finset.le_sup (f := id) (List.mem_toFinset.mpr m))
  have h1 : u.map (fuse a z) = u := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    have hz : x ≠ z := fun eq => fresh (eq ▸ List.mem_append_left _ hx)
    simp [fuse,hz]
  have h2 : v.map (fuse a z) = v := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    have hz : x ≠ z := fun eq => fresh (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    simp [fuse,hz]
  have E := h.tensor _ _ (h.rotate (u ++ [a]) v (by simpa using e)) (four h z) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]
    rintro rfl
    apply fresh
    simpa [or_comm,or_assoc,or_left_comm] using hx)
  have H := h.cap u (z::z::z::v) a z
    (by simpa using h.rotate v (u ++ [a,z,z,z,z]) (by simpa using E))
  have az : fuse a z z = a := by simp [fuse]
  simpa [h1,h2,az] using H

lemma link (u v : W) (a b : ℕ) (e : u ++ a::b::v ∈ C) :
    u.map (fuse a b) ++ a::a::v.map (fuse a b) ∈ C := by
  have t := h.cap (u ++ [a,a]) v a b (by simpa using grow h u (b::v) a e)
  have ea : fuse a b a = a := by simp [fuse]
  simpa [ea] using t

end OMA.S_arxiv_1904_12647.H

namespace OMA.S_arxiv_1904_12647.H
open List
variable {C : Set W} (h : IsCat C)
include h

/-- Sweep a block to the right until the first occurrence of a. -/
lemma absorb (a b : ℕ) (v : W) (u : W) (m : ℕ) (t : W) (hb : b ∈ t)
    (e : (a::u) ++ replicate m b ++ (b::v) ++ a::t ∈ C) :
    ∃ (l : W) (k : ℕ) (s : W), l.length = u.length ∧ b ∈ s ∧
      (a::l) ++ replicate (k+1) b ++ a::s ∈ C := by
  generalize hv : v.length = n
  induction n generalizing u v m t with
  | zero =>
    have hv0 := length_eq_zero_iff.mp hv
    subst v
    exact ⟨u,m,t,rfl,hb,by rw [replicate_succ']; simpa using e⟩
  | succ n ih =>
    obtain _|⟨x,v⟩ := v
    · simp at hv
    by_cases hx : a = x
    · subst x
      refine ⟨u,m,v ++ a::t,rfl,by simp [hb],?_⟩
      rw [replicate_succ']
      simpa using e
    have ha : fuse b x a = a := by simp [fuse,hx]
    have hbb : fuse b x b = b := by simp [fuse]
    have E := link h ((a::u) ++ replicate m b) (v ++ a::t) b x (by simpa using e)
    obtain ⟨l,k,s,hl,bs,L⟩ := ih (v.map (fuse b x)) (u.map (fuse b x)) (m+1) (t.map (fuse b x))
      (mem_map.mpr ⟨b,hb,hbb⟩) (by
        rw [replicate_succ']
        simpa [ha,hbb] using E) (by simpa using hv)
    exact ⟨l,k,s,by simpa using hl,bs,L⟩

lemma middle (a b : ℕ) (u v t : W) (hb : b ∈ t)
    (e : (a::u) ++ (b::v) ++ a::t ∈ C) :
    ∃ (k : ℕ) (s : W), b ∈ s ∧ [a] ++ replicate (k+1) b ++ a::s ∈ C := by
  obtain ⟨l,k,s,_,bs,L⟩ := absorb h a b v u 0 t hb (by simpa using e)
  have E := h.rotate s.reverse ([a] ++ replicate (k+1) b ++ l.reverse ++ [a])
    (by simpa using h.reflect _ L)
  obtain ⟨l',k',s',hl',bs',L'⟩ :=
    absorb h a b l.reverse [] k s.reverse (by simpa using bs) (by
      rw [replicate_succ'] at E
      simpa using E)
  have h0 : l' = [] := length_eq_zero_iff.mp hl'
  subst l'
  exact ⟨k',s',bs',L'⟩

omit h in
lemma separate {a : ℕ} {x y : W} (s : (a::x).Sublist y) :
    ∃ u v : W, y = u ++ a::v ∧ x.Sublist v := by
  obtain ⟨r,t,rfl,ha,ht⟩ := cons_sublist_iff.mp s
  obtain ⟨u,v,rfl⟩ := mem_iff_append.mp ha
  exact ⟨u,v ++ t, by simp, ht.trans (sublist_append_right _ _)⟩

lemma isolate {w : W} (e : w ∈ C) (cr : crossing w) :
    ∃ a b k s, a ≠ b ∧ b ∈ s ∧ [a] ++ replicate (k+1) b ++ a::s ∈ C := by
  obtain ⟨a,b,hab,s⟩ := cr
  obtain ⟨x,u,rfl,s₁⟩ := separate s
  obtain ⟨y,v,rfl,s₂⟩ := separate s₁
  obtain ⟨z,t,rfl,s₃⟩ := separate s₂
  obtain ⟨k,l,hl,L⟩ := middle h a b y z (t ++ x)
    (mem_append_left _ (s₃.subset (by simp))) (by simpa using h.rotate _ _ e)
  exact ⟨a,b,k,l,hab,hl,L⟩

end OMA.S_arxiv_1904_12647.H

namespace OMA.S_arxiv_1904_12647.H
open List
variable {C : Set W} (h : IsCat C)
include h

/-- Compose a partition with its adjoint, keeping an interval of through-blocks. -/
lemma mirror (u v : W) (e : u ++ v ∈ C) (sub : ∀ x ∈ u, x ∈ v) :
    u ++ u.reverse ∈ C :=
  h.stack u v u.reverse e (by simpa using h.reflect _ e) (fun x hx _ => sub x hx)

/-- The fat crossing of Raum–Weber, Proposition 3.7. Our proof uses two
successive compositions with adjoints after the local sweep. -/
lemma fat (ne : C ≠ free) : [1,0,0,1,1,0,0,1] ∈ C := by
  have ex : ∃ w ∈ C, crossing w := by
    by_contra h0
    exact ne (Set.Subset.antisymm (fun w hw => ⟨h.upper w hw,fun z => h0 ⟨w,hw,z⟩⟩) h.lower)
  obtain ⟨w,hw,cw⟩ := ex
  obtain ⟨a,b,k,s,ab,bs,e⟩ := isolate h hw cw
  let r := replicate (k+1) b
  have E := grow h ([a] ++ r) s a e
  have L := mirror h ([a] ++ r ++ [a]) (a::a::s) (by simpa using E) (by
    intro x hx
    simp [r,mem_replicate] at hx
    rcases hx with rfl|rfl|rfl <;> simp [bs])
  let d := replicate k b
  have L' : [a] ++ d ++ b::a::a::b::(d ++ [a]) ∈ C := by
    have er : r.reverse = r := by simp [r]
    have ei : r = d ++ [b] := replicate_succ'
    have ef : r = b :: d := replicate_succ
    have L0 : [a] ++ r ++ [a,a] ++ r ++ [a] ∈ C := by simpa [er] using L
    nth_rw 1 [ei] at L0
    rw [ef] at L0
    simpa using L0
  have B := grow h ([a] ++ d) (a::a::b::(d ++ [a])) b L'
  have K := h.rotate ([a] ++ d ++ [b,b]) ([b,a,a,b] ++ d ++ [a]) (by simpa using B)
  have F := mirror h [b,a,a,b] (d ++ [a] ++ ([a] ++ d ++ [b,b])) (by simpa using K)
    (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> simp)
  let f : ℕ → ℕ := fun x => if x = b then 1 else 0
  have fi : Set.InjOn f {x | x ∈ [b,a,a,b] ++ [b,a,a,b].reverse} := by
    intro x hx y hy hxy
    simp at hx hy
    by_cases xb : x = b
    · have yb : y = b := by simpa [f,xb] using hxy.symm
      exact xb.trans yb.symm
    · have yb : y ≠ b := by simpa [f,xb] using hxy.symm
      have xa : x = a := by tauto
      have ya : y = a := by tauto
      exact xa.trans ya.symm
  simpa [f,ab] using h.rename _ f F fi

omit h in
lemma meet {D : Set W} (c : IsCat C) (d : IsCat D) : IsCat (C ∩ D) where
  lower _ e := ⟨c.lower e,d.lower e⟩
  upper w e := c.upper w e.1
  rename w f e m := ⟨c.rename w f e.1 m,d.rename w f e.2 m⟩
  rotate u v e := ⟨c.rotate u v e.1,d.rotate u v e.2⟩
  reflect w e := ⟨c.reflect w e.1,d.reflect w e.2⟩
  tensor u v e g m := ⟨c.tensor u v e.1 g.1 m,d.tensor u v e.2 g.2 m⟩
  cap u v a b e := ⟨c.cap u v a b e.1,d.cap u v a b e.2⟩
  stack u v w e g m := ⟨c.stack u v w e.1 g.1 m,d.stack u v w e.2 g.2 m⟩

omit h in
theorem common {D : Set W} (c : IsCat C) (d : IsCat D)
    (hc : C ≠ free) (hd : D ≠ free) : IsCat (C ∩ D) ∧ C ∩ D ≠ free := by
  refine ⟨meet c d, fun e => ?_⟩
  have H : [1,0,0,1,1,0,0,1] ∈ C ∩ D := ⟨fat c hc, fat d hd⟩
  rw [e] at H
  exact H.2 ⟨1,0,by decide,by decide⟩

end OMA.S_arxiv_1904_12647.H

namespace OMA.S_arxiv_1904_12647.U

lemma neutral_iff {w : W} : neutral w ↔ ∀ i : ℕ,
    w.count (i,true) = w.count (i,false) ∧ w.count (i,true) ≤ 1 := by
  constructor
  · intro h i
    by_cases ht : (i,true) ∈ w
    · exact h _ ht
    by_cases hf : (i,false) ∈ w
    · exact h _ hf
    simp [List.count_eq_zero_of_not_mem ht,List.count_eq_zero_of_not_mem hf]
  · intro h x _
    exact h x.1

end OMA.S_arxiv_1904_12647.U

namespace OMA.S_arxiv_1904_12647.U

/-- A positive point is a unit up-step and a negative point a unit
down-step. All endpoints of a block must use the same lower height
modulo r. For opposite colors this is exactly divisibility by r of
the color sum strictly inside their sector. -/
def walks (r : ℕ) (lab : ℕ → ℤ) : W → ℤ → ℤ → Prop
  | [], x, y => x = y
  | (i,true)::w, x, y => lab i ≡ x [ZMOD (r : ℤ)] ∧ walks r lab w (x+1) y
  | (i,false)::w, x, y => lab i ≡ (x-1) [ZMOD (r : ℤ)] ∧ walks r lab w (x-1) y

def Sw (r : ℕ) : Set W :=
  {w | neutral w ∧ ∃ lab : ℕ → ℤ, ∃ x : ℤ, walks r lab w x x}

instance walksDec (r : ℕ) (lab : ℕ → ℤ) (w : W) (x y : ℤ) :
    Decidable (walks r lab w x y) := by
  induction w generalizing x with
  | nil => rw [walks]; infer_instance
  | cons a w ih =>
    letI := ih
    rcases a with ⟨i,_|_⟩ <;> rw [walks] <;> infer_instance

variable {u v w : W} {r : ℕ} {l t : ℕ → ℤ} {x y : ℤ}

private lemma marked (h : neutral w) {a : L} (ha : a ∈ w) :
    w.count (a.1,true) = 1 := by
  have hm := h a ha
  obtain ⟨i,_|_⟩ := a
  · have := List.count_pos_iff.mpr ha
    simp only at hm ⊢
    omega
  · have := List.count_pos_iff.mpr ha
    simp only at hm ⊢
    omega

private lemma apart (hu : neutral u) (hv : neutral v) (h : neutral (u++v))
    {a b : L} (ha : a ∈ u) (hb : b ∈ v) : a.1 ≠ b.1 := by
  intro e
  have hm := (neutral_iff.mp h a.1).2
  rw [List.count_append, marked hu ha, e, marked hv hb] at hm
  omega

private lemma collision (f : ℕ → ℕ) (w : W) {i j : ℕ} (hne : i ≠ j) (he : f i = f j) :
    w.count (i,true) + w.count (j,true) ≤ (rename f w).count (f i,true) := by
  induction w with
  | nil => simp [rename]
  | cons a w ih =>
    rcases a with ⟨k,b⟩
    simp only [rename, List.map_cons, List.count_cons, beq_iff_eq, Prod.mk.injEq] at ih ⊢
    split_ifs <;> grind

private lemma rename_inj (f : ℕ → ℕ) (hu : neutral u) (h : neutral (rename f u))
    {a b : L} (ha : a ∈ u) (hb : b ∈ u) (he : f a.1 = f b.1) : a.1 = b.1 := by
  by_contra hn
  have hm := (collision f u hn he).trans (neutral_iff.mp h (f a.1)).2
  rw [marked hu ha, marked hu hb] at hm
  omega

private lemma color_reverse (w : W) (i : ℕ) (b : Bool) :
    (dual w).count (i,b) = w.count (i,!b) := by
  induction w with
  | nil => simp [dual]
  | cons a w ih =>
    rcases a with ⟨k,c⟩
    cases b <;> cases c <;> simp [dual,List.count_cons] at ih ⊢ <;> grind

private lemma turn_flip (hw : neutral w) : neutral (dual w) := by
  apply neutral_iff.mpr
  intro i
  rw [color_reverse,color_reverse]
  simp only [Bool.not_true, Bool.not_false]
  have h := neutral_iff.mp hw i
  omega

private lemma turn_rotate (hw : neutral (u++v)) : neutral (v++u) := by
  apply neutral_iff.mpr
  intro i
  have h := neutral_iff.mp hw i
  simp only [List.count_append] at h ⊢
  omega

private lemma count_fused {i j : ℕ} (hne : i ≠ j) (w : W) (k : ℕ) (b : Bool) :
    (rename (fuse i j) w).count (k,b) =
      if k = j then 0 else w.count (k,b) + if k = i then w.count (j,b) else 0 := by
  induction w with
  | nil => simp [rename]
  | cons a w ih =>
    rcases a with ⟨z,c⟩
    change (((fuse i j z,c)::rename (fuse i j) w).count (k,b)) = _
    rw [List.count_cons,ih]
    simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq]
    by_cases hz : z = j
    · subst z
      rw [show fuse i j j = i by simp [fuse]]
      split_ifs <;> grind
    · rw [show fuse i j z = z by simp [fuse,hz]]
      split_ifs <;> grind

private lemma erase_turn (i j : ℕ) (c : Bool)
    (hw : neutral ((i,c)::(j,!c)::w)) : neutral (rename (fuse i j) w) := by
  let h := neutral_iff.mp hw
  apply neutral_iff.mpr
  intro k
  by_cases he : i = j
  · subst j
    have hf : rename (fuse i i) w = w := by simp [rename, show fuse i i = id by funext z; simp [fuse]; grind]
    rw [hf]
    have hk := h k
    cases c <;> simp [List.count_cons] at hk <;> omega
  · rw [count_fused he, count_fused he]
    by_cases hj : k = j
    · simp [hj]
    by_cases hi : k = i
    · subst k
      have hi' := h i
      have hj' := h j
      cases c <;> simp [he,Ne.symm he] at hi' hj' ⊢ <;> omega
    · have hk := h k
      simpa [List.count_cons, hi,hj,Ne.symm hi,Ne.symm hj] using hk

private lemma concatenate {z : ℤ} (h₁ : walks r l u x y) (h₂ : walks r l v y z) :
    walks r l (u++v) x z := by
  induction u generalizing x with
  | nil =>
    rw [walks] at h₁
    subst x
    exact h₂
  | cons a u ih =>
    rcases a with ⟨i,_|_⟩ <;> rw [walks] at h₁ <;> rw [List.cons_append, walks] <;>
      exact ⟨h₁.1,ih h₁.2⟩

private lemma splitWalk (h : walks r l (u++v) x y) :
    ∃ z, walks r l u x z ∧ walks r l v z y := by
  induction u generalizing x with
  | nil => exact ⟨x,by simp [walks],h⟩
  | cons a u ih =>
    rcases a with ⟨i,_|_⟩ <;> rw [List.cons_append,walks] at h <;>
      obtain ⟨z,h₁,h₂⟩ := ih h.2 <;>
      exact ⟨z,by rw [walks]; exact ⟨h.1,h₁⟩,h₂⟩

private lemma undo (h : walks r l w x y) : walks r l (dual w) y x := by
  induction w generalizing x with
  | nil => simp only [dual,List.reverse_nil,List.map_nil,walks] at h ⊢; exact h.symm
  | cons a w ih =>
    have he : dual (a::w) = dual w ++ [(a.1,!a.2)] := by simp [dual]
    rw [he]
    rcases a with ⟨i,_|_⟩ <;> rw [walks] at h <;>
      exact concatenate (ih h.2) (by simpa [walks] using h.1)

private lemma liftWalk (h : walks r l w x y) (k : ℤ) :
    walks r (fun i => l i+k) w (x+k) (y+k) := by
  induction w generalizing x with
  | nil => simpa [walks] using h
  | cons a w ih =>
    rcases a with ⟨i,_|_⟩ <;> rw [walks] at h ⊢
    · rw [show x+k-1 = x-1+k by omega]
      exact ⟨h.1.add_right _,ih h.2⟩
    · rw [show x+k+1 = x+1+k by omega]
      exact ⟨h.1.add_right _,ih h.2⟩

private lemma adjust (h : walks r l w x y)
    (he : ∀ a ∈ w, t a.1 ≡ l a.1 [ZMOD (r:ℤ)]) : walks r t w x y := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih =>
    have ha := he a List.mem_cons_self
    have hb := fun b (h : b ∈ w) => he b (List.mem_cons_of_mem _ h)
    rcases a with ⟨i,_|_⟩ <;> rw [walks] at h ⊢ <;>
      exact ⟨ha.trans h.1, ih h.2 hb⟩

private lemma renumber (h : walks r l w x y) (f : ℕ → ℕ)
    (he : ∀ a ∈ w, t (f a.1) ≡ l a.1 [ZMOD (r:ℤ)]) : walks r t (rename f w) x y := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih =>
    have ha := he a List.mem_cons_self
    have hb := fun b (h : b ∈ w) => he b (List.mem_cons_of_mem _ h)
    rcases a with ⟨i,_|_⟩ <;> rw [walks] at h <;> simp only [rename,List.map_cons,walks] <;>
      exact ⟨ha.trans h.1, ih h.2 hb⟩

private lemma sectorCat (r : ℕ) : IsCat (Sw r) where
  valid h := h.1
  point i c := by
    refine ⟨neutral_iff.mpr ?_, fun _ => 0, if c then 0 else 1, ?_⟩
    · intro j
      cases c <;> simp [List.count_cons] <;> split <;> simp_all
    · cases c <;> simp [walks]
  tensor {u v} hu hv hw := by
    classical
    obtain ⟨nu,l,x,hl⟩ := hu
    obtain ⟨nv,t,y,ht⟩ := hv
    let f : ℕ → ℤ := fun i => if ∃ a ∈ u, a.1 = i then l i else t i + (x-y)
    have ha : walks r f u x x := by
      apply adjust hl
      intro a h
      unfold f
      rw [if_pos (show ∃ b ∈ u, b.1 = a.1 from ⟨a,h,rfl⟩)]
    have hb : walks r f v x x := by
      have hs := liftWalk ht (x-y)
      rw [show y+(x-y)=x by omega] at hs
      apply adjust hs
      intro b h
      have hn : ¬∃ a ∈ u, a.1 = b.1 := by
        rintro ⟨a,h',he⟩
        exact apart nu nv hw h' h he
      unfold f
      rw [if_neg hn]
    exact ⟨hw,f,x,concatenate ha hb⟩
  rotate {u v} h := by
    obtain ⟨hw,l,x,h⟩ := h
    obtain ⟨y,h₁,h₂⟩ := splitWalk h
    exact ⟨turn_rotate hw,l,y,concatenate h₂ h₁⟩
  flip {w} h := by
    obtain ⟨hw,l,x,h⟩ := h
    exact ⟨turn_flip hw,l,x,undo h⟩
  relabel f {w} h hn := by
    classical
    obtain ⟨hw,l,x,h⟩ := h
    let t := fun j => if hj : ∃ a ∈ w, f a.1 = j then l hj.choose.1 else 0
    refine ⟨hn,t,x,renumber h f ?_⟩
    intro a ha
    have hj : ∃ b ∈ w, f b.1 = f a.1 := ⟨a,ha,rfl⟩
    unfold t
    rw [dif_pos hj,rename_inj f hw hn hj.choose_spec.1 ha hj.choose_spec.2]
  erase i j c {w} h := by
    obtain ⟨hw,l,x,h⟩ := h
    have he : l i ≡ l j [ZMOD (r:ℤ)] ∧ walks r l w x x := by
      cases c <;> simp only [Bool.not_false,Bool.not_true,walks,
        sub_add_cancel,add_sub_cancel_right] at h <;>
        exact ⟨h.1.trans h.2.1.symm,h.2.2⟩
    refine ⟨erase_turn i j c hw,l,x,renumber he.2 (fuse i j) ?_⟩
    intro a _
    unfold fuse
    split
    · next hj => rw [hj]; exact he.1
    · exact Int.ModEq.rfl

/-- A single crossing with two successive positive and two successive
negative endpoints has level discrepancy one. -/
theorem proper (r : ℕ) (h : 1 < r) : IsCat (Sw r) ∧ Sw r ≠ {w | neutral w} := by
  refine ⟨sectorCat r,?_⟩
  intro he
  have hm : [(0,true),(1,true),(0,false),(1,false)] ∈ Sw r := by
    rw [he]
    change neutral _
    simp [neutral,List.count_cons]
  obtain ⟨_,l,x,hx⟩ := hm
  simp only [walks] at hx
  have hd := Int.modEq_iff_dvd.mp (hx.1.symm.trans hx.2.2.1)
  rw [show x+1+1-1-x = 1 by omega] at hd
  have h' : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hd)
  exact (Nat.ne_of_gt h) (Nat.eq_one_of_dvd_one h')

private def rise : W → ℤ
  | [] => 0
  | a :: w => (if a.2 then 1 else -1) + rise w

private lemma rise_cat (u v : W) : rise (u++v) = rise u + rise v := by
  induction u with
  | nil => simp [rise]
  | cons a u ih => simp [rise, ih, add_assoc]

private lemma rise_zero (w : W) (hw : neutral w) : rise w = 0 := by
  match w with
  | [] => rfl
  | (i,c)::t =>
    have hmem : (i,!c) ∈ t := by
      have he := (neutral_iff.mp hw i).1
      apply List.count_pos_iff.mp
      cases c <;> simp only [Bool.not_true,Bool.not_false] <;> simp at he <;> omega
    obtain ⟨u,v,he⟩ := List.mem_iff_append.mp hmem
    have hrest : neutral (u++v) := by
      apply neutral_iff.mpr
      intro k
      have hk := neutral_iff.mp hw k
      rw [he] at hk
      cases c <;> simp [List.count_cons] at hk ⊢ <;> split_ifs at hk <;> omega
    have hz := rise_zero (u++v) hrest
    rw [rise_cat] at hz
    rw [he,rise,rise_cat,rise]
    cases c <;> simp <;> omega
termination_by w.length
decreasing_by simp [he]; omega

private lemma unrestricted (w : W) (x : ℤ) :
    walks 1 (fun _ => 0) w x (x+rise w) := by
  induction w generalizing x with
  | nil => simp [rise,walks]
  | cons a w ih =>
    rcases a with ⟨i,_|_⟩ <;> rw [walks] <;> constructor
    · simp [Int.ModEq]
    · simpa [rise, sub_eq_add_neg, add_assoc] using ih (x-1)
    · simp [Int.ModEq]
    · simpa [rise, add_assoc] using ih (x+1)

theorem Sw_one : Sw 1 = {w | neutral w} := by
  ext w
  refine ⟨fun h => h.1,fun h => ⟨h,fun _ => 0,0,?_⟩⟩
  simpa [rise_zero w h] using unrestricted w 0

theorem all_isCat : IsCat {w | neutral w} := Sw_one ▸ sectorCat 1

end OMA.S_arxiv_1904_12647.U

namespace OMA.S_arxiv_1904_12647.U

private lemma wire0 : ([(0,true),(1,true),(2,true),(3,true),(3,false),(0,false),(1,false),(2,false)] : W) ∈ Sw 2 := by
  refine ⟨by unfold neutral; decide, fun i => (i : ℤ), 0, ?_⟩
  simp only [walks]
  decide

private lemma wire1 : ([(4,true),(5,true),(6,true),(7,true),(4,false),(6,false),(5,false),(7,false)] : W) ∈ Sw 3 := by
  refine ⟨by unfold neutral; decide, fun i => (i : ℤ) - 4, 0, ?_⟩
  simp only [walks]
  decide

private lemma wire2 : ([(8,true),(9,true),(10,true),(11,true),(11,false),(8,false),(9,false),(10,false)] : W) ∈ Sw 2 := by
  refine ⟨by unfold neutral; decide, fun i => (i : ℤ) - 8, 0, ?_⟩
  simp only [walks]
  decide


/-- Join the two neighboring wires at the seam after u. -/
private lemma plug {E : Set W} (h : IsCat E) (u : W) {v : W} {i j : ℕ}
    (hp : u ++ (i,false)::(j,true)::v ∈ E) :
    rename (fuse i j) u ++ rename (fuse i j) v ∈ E := by
  have ht := h.rotate (u := u) (v := (i,false)::(j,true)::v) hp
  have hr := h.erase i j false (w := v ++ u) ht
  rw [show rename (fuse i j) (v ++ u) =
    rename (fuse i j) v ++ rename (fuse i j) u by simp [rename]] at hr
  exact h.rotate hr

/-- In four wires the transpositions (0 2) and (0 3) are permitted
modulo 2 and 3, respectively. Their conjugate crosses the last two
wires. Erase the two straight wires by turning the diagram. -/
lemma crossing_pp {E : Set W} (h : IsCat E) (h2 : Sw 2 ⊆ E) (h3 : Sw 3 ⊆ E) :
    ([(2,true),(3,true),(2,false),(3,false)] : W) ∈ E := by
  let u : W := [(0,true),(1,true),(2,true),(3,true)]
  have p := h.tensor (h2 wire0) (h3 wire1) (by unfold neutral; decide)
  have p := plug h (u ++ [(3,false),(0,false),(1,false)]) p
  have p := plug h (u ++ [(3,false),(0,false)]) p
  have p := plug h (u ++ [(3,false)]) p
  have p := plug h u p
  change [(0,true),(1,true),(2,true),(3,true),(2,false),(0,false),(1,false),(3,false)] ∈ E at p
  have q := h.tensor p (h2 wire2) (by unfold neutral; decide)
  have q := plug h (u ++ [(2,false),(0,false),(1,false)]) q
  have q := plug h (u ++ [(2,false),(0,false)]) q
  have q := plug h (u ++ [(2,false)]) q
  have q := plug h u q
  change u ++ [(2,false),(3,false),(1,false),(0,false)] ∈ E at q
  have q := h.rotate (u := u ++ [(2,false),(3,false),(1,false)]) q
  have q := h.erase 0 0 false q
  have q := h.rotate (u := [(1,true),(2,true),(3,true),(2,false),(3,false)]) q
  exact h.erase 1 1 false q

end OMA.S_arxiv_1904_12647.U

namespace OMA.S_arxiv_1904_12647.U

def Across (E : Set W) :=
  ∀ i j : ℕ, i ≠ j → ∀ a b : Bool, [(i,a),(j,b),(i,!a),(j,!b)] ∈ E

private lemma all_colors {E : Set W} (h : IsCat E)
    (h0 : [(2,true),(3,true),(2,false),(3,false)] ∈ E) : Across E := by
  have same (i j : ℕ) (hij : i ≠ j) : [(i,true),(j,true),(i,false),(j,false)] ∈ E := by
    have hn : neutral [(i,true),(j,true),(i,false),(j,false)] := by
      rw [neutral_iff]
      intro k
      by_cases he : i = k
      · subst k
        simp [hij.symm]
      by_cases hf : j = k
      · subst k
        simp [hij]
      simp [he, hf]
    exact h.relabel (fun k => if k = 2 then i else j) h0 hn
  intro i j hij a b
  cases a <;> cases b
  · exact h.rotate (u := [(i,true),(j,true)]) (v := [(i,false),(j,false)]) (same i j hij)
  · exact h.rotate (u := [(j,true),(i,true),(j,false)]) (v := [(i,false)]) (same j i hij.symm)
  · exact h.rotate (u := [(j,true)]) (v := [(i,true),(j,false),(i,false)]) (same j i hij.symm)
  · exact same i j hij

private lemma bound_word (w : W) : ∃ m : ℕ, ∀ a ∈ w, a.1 < m := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons a w ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max m (a.1+1),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact lt_of_lt_of_le (hm b hb) (le_max_left _ _)

private lemma append_bound {m : ℕ} {u v : W} (hu : neutral u) (hv : neutral v)
    (hm : ∀ a ∈ u, a.1 < m) (hn : ∀ a ∈ v, m ≤ a.1) : neutral (u ++ v) := by
  rw [neutral_iff] at hu hv ⊢
  intro i
  simp only [List.count_append, ← (hu i).1, ← (hv i).1, true_and]
  by_cases h : i < m
  · rw [List.count_eq_zero_of_not_mem (show (i,true) ∉ v from
      fun he => (not_le.mpr h) (hn _ he)), Nat.add_zero]
    exact (hu i).2
  · rw [List.count_eq_zero_of_not_mem (show (i,true) ∉ u from
      fun he => h (hm _ he)), Nat.zero_add]
    exact (hv i).2

private lemma fuse_fresh {m : ℕ} (i : ℕ) {u : W} (hm : ∀ a ∈ u, a.1 < m) :
    rename (fuse i m) u = u := by
  unfold rename
  exact (List.map_congr_left (g := id) (fun a ha => by simp [fuse,(hm a ha).ne])).trans
    (List.map_id _)

private lemma swap_end {E : Set W} (h : IsCat E) (hx : Across E)
    (u : W) (a b : L) (hu : u ++ [a,b] ∈ E) : u ++ [b,a] ∈ E := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  obtain ⟨m,hm⟩ := bound_word (u ++ [(i,s),(j,t)])
  have hi : i < m := hm (i,s) (by simp)
  have hj : j < m := hm (j,t) (by simp)
  have hmu (a) (ha : a ∈ u) : a.1 < m := hm a (by simp [ha])
  have hcr := hx m (m+1) (by omega) (!t) (!s)
  simp only [Bool.not_not] at hcr
  have ht := h.tensor hu hcr (append_bound (h.valid hu) (h.valid hcr) hm (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp))
  have ht' := h.rotate (u := u ++ [(i,s)])
    (v := [(j,t),(m,!t),(m+1,!s),(m,t),(m+1,s)]) (by simpa using ht)
  have he := h.erase j m t (w := [(m+1,!s),(m,t),(m+1,s)] ++ (u ++ [(i,s)])) ht'
  have hfx := fuse_fresh j (m := m) (u := u) hmu
  have he' : [(m+1,!s),(j,t),(m+1,s)] ++ (u ++ [(i,s)]) ∈ E := by
    unfold rename at he hfx
    unfold fuse at hfx
    simpa [hfx,fuse,hi.ne] using he
  have hr := h.rotate (u := [(m+1,!s),(j,t),(m+1,s)] ++ u) (v := [(i,s)])
    (by simpa using he')
  have he2 := h.erase i (m+1) s (w := (j,t)::(m+1,s)::u) hr
  have hfx2 := fuse_fresh i (u := u) (m := m+1) (fun a ha => Nat.lt_succ_of_lt (hmu _ ha))
  have hh : [(j,t),(i,s)] ++ u ∈ E := by
    unfold rename at he2 hfx2
    unfold fuse at hfx2
    simpa [hfx2,fuse, (Nat.lt_succ_of_lt hj).ne] using he2
  exact h.rotate (u := [(j,t),(i,s)]) (v := u) hh

end OMA.S_arxiv_1904_12647.U

namespace OMA.S_arxiv_1904_12647.U

variable {E : Set W}

private lemma swap_inner (h : IsCat E) (hx : Across E)
    (u v : W) (a b : L) (hw : u ++ a::b::v ∈ E) : u ++ b::a::v ∈ E := by
  have ht := h.rotate (u := u) (v := a::b::v) hw
  have hs := h.rotate (u := [a,b]) (v := v ++ u) ht
  have he := swap_end h hx (v ++ u) a b hs
  simpa using h.rotate (u := v) (v := u ++ [b,a]) (by simpa using he)

private lemma member_perm (h : IsCat E) (hx : Across E)
    {w w' : W} (p : w.Perm w') : ∀ u : W, u ++ w ∈ E → u ++ w' ∈ E := by
  induction p with
  | nil => exact fun _ hw => hw
  | cons a p ih =>
    intro u hw
    simpa using ih (u ++ [a]) (by simpa using hw)
  | swap x y v => exact fun u => swap_inner h hx u v y x
  | trans _ _ ih jh => exact fun u hw => jh u (ih u hw)

private lemma normal_word (h : IsCat E) (hx : Across E) (w : W) (hw : neutral w) :
    w ∈ E := by
  match w with
  | [] => exact h.erase 0 0 true (w := []) (h.point 0 true)
  | (i,c)::t =>
    have hmem : (i,!c) ∈ t := by
      have he := (neutral_iff.mp hw i).1
      rw [← List.count_pos_iff]
      cases c
      · change 0 < t.count (i,true)
        simp at he
        omega
      · change 0 < t.count (i,false)
        simp at he
        omega
    obtain ⟨u,v,ht⟩ := List.mem_iff_append.mp hmem
    rw [ht] at hw ⊢
    have hp : ((i,c)::(u ++ (i,!c)::v)).Perm ((i,c)::(i,!c)::(u ++ v)) :=
      List.Perm.cons _ List.perm_middle
    have hwhole : neutral ((i,c)::(i,!c)::(u ++ v)) := by
      rw [neutral_iff] at hw ⊢
      intro k
      rw [← hp.count_eq, ← hp.count_eq]
      exact hw k
    have hrest : neutral (u ++ v) := by
      rw [neutral_iff] at hwhole ⊢
      intro k
      have hq := hwhole k
      by_cases hik : i = k
      · subst k
        cases c <;> simp at hq ⊢ <;> omega
      · simpa [hik] using hq
    have hr := normal_word h hx (u ++ v) hrest
    have ht := h.tensor (h.point i c) hr hwhole
    exact member_perm h hx hp.symm [] ht
termination_by w.length
decreasing_by simp [ht]; omega

end OMA.S_arxiv_1904_12647.U

namespace OMA.S_arxiv_1904_12647.U

theorem obstruction :
    ∃ C D : Set W, IsCat C ∧ IsCat D ∧ C ≠ {w | neutral w} ∧ D ≠ {w | neutral w} ∧
      ∀ E, IsCat E → C ⊆ E → D ⊆ E → E = {w | neutral w} := by
  obtain ⟨h2,n2⟩ := proper 2 (by decide)
  obtain ⟨h3,n3⟩ := proper 3 (by decide)
  refine ⟨Sw 2, Sw 3, h2, h3, n2, n3, ?_⟩
  intro E h a b
  have hx := all_colors h (crossing_pp h a b)
  exact Set.Subset.antisymm (fun _ hm => h.valid hm) (fun w hw => normal_word h hx w hw)

end OMA.S_arxiv_1904_12647.U

open OMA.S_arxiv_1904_12647

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_12647.main) := by
  rintro ⟨F,G,hF,hG,anti,_,eF,eG⟩
  obtain ⟨A,B,hA,hB,nA,nB,span⟩ := U.obstruction
  obtain ⟨cA,iA⟩ := hG A hA
  obtain ⟨cB,iB⟩ := hG B hB
  obtain ⟨c,n⟩ := H.common cA cB
    (fun e => nA (iA.symm.trans ((congrArg F e).trans eF)))
    (fun e => nB (iB.symm.trans ((congrArg F e).trans eF)))
  obtain ⟨v,i⟩ := hF _ c
  have e := span _ v
    (by simpa [iA] using anti _ _ c cA Set.inter_subset_left)
    (by simpa [iB] using anti _ _ c cB Set.inter_subset_right)
  exact n (i.symm.trans ((congrArg G e).trans eG))
