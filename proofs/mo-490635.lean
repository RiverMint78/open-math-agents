import OMAStatements.S_mo_490635

/-!
# Completely branching trees and arithmetic truth

For existence use two elementary pruning arguments. For the arithmetic
question build a single effective open set that every completely branching
tree misses on at least one path, and every arithmetic completely branching
tree meets. Fast growth along a tail makes successive digits reliable
bounds for alternating arithmetic quantifiers. Taking the least available
child once defeats one such bound, which can be detected by comparing with
the bounds on the very next tail.

For related tree dichotomies see A. W. Miller, *Hechler and Laver Trees*,
https://arxiv.org/abs/1204.5198. No determinacy theorem is used here.
-/

open OMA.S_mo_490635
namespace BranchingProof

@[simp] lemma plen (x : ℕ → ℕ) (k : ℕ) : (pref x k).length = k := by
  simp [pref]

@[simp] lemma pzero (x : ℕ → ℕ) : pref x 0 = [] := rfl

lemma psucc (x : ℕ → ℕ) (k : ℕ) :
    pref x (k + 1) = pref x k ++ [x k] := by
  unfold pref
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma ptake (x : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) :
    (pref x m).take k = pref x k := by
  ext i
  simp only [List.getElem?_take, pref, List.getElem?_ofFn]
  by_cases hi : i < k
  · simp [hi, hi.trans_le h]
  · simp [hi]

lemma pget (x : ℕ → ℕ) {k m : ℕ} (h : k < m) :
    (pref x m).getD k 0 = x k := by
  simp [List.getD_eq_getElem?_getD, pref, h]

/-- Any digit selector on finite histories can be followed. -/
lemma play (d : Word → ℕ) : ∃ x : ℕ → ℕ, ∀ k, x k = d (pref x k) := by
  let t : ℕ → Word := Nat.rec [] (fun _ s => s ++ [d s])
  let x := fun k => d (t k)
  have ht : ∀ k, pref x k = t k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [psucc, ih]
  exact ⟨x, fun k => by rw [ht]⟩

/-- Tree induced by a rule with arbitrarily large allowed next digits. -/
def Wide (C : Word → ℕ → Prop) : Prop := ∀ s b, ∃ j ≥ b, C s j

lemma tree (C : Word → ℕ → Prop) (h : Wide C) :
    ∃ T, Branching T ∧ ∀ x, Path T x → ∀ k, C (pref x k) (x k) := by
  let T : Set Word := {s | ∀ i < s.length, C (s.take i) (s.getD i 0)}
  have step (s : Word) (j : ℕ) : s ++ [j] ∈ T ↔ s ∈ T ∧ C s j := by
    constructor
    · intro hsj
      constructor
      · intro i hi
        specialize hsj i (by simp; omega)
        simpa [List.take_append_of_le_length hi.le, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi] using hsj
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl s.length)]
          using hsj s.length (by simp)
    · rintro ⟨hs, hc⟩ i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < s.length
      · simpa [List.take_append_of_le_length hlt.le, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt] using hs i hlt
      · have he : i = s.length := by omega
        subst i
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl s.length)]
          using hc
  refine ⟨T, ⟨?_, fun s j hj => ((step s j).mp hj).1, ?_⟩, ?_⟩
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · intro s hs b
    obtain ⟨j,hj,hc⟩ := h s b
    exact ⟨j,hj,(step s j).mpr ⟨hs,hc⟩⟩
  · intro x hx k
    have hv := hx (k+1)
    rw [psucc] at hv
    exact ((step _ _).mp hv).2

/-!
### Homogeneity without determinacy

At a node s we call a set of paths forceable if sufficiently large moves
(depending on the history) suffice to enter the set. A failure of forceability
propagates to arbitrarily large children. For an open set this gives an entire
infinitely splitting tree avoiding it. A second pruning lets us combine
countably many open requirements.
-/

def Force (s : Word) (A : (ℕ → ℕ) → Prop) : Prop :=
  ∃ B : Word → ℕ, ∀ x, pref x s.length = s →
    (∀ k ≥ s.length, B (pref x k) ≤ x k) → A x

lemma grow {s : Word} {A : (ℕ → ℕ) → Prop} (h : ¬ Force s A) (b : ℕ) :
    ∃ j ≥ b, ¬ Force (s ++ [j]) A := by
  classical
  by_contra! hs
  unfold Force at hs
  choose! B hB using hs
  apply h
  refine ⟨fun t => if t.length = s.length then b else B (t.getD s.length 0) t, ?_⟩
  intro x hx hxB
  have h0 := hxB s.length le_rfl
  simp only [plen, if_true] at h0
  apply hB (x s.length) h0 x
  · simp [psucc, hx]
  · intro k hk
    have lt : s.length < k := by rw [List.length_append, List.length_singleton] at hk; exact hk
    simpa only [plen, if_neg lt.ne', pget x lt] using hxB k lt.le

def Lose (p : Test) (s : Word) : Prop :=
  ∃ C : Word → ℕ → Prop, Wide C ∧ ∀ x, pref x s.length = s →
    (∀ k ≥ s.length, C (pref x k) (x k)) → ¬ Total p x

lemma glue {s : Word} {p : Test} (h : ∀ b, ∃ j ≥ b, Lose p (s ++ [j])) :
    Lose p s := by
  classical
  have aux : ∀ j, ∃ C : Word → ℕ → Prop, Wide C ∧
      (Lose p (s ++ [j]) → ∀ x, pref x (s ++ [j]).length = s ++ [j] →
        (∀ k ≥ (s ++ [j]).length, C (pref x k) (x k)) → ¬ Total p x) := by
    intro j
    by_cases hj : Lose p (s ++ [j])
    · obtain ⟨C,hw,ht⟩ := hj
      exact ⟨C,hw,fun _ => ht⟩
    · exact ⟨fun _ _ => True, fun _ b => ⟨b,le_rfl,trivial⟩,fun h' => (hj h').elim⟩
  choose C hw ht using aux
  refine ⟨fun t j => if t.length = s.length then Lose p (s ++ [j])
            else C (t.getD s.length 0) t j, ?_, ?_⟩
  · intro t b
    by_cases e : t.length = s.length
    · simpa [e] using h b
    · simpa [e] using hw (t.getD s.length 0) t b
  · intro x hx hC
    have h0 := hC s.length le_rfl
    simp only [plen, if_true] at h0
    apply ht (x s.length) h0 x
    · simp [psucc, hx]
    · intro k hk
      have lt : s.length < k := by rw [List.length_append, List.length_singleton] at hk; exact hk
      simpa only [plen, if_neg lt.ne', pget x lt] using hC k lt.le

def Hit (p : Test) (i : ℕ) (x : ℕ → ℕ) := ∃ k w, p (i, pref x k, w)

lemma hit {s : Word} {p : Test} (hs : ¬ Lose p s) (i : ℕ) :
    Force s (Hit p i) := by
  by_contra bad
  apply hs
  refine ⟨fun t j => ¬ Force t (Hit p i) → ¬ Force (t ++ [j]) (Hit p i), ?_, ?_⟩
  · intro t b
    by_cases e : Force t (Hit p i)
    · exact ⟨b,le_rfl,fun f => (f e).elim⟩
    · obtain ⟨j,hj,he⟩ := grow e b
      exact ⟨j,hj,fun _ => he⟩
  · intro x hx hC tot
    have h : ∀ k ≥ s.length, ¬ Force (pref x k) (Hit p i) := by
      intro k hk
      induction k,hk using Nat.le_induction with
      | base => rwa [hx]
      | succ k hk ih => rw [psucc]; exact hC k hk ih
    obtain ⟨k,w,hkw⟩ := tot i
    let m := max k s.length
    apply h m (le_max_right _ _)
    refine ⟨fun _ => 0, fun y hy _ => ⟨k,w,?_⟩⟩
    rw [plen] at hy
    have hkm : k ≤ m := le_max_left _ _
    rw [← ptake y hkm, hy, ptake x hkm]
    exact hkw

lemma upper (f : ℕ → ℕ) (k : ℕ) : ∃ b, ∀ i ≤ k, f i ≤ b := by
  induction k with
  | zero => exact ⟨f 0, by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (f (k+1)), fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with he|hl
    · exact he ▸ le_max_right _ _
    · exact le_trans (hb i (Nat.le_of_lt_succ hl)) (le_max_left _ _)

lemma homogeneous (p : Test) : ∃ T, Branching T ∧ Homogeneous p T := by
  classical
  by_cases h0 : Lose p []
  · obtain ⟨C,hw,ht⟩ := h0
    obtain ⟨T,hT,h⟩ := tree C hw
    exact ⟨T,hT,Or.inr fun x hx => ht x rfl (fun k _ => h x hx k)⟩
  have hp : ∀ s, ¬ Lose p s → ∀ i, Force s (Hit p i) := fun _ => hit
  unfold Force at hp
  choose! B hB using hp
  let C := fun (s : Word) (j : ℕ) =>
    (¬ Lose p s → ¬ Lose p (s ++ [j])) ∧ ∀ i ≤ s.length, B (s.take i) i s ≤ j
  have wide : Wide C := by
    intro s b
    obtain ⟨a,ha⟩ := upper (fun i => B (s.take i) i s) s.length
    by_cases e : Lose p s
    · exact ⟨max a b, le_max_right _ _,
        fun f => (f e).elim, fun i hi => le_trans (ha i hi) (le_max_left _ _)⟩
    have h : ¬ ∀ b', ∃ j ≥ b', Lose p (s ++ [j]) := fun hg => e (glue hg)
    push Not at h
    obtain ⟨c,hc⟩ := h
    exact ⟨max c (max a b), le_trans (le_max_right a b) (le_max_right _ _),
      fun _ => hc _ (le_max_left _ _), fun i hi =>
        le_trans (ha i hi) (le_trans (le_max_left _ _) (le_max_right _ _))⟩
  obtain ⟨T,hT,h⟩ := tree C wide
  refine ⟨T,hT,Or.inl ?_⟩
  intro x hx i
  have hg : ∀ k, ¬ Lose p (pref x k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => rw [psucc]; exact (h x hx k).1 ih
  apply hB (pref x i) (hg i) i x (by rw [plen])
  intro k hk
  rw [plen] at hk
  simpa [ptake x hk] using (h x hx k).2 i (by simpa using hk)

/-!
### A single computable open test

Evaluate an alternating formula with its successive quantifiers bounded by
successive digits of the oracle. Check the result against the same computation
with the bounds shifted one digit. No arithmetic truth predicate is needed in
this test.
-/

open Nat.Partrec (Code)
open Encodable (encode)

def limited (c : Code) : Word → Word → Bool
  | [], u => decide ((c.evaln u.headI (encode u.tail)).isSome = false)
  | b :: bs, u => decide (false ∈ (List.range b).map (fun j => limited c bs (j :: u)))

lemma limited_cons (c : Code) (b : ℕ) (bs u : Word) :
    limited c (b :: bs) u = true ↔ ∃ j < b, ¬ limited c bs (j :: u) = true := by
  simp [limited]

private abbrev Task := Code × Word × Word

private def calls (t : Task) : List Task :=
  (List.range t.2.1.headI).map (fun j => (t.1, t.2.1.tail, j :: t.2.2))

private def combine (t : Task) (vs : List Bool) : Option Bool :=
  some (if t.2.1.length = 0 then
      decide ((t.1.evaln t.2.2.headI (encode t.2.2.tail)).isSome = false)
    else decide (false ∈ vs))

open Primrec in
private lemma calls_pr : Primrec calls := by
  unfold calls
  refine list_map (list_range.comp (list_headI.comp (fst.comp snd))) ?_
  exact ((fst.comp fst).pair ((list_tail.comp (fst.comp (snd.comp fst))).pair
    (list_cons.comp snd (snd.comp (snd.comp fst))))).to₂

open Primrec in
private lemma combine_pr : Primrec₂ combine := by
  have mem : PrimrecPred (fun vs : List Bool => false ∈ vs) :=
    (Primrec.eq.comp Primrec.id (const false)).exists_mem_list.of_eq (by simp)
  unfold combine
  unfold Primrec₂
  refine option_some.comp (Primrec.ite
    (Primrec.eq.comp (list_length.comp (fst.comp (snd.comp fst))) (const 0))
    ?_ (mem.decide.comp snd))
  exact (Primrec.eq.comp (option_isSome.comp (Code.primrec_evaln.comp
    (((list_headI.comp (snd.comp (snd.comp fst))).pair (fst.comp fst)).pair
    (Primrec.encode.comp (list_tail.comp (snd.comp (snd.comp fst))))))) (const false)).decide

open Primrec in
lemma limited_pr : Primrec (fun t : Task => limited t.1 t.2.1 t.2.2) := by
  refine nat_omega_rec' _ (list_length.comp (fst.comp snd)) calls_pr combine_pr ?_ ?_
  · rintro ⟨c, _|⟨b,bs⟩,u⟩ t ht
    · simp [calls, List.headI] at ht
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      simp
  · rintro ⟨c, _|⟨b,bs⟩,u⟩ <;> simp [calls, combine, limited, List.headI, Function.comp_def]

/-- For n+1 quantifiers, compare windows beginning at k and at k+1.
Use the first k digits themselves as the free parameter. -/
def detects (s : Word) (c : Code) (n k : ℕ) : Prop :=
  encode c ≤ k ∧ n ≤ k ∧ k + (n+2) ≤ s.length ∧
  limited c ((s.drop (k+1)).take (n+1)) (s.take k) = true ∧
  ¬ limited c ((s.drop k).take (n+1)) (s.take k) = true

abbrev Witness := Code × ℕ × ℕ

def monitor : Test := fun a =>
  let w := Denumerable.ofNat Witness a.2.2
  detects a.2.1 w.1 w.2.1 w.2.2

open Primrec in
lemma monitor_pr : PrimrecPred monitor := by
  have s := fst.comp (snd (α := ℕ) (β := Word × ℕ))
  have w := (Primrec.ofNat Witness).comp (snd.comp (snd (α := ℕ) (β := Word × ℕ)))
  have c := fst.comp w
  have n := fst.comp (snd.comp w)
  have k := snd.comp (snd.comp w)
  have win {f : ℕ × Word × ℕ → ℕ} (hf : Primrec f) : PrimrecPred (fun a : ℕ × Word × ℕ =>
      limited (Denumerable.ofNat Witness a.2.2).1
        ((a.2.1.drop (f a)).take ((Denumerable.ofNat Witness a.2.2).2.1 + 1))
        (a.2.1.take (Denumerable.ofNat Witness a.2.2).2.2) = true) :=
    Primrec.eq.comp (limited_pr.comp (c.pair
      ((list_take.comp (succ.comp n) (list_drop.comp hf s)).pair (list_take.comp k s))))
      (const true)
  exact (nat_le.comp (Primrec.encode.comp c) k).and ((nat_le.comp n k).and
    ((nat_le.comp (nat_add.comp k (nat_add.comp n (const 2))) (list_length.comp s)).and
      ((win (succ.comp k)).and (win k).not)))

/-!
### Fast tails realize arithmetic truth

After a history s there are finitely many relevant queries. A fast next
digit exceeds a witness to every true one. The parameters for the next
stage include all children of a bounded query.
-/

def cap : Word → ℕ
  | [] => 0
  | a :: t => max a (cap t)

lemma below_cap (s : Word) : ∀ a ∈ s, a ≤ cap s := by
  induction s with
  | nil => simp
  | cons b t ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_max_left _ _
    · exact le_trans (ih a h) (le_max_right _ _)

lemma cap_mono (s : Word) (j : ℕ) : cap s ≤ cap (s ++ [j]) := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons b t ih => exact max_le_max le_rfl ih

def fits (s u : Word) : Prop := u.length ≤ s.length ∧ ∀ a ∈ u, a ≤ cap s

lemma fits_self (s : Word) : fits s s := ⟨le_rfl,below_cap s⟩

lemma fits_more {s u : Word} (h : fits s u) (j : ℕ) : fits (s ++ [j]) u :=
  ⟨le_trans h.1 (by simp),fun a ha => le_trans (h.2 a ha) (cap_mono s j)⟩

lemma fits_cons {s u : Word} {j a : ℕ} (h : fits s u) (ha : a ≤ j) :
    fits (s ++ [j]) (a :: u) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h'
  · exact le_trans ha (below_cap _ _ (by simp))
  · exact (fits_more h j).2 b h'

lemma upper_word (m b : ℕ) (f : Word → ℕ) :
    ∃ B, ∀ u : Word, u.length ≤ m → (∀ a ∈ u, a ≤ b) → f u ≤ B := by
  induction m generalizing f with
  | zero =>
    refine ⟨f [], fun u hu _ => ?_⟩
    simp at hu
    rw [hu]
  | succ m ih =>
    choose g hg using fun a => ih (fun u => f (a :: u))
    obtain ⟨B,hB⟩ := upper g b
    refine ⟨max (f []) B,?_⟩
    rintro (_|⟨a,t⟩) hu hab
    · exact le_max_left _ _
    · exact le_trans (hg a t (by simpa using hu) (fun i hi => hab i (by simp [hi])))
        (le_trans (hB a (hab a (by simp))) (le_max_right _ _))

def Fast (s : Word) (j : ℕ) : Prop :=
  ∀ c : Code, encode c ≤ s.length → ∀ n ≤ s.length, ∀ u, fits s u →
    quant c (n+1) u → ∃ a < j, ¬ quant c n (a :: u)

lemma fast_available (s : Word) : ∃ B, ∀ j ≥ B, Fast s j := by
  classical
  have q : ∀ (c : Code) n u, quant c (n+1) u → ∃ a, ¬ quant c n (a :: u) :=
    by intro c n u; rw [quant]; exact id
  choose! f hf using q
  choose g hg using fun (i n : ℕ) =>
    upper_word s.length (cap s) (f (Denumerable.ofNat Code i) n)
  choose r hr using fun i => upper (g i) s.length
  obtain ⟨b,hb⟩ := upper r s.length
  refine ⟨b+1, ?_⟩
  intro j hj c hc n hn u hu hq
  have h := hg (encode c) n u hu.1 hu.2
  rw [Denumerable.ofNat_encode] at h
  exact ⟨f c n u,lt_of_le_of_lt
    (le_trans h (le_trans (hr (encode c) n hn) (hb (encode c) hc))) hj, hf c n u hq⟩

def window (x : ℕ → ℕ) (k n : ℕ) : Word :=
  List.ofFn (fun i : Fin n => x (k + i.val))

lemma window_succ (x : ℕ → ℕ) (k n : ℕ) :
    window x k (n+1) = x k :: window x (k+1) n := by
  unfold window
  rw [List.ofFn_succ]
  simp [Nat.add_assoc, Nat.add_comm 1]

lemma window_take (x : ℕ → ℕ) {k n m : ℕ} (h : k+n ≤ m) :
    ((pref x m).drop k).take n = window x k n := by
  have e : pref x (k+n) = pref x k ++ window x k n := by
    unfold pref window
    rw [List.ofFn_add]
    rfl
  have w : ((pref x m).take (k+n)).drop k = ((pref x m).drop k).take n := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [← w, ptake x h, e]
  simp

def Quick (x : ℕ → ℕ) (k : ℕ) := ∀ i ≥ k, Fast (pref x i) (x i)

lemma accurate {x : ℕ → ℕ} {c : Code} {k n : ℕ} {u : Word}
    (hq : Quick x k) (hc : encode c ≤ k) (hn : n ≤ k+1) (hu : fits (pref x k) u) :
    limited c (window x k n) u = true ↔ quant c n u := by
  induction n generalizing k u with
  | zero => simp [window, limited, quant]
  | succ n ih =>
    rw [window_succ, limited_cons]
    have recu (j : ℕ) (hj : j < x k) :
        limited c (window x (k+1) n) (j :: u) = true ↔ quant c n (j :: u) := by
      apply ih (fun i hi => hq i (by omega)) (by omega) (by omega)
      rw [psucc]
      exact fits_cons hu hj.le
    constructor
    · rintro ⟨j,hj,he⟩
      rw [quant]
      exact ⟨j,he ∘ (recu j hj).mpr⟩
    · intro h
      obtain ⟨j,hj,he⟩ := hq k le_rfl c (by simpa using hc) n
        (by rw [plen]; omega) u hu h
      exact ⟨j,hj,he ∘ (recu j hj).mp⟩

lemma guided {T : Set Word} (hT : Branching T) (D : Word → ℕ → Prop)
    (hD : ∀ s ∈ T, ∃ j, s ++ [j] ∈ T ∧ D s j) :
    ∃ x, Path T x ∧ ∀ k, D (pref x k) (x k) := by
  classical
  choose! d hd using hD
  obtain ⟨x,hx⟩ := play d
  have path : Path T x := by
    intro k
    induction k with
    | zero => exact hT.1
    | succ k ih => rw [psucc,hx k]; exact (hd _ ih).1
  exact ⟨x,path,fun k => by rw [hx k]; exact (hd _ (path k)).2⟩

lemma next_fast {T : Set Word} (hT : Branching T) (s : Word) (hs : s ∈ T) :
    ∃ j, s ++ [j] ∈ T ∧ Fast s j := by
  obtain ⟨b,hb⟩ := fast_available s
  obtain ⟨j,hj,ht⟩ := hT.2.2 s hs b
  exact ⟨j,ht,hb j hj⟩

/-- Every completely branching tree has a path with no discrepancies. -/
lemma misses {T : Set Word} (hT : Branching T) : ∃ x, Path T x ∧ ¬ Total monitor x := by
  obtain ⟨x,hx,hf⟩ := guided hT Fast (next_fast hT)
  refine ⟨x,hx,?_⟩
  intro ht
  obtain ⟨m,w,hw⟩ := ht 0
  unfold monitor at hw
  generalize Denumerable.ofNat Witness w = z at hw
  obtain ⟨c,n,k⟩ := z
  change detects (pref x m) c n k at hw
  obtain ⟨hc,hn,hm,h1,h0⟩ := hw
  rw [plen] at hm
  rw [window_take x (by omega),ptake x (by omega)] at h0 h1
  have hfit := fits_self (pref x k)
  apply h0
  apply (accurate (fun i _ => hf i) hc (by omega) hfit).mpr
  refine (accurate (fun i _ => hf i) (k := k+1) (by omega) (by omega) ?_).mp h1
  rw [psucc]
  exact fits_more hfit _

/-- At the chosen position, take the least available successor, and then
go back to taking fast successors. -/
lemma least_at {T : Set Word} (hT : Branching T) (k : ℕ) :
    ∃ x, Path T x ∧ Quick x (k+1) ∧ ∀ j < x k, pref x k ++ [j] ∉ T := by
  classical
  let D := fun (s : Word) (i : ℕ) =>
    (s.length = k → ∀ j < i, s ++ [j] ∉ T) ∧ (k < s.length → Fast s i)
  have hD : ∀ s ∈ T, ∃ j, s ++ [j] ∈ T ∧ D s j := by
    intro s hs
    by_cases e : s.length = k
    · have h : ∃ j, s ++ [j] ∈ T := by
        obtain ⟨j,_,hj⟩ := hT.2.2 s hs 0
        exact ⟨j,hj⟩
      exact ⟨Nat.find h,Nat.find_spec h,fun _ _ hj => Nat.find_min h hj,
        fun he => (he.ne e.symm).elim⟩
    · obtain ⟨j,ht,hf⟩ := next_fast hT s hs
      exact ⟨j,ht,fun he => (e he).elim,fun _ => hf⟩
  obtain ⟨x,hx,hd⟩ := guided hT D hD
  exact ⟨x,hx,fun i hi => (hd i).2 (by rw [plen]; exact hi),(hd k).1 (plen _ _)⟩

/-- The query asking whether the current node has a child has true
unbounded value. The unshifted bounds miss all witnesses, whereas the
shifted bounds are accurate. -/
lemma detects_arithmetic {T : Set Word} (hT : Branching T) (ha : Arithmetic T) :
    ∃ x, Path T x ∧ Total monitor x := by
  obtain ⟨c,n,ht⟩ := ha
  let k := encode c + n
  have hc : encode c ≤ k := Nat.le_add_right _ _
  have hn : n ≤ k := Nat.le_add_left _ _
  obtain ⟨x,hx,hq,hmin⟩ := least_at hT k
  have fit := fits_self (pref x k)
  have shift : limited c (window x (k+1) (n+1)) (pref x k) = true := by
    have hfit : fits (pref x (k+1)) (pref x k) := by rw [psucc]; exact fits_more fit _
    apply (accurate hq (by omega) (by omega) hfit).mpr
    rw [quant]
    refine ⟨x k, (ht _ _).mp ?_⟩
    rw [← psucc]
    exact hx _
  have miss : ¬ limited c (window x k (n+1)) (pref x k) = true := by
    rw [window_succ, limited_cons]
    rintro ⟨j,hj,h⟩
    apply hmin j hj
    apply (ht _ _).mpr
    refine h ∘ (accurate hq (by omega) (by omega) ?_).mpr
    rw [psucc]
    exact fits_cons fit hj.le
  refine ⟨x,hx,fun _ => ⟨k + (n+2), encode ((c,n,k) : Witness),?_⟩⟩
  unfold monitor
  simp only [Denumerable.ofNat_encode]
  refine ⟨hc,hn,by rw [plen],?_,?_⟩
  · rw [window_take x (by omega),ptake x (by omega)]
    exact shift
  · rw [window_take x (by omega),ptake x (by omega)]
    exact miss

end BranchingProof

open BranchingProof in
theorem OMA.solution : type_of% @OMA.S_mo_490635.main := by
  refine ⟨fun p _ => homogeneous p, ?_⟩
  intro h
  obtain ⟨T,hT,hh,ha⟩ := h monitor monitor_pr
  rcases hh with h | h
  · obtain ⟨x,hx,hmiss⟩ := misses hT
    exact hmiss (h x hx)
  · obtain ⟨x,hx,hhit⟩ := detects_arithmetic hT ha
    exact h x hx hhit
