import OMAStatements.S_mo_92882
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two clocks for the same binary descriptions
Credit: @RiverMint78

Mode 0 immediately returns the literal tail. Mode 11 runs the given
interpreter, then doubles a unary counter once per output bit and drains it.
Mode 10 decodes a run of r zeroes, a separator and a nonempty suffix y into
2r+1 zeroes followed by a one and y. It cannot return a bare marker.

The first machine delays mode 10 as well. For long enough outputs it has
only literal descriptions within the time bound. The second runs that mode
immediately, so a bare marker needs a literal but all its short extensions
have cheaper descriptions. All times below count actual stack transitions
and tests, including the doubling routine.
-/

namespace OMA.S_mo_92882

theorem uniqueRun {M : Machine} {s t u : Store} {i j : ℕ}
    (h : Run M s t i) (h' : Run M s u j) : t = u ∧ i = j := by
  induction h generalizing u j with
  | act => cases h'; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h' with
    | seq ha hb =>
      obtain ⟨rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl⟩
  | yes hg _ ih =>
    cases h' with
    | yes _ ha =>
      obtain ⟨rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl⟩
    | no hg' => simp [hg] at hg'
  | no hg _ ih =>
    cases h' with
    | yes hg' => simp [hg] at hg'
    | no _ ha =>
      obtain ⟨rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl⟩
  | stop hg =>
    cases h' with
    | stop => exact ⟨rfl, rfl⟩
    | more hg' => simp [hg] at hg'
  | more hg _ _ ih₁ ih₂ =>
    cases h' with
    | stop hg' => simp [hg] at hg'
    | more _ ha hb =>
      obtain ⟨rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl⟩

abbrev keep : Option Word := some []

def clearB : Machine :=
  .loop (fun h => h.b.isSome) (.act fun _ => ⟨keep, none, keep, keep⟩)

def clearC : Machine :=
  .loop (fun h => h.c.isSome) (.act fun _ => ⟨keep, keep, none, keep⟩)

def clearD : Machine :=
  .loop (fun h => h.d.isSome) (.act fun _ => ⟨keep, keep, keep, none⟩)

lemma runB (a b c d : Word) : ∃ i, Run clearB ⟨a,b,c,d⟩ ⟨a,[],c,d⟩ i := by
  induction b with
  | nil => exact ⟨_, .stop rfl⟩
  | cons x b ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨_, .more rfl (.act _ _) hi⟩

lemma runC (a b c d : Word) : ∃ i, Run clearC ⟨a,b,c,d⟩ ⟨a,b,[],d⟩ i ∧ c.length ≤ i := by
  induction c with
  | nil => exact ⟨_, .stop rfl, Nat.zero_le _⟩
  | cons x c ih =>
    obtain ⟨i,hi,hle⟩ := ih
    exact ⟨_, .more rfl (.act _ _) hi, by simp only [List.length_cons]; omega⟩

lemma runD (a b c d : Word) : ∃ i, Run clearD ⟨a,b,c,d⟩ ⟨a,b,c,[]⟩ i := by
  induction d with
  | nil => exact ⟨_, .stop rfl⟩
  | cons x d ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨_, .more rfl (.act _ _) hi⟩

/-- Each pass doubles the unary counter. -/
def expandC : Machine :=
  .loop (fun h => h.c.isSome) (.act fun _ => ⟨keep, keep, none, some [false,false]⟩)

def refillC : Machine :=
  .loop (fun h => h.d.isSome) (.act fun _ => ⟨keep, keep, some [false], none⟩)

lemma expand_spec (a b c d : Word) :
    ∃ i d', Run expandC ⟨a,b,c,d⟩ ⟨a,b,[],d'⟩ i ∧ d'.length = 2*c.length + d.length := by
  induction c generalizing d with
  | nil => exact ⟨_, d, .stop rfl, by simp⟩
  | cons x c ih =>
    obtain ⟨i,d',hi,hle⟩ := ih (false :: false :: d)
    exact ⟨_, d', .more rfl (.act _ _) hi, by simp only [List.length_cons] at *; omega⟩

lemma refill_spec (a b c d : Word) :
    ∃ i c', Run refillC ⟨a,b,c,d⟩ ⟨a,b,c',[]⟩ i ∧ c'.length = c.length + d.length := by
  induction d generalizing c with
  | nil => exact ⟨_, c, .stop rfl, by simp⟩
  | cons x d ih =>
    obtain ⟨i,c',hi,hle⟩ := ih (false :: c)
    exact ⟨_, c', .more rfl (.act _ _) hi, by simp only [List.length_cons] at *; omega⟩

def countBits : Machine :=
  .loop (fun h => h.a.isSome)
    (.seq (.act fun h => ⟨none, some [h.a.getD false], keep, keep⟩)
      (.seq expandC refillC))

lemma count_spec (a b c : Word) :
    ∃ i c', Run countBits ⟨a,b,c,[]⟩ ⟨[],a.reverse ++ b,c',[]⟩ i ∧
      c'.length = 2 ^ a.length * c.length := by
  induction a generalizing b c with
  | nil => exact ⟨_, c, .stop rfl, by simp⟩
  | cons x a ih =>
    obtain ⟨i,d,hi,hd⟩ := expand_spec a (x :: b) c []
    obtain ⟨j,e,hj,he⟩ := refill_spec a (x :: b) [] d
    obtain ⟨k,c',hk,hc⟩ := ih (x :: b) e
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ⟨_, c', .more rfl (.seq (.act _ _) (.seq hi hj)) hk, ?_⟩
    simp only [hc, he, hd, List.length_nil, List.length_cons, pow_succ]
    ring

def restore : Machine :=
  .loop (fun h => h.b.isSome)
    (.act fun h => ⟨some [h.b.getD false], none, keep, keep⟩)

lemma restore_spec (a b : Word) :
    ∃ i, Run restore ⟨a,b,[],[]⟩ (start (b.reverse ++ a)) i := by
  induction b generalizing a with
  | nil => exact ⟨_, .stop rfl⟩
  | cons x b ih =>
    obtain ⟨i,hi⟩ := ih (x :: a)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨_, .more rfl (.act _ _) hi⟩

/-- Keep the output while making at least one transition per counter symbol. -/
def delay : Machine :=
  .seq clearB (.seq clearC (.seq clearD
    (.seq (.act fun _ => ⟨keep,keep,some [false],keep⟩)
      (.seq countBits (.seq clearC restore)))))

lemma delay_spec (s : Store) : ∃ i, Run delay s (start s.a) i ∧ 2 ^ s.a.length ≤ i := by
  obtain ⟨i,hi⟩ := runB s.a s.b s.c s.d
  obtain ⟨j,hj,_⟩ := runC s.a [] s.c s.d
  obtain ⟨k,hk⟩ := runD s.a [] [] s.d
  obtain ⟨l,c,hl,hc⟩ := count_spec s.a [] [false]
  obtain ⟨m,hm,hge⟩ := runC [] (s.a.reverse ++ []) c []
  obtain ⟨n,hn⟩ := restore_spec [] (s.a.reverse ++ [])
  simp only [List.append_nil, List.reverse_reverse] at hn hm hl
  simp only [List.length_cons, List.length_nil] at hc
  refine ⟨_, .seq hi (.seq hj (.seq hk (.seq (.act _ _) (.seq hl (.seq hm hn))))), ?_⟩
  omega

def Trace (M : Machine) (p w : Word) (t : ℕ) : Prop :=
  ∃ s, Run M (start p) s t ∧ s.a = w

lemma Trace.toWithin {M : Machine} {p w : Word} {i T : ℕ} (h : Trace M p w i)
    (hle : i ≤ T) : Within M T p w := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s,i,hs,rfl,hle⟩

lemma trace_prints (M : Machine) (p w : Word) : Prints M p w ↔ ∃ t, Trace M p w t := by
  unfold Prints Trace
  exact exists_comm

def idle : Machine := .act fun _ => ⟨keep,keep,keep,keep⟩
def dropBit : Machine := .act fun _ => ⟨none,keep,keep,keep⟩
def firstOne (h : Heads) : Bool := h.a.getD false

def dispatch (L R : Machine) : Machine :=
  .test firstOne (.seq dropBit R) (.seq dropBit L)

lemma dispatch_spec (L R : Machine) (p w : Word) (t : ℕ) :
    Trace (dispatch L R) p w t ↔
      ∃ j, Trace (if p.head?.getD false then R else L) p.tail w j ∧ t = j + 2 := by
  constructor
  · rintro ⟨s,h,hs⟩
    cases h with
    | yes hg hi =>
      change p.head?.getD false = true at hg
      rw [hg, if_pos rfl]
      cases hi with
      | seq hp hq =>
        cases hp
        exact ⟨_, ⟨_,hq,hs⟩, by omega⟩
    | no hg hi =>
      change p.head?.getD false = false at hg
      simp only [hg, Bool.false_eq_true, if_false]
      cases hi with
      | seq hp hq =>
        cases hp
        exact ⟨_, ⟨_,hq,hs⟩, by omega⟩
  · rintro ⟨j,⟨s,h,hs⟩,rfl⟩
    have hj : j+2 = 1+j+1 := by omega
    rw [hj]
    split at h
    · exact ⟨_,.yes (by assumption) (.seq (.act _ _) h),hs⟩
    · refine ⟨_, .no ?_ (.seq (.act _ _) h),hs⟩
      change p.head?.getD false = false
      simp_all

lemma dispatch_prints (L R : Machine) (p w : Word) :
    Prints (dispatch L R) p w ↔ Prints (if p.head?.getD false then R else L) p.tail w := by
  simp only [trace_prints, dispatch_spec]
  exact ⟨fun ⟨_,j,h,_⟩ => ⟨j,h⟩, fun ⟨j,h⟩ => ⟨_,j,h,rfl⟩⟩

def slow (M : Machine) : Machine := .seq M delay

lemma slow_spec {M : Machine} {p w : Word} {i : ℕ} (h : Trace (slow M) p w i) :
    2 ^ w.length ≤ i ∧ Prints M p w := by
  obtain ⟨s,hs,rfl⟩ := h
  cases hs with
  | seq h₁ h₂ =>
    obtain ⟨j,hj,hge⟩ := delay_spec _
    obtain ⟨rfl,rfl⟩ := uniqueRun hj h₂
    exact ⟨hge.trans (Nat.le_add_left _ _), _, _, h₁, rfl⟩

lemma slow_prints (M : Machine) (p w : Word) : Prints (slow M) p w ↔ Prints M p w := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (trace_prints _ _ _).mp h
    exact (slow_spec hi).2
  · rintro ⟨s,t,h,rfl⟩
    obtain ⟨_,hi,_⟩ := delay_spec s
    exact ⟨_, _, .seq h hi, rfl⟩

/-- Count initial zeroes on a scratch stack. -/
def scanZeros : Machine :=
  .loop (fun h => h.a == some false)
    (.act fun _ => ⟨none,some [false],keep,keep⟩)

def emitZeros : Machine :=
  .loop (fun h => h.b.isSome)
    (.act fun _ => ⟨some [false,false],none,keep,keep⟩)

abbrev zeros (r : ℕ) : Word := List.replicate r false

/-- The separator is reinserted only when the suffix is nonempty. -/
def decode : Machine := .seq scanZeros (.seq dropBit
  (.test (fun h => h.a.isSome)
    (.seq (.act fun _ => ⟨some [false,true],keep,keep,keep⟩) emitZeros)
    idle))

lemma scan_spec (r : ℕ) (p b : Word) (hp : p.head? ≠ some false) :
    Run scanZeros ⟨zeros r ++ p,b,[],[]⟩ ⟨p,zeros r ++ b,[],[]⟩ (2*r+1) := by
  induction r generalizing b with
  | zero =>
    simp only [zeros, List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    exact .stop (by simpa [tops] using hp)
  | succ r ih =>
    have he : zeros (r+1) ++ b = zeros r ++ (false :: b) := by
      rw [zeros, zeros, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [he, show 2*(r+1)+1 = 1+(2*r+1)+1 by omega]
    exact .more rfl (.act _ _) (ih (false :: b))

lemma emit_spec (r : ℕ) (p : Word) :
    Run emitZeros ⟨p,zeros r,[],[]⟩ (start (zeros (2*r) ++ p)) (2*r+1) := by
  induction r generalizing p with
  | zero => exact .stop rfl
  | succ r ih =>
    have he : zeros (2*(r+1)) ++ p = zeros (2*r) ++ (false :: false :: p) := by
      rw [Nat.mul_add, Nat.mul_one, zeros, zeros, show 2*r+2 = 2*r+1+1 by rfl,
          List.replicate_succ', List.replicate_succ', List.append_assoc, List.append_assoc]
      rfl
    rw [he, show 2*(r+1)+1 = 1+(2*r+1)+1 by omega]
    exact .more rfl (.act _ _) (ih (false :: false :: p))

def marker (r : ℕ) : Word := zeros (2*r+1) ++ [true]

lemma decode_nonempty (r : ℕ) (p : Word) (hp : p.head? ≠ some false) (ht : p.tail ≠ []) :
    Trace decode (zeros r ++ p) (marker r ++ p.tail) (4*r+5) := by
  have h := scan_spec r p [] hp
  rw [List.append_nil] at h
  have he : marker r ++ p.tail = zeros (2*r) ++ (false :: true :: p.tail) := by
    rw [marker, zeros, zeros, List.replicate_succ', List.append_assoc, List.append_assoc]
    rfl
  rw [he]
  rw [show 4*r+5 = (2*r+1)+(1+((1+(2*r+1))+1)) by omega]
  refine ⟨_, .seq h (.seq (.act _ _) (.yes ?_ (.seq (.act _ _) (emit_spec r _)))), rfl⟩
  change p.tail.head?.isSome = true
  cases htail : p.tail with
  | nil => exact (ht htail).elim
  | cons => rfl

lemma decode_empty (r : ℕ) (p : Word) (hp : p.head? ≠ some false) (ht : p.tail = []) :
    Trace decode (zeros r ++ p) [] (2*r+4) := by
  have h := scan_spec r p [] hp
  rw [List.append_nil] at h
  rw [show 2*r+4 = (2*r+1)+(1+(1+1)) by omega]
  refine ⟨_, .seq h (.seq (.act _ _) (.no ?_ (.act _ _))), ?_⟩
  · change p.tail.head?.isSome = false
    rw [ht]; rfl
  · exact ht

lemma splitZeros (p : Word) : ∃ r q, p = zeros r ++ q ∧ q.head? ≠ some false := by
  induction p with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons b p ih =>
    cases b with
    | true => exact ⟨0, true :: p, rfl, by simp⟩
    | false =>
      obtain ⟨r,q,rfl,hq⟩ := ih
      exact ⟨r+1,q,rfl,hq⟩

lemma marker_ne (r s : ℕ) {y : Word} (hy : y ≠ []) : marker r ++ y ≠ marker s := by
  intro e
  have h := congrArg List.reverse e
  simp [marker, zeros] at h
  have ht : true ∈ (y.reverse ++ true :: List.replicate (2*r+1) false).tail := by
    cases eq : y.reverse with
    | nil => simp [hy] at eq
    | cons b l => simp
  rw [h] at ht
  simp at ht

lemma decode_avoids (s : ℕ) (p : Word) : ¬ Prints decode p (marker s) := by
  rintro ⟨z,i,h,hz⟩
  obtain ⟨r,q,rfl,hq⟩ := splitZeros p
  by_cases ht : q.tail = []
  · obtain ⟨u,hu,he⟩ := decode_empty r q hq ht
    obtain ⟨rfl,rfl⟩ := uniqueRun hu h
    rw [he] at hz
    simp [marker] at hz
  · obtain ⟨u,hu,he⟩ := decode_nonempty r q hq ht
    obtain ⟨rfl,rfl⟩ := uniqueRun hu h
    exact marker_ne r s ht (he.symm.trans hz)

/-- The three modes are literal, auxiliary codec, and reference interpreter. -/
def wrap (V D : Machine) : Machine := dispatch idle (dispatch D (slow V))

lemma literal (V D : Machine) (w : Word) :
    Trace (wrap V D) (false :: w) w 3 := by
  apply (dispatch_spec _ _ _ _ _).mpr
  exact ⟨1,⟨_,.act _ _,rfl⟩,rfl⟩

lemma simulate (V D : Machine) (p w : Word) :
    Prints (wrap V D) (true :: true :: p) w ↔ Prints V p w := by
  rw [wrap, dispatch_prints]
  change Prints (dispatch D (slow V)) (true :: p) w ↔ _
  rw [dispatch_prints]
  exact slow_prints V p w

lemma preserves (V D : Machine) (h : Universal V) : Universal (wrap V D) := by
  intro M
  obtain ⟨p,hp⟩ := h M
  exact ⟨true :: true :: p, fun q w => (simulate V D (p ++ q) w).trans (hp q w)⟩

lemma equal_results (V : Machine) (p w : Word) :
    Prints (wrap V (slow decode)) p w ↔ Prints (wrap V decode) p w := by
  rw [wrap, wrap, dispatch_prints, dispatch_prints]
  split
  · rw [dispatch_prints, dispatch_prints]
    split
    · rfl
    · exact slow_prints _ _ _
  · rfl

/-- If the codec takes at least exponential time on this word, every timely
description of it must be literal. This includes the case of no codec description. -/
lemma exact_literal (V D : Machine) (n : ℕ) (w : Word) (hn : 2 ≤ n) (hw : n ≤ w.length)
    (hd : ∀ p i, Trace D p w i → 2^w.length ≤ i) :
    Complexity (wrap V D) (2^n) w (w.length+1) := by
  have htime : 3 ≤ 2^n := (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨⟨_,(literal V D w).toWithin htime,rfl⟩,?_⟩
  rintro p ⟨s,t,h,he,hle⟩
  have ht : Trace (wrap V D) p w t := ⟨s,h,he⟩
  have hl : 2^n ≤ (2:ℕ)^w.length := Nat.pow_le_pow_right (by decide) hw
  obtain ⟨i,hi,rfl⟩ := (dispatch_spec _ _ _ _ _).mp ht
  split at hi
  · obtain ⟨j,hj,rfl⟩ := (dispatch_spec _ _ _ _ _).mp hi
    have hb : 2^w.length ≤ j := by
      split at hj
      · exact (slow_spec hj).1
      · exact hd _ _ hj
    omega
  · obtain ⟨u,hu,he'⟩ := hi
    cases hu
    change p.tail = w at he'
    rw [← he', List.length_tail] at hw ⊢
    omega

lemma positive_case (V : Machine) (n : ℕ) (hn : 2 ≤ n) (x : Word)
    (hx : n ≤ x.length) : Raises (wrap V (slow decode)) n x := by
  have h (w : Word) (hw : n ≤ w.length) :=
    exact_literal V (slow decode) n w hn hw (fun _ _ h => (slow_spec h).1)
  refine ⟨[false],by simp; omega,_,_,h x hx,h (x ++ [false]) ?_,?_⟩
  · simp; omega
  · simp

lemma compressed (V : Machine) (r : ℕ) (y : Word) (hy : y ≠ []) :
    Trace (wrap V decode) (true :: false :: (zeros r ++ (true :: y)))
      (marker r ++ y) (4*r+9) := by
  apply (dispatch_spec _ _ _ _ _).mpr
  refine ⟨4*r+7,?_,rfl⟩
  change Trace (dispatch decode (slow V)) (false :: (zeros r ++ (true :: y))) _ _
  apply (dispatch_spec _ _ _ _ _).mpr
  exact ⟨4*r+5,decode_nonempty r (true :: y) (by simp) hy,rfl⟩

lemma negative_case (V : Machine) (n r : ℕ) (hn : 2 ≤ n)
    (hr : n ≤ r) (ht : 4*r+9 ≤ 2^n) : ¬ Raises (wrap V decode) n (marker r) := by
  have hm : (marker r).length = 2*r+2 := by simp [marker,zeros, Nat.add_assoc]
  have hk := exact_literal V decode n (marker r) hn (by omega)
    (fun p i h => (decode_avoids r p ((trace_prints _ _ _).mpr ⟨i,h⟩)).elim)
  rintro ⟨y,hy,i,j,hi,hj,hlt⟩
  obtain ⟨q,hq,eq⟩ := hi.1
  have hlo := hk.2 q hq
  by_cases he : y = []
  · rw [he,List.append_nil] at hj
    have := hj.2 q hq
    omega
  · have hhi := hj.2 _ ((compressed V r y he).toWithin ht)
    simp only [zeros,List.length_cons,List.length_append,List.length_replicate] at hhi
    omega

lemma size_lower (n : ℕ) (hn : 2 ≤ n) : n ≤ sizeAt n := by
  have hreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.logb 2 n :=
    (Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hreal)
  exact Nat.le_floor (Real.self_le_rpow_of_one_le (by linarith : (1:ℝ) ≤ n) hlog)

lemma size_power (k : ℕ) : sizeAt (2 ^ k) = 2 ^ (k*k) := by
  unfold sizeAt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one, Real.rpow_natCast, ← pow_mul]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ (k*k))

lemma large_power (k : ℕ) (hk : 8 ≤ k) : k*k+6 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

lemma admissible (N : ℕ) : ∃ k r : ℕ, N ≤ 2^k ∧ 4 ≤ 2^k ∧
    2*r+2 = sizeAt (2^k) ∧ 2^k ≤ r ∧ 4*r+9 ≤ 2^(2^k) := by
  let k := N+8
  have hk : 8 ≤ k := by omega
  have hkn : k < 2^k := Nat.lt_two_pow_self
  have h₁ : k+3 ≤ k*k := by nlinarith
  have h₂ : k*k+6 ≤ 2^k := large_power k hk
  have h₃ : 2^(k+3) ≤ (2:ℕ)^(k*k) := Nat.pow_le_pow_right (by decide) h₁
  have h₄ : 2^(k*k+6) ≤ (2:ℕ)^(2^k) := Nat.pow_le_pow_right (by decide) h₂
  rw [pow_add] at h₃ h₄
  have he : 2^(k*k) = 2^(k*k-1)*2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k*k)]
    rw [pow_succ]
  refine ⟨k,2^(k*k-1)-1,by omega,by omega,?_,?_,?_⟩
  · rw [size_power]; omega
  · omega
  · omega

end OMA.S_mo_92882

open OMA.S_mo_92882

theorem OMA.solution : type_of% @OMA.S_mo_92882.main := by
  intro V
  have counter (N : ℕ) : ∃ k : ℕ, N ≤ 2 ^ k ∧ ∃ x : Word,
      x.length = sizeAt (2 ^ k) ∧ ¬ Raises (wrap V decode) (2 ^ k) x := by
    obtain ⟨k,r,hk,hn,he,hr,ht⟩ := admissible N
    refine ⟨k,hk,marker r,?_,negative_case V _ _ (by omega) hr ht⟩
    simp [marker,zeros,← he,Nat.add_assoc]
  refine ⟨wrap V (slow decode),wrap V decode,simulate V (slow decode),equal_results V,
    fun h => ⟨preserves _ _ h,preserves _ _ h⟩,
    fun w => ⟨(literal _ _ w).toWithin (by decide), (literal _ _ w).toWithin (by decide)⟩,
    ⟨2,?_⟩,?_,counter⟩
  · intro n hn x hx
    exact positive_case V n hn x (hx.symm ▸ size_lower n hn)
  · rintro ⟨N,h⟩
    obtain ⟨k,hk,x,hx,hbad⟩ := counter N
    exact hbad (h _ hk x hx)
