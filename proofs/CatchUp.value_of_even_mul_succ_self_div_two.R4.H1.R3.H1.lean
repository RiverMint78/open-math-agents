import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R3

/-! # Catch-Up on a punctured interval

We prove non-loss for every deficit d ≥ 13N/25 + 4h + 7 up to N whenever
at most h cards are missing from 1..N. No parity or bound on h is assumed.

The earlier 9N/17 + 4h + 9 band in @louis-co's PR #208927 motivated this
improvement. We use a different potential: if t measures the increase from a
fixed anchor, charge all small cards ever removed to (4t² − t)/3. A long
jump admits a complementary pair by a weight count. On short jumps only the
larger card of a fresh pair needs to clear the gap, and the choice can be
made after seeing the opponent's partial reply. The new potential bounds
every block removed below the moving deficit by 7N/20. -/

open CatchUp

namespace CatchUpDense

/- The basic game identities and exchanges up to exact_sum_gt are taken from
reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean
(PR #121044, crediting @louis-co, #117541). The adaptive exchange below modifies
its gap_coupling to allow a new asymmetric pair after seeing the reply. -/

/- ### Self-contained helper lemmas on `valueAux` and `Outcome.best` -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L32-L69 (via LTS Wiki)
lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L71-L77 (via LTS Wiki)
lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L79-L86 (via LTS Wiki)
lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L88-L92 (via LTS Wiki)
lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L94-L101 (via LTS Wiki)
lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L103-L107 (via LTS Wiki)
lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L109-L110 (via LTS Wiki)
lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L112-L113 (via LTS Wiki)
lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]

/- ### Move primitives (state value `valueAux S 0 d false`) -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L119-L144 (via LTS Wiki)
lemma loss_underpick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hlt : x < d) :
    valueAux (S.erase x) 0 (d - x) false = .loss := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  simp only [hne, ↓reduceIte] at hL
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · rw [valueAux]
    by_cases hE : S.erase x = ∅
    · simp only [hE, ↓reduceIte]
      have hgt : d - x > 0 := by omega
      simp [hgt]
    · simp only [hE, ↓reduceIte]
      have hsum' : 0 + (S.erase x).sum (fun y => y) < d - x := by
        have hadd := Finset.add_sum_erase S (fun y => y) hx
        omega
      simp only [hsum', ↓reduceIte]
  · simp only [hsum, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
    have hout := hL _ (List.mem_map_of_mem hmem)
    simp only [Bool.false_eq_true, ↓reduceIte] at hout
    have hnotge : ¬ (0 + x ≥ d) := by omega
    simp only [hnotge, ↓reduceIte] at hout
    rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
    simpa using hout

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L146-L168 (via LTS Wiki)
lemma loss_underpick_set {S U : Finset ℕ} {d : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : U ⊆ S) (hlt : U.sum id < d) :
    valueAux (S \ U) 0 (d - U.sum id) false = .loss := by
  induction U using Finset.induction_on generalizing S d with
  | empty =>
    simpa using hL
  | @insert x U' hxU' ih =>
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x U')
    have hsum_ins : (insert x U').sum id = x + U'.sum id := Finset.sum_insert hxU'
    have hxlt : x < d := by omega
    have hL1 : valueAux (S.erase x) 0 (d - x) false = .loss := loss_underpick hL hxS hxlt
    have hsub' : U' ⊆ S.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hxU' (h ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
    have hlt' : U'.sum id < d - x := by omega
    have hL2 := ih hL1 hsub' hlt'
    have hset : (S.erase x) \ U' = S \ insert x U' := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hdiff : d - x - U'.sum id = d - (insert x U').sum id := by omega
    rw [hset, hdiff] at hL2
    exact hL2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L170-L187 (via LTS Wiki)
lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map_of_mem hmem)
  simp only [Bool.false_eq_true, ↓reduceIte] at hout
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L189-L206 (via LTS Wiki)
lemma win_of_catch_pick_loss {S : Finset ℕ} {d x : ℕ}
    (hx : x ∈ S) (hge : d ≤ x) (hL : valueAux (S.erase x) 0 (x - d) false = .loss) :
    valueAux S 0 d false = .win := by
  rw [valueAux]
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt]
  rw [best_eq_win_iff]
  apply List.mem_map.mpr
  refine ⟨⟨x, hx⟩, by simp, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_win_iff]
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false]
  simpa using hL

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L208-L228 (via LTS Wiki)
lemma loss_completed_turn {S A : Finset ℕ} {d z : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : A ⊆ S) (hz : z ∈ A)
    (hge : d ≤ A.sum id) (hlt : (A.erase z).sum id < d) :
    valueAux (S \ A) 0 (A.sum id - d) false = .win := by
  have hPsub : A.erase z ⊆ S := Finset.Subset.trans (Finset.erase_subset z A) hsub
  have hL1 : valueAux (S \ A.erase z) 0 (d - (A.erase z).sum id) false = .loss :=
    loss_underpick_set hL hPsub hlt
  have hzmem : z ∈ S \ A.erase z :=
    Finset.mem_sdiff.mpr ⟨hsub hz, Finset.notMem_erase z A⟩
  have hsumA : z + (A.erase z).sum id = A.sum id := Finset.add_sum_erase A id hz
  have hzge : d - (A.erase z).sum id ≤ z := by omega
  have hW := loss_catch_pick hL1 hzmem hzge
  have hset : (S \ A.erase z).erase z = S \ A := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    by_cases hyz : y = z
    · subst hyz; simp [hz]
    · simp [hyz]
  have hdiff : z - (d - (A.erase z).sum id) = A.sum id - d := by omega
  rw [hset, hdiff] at hW
  exact hW

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L230-L282 (via LTS Wiki)
lemma exists_winning_turn_of_win (S : Finset ℕ) :
    ∀ {d : ℕ}, 0 < d → valueAux S 0 d false = .win →
      ∃ Y ⊆ S, ∃ z ∈ Y, d ≤ Y.sum id ∧ (Y.erase z).sum id < d ∧
        valueAux (S \ Y) 0 (Y.sum id - d) false = .loss := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro d hd hW
    rw [valueAux] at hW
    by_cases hE : S = ∅
    · simp only [hE, ↓reduceIte] at hW
      have hgt : d > 0 := hd
      simp [hgt] at hW
    · simp only [hE, ↓reduceIte] at hW
      by_cases hsum : 0 + S.sum (fun y => y) < d
      · simp only [hsum, ↓reduceIte] at hW
        exact Outcome.noConfusion hW
      · simp only [hsum, ↓reduceIte] at hW
        rw [best_eq_win_iff] at hW
        rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hout⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hout
        by_cases hge : 0 + x ≥ d
        · simp only [hge, ↓reduceIte, neg_eq_win_iff] at hout
          rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
          refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, x, Finset.mem_singleton_self x,
            by simpa using hge, by simp [hd], ?_⟩
          have hset : S \ {x} = S.erase x := Finset.sdiff_singleton_eq_erase x S
          rw [hset]
          simpa using hout
        · simp only [hge, ↓reduceIte] at hout
          rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
          have hlt : x < d := by omega
          have hW' : valueAux (S.erase x) 0 (d - x) false = .win := by simpa using hout
          rcases ih (S.erase x) (Finset.erase_ssubset hx) (by omega) hW' with
            ⟨Y', hY'sub, z, hzY', hY'ge, hY'lt, hY'L⟩
          have hxY' : x ∉ Y' := fun h => (Finset.mem_erase.mp (hY'sub h)).1 rfl
          have hxz : x ≠ z := fun h => hxY' (h ▸ hzY')
          refine ⟨insert x Y', Finset.insert_subset hx (Finset.Subset.trans hY'sub (Finset.erase_subset x S)),
            z, Finset.mem_insert_of_mem hzY', ?_, ?_, ?_⟩
          · have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            omega
          · have herase : (insert x Y').erase z = insert x (Y'.erase z) :=
              Finset.erase_insert_of_ne hxz
            have hsum_er : ((insert x Y').erase z).sum id = x + (Y'.erase z).sum id := by
              rw [herase, Finset.sum_insert (fun h => hxY' (Finset.mem_of_mem_erase h))]; rfl
            omega
          · have hset : S \ insert x Y' = (S.erase x) \ Y' := by
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              tauto
            have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            have hdiff : (insert x Y').sum id - d = Y'.sum id - (d - x) := by omega
            rw [hset, hdiff]
            exact hY'L

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L284-L296 (via LTS Wiki)
lemma exists_winning_opening_of_zero_win {S : Finset ℕ} (hW : valueAux S 0 0 false = .win) :
    ∃ w ∈ S, valueAux (S.erase w) 0 w false = .loss := by
  rw [valueAux] at hW
  by_cases hE : S = ∅
  · simp [hE] at hW
  · simp only [hE, ↓reduceIte] at hW
    have hnotlt : ¬ (0 + S.sum (fun y => y) < 0) := by omega
    simp only [hnotlt, ↓reduceIte] at hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨w, hw⟩, _, hout⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ge_iff_le, Nat.zero_le,
      neg_eq_win_iff] at hout
    exact ⟨w, hw, hout⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L298-L314 (via LTS Wiki)
lemma exact_sum_gt {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss) :
    b < w := by
  by_contra hle
  have hne : w ≠ b := (Finset.mem_erase.mp hw).1
  have hwlt : w < b := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hL1 : valueAux (S.erase w) 0 (b - w) false = .loss := loss_underpick hLb hwS hwlt
  have hb' : b ∈ S.erase w := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hW : valueAux ((S.erase w).erase b) 0 (b - (b - w)) false = .win :=
    loss_catch_pick hL1 hb' (by omega)
  have hcomm : (S.erase w).erase b = (S.erase b).erase w := Finset.erase_right_comm
  have hdiff : b - (b - w) = w := by omega
  rw [hcomm, hdiff] at hW
  rw [hLw] at hW
  exact Outcome.noConfusion hW


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean#L323-L452 (via LTS Wiki)
/-- The pair may now depend on the portion P played before b.
Only its larger member needs to exceed w - b. -/
theorem adaptive_gap {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hbw : b < w)
    (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss)
    (hcb : w - b < b)
    (pairs : ∀ P : Finset ℕ, P.sum id < w - b →
      ∃ u, u ∈ ((S.erase b).erase w) \ P ∧ b - u ∈ ((S.erase b).erase w) \ P ∧
        2 * u < b ∧ w - b < b - u) :
    ∃ z ∈ (S.erase b).erase w, b < z ∧ z < w ∧
      ∃ U ⊆ ((S.erase b).erase w).erase z, U.sum id = w - z ∧ U.sum id < w - b := by
  set C : Finset ℕ := (S.erase b).erase w
  set c : ℕ := w - b
  have hc_pos : 0 < c := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hne_wb : w ≠ b := (Finset.mem_erase.mp hw).1
  have hbC : b ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hSw : S.erase w = insert b C := by
    ext x
    simp only [C, Finset.mem_erase, Finset.mem_insert]
    by_cases hxb : x = b
    · subst hxb; simp [hne_wb.symm, hb]
    · simp [hxb]
  have hWc : valueAux (insert b C) 0 c false = .win := by
    have h1 := loss_catch_pick hLb hwS (by omega)
    rw [hSw] at h1
    exact h1
  rcases exists_winning_turn_of_win (insert b C) hc_pos hWc with
    ⟨Y, hYsub, z, hzY, hYge, hYlt, hYL⟩
  by_cases hbY : b ∈ Y
  · -- Case 2: `b ∈ Y`. Since `b > c`, `b` must be the final pick `z`.
    have hbz : b = z := by
      by_contra hne
      have hb_er : b ∈ Y.erase z := Finset.mem_erase.mpr ⟨hne, hbY⟩
      have hble : b ≤ (Y.erase z).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb_er
      omega
    subst hbz
    set P : Finset ℕ := Y.erase b
    have hPsub : P ⊆ C := by
      intro x hx
      have hne : x ≠ b := (Finset.mem_erase.mp hx).1
      have hmem := hYsub (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hPt : P.sum id < c := hYlt
    have hSdiff : insert b C \ Y = C \ P := by
      ext x
      simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxb : x = b
      · subst hxb; simp [hbY, hbC]
      · simp [hxb]
    have hYsum : Y.sum id = b + P.sum id := (Finset.add_sum_erase Y id hbY).symm
    have hLe : valueAux (C \ P) 0 (b + P.sum id - c) false = .loss := by
      rw [hSdiff, hYsum] at hYL
      exact hYL
    have hL2 : valueAux (C \ P) 0 (w - P.sum id) false = .loss :=
      loss_underpick_set hLw hPsub (by omega)

    obtain ⟨u, hu, hv, h2u, ha0_gt⟩ := pairs P hPt
    let a0 := b - u
    let A : Finset ℕ := {u, a0}
    have ha0 : a0 ∈ A := by simp [A]
    have hAsubCP : A ⊆ C \ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rw [Finset.mem_singleton.mp hx']
        exact hv
    have hAsum : A.sum id = b := by
      rw [show A = {u, a0} from rfl, Finset.sum_pair (by dsimp [a0]; omega : u ≠ a0)]
      dsimp [id, a0]
      omega
    change c < a0 at ha0_gt
    have hA_er_lt : (A.erase a0).sum id < b + P.sum id - c := by
      have hadd : a0 + (A.erase a0).sum id = A.sum id := Finset.add_sum_erase A id ha0
      omega
    have hW_cross : valueAux ((C \ P) \ A) 0 (A.sum id - (b + P.sum id - c)) false = .win :=
      loss_completed_turn hLe hAsubCP ha0 (by omega) hA_er_lt
    have hL_cross : valueAux ((C \ P) \ A) 0 ((w - P.sum id) - A.sum id) false = .loss :=
      loss_underpick_set hL2 hAsubCP (by omega)
    have heq_def : A.sum id - (b + P.sum id - c) = (w - P.sum id) - A.sum id := by omega
    rw [heq_def, hL_cross] at hW_cross
    exact Outcome.noConfusion hW_cross
  · -- Case 1: `b ∉ Y`, so `Y ⊆ C`.
    have hYsubC : Y ⊆ C := by
      intro x hx
      have hne : x ≠ b := fun h => hbY (h ▸ hx)
      exact (Finset.mem_insert.mp (hYsub hx)).resolve_left hne
    have hSdiff : insert b C \ Y = insert b (C \ Y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxb : x = b
      · subst hxb; simp [hbY]
      · simp [hxb]
    rw [hSdiff] at hYL
    by_cases hltw : Y.sum id < w
    · -- Subcase 1a: `Y.sum id < w` — underpick `Y` from `V(C, w) = .loss`, then `{b}` wins!
      have hL1 : valueAux (C \ Y) 0 (w - Y.sum id) false = .loss := loss_underpick_set hLw hYsubC hltw
      have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
      have herase_b : (insert b (C \ Y)).erase b = C \ Y := Finset.erase_insert hb_not_CY
      have hW1 : valueAux (insert b (C \ Y)) 0 (Y.sum id - c) false = .win := by
        apply win_of_catch_pick_loss (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [herase_b]
        have hdiff : b - (Y.sum id - c) = w - Y.sum id := by omega
        rw [hdiff]
        exact hL1
      rw [hYL] at hW1
      exact Outcome.noConfusion hW1
    · by_cases hgtw : w < Y.sum id
      · -- Subcase 1b: `w < Y.sum id` — `Y` is a legal completed turn from `(C, w)`, contradicting subsum of `b`!
        have hW1 : valueAux (C \ Y) 0 (Y.sum id - w) false = .win :=
          loss_completed_turn hLw hYsubC hzY (by omega) (by omega)
        have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
        have hL1 : valueAux ((insert b (C \ Y)).erase b) 0 ((Y.sum id - c) - b) false = .loss :=
          loss_underpick hYL (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY] at hL1
        have hdiff : (Y.sum id - c) - b = Y.sum id - w := by omega
        rw [hdiff, hW1] at hL1
        exact Outcome.noConfusion hL1
      · -- Subcase 1c: `Y.sum id = w` — extract `z` and `U = Y.erase z`!
        have hYeq : Y.sum id = w := by omega
        have hzC : z ∈ C := hYsubC hzY
        have hadd : z + (Y.erase z).sum id = w := by
          rw [← hYeq]; exact Finset.add_sum_erase Y id hzY
        have hzb : b < z := by omega
        have hzw : z < w := by
          have hz_ne_w : z ≠ w := (Finset.mem_erase.mp hzC).1
          omega
        refine ⟨z, hzC, hzb, hzw, Y.erase z, ?_, by omega, by omega⟩
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hYsubC (Finset.mem_of_mem_erase hx)⟩

/-- Costs of distinct forbidden numbers larger than s. -/
lemma cost (s : ℕ) (D : Finset ℕ) (hs : ∀ x ∈ D, s < x) :
    D.card * (2 * s + D.card + 1) ≤ 2 * D.sum id := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a D hlt ih =>
    have ha := hs a (Finset.mem_insert_self a D)
    have hs' : ∀ x ∈ D, s < x := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hac : D.card ≤ (Finset.Ioo s a).card := Finset.card_le_card
      (fun x hx => Finset.mem_Ioo.mpr ⟨hs' x hx, hlt x hx⟩)
    rw [Nat.card_Ioo] at hac
    have hsize : s + D.card + 1 ≤ a := by omega
    have hnot : a ∉ D := fun h => (lt_irrefl a) (hlt a h)
    rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot, id_eq]
    nlinarith only [ih hs', hsize]

lemma cost_union (D P : Finset ℕ) :
    (D ∪ P).sum id ≤ D.sum id + P.sum id := by
  have e : (D ∪ P).sum id + (D ∩ P).sum id = D.sum id + P.sum id :=
    Finset.sum_union_inter (s₁ := D) (s₂ := P) (f := id)
  omega

/-- Disjoint complementary pairs, with a cardinality allowance F. -/
lemma pair_free {s L b : ℕ} (F : Finset ℕ)
    (half : 2 * L < b) (size : s + F.card < L) :
    ∃ u : ℕ, s < u ∧ u ≤ L ∧ u ∉ F ∧ b - u ∉ F := by
  by_contra! fail
  let I := Finset.Ioc s L
  let f := fun u => if u ∈ F then u else b - u
  have hf : Set.MapsTo f (I : Set ℕ) (F : Set ℕ) := by
    intro u hu
    have hi := Finset.mem_Ioc.mp hu
    change f u ∈ F
    simp only [f]
    split
    · assumption
    · exact fail u hi.1 hi.2 (by assumption)
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_Ioc.mp hi
    have hj' := Finset.mem_Ioc.mp hj
    simp only [f] at he
    split at he <;> split at he <;> omega
  have h := Finset.card_le_card_of_injOn f hf hinj
  dsimp [I] at h
  rw [Nat.card_Ioc] at h
  omega

/-- The extra forbidden set D is charged by the sum of its elements.
This still guarantees an intact pair even when D has many small elements. -/
lemma pair_weight {s L b n : ℕ} (F D : Finset ℕ)
    (half : 2 * L < b) (size : s + F.card + n ≤ L)
    (budget : 2 * D.sum id < n * (2 * s + n + 1)) :
    ∃ u : ℕ, s < u ∧ u ≤ L ∧ u ∉ F ∧ b - u ∉ F ∧ u ∉ D ∧ b - u ∉ D := by
  let E := D.filter (s < ·)
  have hcost := cost s E (fun x hx => (Finset.mem_filter.mp hx).2)
  have hsum : E.sum id ≤ D.sum id := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hn : E.card < n := by
    by_contra! h
    have hprod := Nat.mul_le_mul h (show 2 * s + n + 1 ≤ 2 * s + E.card + 1 by omega)
    omega
  have hcard := Finset.card_union_le F E
  obtain ⟨u, hu, hu', huF, hvF⟩ := pair_free (s := s) (F ∪ E) half (by omega)
  simp only [Finset.mem_union, E, Finset.mem_filter, not_or] at huF hvF
  exact ⟨u, hu, hu', huF.1, hvF.1, fun h => huF.2 ⟨h,hu⟩, fun h => hvF.2 ⟨h,by omega⟩⟩

/-- At a long jump at least one small card has a complementary catch. -/
lemma jump_budget (t y : ℕ) (hy : 3 * y + t ≤ 4 * t * t) :
    2 * y < (8 * t / 3 + 1 - t) * (2 * 0 + (8 * t / 3 + 1 - t) + 1) := by
  set k := 8 * t / 3 + 1 - t
  have h : 5 * t + 1 ≤ 3 * k := by omega
  have hsq := Nat.mul_le_mul h h
  nlinarith only [hy,hsq,Nat.zero_le t,Nat.zero_le k,Nat.zero_le (t*t)]

/-- For the shorter jumps the small pair member is above t.
The spare two slots absorb the partial reply played before b. -/
lemma short_budget (t y : ℕ) (hy : 3 * y ≤ 4 * t * t + 7 * t) :
    2 * y < (11 * t / 12 + 2) * (2 * t + (11 * t / 12 + 2) + 1) := by
  set k := 11 * t / 12 + 2
  have h : 11 * t + 12 ≤ 12 * k := by omega
  have hprod := Nat.mul_le_mul h (show 35 * t + 24 ≤ 12 * (2 * t + k + 1) by omega)
  nlinarith only [hprod, hy, Nat.zero_le t, Nat.zero_le (t*t)]


/-- Charge one small block of total u to the increase in deficit. -/
lemma update_cost {t t' y u : ℕ} (hy : 3 * y + t ≤ 4 * t * t)
    (hu : 3 * u ≤ 8 * t + 3) (ht : t < t') : 3 * (y + u) + t' ≤ 4 * t' * t' := by
  have h := Nat.mul_le_mul (show t + 1 ≤ t' by omega) (show t + 1 ≤ t' by omega)
  have hx := Nat.mul_le_mul (show t + 1 ≤ t' by omega) (show t ≤ t' - 1 by omega)
  have hsub : (t' - 1) + 1 = t' := by omega
  have hk : t' * (t' - 1) + t' = t' * t' := by
    simpa [mul_add] using congrArg (fun x : ℕ => t' * x) hsub
  nlinarith only [hy,hu,h,hx,hk]

/-- Numerical geometry for the short-step complement when b is below the top band. -/
lemma inner_range {N h a b w t : ℕ}
    (ha : 13 * N + 50 * h + 75 ≤ 25 * a) (ht : b = a + t)
    (hw : w ≤ N) (hb : b ≤ 2 * (7 * N / 20) + 2 * h + 2) :
    let L := t + h + (11 * t / 12 + 2)
    2 * L < b ∧ L < a ∧ L + w < 2 * b := by
  dsimp
  omega

/-- For every possible prepayment P in the adaptive exchange find a fresh
pair in the low part. At the top, all relevant deletions are below the pair.
Elsewhere use the weight of both previous deletions and the prepayment. -/
lemma fresh_pair {N h a b w t : ℕ} {H D C : Finset ℕ}
    (ha : 13 * N + 50 * h + 75 ≤ 25 * a) (ht : b = a + t)
    (hw : w ≤ N) (hbw : b < w) (hshort : w - b ≤ 8 * t / 3 + 1)
    (hH : H.card ≤ h)
    (hD : 3 * D.sum id + t ≤ 4 * t * t)
    (hsmall : ∀ u ∈ D, u ≤ 7 * N / 20)
    (hlow : ∀ x : ℕ, 0 < x → x < a → x ∉ H → x ∉ D → x ∈ C)
    (P : Finset ℕ) (hp : P.sum id < w - b) :
    ∃ u, u ∈ C \ P ∧ b - u ∈ C \ P ∧ 2 * u < b ∧ w - b < b - u := by
  have complete : ∀ u L : ℕ, t < u → u ≤ L → 2 * L < b → L < a → L + w < 2 * b →
      u ∉ H → b - u ∉ H → u ∉ D ∪ P → b - u ∉ D ∪ P →
      ∃ v, v ∈ C \ P ∧ b - v ∈ C \ P ∧ 2 * v < b ∧ w - b < b - v := by
    intro u L hut huL half hLa hLw huH hvH huD hvD
    simp only [Finset.mem_union, not_or] at huD hvD
    exact ⟨u, Finset.mem_sdiff.mpr ⟨hlow u (by omega) (by omega) huH huD.1, huD.2⟩,
      Finset.mem_sdiff.mpr ⟨hlow (b-u) (by omega) (by omega) hvH hvD.1, hvD.2⟩,
      by omega, by omega⟩
  by_cases hb : b ≤ 2 * (7 * N / 20) + 2 * h + 2
  · let n := 11 * t / 12 + 2
    let L := t + h + n
    obtain ⟨half, hLa, hLw⟩ := inner_range ha ht hw hb
    have hbudget : 3 * (D ∪ P).sum id ≤ 4 * t * t + 7 * t := by
      have := cost_union D P
      omega
    obtain ⟨u, hut, huL, huH, hvH, huD, hvD⟩ :=
      pair_weight (s := t) (L := L) (n := n) H (D ∪ P) half
        (by dsimp [L]; omega) (short_budget t _ hbudget)
    exact complete u L hut huL half hLa hLw huH hvH huD hvD
  · let s := max t (7 * N / 20)
    let L := s + h + 1
    have half : 2 * L < b := by dsimp [L,s]; omega
    have hLa : L < a := by dsimp [L,s]; omega
    have hLw : L + w < 2 * b := by dsimp [L,s]; omega
    have clean : ∀ x, s < x → x ∉ D ∪ P := by
      intro x hx hx'
      rcases Finset.mem_union.mp hx' with hd | hp'
      · have := hsmall x hd
        dsimp [s] at hx
        omega
      · have : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp'
        dsimp [s] at hx
        omega
    obtain ⟨u, hu, huL, huH, hvH⟩ := pair_free (s := s) H half (by dsimp [L]; omega)
    exact complete u L (lt_of_le_of_lt (le_max_left _ _) hu) huL half hLa hLw
      huH hvH (clean u hu) (clean (b-u) (by omega))

/-- One step of the descent. A large jump needs only a single low card.
A small jump uses the adaptive exchange. In both cases the entire block
removed below the new deficit costs at most floor(8t/3)+1. -/
lemma extract_block {N h a b w t : ℕ} {H D W S : Finset ℕ}
    (ha : 13 * N + 50 * h + 75 ≤ 25 * a) (ht : b = a + t)
    (hw : w ∈ S.erase b) (hbw : b < w) (hwN : w ≤ N)
    (hbS : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss)
    (hH : H.card ≤ h) (hW : h + W.card ≤ t)
    (hD : 3 * D.sum id + t ≤ 4 * t * t)
    (hsmall : ∀ u ∈ D, u ≤ 7 * N / 20)
    (hlow : ∀ x : ℕ, 0 < x → x < a → x ∉ H → x ∉ D → x ∈ S)
    (hhigh : ∀ x : ℕ, b < x → x ≤ N → x ∉ H → x ∉ W → x ∈ S) :
    let C := (S.erase b).erase w
    ∃ z ∈ C, b < z ∧ z < w ∧ ∃ U ⊆ C.erase z,
      U.sum id = w - z ∧ 3 * U.sum id ≤ 8 * t + 3 := by
  intro C
  have lowC : ∀ x : ℕ, 0 < x → x < a → x ∉ H → x ∉ D → x ∈ C := by
    intro x hx0 hxa hxH hxD
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
      ⟨by omega, hlow x hx0 hxa hxH hxD⟩⟩
  let R := 8 * t / 3 + 1
  by_cases hs : w - b ≤ R
  · obtain ⟨z,hz,hbz,hzw,U,hU,hsum,hlt⟩ :=
      adaptive_gap hbS hLb hw hbw hLw (by omega)
        (fresh_pair ha ht hwN hbw hs hH hD hsmall lowC)
    exact ⟨z,hz,hbz,hzw,U,hU,hsum,by dsimp [R] at hs; omega⟩
  · have hhalf : 2 * R < w := by omega
    have hcard := Finset.card_union_le H W
    have htR : t ≤ R := by dsimp [R]; omega
    obtain ⟨u,hu,huR,huF,hvF,huD,_⟩ :=
      pair_weight (s := 0) (L := R) (n := R - t) (H ∪ W) D hhalf
        (by omega) (jump_budget t _ hD)
    simp only [Finset.mem_union, not_or] at huF hvF
    have huC := lowC u hu (by omega) huF.1 huD
    have hvS := hhigh (w-u) (by omega) (by omega) hvF.1 hvF.2
    have hvC : w-u ∈ C := Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hvS⟩⟩
    refine ⟨w-u,hvC,by omega,by omega,{u},?_,?_,?_⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by omega,huC⟩)
    · rw [Finset.sum_singleton, id_eq]
      omega
    · rw [Finset.sum_singleton, id_eq]
      dsimp [R] at huR
      omega

/-- At a losing member deficit b we can move to a larger losing member
deficit z. D stores all low blocks and W the openers above previous deficits.
The current gap from the fixed anchor a is t. -/
lemma no_chain (N h a : ℕ) (H : Finset ℕ) (hH : H.card ≤ h)
    (ha : 13 * N + 50 * h + 75 ≤ 25 * a) :
    ∀ k : ℕ, ∀ (S D W : Finset ℕ) (b t : ℕ), N - b = k → b = a + t →
      S ⊆ Finset.Icc 1 N → b ∈ S → h + W.card ≤ t →
      3 * D.sum id + t ≤ 4 * t * t →
      (∀ u ∈ D, u ≤ 7 * N / 20) →
      (∀ x : ℕ, 0 < x → x < a → x ∉ H → x ∉ D → x ∈ S) →
      (∀ x : ℕ, b < x → x ≤ N → x ∉ H → x ∉ W → x ∈ S) →
      valueAux S 0 b false ≠ .loss := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S D W b t hk ht hS hbS hW hD hsmall hlow hhigh hLb
    have hW0 := loss_catch_pick hLb hbS (le_refl b)
    rw [Nat.sub_self] at hW0
    obtain ⟨w, hw, hLw⟩ := exists_winning_opening_of_zero_win hW0
    have hbw := exact_sum_gt hbS hLb hw hLw
    have hwN := (Finset.mem_Icc.mp (hS (Finset.mem_of_mem_erase hw))).2
    let C := (S.erase b).erase w
    obtain ⟨z,hz,hbz,hzw,U,hU,hcost,hsize⟩ :=
      extract_block ha ht hw hbw hwN hbS hLb hLw hH hW hD hsmall hlow hhigh
    have hzU : z ∈ C \ U := Finset.mem_sdiff.mpr
      ⟨hz,fun hu => (Finset.mem_erase.mp (hU hu)).1 rfl⟩
    have hbound : ∀ u ∈ U, u ≤ 7 * N / 20 := by
      intro u hu
      have : u ≤ U.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
      omega
    have hstep := loss_underpick_set hLw (Finset.Subset.trans hU (Finset.erase_subset z C))
      (by omega)
    rw [show w - U.sum id = z by omega] at hstep
    have hS' : C \ U ⊆ Finset.Icc 1 N :=
      Finset.Subset.trans Finset.sdiff_subset (Finset.Subset.trans (Finset.erase_subset w _)
        (Finset.Subset.trans (Finset.erase_subset b _) hS))
    refine ih (N - z) (by omega) (C \ U) (D ∪ U) (insert w W) z (z-a)
      rfl (by omega) hS' hzU ?_ ?_ ?_ ?_ ?_ hstep
    · have := Finset.card_insert_le w W
      omega
    · have hupdate := update_cost (t' := z-a) hD hsize (by omega)
      have := cost_union D U
      omega
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (hsmall x) (hbound x)
    · intro x hx hxa hxH hxDU
      simp only [Finset.mem_union, not_or] at hxDU
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hlow x hx hxa hxH hxDU.1⟩⟩,hxDU.2⟩
    · intro x hzx hxN hxH hxW
      simp only [Finset.mem_insert, not_or] at hxW
      have hxU : x ∉ U := fun hu => by have := hbound x hu; omega
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨hxW.1,Finset.mem_erase.mpr ⟨by omega,hhigh x (by omega) hxN hxH hxW.2⟩⟩, hxU⟩

theorem member_bound (N h b : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hH : (Finset.Icc 1 N \ S).card ≤ h)
    (hbS : b ∈ S) (hbig : 13 * N + 75 * h + 75 ≤ 25 * b) :
    valueAux S 0 b false ≠ .loss := by
  have hbN := (Finset.mem_Icc.mp (hS hbS)).2
  let a := b - h
  have ha : 13 * N + 50 * h + 75 ≤ 25 * a := by dsimp [a]; omega
  refine no_chain N h a _ hH ha (N-b) S ∅ ∅ b h rfl
    (by dsimp [a]; omega) hS hbS (by simp) ?_ (by simp) ?_ ?_
  · simp only [Finset.sum_empty, Nat.mul_zero, zero_add]
    by_cases e : h = 0
    · simp [e]
    · simpa using Nat.mul_le_mul (show 1 ≤ 4*h by omega) (le_refl h)
  · intro x hx hxa hxH _
    exact Classical.byContradiction fun h => hxH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr
      ⟨hx, by dsimp [a] at hxa; omega⟩, h⟩)
  · intro x hbx hxN hxH _
    exact Classical.byContradiction fun h => hxH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega, hxN⟩, h⟩)

theorem full_bound (N h d : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hH : (Finset.Icc 1 N \ S).card ≤ h)
    (hdN : d ≤ N) (hbig : 13 * N + 100 * h + 175 ≤ 25 * d) :
    valueAux S 0 d false ≠ .loss := by
  by_cases hd : d ∈ S
  · exact member_bound N h d S hS hH hd (by omega)
  intro hL
  let H := Finset.Icc 1 N \ S
  obtain ⟨u, hu, hu', huH, hvH⟩ := pair_free (s := 0) (L := h+1) (b := d)
    H (by omega) (by dsimp [H]; omega)
  have huS : u ∈ S := by
    by_contra h
    exact huH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hu,by omega⟩,h⟩)
  have hvS : d-u ∈ S := by
    by_contra h
    exact hvH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
  have sub : Finset.Icc 1 N \ S.erase u ⊆ insert u H := by
    intro x hx
    obtain ⟨hxI,hxS⟩ := Finset.mem_sdiff.mp hx
    by_cases e : x = u
    · exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_sdiff.mpr
        ⟨hxI,fun h => hxS (Finset.mem_erase.mpr ⟨e,h⟩)⟩))
  have holes : (Finset.Icc 1 N \ S.erase u).card ≤ h+1 :=
    (Finset.card_le_card sub).trans ((Finset.card_insert_le u H).trans (Nat.add_le_add_right hH 1))
  exact member_bound N (h+1) (d-u) (S.erase u) (Finset.Subset.trans (Finset.erase_subset u S) hS)
    holes (Finset.mem_erase.mpr ⟨by omega,hvS⟩) (by omega) (loss_underpick hL huS (by omega))

end CatchUpDense

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R3.H1 := CatchUpDense.full_bound
