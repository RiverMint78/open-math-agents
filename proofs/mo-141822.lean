import OMAStatements.S_mo_141822
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Arbitrary pairs of raw and powered first-digit sequences
Credit: @RiverMint78

On the logarithm scale, the raw digit d gives the interval
[log d, log (d+1)) modulo one. The power map dilates it by p.
If it covers a whole period, all output digits occur even after a
translation. This handles real exponents at least 22. For unscaled
integer powers, the translation from the raw decade is integral.
In that case the rightmost raw interval never needs a whole period,
and the last obstruction is exactly the transition from 9 to 1.

To obtain a Benford sample use the n equally spaced logarithms i/n.
Every cumulative digit count is a ceiling, so every individual count
has absolute error less than one. These digits can be matched, in order,
to any prescribed sequence of raw digits.
-/

namespace OMA.S_mo_141822

noncomputable section
open Real

private def L (d : ℕ) := logb 10 d

private lemma ten : (1 : ℝ) < 10 := by norm_num

private lemma lo {d : ℕ} (hd : Digit d) : 0 ≤ L d :=
  logb_nonneg ten (by exact_mod_cast hd.1)

private lemma hi {d : ℕ} (hd : Digit d) : L (d+1) ≤ 1 := by
  unfold L
  rw [← logb_self_eq_one ten]
  exact logb_le_logb_of_le ten (by positivity) (by exact_mod_cast Nat.succ_le_succ hd.2)

private lemma gap {d : ℕ} (hd : Digit d) : L d < L (d+1) :=
  logb_lt_logb ten (by exact_mod_cast hd.1) (by norm_num)

private def Covers (p s : ℝ) (d e : ℕ) : Prop :=
  ∃ k : ℤ, p * L d + s < k + L (e+1) ∧ k + L e < p * L (d+1) + s

private lemma find_point {p s : ℝ} {d e : ℕ} (hp : 0 < p)
    (hd : Digit d) (he : Digit e) (h : Covers p s d e) :
    ∃ u : ℝ, L d ≤ u ∧ u < L (d+1) ∧ ∃ k : ℤ,
      k + L e ≤ p*u + s ∧ p*u + s < k + L (e+1) := by
  obtain ⟨k,h₁,h₂⟩ := h
  let a := ((k : ℝ) + L e - s)/p
  have ha : p*a + s = k + L e := by
    unfold a
    field_simp
    ring
  refine ⟨max (L d) a, le_max_left _ _, max_lt (gap hd) ?_, k, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  · linarith [mul_le_mul_of_nonneg_left (le_max_right (L d) a) hp.le]
  · rcases le_total (L d) a with ha₁|ha₁
    · rw [max_eq_right ha₁]; linarith [gap he]
    · rw [max_eq_left ha₁]; exact h₁

private lemma all_digits {p σ : ℝ} (hp : 0 < p) (hs : 0 < σ)
    (h : ∀ (i d e : ℕ), Digit d → Digit e → Covers p (p*(i - logb 10 σ)) d e) :
    CanPrescribe p σ := by
  intro f g hf hg
  choose u hu hv hk using fun i => find_point hp (hf i) (hg i) (h i _ _ (hf i) (hg i))
  let x : ℕ → ℝ := fun i => (10:ℝ) ^ ((i:ℝ) + u i)
  have hx (i : ℕ) : 0 < x i := by unfold x; positivity
  have hl (i : ℕ) : logb 10 (x i) = i + u i :=
    logb_rpow (by norm_num) (by norm_num)
  refine ⟨x, ?_, fun i => ⟨?_,?_⟩⟩
  · intro i j hij
    refine (logb_lt_logb_iff ten (hx i) (hx j)).mp ?_
    rw [hl,hl]
    have hstep : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith [hu j, hv i, lo (hf j), hi (hf i)]
  · refine ⟨hf i, hx i, (i:ℤ), ?_⟩
    rw [hl, Int.cast_natCast]
    exact ⟨add_le_add_right (hu i) _, add_lt_add_right (hv i) _⟩
  · obtain ⟨k,hk₁,hk₂⟩ := hk i
    refine ⟨hg i, rpow_pos_of_pos (div_pos (hx i) hs) _, k, ?_⟩
    rw [logb_rpow_eq_mul_logb_of_pos (div_pos (hx i) hs), logb_div (hx i).ne' hs.ne', hl]
    change (k:ℝ) + L (g i) ≤ p * (i + u i - logb 10 σ) ∧
      p * (i + u i - logb 10 σ) < k + L (g i+1)
    constructor <;> linarith

private lemma full_period {p : ℝ} {d e : ℕ} (he : Digit e) (s : ℝ)
    (hw : 1 ≤ p * (L (d+1) - L d)) : Covers p s d e := by
  let a := p * L d + s - (L e + L (e+1))/2
  refine ⟨⌊a⌋ + 1, ?_⟩
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  unfold a at *
  push_cast
  constructor <;> linarith [gap he]

private lemma wide {p : ℝ} {d b m : ℕ} (hd : Digit d) (hb : d ≤ b) (hp : (m:ℝ) ≤ p)
    (hh : (10:ℝ) * (b:ℝ)^m ≤ ((b:ℝ)+1)^m) :
    1 ≤ p * (L (d+1) - L d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd.1
  have hb' : 0 < (b : ℝ) := lt_of_lt_of_le hd' (by exact_mod_cast hb)
  have hr : ((b:ℝ)+1)/b ≤ ((d:ℝ)+1)/d := by
    rw [div_le_div_iff₀ hb' hd']
    nlinarith [show (d:ℝ) ≤ b by exact_mod_cast hb]
  have hs : (10:ℝ) ≤ (((d:ℝ)+1)/d)^m := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hr m)
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hh
  have he := logb_le_logb_of_le ten (by norm_num) hs
  rw [logb_self_eq_one ten, logb_pow, logb_div (by positivity) hd'.ne'] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (gap hd).le))
  simpa [L] using he

private lemma real_powers (p σ : ℝ) (hp : 22 ≤ p) (hs : 0 < σ) :
    CanPrescribe p σ := by
  refine all_digits (by linarith) hs (fun i d e hd he => full_period he _ ?_)
  exact wide (m := 22) hd hd.2 (by simpa using hp) (by norm_num)

private lemma match_powers {m d e : ℕ} (hd : Digit d) (he : Digit e) (k : ℕ)
    (h₁ : (d:ℝ)^m < ((e:ℝ)+1) * 10^k)
    (h₂ : (e:ℝ) * 10^k < ((d:ℝ)+1)^m) :
    Covers (m:ℝ) 0 d e := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have he' : 0 < (e:ℝ) := by exact_mod_cast he.1
  have ha := logb_lt_logb ten (by positivity) h₁
  have hb := logb_lt_logb ten (by positivity) h₂
  rw [logb_pow, logb_mul (by positivity) (by positivity), logb_pow,logb_self_eq_one ten] at ha
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_self_eq_one ten, logb_pow] at hb
  refine ⟨(k:ℤ), ?_⟩
  unfold L
  push_cast
  constructor <;> linarith

private lemma nine : L 10 = 1 := by
  simp [L]

private lemma tiny {e : ℕ} (he : Digit e) : L e < 1 :=
  (gap he).trans_le (hi he)

private lemma nine_ok {m e : ℕ} (hm : 16 ≤ m) (he : Digit e) :
    Covers (m:ℝ) 0 9 e := by
  have ha := logb_lt_logb ten (by positivity)
    (show (9:ℝ)^16 < 2*10^15 by norm_num)
  rw [logb_pow, logb_mul (by positivity) (by positivity), logb_pow,logb_self_eq_one ten] at ha
  have hx : 16 * L 9 < L 2 + 15 := by simpa [L] using ha
  have hy : L 2 ≤ L (e+1) := by
    exact logb_le_logb_of_le ten (by norm_num) (by exact_mod_cast Nat.succ_le_succ he.1)
  have hm' : (16:ℝ) ≤ m := by exact_mod_cast hm
  have hi := mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr (tiny (e := 9) ⟨by decide,by decide⟩).le)
  refine ⟨(m:ℤ)-1, ?_⟩
  rw [show 9+1 = (10:ℕ) from rfl, nine]
  push_cast
  constructor <;> linarith [tiny he]

private lemma integers_cover {m d e : ℕ} (hm : 16 ≤ m) (hd : Digit d) (he : Digit e) :
    Covers (m:ℝ) 0 d e := by
  have el : (1:ℝ) ≤ e := by exact_mod_cast he.1
  have eu : (e:ℝ) ≤ 9 := by exact_mod_cast he.2
  by_cases h₆ : d ≤ 6
  · apply full_period he
    exact wide (m := 16) hd h₆ (by exact_mod_cast hm) (by norm_num)
  have h₉ := hd.2
  interval_cases d
  · by_cases h₁₈ : 18 ≤ m
    · apply full_period he
      exact wide (m := 18) hd le_rfl (by exact_mod_cast h₁₈) (by norm_num)
    interval_cases m
    · by_cases h : e ≤ 2
      · have he₂ : (e:ℝ) ≤ 2 := by exact_mod_cast h
        apply match_powers hd he 14 <;> norm_num <;> linarith
      · have he₃ : (3:ℝ) ≤ e := by exact_mod_cast (show 3 ≤ e by omega)
        apply match_powers hd he 13 <;> norm_num <;> linarith
    · by_cases h : e ≤ 1
      · have he₁ : (e:ℝ) ≤ 1 := by exact_mod_cast h
        apply match_powers hd he 15 <;> norm_num <;> linarith
      · have he₂ : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
        apply match_powers hd he 14 <;> norm_num <;> linarith
  · by_cases h₂₀ : 20 ≤ m
    · apply full_period he
      exact wide (m := 20) hd le_rfl (by exact_mod_cast h₂₀) (by norm_num)
    interval_cases m
    · by_cases h : e ≤ 1
      · have he₁ : (e:ℝ) ≤ 1 := by exact_mod_cast h
        apply match_powers hd he 15 <;> norm_num <;> linarith
      · have he₂ : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
        apply match_powers hd he 14 <;> norm_num <;> linarith
    · by_cases h : e ≤ 1
      · have he₁ : (e:ℝ) ≤ 1 := by exact_mod_cast h
        apply match_powers hd he 16 <;> norm_num <;> linarith
      · have he₂ : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
        apply match_powers hd he 15 <;> norm_num <;> linarith
    · apply match_powers hd he 16 <;> norm_num <;> linarith
    · apply match_powers hd he 17 <;> norm_num <;> linarith
  · exact nine_ok hm he

private lemma integers_suffice {m : ℕ} (hm : 16 ≤ m) : CanPrescribe (m:ℝ) 1 := by
  refine all_digits (by exact_mod_cast (show 0 < m by omega)) one_pos ?_
  intro i d e hd he
  obtain ⟨k,h₁,h₂⟩ := integers_cover hm hd he
  refine ⟨k + (m:ℤ)*i, ?_⟩
  rw [logb_one]
  push_cast
  constructor <;> linarith

private lemma necessary {m : ℕ} (hm : 0 < m) (H : CanPrescribe (m:ℝ) 1) : 16 ≤ m := by
  by_contra! hn
  obtain ⟨x,_,h⟩ := H (fun _ => 9) (fun _ => 1) (fun _ => ⟨by decide,by decide⟩)
    (fun _ => ⟨by decide,by decide⟩)
  obtain ⟨⟨_,hx,k,hk,hk'⟩, ⟨_,_,l,hl,hl'⟩⟩ := h 0
  rw [div_one, logb_rpow_eq_mul_logb_of_pos hx] at hl hl'
  change (k:ℝ) + L 9 ≤ logb 10 (x 0) at hk
  change logb 10 (x 0) < (k:ℝ) + L 10 at hk'
  change (l:ℝ) + L 1 ≤ m * logb 10 (x 0) at hl
  change m * logb 10 (x 0) < (l:ℝ) + L 2 at hl'
  rw [nine] at hk'
  rw [show L 1 = 0 by simp [L]] at hl
  have hp : (0:ℝ) < m := by positivity
  have hle : (l:ℝ) < (m:ℝ)*(k+1) := by
    linarith [mul_lt_mul_of_pos_left hk' hp]
  have hz : l < (m:ℤ)*(k+1) := by exact_mod_cast hle
  have hle' : (l:ℝ) + 1 ≤ (m:ℝ)*(k+1) := by exact_mod_cast Int.add_one_le_of_lt hz
  have ha := logb_lt_logb ten (by positivity)
    (show (2:ℝ) * 10^14 < 9^15 by norm_num)
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one ten,logb_pow] at ha
  have hx' : L 2 + 14 < 15 * L 9 := by simpa [L] using ha
  have h₁ : (m:ℝ) ≤ 15 := by exact_mod_cast (show m ≤ 15 by omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (sub_nonneg.mpr (tiny (e := 9) ⟨by decide,by decide⟩).le)
  linarith [mul_le_mul_of_nonneg_left hk hp.le]

private lemma unique_digit {d e : ℕ} {x : ℝ} (hd : Leads d x) (he : Leads e x) : d = e := by
  obtain ⟨hd,_,k,hk,hk'⟩ := hd
  obtain ⟨he,_,l,hl,hl'⟩ := he
  change k + L d ≤ logb 10 x at hk
  change logb 10 x < k + L (d+1) at hk'
  change l + L e ≤ logb 10 x at hl
  change logb 10 x < l + L (e+1) at hl'
  have heq : k = l := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have ha : (k:ℝ)+1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt h
      linarith [lo he,hi hd]
    · have ha : (l:ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt h
      linarith [lo hd,hi he]
  subst l
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have ha : L (d+1) ≤ L e :=
      logb_le_logb_of_le ten (by positivity) (by exact_mod_cast h)
    linarith
  · have ha : L (e+1) ≤ L d :=
      logb_le_logb_of_le ten (by positivity) (by exact_mod_cast h)
    linarith

private def qdigit (n i : ℕ) : ℕ :=
  if i < n then ⌊(10:ℝ)^((i:ℝ)/n)⌋₊ else 1

private lemma valid (n i : ℕ) : Digit (qdigit n i) := by
  unfold qdigit
  split_ifs with h
  · have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht : (i:ℝ)/n < 1 := (div_lt_one hp).mpr (by exact_mod_cast h)
    have hz : (0:ℝ) ≤ (i:ℝ)/n := by positivity
    constructor
    · exact Nat.le_floor (by simpa using rpow_le_rpow_of_exponent_le ten.le hz)
    · apply Nat.le_of_lt_succ
      rw [Nat.floor_lt (by positivity)]
      simpa using rpow_lt_rpow_of_exponent_lt ten ht
  · exact ⟨le_rfl,by decide⟩

private lemma cuts {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (hd' : d ≤ 10) :
    ((Finset.range n).filter (fun i => qdigit n i < d)).card = ⌈(n:ℝ) * L d⌉₊ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu : L d ≤ 1 := by
    rw [← logb_self_eq_one ten]
    exact logb_le_logb_of_le ten hd₀ (by exact_mod_cast hd')
  have hu' : ⌈(n:ℝ)*L d⌉₊ ≤ n :=
    Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left hu hn'.le)
  have he : (Finset.range n).filter (fun i => qdigit n i < d) =
      Finset.range ⌈(n:ℝ)*L d⌉₊ := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    by_cases h : i < n
    · rw [and_iff_right h, qdigit, if_pos h, Nat.floor_lt (by positivity),
        ← lt_logb_iff_rpow_lt ten hd₀, Nat.lt_ceil, div_lt_iff₀ hn', mul_comm]
      rfl
    · exact iff_of_false (by tauto) (fun ht => h (ht.trans_le hu'))
  rw [he, Finset.card_range]

private lemma balanced {n d : ℕ} (hn : 0 < n) (hd : Digit d) :
    |((((Finset.range n).filter (fun i => qdigit n i = d)).card : ℝ) / n) -
      logb 10 (1 + 1 / (d : ℝ))| < 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have he : (Finset.range n).filter (fun i => qdigit n i = d) =
      ((Finset.range n).filter (fun i => qdigit n i < d+1)) \
       ((Finset.range n).filter (fun i => qdigit n i < d)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_range]
    omega
  have hsub : ((Finset.range n).filter (fun i => qdigit n i < d)) ⊆
      ((Finset.range n).filter (fun i => qdigit n i < d+1)) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩
  have hz : logb 10 (1 + 1 / (d : ℝ)) = L (d+1) - L d := by
    unfold L
    rw [← logb_div (by positivity) hd₀.ne']
    push_cast
    congr 1
    field_simp
  rw [he, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
    cuts hn (Nat.succ_pos d) (Nat.succ_le_succ hd.2),
    cuts hn hd.1 (hd.2.trans (by decide)), hz]
  have h₀ := Nat.le_ceil ((n:ℝ) * L d)
  have h₁ := Nat.le_ceil ((n:ℝ) * L (d+1))
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg hn'.le (lo hd))
  have h₃ := Nat.ceil_lt_add_one (mul_nonneg hn'.le ((lo hd).trans (gap hd).le))
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

end
end OMA.S_mo_141822

open OMA.S_mo_141822

theorem OMA.solution : type_of% @OMA.S_mo_141822.main := by
  refine ⟨fun _ hm => ⟨necessary hm, integers_suffice⟩, real_powers, ?_⟩
  intro p σ H n hn f hf
  obtain ⟨x,hx,hm⟩ := H f (qdigit n) hf (valid n)
  refine ⟨x,hx,(fun i => (hm i).1), fun d hd => ?_⟩
  classical
  have hq : (Finset.range n).filter (fun i => Leads d ((x i / σ)^p)) =
      (Finset.range n).filter (fun i => qdigit n i = d) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨unique_digit (hm i).2, ?_⟩
    rintro rfl
    exact (hm i).2
  unfold frequency
  rw [hq]
  exact balanced hn hd
