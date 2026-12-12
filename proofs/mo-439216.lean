import OMAStatements.S_mo_439216

/-!
The finite-stack starting point is the clairvoyance game in Bill Chen and
Jerrod Ankenman, The Mathematics of Poker. Here the ranges may be correlated.
All legal response histories remain available, even unbounded re-raising.
The test strategies each force short play against *every* opponent.
A variation of the caller's probability by private signal determines the
all-in distribution, and the strict price of each bounded strong bet
proves escape even for approximate equilibria.
-/

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


def mean (a : Act c h) (f : ℕ → ℝ) : ℝ := ∑' b, a.p b * f b

lemma mean_congr (a : Act c h) {f g : ℕ → ℝ}
    (he : ∀ b, 0 < a.p b → f b = g b) : mean a f = mean a g := by
  apply tsum_congr
  intro b
  rcases (a.nn b).eq_or_lt with hb | hb
  · simp [← hb]
  · rw [he b hb]

lemma bound (a : Act c h) {f : ℕ → ℝ} (M : ℝ)
    (hf : ∀ b, 0 < a.p b → |f b| ≤ M) :
    Summable (fun b => a.p b * f b) := by
  refine Summable.of_norm_bounded (a.prob.summable.mul_right M) ?_
  intro b
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a.nn b)]
  rcases (a.nn b).eq_or_lt with hb | hb
  · simp [← hb]
  · exact mul_le_mul_of_nonneg_left (hf b hb) hb.le

def mix (i j : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hi : Legal c h i) (hj : Legal c h j) : Act c h where
  p b := (if b = i then p else 0) + if b = j then 1-p else 0
  nn b := by split_ifs <;> linarith [hp.1,hp.2]
  prob := by
    convert (hasSum_ite_eq i p).add (hasSum_ite_eq j (1-p)) using 1
    ring
  legal b hb := by
    by_cases e : b = i
    · exact e.symm ▸ hi
    by_cases f : b = j
    · exact f.symm ▸ hj
    simp [e,f] at hb

lemma mean_mix (i j : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hi : Legal c h i) (hj : Legal c h j) (f : ℕ → ℝ) :
    mean (mix i j p hp hi hj) f = p * f i + (1-p) * f j := by
  have he : (fun b => (mix i j p hp hi hj).p b * f b) =
      (fun b => (if b = i then p * f i else 0) +
        if b = j then (1-p) * f j else 0) := by
    ext b
    simp only [mix, add_mul, ite_mul, zero_mul]
    split_ifs <;> simp_all
  unfold mean
  rw [he]
  exact ((hasSum_ite_eq i (p*f i)).add (hasSum_ite_eq j ((1-p)*f j))).tsum_eq

lemma has_mean (a : Act c h) (r : ℝ) : mean a (fun _ => r) = r := by
  simpa [mean] using (a.prob.mul_right r).tsum_eq

lemma mean_zero (a : Act c h) : mean a (fun _ => 0) = 0 := has_mean a 0

lemma mean_mono (a : Act c h) {f g : ℕ → ℝ} (M N : ℝ)
    (hf : ∀ b, 0 < a.p b → |f b| ≤ M)
    (hg : ∀ b, 0 < a.p b → |g b| ≤ N)
    (he : ∀ b, 0 < a.p b → f b ≤ g b) : mean a f ≤ mean a g := by
  refine (bound a M hf).tsum_le_tsum ?_ (bound a N hg)
  intro b
  rcases (a.nn b).eq_or_lt with hb | hb
  · simp [← hb]
  · exact mul_le_mul_of_nonneg_left (he b hb) hb.le

lemma mean_atom (a : Act c h) (b : ℕ) (r t : ℝ) :
    mean a (fun k => r + if k = b then t else 0) = r + a.p b * t := by
  have he : (fun k => a.p k * (r + if k = b then t else 0)) =
      (fun k => a.p k * r + if k = b then a.p b * t else 0) := by
    ext k
    by_cases hk : k = b <;> simp [hk, mul_add]
  unfold mean
  rw [he]
  simpa using ((a.prob.mul_right r).add (hasSum_ite_eq b (a.p b*t))).tsum_eq

lemma hf : Legal c h 0 := by unfold Legal; omega
lemma hc : Legal c h 1 := by unfold Legal; omega

abbrev Fits (c : Option ℕ) (s : ℕ) := ∀ k, c = some k → s ≤ k

lemma hr (hs : Fits c s) : Legal c [] (s+2) := by
  intro _
  refine ⟨by simp, ?_, Or.inr ?_⟩
  · exact fun k e => Nat.add_le_add_right (hs k e) _
  · simp only [List.headD_nil,List.tail_nil,List.isEmpty_nil,if_true]
    omega

lemma ratio_pos (s : ℕ) : 0 < ratio s := by unfold ratio; positivity

lemma ratio_lt (s : ℕ) : ratio s < 1 := by
  unfold ratio
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma ratio_mono : StrictMono ratio := by
  intro a b hab
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (a:ℝ) < b by exact_mod_cast hab]

lemma ratio_eq (s : ℕ) : ratio s * (s+5) = s+1 :=
  div_mul_cancel₀ _ (by positivity)

lemma ratio_lim : Tendsto ratio atTop (nhds 1) := by
  have h : Tendsto (fun s : ℕ => (s:ℝ) + 5) atTop atTop :=
    tendsto_atTop_mono (fun s => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 5))
      tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop h)
  simpa using t.congr' (show (fun s : ℕ => 1 - 4 / ((s:ℝ)+5)) =ᶠ[atTop] ratio from
    Eventually.of_forall fun s => by unfold ratio; field_simp; ring)

lemma vlim (D : River Ω I J) :
    Tendsto (fun s => value D (ratio s)) atTop (nhds (value D 1)) := by
  unfold value
  refine tendsto_finsetSum _ fun o _ => ?_
  by_cases hw : D.win (D.x o) = true
  · simp only [hw, if_true]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul ratio_lim))
  · simp only [hw]
    exact tendsto_const_nhds

end
end MO439216

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


lemma mean_eq (a : Act c h) (f : ℕ → ℝ) : mean a f = ∑' b, a.p b * f b := rfl

def calling (b : ℕ) : ℝ := 3 / ((b:ℝ)+5)

lemma call_pos (b : ℕ) : 0 < calling b := by unfold calling; positivity
lemma call_lt (b : ℕ) : calling b < 1 := by
  unfold calling
  exact (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) b)])

structure Response (J : Type) where
  v : J → ℕ → ℝ
  v01 : ∀ j b, 0 ≤ v j b ∧ v j b ≤ 1

def react (R : Response J) (c : Option ℕ) : Policy c J :=
  fun j h => mix 1 0 (R.v j (h.headD 2 - 3)) (R.v01 j _) hc hf

def defend (J : Type) : Response J :=
  ⟨fun _ => calling, fun _ b => ⟨(call_pos b).le,(call_lt b).le⟩⟩

def amount (w : Bool) (m : ℕ) : ℝ := (if w then 1 else -1) * m

def paid (r : ℕ → ℝ) (w : Bool) : ℕ → ℝ
  | 0 => -1
  | 1 => amount w 2
  | b+2 => r b * amount w (b+3) + (1-r b)*2

def cut (r : ℕ → ℝ) (w : Bool) (m : ℕ) : ℕ → ℝ
  | 0 => -1
  | 1 => amount w 2
  | b+2 => r b * amount w (min (b+3) m) + (1-r b)*2


lemma react_go (R : Response J) (j : J) (p : (h : List ℕ) → Act c h)
    (w z : Bool) (d m : ℕ) (hm : 2 ≤ m) :
    run p (react R c j) w z m (d+2) true [] =
      mean (p []) (fun a => if z then 0 else cut (R.v j) w m a) := by
  rw [run]
  refine tsum_congr (fun a => ?_)
  simp only [if_true]
  congr 1
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  match a with
  | 0 => simp [cut,min_eq_left hm1]
  | 1 => simp [cut,amount,min_eq_left hm2]
  | b+2 =>
    simp only [Nat.succ_ne_zero, ↓reduceIte,
      show b+2 ≠ 1 by omega]
    rw [run]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← mean_eq]
    rw [react,mean_mix]
    cases z <;> simp [cut, amount, min_eq_left hm2, Nat.cast_min, add_assoc]

lemma react_ends (R : Response J) (P : Policy c I) :
    admissible D A P (react R c) := by
  intro _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hm
  unfold score
  simp [react_go _ _ _ _ _ _ _ hm, mean_zero]

def average (D : River Ω I J) (P : Policy c I) (R : Response J) : ℝ :=
  ∑ o, D.mass o * mean (P (D.x o) []) (paid (R.v (D.y o)) (D.win (D.x o)))

lemma cut_limit (r : ℕ → ℝ) (w : Bool) (b : ℕ) :
    Tendsto (fun m => cut r w m b) atTop (nhds (paid r w b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (b+1)] with m hm
  match b with
  | 0 => rfl
  | 1 => rfl
  | k+2 => simp [cut,paid,min_eq_left hm]

lemma react_limit (D : River Ω I J) (P : Policy c I) (R : Response J)
    (M : ℝ)
    (hM : ∀ o a m, 0 < (P (D.x o) []).p a →
      |cut (R.v (D.y o)) (D.win (D.x o)) m a| ≤ M) :
    Tendsto (score D P (react R c) false) atTop (nhds (average D P R)) := by
  unfold score average
  refine tendsto_finsetSum _ fun o _ => tendsto_const_nhds.mul ?_
  let a := P (D.x o) []
  let g := R.v (D.y o)
  let w := D.win (D.x o)
  have ht : Tendsto (fun m => mean a (cut g w m)) atTop (nhds (mean a (paid g w))) := by
    refine tendsto_tsum_of_dominated_convergence (a.prob.summable.mul_right M)
      (fun b => tendsto_const_nhds.mul (cut_limit g w b)) ?_
    refine Eventually.of_forall fun m b => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (a.nn b)]
    rcases (a.nn b).eq_or_lt with hb | hb
    · simp [← hb]
    · exact mul_le_mul_of_nonneg_left (hM o b m hb) hb.le
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (react_go _ _ _ _ false _ _ hm).symm

lemma call_paid (w : Bool) (s : ℕ) :
    paid calling w (s+2) = if w then 2 + 3 * ratio s else -1 := by
  cases w <;> simp [paid,amount,calling,ratio] <;> field_simp <;> ring

lemma cut_call_bound (w : Bool) (m a : ℕ) :
    |cut calling w m a| ≤ 5 := by
  match a with
  | 0 => norm_num [cut]
  | 1 => cases w <;> norm_num [cut,amount]
  | b+2 =>
    have hp := call_pos b
    have h1 := call_lt b
    have hu : calling b * (min (b+3) m : ℕ) ≤ (3:ℝ) := by
      calc
        _ ≤ calling b * ((b:ℝ)+5) := by
          apply mul_le_mul_of_nonneg_left _ hp.le
          exact_mod_cast (show min (b+3) m ≤ b+5 by omega)
        _ = 3 := div_mul_cancel₀ _ (by positivity)
    have hlo : 0 ≤ calling b * (min (b+3) m : ℕ) :=
      mul_nonneg hp.le (by positivity)
    push_cast at hu hlo
    cases w <;> simp [cut,amount, abs_le] <;> constructor <;> linarith

lemma cheap (D : River Ω I J) (P : Policy c I) :
    Tendsto (score D P (react (defend J) c) false) atTop
      (nhds (average D P (defend J))) :=
  react_limit _ _ _ 5 fun _ _ _ _ => cut_call_bound _ _ _

lemma price {P : Policy c I} {Q : Policy c J} (hN : Nash D A ε P Q u)
    (R : Response J)
    (ht : Tendsto (score D P (react R c) false) atTop (nhds (average D P R))) :
    u ≤ average D P R + ε := by
  by_contra! ht'
  obtain ⟨r,hlo,hhi⟩ := exists_between (show average D P R < u - ε by linarith)
  have H := hN.defender _ (react_ends R P) r (ht.eventually_le_const hlo)
  linarith

end
end MO439216

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


def bluff (D : River Ω I J) (s : ℕ) (i : I) : ℝ :=
  if D.win i then 1 else D.frac i * ratio s

lemma bluff_ok (D : River Ω I J) (s : ℕ) (i : I) :
    0 ≤ bluff D s i ∧ bluff D s i ≤ 1 := by
  unfold bluff
  split
  · norm_num
  · exact ⟨mul_nonneg (D.bounds i).1 (ratio_pos s).le,
      mul_le_one₀ (D.bounds i).2 (ratio_pos s).le (ratio_lt s).le⟩

def attack (D : River Ω I J) (s : ℕ) (hs : Fits c s) : Policy c I :=
  fun i h =>
    match h with
    | [] => mix (s+2) 0 (bluff D s i) (bluff_ok D s i) (hr hs) hf
    | _::_ => if D.win i then mix 1 0 1 (by norm_num) hc hf
                         else mix 0 1 1 (by norm_num) hf hc

def nextPay (w z : Bool) (s m b : ℕ) : ℝ :=
  if z then 0 else
    if b = 0 then 2 else
      if w then (if b = 1 then (s:ℝ)+3 else min ((b:ℝ)+1) m)
      else -((s:ℝ)+3)

lemma after_raise (hs : Fits c s) (D : River Ω I J) (i : I)
    (q : (h : List ℕ) → Act c h) (z : Bool) (d m : ℕ) (hm : s+3 ≤ m) :
    run (attack D s hs i) q (D.win i) z m (d+2) false [s+3] =
      mean (q [s+3]) (nextPay (D.win i) z s m) := by
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm3 : (s:ℝ)+3 ≤ m := by exact_mod_cast hm
  rw [run]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rw [←mean_eq]
  refine mean_congr _ ?_
  intro b _
  by_cases hb : b = 0
  · simp [nextPay,hb,min_eq_left hm2]
  by_cases hc' : b = 1
  · cases hw : D.win i <;> simp [nextPay,hc', min_eq_left hm3]
  simp only [hb,hc',↓reduceIte]
  rw [run]
  simp only [if_true]
  rw [←mean_eq]
  cases hw : D.win i <;>
    simp [attack, hw, mean_mix, nextPay, hb,hc', min_eq_left hm3]

lemma attack_go (hs : Fits c s) (D : River Ω I J) (i : I)
    (q : (h : List ℕ) → Act c h) (z : Bool) (d m : ℕ) (hm : s+3 ≤ m) :
    run (attack D s hs i) q (D.win i) z m (d+3) true [] =
      bluff D s i * mean (q [s+3]) (nextPay (D.win i) z s m)
        + (1-bluff D s i) * (if z then 0 else -1) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [run]
  simp only [if_true]
  rw [←mean_eq]
  have e : attack D s hs i [] = mix (s+2) 0 (bluff D s i)
      (bluff_ok D s i) (hr hs) hf := rfl
  rw [e,mean_mix]
  simp only [Nat.succ_ne_zero, show s+2 ≠ 1 by omega,↓reduceIte,Bool.not_true]
  rw [after_raise _ _ _ _ _ _ _ hm]
  simp [min_eq_left hm1]

lemma attack_ends (hs : Fits c s) (D : River Ω I J) (Q : Policy c J) :
    admissible D A (attack D s hs) Q := by
  intro _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (s+3)] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
  unfold score
  symm
  apply Finset.sum_eq_zero
  intro o _
  rw [attack_go _ _ _ _ _ _ _ hm]
  simp [mean,nextPay]

lemma reply_floor (q : Act c [s+3]) (w : Bool) (m : ℕ) (hm : s+3 ≤ m) :
    let r : ℝ := if w then (s:ℝ)+3 else -((s:ℝ)+3)
    r + q.p 0 * (2-r) ≤ mean q (nextPay w false s m) := by
  have hm3 : (s:ℝ)+3 ≤ m := by exact_mod_cast hm
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  dsimp only
  rw [← mean_atom]
  refine mean_mono _ (m:ℝ) (m:ℝ) ?_ ?_ ?_
  · intro b _
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · intro b _
    rw [abs_le]
    unfold nextPay
    simp only [Bool.false_eq_true,↓reduceIte]
    have hb : (0:ℝ) ≤ b := Nat.cast_nonneg _
    split_ifs <;> constructor <;> first | linarith | exact min_le_right _ _ | exact le_min (by linarith) (by linarith)
  · intro b hb
    by_cases h0 : b = 0
    · simp [h0,nextPay]
    by_cases h1 : b = 1
    · simp [h1,nextPay]
    have e := (q.legal b hb (by omega)).1
    simp only [List.headD_cons] at e
    have er : (s:ℝ)+3 < (b:ℝ)+1 := by exact_mod_cast e
    cases w <;> simp [nextPay,h0,h1,er.le,hm3]

def offset (s : ℕ) (Q : Policy c J) (j : J) : ℝ :=
  ((s:ℝ)+1) * (1 - (Q j [s+3]).p 0) - 3 * ratio s

lemma floor_one (hs : Fits c s) (D : River Ω I J) (Q : Policy c J)
    (i : I) (j : J) (d m : ℕ) (hm : s+3 ≤ m) :
    (if D.win i then 2 + 3 * ratio s else -1) +
      (if D.win i then 1 else -D.frac i) * offset s Q j ≤
        run (attack D s hs i) (Q j) (D.win i) false m (d+3) true [] := by
  rw [attack_go _ _ _ _ _ _ _ hm]
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (reply_floor (Q j [s+3]) (D.win i) m hm)
      (bluff_ok D s i).1) _)
  apply le_of_eq
  unfold bluff offset
  simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs
  · ring
  · linear_combination (D.frac i * (1 - (Q j [s+3]).p 0)) * ratio_eq s

lemma floor_all (hs : Fits c s) (D : River Ω I J) (Q : Policy c J) :
    ∀ᶠ m in atTop, value D (ratio s) ≤ score D (attack D s hs) Q false m := by
  filter_upwards [eventually_ge_atTop (s+3)] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
  unfold value score
  rw [← add_zero (∑ _, _), ← D.balance (offset s Q), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (floor_one hs D Q _ _ _ _ hm) (D.pos o).le

lemma pressure {P : Policy c I} {Q : Policy c J} (hN : Nash D A ε P Q u)
    (hs : Fits c s) : value D (ratio s) ≤ u + ε :=
  hN.opener _ (attack_ends hs D Q) _ (floor_all hs D Q)

lemma attack_average (hs : Fits c s) (D : River Ω I J) :
    average D (attack D s hs) (defend J) = value D (ratio s) := by
  unfold average value
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  have e : attack D s hs (D.x o) [] =
      mix (s+2) 0 _ (bluff_ok D s (D.x o)) (hr hs) hf := rfl
  rw [e,mean_mix,show (defend J).v (D.y o) = calling from rfl,call_paid,paid]
  unfold bluff
  split_ifs <;> ring

end
end MO439216

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


def MaxRatio (c : Option ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ b, Fits c b → ratio b ≤ t

lemma finite_ratio (s : ℕ) : MaxRatio (some s) (ratio s) := by
  exact ⟨(ratio_pos s).le,fun b h => ratio_mono.monotone (h _ rfl)⟩

lemma infinite_ratio : MaxRatio none 1 :=
  ⟨by norm_num,fun b _ => (ratio_lt b).le⟩

lemma paid_le {t : ℝ} (ht : MaxRatio c t) (a : Act c []) (w : Bool)
    (b : ℕ) (hb : 0 < a.p b) :
    paid calling w b ≤ if w then 2 + 3*t else -1 := by
  match b with
  | 0 => cases w <;> simp [paid]; linarith [ht.1]
  | 1 => cases w <;> simp [paid,amount]; linarith [ht.1]
  | k+2 =>
    have hs : Fits c k := by
      intro r hr
      have hh := (a.legal _ hb (by omega)).2.1 r hr
      omega
    rw [call_paid]
    cases w <;> simp [ht.2 k hs]

lemma paid_bound (w : Bool) (b : ℕ) : |paid calling w b| ≤ 5 := by
  match b with
  | 0 => norm_num [paid]
  | 1 => cases w <;> norm_num [paid,amount]
  | k+2 =>
    rw [call_paid]
    cases w <;> norm_num [abs_le]; constructor <;>
      linarith [ratio_pos k, ratio_lt k]

lemma mean_le {t : ℝ} (ht : MaxRatio c t) (a : Act c []) (w : Bool) :
    mean a (paid calling w) ≤ if w then 2 + 3*t else -1 := by
  let r := if w then 2 + 3*t else -1
  change _ ≤ r
  rw [← has_mean a r]
  exact mean_mono a 5 |r| (fun b _ => paid_bound w b) (fun _ _ => le_rfl)
    (paid_le ht a w)

lemma ceiling {t : ℝ} (ht : MaxRatio c t) (D : River Ω I J) (P : Policy c I) :
    average D P (defend J) ≤ value D t := by
  exact Finset.sum_le_sum fun o _ =>
    mul_le_mul_of_nonneg_left (mean_le ht _ _) (D.pos o).le

lemma construct {t : ℝ} (ht : MaxRatio c t) (D : River Ω I J) (A : Bool)
    (hs : Fits c s) (he : 0 ≤ ε) (hε : value D t ≤ value D (ratio s) + ε) :
    Nash D A ε (attack D s hs) (react (defend J) c) (value D (ratio s)) := by
  refine ⟨react_ends _ _, ?_, ?_, ?_⟩
  · rw [← attack_average hs D]
    exact cheap _ _
  · intro P _ r hr
    exact (ge_of_tendsto (cheap D P) hr).trans ((ceiling ht D P).trans hε)
  · intro Q _ r hr
    obtain ⟨m,hm,hn⟩ := ((floor_all hs D Q).and hr).exists
    exact (hm.trans hn).trans (le_add_of_nonneg_right he)

lemma infinite_ex (D : River Ω I J) (A : Bool) (he : 0 < ε) :
    ∃ (P : Policy none I) (Q : Policy none J) (u : ℝ), Nash D A ε P Q u := by
  obtain ⟨s,hs⟩ := ((vlim D).eventually_const_le (show value D 1 - ε < value D 1 by
    linarith)).exists
  exact ⟨_,_,_,construct infinite_ratio D A (s:=s) (by intro k hk; cases hk)
    he.le (by linarith)⟩

lemma finite_ex (D : River Ω I J) (A : Bool) (s : ℕ) :
    ∃ (P : Policy (some s) I) (Q : Policy (some s) J),
      Nash D A 0 P Q (value D (ratio s)) :=
  ⟨_,_,construct (finite_ratio s) D A (s:=s) (by simp [Fits]) le_rfl
    (by simp)⟩

lemma gap_upper {P : Policy c I} {Q : Policy c J} (hN : Nash D A ε P Q u)
    {t : ℝ} (ht : MaxRatio c t) (hl : value D t ≤ u + ε)
    (o : Ω) (hw : D.win (D.x o) = true) :
    D.mass o * ((2+3*t) - mean (P (D.x o) []) (paid calling true)) ≤ 2*ε := by
  let L (k : Ω) := D.mass k * ((if D.win (D.x k) then 2+3*t else -1) -
    mean (P (D.x k) []) (paid calling (D.win (D.x k))))
  have hL : ∀ k ∈ Finset.univ, 0 ≤ L k :=
    fun k _ => mul_nonneg (D.pos k).le (sub_nonneg.mpr (mean_le ht _ _))
  have ho : L o ≤ ∑ k, L k := Finset.single_le_sum hL (Finset.mem_univ _)
  have e : ∑ k, L k = value D t - average D P (defend J) := by
    simp [L,value,average,defend,mul_sub,Finset.sum_sub_distrib]
  rw [e] at ho
  simp only [L,hw,if_true] at ho
  linarith [price hN _ (cheap D P)]

lemma gap_lower {t : ℝ} (ht : MaxRatio c t) (a : Act c []) (S : Finset ℕ) :
    ∑ b ∈ S, a.p b * (2+3*t - paid calling true b) ≤
      (2+3*t) - mean a (paid calling true) := by
  have h := (a.prob.mul_right (2+3*t)).sub
    (bound a 5 (fun b _ => paid_bound true b)).hasSum
  simp only [one_mul,← mul_sub] at h
  change _ ≤ 2+3*t - ∑' b, a.p b * paid calling true b
  rw [← h.tsum_eq]
  refine h.summable.sum_le_tsum _ fun b _ => ?_
  rcases (a.nn b).eq_or_lt with hb|hb
  · simp [← hb]
  exact mul_nonneg hb.le (sub_nonneg.mpr (paid_le ht a true b hb))

lemma escape {P : Policy none I} {Q : Policy none J} (hN : Nash D A ε P Q u)
    (o : Ω) (hw : D.win (D.x o) = true) (n : ℕ) :
    D.mass o * ((∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b) *
      (3 * (1 - ratio n))) ≤ 2 * ε := by
  have hl : value D 1 ≤ u + ε :=
    le_of_tendsto (vlim D) (Eventually.of_forall fun _ => pressure hN (by simp [Fits]))
  refine le_trans ?_ (gap_upper hN infinite_ratio hl o hw)
  apply mul_le_mul_of_nonneg_left _ (D.pos o).le
  refine le_trans ?_ (gap_lower infinite_ratio _ (Finset.range (n+3)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ ((P _ []).nn _)
  rw [Finset.mem_range] at hb
  match b with
  | 0 => simp only [paid]; linarith [ratio_pos n]
  | 1 => norm_num [paid,amount]; linarith [ratio_pos n]
  | k+2 =>
    rw [call_paid,if_pos rfl]
    linarith [ratio_mono.monotone (show k ≤ n by omega)]

end
end MO439216

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


lemma finite_limit (D : River Ω I J) (P : Policy (some s) I) (R : Response J) :
    Tendsto (score D P (react R (some s)) false) atTop (nhds (average D P R)) := by
  refine react_limit _ _ _ (s+5) ?_
  intro o a m ha
  match a with
  | 0 => simp [cut]; linarith [(Nat.cast_nonneg (α:=ℝ) s)]
  | 1 => cases D.win (D.x o) <;> norm_num [cut,amount] <;> linarith [Nat.cast_nonneg (α:=ℝ) s]
  | k+2 =>
    have h := ((P (D.x o) []).legal _ ha (by omega)).2.1 s rfl
    have he : ((min (k+3) m:ℕ):ℝ) ≤ (s:ℝ)+3 := by
      exact_mod_cast (show min (k+3) m ≤ s+3 by omega)
    let r := R.v (D.y o) k
    have hr : 0 ≤ r ∧ r ≤ 1 := R.v01 _ _
    have h1 := mul_le_of_le_one_left (show 0 ≤ ((min (k+3) m:ℕ):ℝ) by positivity) hr.2
    have h0 := mul_nonneg hr.1 (show 0 ≤ ((min (k+3) m:ℕ):ℝ) by positivity)
    simp only [r] at h0 h1 hr
    cases D.win (D.x o) <;> simp only [cut,amount,Bool.false_eq_true,↓reduceIte, abs_le]
      <;> constructor <;> linarith

lemma no_nash (D : River Ω I J) (A : Bool) (P : Policy none I)
    (Q : Policy none J) (u : ℝ) : ¬Nash D A 0 P Q u := by
  intro hN
  obtain ⟨o,ho⟩ := D.strong
  let a := P (D.x o) []
  have he : ∀ b, a.p b = 0 := by
    intro b
    by_contra h
    have hb := lt_of_le_of_ne (a.nn b) (Ne.symm h)
    have hp : 0 < ∑ k ∈ Finset.range (b+3), a.p k :=
      hb.trans_le (Finset.single_le_sum (fun k _ => a.nn k)
        (Finset.mem_range.mpr (by omega)))
    have hd := sub_pos.mpr (ratio_lt b)
    have hr := mul_pos (D.pos o) (mul_pos hp (mul_pos (show (0:ℝ)<3 by norm_num) hd))
    have hn := escape hN o ho b
    simp only [a] at hr
    linarith
  have hp := a.prob.tsum_eq
  simp [he] at hp

lemma finite_value {P : Policy (some s) I} {Q : Policy (some s) J}
    (hN : Nash D A 0 P Q u) : u = value D (ratio s) := by
  have hb := pressure hN (s:=s) (by simp [Fits])
  linarith [price hN _ (cheap D P), ceiling (finite_ratio s) D P]

lemma only_raise {P : Policy (some s) I} {Q : Policy (some s) J}
    (hN : Nash D A 0 P Q u) (o : Ω) (hw : D.win (D.x o) = true)
    (b : ℕ) (hb : 0 < (P (D.x o) []).p b) : b = s+2 := by
  have hm := gap_upper hN (finite_ratio s) (pressure hN (s:=s) (by simp [Fits])) o hw
  have hl := gap_lower (finite_ratio s) (P (D.x o) []) {b}
  rw [Finset.sum_singleton] at hl
  have hgt : 2 + 3*ratio s ≤ paid calling true b := by
    by_contra! H
    have hp := mul_pos (D.pos o) ((mul_pos hb (sub_pos.mpr H)).trans_le hl)
    linarith
  match b with
  | 0 => simp only [paid] at hgt; linarith [ratio_pos s]
  | 1 => norm_num [paid,amount] at hgt; linarith [ratio_pos s]
  | k+2 =>
    have hc := ((P (D.x o) []).legal _ hb (by omega)).2.1 s rfl
    rw [call_paid,if_pos rfl] at hgt
    have := ratio_mono.le_iff_le.mp (show ratio s ≤ ratio k by linarith)
    omega

lemma strong_shove {P : Policy (some s) I} {Q : Policy (some s) J}
    (hN : Nash D A 0 P Q u) (o : Ω) (hw : D.win (D.x o) = true) :
    (P (D.x o) []).p (s+2) = 1 := by
  let a := P (D.x o) []
  have hn : ∀ b, b ≠ s+2 → a.p b = 0 := by
    intro b hb
    rcases (a.nn b).eq_or_lt with hz|hz
    · exact hz.symm
    exact (hb (only_raise hN o hw b hz)).elim
  rw [← a.prob.tsum_eq,tsum_eq_single _ hn]

end
end MO439216

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


def impact (s : ℕ) (w : Bool) : ℝ := if w then s+1 else -(s+5:ℝ)

lemma mean_shift (a : Act (some s) []) (w : Bool) (r : ℕ → ℝ)
    (d : ℝ) (hr : ∀ k, r k = calling k + if k = s then d else 0) :
    mean a (paid r w) = mean a (paid calling w) + a.p (s+2) * (d * impact s w) := by
  have e : (fun b => a.p b * paid r w b) =
      (fun b => a.p b * paid calling w b +
        if b = s+2 then a.p (s+2) * (d * impact s w) else 0) := by
    funext b
    match b with
    | 0 => simp [paid]
    | 1 => simp [paid]
    | k+2 =>
      by_cases hk : k = s
      · subst k
        cases w <;> simp [paid, hr, amount, impact] <;> ring
      · simp [paid, hr, hk]
  unfold mean
  rw [e]
  exact ((bound a 5 (fun b _ => paid_bound w b)).hasSum.add
    (hasSum_ite_eq (s+2) (a.p (s+2) * (d * impact s w)))).tsum_eq

lemma perturb (s : ℕ) (D : River Ω I J) (f : J → ℝ) :
    ∃ (R : Response J) (d : ℝ), 0 < d ∧ ∀ o k,
      R.v (D.y o) k = calling k + if k = s then d * f (D.y o) else 0 := by
  classical
  let M := 1 + ∑ o, |f (D.y o)|
  have hM : 0 < M := by unfold M; positivity
  let b := min (calling s) (1-calling s)
  have hb : 0 < b := lt_min (call_pos s) (sub_pos.mpr (call_lt s))
  let d := b / M
  have hd : 0 < d := div_pos hb hM
  let g := fun j => if |f j| ≤ M then d*f j else 0
  have hg (j : J) : |g j| ≤ b := by
    unfold g
    split_ifs with h
    · rw [abs_mul,abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left h hd.le).trans_eq (div_mul_cancel₀ b hM.ne')
    · simpa using hb.le
  let r := fun j k => calling k + if k = s then g j else 0
  have hr (j : J) (k : ℕ) : 0 ≤ r j k ∧ r j k ≤ 1 := by
    by_cases e : k = s
    · subst k
      simp only [r, if_true]
      have hl : b ≤ calling s := min_le_left _ _
      have hu : b ≤ 1 - calling s := min_le_right _ _
      constructor <;> linarith [(abs_le.mp (hg j)).1,(abs_le.mp (hg j)).2]
    · simpa [r,e] using And.intro (call_pos k).le (call_lt k).le
  refine ⟨⟨r,hr⟩, d, hd, ?_⟩
  intro o k
  have e : |f (D.y o)| ≤ M := by
    unfold M
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (fun j _ => abs_nonneg (f (D.y j))) (Finset.mem_univ o)
  simp [r,g,e]

lemma mass_le {P : Policy (some s) I} {Q : Policy (some s) J}
    (hN : Nash D A 0 P Q u) (f : J → ℝ) :
    raiseMass D P s f ≤ (1 + ratio s) * winMass D f := by
  obtain ⟨R, d, hd, he⟩ := perturb s D f
  have hv := finite_value hN
  have hl := price hN _ (finite_limit D P R)
  have hq : average D P (defend J) ≤ average D P R := by
    linarith [ceiling (finite_ratio s) D P]
  have identity :
      average D P R - average D P (defend J) =
        (d * (s+5:ℝ)) * ((1+ratio s) * winMass D f - raiseMass D P s f) := by
    unfold average winMass raiseMass
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mean_shift _ _ _ _ (he o), show (defend J).v (D.y o) = calling from rfl]
    by_cases hw : D.win (D.x o) = true
    · rw [strong_shove hN o hw]
      simp only [impact,hw,if_true]
      linear_combination - D.mass o * d * f (D.y o) * ratio_eq s
    · simp [impact,hw]
      ring
  have hp : 0 < d * (s+5:ℝ) := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (identity ▸ sub_nonneg.mpr hq) hp)

lemma mass_eq {P : Policy (some s) I} {Q : Policy (some s) J}
    (hN : Nash D A 0 P Q u) (f : J → ℝ) :
    raiseMass D P s f = (1 + ratio s) * winMass D f := by
  refine le_antisymm (mass_le hN f) ?_
  have a : raiseMass D P s (-f) = - raiseMass D P s f := by
    simp [raiseMass, Finset.sum_neg_distrib]
  have b : winMass D (-f) = - winMass D f := by
    unfold winMass
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro o _
    split <;> simp
  have h := mass_le hN (-f)
  rw [a,b,mul_neg] at h
  exact neg_le_neg_iff.mp h

/-- Charging every non-shove the full calling price forces any remaining
weak probability onto folds. -/
lemma fold_or_shove {P : Policy (some s) I} {Q : Policy (some s) J}
    (hN : Nash D A 0 P Q u) (o : Ω) (a : ℕ)
    (ha : 0 < (P (D.x o) []).p a) : a = 0 ∨ a = s+2 := by
  let r := fun k => if k = s then calling k else 1
  have rh (k) : 0 ≤ r k ∧ r k ≤ 1 := by
    unfold r
    split
    · exact ⟨(call_pos _).le,(call_lt _).le⟩
    · norm_num
  let R : Response J := ⟨fun _ => r,fun _ => rh⟩
  let v := fun k => if D.win (D.x k) then 2 + 3*ratio s else -1
  let p := fun k => P (D.x k) []
  let g := fun k => paid r (D.win (D.x k))
  have he (k) (b) (hb : 0 < (p k).p b) : g k b ≤ v k ∧ (g k b = v k → b = 0 ∨ b = s+2) := by
    by_cases hw : D.win (D.x k) = true
    · have h := only_raise hN k hw _ hb
      subst b
      have e : paid r true (s+2) = paid calling true (s+2) := by simp [paid,r]
      simp [g,v,hw,e,call_paid]
    · have hw' : D.win (D.x k) = false := by simp [hw]
      simp only [g,v,hw',Bool.false_eq_true,↓reduceIte]
      match b with
      | 0 => norm_num [paid]
      | 1 => norm_num [paid,amount]
      | t+2 =>
        by_cases ht : t = s
        · subst t
          have e : paid r false (s+2) = paid calling false (s+2) := by simp [paid,r]
          simp [e,call_paid]
        · have z : paid r false (t+2) < -1 := by
            simp [paid,amount,r,ht]; linarith [(Nat.cast_nonneg (α:=ℝ) t)]
          exact ⟨z.le,fun h => (z.ne h).elim⟩
  have hsumm (k) : Summable (fun b => (p k).p b * g k b) := by
    refine summable_of_ne_finset_zero (s := Finset.range (s+3)) ?_
    intro b hb
    rw [Finset.mem_range] at hb
    rcases ((p k).nn b).eq_or_lt with hz|hz
    · simp [← hz]
    · have h2 := ((p k).legal _ hz (by omega)).2.1 s rfl
      omega
  have hs (k) : HasSum (fun b => (p k).p b * (v k - g k b))
      (v k - mean (p k) (g k)) := by
    simpa [← mul_sub,mean] using (((p k).prob.mul_right (v k)).sub (hsumm k).hasSum)
  have hn (k b) : 0 ≤ (p k).p b * (v k - g k b) := by
    rcases ((p k).nn b).eq_or_lt with hz|hz
    · simp [← hz]
    · exact mul_nonneg hz.le (sub_nonneg.mpr (he k b hz).1)
  let L k := D.mass k * (v k - mean (p k) (g k))
  have hL (k) (_ : k ∈ Finset.univ) : 0 ≤ L k :=
    mul_nonneg (D.pos k).le ((hs k).nonneg (hn k))
  have e : ∑ k, L k = value D (ratio s) - average D P R := by
    simp [L,v,p,g,value,average,R,mul_sub,Finset.sum_sub_distrib]
  have hl := price hN _ (finite_limit D P R)
  have hlo : L o ≤ ∑ k, L k := Finset.single_le_sum hL (Finset.mem_univ o)
  rw [e] at hlo
  have h0 : L o ≤ 0 := by linarith [finite_value hN]
  refine (he o a ha).2 ?_
  by_contra ht
  have hg := lt_of_le_of_ne (he o a ha).1 ht
  have hp := (hs o).summable.tsum_pos (hn o) a (mul_pos ha (sub_pos.mpr hg))
  rw [(hs o).tsum_eq] at hp
  exact not_lt.mpr h0 (mul_pos (D.pos o) hp)

end
end MO439216

namespace MO439216
open OMA.S_mo_439216 Filter
noncomputable section

variable {Ω I J : Type} [Fintype Ω] {D : River Ω I J} {c : Option ℕ}
  {h : List ℕ} {s : ℕ} {A : Bool} {ε u : ℝ}


/-- The concrete correlated deal given in the problem header. -/
def exampleRiver : River (Fin 3 × Bool) (Fin 3) Bool where
  x := Prod.fst
  y := Prod.snd
  win i := decide (i = 0)
  frac i := if i = 1 then 1/4 else 3/4
  mass o := if o.1 = 0 then (if o.2 then 3 else 5)/24
            else if o.1 = 1 then (if o.2 then 6 else 2)/24
            else (if o.2 then 2 else 6)/24
  pos o := by split_ifs <;> norm_num
  total := by norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  strong := ⟨(0,true),rfl⟩
  bounds i := by split_ifs <;> norm_num
  balance f := by
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,
      show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
    ring


end
end MO439216


open OMA.S_mo_439216 MO439216

theorem OMA.solution : type_of% @OMA.S_mo_439216.main := by
  intro Ω I J _ D A
  refine ⟨?_, vlim D, no_nash D A, fun _ h => infinite_ex D A h, ?_⟩
  · intro s
    exact ⟨finite_ex D A s,fun _ _ _ hN =>
      ⟨finite_value hN,strong_shove hN,fold_or_shove hN,mass_eq hN⟩⟩
  · exact fun _ _ _ _ hN => escape hN
