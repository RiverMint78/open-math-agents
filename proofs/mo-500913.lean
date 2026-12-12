import OMAStatements.S_mo_500913

/-!
# Two sheared rows and a local obstruction to tiling

The core of each row is a parallelogram of width one whose sides have
slope one. Reflection reverses the shear. Along a line through the
wall, moving out from the middle, one row sweeps across the tile
indices at speed at least one per unit of vertical displacement.
Together the two rows sweep at least n, with equality attained by
a line joining seams in the outer boundary.

Every copy in any packing by this polygon has a corner that is
exposed to the complement. This gives a universal upper bound for
the crossing thickness of any wall made with this same polygon.

The outer ends have three short roof edges. To exclude a plane tiling
we sample 48 evenly spaced rays around a corner, rotated by a small
positive angle tending to zero with their radius. This perturbation
avoids boundary ambiguities. A tile meeting the corner takes
6, 8, 18, 20, 21, 23, 24 or 48 samples, according to its active sides.
One of the roof corners takes 23. A sum of the remaining counts cannot
be 25. Compactness and an interior ball give the needed local finiteness.
-/

namespace OMA.S_mo_500913
noncomputable section
open Real

def θ := π / 24

lemma θ_pos : 0 < θ := by unfold θ; positivity

def dir : ℕ → ℝ
  | 0 => 0
  | 1 => π / 4
  | 2 => π - 2 * θ
  | 3 => π + θ
  | 4 => π + 2 * θ
  | 5 => π + π / 4
  | _ => 2 * π

lemma dir_turn (i : Fin 6) :
    0 < dir (i.val+1) - dir i.val ∧ dir (i.val+1) - dir i.val < π := by
  fin_cases i <;> norm_num [dir, θ] <;> constructor <;> linarith [Real.pi_pos]

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

def Wall (P : Set Point) (n : ℕ) : Prop :=
  ∃ (h : ℝ → ℝ) (H B : ℝ), Continuous h ∧ 0 < H ∧
    (∀ x, H ≤ h x ∧ h x ≤ B) ∧
    (∀ z : Point, (∃ k, z ∈ piece P k) ↔ |z.2| ≤ h (z.1 - |z.2|)) ∧
    (∀ k l, k ≠ l → Disjoint (interior (piece P k)) (interior (piece P l))) ∧
    ∀ m b : ℝ, ∃ a : Fin n → Index, Function.Injective a ∧
      ∀ i, ∃ y : ℝ, |y| < H ∧ (b + m * y,y) ∈ interior (piece P (a i))

def brick (F : ℝ → ℝ) (H : ℝ) : Set Point :=
  {z | 0 ≤ z.2 ∧ 0 ≤ z.1-z.2 ∧ z.1-z.2 ≤ 1 ∧ z.2 ≤ H + F (z.1-z.2)}

variable {F : ℝ → ℝ} {H : ℝ}

lemma core_inside (hn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ F t) {b : Bool} {r : ℤ}
    {x y : ℝ} (h₁ : 0 < (if b then -y else y)) (h₂ : (if b then -y else y) < H)
    (h₃ : 0 < x - r - (if b then -y else y)) (h₄ : x - r - (if b then -y else y) < 1) :
    (x,y) ∈ interior (piece (brick F H) (b,r)) := by
  let f : Point → ℝ := fun z => if b then -z.2 else z.2
  let g : Point → ℝ := fun z => z.1 - r - f z
  have hf : Continuous f := by unfold f; cases b <;> simp <;> fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  let U := {z | 0 < f z ∧ f z < H ∧ 0 < g z ∧ g z < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const hf).inter
    ((isOpen_lt hf continuous_const).inter
    ((isOpen_lt continuous_const hg).inter (isOpen_lt hg continuous_const)))
  have hs : U ⊆ piece (brick F H) (b,r) := by
    rintro z ⟨a,c,d,e⟩
    exact ⟨a.le,d.le,e.le,c.le.trans (le_add_of_nonneg_right (hn _ d.le e.le))⟩
  exact interior_maximal hs ho ⟨h₁,h₂,h₃,h₄⟩

lemma brick_interior (hn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ F t) (hH : 0 < H) :
    (interior (brick F H)).Nonempty := by
  have he : piece (brick F H) (false,0) = brick F H := by
    ext z
    simp [piece]
  rw [← he]
  exact ⟨(H/2 + 1/2,H/2), core_inside hn (by simp; linarith) (by simp; linarith)
    (by simp) (by simp; linarith)⟩

lemma same_brick {k l : Index} {z : Point}
    (hk : z ∈ interior (piece (brick F H) k))
    (hl : z ∈ interior (piece (brick F H) l)) : k = l := by
  have hkl : piece (brick F H) k ∩ piece (brick F H) l ∈ nhds z :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp hk) (mem_interior_iff_mem_nhds.mp hl)
  obtain ⟨ε,he,hB⟩ := Metric.mem_nhds_iff.mp hkl
  obtain ⟨a,b⟩ := hB (show (z.1,z.2-ε/2) ∈ Metric.ball z ε by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  obtain ⟨c,d⟩ := hB (show (z.1,z.2+ε/2) ∈ Metric.ball z ε by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  have hf : k.1 = l.1 := by
    have ha := a.1
    have hb := b.1
    have hc := c.1
    have hd := d.1
    cases ek : k.1 <;> cases el : l.1 <;> simp [ek,el] at * <;> linarith
  apply Prod.ext hf
  obtain ⟨a',b'⟩ := hB (show (z.1-ε/2,z.2) ∈ Metric.ball z ε by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  obtain ⟨c',d'⟩ := hB (show (z.1+ε/2,z.2) ∈ Metric.ball z ε by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  have ha := a'.2.1
  have hb := b'.2.1
  have hc := c'.2.2.1
  have hd := d'.2.2.1
  simp only [hf] at ha hb hc hd
  have h : (k.2 : ℝ) < l.2 + 1 := by linarith
  have h' : (l.2 : ℝ) < k.2 + 1 := by linarith
  have i₁ : k.2 < l.2 + 1 := by exact_mod_cast h
  have i₂ : l.2 < k.2 + 1 := by exact_mod_cast h'
  omega

lemma cover (hf : F 0 = F 1) (H : ℝ) (z : Point) :
    (∃ k, z ∈ piece (brick F H) k) ↔ |z.2| ≤ H + F (Int.fract (z.1 - |z.2|)) := by
  constructor
  · rintro ⟨⟨b,r⟩,h₀,h₁,h₂,h₃⟩
    have ha : (if b then -z.2 else z.2) = |z.2| := by
      cases b <;> simp at h₀ ⊢
      · exact (abs_of_nonneg h₀).symm
      · exact (abs_of_nonpos h₀).symm
    simp only [ha,sub_right_comm z.1 (r : ℝ) |z.2|] at h₁ h₂ h₃
    rw [← Int.fract_sub_intCast (z.1 - |z.2|) r]
    rcases h₂.eq_or_lt with e | e
    · rw [e] at h₃ ⊢
      simpa [hf] using h₃
    rw [Int.fract_eq_self.mpr ⟨h₁,e⟩]
    exact h₃
  · intro h
    let t := z.1 - |z.2|
    let b := decide (z.2 < 0)
    have ha : (if b then -z.2 else z.2) = |z.2| := by
      by_cases h' : z.2 < 0
      · simp [b,h',abs_of_neg h']
      · simp [b,h',abs_of_nonneg (not_lt.mp h')]
    refine ⟨(b,⌊t⌋), ?_⟩
    change 0 ≤ (if b then -z.2 else z.2) ∧ _
    simp only [ha,sub_right_comm z.1 (⌊t⌋ : ℝ) |z.2|]
    exact ⟨abs_nonneg _, Int.fract_nonneg t, (Int.fract_lt_one t).le, h⟩

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

/-- A sweep through an open interval of length L hits the interiors
of at least ⌈L⌉ integral slabs. No endpoint receives credit. -/
lemma sweep (b d H : ℝ) (hp : 0 < H) :
    ∃ k : Fin ⌈|d| * H⌉₊ → ℤ, Function.Injective k ∧
      ∀ i, ∃ r, 0 < r ∧ r < H ∧ (k i : ℝ) < b + d*r ∧ b + d*r < (k i : ℝ)+1 := by
  have hi (i : Fin ⌈|d| * H⌉₊) : (i.val : ℝ) < |d| * H := Nat.lt_ceil.mp i.isLt
  rcases le_or_gt 0 d with h | h
  · let k : Fin ⌈|d| * H⌉₊ → ℤ := fun i => ⌊b⌋ + i.val
    refine ⟨k,?_,?_⟩
    · intro i j h
      apply Fin.ext
      dsimp [k] at h
      omega
    intro i
    have ht := (hi i).trans_eq (congrArg (fun z => z*H) (abs_of_nonneg h))
    have hd : 0 < d := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn hp.le, Nat.cast_nonneg (α := ℝ) i.val]
    have hk : (k i : ℝ) < b + d*H := by
      simp only [k,Int.cast_add,Int.cast_natCast]
      linarith [Int.floor_le b]
    have hk' : b < (k i : ℝ)+1 := by
      simp only [k,Int.cast_add,Int.cast_natCast]
      linarith [Int.lt_floor_add_one b,Nat.cast_nonneg (α := ℝ) i.val]
    obtain ⟨x,hx,hy⟩ := exists_between (show max b (k i : ℝ) <
        min (b + d*H) ((k i : ℝ)+1) by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      exact ⟨⟨by linarith [mul_pos hd hp],hk'⟩,⟨hk,by linarith⟩⟩)
    rw [max_lt_iff] at hx
    rw [lt_min_iff] at hy
    refine ⟨(x-b)/d,div_pos (sub_pos.mpr hx.1) hd,(div_lt_iff₀ hd).mpr ?_,?_⟩
    · linarith [hy.1]
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact ⟨hx.2,hy.2⟩
  · let k : Fin ⌈|d| * H⌉₊ → ℤ := fun i => ⌈b⌉ - 1 - i.val
    refine ⟨k,?_,?_⟩
    · intro i j h
      apply Fin.ext
      dsimp [k] at h
      omega
    intro i
    have ht := (hi i).trans_eq (congrArg (fun z => z*H) (abs_of_neg h))
    have hk : (k i : ℝ) < b := by
      dsimp [k]
      push_cast
      linarith [Int.ceil_lt_add_one b,Nat.cast_nonneg (α := ℝ) i.val]
    have hk' : b + d*H < (k i : ℝ)+1 := by
      dsimp [k]
      push_cast
      linarith [Int.le_ceil b]
    obtain ⟨x,hx,hy⟩ := exists_between (show max (b+d*H) (k i : ℝ) <
        min b ((k i : ℝ)+1) by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      exact ⟨⟨by linarith [mul_neg_of_neg_of_pos h hp],hk'⟩,⟨hk,by linarith⟩⟩)
    rw [max_lt_iff] at hx
    rw [lt_min_iff] at hy
    refine ⟨(x-b)/d,div_pos_of_neg_of_neg (sub_neg.mpr hy.1) h,
      (div_lt_iff_of_neg h).mpr ?_,?_⟩
    · linarith [hx.1]
    rw [mul_div_cancel₀ _ h.ne, add_sub_cancel]
    exact ⟨hx.2,hy.2⟩

/-- Both rows contribute. Even if a line follows a seam of one row,
the other row contributes the entire required length. -/
lemma double_sweep {F : ℝ → ℝ} (hn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ F t)
    {n : ℕ} (hn' : 0 < n) (m b : ℝ) :
    ∃ a : Fin n → Index, Function.Injective a ∧
      ∀ i, ∃ y : ℝ, |y| < (n : ℝ)/2 ∧
        (b + m * y,y) ∈ interior (piece (brick F (n/2)) (a i)) := by
  let H := (n : ℝ)/2
  have hH : 0 < H := by unfold H; positivity
  let K := ⌈|m-1| * H⌉₊
  let L := ⌈|-m-1| * H⌉₊
  have hK : (1-m)*H ≤ K := le_trans
    (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (m-1)]) hH.le)
    (Nat.le_ceil (|m-1| * H))
  have hL : (1+m)*H ≤ L := le_trans
    (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (-m-1)]) hH.le)
    (Nat.le_ceil (|-m-1| * H))
  have hKL : n ≤ K + L := by
    have he : (n : ℝ) = 2*H := by unfold H; ring
    exact_mod_cast (show (n : ℝ) ≤ (K : ℝ) + L by linarith)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin K ⊕ Fin L) by simpa using hKL)
  obtain ⟨k,hk,hit⟩ := sweep b (m-1) H hH
  obtain ⟨l,hl,hit'⟩ := sweep b (-m-1) H hH
  let j : Fin K ⊕ Fin L → Index := Sum.elim (fun i => (false,k i)) (fun i => (true,l i))
  have hj : Function.Injective j := by
    rintro (i|i) (t|t) he <;> simp [j] at he ⊢
    · exact hk he
    · exact hl he
  refine ⟨j ∘ e,hj.comp e.injective,?_⟩
  intro i
  simp only [Function.comp_apply]
  cases e i with
  | inl a =>
    obtain ⟨r,hr,hr',h₁,h₂⟩ := hit a
    refine ⟨r,(abs_of_pos hr).trans_lt hr',?_⟩
    change (b+m*r,r) ∈ interior (piece _ (false,k a))
    exact core_inside hn hr hr' (by simp; linarith) (by simp; linarith)
  | inr a =>
    obtain ⟨r,hr,hr',h₁,h₂⟩ := hit' a
    refine ⟨-r,by simpa [abs_of_pos hr] using hr',?_⟩
    change (b+m*(-r),-r) ∈ interior (piece _ (true,l a))
    exact core_inside hn (by simpa using hr) (by simpa using hr') (by simp; linarith) (by simp; linarith)

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

lemma make_wall {F : ℝ → ℝ} (hc : Continuous F) (hf : F 0 = F 1)
    (hn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ F t) {B : ℝ}
    (hb : ∀ t, 0 ≤ t → t ≤ 1 → F t ≤ B) {n : ℕ} (hpos : 0 < n) :
    Wall (brick F (n/2)) n := by
  refine ⟨fun x => (n : ℝ)/2 + F (Int.fract x),n/2,n/2+B,
    continuous_const.add (hc.continuousOn.comp_fract'' hf),by positivity,?_,
    cover hf _,?_,double_sweep hn hpos⟩
  · exact fun t => ⟨le_add_of_nonneg_right (hn _ (Int.fract_nonneg t)
      (Int.fract_lt_one t).le), add_le_add_right (hb _ (Int.fract_nonneg t)
      (Int.fract_lt_one t).le) _⟩
  intro k l h
  exact Set.disjoint_left.mpr fun _ hk hl => h (same_brick hk hl)

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

/-- The roof in shear coordinates t = x − y. In ordinary coordinates
its three slopes are p, q, −p. -/
def roof (p q u t : ℝ) : ℝ :=
  min (p*t/(1-p)) (min ((q*t+(p-q)*u)/(1-q)) (p*(1-t)/(1+p)))

structure Slopes (p q u : ℝ) : Prop where
  positive : 0 < q
  below : q < p
  small : p < 1
  step : 0 < u
  room : 2*u < 1
  fit : p*(1-2*u) = (p+q)*u

namespace Slopes
variable {p q u : ℝ} (s : Slopes p q u)
include s

lemma roof_data : Continuous (roof p q u) ∧ roof p q u 0 = roof p q u 1 ∧
    (∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ roof p q u t) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → roof p q u t ≤ p/(1-p)) := by
  have hp := s.positive.trans s.below
  have hr := sub_pos.mpr s.small
  have hq := s.positive
  have hq' := sub_pos.mpr (s.below.trans s.small)
  have hq'' := sub_pos.mpr s.below
  have hu := s.step
  have pos (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1) : 0 ≤ roof p q u t := by
    have := sub_nonneg.mpr h
    simp only [roof, le_min_iff]
    exact ⟨by positivity,by positivity,by positivity⟩
  refine ⟨by unfold roof; fun_prop,?_,pos,?_⟩
  · have h₀ := pos 0 le_rfl zero_le_one
    have h₁ := pos 1 zero_le_one le_rfl
    apply le_antisymm
    · exact (min_le_left _ _).trans (by simpa using h₁)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simpa using h₀))
  exact fun t _ ht => (min_le_left _ _).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hp.le ht) hr.le)

lemma roof_iff (H : ℝ) (z : Point) :
    z ∈ brick (roof p q u) H ↔
      0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ z.2+1 ∧
      z.2-H ≤ p*(z.1-H) ∧
      z.2-H ≤ q*(z.1-H)+(p-q)*u ∧
      z.2-H ≤ p*(1-(z.1-H)) := by
  have hp := s.positive.trans s.below
  simp only [brick,Set.mem_ofPred_eq,roof]
  rw [← sub_le_iff_le_add']
  simp only [le_min_iff,
    le_div_iff₀ (sub_pos.mpr s.small),le_div_iff₀ (sub_pos.mpr (s.below.trans s.small)),
    le_div_iff₀ (show 0 < 1+p by positivity)]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨h₀,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨h₀,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Slopes
end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

/-- No extra slab can be hit beyond a seam at the outside boundary.
The last roof slope in shear coordinates is p/(1+p) < 1/2. -/
lemma slab_limit {p q u H v N r x : ℝ} {j : ℤ} (s : Slopes p q u)
    (hv : 0 < v) (hv' : v ≤ 2) (he : v*H = N) (hr : r ≠ 0) (hr' : r ≠ H)
    (hx : x-r = -v*r) (hz : (x-j,r) ∈ brick (roof p q u) H) :
    (j : ℝ) < 0 ∧ -N < (j : ℝ)+1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hz
  dsimp only at h₀ h₁ h₂ h₃
  have hp := s.positive.trans s.below
  constructor
  · linarith [mul_pos hv (lt_of_le_of_ne h₀ (Ne.symm hr))]
  by_contra! h
  have hg : 0 < r-H := by
    have hh : H ≤ r := le_of_mul_le_mul_left (by linarith) hv
    exact sub_pos.mpr (lt_of_le_of_ne hh (Ne.symm hr'))
  have ht : r-H ≤ p*(1-(x-j-r))/(1+p) := by
    rw [sub_le_iff_le_add']
    exact h₃.trans (add_le_add_right ((min_le_right _ _).trans (min_le_right _ _)) H)
  have hu := (le_div_iff₀ (show 0 < 1+p by positivity)).mp ht
  have hw : 1-(x-j-r) ≤ v*(r-H) := by linarith
  have hl : p*(1-(x-j-r)) ≤ p*(2*(r-H)) :=
    mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hv' hg.le)) hp.le
  linarith [mul_pos hg (sub_pos.mpr s.small)]

theorem sharp_line {p q u : ℝ} (s : Slopes p q u) {n : ℕ} (hn : 2 ≤ n) :
    Sharp (brick (roof p q u) (n/2)) n := by
  let H := (n : ℝ)/2
  let m := 1-1/H
  have hH : 1 ≤ H := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [H]
    linarith
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hm : 0 ≤ m := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hm' : m < 1 := sub_lt_self _ (by positivity)
  have hm₁ : (1-m)*H = 1 := by dsimp [m]; field_simp; ring
  have hm₂ : (1+m)*H = n-1 := by
    have hn' : (n : ℝ) = 2*H := by dsimp [H]; ring
    linarith
  let g : ℕ → Index := fun i => (true,-(i : ℤ)-1)
  let U := (Finset.range (n-1)).image g
  have hg : Function.Injective g := by
    intro i j h
    simp [g] at h
    omega
  have he : (false,-1) ∉ U := by simp [U,g]
  refine ⟨m,0,insert (false,-1) U,?_,?_⟩
  · rw [Finset.card_insert_of_notMem he,show U.card = n-1 by
      simp [U,Finset.card_image_of_injective _ hg]]
    omega
  rintro ⟨b,j⟩ ⟨l,w,hl,hw⟩
  obtain ⟨y,hy,hne⟩ := (Set.Ioo_infinite hl).exists_notMem_finset {0,H,-H}
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hne
  have hz := hw y ⟨hy.1.le,hy.2.le⟩
  cases b
  · change (0+m*y-j,y) ∈ brick (roof p q u) H at hz
    obtain ⟨ha,hb⟩ := slab_limit s (by linarith : 0 < 1-m) (by linarith)
      hm₁ hne.1 hne.2.1 (by ring) hz
    have a : j < 0 := by exact_mod_cast ha
    have b : -1 < j + 1 := by exact_mod_cast hb
    have : j = -1 := by omega
    simp [this]
  · change (0+m*y-j,-y) ∈ brick (roof p q u) H at hz
    obtain ⟨ha,hb⟩ := slab_limit s (by linarith : 0 < 1+m) (by linarith)
      hm₂ (show -y ≠ 0 by exact neg_ne_zero.mpr hne.1)
      (show -y ≠ H by exact fun h => hne.2.2 (by linarith)) (by ring) hz
    have a : j < 0 := by exact_mod_cast ha
    have b : -((n : ℤ)-1) < j + 1 := by exact_mod_cast hb
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(-j-1).toNat, Finset.mem_range.mpr (by omega),?_⟩
    simp [g]
    omega

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

def vertex (p q u H : ℝ) : ℕ → Point
  | 1 => (1,0)
  | 2 => (H+1,H)
  | 3 => (H+2*u,H+(p+q)*u)
  | 4 => (H+u,H+p*u)
  | 5 => (H,H)
  | _ => (0,0)

namespace Slopes
variable {p q u H : ℝ} (s : Slopes p q u) (hH : 0 < H)
include s hH

lemma corners (i : Fin 6) : vertex p q u H i ∈ brick (roof p q u) H := by
  have hp := s.positive.trans s.below
  have hq := s.positive
  have hu := s.step
  have hs := s.small
  have hf := s.fit
  have hr := s.room
  have h₁ := mul_lt_mul_of_pos_right s.below hu
  have h₂ := mul_lt_mul_of_pos_right hs hu
  have h₃ := mul_lt_mul_of_pos_right hs hH
  have h₄ := mul_lt_mul_of_pos_right (s.below.trans hs) hH
  have h₅ := mul_pos hq hu
  have h₆ := mul_pos hp hH
  rw [s.roof_iff]
  fin_cases i <;> norm_num [vertex] <;> repeat' first | constructor | linarith

lemma supports (z : Point) :
    z ∈ brick (roof p q u) H ↔
      ∀ i : Fin 6, leftOf (vertex p q u H i) (vertex p q u H (i.val+1)) z := by
  have hu := s.step
  have hr := sub_pos.mpr s.room
  have hf := s.fit
  let v := vertex p q u H
  have h₀ : leftOf (v 0) (v 1) z ↔ 0 ≤ z.2 := by simp [v,vertex,leftOf]
  have h₁ : leftOf (v 1) (v 2) z ↔ z.1 ≤ z.2 + 1 := by
    simp only [leftOf,v,vertex,add_sub_cancel_right,sub_zero]
    rw [ge_iff_le, mul_le_mul_iff_right₀ hH]
    constructor <;> intro h <;> linarith
  have h₂ : leftOf (v 2) (v 3) z ↔ z.2-H ≤ p*(1-(z.1-H)) := by
    rw [← mul_le_mul_iff_right₀ hr]
    simp only [leftOf,v,vertex,← hf]
    constructor <;> intro h <;> linarith
  have h₃ : leftOf (v 3) (v 4) z ↔ z.2-H ≤ q*(z.1-H)+(p-q)*u := by
    rw [← mul_le_mul_iff_right₀ hu]
    simp only [leftOf,v,vertex]
    constructor <;> intro h <;> linarith
  have h₄ : leftOf (v 4) (v 5) z ↔ z.2-H ≤ p*(z.1-H) := by
    rw [← mul_le_mul_iff_right₀ hu]
    simp only [leftOf,v,vertex]
    constructor <;> intro h <;> linarith
  have h₅ : leftOf (v 5) (v 6) z ↔ z.2 ≤ z.1 := by
    rw [← mul_le_mul_iff_right₀ hH]
    simp only [leftOf,v,vertex]
    constructor <;> intro h <;> linarith
  rw [s.roof_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩ i
    fin_cases i
    · exact h₀.mpr a
    · exact h₁.mpr c
    · exact h₂.mpr f
    · exact h₃.mpr e
    · exact h₄.mpr d
    · exact h₅.mpr b
  intro h
  exact ⟨h₀.mp (h 0),h₅.mp (h 5),h₁.mp (h 1),h₄.mp (h 4),h₃.mp (h 3),h₂.mp (h 2)⟩

end Slopes
end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Real

lemma cos_base : 0 < cos (π/4) := cos_pos_of_mem_Ioo (by
  constructor <;> linarith [Real.pi_pos])

lemma cos_short : 0 < cos θ := cos_pos_of_mem_Ioo (by
  unfold θ; constructor <;> linarith [Real.pi_pos])

lemma cos_long : 0 < cos (2*θ) := cos_pos_of_mem_Ioo (by
  unfold θ; constructor <;> linarith [Real.pi_pos])

lemma choose_step : ∃ u : ℝ, Slopes (tan (2*θ)) (tan θ) u := by
  have h₀ : 0 ∈ Set.Ioo (-(π/2)) (π/2) := by constructor <;> linarith [Real.pi_pos]
  have h₁ : θ ∈ Set.Ioo (-(π/2)) (π/2) := by unfold θ; constructor <;> linarith [Real.pi_pos]
  have h₂ : 2*θ ∈ Set.Ioo (-(π/2)) (π/2) := by unfold θ; constructor <;> linarith [Real.pi_pos]
  have h₃ : π/4 ∈ Set.Ioo (-(π/2)) (π/2) := by constructor <;> linarith [Real.pi_pos]
  have hq : 0 < tan θ := by simpa using strictMonoOn_tan h₀ h₁ θ_pos
  have hpq := strictMonoOn_tan h₁ h₂ (by linarith [θ_pos])
  have hp₁ : tan (2*θ) < 1 := by
    simpa using strictMonoOn_tan h₂ h₃ (by unfold θ; linarith [Real.pi_pos])
  let p := tan (2*θ)
  let q := tan θ
  have hp : 0 < p := hq.trans hpq
  have hd : 0 < 3*p+q := by dsimp [p,q] at *; positivity
  refine ⟨p/(3*p+q),hq,hpq,hp₁,div_pos hp hd,?_,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hd]
    have : 0 < q := hq
    linarith
  change p*(1-2*(p/(3*p+q))) = (p+q)*(p/(3*p+q))
  have hm := div_mul_cancel₀ p hd.ne'
  linarith

lemma right_step {a : ℝ} (ha : 0 < cos a) {x y X Y : ℝ}
    (hx : x < X) (hy : Y - y = (X-x)*tan a) :
    ∃ t : ℝ, 0 < t ∧ (X,Y) = (x+t*cos a, y+t*sin a) := by
  refine ⟨(X-x)/cos a, div_pos (sub_pos.mpr hx) ha, Prod.ext ?_ ?_⟩
  · simp only [div_mul_cancel₀ _ ha.ne']
    ring
  dsimp
  rw [tan_eq_sin_div_cos] at hy
  rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div,mul_div_assoc]
  exact hy

lemma left_step {a : ℝ} (ha : 0 < cos a) {x y X Y : ℝ}
    (hx : X < x) (hy : Y - y = (X-x)*tan a) :
    ∃ t : ℝ, 0 < t ∧ (X,Y) = (x+t*cos (π+a), y+t*sin (π+a)) := by
  have e : π+a = a+π := by ring
  rw [e,cos_add_pi,sin_add_pi]
  refine ⟨(x-X)/cos a, div_pos (sub_pos.mpr hx) ha, Prod.ext ?_ ?_⟩
  · simp only [mul_neg,div_mul_cancel₀ _ ha.ne']
    ring
  dsimp
  rw [tan_eq_sin_div_cos] at hy
  rw [← sub_eq_iff_eq_add',mul_neg,div_mul_eq_mul_div,mul_div_assoc]
  linarith

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Real

lemma vectors {u H : ℝ} (s : Slopes (tan (2*θ)) (tan θ) u) (hH : 0 < H)
    (i : Fin 6) :
    let v := vertex (tan (2*θ)) (tan θ) u H
    ∃ a : ℝ, 0 < a ∧
      v (i.val+1) = ((v i).1 + a * cos (dir i), (v i).2 + a * sin (dir i)) := by
  have hu := s.step
  have hr := s.room
  have hf := s.fit
  fin_cases i <;> norm_num only [Fin.val_mk, Nat.reduceAdd,vertex,dir]
  · exact ⟨1,one_pos,by simp⟩
  · apply right_step cos_base (by linarith)
    rw [tan_pi_div_four]
    ring
  · rw [sub_eq_add_neg π]
    apply left_step (show 0 < cos (-(2*θ)) by simpa using cos_long) (by linarith)
    rw [tan_neg]
    linarith
  · apply left_step cos_short (by linarith)
    ring
  · apply left_step cos_long (by linarith)
    ring
  · apply left_step cos_base (by linarith)
    rw [tan_pi_div_four]
    ring

lemma example_hex {u H : ℝ} (s : Slopes (tan (2*θ)) (tan θ) u) (hH : 0 < H) :
    Hexagon (brick (roof (tan (2*θ)) (tan θ) u) H)
      (vertex (tan (2*θ)) (tan θ) u H) dir :=
  ⟨brick_interior s.roof_data.2.2.1 hH,rfl,rfl,rfl,
    fun i => ⟨s.corners hH i, dir_turn i, vectors s hH i⟩, s.supports hH⟩

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Filter Topology

def probe (z : Point) (k : Fin 48) (r : ℝ) := ray z (k.val * θ + r) r

def ProbeCount (S : Set Point) (z : Point) (n : ℕ) : Prop :=
  ∃ A : Finset (Fin 48), A.card = n ∧
    ∀ k, ∀ᶠ r : ℝ in 𝓝[>] 0, (k ∈ A → probe z k r ∈ interior S) ∧
      (k ∉ A → probe z k r ∉ S)

def CountOK (n : ℕ) : Prop :=
  n = 6 ∨ n = 8 ∨ n = 18 ∨ n = 20 ∨ n = 21 ∨ n = 23 ∨ n = 24 ∨ n = 48

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Filter Topology

private theorem probe_limit (z : Point) (k : Fin 48) :
    Tendsto (probe z k) (𝓝[>] 0) (𝓝 z) := by
  have hc : Continuous (probe z k) := by unfold probe ray; fun_prop
  have h := (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  unfold ContinuousWithinAt at h
  simpa [show probe z k 0 = z by simp [probe, ray]] using h

private theorem remaining_counts {ι : Type} (A : ι → Finset (Fin 48))
    (h : ∀ i, (A i).card = 0 ∨ CountOK (A i).card) (s : Finset ι) :
    let a := ∑ i ∈ s, (A i).card
    a = 0 ∨ 6 ≤ a ∧ (a % 2 = 0 ∨ a = 21 ∨ a = 23 ∨ 27 ≤ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' := h i
    simp only [Finset.sum_insert hi, CountOK] at *
    omega

/-- At a given vertex, nearby sample points see only finitely many
tiles. Their limiting index sets partition the 48 directions. -/
theorem obstruction {P : Set Point} (hP : IsClosed P)
    (hall : ∀ (f : Point ≃ₜ Point), Motion f → ∀ z, f z ∈ P →
      ∃ n, CountOK n ∧ ProbeCount (f ⁻¹' P) z n)
    (hspecial : ∀ (f : Point ≃ₜ Point), Motion f →
      ∃ z, f z ∈ P ∧ ProbeCount (f ⁻¹' P) z 23) :
    ∀ {ι : Type} (f : ι → Point ≃ₜ Point), (∀ i, Motion (f i)) →
    (∀ i j, i ≠ j → Disjoint (interior ((f i) ⁻¹' P)) (interior ((f j) ⁻¹' P))) →
    LocallyFinite (fun i => (f i) ⁻¹' P) →
    ∀ j, ∃ z, f j z ∈ P ∧ z ∉ interior (⋃ i, (f i) ⁻¹' P) := by
  classical
  intro ι f hm hdis hfinite j
  obtain ⟨z, hz, hj⟩ := hspecial (f j) (hm j)
  refine ⟨z,hz,fun hcover => ?_⟩
  obtain ⟨U, hu, hfin⟩ := hfinite z
  let s := hfin.toFinset
  have hjmem : j ∈ s := hfin.mem_toFinset.mpr ⟨z, hz, mem_of_mem_nhds hu⟩
  have hA : ∀ i, ∃ A : Finset (Fin 48),
      (i = j → A.card = 23) ∧ (A.card = 0 ∨ CountOK A.card) ∧
      ∀ k, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (k ∈ A → probe z k r ∈ interior ((f i) ⁻¹' P)) ∧
        (k ∉ A → probe z k r ∉ (f i) ⁻¹' P) := by
    intro i
    by_cases hi : i = j
    · subst i
      obtain ⟨A, hc, hA⟩ := hj
      exact ⟨A, fun _ => hc, Or.inr (by rw [hc]; simp [CountOK]), hA⟩
    by_cases hz' : f i z ∈ P
    · obtain ⟨n, hn, A, hAn, hA⟩ := hall _ (hm i) z hz'
      exact ⟨A, fun he => (hi he).elim, Or.inr (hAn.symm ▸ hn), hA⟩
    · refine ⟨∅, fun he => (hi he).elim, Or.inl rfl, fun k => ?_⟩
      have hout : ((f i) ⁻¹' P)ᶜ ∈ 𝓝 z :=
        (hP.preimage (f i).continuous).isOpen_compl.mem_nhds hz'
      filter_upwards [(probe_limit z k).eventually (eventually_mem_set.mpr hout)] with r hr
      exact ⟨fun he => (Finset.notMem_empty k he).elim, fun _ => hr⟩
  choose A hjcard hok hprobe using hA
  have hpair : (s : Set ι).PairwiseDisjoint A := by
    intro i _ l _ hil
    apply Finset.disjoint_left.mpr
    intro k hki hkl
    obtain ⟨r, hr, hr'⟩ := ((hprobe i k).and (hprobe l k)).exists
    exact Set.disjoint_left.mp (hdis i l hil) (hr.1 hki) (hr'.1 hkl)
  have hfull : s.biUnion A = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro k
    have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ s, k ∉ A i → probe z k r ∉ (f i) ⁻¹' P :=
      (eventually_all_finset s).mpr fun i _ => (hprobe i k).mono fun _ h => h.2
    obtain ⟨r, hr, hr', hrcover⟩ := (he.and ((probe_limit z k).eventually
      (eventually_mem_set.mpr (Filter.inter_mem hu (mem_interior_iff_mem_nhds.mp hcover))))).exists
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hrcover
    have his : i ∈ s := hfin.mem_toFinset.mpr ⟨probe z k r, hi, hr'⟩
    exact Finset.mem_biUnion.mpr ⟨i, his, Classical.byContradiction fun hk => hr i his hk hi⟩
  have hsum := Finset.card_biUnion hpair
  rw [hfull, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_erase_add _ _ hjmem, hjcard j rfl] at hsum
  have := remaining_counts A hok (s.erase j)
  omega

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Metric

/-- The uncovered set is coarsely dense because every copy has a
corner on the boundary. Two open thickenings cover a connected plane. -/
lemma sides_near {ι : Type} {T : ι → Set Point} {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, dist x y ≤ D)
    (corner : ∀ i, ∃ z ∈ T i, z ∉ interior (⋃ i, T i))
    {A B : Set Point} (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : (⋃ i, T i)ᶜ = A ∪ B) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b ≤ 2*(D+1) := by
  have hp : 0 < D+1 := by linarith
  have near (x : Point) : ∃ z ∈ A ∪ B, dist x z < D+1 := by
    by_cases hx : x ∈ ⋃ i, T i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨z,hz,hn⟩ := corner i
      have : ¬ ball z 1 ⊆ ⋃ i, T i := fun h =>
        hn (mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (ball_mem_nhds z zero_lt_one) h))
      obtain ⟨w,hw,hw'⟩ := Set.not_subset.mp this
      rw [← hc]
      refine ⟨w,hw',?_⟩
      rw [mem_ball,dist_comm] at hw
      exact (dist_triangle x z w).trans_lt (add_lt_add_of_le_of_lt (diam i x hi z hz) hw)
    exact ⟨x,by rw [← hc]; exact hx,by simpa using hp⟩
  have cover : Set.univ ⊆ thickening (D+1) A ∪ thickening (D+1) B := by
    intro x _
    obtain ⟨z,hz,h⟩ := near x
    rcases hz with h' | h'
    · exact Or.inl (mem_thickening_iff.mpr ⟨z,h',h⟩)
    exact Or.inr (mem_thickening_iff.mpr ⟨z,h',h⟩)
  have hu := ha.mono (self_subset_thickening hp A)
  have hv := hb.mono (self_subset_thickening hp B)
  obtain ⟨x,_,hx,hy⟩ := isPreconnected_univ _ _ isOpen_thickening isOpen_thickening cover
    (by simpa using hu) (by simpa using hv)
  obtain ⟨a,ha',hd⟩ := mem_thickening_iff.mp hx
  obtain ⟨b,hb',hd'⟩ := mem_thickening_iff.mp hy
  exact ⟨a,ha',b,hb',by linarith [dist_triangle_left a b x]⟩

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

private def radialSq (x y : Point) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2

private lemma ray_sq (y : Point) (a r : ℝ) : radialSq (ray y a r) y = r^2 := by
  simp only [radialSq, ray, add_sub_cancel_left, mul_pow, ← mul_add,
    Real.cos_sq_add_sin_sq, mul_one]

private lemma motion_sq {f : Point ≃ₜ Point} (hm : Motion f) (x y : Point) :
    radialSq (f x) (f y) = radialSq x y := by
  let w : ℂ := ⟨x.1-y.1,x.2-y.2⟩
  have h : x = ray y w.arg ‖w‖ := by
    unfold ray
    rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    change x = (y.1+(x.1-y.1),y.2+(x.2-y.2))
    simp
  obtain ⟨a,b,hf⟩ := hm
  rw [h,hf,ray_sq,ray_sq]

private lemma sq_estimate (x y : Point) :
    dist x y ^ 2 ≤ radialSq x y ∧ radialSq x y ≤ 2 * dist x y ^ 2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold radialSq
  rcases le_total |x.1-y.1| |x.2-y.2| with h | h
  · rw [max_eq_right h]
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at h'
    rw [sq_abs]
    constructor <;> nlinarith [sq_nonneg (x.1-y.1)]
  · rw [max_eq_left h]
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at h'
    rw [sq_abs]
    constructor <;> nlinarith [sq_nonneg (x.2-y.2)]

private lemma dist_estimate (x y x' y' : Point) (h : radialSq x y = radialSq x' y') :
    dist x y ≤ 2 * dist x' y' := by
  nlinarith [(sq_estimate x y).1, (sq_estimate x' y').2, dist_nonneg (x := x') (y := y'),
    sq_nonneg (dist x' y')]

/-- Every compact region meets only finitely many copies. The centers of
copies meeting a unit ball lie in a bounded ball. A sufficiently fine net in
that ball supplies a different point inside each of the copies. -/
private lemma tile_locally_finite {P : Set Point}
    (hB : Bornology.IsBounded P) (hi : (interior P).Nonempty)
    {ι : Type} (f : ι → Point ≃ₜ Point) (hm : ∀ i, Motion (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (interior ((f i) ⁻¹' P)) (interior ((f j) ⁻¹' P))) :
    LocallyFinite (fun i => (f i) ⁻¹' P) := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hB
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  obtain ⟨t, ht, hnet⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall x (2*C+1)).totallyBounded (ε/2) (by positivity)
  let S : Point → Set ι := fun y => {i | y ∈ interior ((f i) ⁻¹' P)}
  have hsmall (y : Point) : (S y).Subsingleton := by
    intro i hi j hj
    by_contra hne
    exact Set.disjoint_left.mp (hd i j hne) hi hj
  refine (ht.biUnion (t := S) fun y _ => (hsmall y).finite).subset ?_
  rintro i ⟨z, hz, hz'⟩
  let c := (f i).symm p
  have hc : f i c = p := (f i).apply_symm_apply _
  have hcz : dist c z ≤ 2*C := by
    apply (dist_estimate c z _ _ (motion_sq (hm i) c z).symm).trans
    rw [hc]
    exact mul_le_mul_of_nonneg_left (hC (interior_subset hp) hz) (by norm_num)
  have hx : c ∈ Metric.closedBall x (2*C+1) := by
    rw [Metric.mem_closedBall]
    exact (dist_triangle c z x).trans (add_le_add hcz (Metric.mem_ball.mp hz').le)
  obtain ⟨y, hyt, hcy⟩ := Set.mem_iUnion₂.mp (hnet hx)
  apply Set.mem_iUnion₂.mpr
  refine ⟨y, hyt, ?_⟩
  change y ∈ interior ((f i) ⁻¹' P)
  rw [← (f i).preimage_interior, Set.mem_preimage]
  apply he
  rw [Metric.mem_ball]
  rw [← hc]
  apply (dist_estimate _ _ _ _ (motion_sq (hm i) y c)).trans_lt
  rw [dist_comm y c]
  linarith [Metric.mem_ball.mp hcy]

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

/-- The same finite net translated to the first endpoint works for
every segment of length at most R and every packing by this tile. -/
theorem segment_bound {P : Set Point} (hB : Bornology.IsBounded P) (hi : (interior P).Nonempty)
    (R : ℝ) : ∃ M : ℕ, ∀ {ι : Type} (f : ι → Point ≃ₜ Point), (∀ i, Motion (f i)) →
    (∀ i j, i ≠ j → Disjoint (interior ((f i) ⁻¹' P)) (interior ((f j) ⁻¹' P))) →
    ∀ a b : Point, dist a b ≤ R → ∃ A : Finset ι, A.card ≤ M ∧
      ∀ i, (∃ z ∈ segment ℝ a b, f i z ∈ P) → i ∈ A := by
  classical
  obtain ⟨p, hp⟩ := hi
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hB
  obtain ⟨t, ht, hnet⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : Point) (2*C+R)).totallyBounded (ε/2) (by positivity)
  let := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  intro ι f hm hd a b hab
  let S := {i | ∃ z ∈ segment ℝ a b, f i z ∈ P}
  have hpt : ∀ i : S, ∃ y : t, (y.val + a) ∈ interior ((f i.val) ⁻¹' P) := by
    intro i
    obtain ⟨z,hz,hiz⟩ := i.property
    have hza : dist z a ≤ R := by
      have hball := convex_closedBall a R
      exact Metric.mem_closedBall.mp (hball.segment_subset
        (Metric.mem_closedBall.mpr (by simpa using (dist_nonneg.trans hab : 0 ≤ R) : dist a a ≤ R))
        (Metric.mem_closedBall.mpr ((dist_comm b a).trans_le hab)) hz)
    let c := (f i.val).symm p
    have hc : f i.val c = p := (f i.val).apply_symm_apply _
    have hcz : dist c z ≤ 2*C := by
      apply (dist_estimate c z _ _ (motion_sq (hm i.val) c z).symm).trans
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hC (interior_subset hp) hiz) (by norm_num)
    have hx : c-a ∈ Metric.closedBall 0 (2*C+R) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (dist_triangle c z a).trans (add_le_add hcz hza)
    obtain ⟨y,hyt,hcy⟩ := Set.mem_iUnion₂.mp (hnet hx)
    refine ⟨⟨y,hyt⟩, ?_⟩
    rw [← (f i.val).preimage_interior, Set.mem_preimage]
    apply he
    rw [Metric.mem_ball, ← hc]
    apply (dist_estimate _ _ _ _ (motion_sq (hm i.val) (y+a) c)).trans_lt
    have hem : dist (y+a) c = dist (c-a) y := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    rw [hem]
    linarith [Metric.mem_ball.mp hcy]
  choose g hg using hpt
  have hg' : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hd _ _ hne) (hg i) (h.symm ▸ hg j)
  let := Fintype.ofInjective g hg'
  refine ⟨S.toFinset, ?_, fun i h => Set.mem_toFinset.mpr h⟩
  simpa using Fintype.card_le_of_injective g hg'

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

theorem obstruction' {P : Set Point} (hP : IsClosed P)
    (hB : Bornology.IsBounded P) (hi : (interior P).Nonempty)
    (hall : ∀ (f : Point ≃ₜ Point), Motion f → ∀ z, f z ∈ P →
      ∃ n, CountOK n ∧ ProbeCount (f ⁻¹' P) z n)
    (hspecial : ∀ (f : Point ≃ₜ Point), Motion f →
      ∃ z, f z ∈ P ∧ ProbeCount (f ⁻¹' P) z 23) :
    ¬ FullTiling P ∧ Limited P := by
  have hstar {ι : Type} (f : ι → Point ≃ₜ Point)
      (hm : ∀ i, Motion (f i))
      (hd : ∀ i j, i ≠ j → Disjoint (interior ((f i) ⁻¹' P)) (interior ((f j) ⁻¹' P)))
      (j : ι) :
      ∃ z, f j z ∈ P ∧ z ∉ interior (⋃ i, (f i) ⁻¹' P) :=
    obstruction hP hall hspecial f hm hd (tile_locally_finite hB hi f hm hd) j
  constructor
  · rintro ⟨ι, ⟨j⟩, f, hm, hc, hd⟩
    obtain ⟨z, _, hz⟩ := hstar f hm hd j
    have he : (⋃ i, (f i) ⁻¹' P) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hc x)
    simp [he] at hz
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hB
  obtain ⟨p,hp⟩ := hi
  have hpos : 0 ≤ C := by simpa using hC (interior_subset hp) (interior_subset hp)
  obtain ⟨M,hM⟩ := segment_bound hB ⟨p,hp⟩ (2*(2*C+1))
  refine ⟨M, ?_⟩
  intro ι f hm hd A B hA hB' _ hc
  have hdiam : ∀ i, ∀ x ∈ (f i) ⁻¹' P, ∀ y ∈ (f i) ⁻¹' P, dist x y ≤ 2*C := by
    intro i x hx y hy
    exact (dist_estimate x y _ _ (motion_sq (hm i) x y).symm).trans
      (mul_le_mul_of_nonneg_left (hC hx hy) (by norm_num))
  obtain ⟨a,ha,b,hb,hab⟩ :=
    sides_near (by positivity : 0 ≤ 2*C) hdiam (hstar f hm hd) hA hB' hc
  exact ⟨a,ha,b,hb,hM f hm hd a b hab⟩

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Real

/-- Signed slack for the six supporting lines. -/
def level (p q u H : ℝ) (z : Point) (i : Fin 6) : ℝ :=
  ![z.2, z.2+1-z.1,
    p*(1-(z.1-H))-(z.2-H),
    q*(z.1-H)+(p-q)*u-(z.2-H),
    p*(z.1-H)-(z.2-H), z.1-z.2] i

lemma level_cont (p q u H : ℝ) (i : Fin 6) :
    Continuous (fun z => level p q u H z i) := by
  fin_cases i <;> simp [level] <;> fun_prop

/-- Nonconsecutive supporting lines cannot be simultaneously active. -/
def Compatible (A : Fin 6 → Prop) : Prop :=
  (A 0 → ¬ A 2 ∧ ¬ A 3 ∧ ¬ A 4) ∧
  (A 1 → ¬ A 3 ∧ ¬ A 4 ∧ ¬ A 5) ∧
  (A 5 → ¬ A 2 ∧ ¬ A 3) ∧ (A 2 → ¬ A 4)

namespace Slopes
variable {p q u H : ℝ} (s : Slopes p q u)
include s

lemma by_level (H : ℝ) (z : Point) :
    z ∈ brick (roof p q u) H ↔ ∀ i, 0 ≤ level p q u H z i := by
  rw [s.roof_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩ i
    fin_cases i <;> simp [level] <;> linarith
  intro h
  have h' := And.intro (h 0) (And.intro (h 1) (And.intro (h 2)
    (And.intro (h 3) (And.intro (h 4) (h 5)))))
  simp [level] at h'
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma brick_closed (H : ℝ) : IsClosed (brick (roof p q u) H) := by
  have e : brick (roof p q u) H = ⋂ i, {z | 0 ≤ level p q u H z i} := by
    ext z
    simpa only [Set.mem_iInter,Set.mem_ofPred_eq] using s.by_level H z
  rw [e]
  exact isClosed_iInter fun i => isClosed_le continuous_const (level_cont _ _ _ _ i)

lemma compatible (hH : 0 < H) {z : Point} (hz : z ∈ brick (roof p q u) H) :
    Compatible (fun i => level p q u H z i = 0) := by
  obtain ⟨h₀,h₅,h₁,h₄,h₃,h₂⟩ := (s.roof_iff _ _).mp hz
  have hq := s.positive
  have hp := hq.trans s.below
  have hp' := sub_pos.mpr s.small
  have hq' := sub_pos.mpr (s.below.trans s.small)
  have hpu := mul_pos (sub_pos.mpr s.below) s.step
  let a := z.2 + 1 - z.1
  let b := p*(1-(z.1-H)) - (z.2-H)
  let c := q*(z.1-H)+(p-q)*u - (z.2-H)
  let d := p*(z.1-H) - (z.2-H)
  let e := z.1 - z.2
  change (z.2 = 0 → b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ∧
    (a = 0 → c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0) ∧
    (e = 0 → b ≠ 0 ∧ c ≠ 0) ∧ (b = 0 → d ≠ 0)
  dsimp [a,b,c,d,e]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have ha := mul_nonneg hp.le (show 0 ≤ z.1 by linarith)
    have hb := mul_nonneg hq.le (show 0 ≤ z.1 by linarith)
    have hc := mul_nonneg hp.le (show 0 ≤ 1-z.1 by linarith)
    have hd := mul_pos hH hp'
    have he := mul_pos hH hq'
    have hg := mul_pos hH hp
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro h
    have h₆ := congrArg (fun x => p*x) h
    have h₇ := congrArg (fun x => q*x) h
    have ha : z.2 ≤ H := by
      by_contra! hh
      linarith [mul_pos hp (sub_pos.mpr hh)]
    have hb := mul_nonneg (sub_nonneg.mpr ha) hp'.le
    have hc := mul_nonneg (sub_nonneg.mpr ha) hq'.le
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro h
    have h₆ := congrArg (fun x => p*x) h
    have h₇ := congrArg (fun x => q*x) h
    have ha : z.2 ≤ H := by
      by_contra! hh
      linarith [mul_pos hp' (sub_pos.mpr hh)]
    have hc := mul_nonneg (sub_nonneg.mpr ha) hq'.le
    have hd := mul_nonneg (sub_nonneg.mpr ha) hp.le
    exact ⟨by linarith,by linarith⟩
  · intro h j
    have he : z.1-H = 1/2 := by
      apply mul_left_cancel₀ hp.ne'
      linarith
    linarith [mul_pos (sub_pos.mpr s.below) (show 0 < z.1-H-u by linarith [s.room])]

end Slopes
end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Real

abbrev base := tan (2 * θ)
abbrev smallSlope := tan θ

/-- Multiplying the change of each slack by a positive normalization
gives the corresponding transverse displacement. -/
lemma signed_motion (u H : ℝ) (x : Point) (i : Fin 6) (a r : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      (level base smallSlope u H (ray x a r) i - level base smallSlope u H x i) *
        c = r * sin (a - dir i) := by
  have hq : smallSlope * cos θ = sin θ := by
    rw [smallSlope,tan_eq_sin_div_cos,div_mul_cancel₀ _ cos_short.ne']
  have hp : base * cos (2*θ) = sin (2*θ) := by
    rw [base,tan_eq_sin_div_cos,div_mul_cancel₀ _ cos_long.ne']
  have hc : sin (π/4) = cos (π/4) := by rw [sin_pi_div_four,cos_pi_div_four]
  fin_cases i
  · refine ⟨1, one_pos, ?_⟩
    simp [level,dir,ray]
  · refine ⟨cos (π/4), cos_base, ?_⟩
    simp [level, ray, dir, sin_sub a, hc]
    ring
  · refine ⟨cos (2*θ), cos_long, ?_⟩
    simp [level, ray, dir, sin_sub a, cos_pi_sub, sin_pi_sub]
    linear_combination -r * cos a * hp
  · refine ⟨cos θ, cos_short, ?_⟩
    simp [level, ray, dir, sin_sub a, add_comm π θ,cos_add_pi,sin_add_pi]
    linear_combination r * cos a * hq
  · refine ⟨cos (2*θ), cos_long, ?_⟩
    simp [level, ray, dir, sin_sub a, add_comm π (2*θ),cos_add_pi,sin_add_pi]
    linear_combination r * cos a * hp
  · refine ⟨cos (π/4), cos_base, ?_⟩
    simp [level, ray, dir, sin_sub a, add_comm π (π/4),cos_add_pi,sin_add_pi,hc]
    ring

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Real Filter Topology

lemma positive_r : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin

/-- Choose the angular cell of the perturbed ray just after radius zero. -/
lemma align (a : ℝ) (flip : Bool) :
    ∃ m : ℤ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (m : ℝ)*θ < (if flip then a-r else a+r) ∧
      (if flip then a-r else a+r) < (m : ℝ)*θ+θ := by
  have hp := θ_pos
  cases flip
  · let m := ⌊a/θ⌋
    have h₁ : (m : ℝ)*θ ≤ a := (le_div_iff₀ hp).mp (Int.floor_le _)
    have h₂ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a/θ))
    have h₃ : 0 < (m : ℝ)*θ+θ-a := by dsimp [m]; linarith
    refine ⟨m,?_⟩
    filter_upwards [positive_r,(eventually_lt_nhds h₃).filter_mono nhdsWithin_le_nhds]
      with r hr hr'
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith
  · let m := ⌈a/θ⌉
    have h₁ : a ≤ (m : ℝ)*θ := (div_le_iff₀ hp).mp (Int.le_ceil _)
    have h₂ := (Int.ceil_lt_add_one (a/θ))
    have h₃ : 0 < a-((m : ℝ)-1)*θ := by
      have h₄ : (m : ℝ)-1 < a/θ := by dsimp [m]; linarith
      linarith [(lt_div_iff₀ hp).mp h₄]
    refine ⟨m-1,?_⟩
    filter_upwards [positive_r,(eventually_lt_nhds h₃).filter_mono nhdsWithin_le_nhds]
      with r hr hr'
    simp only [↓reduceIte,Int.cast_sub,Int.cast_one]
    constructor <;> linarith

def offset (m : ℤ) (flip : Bool) (k : Fin 48) : ℤ :=
  if flip then m-k.val else m+k.val

def shift (m : ℤ) (flip : Bool) (k : Fin 48) : Fin 48 :=
  ⟨(offset m flip k % 48).toNat, by omega⟩

lemma shift_bijective (m : ℤ) (flip : Bool) : Function.Bijective (shift m flip) := by
  have h : Function.Injective (shift m flip) := by
    intro k l he
    apply Fin.ext
    have hv := congrArg Fin.val he
    dsimp only [shift,offset] at hv
    cases flip <;> simp at hv <;> omega
  exact ⟨h,Finite.injective_iff_surjective.mp h⟩

lemma shift_mod (m : ℤ) (flip : Bool) (k : Fin 48) (j : ℤ) :
    (((shift m flip k).val : ℤ)-j) % 48 = (offset m flip k-j) % 48 := by
  have e : ((shift m flip k).val : ℤ) ≡ offset m flip k [ZMOD 48] := by
    change (((offset m flip k % 48).toNat : ℤ) % 48) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)),Int.emod_emod]
  exact e.sub (Int.ModEq.refl j)

lemma angular_sign {m : ℤ} {x : ℝ} (a : (m : ℝ)*θ < x) (b : x < (m : ℝ)*θ+θ) :
    (m % 48 < 24 → 0 < sin x) ∧ (¬ m % 48 < 24 → sin x < 0) := by
  let j := m % 48
  let q := m / 48
  have e : m = j + q*48 := by dsimp [j,q]; omega
  have e' : (m : ℝ) = (j : ℝ)+(q : ℝ)*48 := by exact_mod_cast e
  let u := x - (q : ℝ)*(2*π)
  have h₁ : (j : ℝ)*θ < u := by
    rw [e'] at a
    dsimp [u,θ] at *
    linarith
  have h₂ : u < (j : ℝ)*θ + θ := by
    rw [e'] at b
    dsimp [u,θ] at *
    linarith
  have hu : sin x = sin u := by
    rw [show x = u+(q : ℝ)*(2*π) by dsimp [u]; ring]
    exact sin_add_int_mul_two_pi _ _
  have hj : 0 ≤ (j : ℝ) := by exact_mod_cast (show 0 ≤ j by dsimp [j]; omega)
  have hj' : (j : ℝ)+1 ≤ 48 := by exact_mod_cast (show j + 1 ≤ 48 by dsimp [j]; omega)
  rw [hu]
  constructor
  · intro h
    have hk : (j : ℝ)+1 ≤ 24 := by exact_mod_cast (show j + 1 ≤ 24 by dsimp [j]; omega)
    have he : ((j : ℝ)+1)*θ ≤ 24*θ := mul_le_mul_of_nonneg_right hk θ_pos.le
    exact sin_pos_of_pos_of_lt_pi ((mul_nonneg hj θ_pos.le).trans_lt h₁)
      (by unfold θ at *; linarith)
  · intro h
    have hk : (24 : ℝ) ≤ j := by exact_mod_cast (show 24 ≤ j by dsimp [j]; omega)
    have he := mul_le_mul_of_nonneg_right hk θ_pos.le
    have he' := mul_le_mul_of_nonneg_right hj' θ_pos.le
    have hs : 0 < sin (u-π) := sin_pos_of_pos_of_lt_pi
      (by unfold θ at *; linarith) (by unfold θ at *; linarith)
    rw [sin_sub_pi] at hs
    linarith

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913

def label (i : Fin 6) : ℤ := ![0,6,22,25,26,30] i

lemma eq_label (i : Fin 6) : dir i = (label i : ℝ) * θ := by
  fin_cases i <;> norm_num [dir,θ,label] <;> ring

def sector (S : Finset (Fin 6)) : Finset (Fin 48) :=
  Finset.univ.filter fun k => ∀ i ∈ S, ((k.val : ℤ) - label i) % 48 < 24

lemma sector_spec (S : Finset (Fin 6)) (k : Fin 48) :
    k ∈ sector S ↔ ∀ i ∈ S, ((k.val : ℤ) - label i) % 48 < 24 := by
  simp [sector]

private lemma card_0 : (sector {0,1}).card = 18 := by decide

private lemma card_1 : (sector {0,5}).card = 6 := by decide

private lemma card_2 : (sector {0}).card = 24 := by decide

private lemma card_3 : (sector {1,2}).card = 8 := by decide

private lemma card_4 : (sector {1}).card = 24 := by decide

private lemma card_5 : (sector {2,3}).card = 21 := by decide

private lemma card_6 : (sector {2}).card = 24 := by decide

lemma critical_count : (sector {3,4}).card = 23 := by decide

private lemma card_8 : (sector {3}).card = 24 := by decide

private lemma card_9 : (sector {4,5}).card = 20 := by decide

private lemma card_10 : (sector {4}).card = 24 := by decide

private lemma card_11 : (sector {5}).card = 24 := by decide

private lemma card_12 : (sector ∅).card = 48 := by decide

lemma all_counts (S : Finset (Fin 6)) (h : Compatible (· ∈ S)) :
    CountOK (sector S).card := by
  have hcases :
      S = {0,1} ∨
      S = {0,5} ∨
      S = {0} ∨
      S = {1,2} ∨
      S = {1} ∨
      S = {2,3} ∨
      S = {2} ∨
      S = {3,4} ∨
      S = {3} ∨
      S = {4,5} ∨
      S = {4} ∨
      S = {5} ∨
      S = ∅ := by
    have hS (T : Finset (Fin 6)) :
        S = T ↔ ((0 ∈ S ↔ 0 ∈ T) ∧ (1 ∈ S ↔ 1 ∈ T) ∧
        (2 ∈ S ↔ 2 ∈ T) ∧ (3 ∈ S ↔ 3 ∈ T) ∧
        (4 ∈ S ↔ 4 ∈ T) ∧ (5 ∈ S ↔ 5 ∈ T)) := by
      constructor
      · rintro rfl; simp
      rintro ⟨a,b,c,d,e,f⟩
      ext i
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact d
      · exact e
      · exact f
    simp only [hS]
    simp only [Compatible] at h
    simp [Fin.ext_iff]
    by_cases h0 : 0 ∈ S
    · obtain ⟨h2,h3,h4⟩ := h.1 h0
      by_cases h1 : 1 ∈ S
      · have h5 := (h.2.1 h1).2.2
        simp [h0,h1,h2,h3,h4,h5]
      by_cases h5 : 5 ∈ S <;> simp [h0,h1,h2,h3,h4,h5]
    by_cases h1 : 1 ∈ S
    · obtain ⟨h3,h4,h5⟩ := h.2.1 h1
      by_cases h2 : 2 ∈ S <;> simp [h0,h1,h2,h3,h4,h5]
    by_cases h5 : 5 ∈ S
    · obtain ⟨h2,h3⟩ := h.2.2.1 h5
      by_cases h4 : 4 ∈ S <;> simp [h0,h1,h2,h3,h4,h5]
    by_cases h2 : 2 ∈ S
    · have h4 := h.2.2.2 h2
      by_cases h3 : 3 ∈ S <;> simp [h0,h1,h2,h3,h4,h5]
    by_cases h3 : 3 ∈ S <;> by_cases h4 : 4 ∈ S <;> simp [h0,h1,h2,h3,h4,h5]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [card_0]; simp [CountOK]
  · rw [card_1]; simp [CountOK]
  · rw [card_2]; simp [CountOK]
  · rw [card_3]; simp [CountOK]
  · rw [card_4]; simp [CountOK]
  · rw [card_5]; simp [CountOK]
  · rw [card_6]; simp [CountOK]
  · rw [critical_count]; simp [CountOK]
  · rw [card_8]; simp [CountOK]
  · rw [card_9]; simp [CountOK]
  · rw [card_10]; simp [CountOK]
  · rw [card_11]; simp [CountOK]
  · rw [card_12]; simp [CountOK]

end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section
open Real Filter Topology

def cuts (u H : ℝ) (x : Point) : Finset (Fin 6) :=
  Finset.univ.filter fun i => level base smallSlope u H x i = 0

lemma cuts_iff (u H : ℝ) (x : Point) (i : Fin 6) :
    i ∈ cuts u H x ↔ level base smallSlope u H x i = 0 := by simp [cuts]

/-- The sign of the first displacement normal to an active side is
fixed for all sufficiently small positive perturbations. The phase and
the reflection act only by a permutation of the 48 samples. -/
lemma active_sign {u H : ℝ} (x : Point) (a : ℝ) (flip : Bool) (m : ℤ)
    (k : Fin 48) {r : ℝ} (hr : 0 < r)
    (ha : (m : ℝ)*θ < (if flip then a-r else a+r))
    (hb : (if flip then a-r else a+r) < (m : ℝ)*θ+θ)
    (i : Fin 6) (hi : i ∈ cuts u H x) :
    let w := ray x (if flip then a-(k.val*θ+r) else a+(k.val*θ+r)) r
    let entry := (((shift m flip k).val : ℤ)-label i) % 48 < 24
    (entry → 0 < level base smallSlope u H w i) ∧
    (¬ entry → level base smallSlope u H w i < 0) := by
  let y := if flip then a-(k.val*θ+r) else a+(k.val*θ+r)
  let j := offset m flip k - label i
  have h₁ : (j : ℝ)*θ < y - dir i := by
    rw [eq_label]
    cases flip <;> simp [j,offset,y] at * <;> linarith
  have h₂ : y - dir i < (j : ℝ)*θ+θ := by
    rw [eq_label]
    cases flip <;> simp [j,offset,y] at * <;> linarith
  obtain ⟨pos,neg⟩ := angular_sign h₁ h₂
  obtain ⟨c,hc,hc'⟩ := signed_motion u H x i y r
  rw [(cuts_iff _ _ _ _).mp hi,sub_zero] at hc'
  dsimp only
  rw [shift_mod]
  constructor
  · intro h
    apply pos_of_mul_pos_left _ hc.le
    rw [hc']
    exact mul_pos hr (pos h)
  intro h
  apply neg_of_mul_neg_left _ hc.le
  rw [hc']
  exact mul_neg_of_pos_of_neg hr (neg h)

lemma sample_count {u H : ℝ} (s : Slopes base smallSlope u)
    (f : Point ≃ₜ Point) (hf : Motion f) (z : Point)
    (hz : f z ∈ brick (roof base smallSlope u) H) :
    ProbeCount (f ⁻¹' brick (roof base smallSlope u) H) z (sector (cuts u H (f z))).card := by
  classical
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨m,hm⟩ := align a b
  let e := Equiv.ofBijective (shift m b) (shift_bijective m b)
  let S := cuts u H (f z)
  let A := Finset.univ.filter fun k => e k ∈ sector S
  refine ⟨A, ?_, ?_⟩
  · change A.card = (sector S).card
    unfold A
    rw [Finset.card_filter,e.sum_comp (fun t => if t ∈ sector S then (1:ℕ) else 0)]
    simp
  intro k
  have hlim : Tendsto (probe z k) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (probe z k) := by unfold probe ray; fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [show probe z k 0 = z by simp [probe,ray]] using h
  have inactive : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin 6, i ∉ S →
      0 < level base smallSlope u H (f (probe z k r)) i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ h => False.elim (h hi)
    have hpos : 0 < level base smallSlope u H (f z) i :=
      lt_of_le_of_ne ((s.by_level H _).mp hz i)
        fun h => hi ((cuts_iff _ _ _ _).mpr h.symm)
    have hcont := (level_cont base smallSlope u H i).comp f.continuous
    have hh := (hcont.tendsto z).comp hlim
    exact (hh.eventually (lt_mem_nhds hpos)).mono fun _ hr _ => hr
  filter_upwards [hm,positive_r,inactive] with r hmr hr hir
  have ha (i) (hi : i ∈ S) := active_sign (f z) a b m k hr hmr.1 hmr.2 i hi
  have eh : f (probe z k r) = ray (f z)
      (if b then a-(k.val*θ+r) else a+(k.val*θ+r)) r := hf _ _ _
  have hA : k ∈ A ↔ ∀ i ∈ S, (((shift m b k).val : ℤ)-label i) % 48 < 24 := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,sector_spec]
    rfl
  constructor
  · intro hk
    have hpos : ∀ i, 0 < level base smallSlope u H (f (probe z k r)) i := by
      intro i
      by_cases hi : i ∈ S
      · rw [eh]
        exact (ha i hi).1 (hA.mp hk i hi)
      exact hir i hi
    let U := ⋂ i, {x | 0 < level base smallSlope u H x i}
    have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (level_cont _ _ _ _ i)
    have hu : U ⊆ brick (roof base smallSlope u) H := fun x h =>
      (s.by_level _ _).mpr fun i => le_of_lt (Set.mem_iInter.mp h i)
    rw [← f.preimage_interior,Set.mem_preimage]
    exact interior_maximal hu ho (Set.mem_iInter.mpr hpos)
  intro hk he
  apply hk
  apply hA.mpr
  intro i hi
  by_contra hh
  have hn := (s.by_level H _).mp he i
  rw [eh] at hn
  exact (ha i hi).2 hh |>.not_ge hn

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

lemma tile_bounded {u H : ℝ} (s : Slopes base smallSlope u) :
    Bornology.IsBounded (brick (roof base smallSlope u) H) := by
  let B := H + base/(1-base)
  have bound (x : Point) (hx : x ∈ brick (roof base smallSlope u) H) :
      0 ≤ x.1 ∧ x.1 ≤ B+1 ∧ 0 ≤ x.2 ∧ x.2 ≤ B := by
    obtain ⟨a,b,c,d⟩ := hx
    have e : x.2 ≤ B := d.trans (add_le_add_right
      (s.roof_data.2.2.2 _ b c) H)
    exact ⟨by linarith,by linarith,a,e⟩
  apply Metric.isBounded_iff.mpr
  refine ⟨B+1, fun x hx y hy => ?_⟩
  have h₁ := bound _ hx
  have h₂ := bound _ hy
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma compatible_cuts {u H : ℝ} (s : Slopes base smallSlope u) (hH : 0 < H)
    {x : Point} (hx : x ∈ brick (roof base smallSlope u) H) :
    Compatible (· ∈ cuts u H x) := by
  simp only [cuts_iff]
  exact s.compatible hH hx

lemma special_cuts {u H : ℝ} (s : Slopes base smallSlope u) (hH : 0 < H) :
    cuts u H (vertex base smallSlope u H 4) = {3,4} := by
  let S := cuts u H (vertex base smallSlope u H 4)
  have hh : Compatible (· ∈ S) := compatible_cuts s hH (s.corners hH 4)
  have h₃ : 3 ∈ S := by
    unfold S
    rw [cuts_iff]
    change smallSlope * (H + u - H) + (base - smallSlope) * u - (H + base*u - H) = 0
    ring
  have h₄ : 4 ∈ S := by
    unfold S
    rw [cuts_iff]
    change base * (H+u-H) - (H+base*u-H) = 0
    ring
  have h₀ : 0 ∉ S := fun h => (hh.1 h).2.1 h₃
  have h₁ : 1 ∉ S := fun h => (hh.2.1 h).1 h₃
  have h₂ : 2 ∉ S := fun h => (hh.2.2.2 h) h₄
  have h₅ : 5 ∉ S := fun h => (hh.2.2.1 h).2 h₃
  change S = {3,4}
  ext i
  fin_cases i
  · exact iff_of_false h₀ (by decide)
  · exact iff_of_false h₁ (by decide)
  · exact iff_of_false h₂ (by decide)
  · exact iff_of_true h₃ (by decide)
  · exact iff_of_true h₄ (by decide)
  · exact iff_of_false h₅ (by decide)

theorem cannot_tile {u H : ℝ} (s : Slopes base smallSlope u) (hH : 0 < H) :
    ¬ FullTiling (brick (roof base smallSlope u) H) ∧
      Limited (brick (roof base smallSlope u) H) := by
  refine obstruction' (s.brick_closed H) (tile_bounded s)
    (brick_interior s.roof_data.2.2.1 hH) ?_ ?_
  · exact fun f hf z hz => ⟨_,all_counts _ (compatible_cuts s hH hz),sample_count s f hf z hz⟩
  intro f hf
  let z := f.symm (vertex base smallSlope u H 4)
  have he : f z = vertex base smallSlope u H 4 := f.apply_symm_apply _
  have hz : f z ∈ brick (roof base smallSlope u) H := by
    rw [he]
    exact s.corners hH 4
  have h := sample_count s f hf z hz
  rw [he,special_cuts s hH,critical_count] at h
  exact ⟨z,hz,h⟩

end
end OMA.S_mo_500913

namespace OMA.S_mo_500913
noncomputable section

lemma hex_convex {P v t} (h : Hexagon P v t) : Convex ℝ P := by
  have he := h.2.2.2.2.2
  intro x hx y hy a b ha hb hab
  apply (he _).mpr
  intro i
  have hu := (he _).mp hx i
  have hv := (he _).mp hy i
  let p := v i
  let q := v (i.val+1)
  let cross := (q.1-p.1)*p.2 - (q.2-p.2)*p.1
  simp only [leftOf,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  have h' := congrArg (fun z => cross*z) hab
  dsimp [cross,p,q] at h'
  linarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb]

def flatten (h : ℝ → ℝ) (hc : Continuous h) (hp : ∀ t, 0 < h t) :
    Point ≃ₜ Point where
  toFun z := (z.1-|z.2|,z.2 / h (z.1-|z.2|))
  invFun z := (z.1+|z.2*h z.1|,z.2*h z.1)
  left_inv z := by simp [div_mul_cancel₀ _ (hp _).ne']
  right_inv z := by simp [mul_div_cancel_right₀ _ (hp _).ne']
  continuous_toFun := by fun_prop (disch := intro x; exact (hp _).ne')
  continuous_invFun := by fun_prop

lemma wall_cert {P n} (hw : Wall P n) : StraightWall P n := by
  obtain ⟨h,H,B,hc,hH,hb,hu,hd,ht⟩ := hw
  have hp : ∀ t, 0 < h t := fun t => hH.trans_le (hb t).1
  refine ⟨h,H,B,flatten h hc hp,hc,hH,hb,hu,?_,hd,?_⟩
  · intro z
    rw [hu]
    change _ ↔ |z.2 / h (z.1-|z.2|)| ≤ 1
    rw [abs_div,abs_of_pos (hp _),div_le_iff₀ (hp _),one_mul]
  intro m b
  obtain ⟨a,ha,hh⟩ := ht m b
  refine ⟨a,ha,fun i => ?_⟩
  obtain ⟨y,hy,hm⟩ := hh i
  let g : ℝ → Point := fun r => (b + m*r,r)
  let U := {r : ℝ | |r| < H} ∩ g ⁻¹' interior (piece P (a i))
  have ho : IsOpen U := (isOpen_lt continuous_id.abs continuous_const).inter
    (isOpen_interior.preimage (show Continuous g by unfold g; fun_prop))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show y ∈ U from ⟨hy,hm⟩))
  refine ⟨y-ε/2,y+ε/2,by linarith,?_⟩
  intro r hr
  apply he
  rw [Metric.mem_ball, Real.dist_eq,abs_lt]
  constructor <;> linarith [hr.1,hr.2]

end
end OMA.S_mo_500913

open OMA.S_mo_500913 in
theorem OMA.solution : type_of% @OMA.S_mo_500913.main := by
  intro n hpos
  obtain ⟨u,s⟩ := choose_step
  obtain ⟨hc,hf,hn,hb⟩ := s.roof_data
  have hn₀ : 0 < n := by omega
  have hH : 0 < (n : ℝ)/2 := by positivity
  have hx := example_hex s hH
  exact ⟨_,_,_,hx,hex_convex hx,
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨s.brick_closed _,tile_bounded s⟩),
    (cannot_tile s hH).1,(cannot_tile s hH).2,wall_cert (make_wall hc hf hn hb hn₀),sharp_line s hpos⟩
