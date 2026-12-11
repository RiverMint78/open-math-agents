import OMAStatements.S_mo_512635

/-!
# Transitive powers of subshifts

For a transitive subshift, cyclic orbit phases show that a positive power is
transitive exactly when the powers at all its prime divisors are transitive.
A binary Toeplitz construction realizes any prescribed set of excluded primes.

In a sofic shift, lift a point with a dense forward tail to a walk in a finite
labeled graph. Some vertex recurs along that walk. Fix a loop of length d
between two visits. For any two finite cylinder patterns, find occurrences
with another visit to the recurrent vertex between them. Inserting copies of
the loop at this visit makes the distance between the patterns a positive
multiple of any n coprime to d, without changing either pattern. Hence every
excluded prime divides d. Conversely finite cyclic shifts realize avoidance
of any finite set of primes, and two distinct constant configurations realize
the empty transitive-power set.

A computable Toeplitz multiplier sequence can encode an undecidable set of
excluded primes while its finite-word language is decidable by bounded search.

References for the classical dynamical background: John Banks, *Regular periodic
decompositions for topologically transitive maps*, ETDS 17 (1997), 505–529,
https://doi.org/10.1017/S0143385797069885; and Tomasz Downarowicz, *Survey of
odometers and Toeplitz flows*, https://pure.mpg.de/view/item_3124388.
-/

section

open Function Set TopologicalSpace

namespace MO512635

variable {X : Type*} [TopologicalSpace X]

/-- Positive hitting times for the `n`th power of a map. -/
def PowerTransitive (f : X → X) (n : ℕ) : Prop :=
  ∀ (U V : Set X), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ k : ℕ, 0 < k ∧ ∃ x ∈ U, f^[n * k] x ∈ V

/-- A transitive homeomorphism on a second countable Baire space has a point whose
forward orbit meets each nonempty open set at arbitrarily large times. -/
theorem exists_dense_tail [Nonempty X] [BaireSpace X] [SecondCountableTopology X]
    (f : X ≃ₜ X) (hf : PowerTransitive f 1) :
    ∃ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∀ N : ℕ,
      ∃ k ≥ N, (f : X → X)^[k] x ∈ U := by
  obtain ⟨B, hBc, hB₀, hB⟩ := exists_countable_basis X
  letI : Countable B := hBc.to_subtype
  let A (U : B) : Set X := ⋃ k : ℕ, ((f : X → X)^[k]) ⁻¹' U.val
  have hAo (U : B) : IsOpen (A U) := isOpen_iUnion fun k =>
    (hB.isOpen U.property).preimage (f.continuous.iterate k)
  have hAd (U : B) : Dense (A U) := by
    rw [dense_iff_inter_open]
    intro V hVo hV
    have hU : U.val.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
      hB₀ (h ▸ U.property)
    obtain ⟨k, _, y, hy, hyU⟩ := hf V U.val hVo hV (hB.isOpen U.property) hU
    refine ⟨y, hy, ?_⟩
    change y ∈ ⋃ k : ℕ, ((f : X → X)^[k]) ⁻¹' U.val
    exact mem_iUnion.mpr ⟨k, by simpa only [mem_preimage, one_mul] using hyU⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hAo hAd).nonempty
  refine ⟨x, fun U hUo hU N => ?_⟩
  obtain ⟨y, hy⟩ := hU
  obtain ⟨z, rfl⟩ := (f.surjective.iterate N) y
  obtain ⟨V, hVB, _, hV⟩ := hB.exists_subset_of_mem_open (show z ∈
    ((f : X → X)^[N]) ⁻¹' U from hy) (hUo.preimage (f.continuous.iterate N))
  obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hx ⟨V, hVB⟩)
  exact ⟨N + k, by omega, by simpa only [iterate_add_apply, mem_preimage] using hV hk⟩

/-- The intersection of the closures of all tails of a sequence. -/
def tailLimits (seq : ℕ → X) : Set X :=
  ⋂ N : ℕ, closure {y | ∃ k ≥ N, seq k = y}

theorem isClosed_tailLimits (seq : ℕ → X) : IsClosed (tailLimits seq) :=
  isClosed_iInter fun _ => isClosed_closure

theorem mem_tailLimits_iff {seq : ℕ → X} {x : X} : x ∈ tailLimits seq ↔
    ∀ U : Set X, IsOpen U → x ∈ U → ∀ N : ℕ, ∃ k ≥ N, seq k ∈ U := by
  simp only [tailLimits, mem_iInter, mem_closure_iff]
  constructor
  · intro h U ho hx N
    obtain ⟨y, hy, k, hk, rfl⟩ := h N U ho hx
    exact ⟨k, hk, hy⟩
  · intro h N U ho hx
    obtain ⟨k, hk, hU⟩ := h U ho hx N
    exact ⟨seq k, hU, k, hk, rfl⟩

theorem tailLimits_shift (seq : ℕ → X) : tailLimits (fun k => seq (k + 1)) = tailLimits seq := by
  ext x
  rw [mem_tailLimits_iff, mem_tailLimits_iff]
  constructor
  · intro h U ho hx N
    obtain ⟨k, hk, hU⟩ := h U ho hx N
    exact ⟨k + 1, by omega, hU⟩
  · intro h U ho hx N
    obtain ⟨k, hk, hU⟩ := h U ho hx (N + 1)
    exact ⟨k - 1, by omega, by simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hU⟩

theorem image_tailLimits (f : X ≃ₜ X) (seq : ℕ → X) :
    f '' tailLimits seq = tailLimits (fun k => f (seq k)) := by
  have h N : f '' {y | ∃ k ≥ N, seq k = y} = {y | ∃ k ≥ N, f (seq k) = y} := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  simp only [tailLimits, image_iInter f.bijective, f.image_closure, h]

/-- Positive hitting times pass from an iterate to a divisor of its index. -/
theorem powerTransitive_of_dvd {f : X → X} {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h : PowerTransitive f n) : PowerTransitive f d := by
  obtain ⟨a, rfl⟩ := hd
  intro U V hUo hU hVo hV
  obtain ⟨k, hk, x, hx, hx'⟩ := h U V hUo hU hVo hV
  exact ⟨a * k, Nat.mul_pos (Nat.pos_of_mul_pos_left hn) hk, x, hx,
    by simpa only [Nat.mul_assoc] using hx'⟩

end MO512635

end

section

open Function Set TopologicalSpace

namespace MO512635

variable {X : Type*} [TopologicalSpace X]

/-- The limit set obtained by following one residue class of a forward orbit. -/
def phase (f : X → X) (x : X) (n i : ℕ) : Set X :=
  tailLimits (fun k => f^[i + n * k] x)

theorem isClosed_phase (f : X → X) (x : X) (n i : ℕ) : IsClosed (phase f x n i) :=
  isClosed_tailLimits _

theorem image_phase (f : X ≃ₜ X) (x : X) (n i : ℕ) :
    f '' phase f x n i = phase f x n (i + 1) := by
  rw [phase, image_tailLimits, phase]
  congr 1
  funext k
  calc
    f ((f : X → X)^[i + n * k] x) = (f : X → X)^[(i + n * k) + 1] x :=
      (iterate_succ_apply' (f := (f : X → X)) _ _).symm
    _ = (f : X → X)^[(i + 1) + n * k] x := by rw [Nat.add_right_comm]

theorem phase_add_period (f : X → X) (x : X) (n i : ℕ) :
    phase f x n (i + n) = phase f x n i := by
  unfold phase
  rw [← tailLimits_shift (fun k => f^[i + n * k] x)]
  congr 1
  funext k
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm n (n * k)]

theorem iterate_image_phase (f : X ≃ₜ X) (x : X) (n i j : ℕ) :
    ((f : X → X)^[j]) '' phase f x n i = phase f x n (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ', image_comp, ih, image_phase, Nat.add_assoc]

theorem phase_add_mul_period (f : X → X) (x : X) (n i j : ℕ) :
    phase f x n (i + n * j) = phase f x n i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, phase_add_period, ih]

theorem phase_mod (f : X → X) (x : X) (n i : ℕ) :
    phase f x n (i % n) = phase f x n i := by
  rw [← phase_add_mul_period f x n (i % n) (i / n), Nat.mod_add_div]

theorem phase_cover (f : X → X) (x : X) {n : ℕ} (hn : 0 < n)
    (hdense : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ N : ℕ, ∃ k ≥ N, f^[k] x ∈ U)
    (y : X) : ∃ i < n, y ∈ phase f x n i := by
  classical
  by_contra! hy
  have hw (i : Fin n) : ∃ (U : Set X) (N : ℕ), IsOpen U ∧ y ∈ U ∧
      ∀ k ≥ N, f^[i.val + n * k] x ∉ U := by
    have h := hy i i.isLt
    rw [phase, mem_tailLimits_iff] at h
    push Not at h
    obtain ⟨U, hU, hyU, N, hnU⟩ := h
    exact ⟨U, N, hU, hyU, hnU⟩
  choose U N ho hyU havoid using hw
  let V := ⋂ i, U i
  let M := ∑ i, N i
  have hV : IsOpen V := isOpen_iInter_of_finite ho
  obtain ⟨k, hk, hkV⟩ := hdense V hV ⟨y, mem_iInter.mpr hyU⟩ (n * M)
  let i : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
  have hN : N i ≤ M := Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
  have hMk : M ≤ k / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa only [Nat.mul_comm] using hk)
  have hfU := mem_iInter.mp hkV i
  exact havoid i (k / n) (hN.trans hMk) (by simpa only [i, Nat.mod_add_div] using hfU)

/-- Since the translate graph is periodic, a containment between two phases is equality. -/
theorem phase_eq_of_subset (f : X ≃ₜ X) (x : X) {n : ℕ} (hn : 0 < n) {i j : ℕ}
    (hij : phase f x n i ⊆ phase f x n j) : phase f x n i = phase f x n j := by
  have hbase (m : ℕ) (h : phase f x n 0 ⊆ phase f x n m) :
      phase f x n 0 = phase f x n m := by
    have chain (a : ℕ) : phase f x n (a * m) ⊆ phase f x n (a * m + m) := by
      have himage := image_mono (f := (f : X → X)^[a * m]) h
      simpa only [iterate_image_phase, Nat.zero_add, Nat.add_comm m (a * m)] using himage
    have reverseChain (a : ℕ) : phase f x n m ⊆ phase f x n ((a + 1) * m) := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul]
        exact ih.trans (chain (a + 1))
    refine Subset.antisymm h ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hp : phase f x (a + 1) ((a + 1) * m) = phase f x (a + 1) 0 := by
      simpa only [Nat.zero_add] using phase_add_mul_period f x (a + 1) 0 m
    exact hp ▸ reverseChain a
  let t := n * i - i
  have hit : i + t = n * i := Nat.add_sub_of_le (by exact Nat.le_mul_of_pos_left _ hn)
  have h0 : phase f x n (i + t) = phase f x n 0 := by
    rw [hit, ← Nat.zero_add (n * i), phase_add_mul_period]
  have he : ((f : X → X)^[t]) '' phase f x n i = ((f : X → X)^[t]) '' phase f x n j := by
    rw [iterate_image_phase, iterate_image_phase, h0]
    apply hbase
    have hh := image_mono (f := (f : X → X)^[t]) hij
    simpa only [iterate_image_phase, h0] using hh
  exact (f.injective.iterate t).image_injective he

end MO512635

end

section

open Function Set TopologicalSpace

namespace MO512635

variable {X : Type*} [TopologicalSpace X]

/-- Each phase is forward invariant under the corresponding power. -/
theorem mem_phase_iterate (f : X ≃ₜ X) (x : X) (n i a : ℕ) {y : X}
    (hy : y ∈ phase f x n i) : (f : X → X)^[n * a] y ∈ phase f x n i := by
  have : (f : X → X)^[n * a] y ∈ ((f : X → X)^[n * a]) '' phase f x n i :=
    mem_image_of_mem _ hy
  simpa only [iterate_image_phase, phase_add_mul_period] using this

/-- Meeting the interior of another phase forces two phases to coincide. -/
theorem phase_eq_of_meets_interior (f : X ≃ₜ X) (x : X) {n : ℕ} (hn : 0 < n)
    {i j : ℕ} (h : (phase f x n j ∩ interior (phase f x n i)).Nonempty) :
    phase f x n j = phase f x n i := by
  obtain ⟨z, hzj, hzi⟩ := h
  obtain ⟨k, _, hk⟩ := (mem_tailLimits_iff.mp hzj) _ isOpen_interior hzi 0
  apply phase_eq_of_subset f x hn
  have tail_in : {y | ∃ l ≥ k, (f : X → X)^[j + n * l] x = y} ⊆ phase f x n i := by
    rintro _ ⟨l, hlk, rfl⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hlk
    have ha := mem_phase_iterate f x n i a (interior_subset hk)
    rw [← iterate_add_apply, Nat.add_comm (n * a), Nat.add_assoc, ← Nat.mul_add] at ha
    exact ha
  intro y hy
  exact (closure_minimal tail_in (isClosed_phase f x n i)) (mem_iInter.mp hy k)

/-- A finite cover by these closed phases gives each phase nonempty interior. -/
theorem phase_interior_nonempty [Nonempty X] [BaireSpace X]
    (f : X ≃ₜ X) (x : X) {n : ℕ} (hn : 0 < n)
    (hcover : ∀ y : X, ∃ i < n, y ∈ phase f x n i) (i : ℕ) :
    (interior (phase f x n i)).Nonempty := by
  have hstep {j : ℕ} (h : (interior (phase f x n j)).Nonempty) :
      (interior (phase f x n (j + 1))).Nonempty := by
    rw [← image_phase, ← f.image_interior]
    exact h.image f
  have hex : ∃ j < n, (interior (phase f x n j)).Nonempty := by
    by_contra! h
    have hdo (j : Fin n) : Dense (phase f x n j.val)ᶜ :=
      interior_eq_empty_iff_dense_compl.mp (h j j.isLt)
    have hco (j : Fin n) : IsOpen (phase f x n j.val)ᶜ := (isClosed_phase f x n j).isOpen_compl
    obtain ⟨y, hy⟩ := (dense_iInter_of_isOpen hco hdo).nonempty
    obtain ⟨j, hj, hjy⟩ := hcover y
    exact (mem_iInter.mp hy ⟨j, hj⟩) hjy
  obtain ⟨j, hj, hjne⟩ := hex
  have hforward (a : ℕ) : (interior (phase f x n (j + a))).Nonempty := by
    induction a with
    | zero => simpa only [Nat.add_zero] using hjne
    | succ a ih => simpa only [Nat.add_assoc] using hstep ih
  have hzero : (interior (phase f x n 0)).Nonempty := by
    have h := hforward (n - j)
    rw [Nat.add_sub_of_le hj.le] at h
    have hp := phase_add_period (f : X → X) x n 0
    rw [Nat.zero_add] at hp
    exact hp ▸ h
  induction i with
  | zero => exact hzero
  | succ i ih => exact hstep ih

theorem powerTransitive_of_phase_zero_eq_univ (f : X → X) (x : X) (n : ℕ)
    (h0 : phase f x n 0 = univ) : PowerTransitive f n := by
  intro U V hUo hU hVo hV
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  have hU' : u ∈ phase f x n 0 := h0 ▸ mem_univ u
  have hV' : v ∈ phase f x n 0 := h0 ▸ mem_univ v
  obtain ⟨a, _, ha⟩ := mem_tailLimits_iff.mp hU' U hUo hu 0
  obtain ⟨b, hb, hbV⟩ := mem_tailLimits_iff.mp hV' V hVo hv (a + 1)
  refine ⟨b - a, by omega, f^[n * a] x, by simpa only [Nat.zero_add] using ha, ?_⟩
  rw [← iterate_add_apply, ← Nat.mul_add, Nat.sub_add_cancel (show a ≤ b by omega)]
  simpa only [Nat.zero_add] using hbV

theorem phase_zero_eq_univ_of_phase_one (f : X ≃ₜ X) (x : X) (n : ℕ)
    (hcover : ∀ y : X, ∃ i < n, y ∈ phase f x n i)
    (h1 : phase f x n 1 = phase f x n 0) : phase f x n 0 = univ := by
  have hphase (i : ℕ) : phase f x n i = phase f x n 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [← image_phase, ih, image_phase, h1]
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i, _, hi⟩ := hcover y
  exact hphase i ▸ hi

end MO512635

end

section

open Function Set TopologicalSpace

namespace MO512635

variable {X : Type*} [TopologicalSpace X]

/-- A nonconstant cycle of sets with disjoint material interiors has a
prime-indexed invariant subunion and a nonempty open set outside it. -/
theorem exists_prime_invariant_subunion (f : X → X) (hf : Function.Injective f)
    (Y : ℕ → Set X) {n : ℕ} (_hn : 0 < n)
    (hstep : ∀ i : ℕ, f '' Y i = Y (i + 1)) (hreturn : Y n = Y 0)
    (hneq : Y 1 ≠ Y 0) (hinterior : ∀ i, (interior (Y i)).Nonempty)
    (hoverlap : ∀ i j, (Y j ∩ interior (Y i)).Nonempty → Y j = Y i) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      ∃ B U V : Set X, MapsTo f^[p] B B ∧
        IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧ U ⊆ B ∧ Disjoint B V := by
  let F : Set X → Set X := Set.image f
  have hiter (k i : ℕ) : F^[k] (Y i) = Y (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simpa only [Nat.add_assoc] using hstep (i + k)
  have hset (k i : ℕ) : f^[k] '' Y i = Y (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp, ih]
      simpa only [Nat.add_assoc] using hstep (i + k)
  let d := minimalPeriod F (Y 0)
  have hdvd {k : ℕ} (hk : Y k = Y 0) : d ∣ k := by
    have hperiod : IsPeriodicPt F k (Y 0) := by
      change F^[k] (Y 0) = Y 0
      simpa only [hiter, Nat.zero_add] using hk
    exact hperiod.minimalPeriod_dvd
  have hd : d ∣ n := hdvd hreturn
  have hd₁ : d ≠ 1 := by
    intro heq
    have h := isPeriodicPt_minimalPeriod F (Y 0)
    change F^[d] (Y 0) = Y 0 at h
    rw [heq, hiter, Nat.zero_add] at h
    exact hneq h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd₁
  let B := ⋃ k : ℕ, Y (p * k)
  have hB : MapsTo f^[p] B B := by
    intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have hmem : f^[p] x ∈ f^[p] '' Y (p * k) := mem_image_of_mem _ hxk
    rw [hset, ← Nat.mul_succ] at hmem
    exact mem_iUnion.mpr ⟨k + 1, hmem⟩
  refine ⟨p, hp, hpd.trans hd, B, interior (Y 0), interior (Y 1), hB,
    isOpen_interior, hinterior 0, isOpen_interior, hinterior 1, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨0, by simpa only [Nat.mul_zero] using interior_subset hx⟩
  · rw [Set.disjoint_left]
    intro x hx hxV
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have heq := hoverlap 1 (p * k) ⟨x, hxk, hxV⟩
    by_cases hk : k = 0
    · subst k
      exact hneq (by simpa only [Nat.mul_zero] using heq.symm)
    · have hpk : 0 < p * k := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hk)
      have hpred : Y (p * k - 1) = Y 0 := by
        apply Set.image_injective.mpr hf
        rw [hstep, hstep, Nat.sub_add_cancel (by omega)]
        exact heq
      have hp' : p ∣ p * k - 1 := hpd.trans (hdvd hpred)
      have hOne := Nat.dvd_sub (dvd_mul_right p k) hp'
      rw [show p * k - (p * k - 1) = 1 by omega] at hOne
      exact hp.not_dvd_one hOne

/-- The two open witnesses obstruct every positive power of the prime
iterate, in the same form as power transitivity. -/
theorem exists_prime_translate_obstruction (f : X → X) (hf : Function.Injective f)
    (Y : ℕ → Set X) {n : ℕ} (hn : 0 < n)
    (hstep : ∀ i : ℕ, f '' Y i = Y (i + 1)) (hreturn : Y n = Y 0)
    (hneq : Y 1 ≠ Y 0) (hinterior : ∀ i, (interior (Y i)).Nonempty)
    (hoverlap : ∀ i j, (Y j ∩ interior (Y i)).Nonempty → Y j = Y i) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      ∃ U V : Set X, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
        ∀ (k : ℕ) (x : X), x ∈ U → f^[p * k] x ∉ V := by
  obtain ⟨p, hp, hpn, B, U, V, hB, hU, hUne, hV, hVne, hUB, hBV⟩ :=
    exists_prime_invariant_subunion f hf Y hn hstep hreturn hneq hinterior hoverlap
  refine ⟨p, hp, hpn, U, V, hU, hUne, hV, hVne, ?_⟩
  intro k x hx hxV
  have hxB : f^[p * k] x ∈ B := by
    rw [Function.iterate_mul]
    exact hB.iterate k (hUB hx)
  exact Set.disjoint_left.mp hBV hxB hxV

end MO512635

end

section

open Set

namespace MO512635

variable {X : Type*} [TopologicalSpace X] [Nonempty X] [BaireSpace X]
  [SecondCountableTopology X]

/-- Among the positive powers of a transitive homeomorphism, the behaviour on prime
powers of exponent one determines the transitive powers. -/
theorem powerTransitive_iff_prime_divisors (f : X ≃ₜ X) (hf : PowerTransitive f 1)
    {n : ℕ} (hn : 0 < n) : PowerTransitive f n ↔
      ∀ p : ℕ, p.Prime → p ∣ n → PowerTransitive f p := by
  refine ⟨fun hnT p _ hpn => powerTransitive_of_dvd hn hpn hnT, ?_⟩
  intro hprimes
  by_contra hnT
  obtain ⟨x, hdense⟩ := exists_dense_tail f hf
  have hcover := phase_cover f x hn hdense
  have hneq : phase f x n 1 ≠ phase f x n 0 := fun h1 =>
    hnT (powerTransitive_of_phase_zero_eq_univ f x n
      (phase_zero_eq_univ_of_phase_one f x n hcover h1))
  have hreturn : phase f x n n = phase f x n 0 := by
    simpa only [Nat.zero_add] using phase_add_period (f : X → X) x n 0
  obtain ⟨p, hp, hpn, U, V, hUo, hU, hVo, hV, havoid⟩ :=
    exists_prime_translate_obstruction f f.injective (phase f x n) hn (image_phase f x n)
      hreturn hneq (phase_interior_nonempty f x hn hcover)
      (fun _ _ h => phase_eq_of_meets_interior f x hn h)
  obtain ⟨k, _, y, hy, hyV⟩ := hprimes p hp hpn U V hUo hU hVo hV
  exact havoid k y hy hyV

end MO512635

end

section

open Set

namespace MO512635

/-- The period at stage `j` is the product of the first `j` multipliers. -/
def periodChain (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => periodChain p j * p j

theorem periodChain_pos {p : ℕ → ℕ} (hp : ∀ j, 0 < p j) (j : ℕ) :
    0 < periodChain p j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.mul_pos ih (hp j)

theorem periodChain_dvd (p : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    periodChain p i ∣ periodChain p j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => exact ih.trans (dvd_mul_right _ _)

theorem periodChain_coprime {p : ℕ → ℕ} {n : ℕ} (h : ∀ j, (p j).Coprime n) (j : ℕ) :
    (periodChain p j).Coprime n := by
  induction j with
  | zero => exact Nat.coprime_one_left n
  | succ j ih => exact Nat.coprime_mul_iff_left.mpr ⟨ih, h j⟩

theorem multiplier_dvd_periodChain (p : ℕ → ℕ) (j : ℕ) :
    p j ∣ periodChain p (j + 1) := dvd_mul_left _ _

theorem exists_prime_sequence {P : Set ℕ} (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime) :
    ∃ p : ℕ → ℕ, (∀ j, (p j).Prime) ∧ Set.range p = P := by
  letI : Nonempty P := hP.to_subtype
  obtain ⟨g, hg⟩ := exists_surjective_nat P
  refine ⟨fun j => (g j).val, fun j => hprime _ (g j).property, ?_⟩
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    exact (g j).property
  · intro ha
    obtain ⟨j, hj⟩ := hg ⟨a, ha⟩
    exact ⟨j, congrArg Subtype.val hj⟩

variable (H : ℕ → Set ℤ) (hexit : ∀ t : ℤ, ∃ j, t ∉ H j)

/-- The first stage whose remaining hole omits this integer. -/
noncomputable def exitStage (t : ℤ) : ℕ := by
  classical
  exact Nat.find (hexit t)

/-- Consecutive shells are given different bits. -/
noncomputable def shellSeed (t : ℤ) : Bool := decide (exitStage H hexit t % 2 = 1)

theorem exitStage_of_shell (hanti : Antitone H) {j : ℕ} {t : ℤ}
    (ht : t ∈ H j) (hnext : t ∉ H (j + 1)) : exitStage H hexit t = j + 1 := by
  classical
  unfold exitStage
  refine (Nat.find_eq_iff (hexit t)).mpr ⟨hnext, ?_⟩
  intro k hk hn
  exact hn (hanti (Nat.lt_succ_iff.mp hk) ht)

theorem shellSeed_of_shell (hanti : Antitone H) {j : ℕ} {t : ℤ}
    (ht : t ∈ H j) (hnext : t ∉ H (j + 1)) :
    shellSeed H hexit t = decide ((j + 1) % 2 = 1) := by
  unfold shellSeed
  rw [exitStage_of_shell H hexit hanti ht hnext]

/-- Outside the `j`th hole, the seed agrees across a residue class modulo `q j`. -/
theorem shellSeed_eq_of_outside {q : ℕ → ℕ}
    (hchain : ∀ ⦃a b : ℕ⦄, a ≤ b → q a ∣ q b)
    (hresidue : ∀ (j : ℕ) (u t : ℤ), ((q j : ℤ) ∣ u - t) → (u ∈ H j ↔ t ∈ H j))
    {j : ℕ} {u t : ℤ} (ht : t ∉ H j) (hmod : (q j : ℤ) ∣ u - t) :
    shellSeed H hexit u = shellSeed H hexit t := by
  classical
  let e := exitStage H hexit t
  have hej : e ≤ j := Nat.find_min' (hexit t) ht
  have hsame (k : ℕ) (hk : k ≤ j) : u ∈ H k ↔ t ∈ H k := by
    have hdvd : (q k : ℤ) ∣ (q j : ℤ) := by exact_mod_cast hchain hk
    exact hresidue k u t (hdvd.trans hmod)
  have hstage : exitStage H hexit u = e := by
    unfold exitStage
    refine (Nat.find_eq_iff (hexit u)).mpr ⟨?_, ?_⟩
    · exact fun hu => Nat.find_spec (hexit t) ((hsame e hej).mp hu)
    · intro k hk hku
      have hkt : t ∉ H k := fun ht' => hku ((hsame k (hk.le.trans hej)).mpr ht')
      exact (Nat.not_lt_of_ge (Nat.find_min' (hexit t) hkt)) hk
  unfold shellSeed
  rw [hstage]

/-- Every hole contains witnesses of the two distinct bits. -/
theorem shellSeed_exists_ne (hanti : Antitone H)
    (hshell : ∀ j : ℕ, (H j \ H (j + 1)).Nonempty) (j : ℕ) :
    ∃ a ∈ H j, ∃ b ∈ H j, shellSeed H hexit a ≠ shellSeed H hexit b := by
  obtain ⟨a, ha, ha'⟩ := hshell j
  obtain ⟨b, hb, hb'⟩ := hshell (j + 1)
  refine ⟨a, ha, b, hanti (Nat.le_succ j) hb, ?_⟩
  rw [shellSeed_of_shell H hexit hanti ha ha', shellSeed_of_shell H hexit hanti hb hb']
  intro heq
  have hparity : ((j + 1) % 2 = 1) ↔ (((j + 1) + 1) % 2 = 1) := by
    simpa only [decide_eq_true_eq] using (congrArg (fun b : Bool => b = true) heq).to_iff
  omega

end MO512635

end

section

namespace MO512635Holes

/-- The unfilled residue class at stage `j`. -/
def hole (q : ℕ → ℕ) (r : ℕ → ℤ) (j : ℕ) : Set ℤ :=
  {t | (q j : ℤ) ∣ t - r j}

/-- Choose a sub-class of the current hole which misses the next integer to be excluded. -/
def residue (q : ℕ → ℕ) (z : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 =>
    if (q (j + 1) : ℤ) ∣ z j - residue q z j then
      residue q z j + (q j : ℤ)
    else
      residue q z j

theorem mem_hole (q : ℕ → ℕ) (r : ℕ → ℤ) (j : ℕ) (t : ℤ) :
    t ∈ hole q r j ↔ (q j : ℤ) ∣ t - r j := Iff.rfl

theorem hole_zero (q : ℕ → ℕ) (r : ℕ → ℤ) (hzero : q 0 = 1) :
    hole q r 0 = Set.univ := by
  ext t
  simp [hole, hzero]

theorem hole_iff_of_dvd_sub (q : ℕ → ℕ) (r : ℕ → ℤ) (j : ℕ) {t u : ℤ}
    (h : (q j : ℤ) ∣ t - u) : t ∈ hole q r j ↔ u ∈ hole q r j := by
  change (q j : ℤ) ∣ t - r j ↔ (q j : ℤ) ∣ u - r j
  constructor
  · intro ht
    have hu := dvd_sub ht h
    rwa [show (t - r j) - (t - u) = u - r j by ring] at hu
  · intro hu
    have ht := dvd_add h hu
    rwa [sub_add_sub_cancel] at ht

theorem period_dvd_next (q p : ℕ → ℕ) (hstep : ∀ j, q (j + 1) = q j * p j) (j : ℕ) :
    (q j : ℤ) ∣ (q (j + 1) : ℤ) := by
  rw [hstep j, Nat.cast_mul]
  exact dvd_mul_right _ _

theorem period_dvd_of_le (q p : ℕ → ℕ) (hstep : ∀ j, q (j + 1) = q j * p j)
    {j k : ℕ} (hjk : j ≤ k) : (q j : ℤ) ∣ (q k : ℤ) := by
  induction k, hjk using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih => exact dvd_trans ih (period_dvd_next q p hstep k)

theorem period_lt_next (q p : ℕ → ℕ) (hq : ∀ j, 0 < q j) (hp : ∀ j, 2 ≤ p j)
    (hstep : ∀ j, q (j + 1) = q j * p j) (j : ℕ) : q j < q (j + 1) := by
  rw [hstep j]
  have hp' : 1 < p j := by have := hp j; omega
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp' (hq j)

theorem next_period_not_dvd (q p : ℕ → ℕ) (hq : ∀ j, 0 < q j) (hp : ∀ j, 2 ≤ p j)
    (hstep : ∀ j, q (j + 1) = q j * p j) (j : ℕ) :
    ¬ (q (j + 1) : ℤ) ∣ (q j : ℤ) := by
  intro h
  have hle := Nat.le_of_dvd (hq j) (Int.ofNat_dvd.mp h)
  exact (not_le_of_gt (period_lt_next q p hq hp hstep j)) hle

theorem residue_step_dvd (q : ℕ → ℕ) (z : ℕ → ℤ) (j : ℕ) :
    (q j : ℤ) ∣ residue q z (j + 1) - residue q z j := by
  by_cases h : (q (j + 1) : ℤ) ∣ z j - residue q z j
  · simp [residue, h]
  · simp [residue, h]

theorem hole_succ_subset (q p : ℕ → ℕ) (z : ℕ → ℤ)
    (hstep : ∀ j, q (j + 1) = q j * p j) (j : ℕ) :
    hole q (residue q z) (j + 1) ⊆ hole q (residue q z) j := by
  intro t ht
  have h := dvd_add (dvd_trans (period_dvd_next q p hstep j) ht) (residue_step_dvd q z j)
  simpa only [mem_hole, sub_add_sub_cancel] using h

theorem hole_antitone (q p : ℕ → ℕ) (z : ℕ → ℤ)
    (hstep : ∀ j, q (j + 1) = q j * p j) : Antitone (hole q (residue q z)) :=
  antitone_nat_of_succ_le (hole_succ_subset q p z hstep)

theorem hole_diff_nonempty (q p : ℕ → ℕ) (z : ℕ → ℤ) (hq : ∀ j, 0 < q j)
    (hp : ∀ j, 2 ≤ p j) (hstep : ∀ j, q (j + 1) = q j * p j) (j : ℕ) :
    (hole q (residue q z) j \ hole q (residue q z) (j + 1)).Nonempty := by
  refine ⟨residue q z (j + 1) + (q j : ℤ), ?_, ?_⟩
  · rw [mem_hole]
    have h := dvd_add (residue_step_dvd q z j) (dvd_refl (q j : ℤ))
    rwa [show residue q z (j + 1) - residue q z j + (q j : ℤ) =
      residue q z (j + 1) + (q j : ℤ) - residue q z j by ring] at h
  · simpa only [mem_hole, add_sub_cancel_left] using next_period_not_dvd q p hq hp hstep j

theorem excluded_succ (q p : ℕ → ℕ) (z : ℕ → ℤ) (hq : ∀ j, 0 < q j)
    (hp : ∀ j, 2 ≤ p j) (hstep : ∀ j, q (j + 1) = q j * p j) (j : ℕ) :
    z j ∉ hole q (residue q z) (j + 1) := by
  rw [mem_hole]
  by_cases h : (q (j + 1) : ℤ) ∣ z j - residue q z j
  · rw [residue, if_pos h]
    intro h'
    apply next_period_not_dvd q p hq hp hstep j
    have hd := dvd_sub h h'
    rwa [show (z j - residue q z j) - (z j - (residue q z j + (q j : ℤ))) =
      (q j : ℤ) by ring] at hd
  · simpa only [residue, if_neg h] using h

theorem excluded_eventually (q p : ℕ → ℕ) (z : ℕ → ℤ) (hz : Function.Surjective z)
    (hq : ∀ j, 0 < q j) (hp : ∀ j, 2 ≤ p j) (hstep : ∀ j, q (j + 1) = q j * p j)
    (t : ℤ) : ∃ j, t ∉ hole q (residue q z) j := by
  obtain ⟨j, rfl⟩ := hz t
  exact ⟨j + 1, excluded_succ q p z hq hp hstep j⟩

theorem intersection_empty (q p : ℕ → ℕ) (z : ℕ → ℤ) (hz : Function.Surjective z)
    (hq : ∀ j, 0 < q j) (hp : ∀ j, 2 ≤ p j) (hstep : ∀ j, q (j + 1) = q j * p j) :
    (⋂ j, hole q (residue q z) j) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨j, hj⟩ := excluded_eventually q p z hz hq hp hstep t
  exact hj (Set.mem_iInter.mp ht j)

/-- A computable enumeration of all integers. -/
def integerAt (n : ℕ) : ℤ :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

theorem integerAt_surjective : Function.Surjective integerAt := by
  intro t
  cases t with
  | ofNat n =>
    refine ⟨2 * n, ?_⟩
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : 2 * n / 2 = n := by omega
    simp [integerAt, hm, hd]
  | negSucc n =>
    refine ⟨2 * n + 1, ?_⟩
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [integerAt, hd]

end MO512635Holes

end

section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace MO512635

/-- Integer translation of a two-sided configuration. -/
def toeplitzTranslate {A : Type*} (a : ℤ) (x : ℤ → A) : ℤ → A :=
  fun t => x (t + a)

@[simp]
theorem toeplitzTranslate_zero {A : Type*} (x : ℤ → A) :
    toeplitzTranslate 0 x = x := by
  funext t
  simp [toeplitzTranslate]

theorem toeplitzTranslate_add {A : Type*} (a b : ℤ) (x : ℤ → A) :
    toeplitzTranslate a (toeplitzTranslate b x) = toeplitzTranslate (a + b) x := by
  funext t
  simp [toeplitzTranslate, add_assoc]


theorem continuous_toeplitzTranslate {A : Type*} [TopologicalSpace A] (a : ℤ) :
    Continuous (toeplitzTranslate (A := A) a) :=
  continuous_pi fun t => continuous_apply (t + a)

/-- A full shift orbit closure. -/
def toeplitzHull {A : Type*} [TopologicalSpace A] (x : ℤ → A) : Set (ℤ → A) :=
  closure (range fun a : ℤ => toeplitzTranslate a x)

theorem toeplitzTranslate_mem_hull {A : Type*} [TopologicalSpace A] (x : ℤ → A) (a : ℤ) :
    toeplitzTranslate a x ∈ toeplitzHull x :=
  subset_closure (mem_range_self a)

theorem toeplitzTranslate_hull {A : Type*} [TopologicalSpace A]
    (x : ℤ → A) (a : ℤ) {z : ℤ → A} (hz : z ∈ toeplitzHull x) :
    toeplitzTranslate a z ∈ toeplitzHull x := by
  apply (closure_minimal _ isClosed_closure)
    (image_closure_subset_closure_image (continuous_toeplitzTranslate a) (mem_image_of_mem _ hz))
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  rw [toeplitzTranslate_add]
  exact toeplitzTranslate_mem_hull x _

/-- Any prescribed integer residue modulo q is attained by arbitrarily late n-multiples. -/
theorem exists_large_nat_mul_modeq {n q : ℕ} (hq : 0 < q) (hcop : n.Coprime q)
    (a : ℤ) (N : ℕ) : ∃ k ≥ N, (n : ℤ) * (k : ℤ) ≡ a [ZMOD ↑q] := by
  obtain ⟨w, hw⟩ := Int.mod_coprime hcop
  obtain ⟨r, hr₀, _, hr⟩ := Int.existsUnique_equiv (a * w) (show 0 < (q : ℤ) by exact_mod_cast hq)
  let k := r.toNat + q * N
  have hk : N ≤ k := by
    have hN := Nat.le_mul_of_pos_right N hq
    rw [Nat.mul_comm] at hN
    dsimp [k]
    omega
  have hkmod : (k : ℤ) ≡ a * w [ZMOD ↑q] := by
    calc
      (k : ℤ) = r + (q : ℤ) * (N : ℤ) := by simp [k, Int.toNat_of_nonneg hr₀]
      _ ≡ r [ZMOD ↑q] := Int.modEq_add_fac_self
      _ ≡ a * w [ZMOD ↑q] := hr
  refine ⟨k, hk, ?_⟩
  calc
    (n : ℤ) * (k : ℤ) ≡ (n : ℤ) * (a * w) [ZMOD ↑q] := hkmod.mul_left _
    _ = a * ((n : ℤ) * w) := by ring
    _ ≡ a * 1 [ZMOD ↑q] := hw.mul_left _
    _ = a := mul_one _

/-- Every open set meeting the hull is hit arbitrarily late by the forward n-step orbit
of the seed, provided n is relatively prime to the coordinate periods. -/
theorem toeplitz_late_hitting {A : Type*} [TopologicalSpace A]
    (x : ℤ → A) (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hchain : ∀ ⦃i j⦄, i ≤ j → q i ∣ q j)
    (hper : ∀ t : ℤ, ∃ i, ∀ b : ℤ, x (t + (q i : ℤ) * b) = x t)
    (n : ℕ) (hcop : ∀ i, n.Coprime (q i))
    (U : Set (ℤ → A)) (hU : IsOpen U) (hne : (U ∩ toeplitzHull x).Nonempty) (N : ℕ) :
    ∃ k ≥ N, toeplitzTranslate ((n : ℤ) * (k : ℤ)) x ∈ U := by
  classical
  obtain ⟨z, hzU, hz⟩ := hne
  obtain ⟨_, ha, a, rfl⟩ := mem_closure_iff.mp hz U hU hzU
  have hUnhds := hU.mem_nhds ha
  rw [nhds_pi, Filter.mem_pi'] at hUnhds
  obtain ⟨I, T, hT, hTU⟩ := hUnhds
  choose i hi using hper
  let J := I.sup fun t => i (t + a)
  have hpattern (t : ℤ) (ht : t ∈ I) (v : ℤ) :
      x (t + a + (q J : ℤ) * v) = x (t + a) := by
    have hij : i (t + a) ≤ J := Finset.le_sup (f := fun t => i (t + a)) ht
    obtain ⟨m, hm⟩ := hchain hij
    have hmul : (q J : ℤ) = (q (i (t + a)) : ℤ) * (m : ℤ) := by exact_mod_cast hm
    rw [hmul, mul_assoc]
    exact hi (t + a) ((m : ℤ) * v)
  obtain ⟨k, hk, hmod⟩ := exists_large_nat_mul_modeq (hq J) (hcop J) a N
  obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp hmod.symm
  refine ⟨k, hk, hTU ?_⟩
  intro t ht
  change x (t + (n : ℤ) * (k : ℤ)) ∈ T t
  rw [hv, ← add_assoc, hpattern t ht v]
  exact mem_of_mem_nhds (hT t)

/-- The left shift on the hull of a two-sided configuration. -/
def toeplitzHullShift {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    toeplitzHull x → toeplitzHull x :=
  fun z => ⟨toeplitzTranslate 1 z.val, toeplitzTranslate_hull x 1 z.property⟩


/-- The integer translations act by homeomorphisms of the orbit closure. -/
def toeplitzHullTranslate {A : Type*} [TopologicalSpace A] (x : ℤ → A) (a : ℤ) :
    toeplitzHull x ≃ₜ toeplitzHull x where
  toFun z := ⟨toeplitzTranslate a z.val, toeplitzTranslate_hull x a z.property⟩
  invFun z := ⟨toeplitzTranslate (-a) z.val, toeplitzTranslate_hull x (-a) z.property⟩
  left_inv z := by
    apply Subtype.ext
    change toeplitzTranslate (-a) (toeplitzTranslate a z.val) = z.val
    simp [toeplitzTranslate_add]
  right_inv z := by
    apply Subtype.ext
    change toeplitzTranslate a (toeplitzTranslate (-a) z.val) = z.val
    simp [toeplitzTranslate_add]
  continuous_toFun :=
    ((continuous_toeplitzTranslate a).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_toeplitzTranslate (-a)).comp continuous_subtype_val).subtype_mk _

@[simp]
theorem toeplitzHullTranslate_one_coe {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    (toeplitzHullTranslate x 1 : toeplitzHull x → toeplitzHull x) = toeplitzHullShift x := rfl

theorem toeplitzHullShift_iterate_coe {A : Type*} [TopologicalSpace A]
    (x : ℤ → A) (z : toeplitzHull x) (k : ℕ) :
    ((toeplitzHullShift x)^[k] z : ℤ → A) = toeplitzTranslate (k : ℤ) z.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    change toeplitzTranslate 1 (((toeplitzHullShift x)^[k] z : ℤ → A)) = _
    rw [ih, toeplitzTranslate_add, Nat.cast_succ, add_comm (1 : ℤ)]

/-- The n-step forward orbit of the original configuration has dense tails in the hull. -/
theorem toeplitz_hull_dense_tails {A : Type*} [TopologicalSpace A]
    (x : ℤ → A) (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hchain : ∀ ⦃i j⦄, i ≤ j → q i ∣ q j)
    (hper : ∀ t : ℤ, ∃ i, ∀ b : ℤ, x (t + (q i : ℤ) * b) = x t)
    (n : ℕ) (hcop : ∀ i, n.Coprime (q i))
    (U : Set (toeplitzHull x)) (hU : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    ∃ k ≥ N, (toeplitzHullShift x)^[n * k]
      ⟨x, by simpa using toeplitzTranslate_mem_hull x 0⟩ ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk, hhit⟩ :=
    toeplitz_late_hitting x q hq hchain hper n hcop V hV ⟨z.val, hz, z.property⟩ N
  refine ⟨k, hk, ?_⟩
  change ((toeplitzHullShift x)^[n * k] _ : ℤ → A) ∈ V
  rw [toeplitzHullShift_iterate_coe]
  simpa using hhit

/-- The n-step shift has positive hitting times between any nonempty open sets
in the hull, provided n is coprime to all the periods. -/
theorem toeplitz_powerTransitive {A : Type*} [TopologicalSpace A]
    (x : ℤ → A) (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hchain : ∀ ⦃i j⦄, i ≤ j → q i ∣ q j)
    (hper : ∀ t : ℤ, ∃ i, ∀ b : ℤ, x (t + (q i : ℤ) * b) = x t)
    (n : ℕ) (hcop : ∀ i, n.Coprime (q i)) :
    PowerTransitive (toeplitzHullShift x) n := by
  intro U V hU hUne hV hVne
  obtain ⟨a, _, ha⟩ := toeplitz_hull_dense_tails x q hq hchain hper n hcop U hU hUne 0
  obtain ⟨b, hb, hhit⟩ := toeplitz_hull_dense_tails x q hq hchain hper n hcop V hV hVne (a + 1)
  refine ⟨b - a, by omega, _, ha, ?_⟩
  rw [← iterate_add_apply, ← Nat.mul_add, Nat.sub_add_cancel (show a ≤ b by omega)]
  exact hhit


end MO512635

end

section

open Filter Function Set TopologicalSpace

namespace MO512635

/-- A multiple of any integer coprime to q represents a prescribed residue
with multiplier between zero and q−1. -/
theorem exists_small_nat_mul_modeq {n q : ℕ} (hq : 0 < q) (hcop : n.Coprime q)
    (a : ℤ) : ∃ k < q, (n : ℤ) * (k : ℤ) ≡ a [ZMOD ↑q] := by
  obtain ⟨k, _, hk⟩ := exists_large_nat_mul_modeq hq hcop a 0
  have hm : ((k % q : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD ↑q] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq k q)
  exact ⟨k % q, Nat.mod_lt k hq, (hm.mul_left _).trans hk⟩

/-- Every open set meeting the hull has a uniform bound on the waiting time
from every point and every time in the forward n-step orbit. -/
theorem toeplitz_uniform_hitting {A : Type*} [TopologicalSpace A] [T1Space A]
    (x : ℤ → A) (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hchain : ∀ ⦃i j⦄, i ≤ j → q i ∣ q j)
    (hper : ∀ t : ℤ, ∃ i, ∀ b : ℤ, x (t + (q i : ℤ) * b) = x t)
    (n : ℕ) (hcop : ∀ i, n.Coprime (q i))
    (U : Set (ℤ → A)) (hU : IsOpen U) (hne : (U ∩ toeplitzHull x).Nonempty) :
    ∃ L > 0, ∀ z ∈ toeplitzHull x, ∀ N : ℕ,
      ∃ k, N ≤ k ∧ k < N + L ∧ toeplitzTranslate ((n : ℤ) * (k : ℤ)) z ∈ U := by
  classical
  obtain ⟨y, hyU, hy⟩ := hne
  obtain ⟨_, ha, a, rfl⟩ := mem_closure_iff.mp hy U hU hyU
  have hUnhds := hU.mem_nhds ha
  rw [nhds_pi, Filter.mem_pi'] at hUnhds
  obtain ⟨I, T, hT, hTU⟩ := hUnhds
  let C : Set (ℤ → A) := (I : Set ℤ).pi (fun t => {x (t + a)})
  have hC : IsClosed C := isClosed_set_pi fun _ _ => isClosed_singleton
  have hCU : C ⊆ U := by
    intro z hz
    apply hTU
    intro t ht
    have heq : z t = x (t + a) := hz t ht
    rw [heq]
    exact mem_of_mem_nhds (hT t)
  choose i hi using hper
  let J := I.sup fun t => i (t + a)
  have hpattern (t : ℤ) (ht : t ∈ I) (v : ℤ) :
      x (t + a + (q J : ℤ) * v) = x (t + a) := by
    have hij : i (t + a) ≤ J := Finset.le_sup (f := fun t => i (t + a)) ht
    obtain ⟨m, hm⟩ := hchain hij
    have hmul : (q J : ℤ) = (q (i (t + a)) : ℤ) * (m : ℤ) := by exact_mod_cast hm
    rw [hmul, mul_assoc]
    exact hi (t + a) ((m : ℤ) * v)
  let B : Set (ℤ → A) :=
    ⋃ j : Fin (q J), toeplitzTranslate ((n : ℤ) * (j.val : ℤ)) ⁻¹' C
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ =>
    hC.preimage (continuous_toeplitzTranslate _)
  have hCover : range (fun b : ℤ => toeplitzTranslate b x) ⊆ B := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨k, hk, hmod⟩ := exists_small_nat_mul_modeq (hq J) (hcop J) (a - b)
    obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp hmod.symm
    refine mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
    change toeplitzTranslate ((n : ℤ) * (k : ℤ)) (toeplitzTranslate b x) ∈ C
    intro t ht
    change x (t + (n : ℤ) * (k : ℤ) + b) = x (t + a)
    rw [show t + (n : ℤ) * (k : ℤ) + b = t + a + (q J : ℤ) * v by rw [hv]; ring]
    exact hpattern t ht v
  have hHullB : toeplitzHull x ⊆ B := closure_minimal hCover hB
  refine ⟨q J, hq J, ?_⟩
  intro z hz N
  have hz' := toeplitzTranslate_hull x ((n : ℤ) * (N : ℤ)) hz
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hHullB hz')
  refine ⟨N + r.val, Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt N, hCU ?_⟩
  change toeplitzTranslate ((n : ℤ) * (r.val : ℤ))
    (toeplitzTranslate ((n : ℤ) * (N : ℤ)) z) ∈ C at hr
  rw [toeplitzTranslate_add] at hr
  have hcast : (n : ℤ) * ((N + r.val : ℕ) : ℤ) =
      (n : ℤ) * (r.val : ℤ) + (n : ℤ) * (N : ℤ) := by push_cast; ring
  rw [hcast]
  exact hr

/-- Each point of the hull has a dense forward orbit for every power coprime
to all coordinate periods. The waiting-time bound depends only on the open set. -/
theorem toeplitz_hull_uniform_hitting {A : Type*} [TopologicalSpace A] [T1Space A]
    (x : ℤ → A) (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hchain : ∀ ⦃i j⦄, i ≤ j → q i ∣ q j)
    (hper : ∀ t : ℤ, ∃ i, ∀ b : ℤ, x (t + (q i : ℤ) * b) = x t)
    (n : ℕ) (hcop : ∀ i, n.Coprime (q i))
    (U : Set (toeplitzHull x)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ L > 0, ∀ z : toeplitzHull x, ∀ N : ℕ,
      ∃ k, N ≤ k ∧ k < N + L ∧ (toeplitzHullShift x)^[n * k] z ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨y, hy⟩ := hne
  obtain ⟨L, hL, hhit⟩ :=
    toeplitz_uniform_hitting x q hq hchain hper n hcop V hV ⟨y.val, hy, y.property⟩
  refine ⟨L, hL, ?_⟩
  intro z N
  obtain ⟨k, hk, hk', hkV⟩ := hhit z.val z.property N
  refine ⟨k, hk, hk', ?_⟩
  change ((toeplitzHullShift x)^[n * k] z : ℤ → A) ∈ V
  rw [toeplitzHullShift_iterate_coe]
  simpa only [Nat.cast_mul] using hkV


end MO512635

end

section

open Function Set TopologicalSpace

namespace MO512635.BinaryObstruction

abbrev Config := ℤ → Bool

def translate (s : ℤ) (x : Config) : Config := fun t ↦ x (t + s)

@[simp] theorem translate_zero (x : Config) : translate 0 x = x := by
  funext t
  simp [translate]

theorem translate_translate (s t : ℤ) (x : Config) :
    translate s (translate t x) = translate (s + t) x := by
  funext k
  simp [translate, add_assoc]

theorem translate_continuous (s : ℤ) : Continuous (translate s) :=
  continuous_pi fun t ↦ continuous_apply (t + s)

def translateHomeomorph (s : ℤ) : Config ≃ₜ Config where
  toFun := translate s
  invFun := translate (-s)
  left_inv x := by rw [translate_translate, neg_add_cancel, translate_zero]
  right_inv x := by rw [translate_translate, add_neg_cancel, translate_zero]
  continuous_toFun := translate_continuous s
  continuous_invFun := translate_continuous (-s)

def orbit (seed : Config) : Set Config := Set.range fun j : ℤ ↦ translate j seed

def orbitClosure (seed : Config) : Set Config := closure (orbit seed)

theorem translate_image_orbit (seed : Config) (s : ℤ) : translate s '' orbit seed = orbit seed := by
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [translate_translate]
    exact ⟨s + j, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨translate (j - s) seed, ⟨j - s, rfl⟩, ?_⟩
    rw [translate_translate, show s + (j - s) = j by omega]

theorem translate_image_orbitClosure (seed : Config) (s : ℤ) :
    translate s '' orbitClosure seed = orbitClosure seed := by
  change (translateHomeomorph s) '' closure (orbit seed) = closure (orbit seed)
  rw [Homeomorph.image_closure]
  change closure (translate s '' orbit seed) = closure (orbit seed)
  rw [translate_image_orbit]

theorem translate_mem_orbitClosure {seed x : Config} (s : ℤ) (hx : x ∈ orbitClosure seed) :
    translate s x ∈ orbitClosure seed := by
  rw [← translate_image_orbitClosure seed s]
  exact mem_image_of_mem _ hx

def orbitClosureShift (seed : Config) : orbitClosure seed ≃ₜ orbitClosure seed where
  toFun x := ⟨translate 1 x, translate_mem_orbitClosure 1 x.property⟩
  invFun x := ⟨translate (-1) x, translate_mem_orbitClosure (-1) x.property⟩
  left_inv x := by
    apply Subtype.ext
    change translate (-1) (translate 1 x) = x.val
    rw [translate_translate, neg_add_cancel, translate_zero]
  right_inv x := by
    apply Subtype.ext
    change translate 1 (translate (-1) x) = x.val
    rw [translate_translate, add_neg_cancel, translate_zero]
  continuous_toFun :=
    ((translate_continuous 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((translate_continuous (-1)).comp continuous_subtype_val).subtype_mk _

@[simp] theorem orbitClosureShift_apply_val (seed : Config) (x : orbitClosure seed) :
    (orbitClosureShift seed x : Config) = translate 1 x := rfl

theorem orbitClosureShift_iterate_val (seed : Config) (k : ℕ) (x : orbitClosure seed) :
    (((orbitClosureShift seed : orbitClosure seed → orbitClosure seed)^[k]) x : Config) =
      translate (k : ℤ) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', orbitClosureShift_apply_val, ih, translate_translate]
    congr 1
    omega

/-- Require the two values witnessed in the seed at coordinates a and b.
The cylinder for phase s reads these at coordinates a-s and b-s. -/
def cylinder (seed : Config) (a b s : ℤ) : Set Config :=
  {x | x (a - s) = seed a ∧ x (b - s) = seed b}

theorem isOpen_cylinder (seed : Config) (a b s : ℤ) :
    IsOpen (cylinder seed a b s) := by
  change IsOpen ((fun x : Config ↦ x (a - s)) ⁻¹' {seed a} ∩
    (fun x : Config ↦ x (b - s)) ⁻¹' {seed b})
  exact ((isOpen_discrete _).preimage (continuous_apply (a - s))).inter
    ((isOpen_discrete _).preimage (continuous_apply (b - s)))

theorem translate_mem_cylinder (seed : Config) (a b s : ℤ) :
    translate s seed ∈ cylinder seed a b s := by
  simp [cylinder, translate]

private theorem phase_dvd_of_mem {seed : Config} {q : ℕ} {a b s j : ℤ}
    (hab : (q : ℤ) ∣ b - a) (hne : seed a ≠ seed b)
    (houtside : ∀ u v : ℤ, (q : ℤ) ∣ v - u → ¬ (q : ℤ) ∣ u - a → seed u = seed v)
    (h : translate j seed ∈ cylinder seed a b s) : (q : ℤ) ∣ j - s := by
  by_contra hd
  change seed (a - s + j) = seed a ∧ seed (b - s + j) = seed b at h
  have h₁ : (q : ℤ) ∣ (b - s + j) - (a - s + j) := by
    rw [show (b - s + j) - (a - s + j) = b - a by ring]
    exact hab
  have h₂ : ¬ (q : ℤ) ∣ (a - s + j) - a := by
    rw [show (a - s + j) - a = j - s by ring]
    exact hd
  exact hne (h.1.symm.trans ((houtside _ _ h₁ h₂).trans h.2))

/-- If two distinct bits occur at a and b in the same exceptional residue
and all other residues are constant, the phase-0 and phase-1 cylinders
cannot be connected by any positive power of an iterate sharing a factor with q. -/
theorem cylinder_no_hit {seed : Config} {q n p : ℕ} (hp : 1 < p)
    (hpq : p ∣ q) (hpn : p ∣ n) {a b : ℤ}
    (hab : (q : ℤ) ∣ b - a) (hne : seed a ≠ seed b)
    (houtside : ∀ u v : ℤ, (q : ℤ) ∣ v - u → ¬ (q : ℤ) ∣ u - a → seed u = seed v)
    (k : ℕ) {x : Config} (hx : x ∈ orbitClosure seed)
    (hU : x ∈ cylinder seed a b 0) :
    translate ((n * k : ℕ) : ℤ) x ∉ cylinder seed a b 1 := by
  intro hV
  let t : ℤ := (n * k : ℕ)
  let A : Set Config := cylinder seed a b 0 ∩ (translate t) ⁻¹' cylinder seed a b 1
  have hAo : IsOpen A :=
    (isOpen_cylinder seed a b 0).inter ((isOpen_cylinder seed a b 1).preimage
      (translate_continuous t))
  have hAx : x ∈ A := ⟨hU, hV⟩
  obtain ⟨_, hA, ⟨j, rfl⟩⟩ := mem_closure_iff.mp hx A hAo hAx
  have hA₀ : translate j seed ∈ cylinder seed a b 0 := hA.1
  have hA₁ : translate t (translate j seed) ∈ cylinder seed a b 1 := hA.2
  rw [translate_translate] at hA₁
  have hd₀ : (q : ℤ) ∣ j := by
    simpa only [sub_zero] using phase_dvd_of_mem hab hne houtside hA₀
  have hd₁ : (q : ℤ) ∣ t + j - 1 := phase_dvd_of_mem hab hne houtside hA₁
  have hpq' : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpq
  have hpt : (p : ℤ) ∣ t := by
    dsimp [t]
    exact_mod_cast dvd_mul_of_dvd_left hpn k
  have hOne := dvd_sub (dvd_add hpt (hpq'.trans hd₀)) (hpq'.trans hd₁)
  rw [show t + j - (t + j - 1) = 1 by ring] at hOne
  have hp1 : p ∣ 1 := by exact_mod_cast hOne
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hp1)

/-- Open witnesses in the orbit closure, in the form needed to disprove
power transitivity. The exceptional residue can be specified by either
witness coordinate. -/
theorem exists_no_hit_open_sets {seed : Config} {q n : ℕ} (hgcd : 1 < Nat.gcd q n)
    {a b : ℤ} (hab : (q : ℤ) ∣ b - a) (hne : seed a ≠ seed b)
    (houtside : ∀ u v : ℤ, (q : ℤ) ∣ v - u → ¬ (q : ℤ) ∣ u - a → seed u = seed v) :
    ∃ U V : Set (orbitClosure seed), IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ k : ℕ, ∀ x ∈ U, ((orbitClosureShift seed : orbitClosure seed → orbitClosure seed)^[n * k]) x ∉ V := by
  let U : Set (orbitClosure seed) := Subtype.val ⁻¹' cylinder seed a b 0
  let V : Set (orbitClosure seed) := Subtype.val ⁻¹' cylinder seed a b 1
  have hU : U.Nonempty := by
    refine ⟨⟨translate 0 seed, subset_closure ⟨0, rfl⟩⟩, ?_⟩
    exact translate_mem_cylinder seed a b 0
  have hV : V.Nonempty := by
    refine ⟨⟨translate 1 seed, subset_closure ⟨1, rfl⟩⟩, ?_⟩
    exact translate_mem_cylinder seed a b 1
  refine ⟨U, V, (isOpen_cylinder seed a b 0).preimage continuous_subtype_val, hU,
    (isOpen_cylinder seed a b 1).preimage continuous_subtype_val, hV, ?_⟩
  intro k x hx
  change (((orbitClosureShift seed : orbitClosure seed → orbitClosure seed)^[n * k]) x : Config) ∉
    cylinder seed a b 1
  rw [orbitClosureShift_iterate_val]
  exact cylinder_no_hit hgcd (Nat.gcd_dvd_left q n) (Nat.gcd_dvd_right q n) hab hne houtside k
    x.property hx

/-- The same obstruction for any presentation of the shift on the hull,
with the exceptional residue expressed by integer congruence. -/
theorem exists_no_hit_open_sets_of_map_modEq {seed : Config} {q n : ℕ}
    (hgcd : 1 < Nat.gcd q n) {a b r : ℤ} (ha : a ≡ r [ZMOD (q : ℤ)])
    (hb : b ≡ r [ZMOD (q : ℤ)]) (hne : seed a ≠ seed b)
    (houtside : ∀ u v : ℤ, u ≡ v [ZMOD (q : ℤ)] →
      ¬ u ≡ r [ZMOD (q : ℤ)] → seed u = seed v)
    (F : orbitClosure seed → orbitClosure seed)
    (hF : ∀ z, (F z : Config) = translate 1 z) :
    ∃ U V : Set (orbitClosure seed), IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ k : ℕ, ∀ x ∈ U, F^[n * k] x ∉ V := by
  have hShift : F = (orbitClosureShift seed : orbitClosure seed → orbitClosure seed) := by
    funext z
    exact Subtype.ext (hF z)
  rw [hShift]
  refine exists_no_hit_open_sets hgcd (Int.modEq_iff_dvd.mp (ha.trans hb.symm)) hne ?_
  intro u v huv hua
  exact houtside u v (Int.modEq_iff_dvd.mpr huv)
    (fun hur ↦ hua (Int.modEq_iff_dvd.mp (ha.trans hur.symm)))

end MO512635.BinaryObstruction

end

section

open Set

namespace MO512635

open MO512635Holes

/-- Every nonempty open set has a uniform finite bound on gaps between visits. -/
def UniformPowerHitting {X : Type*} [TopologicalSpace X] (f : X → X) (n : ℕ) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ L > 0, ∀ z : X, ∀ N : ℕ, ∃ k, N ≤ k ∧ k < N + L ∧ f^[n * k] z ∈ U

def multiplierHoles (p : ℕ → ℕ) : ℕ → Set ℤ :=
  hole (periodChain p) (residue (periodChain p) integerAt)

theorem multiplierHoles_exit (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (t : ℤ) :
    ∃ j, t ∉ multiplierHoles p j :=
  excluded_eventually (periodChain p) p integerAt integerAt_surjective
    (periodChain_pos (fun j => Nat.zero_lt_two.trans_le (hp j))) hp (fun _ => rfl) t

noncomputable def multiplierSeed (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) : ℤ → Bool :=
  shellSeed (multiplierHoles p) (multiplierHoles_exit p hp)

/-- The multipliers need not be prime. A power is transitive exactly when its index
is coprime to all multipliers, and those powers have bounded return gaps. -/
theorem multiplierSeed_power_properties (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) :
    let f := toeplitzHullShift (multiplierSeed p hp)
    (∀ n : ℕ, PowerTransitive f n ↔ ∀ j, n.Coprime (p j)) ∧
      ∀ n : ℕ, (∀ j, n.Coprime (p j)) → UniformPowerHitting f n := by
  classical
  let q := periodChain p
  have hq := periodChain_pos (fun j => Nat.zero_lt_two.trans_le (hp j))
  have hstep (j : ℕ) : q (j + 1) = q j * p j := rfl
  let r := residue q integerAt
  let H := multiplierHoles p
  have hexit : ∀ t : ℤ, ∃ j, t ∉ H j := multiplierHoles_exit p hp
  let x := multiplierSeed p hp
  have hanti : Antitone H := hole_antitone q p integerAt hstep
  have hshell := hole_diff_nonempty q p integerAt hq hp hstep
  have hoff (j : ℕ) (u t : ℤ) (ht : t ∉ H j) (hmod : (q j : ℤ) ∣ u - t) :
      x u = x t :=
    shellSeed_eq_of_outside H hexit (fun {_ _} h => periodChain_dvd p h)
      (fun i _ _ h => hole_iff_of_dvd_sub q r i h) ht hmod
  have hper (t : ℤ) : ∃ j, ∀ b : ℤ, x (t + (q j : ℤ) * b) = x t := by
    obtain ⟨j, hj⟩ := hexit t
    refine ⟨j, fun b => hoff j _ t hj ⟨b, ?_⟩⟩
    ring
  have hcop (n : ℕ) (hn : ∀ j, n.Coprime (p j)) (i : ℕ) : n.Coprime (q i) :=
    (periodChain_coprime (fun j => (hn j).symm) i).symm
  refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
  · intro htr j
    by_contra hbad
    let i := j + 1
    have hgcd₀ : 1 < Nat.gcd n (p j) := by
      have hpos := Nat.gcd_pos_of_pos_right n (Nat.zero_lt_two.trans_le (hp j))
      change Nat.gcd n (p j) ≠ 1 at hbad
      omega
    have hpgcd : Nat.gcd n (p j) ∣ Nat.gcd (q i) n :=
      Nat.dvd_gcd ((Nat.gcd_dvd_right n (p j)).trans (multiplier_dvd_periodChain p j))
        (Nat.gcd_dvd_left n (p j))
    have hgcd : 1 < Nat.gcd (q i) n :=
      hgcd₀.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (hq i)) hpgcd)
    obtain ⟨a, ha, b, hb, hab⟩ := shellSeed_exists_ne H hexit hanti hshell i
    have ha' : (q i : ℤ) ∣ a - r i := ha
    have hb' : (q i : ℤ) ∣ b - r i := hb
    have hba : (q i : ℤ) ∣ b - a := by
      rw [show b - a = (b - r i) - (a - r i) by ring]
      exact dvd_sub hb' ha'
    have hout (u v : ℤ) (hvu : (q i : ℤ) ∣ v - u) (hua : ¬ (q i : ℤ) ∣ u - a) :
        x u = x v := by
      refine (hoff i v u (fun hu => hua ?_) hvu).symm
      have hu' : (q i : ℤ) ∣ u - r i := hu
      rw [show u - a = (u - r i) - (a - r i) by ring]
      exact dvd_sub hu' ha'
    obtain ⟨U, V, hUo, hU, hVo, hV, hno⟩ :=
      BinaryObstruction.exists_no_hit_open_sets hgcd hba hab hout
    obtain ⟨k, _, y, hy, hv⟩ := htr U V hUo hU hVo hV
    exact hno k y hy hv
  · intro hn
    exact toeplitz_powerTransitive x q hq (fun {_ _} h => periodChain_dvd p h) hper n (hcop n hn)
  · intro n hn U hU hUne
    exact toeplitz_hull_uniform_hitting x q hq (fun {_ _} h => periodChain_dvd p h)
      hper n (hcop n hn) U hU hUne

/-- A binary subshift realizes the given prime obstructions, with uniformly bounded gaps
in returns to any nonempty open set under every allowed power. -/
theorem exists_binary_shift_with_uniform_hitting (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ x : ℤ → Bool,
      (∀ n : ℕ, 0 < n → (PowerTransitive (toeplitzHullShift x) n ↔ ∀ p ∈ P, ¬ p ∣ n)) ∧
      ∀ n : ℕ, (∀ p ∈ P, ¬ p ∣ n) → UniformPowerHitting (toeplitzHullShift x) n := by
  classical
  by_cases hPn : P.Nonempty
  · obtain ⟨p, hp, hpP⟩ := exists_prime_sequence hPn hP
    let hp₂ : ∀ j, 2 ≤ p j := fun j => (hp j).two_le
    obtain ⟨htrans, hunif⟩ := multiplierSeed_power_properties p hp₂
    have hiff (n : ℕ) : (∀ j, n.Coprime (p j)) ↔ ∀ a ∈ P, ¬ a ∣ n := by
      constructor
      · intro hn a ha
        obtain ⟨j, rfl⟩ : a ∈ range p := hpP ▸ ha
        exact (hp j).coprime_iff_not_dvd.mp (hn j).symm
      · intro hn j
        exact ((hp j).coprime_iff_not_dvd.mpr (hn _ (hpP ▸ mem_range_self j))).symm
    exact ⟨multiplierSeed p hp₂, fun n _ => (htrans n).trans (hiff n),
      fun n hn => hunif n ((hiff n).mpr hn)⟩
  · have hempty : P = ∅ := not_nonempty_iff_eq_empty.mp hPn
    let x : ℤ → Bool := fun _ => false
    refine ⟨x, fun n _ => ⟨?_, ?_⟩, ?_⟩
    · intro _
      simp [hempty]
    · intro _
      exact toeplitz_powerTransitive x (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (fun {_ _} _ => dvd_rfl) (fun _ => ⟨0, fun _ => rfl⟩) n (fun _ => Nat.coprime_one_right n)
    · intro n _ U hU hUne
      exact toeplitz_hull_uniform_hitting x (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (fun {_ _} _ => dvd_rfl) (fun _ => ⟨0, fun _ => rfl⟩) n (fun _ => Nat.coprime_one_right n)
        U hU hUne

/-- Every set of excluded primes is realized by the transitive powers of a binary subshift. -/
theorem exists_binary_shift_excluded_primes (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ x : ℤ → Bool, ∀ n : ℕ, 0 < n →
      (PowerTransitive (toeplitzHullShift x) n ↔ ∀ p ∈ P, ¬ p ∣ n) := by
  obtain ⟨x, hx, _⟩ := exists_binary_shift_with_uniform_hitting P hP
  exact ⟨x, hx⟩

end MO512635

end

section

namespace SoficSplice

/-- Index map for inserting k copies of the d-step segment beginning at p
into a bi-infinite walk at time b. -/
def index (p b d : ℤ) (k : ℕ) (i : ℤ) : ℤ :=
  if i < b then i else if i < b + d * (k : ℤ) then p + (i - b) % d
  else i - d * (k : ℤ)

theorem index_before {p b d i : ℤ} {k : ℕ} (hi : i < b) : index p b d k i = i :=
  if_pos hi

theorem index_after {p b d i : ℤ} {k : ℕ} (hd : 0 ≤ d) (hi : b ≤ i) :
    index p b d k (i + d * (k : ℤ)) = i := by
  have hdelay : 0 ≤ d * (k : ℤ) := mul_nonneg hd (Int.natCast_nonneg k)
  have ha : ¬ i + d * (k : ℤ) < b := by omega
  have hb : ¬ i + d * (k : ℤ) < b + d * (k : ℤ) := by omega
  simp [index, ha, hb]

private theorem emod_succ (m d : ℤ) (hd : 0 < d) :
    (m + 1) % d = if m % d + 1 = d then 0 else m % d + 1 := by
  have h0 := Int.emod_nonneg m hd.ne'
  have h1 := Int.emod_lt_of_pos m hd
  rcases (show d = 1 ∨ 1 < d by omega) with rfl | hgt
  · simp
  · have hOne : 1 % d = 1 := Int.emod_eq_of_lt (by omega) hgt
    rw [Int.add_emod, hOne]
    split_ifs with h
    · rw [h, Int.emod_self]
    · exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Adjacent labels along the inserted path have their original edge endpoints,
allowing the two endpoint identifications at the boundary and loop seam. -/
theorem next_vertex {V : Type*} (v : ℤ → V) {p b d : ℤ} (k : ℕ)
    (hd : 0 < d) (hloop : v (p + d) = v p) (hbase : v b = v p) (i : ℤ) :
    v (index p b d k (i + 1)) = v (index p b d k i + 1) := by
  have hdelay : 0 ≤ d * (k : ℤ) := mul_nonneg hd.le (Int.natCast_nonneg k)
  by_cases hi : i < b
  · rw [index_before hi]
    by_cases hj : i + 1 < b
    · rw [index_before hj]
    · have heq : i + 1 = b := by omega
      rw [heq]
      by_cases hm : b < b + d * (k : ℤ)
      · simpa [index, hm, hbase]
      · have hzero : d * (k : ℤ) = 0 := by omega
        simp [index, hzero]
  · by_cases hiEnd : i < b + d * (k : ℤ)
    · have hnow : index p b d k i = p + (i - b) % d := by simp [index, hi, hiEnd]
      have hj : ¬ i + 1 < b := by omega
      have hmod : (i + 1 - b) % d = if (i - b) % d + 1 = d then 0 else (i - b) % d + 1 := by
        rw [show i + 1 - b = (i - b) + 1 by omega]
        exact emod_succ _ _ hd
      by_cases hjEnd : i + 1 < b + d * (k : ℤ)
      · have hnext : index p b d k (i + 1) = p + (i + 1 - b) % d := by simp [index, hj, hjEnd]
        rw [hnow, hnext, hmod]
        by_cases heq : (i - b) % d + 1 = d
        · simpa [heq, add_assoc] using hloop.symm
        · simp [heq, add_assoc]
      · have hcut : i + 1 = b + d * (k : ℤ) := by omega
        have hnext : index p b d k (i + 1) = b := by
          rw [index, if_neg hj, if_neg hjEnd, hcut]
          omega
        have hm0 : (i + 1 - b) % d = 0 := by
          rw [show i + 1 - b = d * (k : ℤ) by omega]
          exact Int.emod_eq_zero_of_dvd ⟨(k : ℤ), rfl⟩
        have hwrap : (i - b) % d + 1 = d := by
          by_contra hn
          rw [hmod, if_neg hn] at hm0
          have hnon := Int.emod_nonneg (i - b) hd.ne'
          omega
        rw [hnext, hnow, add_assoc, hwrap, hloop, hbase]
    · have hj : ¬ i + 1 < b := by omega
      have hjEnd : ¬ i + 1 < b + d * (k : ℤ) := by omega
      simp only [index, if_neg hi, if_neg hiEnd, if_neg hj, if_neg hjEnd]
      congr 1
      omega

theorem insert_labeled_walk {V α : Type*} {E : V → α → V → Prop} {x : ℤ → α} {v : ℤ → V}
    (hwalk : ∀ i : ℤ, E (v i) (x i) (v (i + 1))) {p b d : ℤ} (k : ℕ) (hd : 0 < d)
    (hloop : v (p + d) = v p) (hbase : v b = v p) :
    ∀ i : ℤ, E (v (index p b d k i)) (x (index p b d k i)) (v (index p b d k (i + 1))) := by
  intro i
  rw [next_vertex v k hd hloop hbase i]
  exact hwalk (index p b d k i)


end SoficSplice

end

section

open Function Set Filter
open scoped Topology

namespace SoficTopology

open OMA.S_mo_512635

variable {α : Type*} [TopologicalSpace α]

theorem shift_iterate_apply (n : ℕ) (x : ℤ → α) (i : ℤ) :
    (shift^[n] x) i = x (i + (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (shift^[n] x) (i + 1) = _
    rw [ih]
    congr 1
    omega

private theorem continuous_shift : Continuous (shift : (ℤ → α) → (ℤ → α)) :=
  continuous_pi fun i => continuous_apply (i + 1)

private def rightShift (x : ℤ → α) : ℤ → α := fun i => x (i - 1)

private theorem continuous_rightShift : Continuous (rightShift : (ℤ → α) → (ℤ → α)) :=
  continuous_pi fun i => continuous_apply (i - 1)

variable [Fintype α] [DiscreteTopology α]

def subshiftHomeo {X : Set (ℤ → α)} (hX : IsSubshift X) : X ≃ₜ X where
  toFun x := ⟨shift x, (hX.2 x).1 x.property⟩
  invFun x := ⟨rightShift x, (hX.2 _).2 (by
    rw [show shift (rightShift x.val) = x.val by
      funext i
      simp [shift, rightShift]]
    exact x.property)⟩
  left_inv x := by apply Subtype.ext; funext i; simp [shift, rightShift]
  right_inv x := by apply Subtype.ext; funext i; simp [shift, rightShift]
  continuous_toFun := (continuous_shift.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_rightShift.comp continuous_subtype_val).subtype_mk _

theorem subshiftHomeo_iterate_val {X : Set (ℤ → α)} (hX : IsSubshift X) (n : ℕ) (x : X) :
    (((subshiftHomeo hX : X → X)^[n]) x).val = shift^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    change shift (((subshiftHomeo hX : X → X)^[n]) x).val = _
    rw [ih]

theorem shift_iterate_preserves {X : Set (ℤ → α)} (hX : IsSubshift X) (n : ℕ) {x : ℤ → α}
    (hx : x ∈ X) : shift^[n] x ∈ X := by
  rw [← subshiftHomeo_iterate_val hX n ⟨x,hx⟩]
  exact (((subshiftHomeo hX : X → X)^[n]) ⟨x,hx⟩).property

theorem transitivePower_iff {X : Set (ℤ → α)} (hX : IsSubshift X) {n : ℕ} (hn : 0 < n) :
    IsTransitivePower X n ↔ MO512635.PowerTransitive (subshiftHomeo hX) n := by
  constructor
  · intro hp U V hU hUne hV hVne
    obtain ⟨U',hU',rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨V',hV',rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨x,hx⟩ := hUne
    obtain ⟨y,hy⟩ := hVne
    obtain ⟨k,hk,z,hz,hz'⟩ := hp.2 U' V' hU' hV' ⟨x, x.property, hx⟩ ⟨y,y.property,hy⟩
    refine ⟨k,hk,⟨z,hz.1⟩,hz.2, ?_⟩
    change (((subshiftHomeo hX : X → X)^[n*k]) ⟨z,hz.1⟩).val ∈ V'
    rw [subshiftHomeo_iterate_val, Nat.mul_comm]
    exact hz'
  · intro hp
    refine ⟨hn, fun U V hU hV hUne hVne => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hUne
    obtain ⟨y,hy,hy'⟩ := hVne
    obtain ⟨k,hk,z,hz,hz'⟩ := hp (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V)
      (hU.preimage continuous_subtype_val) ⟨⟨x,hx⟩,hx'⟩
      (hV.preimage continuous_subtype_val) ⟨⟨y,hy⟩,hy'⟩
    refine ⟨k,hk,z.val,⟨z.property,hz⟩, ?_⟩
    simpa [subshiftHomeo_iterate_val, Nat.mul_comm] using hz'

theorem dense_shift_tail {X : Set (ℤ → α)} (hX : IsSubshift X) (hXne : X.Nonempty)
    (hOne : IsTransitivePower X 1) :
    ∃ x ∈ X, ∀ U : Set (ℤ → α), IsOpen U → (X ∩ U).Nonempty → ∀ N : ℕ,
      ∃ k ≥ N, shift^[k] x ∈ U := by
  obtain ⟨a,ha⟩ := hXne
  letI : Nonempty X := ⟨⟨a,ha⟩⟩
  letI : CompactSpace X := isCompact_iff_compactSpace.1 hX.1.isCompact
  obtain ⟨x,hx⟩ := MO512635.exists_dense_tail (subshiftHomeo hX)
    ((transitivePower_iff hX Nat.one_pos).1 hOne)
  refine ⟨x.val,x.property,fun U hU hne N => ?_⟩
  obtain ⟨y,hy,hy'⟩ := hne
  obtain ⟨k,hk,hk'⟩ := hx (Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val) ⟨⟨y,hy⟩,hy'⟩ N
  exact ⟨k,hk,by simpa only [mem_preimage, subshiftHomeo_iterate_val] using hk'⟩
def coordinatePattern (I : Finset ℤ) (a : ℤ → α) : Set (ℤ → α) :=
  {x | ∀ i ∈ I, x i = a i}

theorem coordinatePattern_isOpen (I : Finset ℤ) (a : ℤ → α) : IsOpen (coordinatePattern I a) := by
  change IsOpen ((I : Set ℤ).pi (fun i => {a i}))
  exact isOpen_set_pi I.finite_toSet (fun _ _ => isOpen_discrete _)

theorem exists_coordinatePattern_subset {U : Set (ℤ → α)} (hU : IsOpen U) {a : ℤ → α}
    (ha : a ∈ U) : ∃ I : Finset ℤ, coordinatePattern I a ⊆ U := by
  have h := hU.mem_nhds ha
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I,T,hT,hTU⟩ := h
  refine ⟨I, fun x hx => hTU ?_⟩
  intro i hi
  rw [show x i = a i from hx i hi]
  exact mem_of_mem_nhds (hT i)

end SoficTopology

end

section

open Function Set Filter
open scoped Topology

namespace SoficNecessary

open OMA.S_mo_512635 SoficTopology

private theorem recurrent_vertex {V : Type} [Fintype V] (v : ℤ → V) :
    ∃ w : V, ∀ N : ℕ, ∃ k ≥ N, v (k : ℤ) = w := by
  have h : ∃ᶠ n : ℕ in atTop, ∃ w : V, v (n : ℤ) = w :=
    Frequently.of_forall fun n => ⟨v (n : ℤ), rfl⟩
  obtain ⟨w,hw⟩ := frequently_exists.1 h
  exact ⟨w, frequently_atTop.1 hw⟩

private theorem abs_le_radius (I : Finset ℤ) {i : ℤ} (hi : i ∈ I) :
    -(I.sup Int.natAbs : ℕ) ≤ i ∧ i ≤ (I.sup Int.natAbs : ℕ) := by
  have h : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi
  have h' : (i.natAbs : ℤ) ≤ (I.sup Int.natAbs : ℕ) := by exact_mod_cast h
  have hAbs : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
  rw [hAbs] at h'
  exact abs_le.mp h'

/-- Insert enough copies of a fixed repeated segment of a lift of a dense orbit to
make any two prescribed finite cylinders communicate in a multiple of n. -/
theorem exists_coprime_transitive {α : Type} [Fintype α] [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (ℤ → α)} (hX : IsSubshift X)
    (hne : X.Nonempty) (hsofic : IsSoficSubshift X) (hOne : IsTransitivePower X 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → n.Coprime d → IsTransitivePower X n := by
  classical
  obtain ⟨V,hV,E,hE⟩ := hsofic
  letI : Fintype V := hV
  obtain ⟨x,hx,hdense⟩ := dense_shift_tail hX hne hOne
  obtain ⟨v,hv⟩ := (hE x).1 hx
  obtain ⟨w,hw⟩ := recurrent_vertex v
  obtain ⟨p,_,hp⟩ := hw 0
  obtain ⟨q,hq,hq'⟩ := hw (p + 1)
  let d := q - p
  have hd : 0 < d := by dsimp [d]; omega
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hpd : (p : ℤ) + (d : ℤ) = (q : ℤ) := by dsimp [d]; omega
  have hloop : v ((p : ℤ) + (d : ℤ)) = v (p : ℤ) := by rw [hpd,hq',hp]
  refine ⟨d,hd,fun n hn hc => ⟨hn,fun U W hU hW hUne hWne => ?_⟩⟩
  obtain ⟨a,haX,haU⟩ := hUne
  obtain ⟨c,hcX,hcW⟩ := hWne
  obtain ⟨I,hI⟩ := exists_coordinatePattern_subset hU haU
  obtain ⟨J,hJ⟩ := exists_coordinatePattern_subset hW hcW
  obtain ⟨s,_,hs⟩ := hdense _ (coordinatePattern_isOpen I a) ⟨a,haX,fun _ _ => rfl⟩ 0
  obtain ⟨b,hbs,hb⟩ := hw (s + I.sup Int.natAbs + 1)
  obtain ⟨t,htb,ht⟩ := hdense _ (coordinatePattern_isOpen J c) ⟨c,hcX,fun _ _ => rfl⟩
    (b + J.sup Int.natAbs + 1)
  have hst : s < t := by omega
  obtain ⟨k,_,hk⟩ := MO512635.exists_large_nat_mul_modeq hn hc.symm ((s : ℤ) - (t : ℤ)) 0
  have hdivZ : (n : ℤ) ∣ ((t - s + d*k : ℕ) : ℤ) := by
    have hEq : (((t - s + d*k : ℕ) : ℤ)) =
        (d : ℤ) * (k : ℤ) - ((s : ℤ) - (t : ℤ)) := by
      push_cast [Nat.cast_sub hst.le]
      ring
    rw [hEq]
    exact hk.symm.dvd
  have hdiv : n ∣ t - s + d*k := by exact_mod_cast hdivZ
  obtain ⟨m,hm⟩ := hdiv
  have hmpos : 0 < m := by
    by_contra! hm0
    have hmzero : m = 0 := by omega
    rw [hmzero, mul_zero] at hm
    omega
  let x' : ℤ → α := fun i => x (SoficSplice.index p b d k i)
  have hx' : x' ∈ X := (hE x').2
    ⟨fun i => v (SoficSplice.index p b d k i),
      SoficSplice.insert_labeled_walk hv k hdZ hloop (hb.trans hp.symm)⟩
  let z := shift^[s] x'
  have hzU : z ∈ coordinatePattern I a := by
    intro i hi
    have hbound := (abs_le_radius I hi).2
    change (shift^[s] x') i = a i
    rw [shift_iterate_apply]
    change x (SoficSplice.index p b d k (i + (s : ℤ))) = a i
    rw [SoficSplice.index_before (show i + (s : ℤ) < (b : ℤ) by omega)]
    simpa only [shift_iterate_apply] using hs i hi
  have hzW : shift^[m*n] z ∈ coordinatePattern J c := by
    intro i hi
    have hbound := (abs_le_radius J hi).1
    change (shift^[m*n] (shift^[s] x')) i = c i
    rw [shift_iterate_apply, shift_iterate_apply]
    change x (SoficSplice.index p b d k (i + ((m*n : ℕ) : ℤ) + (s : ℤ))) = c i
    have hindex : i + ((m*n : ℕ) : ℤ) + (s : ℤ) = i + (t : ℤ) + (d : ℤ) * (k : ℤ) := by
      rw [Nat.mul_comm m n, ← hm]
      push_cast [Nat.cast_sub hst.le]
      ring
    rw [hindex, SoficSplice.index_after hdZ.le (show (b : ℤ) ≤ i + (t : ℤ) by omega)]
    simpa only [shift_iterate_apply] using ht i hi
  exact ⟨m,hmpos,z,⟨shift_iterate_preserves hX s hx',hI hzU⟩,hJ hzW⟩


end SoficNecessary

end

section

open Function Set

namespace SoficExamples

open OMA.S_mo_512635 SoficTopology

section Diagonal

variable {α : Type} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]

/-- The finite graph with one loop labeled a at each vertex a. -/
def constantShift : Set (ℤ → α) := {x | ∀ i, x i = x 0}

theorem constantShift_subshift : IsSubshift (constantShift (α := α)) := by
  constructor
  · have heq : constantShift (α := α) = ⋂ i : ℤ, {x : ℤ → α | x i = x 0} := by
      ext x
      simp [constantShift]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i) (continuous_apply 0)
  · intro x
    constructor
    · intro hx i
      exact (hx (i + 1)).trans (hx 1).symm
    · intro hx i
      change x i = x 0
      have hi : x i = x 1 := by simpa [shift, sub_add_cancel] using hx (i - 1)
      have hz : x 0 = x 1 := by simpa [shift] using hx (-1)
      exact hi.trans hz.symm

theorem constantShift_sofic : IsSoficSubshift (constantShift (α := α)) := by
  refine ⟨α,inferInstance,fun u a v => a = u ∧ v = u,fun x => ⟨?_,?_⟩⟩
  · exact fun hx => ⟨fun _ => x 0, fun i => ⟨hx i,rfl⟩⟩
  · rintro ⟨v,hv⟩
    have hv0 (i : ℤ) : v i = v 0 := by
      refine Int.inductionOn' i 0 rfl (fun j _ ih => (hv j).2.trans ih) ?_
      intro j _ ih
      have h := (hv (j - 1)).2
      simp only [sub_add_cancel] at h
      exact h.symm.trans ih
    intro i
    exact (hv i).1.trans ((hv0 i).trans (hv 0).1.symm)

theorem bool_constantShift_empty :
    letI : TopologicalSpace Bool := ⊥
    letI : DiscreteTopology Bool := ⟨rfl⟩
    transitivePowers (constantShift (α := Bool)) = ∅ := by
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  let a : ℤ → Bool := fun _ => false
  let b : ℤ → Bool := fun _ => true
  let U := coordinatePattern {0} a
  let W := coordinatePattern {0} b
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨k,_,x,hx,hW⟩ := hn.2 U W (coordinatePattern_isOpen _ _) (coordinatePattern_isOpen _ _)
    ⟨a,fun _ => rfl,fun _ _ => rfl⟩ ⟨b,fun _ => rfl,fun _ _ => rfl⟩
  have h0 : x 0 = false := hx.2 0 (by simp)
  have h1 : (shift^[k*n] x) 0 = true := hW 0 (by simp)
  rw [shift_iterate_apply, hx.1 _, h0] at h1
  contradiction

end Diagonal

section Cycle

variable (d : ℕ)

/-- The configurations of the cycle 0,1,…,d−1, indexed by their value at zero. -/
def cycleShift : Set (ℤ → ZMod d) := {x | ∀ i, x (i + 1) = x i + 1}

def cyclePoint (a : ZMod d) : ℤ → ZMod d := fun i => a + (i : ZMod d)

theorem cyclePoint_mem (a : ZMod d) : cyclePoint d a ∈ cycleShift d := by
  intro i
  simp [cyclePoint, add_assoc]

theorem eq_cyclePoint {x : ℤ → ZMod d} (hx : x ∈ cycleShift d) : x = cyclePoint d (x 0) := by
  funext i
  refine Int.inductionOn' i 0 (by simp [cyclePoint]) ?_ ?_
  · intro j _ ih
    rw [hx j, ih]
    simp [cyclePoint, add_assoc]
  · intro j _ ih
    have h := hx (j - 1)
    rw [sub_add_cancel, ih] at h
    apply add_right_cancel (b := (1 : ZMod d))
    rw [← h]
    simp [cyclePoint, Int.cast_sub, add_assoc]

variable [NeZero d] [TopologicalSpace (ZMod d)] [DiscreteTopology (ZMod d)]

theorem cycleShift_subshift : IsSubshift (cycleShift d) := by
  constructor
  · have heq : cycleShift d = ⋂ i : ℤ, {x : ℤ → ZMod d | x (i + 1) = x i + 1} := by
      ext x
      simp [cycleShift]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_eq (continuous_apply (i + 1)) ?_
    exact (continuous_of_discreteTopology : Continuous (fun a : ZMod d => a + 1)).comp
      (continuous_apply i)
  · intro x
    constructor
    · intro hx i
      exact hx (i + 1)
    · intro hx i
      have h := hx (i - 1)
      change x ((i - 1) + 1 + 1) = x ((i - 1) + 1) + 1 at h
      simpa using h

theorem cycleShift_sofic : IsSoficSubshift (cycleShift d) := by
  refine ⟨ZMod d,inferInstance,fun u a v => a = u ∧ v = u + 1,fun x => ⟨?_,?_⟩⟩
  · exact fun hx => ⟨x,fun i => ⟨rfl,hx i⟩⟩
  · rintro ⟨v,hv⟩ i
    rw [(hv (i + 1)).1, (hv i).1, (hv i).2]

theorem transitivePower_cycleShift {n : ℕ} (hd : 0 < d) :
    IsTransitivePower (cycleShift d) n ↔ 0 < n ∧ n.Coprime d := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    let U := coordinatePattern {0} (cyclePoint d 0)
    let W := coordinatePattern {0} (cyclePoint d 1)
    obtain ⟨k,_,x,hx,hy⟩ := h.2 U W (coordinatePattern_isOpen _ _) (coordinatePattern_isOpen _ _)
      ⟨cyclePoint d 0,cyclePoint_mem d 0,fun _ _ => rfl⟩
      ⟨cyclePoint d 1,cyclePoint_mem d 1,fun _ _ => rfl⟩
    have hx0 : x 0 = 0 := by simpa [cyclePoint] using hx.2 0 (by simp)
    have hy0 : (shift^[k*n] x) 0 = 1 := by simpa [cyclePoint] using hy 0 (by simp)
    have hkn : (((k*n : ℕ) : ℤ) : ZMod d) = ((1 : ℤ) : ZMod d) := by
      rw [shift_iterate_apply, zero_add] at hy0
      have hEval := congrFun (eq_cyclePoint d hx.1) ((k*n : ℕ) : ℤ)
      change x ((k*n : ℕ) : ℤ) = x 0 + (((k*n : ℕ) : ℤ) : ZMod d) at hEval
      rw [hx0, zero_add, hy0] at hEval
      simpa only [Int.cast_one] using hEval.symm
    have hInt := (ZMod.intCast_eq_intCast_iff _ _ d).mp hkn
    apply Nat.coprime_of_dvd
    intro p hp hpn hpd
    have h1 : (p : ℤ) ∣ (1 : ℤ) - ((k*n : ℕ) : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpd) hInt.dvd
    have h2 : (p : ℤ) ∣ ((k*n : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpn k)
    have h3 : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_add h1 h2
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h3)
  · rintro ⟨hn,hcop⟩
    refine ⟨hn,fun U W _ _ hU hW => ?_⟩
    obtain ⟨x,hx,hxU⟩ := hU
    obtain ⟨y,hy,hyW⟩ := hW
    let r := (y 0 - x 0).val
    obtain ⟨k,hk,hres⟩ := MO512635.exists_large_nat_mul_modeq hd hcop (r : ℤ) 1
    refine ⟨k,by omega,x,⟨hx,hxU⟩,?_⟩
    have hresZ := (ZMod.intCast_eq_intCast_iff _ _ d).mpr hres
    simp only [Int.cast_mul, Int.cast_natCast] at hresZ
    rw [show (r : ZMod d) = y 0 - x 0 from ZMod.natCast_zmod_val _] at hresZ
    suffices hxy : shift^[k*n] x = y by exact hxy ▸ hyW
    funext i
    rw [shift_iterate_apply]
    conv_lhs => rw [eq_cyclePoint d hx]
    conv_rhs => rw [eq_cyclePoint d hy]
    have hmul : (((k*n : ℕ) : ℤ) : ZMod d) = (k : ZMod d) * (n : ZMod d) := by
      rw [Int.cast_natCast, Nat.cast_mul]
    simp only [cyclePoint, Int.cast_add, hmul]
    rw [mul_comm (k : ZMod d) (n : ZMod d), hresZ]
    abel

end Cycle


end SoficExamples

end

section

open Function Set

namespace SoficClassification

open OMA.S_mo_512635 SoficTopology

section Necessary

variable {α : Type} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
variable {X : Set (ℤ → α)} (hX : IsSubshift X) (hne : X.Nonempty)

include hX in
private theorem powerOne_of_nonempty (hn : (transitivePowers X).Nonempty) :
    IsTransitivePower X 1 := by
  obtain ⟨n,hn⟩ := hn
  have hn' : IsTransitivePower X n := hn
  exact (transitivePower_iff hX Nat.one_pos).2
    (MO512635.powerTransitive_of_dvd hn'.1 (one_dvd n) ((transitivePower_iff hX hn'.1).1 hn'))

include hX hne

theorem transitivePower_iff_primes (hOne : IsTransitivePower X 1) {n : ℕ} (hn : 0 < n) :
    IsTransitivePower X n ↔ ∀ p : ℕ, p.Prime → p ∣ n → IsTransitivePower X p := by
  obtain ⟨x,hx⟩ := hne
  letI : Nonempty X := ⟨⟨x,hx⟩⟩
  letI : CompactSpace X := isCompact_iff_compactSpace.1 hX.1.isCompact
  refine (transitivePower_iff hX hn).trans
    ((MO512635.powerTransitive_iff_prime_divisors (subshiftHomeo hX)
      ((transitivePower_iff hX Nat.one_pos).1 hOne) hn).trans ?_)
  constructor
  · exact fun h p hp hpn => (transitivePower_iff hX hp.pos).2 (h p hp hpn)
  · exact fun h p hp hpn => (transitivePower_iff hX hp.pos).1 (h p hp hpn)

theorem general_necessary :
    transitivePowers X = ∅ ∨
      ((∀ n ∈ transitivePowers X, 0 < n) ∧ 1 ∈ transitivePowers X ∧
        ∀ a b : ℕ, 0 < a → 0 < b →
          (a * b ∈ transitivePowers X ↔ a ∈ transitivePowers X ∧ b ∈ transitivePowers X)) := by
  by_cases hnon : (transitivePowers X).Nonempty
  · have hOne := powerOne_of_nonempty hX hnon
    right
    refine ⟨fun n hn => hn.1,hOne,fun a b ha hb => ?_⟩
    change IsTransitivePower X (a*b) ↔ IsTransitivePower X a ∧ IsTransitivePower X b
    rw [transitivePower_iff_primes hX hne hOne (Nat.mul_pos ha hb),
      transitivePower_iff_primes hX hne hOne ha, transitivePower_iff_primes hX hne hOne hb]
    exact ⟨fun h => ⟨fun p hp hpa => h p hp (hp.dvd_mul.2 (Or.inl hpa)),
      fun p hp hpb => h p hp (hp.dvd_mul.2 (Or.inr hpb))⟩,
      fun h p hp hpd => (hp.dvd_mul.1 hpd).elim (h.1 p hp) (h.2 p hp)⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hnon)

theorem sofic_necessary (hsofic : IsSoficSubshift X) :
    transitivePowers X = ∅ ∨ ∃ m : ℕ, 0 < m ∧
      transitivePowers X = {n : ℕ | 0 < n ∧ n.Coprime m} := by
  classical
  by_cases hnon : (transitivePowers X).Nonempty
  · have hOne := powerOne_of_nonempty hX hnon
    obtain ⟨d,hd,hcop⟩ := SoficNecessary.exists_coprime_transitive hX hne hsofic hOne
    let P := d.primeFactors.filter fun p => ¬IsTransitivePower X p
    let m := P.prod id
    have hm : 0 < m := Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    have hdvd (p : ℕ) (hp : p.Prime) : p ∣ m ↔ ¬IsTransitivePower X p := by
      constructor
      · intro h
        obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).1 h
        have hq' := Finset.mem_filter.1 hq
        have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq'.1)).1 hpq
        exact hpq' ▸ hq'.2
      · intro h
        have hpd : p ∣ d := by
          by_contra hnd
          exact h (hcop p hp.pos (hp.coprime_iff_not_dvd.2 hnd))
        exact (hp.prime.dvd_finsetProd_iff id).2
          ⟨p,Finset.mem_filter.2 ⟨hp.mem_primeFactors hpd hd.ne',h⟩,dvd_rfl⟩
    right
    refine ⟨m,hm,?_⟩
    ext n
    change IsTransitivePower X n ↔ 0 < n ∧ n.Coprime m
    constructor
    · intro hn
      refine ⟨hn.1,Nat.coprime_of_dvd (fun p hp hpn => ?_)⟩
      exact fun hpm => (hdvd p hp).1 hpm ((transitivePower_iff_primes hX hne hOne hn.1).1 hn p hp hpn)
    · rintro ⟨hn,hc⟩
      apply (transitivePower_iff_primes hX hne hOne hn).2
      intro p hp hpn
      by_contra h
      exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p,hp,hpn,(hdvd p hp).2 h⟩) hc
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hnon)

end Necessary

private theorem arithmetic_prime_iff {S : Set ℕ} (hOne : 1 ∈ S)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → (a * b ∈ S ↔ a ∈ S ∧ b ∈ S))
    {n : ℕ} (hn : 0 < n) : n ∈ S ↔ ∀ p, p.Prime → p ∣ n → p ∈ S := by
  constructor
  · intro h p hp hpd
    obtain ⟨m,hm⟩ := hpd
    have hmpos : 0 < m := by
      by_contra! h0
      have hm0 : m = 0 := by omega
      simp [hm0] at hm
      omega
    exact ((hmul p m hp.pos hmpos).1 (hm ▸ h)).1
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      by_cases hn1 : n = 1
      · simpa [hn1] using hOne
      · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m,hm⟩ := hpd
        have hmpos : 0 < m := by
          by_contra! h0
          have hm0 : m = 0 := by omega
          simp [hm0] at hm
          omega
        have hm_lt : m < n := hm ▸ lt_mul_of_one_lt_left hmpos hp.one_lt
        have hpm : p ∣ n := hm ▸ dvd_mul_right p m
        have hmn : m ∣ n := hm ▸ dvd_mul_left m p
        rw [hm]
        exact (hmul p m hp.pos hmpos).2
          ⟨h p hp hpm,ih m hm_lt hmpos (fun q hq hqm => h q hq (hqm.trans hmn))⟩

theorem general_sufficient_nonempty {S : Set ℕ} (hpos : ∀ n ∈ S, 0 < n) (hOne : 1 ∈ S)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → (a*b ∈ S ↔ a ∈ S ∧ b ∈ S)) :
    ∃ (X : Set (ℤ → Bool)), X.Nonempty ∧ IsSubshift X ∧ transitivePowers X = S := by
  classical
  let P := {p : ℕ | p.Prime ∧ p ∉ S}
  obtain ⟨x,hx⟩ := MO512635.exists_binary_shift_excluded_primes P (fun _ hp => hp.1)
  let X := MO512635.toeplitzHull x
  have hX : IsSubshift X := by
    refine ⟨isClosed_closure, fun z => ⟨fun hz => MO512635.toeplitzTranslate_hull x 1 hz,?_⟩⟩
    intro hz
    have hz' := MO512635.toeplitzTranslate_hull x (-1) hz
    have heq : MO512635.toeplitzTranslate (-1) (shift z) = z := by
      funext i
      simp [MO512635.toeplitzTranslate, shift]
    exact heq ▸ hz'
  refine ⟨X,⟨MO512635.toeplitzTranslate 0 x,MO512635.toeplitzTranslate_mem_hull x 0⟩,hX,?_⟩
  have heq : (subshiftHomeo hX : X → X) = MO512635.toeplitzHullShift x := rfl
  ext n
  change IsTransitivePower X n ↔ n ∈ S
  by_cases hn : 0 < n
  · rw [transitivePower_iff hX hn,heq,hx n hn,arithmetic_prime_iff hOne hmul hn]
    constructor
    · intro h p hp hpn
      by_contra hnot
      exact h p ⟨hp,hnot⟩ hpn
    · exact fun h p hp hpn => hp.2 (h p hp.1 hpn)
  · exact ⟨fun h => (hn h.1).elim,fun h => (hn (hpos n h)).elim⟩


end SoficClassification

end




section

namespace MO512635Words

open MO512635 MO512635Holes

/-- An integer coordinate in the interval beginning at `t`. -/
def position {L : ℕ} (t : ℤ) (i : Fin L) : ℤ := t + (i.val : ℤ)

def Occurs (x : ℤ → Bool) {L : ℕ} (w : Fin L → Bool) : Prop :=
  ∃ t : ℤ, ∀ i : Fin L, x (position t i) = w i

theorem hole_window_index_eq {q : ℕ → ℕ} {r : ℕ → ℤ} {j L : ℕ}
    (hL : L ≤ q j) {t : ℤ} {i k : Fin L}
    (hi : position t i ∈ hole q r j) (hk : position t k ∈ hole q r j) : i = k := by
  have h := dvd_sub ((mem_hole q r j _).mp hi) ((mem_hole q r j _).mp hk)
  have hsub : (q j : ℤ) ∣ (i.val : ℤ) - (k.val : ℤ) := by
    rwa [show (position t i - r j) - (position t k - r j) =
      (i.val : ℤ) - (k.val : ℤ) by unfold position; ring] at h
  have hsmall : ((i.val : ℤ) - (k.val : ℤ)).natAbs < (q j : ℤ).natAbs := by
    have hi' := i.isLt
    have hk' := k.isLt
    omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hsub hsmall
  apply Fin.ext
  omega

private theorem position_sub_position {L : ℕ} (t u : ℤ) (i : Fin L) :
    position t i - position u i = t - u := by
  unfold position
  ring

theorem wordOccurs_shellSeed_iff {q : ℕ → ℕ} {r : ℕ → ℤ}
    (hchain : ∀ ⦃a b : ℕ⦄, a ≤ b → q a ∣ q b)
    (hanti : Antitone (hole q r)) (hshell : ∀ j, (hole q r j \ hole q r (j + 1)).Nonempty)
    (hexit : ∀ t : ℤ, ∃ j, t ∉ hole q r j) {j L : ℕ} (hq : 0 < q j) (hL : L ≤ q j)
    (w : Fin L → Bool) :
    Occurs (shellSeed (hole q r) hexit) w ↔
      ∃ s : Fin (q j), ∀ i : Fin L,
        position (s.val : ℤ) i ∉ hole q r j →
        shellSeed (hole q r) hexit (position (s.val : ℤ) i) = w i := by
  have hoff {u t : ℤ} (ht : t ∉ hole q r j) (hmod : (q j : ℤ) ∣ u - t) :=
    shellSeed_eq_of_outside (hole q r) hexit hchain
      (fun k _ _ h => hole_iff_of_dvd_sub q r k h) ht hmod
  constructor
  · rintro ⟨t, ht⟩
    have hq' : (0 : ℤ) < (q j : ℤ) := by exact_mod_cast hq
    have hm := Int.emod_nonneg t hq'.ne'
    let s : Fin (q j) := ⟨(t % (q j : ℤ)).toNat, by
      have := Int.emod_lt_of_pos t hq'
      omega⟩
    have hcast : (s.val : ℤ) = t % (q j : ℤ) := Int.toNat_of_nonneg hm
    have hcong : (q j : ℤ) ∣ t - (s.val : ℤ) := Int.dvd_self_sub_of_emod_eq hcast.symm
    refine ⟨s, fun i hi => ?_⟩
    have hmod : (q j : ℤ) ∣ position t i - position (s.val : ℤ) i := by
      rwa [position_sub_position]
    exact (hoff hi hmod).symm.trans (ht i)
  · rintro ⟨s, hs⟩
    by_cases h : ∃ i : Fin L, position (s.val : ℤ) i ∈ hole q r j
    · obtain ⟨i₀, hi₀⟩ := h
      obtain ⟨a, ha, b, hb, hab⟩ := shellSeed_exists_ne (hole q r) hexit hanti hshell j
      have hchoice : ∃ v ∈ hole q r j, shellSeed (hole q r) hexit v = w i₀ := by
        have hbool : shellSeed (hole q r) hexit a = w i₀ ∨
            shellSeed (hole q r) hexit b = w i₀ := by
          cases haBit : shellSeed (hole q r) hexit a <;>
            cases hbBit : shellSeed (hole q r) hexit b <;> cases w i₀ <;> simp_all
        exact hbool.elim (fun h => ⟨a, ha, h⟩) (fun h => ⟨b, hb, h⟩)
      obtain ⟨v, hv, hval⟩ := hchoice
      let t : ℤ := v - (i₀.val : ℤ)
      have hpos : position t i₀ = v := by dsimp [position, t]; ring
      have hcong : (q j : ℤ) ∣ t - (s.val : ℤ) := by
        have hd := dvd_sub ((mem_hole q r j _).mp hv) ((mem_hole q r j _).mp hi₀)
        rwa [show (v - r j) - (position (s.val : ℤ) i₀ - r j) = t - (s.val : ℤ) by
          dsimp [position, t]
          ring] at hd
      refine ⟨t, fun i => ?_⟩
      by_cases hi : position (s.val : ℤ) i ∈ hole q r j
      · have heq := hole_window_index_eq hL hi hi₀
        rwa [heq, hpos]
      · have hmod : (q j : ℤ) ∣ position t i - position (s.val : ℤ) i := by
          rwa [position_sub_position]
        exact (hoff hi hmod).trans (hs i hi)
    · exact ⟨(s.val : ℤ), fun i => hs i (fun hi => h ⟨i, hi⟩)⟩

/-- Compute the seed at positions known to have exited by the given stage. -/
def boundedSeed (q : ℕ → ℕ) (r : ℕ → ℤ) (t : ℤ) : ℕ → Bool
  | 0 => false
  | j + 1 =>
    if (q j : ℤ) ∣ t - r j then decide ((j + 1) % 2 = 1) else boundedSeed q r t j

theorem boundedSeed_eq_shellSeed {q : ℕ → ℕ} {r : ℕ → ℤ} (hanti : Antitone (hole q r))
    (hexit : ∀ t : ℤ, ∃ j, t ∉ hole q r j) (t : ℤ) (j : ℕ) (ht : t ∉ hole q r j) :
    boundedSeed q r t j = shellSeed (hole q r) hexit t := by
  classical
  induction j with
  | zero =>
    have hstage : exitStage (hole q r) hexit t = 0 := by
      unfold exitStage
      exact (Nat.find_eq_iff (hexit t)).mpr ⟨ht, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    simp [boundedSeed, shellSeed, hstage]
  | succ j ih =>
    by_cases hj : (q j : ℤ) ∣ t - r j
    · rw [boundedSeed, if_pos hj, shellSeed_of_shell (hole q r) hexit hanti hj ht]
    · rw [boundedSeed, if_neg hj]
      exact ih hj

/-- Check all starting residues, allowing either symbol at the single possible unfilled site. -/
def testWord (q : ℕ → ℕ) (r : ℕ → ℤ) (j : ℕ) {L : ℕ} (w : Fin L → Bool) : Bool :=
  decide (∃ s : Fin (q j), ∀ i : Fin L,
    (¬ (q j : ℤ) ∣ position (s.val : ℤ) i - r j) →
    boundedSeed q r (position (s.val : ℤ) i) j = w i)

theorem testWord_eq_true_iff {q : ℕ → ℕ} {r : ℕ → ℤ}
    (hchain : ∀ ⦃a b : ℕ⦄, a ≤ b → q a ∣ q b)
    (hanti : Antitone (hole q r)) (hshell : ∀ j, (hole q r j \ hole q r (j + 1)).Nonempty)
    (hexit : ∀ t : ℤ, ∃ j, t ∉ hole q r j) {j L : ℕ} (hq : 0 < q j) (hL : L ≤ q j)
    (w : Fin L → Bool) : testWord q r j w = true ↔ Occurs (shellSeed (hole q r) hexit) w := by
  rw [wordOccurs_shellSeed_iff hchain hanti hshell hexit hq hL]
  simp only [testWord, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun i hi => (boundedSeed_eq_shellSeed hanti hexit _ j hi).symm.trans (hs i hi)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun i hi => (boundedSeed_eq_shellSeed hanti hexit _ j hi).trans (hs i hi)⟩

/-- With multipliers at least two, stage `L` is sufficient for length `L`. -/
theorem length_le_periodChain (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (L : ℕ) :
    L ≤ periodChain p L := by
  have hq := periodChain_pos (p := p) (fun j => by have := hp j; omega)
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    have hlt := period_lt_next (periodChain p) p hq hp (fun _ => rfl) L
    omega

/-- Finite-word membership for the explicit hole construction from a sequence of multipliers. -/
def periodWordTest (p : ℕ → ℕ) {L : ℕ} (w : Fin L → Bool) : Bool :=
  testWord (periodChain p) (residue (periodChain p) integerAt) L w

theorem periodWordTest_eq_true_iff (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hexit : ∀ t : ℤ, ∃ j, t ∉ hole (periodChain p) (residue (periodChain p) integerAt) j)
    {L : ℕ} (w : Fin L → Bool) :
    periodWordTest p w = true ↔
      Occurs (shellSeed (hole (periodChain p) (residue (periodChain p) integerAt)) hexit) w := by
  have hq := periodChain_pos (p := p) (fun j => by have := hp j; omega)
  exact testWord_eq_true_iff (fun {_ _} h => periodChain_dvd p h)
    (hole_antitone (periodChain p) p integerAt (fun _ => rfl))
    (hole_diff_nonempty (periodChain p) p integerAt hq hp (fun _ => rfl))
    hexit (hq L) (length_le_periodChain p hp L) w

/-- A word occurs in a seed exactly when it appears at the origin somewhere in its hull. -/
theorem occurs_iff_hull_origin [TopologicalSpace Bool] [DiscreteTopology Bool]
    (x : ℤ → Bool) {L : ℕ} (w : Fin L → Bool) :
    Occurs x w ↔ ∃ y ∈ closure (Set.range (fun t : ℤ => fun k : ℤ => x (k + t))),
      ∀ i : Fin L, y (i.val : ℤ) = w i := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun k => x (k + t), subset_closure (Set.mem_range_self t), fun i => ?_⟩
    simpa only [position, add_comm (i.val : ℤ) t] using ht i
  · rintro ⟨y, hy, hyw⟩
    let U : Set (ℤ → Bool) := ⋂ i : Fin L, (fun z => z (i.val : ℤ)) ⁻¹' {w i}
    have hU : IsOpen U :=
      isOpen_iInter_of_finite fun _ => (isOpen_discrete _).preimage (continuous_apply _)
    have hyU : y ∈ U := by
      simpa only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] using hyw
    obtain ⟨_, htU, t, rfl⟩ := mem_closure_iff.mp hy U hU hyU
    refine ⟨t, fun i => ?_⟩
    have htpattern : ∀ i : Fin L, x ((i.val : ℤ) + t) = w i := by
      simpa only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] using htU
    simpa only [position, add_comm t (i.val : ℤ)] using htpattern i

end MO512635Words

end

section

namespace MO512635Words

open MO512635 MO512635Holes

private def sameResidue (m a b : ℕ) : Bool := a % m == b % m

private theorem sameResidue_true_iff (m a b : ℕ) :
    sameResidue m a b = true ↔ (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  rw [sameResidue, beq_iff_eq]
  exact eq_comm.trans Nat.modEq_iff_dvd

private def excludesInteger (m j b : ℕ) : Bool :=
  if j % 2 == 0 then sameResidue m (j / 2) b else sameResidue m (j / 2 + 1 + b) 0

private theorem excludesInteger_true_iff (m j b : ℕ) :
    excludesInteger m j b = true ↔ (m : ℤ) ∣ integerAt j - (b : ℤ) := by
  by_cases hj : j % 2 = 0
  · simp [excludesInteger, hj, integerAt, sameResidue_true_iff]
  · have hneg : integerAt j - (b : ℤ) = -((j / 2 + 1 + b : ℕ) : ℤ) := by
      simp [integerAt, hj]
      omega
    simp only [excludesInteger, beq_iff_eq, if_neg hj, hneg, sameResidue_true_iff,
      Int.dvd_neg, Nat.cast_zero, sub_zero]

private def residueNat (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if excludesInteger (q (j + 1)) j (residueNat q j) then
      residueNat q j + q j else residueNat q j

private theorem residueNat_cast (q : ℕ → ℕ) (j : ℕ) :
    (residueNat q j : ℤ) = residue q integerAt j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [residueNat, residue, ← ih, ← excludesInteger_true_iff]
    split <;> simp

private def boundedNat (q : ℕ → ℕ) (t : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => if sameResidue (q j) t (residueNat q j) then (j + 1) % 2 == 1
      else boundedNat q t j

private theorem boundedNat_eq (q : ℕ → ℕ) (t j : ℕ) :
    boundedNat q t j = boundedSeed q (residue q integerAt) (t : ℤ) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [boundedNat, boundedSeed, ← residueNat_cast, ← sameResidue_true_iff, ← ih]
    split
    · exact Bool.beq_eq_decide_eq _ _
    · rfl

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

private theorem allBelow_true_iff (f : ℕ → Bool) (n : ℕ) :
    allBelow f n = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h, hn⟩ k hk => (Nat.lt_succ_iff.mp hk).lt_or_eq.elim (h k)
      (fun hkn => hkn ▸ hn), fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩⟩

private def existsBelow (f : ℕ → Bool) (n : ℕ) : Bool := !allBelow (fun k => !f k) n

private theorem existsBelow_true_iff (f : ℕ → Bool) (n : ℕ) :
    existsBelow f n = true ↔ ∃ k < n, f k = true := by
  simp [existsBelow, ← Bool.not_eq_true, allBelow_true_iff]

section Computability

open Computable

variable {α : Type*} [Primcodable α]

private theorem computable_sameResidue {m a b : α → ℕ}
    (hm : Computable m) (ha : Computable a) (hb : Computable b) :
    Computable fun x => sameResidue (m x) (a x) (b x) :=
  Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp ha hm)
    (Primrec.nat_mod.to_comp.comp hb hm)

private theorem computable_excludesInteger {m j b : α → ℕ}
    (hm : Computable m) (hj : Computable j) (hb : Computable b) :
    Computable fun x => excludesInteger (m x) (j x) (b x) := by
  have hh := Primrec.nat_div.to_comp.comp hj (const 2)
  exact ((Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp hj (const 2)) (const 0)).cond
    (computable_sameResidue hm hh hb)
    (computable_sameResidue hm (Primrec.nat_add.to_comp.comp (succ.comp hh) hb) (const 0))).of_eq
      (fun x => by simp only [excludesInteger, Bool.cond_eq_ite])

private theorem computable_periodChain {p : ℕ → ℕ} (hp : Computable p) :
    Computable (periodChain p) :=
  (Computable.nat_rec Computable.id (const 1)
    (h := fun _ (x : ℕ × ℕ) => x.2 * p x.1)
    ((Primrec.nat_mul.to_comp.comp (snd.comp snd) (hp.comp (fst.comp snd))).to₂)).of_eq
    (fun n => by
      change Nat.rec 1 (fun j a => a * p j) n = periodChain p n
      induction n with
      | zero => rfl
      | succ n ih => rw [periodChain, ← ih])

private theorem computable_residueNat {q : ℕ → ℕ} (hq : Computable q) :
    Computable (residueNat q) := by
  have hj : Computable (fun x : ℕ × (ℕ × ℕ) => x.2.1) := fst.comp snd
  have hr : Computable (fun x : ℕ × (ℕ × ℕ) => x.2.2) := snd.comp snd
  have hstep := (computable_excludesInteger (hq.comp (succ.comp hj)) hj hr).cond
    (Primrec.nat_add.to_comp.comp hr (hq.comp hj)) hr
  exact (Computable.nat_rec Computable.id (const 0) hstep.to₂).of_eq
    (fun n => by
      change Nat.rec 0 (fun j a => bif excludesInteger (q (j + 1)) j a then a + q j else a) n =
        residueNat q n
      induction n with
      | zero => rfl
      | succ n ih => rw [residueNat, ← ih, ← Bool.cond_eq_ite])

private theorem computable_boundedNat {q : ℕ → ℕ} (hq : Computable q) :
    Computable₂ (boundedNat q) := by
  have ht : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.1.1) := fst.comp fst
  have hj : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.2.1) := fst.comp snd
  have hstep := (computable_sameResidue (hq.comp hj) ht ((computable_residueNat hq).comp hj)).cond
    (Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp (succ.comp hj) (const 2)) (const 1))
    (snd.comp snd)
  exact ((Computable.nat_rec snd (const false) hstep.to₂).of_eq
    (g := fun x : ℕ × ℕ => boundedNat q x.1 x.2) fun x => by
    rcases x with ⟨t, j⟩
    change Nat.rec false (fun k a => bif sameResidue (q k) t (residueNat q k)
      then (k + 1) % 2 == 1 else a) j = boundedNat q t j
    induction j with
    | zero => rfl
    | succ j ih => rw [boundedNat, ← ih, ← Bool.cond_eq_ite]).to₂

private theorem computable_allBelow {f : α → ℕ → Bool} (hf : Computable₂ f)
    {n : α → ℕ} (hn : Computable n) : Computable fun a => allBelow (f a) (n a) :=
  (Computable.nat_rec hn (const true)
    ((Primrec.and.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂)).of_eq
    (fun a => by induction n a <;> simp [allBelow, *])

private theorem computable_existsBelow {f : α → ℕ → Bool} (hf : Computable₂ f)
    {n : α → ℕ} (hn : Computable n) : Computable fun a => existsBelow (f a) (n a) :=
  Primrec.not.to_comp.comp (computable_allBelow (Primrec.not.to_comp.comp₂ hf) hn)

end Computability

private def listWordTest (p : ℕ → ℕ) (w : List Bool) : Bool :=
  let q := periodChain p
  let L := w.length
  existsBelow (fun s => allBelow (fun i =>
    sameResidue (q L) (s + i) (residueNat q L) || (boundedNat q (s + i) L == w.getD i false)) L)
    (q L)

private theorem computable_listWordTest {p : ℕ → ℕ} (hp : Computable p) :
    Computable (listWordTest p) := by
  let q := periodChain p
  have hq := computable_periodChain hp
  have hL : Computable (fun x : (List Bool × ℕ) × ℕ => x.1.1.length) :=
    Computable.list_length.comp (Computable.fst.comp Computable.fst)
  have ht : Computable (fun x : (List Bool × ℕ) × ℕ => x.1.2 + x.2) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hw : Computable (fun x : (List Bool × ℕ) × ℕ => x.1.1.getD x.2 false) :=
    (Primrec.list_getD false).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact computable_existsBelow
    ((computable_allBelow
      ((Primrec.or.to_comp.comp (computable_sameResidue (hq.comp hL) ht
        ((computable_residueNat hq).comp hL))
        (Primrec.beq.to_comp.comp ((computable_boundedNat hq).comp ht hL) hw)).to₂)
      (Computable.list_length.comp Computable.fst)).to₂)
    (hq.comp Computable.list_length)

private theorem listWordTest_eq_true_iff (p : ℕ → ℕ) (w : List Bool) :
    listWordTest p w = true ↔ periodWordTest p (fun i : Fin w.length => w[i]) = true := by
  simp only [listWordTest, existsBelow_true_iff, allBelow_true_iff, Bool.or_eq_true,
    sameResidue_true_iff, boundedNat_eq, residueNat_cast, beq_iff_eq, periodWordTest,
    testWord, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hw⟩
    refine ⟨⟨s, hs⟩, fun i hi => ?_⟩
    have h := hw i.val i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some] at h
    exact h.resolve_left (by simpa only [Nat.cast_add, position] using hi)
  · rintro ⟨s, hs⟩
    refine ⟨s.val, s.isLt, fun i hi => ?_⟩
    let k : Fin w.length := ⟨i, hi⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    by_cases h : (periodChain p w.length : ℤ) ∣
        ((s.val + i : ℕ) : ℤ) - (residue (periodChain p) integerAt w.length)
    · exact Or.inl h
    · have hmatch := hs k (by simpa only [Nat.cast_add, position, k] using h)
      exact Or.inr (by simpa only [Nat.cast_add, position, k, Fin.getElem_fin] using hmatch)

theorem computablePred_wordLanguage (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (hcomp : Computable p)
    (hexit : ∀ t : ℤ, ∃ j, t ∉ hole (periodChain p) (residue (periodChain p) integerAt) j) :
    ComputablePred (fun w : List Bool =>
      Occurs (shellSeed (hole (periodChain p) (residue (periodChain p) integerAt)) hexit)
        (fun i : Fin w.length => w[i])) := by
  apply ComputablePred.of_eq (p := fun w => listWordTest p w = true)
  · apply Computable.computablePred
    exact (computable_listWordTest hcomp).of_eq (by simp)
  · intro w
    exact (listWordTest_eq_true_iff p w).trans (periodWordTest_eq_true_iff p hp hexit _)

/-- The language specified at the origin of the shift orbit closure is computable. -/
theorem computablePred_hullWordLanguage [TopologicalSpace Bool] [DiscreteTopology Bool]
    (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (hcomp : Computable p)
    (hexit : ∀ t : ℤ, ∃ j, t ∉ hole (periodChain p) (residue (periodChain p) integerAt) j) :
    let x := shellSeed (hole (periodChain p) (residue (periodChain p) integerAt)) hexit
    ComputablePred (fun w : List Bool =>
      ∃ y ∈ closure (Set.range (fun t : ℤ => fun k : ℤ => x (k + t))),
        ∀ i : Fin w.length, y (i.val : ℤ) = w[i]) := by
  dsimp only
  exact (computablePred_wordLanguage p hp hcomp hexit).of_eq
    (fun _ => occurs_iff_hull_origin _ _)

end MO512635Words

end

section

namespace MO512635

/-- The finite words appearing in a configuration's shift hull. -/
def HullLanguage (x : ℤ → Bool) (w : List Bool) : Prop :=
  ∃ y ∈ toeplitzHull x, ∀ i : Fin w.length, y (i.val : ℤ) = w.get i

/-- The bounded search in the first `w.length` stages decides hull membership. -/
theorem multiplierSeed_hull_language (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (w : List Bool) :
    MO512635Words.periodWordTest p w.get = true ↔ HullLanguage (multiplierSeed p hp) w := by
  exact (MO512635Words.periodWordTest_eq_true_iff p hp (multiplierHoles_exit p hp) w.get).trans
    (MO512635Words.occurs_iff_hull_origin (multiplierSeed p hp) w.get)

end MO512635

end

section

namespace MO512635.Undecidable

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)
open Encodable Denumerable

/-- The Fermat numbers form a computable family of pairwise coprime test inputs. -/
theorem computable_fermatNumber : Computable Nat.fermatNumber := by
  have hPow : Primrec₂ (fun x y : ℕ ↦ x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hTwoPow : Primrec (fun n : ℕ ↦ 2 ^ n) := hPow.comp (Primrec.const 2) Primrec.id
  exact (Primrec.succ.comp (hTwoPow.comp hTwoPow)).to_comp

/-- A pair encodes a program index and a time bound. Emit its Fermat number
when evaluation terminates within that bound and the zeroth term otherwise. -/
def multiplier (j : ℕ) : ℕ :=
  let (i, t) := Nat.unpair j
  cond (evaln t (ofNat Code i) 0).isSome
    (Nat.fermatNumber (i + 1)) (Nat.fermatNumber 0)

theorem computable_multiplier : Computable multiplier := by
  have hIndex : Computable (fun j : ℕ ↦ (Nat.unpair j).1) :=
    Computable.fst.comp Computable.unpair
  have hTime : Computable (fun j : ℕ ↦ (Nat.unpair j).2) :=
    Computable.snd.comp Computable.unpair
  have hProgram := (Computable.ofNat Code).comp hIndex
  have hRun : Computable (fun j : ℕ ↦ evaln (Nat.unpair j).2
      (ofNat Code (Nat.unpair j).1) 0) :=
    Code.primrec_evaln.to_comp.comp ((hTime.pair hProgram).pair (Computable.const 0))
  exact (Primrec.option_isSome.to_comp.comp hRun).cond
    (computable_fermatNumber.comp (Computable.succ.comp hIndex)) (Computable.const _)

theorem two_le_multiplier (j : ℕ) : 2 ≤ multiplier j := by
  change 2 ≤ cond (evaln (Nat.unpair j).2 (ofNat Code (Nat.unpair j).1) 0).isSome
    (Nat.fermatNumber ((Nat.unpair j).1 + 1)) (Nat.fermatNumber 0)
  cases (evaln (Nat.unpair j).2 (ofNat Code (Nat.unpair j).1) 0).isSome <;>
    exact (Nat.two_lt_fermatNumber _).le

theorem nonhalt_iff_all_coprime (c : Code) :
    ¬(eval c 0).Dom ↔ ∀ j, (Nat.fermatNumber (encode c + 1)).Coprime (multiplier j) := by
  constructor
  · intro hNonhalt j
    change (Nat.fermatNumber (encode c + 1)).Coprime
      (cond (evaln (Nat.unpair j).2 (ofNat Code (Nat.unpair j).1) 0).isSome
        (Nat.fermatNumber ((Nat.unpair j).1 + 1)) (Nat.fermatNumber 0))
    cases hRun : (evaln (Nat.unpair j).2 (ofNat Code (Nat.unpair j).1) 0).isSome with
    | true =>
      simp only [Bool.cond_true]
      apply Nat.coprime_fermatNumber_fermatNumber
      intro hIndex
      have hCode : ofNat Code (Nat.unpair j).1 = c := by
        rw [Nat.succ.inj hIndex.symm, ofNat_encode]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hRun
      apply hNonhalt
      rw [Part.dom_iff_mem]
      exact ⟨v, hCode ▸ Code.evaln_sound hv⟩
    | false =>
      simp only [Bool.cond_false]
      exact Nat.coprime_fermatNumber_fermatNumber (Nat.succ_ne_zero _)
  · intro hAll hHalt
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hHalt
    obtain ⟨t, ht⟩ := Code.evaln_complete.mp hv
    have hRun : (evaln t c 0).isSome := Option.isSome_iff_exists.mpr ⟨v, ht⟩
    have h := hAll (Nat.pair (encode c) t)
    have hEq : multiplier (Nat.pair (encode c) t) = Nat.fermatNumber (encode c + 1) := by
      simp [multiplier, ofNat_encode, hRun]
    rw [hEq, Nat.Coprime, Nat.gcd_self] at h
    exact Nat.fermatNumber_ne_one _ h

theorem not_computable_coprime_multiplier :
    ¬ ComputablePred (fun n : ℕ ↦ ∀ j, n.Coprime (multiplier j)) := by
  intro h
  have hQuery : Computable (fun c : Code ↦ Nat.fermatNumber (encode c + 1)) :=
    computable_fermatNumber.comp (Computable.succ.comp (Computable.encode_iff.mpr Computable.id))
  obtain ⟨test, hTest, hTestEq⟩ := ComputablePred.computable_iff.mp h
  have hNonhalt : ComputablePred (fun c : Code ↦ ¬(eval c 0).Dom) := by
    refine ComputablePred.computable_iff.mpr ⟨fun c ↦ test (Nat.fermatNumber (encode c + 1)),
      hTest.comp hQuery, funext fun c ↦ ?_⟩
    exact propext ((nonhalt_iff_all_coprime c).trans (congrFun hTestEq _).to_iff)
  exact ComputablePred.halting_problem_not_re 0 hNonhalt.to_re

/-- A computable list of multipliers at least two can have an undecidable
simultaneous coprimality predicate. -/
theorem exists_computable_undecidable_coprime :
    ∃ p : ℕ → ℕ, Computable p ∧ (∀ j, 2 ≤ p j) ∧
      ¬ ComputablePred (fun n : ℕ ↦ ∀ j, n.Coprime (p j)) :=
  ⟨multiplier, computable_multiplier, two_le_multiplier, not_computable_coprime_multiplier⟩

end MO512635.Undecidable

end

section

namespace MO512635

theorem multiplierSeed_undecidable_positive_powers (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hbad : ¬ ComputablePred (fun n : ℕ => ∀ j, n.Coprime (p j))) :
    ¬ ComputablePred (fun n : ℕ => 0 < n ∧ PowerTransitive (toeplitzHullShift (multiplierSeed p hp)) n) := by
  have htrans := (multiplierSeed_power_properties p hp).1
  intro hcomp
  apply hbad (hcomp.of_eq fun n => ?_)
  constructor
  · exact fun h => (htrans n).mp h.2
  · intro hn
    have hpos : 0 < n := by
      by_contra! h
      have hzero := Nat.eq_zero_of_le_zero h
      have hc := hn 0
      simp only [hzero, Nat.Coprime, Nat.gcd_zero_left] at hc
      have hp₀ := hp 0
      omega
    exact ⟨hpos, (htrans n).mpr hn⟩

/-- There is a transitive binary subshift with a decidable finite-word language
and an undecidable set of transitive positive powers. -/
theorem exists_decidable_language_undecidable_transitive_powers :
    ∃ x : ℤ → Bool, PowerTransitive (toeplitzHullShift x) 1 ∧
      ComputablePred (HullLanguage x) ∧
      ¬ ComputablePred (fun n : ℕ => 0 < n ∧ PowerTransitive (toeplitzHullShift x) n) := by
  obtain ⟨p, hpc, hp, hbad⟩ := Undecidable.exists_computable_undecidable_coprime
  let x := multiplierSeed p hp
  have hlang : ComputablePred (HullLanguage x) :=
    MO512635Words.computablePred_hullWordLanguage p hp hpc (multiplierHoles_exit p hp)
  have htrans := (multiplierSeed_power_properties p hp).1
  exact ⟨x, (htrans 1).mpr (fun j => Nat.coprime_one_left (p j)), hlang,
    multiplierSeed_undecidable_positive_powers p hp hbad⟩

end MO512635

end

section

open Function Set
open OMA.S_mo_512635 SoficTopology

/-- The original question also asks about computability. Even a binary subshift
with decidable finite-word language can have an undecidable set of transitive powers. -/
theorem OMA.exists_decidable_language_undecidable_transitive_powers :
    ∃ X : Set (ℤ → Bool), X.Nonempty ∧ IsSubshift X ∧ IsTransitivePower X 1 ∧
      ComputablePred (FiniteWordLanguage X) ∧
      ¬ ComputablePred (fun n : ℕ => n ∈ transitivePowers X) := by
  obtain ⟨x,hOne,hlang,hbad⟩ := MO512635.exists_decidable_language_undecidable_transitive_powers
  let X := MO512635.toeplitzHull x
  have hX : IsSubshift X := by
    refine ⟨isClosed_closure, fun z => ⟨fun hz => MO512635.toeplitzTranslate_hull x 1 hz,?_⟩⟩
    intro hz
    have hz' := MO512635.toeplitzTranslate_hull x (-1) hz
    have heq : MO512635.toeplitzTranslate (-1) (shift z) = z := by
      funext i
      simp [MO512635.toeplitzTranslate, shift]
    exact heq ▸ hz'
  have heq : (subshiftHomeo hX : X → X) = MO512635.toeplitzHullShift x := rfl
  refine ⟨X,⟨MO512635.toeplitzTranslate 0 x,MO512635.toeplitzTranslate_mem_hull x 0⟩,hX,
    (transitivePower_iff hX Nat.one_pos).2 (heq ▸ hOne),hlang,?_⟩
  intro hc
  apply hbad (hc.of_eq fun n => ?_)
  change IsTransitivePower X n ↔ 0 < n ∧ MO512635.PowerTransitive (MO512635.toeplitzHullShift x) n
  refine ⟨fun h => ⟨h.1, heq ▸ (transitivePower_iff hX h.1).1 h⟩, ?_⟩
  exact fun ⟨hn,h⟩ => (transitivePower_iff hX hn).2 (heq ▸ h)

end

section

open Set
open OMA.S_mo_512635 SoficClassification SoficExamples

theorem OMA.solution : type_of% @OMA.S_mo_512635.main := by
  constructor
  · intro S
    constructor
    · rintro ⟨α,hfin,htop,hdisc,X,hne,hX,rfl⟩
      exact general_necessary hX hne
    · rintro (rfl | ⟨hpos,hOne,hmul⟩)
      · letI : TopologicalSpace Bool := ⊥
        letI : DiscreteTopology Bool := ⟨rfl⟩
        exact ⟨Bool,inferInstance,inferInstance,inferInstance,constantShift,
          ⟨fun _ => false,fun _ => rfl⟩,constantShift_subshift,bool_constantShift_empty⟩
      · obtain ⟨X,hne,hX,hS⟩ := general_sufficient_nonempty hpos hOne hmul
        exact ⟨Bool,inferInstance,inferInstance,inferInstance,X,hne,hX,hS⟩
  · constructor
    · intro S
      constructor
      · rintro ⟨α,hfin,htop,hdisc,X,hne,hX,hsofic,rfl⟩
        exact sofic_necessary hX hne hsofic
      · rintro (rfl | ⟨d,hd,rfl⟩)
        · letI : TopologicalSpace Bool := ⊥
          letI : DiscreteTopology Bool := ⟨rfl⟩
          exact ⟨Bool,inferInstance,inferInstance,inferInstance,constantShift,
            ⟨fun _ => false,fun _ => rfl⟩,constantShift_subshift,constantShift_sofic,
            bool_constantShift_empty⟩
        · letI : NeZero d := ⟨hd.ne'⟩
          letI : TopologicalSpace (ZMod d) := ⊥
          letI : DiscreteTopology (ZMod d) := ⟨rfl⟩
          refine ⟨ZMod d,inferInstance,inferInstance,inferInstance,cycleShift d,
            ⟨cyclePoint d 0,cyclePoint_mem d 0⟩,cycleShift_subshift d,cycleShift_sofic d,?_⟩
          ext n
          exact transitivePower_cycleShift d hd
    · exact OMA.exists_decidable_language_undecidable_transitive_powers

end
