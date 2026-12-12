import OMAStatements.S_arxiv_2412_13310
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A cone that cannot project a loop's 2-endomorphism in the prescribed form

Take x, a loop f on x and α from f to itself. Add c, p from c to x and
s from p to pf. The composite q of s with s whiskered by f goes from p
to (pf)f. Use as the last cone generator a 3-cell from q to q followed
by α whiskered by pf. KE checks sets of free variables and linearity in
α. In particular it permits using s twice.

Count occurrences of f in a 1-cell. This never decreases across a 2-cell
and bounds all 1-cell contributions in its construction (`dom`). A 3-cell
whose 1-boundaries both cost at most one cannot change the occurrence
of α in its two 2-faces (`invariant`). Indeed the only 3-generator that
could change it has cost two on its last 1-boundary. The proof handles
all arities and substitutions of the weak theory.

A proposed projection for α would have to change just that occurrence
while having cost at most one. Only the support conditions for projections
of x and f are needed. The final support condition for α can be dropped.
-/

namespace OMA.S_arxiv_2412_13310

/-- Weight carried by free variables in a term. For a type, take
the maximum across its iterated faces instead. -/
def weight (v : Name → ℕ) : E → ℕ
| .ob => 0
| .var x => v x
| .arr A s t => max (weight v A) (max (weight v s) (weight v t))
| .app _ G _ f => ∑ x ∈ names G, weight v (f x)

end OMA.S_arxiv_2412_13310

open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma names_mem : x ∈ names G ↔ ∃ B, (x,B) ∈ G := by
  simp [names]

lemma names_cons : names ((x,A)::G) = insert x (names G) := by
  simp [names]

lemma ext_dim {G : Ctx} (hx : x ∈ names G) : x.2 ≤ arityDim G :=
  Finset.le_sup (f := Prod.snd) hx

def Labelled (G : Ctx) : Prop := ∀ x A, (x,A) ∈ G → x.2 = dim A

lemma labelled_ps (h : PS G x A) : Labelled G := by
  induction h with
  | first h =>
    intro y B he
    simp only [List.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  | ext _ _ _ hy hf ih =>
    intro z B he
    simp only [List.mem_cons, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h
    · exact hf
    · exact hy
    · exact ih _ _ h
  | drop _ ih => exact ih

lemma ps_closed (h : PS G x A) :
    (x,A) ∈ G ∧ ∀ g s t B, (g,E.arr B (.var s) (.var t)) ∈ G → (t,B) ∈ G := by
  induction h with
  | first => exact ⟨by simp, by simp⟩
  | ext h hy hf dy df ih =>
    obtain ⟨hmem, hcl⟩ := ih
    refine ⟨by simp, ?_⟩
    intro g s t B hg
    simp only [List.mem_cons, Prod.mk.injEq] at hg
    rcases hg with ⟨_,he⟩ | ⟨_,he⟩ | hg
    · cases he
      simp
    · cases he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcl _ _ _ _ hmem))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcl _ _ _ _ hg))
  | drop _ ih => exact ⟨ih.2 _ _ _ _ ih.1, ih.2⟩

lemma ps_tip (h : PS G x A) : (x,A) ∈ G := (ps_closed h).1

lemma left_dim (h : PS G x A) (k : ℕ) (hk : k ≤ arityDim G) :
    ∃ y ∈ names (upper false k G), y.2 = k := by
  induction h with
  | @first x hx =>
    simp [arityDim,names,hx] at hk
    exact ⟨x, by simp [upper,names], by omega⟩
  | @ext G x A y f h hy hf dy df ih =>
    by_cases lt : dim A < k
    · rw [upper, if_pos lt, names_cons, names_cons]
      by_cases he : f.2 = k
      · exact ⟨f, by simp, he⟩
      · have hk' : k ≤ arityDim G := by
          simp only [arityDim,names_cons,Finset.sup_insert] at hk ⊢
          omega
        obtain ⟨z,hz,dz⟩ := ih hk'
        exact ⟨z, by simp [hz], dz⟩
    · simp only [upper, if_neg lt, Bool.false_and, Bool.false_eq_true, ite_false]
      have hle := ext_dim (names_mem.mpr ⟨_, ps_tip h⟩)
      rw [labelled_ps h _ _ (ps_tip h)] at hle
      exact ih (by omega)
  | drop _ ih => exact ih hk

lemma active_bound {k : ℕ} (op : Bool) (hp : PS H x .ob) (h : ∀ y ∈ active op false H, y.2 ≤ k) :
    arityDim H ≤ k+1 := by
  cases op with
  | false => exact (Finset.sup_le (s := names H) (f := Prod.snd) h).trans (Nat.le_succ _)
  | true =>
    obtain ⟨y,hy,dy⟩ := left_dim hp (arityDim H-1) (by omega)
    have := h y hy
    omega

inductive Form : E → Prop
| ob : Form .ob
| arr {U l r : E} : Form U → Form (.arr U l r)

lemma Form.dim_subst (a : OMA.S_arxiv_2412_13310.Name → E) (h : Form A) :
    dim (subst a A) = dim A := by
  induction h with
  | ob => rfl
  | arr _ ih => simp only [subst,dim,ih]

lemma ps_form (h : PS G x A) : Form A ∧ ∀ y B, (y,B) ∈ G → Form B := by
  induction h with
  | first => exact ⟨.ob, by simp [Form.ob]⟩
  | ext _ _ _ _ _ ih =>
    refine ⟨.arr ih.1, ?_⟩
    intro y B hy
    simp only [List.mem_cons, Prod.mk.injEq] at hy
    rcases hy with ⟨_,rfl⟩ | ⟨_,rfl⟩ | h
    · exact .arr ih.1
    · exact ih.1
    · exact ih.2 _ _ h
  | drop _ ih =>
    refine ⟨?_, ih.2⟩
    cases ih.1 with
    | arr h => exact h

lemma up_sub (G : Ctx) (b : Bool) (n : ℕ) : names (upper b n G) ⊆ names G := by
  induction G using upper.induct b n with
  | case1 f B y A G h ih =>
    rw [upper,if_pos h,names_cons,names_cons,names_cons,names_cons]
    exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ ih)
  | case2 f B y A G h he ih =>
    rw [upper,if_neg h,if_pos he,names_cons,names_cons,names_cons]
    apply Finset.Subset.trans _ (Finset.subset_insert _ _)
    apply Finset.insert_subset_insert
    intro z hz
    obtain ⟨D,hd⟩ := names_mem.mp hz
    exact ih (names_mem.mpr ⟨D,List.mem_of_mem_tail hd⟩)
  | case3 f B y A G h he ih =>
    rw [upper,if_neg h,if_neg he,names_cons,names_cons]
    exact ih.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  | case4 => simp [upper,names]

lemma active_subset (op b : Bool) (G : Ctx) : active op b G ⊆ names G := by
  cases op with
  | false => exact Finset.Subset.refl _
  | true => exact up_sub G b _

end CatProof

open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

abbrev V := OMA.S_arxiv_2412_13310.Name

lemma fv_sub (a : V → E) (t : E) (z : V) :
    z ∈ fv (subst a t) ↔ ∃ y ∈ fv t, z ∈ fv (a y) := by
  induction t using subst.induct with
  | case1 | case2 => simp [subst,fv]
  | case3 A s t ha hs ht =>
    simp only [subst,fv,Finset.mem_union,ha,hs,ht]
    constructor
    · rintro ((⟨y,hy,h⟩ | ⟨y,hy,h⟩) | ⟨y,hy,h⟩)
      · exact ⟨y,.inl (.inl hy),h⟩
      · exact ⟨y,.inl (.inr hy),h⟩
      · exact ⟨y,.inr hy,h⟩
    · rintro ⟨y,((hy|hy)|hy),h⟩
      · exact .inl (.inl ⟨_,hy,h⟩)
      · exact .inl (.inr ⟨_,hy,h⟩)
      · exact .inr ⟨_,hy,h⟩
  | case4 op G U f ih =>
    simp only [subst,fv,Finset.mem_biUnion,ih]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      exact ⟨y,⟨x,hx,hy⟩,h⟩
    · rintro ⟨y,⟨x,hx,hy⟩,h⟩
      exact ⟨x,hx,y,hy,h⟩

lemma wt_sub (w : V → ℕ) (a : V → E) (t : E) :
    weight w (subst a t) = weight (fun x => weight w (a x)) t := by
  induction t using subst.induct with
  | case1 | case2 => simp [subst,weight]
  | case3 A s t ha hs ht => simp only [subst,weight,ha,hs,ht]
  | case4 op G U f ih => simp only [subst,weight,ih]

lemma sub_form (a : V → E) (h : Form A) : Form (subst a A) := by
  induction h with
  | ob => exact .ob
  | arr _ ih => exact .arr ih

def Clean (G : Ctx) : Prop :=
  ∀ x A, (x,A) ∈ G → x.2 = dim A ∧ Form A ∧ ∀ y ∈ fv A, y.2 < dim A

lemma ps_clean (h : PS G x A) : Clean G := by
  induction h with
  | first hx =>
    intro x A ha
    simp only [List.mem_singleton,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact ⟨hx,.ob,by simp [fv]⟩
  | @ext G x A y f h hy hf dy df ih =>
    obtain ⟨dx,form,hh⟩ := ih x A (ps_tip h)
    intro z B hz
    simp only [List.mem_cons,Prod.mk.injEq] at hz
    rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hz
    · refine ⟨df,.arr form,?_⟩
      intro w hw
      simp only [fv, Finset.mem_union, Finset.mem_singleton] at hw
      rw [dim]
      rcases hw with (hw|rfl)|rfl
      · exact Nat.lt_succ_of_lt (hh _ hw)
      · omega
      · omega
    · exact ⟨dy,form,hh⟩
    · exact ih _ _ hz
  | drop _ ih => exact ih

theorem valid (ht : Term G t A) (hG : Clean G) :
    Form A ∧ (∀ y ∈ fv A, y.2 < dim A) ∧ (∀ y ∈ fv t, y.2 ≤ dim A) := by
  induction ht with
  | var h =>
    obtain ⟨he,hf,hs⟩ := hG _ _ h
    exact ⟨hf,hs,by simpa [fv] using le_of_eq he⟩
  | @app G H x op A s t a hp hs ht ho hl hr ha _ ihs iht iha =>
    obtain ⟨form,low,hds⟩ := ihs (ps_clean hp)
    have hdt := (iht (ps_clean hp)).2.2
    have bound : arityDim H ≤ dim A + 1 := by
      apply active_bound op hp
      rw [← hl]
      intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · exact (low z hz).le
      · exact hds z hz
    have sub (z) (hz : z ∈ names H) (u) (hu : u ∈ fv (a z)) : u.2 ≤ z.2 := by
      obtain ⟨D,hd⟩ := names_mem.mp hz
      have e := (iha z D hd hG).2.2 u hu
      rw [(labelled_ps hp) _ _ hd]
      rw [← ((ps_form hp).2 z D hd).dim_subst a]
      exact e
    refine ⟨sub_form a (.arr form),?_,?_⟩
    · intro u hu
      obtain ⟨z,hz,he⟩ := (fv_sub _ _ _).mp hu
      rw [Form.dim_subst a (.arr form), dim]
      apply Nat.lt_succ_of_le
      simp only [fv,Finset.mem_union] at hz
      rcases hz with hz|hz
      · apply le_trans (sub z (active_subset op false H (hl ▸ Finset.mem_union.mpr hz)) u he)
        exact hz.elim (fun h => (low _ h).le) (hds z)
      · apply le_trans (sub z (active_subset op true H (hr ▸ Finset.mem_union.mpr (.inr hz))) u he)
        exact hdt z hz
    · intro u hu
      obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp (show u ∈ (names H).biUnion (fun z => fv (a z)) from hu)
      rw [Form.dim_subst a (.arr form), dim]
      exact (sub z hz u he).trans ((ext_dim hz).trans bound)

end CatProof

open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

/- A 1-dimensional pasting scheme is a directed path. A potential
on its vertices bounds the cost of any term running along it. -/
def ends (x : V) : E → V
| .arr _ _ (.var t) => t
| _ => x

def WeightPath (G : Ctx) (w θ : V → ℕ) : Prop :=
  (∀ x, (x, E.ob) ∈ G → w x = 0) ∧
  ∀ a x y, (a,E.arr .ob (.var x) (.var y)) ∈ G → w a + θ x ≤ θ y

lemma path_ps (h : PS G x A) (hl : arityDim G ≤ 1) (w θ : V → ℕ) (hw : WeightPath G w θ) :
    ∃ u : V, upper false 0 G = [(u,E.ob)] ∧
      upper true 0 G = [(ends x A,E.ob)] ∧
      (∑ a ∈ names G, w a) + θ u ≤ θ (ends x A) := by
  induction h with
  | @first x hx =>
    refine ⟨x, by simp [upper], by simp [upper,ends], ?_⟩
    simp [names,hw.1 x (by simp),ends]
  | @ext G x A y f h hy hf dy df ih =>
    simp only [arityDim, names_cons, Finset.sup_insert] at hl
    have dl : dim A = 0 := by omega
    have ho : A = E.ob := by
      cases (ps_form h).1 with
      | ob => rfl
      | arr _ => simp [dim] at dl
    subst A
    have hW : WeightPath G w θ :=
      ⟨fun x hx => hw.1 x (by simp [hx]),
        fun a x y ha => hw.2 a x y (by simp [ha])⟩
    obtain ⟨u,hu,hv,hs⟩ := ih (by unfold arityDim; omega) hW
    have hj : (upper true 0 G).tail = [] := by
      rw [hv]; rfl
    refine ⟨u,by simpa [upper] using hu, by simp [upper,dim,ends,hj], ?_⟩
    have hfy : f ≠ y := by intro he; subst f; omega
    rw [names_cons,names_cons,Finset.sum_insert (by simp [hfy,hf]),
      Finset.sum_insert hy, hw.1 y (by simp)]
    have hweight := hw.2 f x y (by simp)
    simp only [ends] at hs ⊢
    omega
  | @drop G f x y A h ih =>
    have dl := ext_dim (names_mem.mpr ⟨_, ps_tip h⟩)
    rw [labelled_ps h _ _ (ps_tip h),dim] at dl
    have ho : A = E.ob := by
      cases (ps_form h).1 with
      | arr ha =>
        cases ha with
        | ob => rfl
        | arr _ => simp only [dim] at dl; omega
    subst A
    exact ih hl hw

lemma variable_of_obj (ht : Term G t .ob) : ∃ y, (y,E.ob) ∈ G ∧ t = E.var y := by
  generalize hh : E.ob = A at ht
  cases ht with
  | var hv => subst A; exact ⟨_,hv,rfl⟩
  | app => simp [subst] at hh

end CatProof

open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

def pos (θ : V → ℕ) : E → ℕ
| .var x => θ x
| _ => 0

lemma wt_obj (ht : Term G t .ob) {w θ : V → ℕ} (hp : WeightPath G w θ) : weight w t = 0 := by
  obtain ⟨x,hx,rfl⟩ := variable_of_obj ht
  exact hp.1 _ hx

lemma path_term_aux (ht : Term G t A) (w : V → ℕ) (θ : E → ℕ)
    (h0 : ∀ x, (x,E.ob) ∈ G → w x = 0)
    (hw : ∀ x l r, (x,E.arr .ob l r) ∈ G → w x + θ l ≤ θ r)
    (s u : E) (eq : A = .arr .ob s u) :
    weight w t + θ s ≤ θ u := by
  induction ht generalizing s u with
  | @var G x A h =>
    subst A
    exact hw _ _ _ h
  | @app G H x op A l r a hp hl hr ho h1 h2 ha _ _ _ ih =>
    rw [subst] at eq
    obtain ⟨he,rfl,rfl⟩ := E.arr.inj eq
    have form := (valid hl (ps_clean hp)).1
    have hA : A = .ob := by
      cases form with
      | ob => rfl
      | arr _ => simp [subst] at he
    subst A
    obtain ⟨y,hy,rfl⟩ := variable_of_obj hl
    obtain ⟨z,hz,rfl⟩ := variable_of_obj hr
    let θ' : V → ℕ := fun i => θ (a i)
    let w' : V → ℕ := fun i => weight w (a i)
    have hw' : WeightPath H w' θ' := by
      constructor
      · intro i h
        obtain ⟨a',ha',he'⟩ := variable_of_obj (ha i .ob h)
        exact (show weight w (a i) = 0 by rw [he',weight,h0 _ ha'])
      · intro b i j h
        exact ih b _ h h0 hw (a i) (a j) rfl
    simp only [fv,Finset.empty_union] at h1 h2
    change (∑ v ∈ names H, w' v) + θ' y ≤ θ' z
    cases op with
    | false =>
      change ({y} : Finset V) = names H at h1
      change ({z} : Finset V) = names H at h2
      have he : y = z := Finset.singleton_injective (h1.trans h2.symm)
      rw [← h1, Finset.sum_singleton, hw'.1 y hy, zero_add, he]
    | true =>
      have h0 := (labelled_ps hp) _ _ hy
      have hle : arityDim H ≤ 1 := by
        apply active_bound (k := 0) true hp
        rw [← h1]
        intro i hi
        rw [Finset.mem_singleton] at hi
        subst i
        exact le_of_eq h0
      obtain ⟨i,hs,ht,hh⟩ := path_ps hp hle w' θ' hw'
      have hdim : arityDim H - 1 = 0 := by omega
      simp [active,hdim,hs,ht,names,ends] at h1 h2
      subst y z
      exact hh

end CatProof

open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma globular (hp : PS G x A) :
    ∀ f A s t, (f,E.arr A s t) ∈ G →
      ∃ u v, s = E.var u ∧ t = E.var v ∧ (u,A) ∈ G ∧ (v,A) ∈ G := by
  induction hp with
  | first => simp
  | @ext G x A y f h hy hf dy df ih =>
    intro a B s t ha
    have hmem := ps_tip h
    simp only [List.mem_cons, Prod.mk.injEq] at ha
    rcases ha with ⟨_,he⟩|⟨_,he⟩|ha
    · cases he
      exact ⟨_,_,rfl,rfl,by simp [hmem], by simp⟩
    · cases he
      obtain ⟨_,_,rfl,rfl,hu,hv⟩ := ih _ _ _ _ hmem
      exact ⟨_,_,rfl,rfl,by simp [hu],by simp [hv]⟩
    · obtain ⟨_,_,rfl,rfl,hu,hv⟩ := ih _ _ _ _ ha
      exact ⟨_,_,rfl,rfl,by simp [hu],by simp [hv]⟩
  | drop _ ih => exact ih

def focus (k : ℕ) (x : V) : E → V
| .arr A _ (.var y) => if dim A < k then x else focus k y A
| _ => x

lemma ps_head (h : PS G x A) (k : ℕ) (hk : k ≤ dim A) :
    ∃ B T, upper true k G = (focus k x A,B) :: T := by
  induction h with
  | first => exact ⟨_,_,rfl⟩
  | @ext G x A y f h hy hf dy df ih =>
    simp only [dim] at hk
    by_cases he : dim A < k
    · rw [upper, if_pos he, focus, if_pos he]
      exact ⟨_,_,rfl⟩
    rw [upper, if_neg he,focus,if_neg he]
    split
    · rename_i hx
      simp only [Bool.true_and, beq_iff_eq] at hx
      have hx' : focus k y A = y := by
        cases hF : (ps_form h).1 with
        | ob => rfl
        | @arr U l r hu =>
          cases r <;> simp [focus,dim] at hx ⊢
          omega
      rw [hx']
      exact ⟨_,_,rfl⟩
    · rename_i hx
      simp only [Bool.true_and, beq_iff_eq] at hx
      have hin : dim A > k := by omega
      have hx' : focus k y A = focus k x A := by
        have hmem := ps_tip h
        cases (ps_form h).1 with
        | ob => simp [dim] at hin
        | arr hu =>
          obtain ⟨u,v,rfl,rfl,_,_⟩ := globular h _ _ _ _ hmem
          rw [focus, focus]
          simp only [dim] at hin
          rw [if_neg (by omega), if_neg (by omega)]
      rw [hx']
      exact ih (by omega)
  | drop _ ih =>
    specialize ih (by simp only [dim]; omega)
    rw [focus,if_neg (not_lt.mpr hk)] at ih
    exact ih

lemma sum_union_le (w : V → ℕ) (a b : Finset V) :
    (∑ x ∈ a ∪ b, w x) ≤ (∑ x ∈ a, w x) + ∑ x ∈ b, w x := by
  exact le_trans (Nat.le_add_right _ _) (le_of_eq
    (show (∑ x ∈ a ∪ b, w x) + (∑ x ∈ a ∩ b, w x) =
      (∑ x ∈ a, w x) + ∑ x ∈ b, w x from Finset.sum_union_inter))

lemma biunion_bound (w : V → ℕ) (s : Finset V) (F : V → Finset V) :
    (∑ x ∈ s.biUnion F, w x) ≤ ∑ i ∈ s, ∑ x ∈ F i, w x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le _ _ _).trans (Nat.add_le_add_left ih _)

lemma fv_sum_le (w : V → ℕ) (ht : Term G t A) :
    (∑ x ∈ fv t, w x) ≤ weight w t := by
  induction ht with
  | var => simp [fv,weight]
  | @app G H x op A l r a hp hl hr ho h1 h2 ha _ _ _ ih =>
    rw [fv,weight]
    refine le_trans (biunion_bound _ _ _) ?_
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨U, hu⟩ := names_mem.mp hi
    exact ih _ _ hu

def MonoW (G : Ctx) (w : V → ℕ) : Prop :=
  (∀ x, (x,E.ob) ∈ G → w x = 0) ∧
  ∀ f x y s t, (f,E.arr (.arr .ob s t) (.var x) (.var y)) ∈ G → w x ≤ w y

def D (G : Ctx) (k : ℕ) (w : V → ℕ) := ∑ a ∈ names (upper true k G), w a

/-- A potential bounded by the total cost of the terminal 1-face.
The last clause allows us to raise the potential at the current object. -/
def Costed (G : Ctx) (x : V) (k : ℕ) (w : V → ℕ) : Prop :=
  ∃ θ : E → ℕ, (∀ t, θ t ≤ D G k w) ∧
    ∀ a u v, (a,E.arr .ob u v) ∈ G → w a + θ u ≤ θ v ∧ u ≠ .var x

lemma fresh_source (h : PS G x A) (hy : y ∉ names G) {a : V} {u v : E}
    (ha : (a,E.arr .ob u v) ∈ G) : u ≠ E.var y := by
  intro he
  subst u
  obtain ⟨b,c,he,_,hm,_⟩ := globular h _ _ _ _ ha
  cases he
  exact hy (names_mem.mpr ⟨_,hm⟩)

lemma first_cost {k : ℕ} (hk : 0 < k)
    {w : V → ℕ} (h : PS G x .ob) (hy : y ∉ names G) (hf : f ∉ names G)
    (df : f.2 = dim E.ob + 1) (dy : y.2 = dim E.ob)
    (ih : Costed G x k w) :
    Costed ((f,E.arr .ob (.var x) (.var y))::(y,.ob)::G) y k w := by
  obtain ⟨θ,hθ,harr⟩ := ih
  let Z := (f,E.arr .ob (.var x) (.var y))::(y,E.ob)::G
  have hD : D G k w + w f ≤ D Z k w := by
    unfold D Z
    rw [upper,if_pos (show dim E.ob < k from hk),names_cons,names_cons,Finset.sum_insert]
    · rw [Finset.sum_insert (fun h => hy (up_sub G true k h))]
      omega
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hfy|hmem
      · subst f
        omega
      · exact hf (up_sub G true k hmem)
  classical
  let φ := fun u => if u = E.var y then D Z k w else θ u
  refine ⟨φ, ?_, ?_⟩
  · intro u
    unfold φ
    split
    · exact le_rfl
    · exact (hθ u).trans ((Nat.le_add_right _ _).trans hD)
  · intro a u v ha
    simp only [List.mem_cons,Prod.mk.injEq] at ha
    rcases ha with ⟨rfl,he⟩ | ⟨_,he⟩ | ha
    · cases he
      have hne : E.var x ≠ E.var y := by
        intro eq
        cases eq
        exact hy (names_mem.mpr ⟨_,ps_tip h⟩)
      refine ⟨?_,hne⟩
      unfold φ
      rw [if_neg hne,if_pos rfl]
      have := hθ (.var x)
      omega
    · cases he
    · have hne := fresh_source h hy ha
      refine ⟨?_,hne⟩
      unfold φ
      rw [if_neg hne]
      have hv := (harr _ _ _ ha).1
      split
      · exact hv.trans ((hθ v).trans ((Nat.le_add_right _ _).trans hD))
      · exact hv

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma second_cost {w : V → ℕ} (h : PS G x (.arr .ob s (.var y)))
    {a f : V} (ha : a ∉ names G) (hw : w x ≤ w a)
    (ih : Costed G y 1 w) :
    Costed ((f,E.arr (.arr .ob s (.var y)) (.var x) (.var a)) ::
      (a,.arr .ob s (.var y)) :: G) y 1 w := by
  obtain ⟨θ,hθ,harr⟩ := ih
  let Z := (f,E.arr (.arr .ob s (.var y)) (.var x) (.var a)) ::
      (a,E.arr .ob s (.var y)) :: G
  have hD : D G 1 w + (w a - w x) ≤ D Z 1 w := by
    obtain ⟨T,L,hL⟩ := ps_head h 1 le_rfl
    change upper true 1 G = (x,T)::L at hL
    have hin : a ∉ names L := by
      intro he
      apply ha
      apply up_sub G true 1
      rw [hL,names_cons]
      exact Finset.mem_insert_of_mem he
    unfold D Z
    simp only [upper,dim,lt_self_iff_false,ite_false,beq_self_eq_true,Bool.and_self,ite_true,
      hL,List.tail_cons,names_cons]
    rw [Finset.sum_insert hin]
    by_cases hx : x ∈ names L
    · rw [Finset.insert_eq_of_mem hx, Nat.add_comm (w a)]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    · rw [Finset.sum_insert hx, Nat.add_right_comm, Nat.add_sub_of_le hw]
  classical
  let φ := fun u => if u = E.var y then θ u + (w a - w x) else θ u
  refine ⟨φ, ?_, ?_⟩
  · intro u
    change φ u ≤ D Z 1 w
    have := hθ u
    unfold φ
    split <;> omega
  · intro z u v hz
    simp only [List.mem_cons,Prod.mk.injEq] at hz
    rcases hz with ⟨rfl,he⟩ | ⟨rfl,he⟩ | hz
    · cases he
    · cases he
      obtain ⟨hs,hne⟩ := harr _ _ _ (ps_tip h)
      refine ⟨?_,hne⟩
      unfold φ
      rw [if_neg hne,if_pos rfl]
      omega
    · obtain ⟨hv,hne⟩ := harr _ _ _ hz
      refine ⟨?_,hne⟩
      unfold φ
      rw [if_neg hne]
      split <;> omega

lemma cost_exists {w : V → ℕ} (h : PS G x A) (hm : MonoW G w) :
    Costed G (focus 0 x A) 1 w := by
  induction h with
  | first =>
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    simp
  | @ext G x A y f h hy hf dy df ih =>
    have h0 : MonoW G w :=
      ⟨fun _ hx => hm.1 _ (by simp [hx]),
        fun f i j s t ha => hm.2 f i j s t (by simp [ha])⟩
    specialize ih h0
    have hmem := ps_tip h
    cases (ps_form h).1 with
    | ob => exact first_cost (by decide) h hy hf df dy ih
    | @arr B l r hb =>
      obtain ⟨u,v,rfl,rfl,_,_⟩ := globular h _ _ _ _ hmem
      cases hb with
      | ob =>
        have hw : w x ≤ w y := hm.2 f x y (.var u) (.var v) (by simp)
        exact second_cost h hy hw ih
      | @arr U l r hu =>
        obtain ⟨θ,hθ,harr⟩ := ih
        refine ⟨θ, ?_, ?_⟩
        · intro t
          simp [D,upper,dim] at hθ ⊢
          exact hθ t
        · intro a s t ha
          simp only [List.mem_cons,Prod.mk.injEq] at ha
          rcases ha with ⟨_,he⟩|⟨_,he⟩|ha
          · cases he
          · cases he
          · exact harr _ _ _ ha
  | drop _ ih => exact ih hm

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma fv_nonempty (ht : Term G t A) : (fv t).Nonempty := by
  induction ht with
  | var => exact ⟨_,Finset.mem_singleton_self _⟩
  | @app G H x op A l r a hp hl hr ho h1 h2 ha _ _ _ ih =>
    obtain ⟨z,hz⟩ := ih x .ob (ps_tip hp)
    rw [fv]
    exact ⟨z,Finset.mem_biUnion.mpr ⟨x,names_mem.mpr ⟨_,ps_tip hp⟩,hz⟩⟩

lemma obj_of_arr {Z : V} {l r : E} (hp : PS G Z .ob) (ht : Term G t (.arr .ob l r)) :
    ∃ a b, l = E.var a ∧ r = E.var b ∧ (a,.ob) ∈ G ∧ (b,.ob) ∈ G := by
  generalize he : E.arr .ob l r = W at ht
  cases ht with
  | var h => subst W; exact globular hp _ _ _ _ h
  | @app _ H x op U a b g h ha hb _ _ _ hg _ =>
    rw [subst] at he
    obtain ⟨hd,rfl,rfl⟩ := E.arr.inj he
    cases (valid ha (ps_clean h)).1 with
    | arr => simp [subst] at hd
    | ob =>
      obtain ⟨i,hi,rfl⟩ := variable_of_obj ha
      obtain ⟨j,hj,rfl⟩ := variable_of_obj hb
      obtain ⟨u,hu,eu⟩ := variable_of_obj (hg i .ob hi)
      obtain ⟨v,hv,ev⟩ := variable_of_obj (hg j .ob hj)
      exact ⟨u,v,eu,ev,hu,hv⟩

lemma ends_separate (hp : PS G x A) (hl : arityDim G ≤ 1) (hg : 0 < arityDim G) :
    ∀ y ∈ names (upper false 0 G), y ∉ names (upper true 0 G) := by
  induction hp with
  | @first x hx => simp [arityDim,names,hx] at hg
  | @ext G x A y f h hy hf dy df ih =>
    have hd := ext_dim (names_mem.mpr ⟨_,ps_tip (PS.ext h hy hf dy df)⟩)
    have dl : dim A = 0 := by omega
    have hle : arityDim G ≤ 1 := by
      simp only [arityDim,names_cons,Finset.sup_insert] at hl ⊢
      omega
    obtain ⟨_,_,ht,_⟩ := path_ps h hle (fun _ => 0) (fun _ => 0)
      ⟨fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩
    intro z hz he
    simp [upper, dl,ht,names] at he
    subst z
    apply hy
    apply up_sub G false 0
    simpa [upper, dl] using hz
  | drop _ ih => exact ih hl hg

lemma terminal_bound {op : Bool} {l r : E} (hp : PS G x .ob)
    (ht : Term G t (.arr .ob l r))
    (ho : op = true → 0 < arityDim G)
    (hs : fv (.arr .ob l r) ∪ fv s = active op false G)
    (ht' : fv (.arr .ob l r) ∪ fv t = active op true G)
    (hs' : Term G s (.arr .ob l r))
    {w : V → ℕ} (hm : MonoW G w) :
    D G 1 w ≤ weight w t := by
  obtain ⟨i,j,rfl,rfl,hi,hj⟩ := obj_of_arr hp ht
  have hact : names (upper true 1 G) ⊆ active op true G := by
    cases op with
    | false => exact up_sub G true 1
    | true =>
      have hle : arityDim G ≤ 2 := by
        apply active_bound (k := 1) true hp
        rw [← hs]
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact ((valid hs' (ps_clean hp)).2.1 _ hz).le
        · exact (valid hs' (ps_clean hp)).2.2 _ hz
      have hge : 2 ≤ arityDim G := by
        by_contra h
        have hz : arityDim G - 1 = 0 := by omega
        have inS : i ∈ active true false G := by rw [← hs]; simp [fv]
        have inT : i ∈ active true true G := by rw [← ht']; simp [fv]
        simp only [active,ite_true,hz] at inS inT
        exact ends_separate hp (by omega) (ho rfl) i inS inT
      simp [active,show arityDim G - 1 = 1 by omega]
  refine (Finset.sum_le_sum_of_subset (f := w) hact).trans ?_
  rw [← ht']
  refine (sum_union_le w _ _).trans ?_
  have hw0 : ∑ v ∈ fv (E.arr .ob (.var i) (.var j)), w v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp only [fv,Finset.mem_union,Finset.mem_singleton,Finset.notMem_empty,false_or] at hv
    rcases hv with rfl|rfl
    · exact hm.1 _ hi
    · exact hm.1 _ hj
  rw [hw0,zero_add]
  exact fv_sum_le w ht

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

def Legal (G : Ctx) (w : V → ℕ) : Prop :=
  (∀ x, (x,E.ob) ∈ G → w x = 0) ∧
  ∀ a s t l r, (a,E.arr (.arr .ob l r) s t) ∈ G → weight w s ≤ weight w t

lemma val_le {w : V → ℕ} (ht : Term G t A) (hz : x ∈ fv t) : w x ≤ weight w t :=
  (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hz).trans (fv_sum_le _ ht)

/-- A 2-cell cannot decrease cost, and its target pays for every
1-variable occurring in its substitution. -/
lemma dom (ht : Term G t A) (hG : Clean G) (w : V → ℕ) (hw : Legal G w)
    (l r s u : E) (he : A = .arr (.arr .ob l r) s u) :
    weight w s ≤ weight w u ∧ ∀ z ∈ fv t, z.2 = 1 → w z ≤ weight w u := by
  induction ht generalizing l r s u with
  | @var G x A h =>
    subst A
    refine ⟨hw.2 x _ _ _ _ h, ?_⟩
    intro z hz hd
    rw [fv,Finset.mem_singleton] at hz
    subst z
    have dx := (hG _ _ h).1
    simp [dim] at dx
    omega
  | @app G H x op A a b σ hp ha hb ho h1 h2 hσ hdef iha ihb ih =>
    rw [subst] at he
    obtain ⟨hd,rfl,rfl⟩ := E.arr.inj he
    have form := (valid ha (ps_clean hp)).1
    cases form with
    | ob => simp [subst] at hd
    | @arr B l' r' hB =>
      rw [subst] at hd
      obtain ⟨hd,rfl,rfl⟩ := E.arr.inj hd
      cases hB with
      | arr => simp [subst] at hd
      | ob =>
        let W := fun i => weight w (σ i)
        have hm : MonoW H W := by
          constructor
          · intro i hi
            obtain ⟨v,hv,e⟩ := variable_of_obj (hσ i .ob hi)
            unfold W
            rw [e,weight,hw.1 _ hv]
          · intro f x y l r hf
            exact (ih f _ hf hG hw (subst σ l) (subst σ r) (σ x) (σ y) rfl).1
        have hD := terminal_bound hp hb ho h1 h2 ha hm
        obtain ⟨θ,hθ,harr⟩ := cost_exists hp hm
        rw [wt_sub,wt_sub]
        change weight W a ≤ weight W b ∧ _
        constructor
        · have ha' := path_term_aux ha W θ hm.1 (fun f l r hf => (harr f l r hf).1) l' r' rfl
          exact (Nat.le_add_right _ _).trans (ha'.trans ((hθ r').trans hD))
        intro z hz dz
        rw [fv] at hz
        obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨C,hC⟩ := names_mem.mp hi
        have hi' : i.2 ≤ 2 := by
          refine (ext_dim hi).trans (active_bound (k := 1) op hp ?_)
          rw [← h1]
          intro y hy
          rcases Finset.mem_union.mp hy with hy|hy
          · exact ((valid ha (ps_clean hp)).2.1 _ hy).le
          · exact (valid ha (ps_clean hp)).2.2 _ hy
        rw [labelled_ps hp i C hC] at hi'
        cases (ps_form hp).2 i C hC with
        | ob =>
          have h := (valid (hσ i _ hC) hG).2.2 z hz
          simp [subst,dim,dz] at h
        | @arr B l r hB =>
          cases hB with
          | ob =>
            have hle : W i ≤ D H 1 W := (Nat.le_add_right _ _).trans
              ((harr _ _ _ hC).1.trans (hθ r))
            exact (val_le (hσ _ _ hC) hz).trans (hle.trans hD)
          | @arr C p q hC' =>
            cases hC' with
            | arr => simp [dim] at hi'
            | ob =>
              obtain ⟨j,k,rfl,rfl,hj,hk⟩ := globular hp _ _ _ _ hC
              have hle : W k ≤ D H 1 W := (Nat.le_add_right _ _).trans
                ((harr _ _ _ hk).1.trans (hθ q))
              have hm := (ih _ _ hC hG hw (subst σ p) (subst σ q) (σ j) (σ k) rfl).2 _ hz dz
              exact hm.trans (hle.trans hD)

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

def has (red : V → Prop) (s : Finset V) : Prop := ∃ x ∈ s, red x

def hit (red : V → Prop) (t : E) : Prop := has red (fv t)

lemma hit_sub (red : V → Prop) (a : V → E) (t : E) :
    hit red (subst a t) ↔ hit (fun i => hit red (a i)) t := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,hx⟩ := (fv_sub a t x).mp hx
    exact ⟨_,hy,x,hx,h⟩
  · rintro ⟨y,hy,x,hx,h⟩
    exact ⟨x,(fv_sub a t x).mpr ⟨_,hy,hx⟩,h⟩

lemma has_ins (red : V → Prop) (s : Finset V) (x : V) :
    has red (insert x s) ↔ red x ∨ has red s := by
  simp [has, or_and_right, exists_or]

/-- Replacing each top-dimensional source by its target preserves
presence of a mark when it does so for each generating pair. -/
lemma face_hit (red : V → Prop) (hp : PS G x A) (k : ℕ)
    (h : ∀ a B u v, (a,E.arr B (.var u) (.var v)) ∈ G → dim B = k → (red u ↔ red v)) :
    has red (names (upper false k G)) ↔ has red (names (upper true k G)) := by
  induction hp with
  | first => rfl
  | @ext G x A y f hp hy hf dy df ih =>
    specialize ih (fun a B u v ha => h a B u v (by simp [ha]))
    by_cases hl : dim A < k
    · simp only [upper, if_pos hl, names_cons, has_ins, ih]
    by_cases he : dim A = k
    · obtain ⟨B,T,hT⟩ := ps_head hp k he.ge
      have hxy := h f A x y (by simp) he
      have hx : focus k x A = x := by
        cases (ps_form hp).1 with
        | ob => rfl
        | @arr U l r hu =>
          cases r <;> simp [focus,dim] at he ⊢
          omega
      rw [hx] at hT
      simp only [upper,if_neg hl,Bool.false_and,Bool.false_eq_true,ite_false,
                 Bool.true_and,beq_iff_eq,if_pos he]
      exact ih.trans (by simp only [hT,List.tail_cons,names_cons,has_ins,hxy])
    · simpa [upper,hl,he] using ih
  | drop _ ih => exact ih h

lemma low_sub (hp : PS G x A) (k : ℕ) {z : V} (hz : z ∈ names G) (he : z.2 < k) :
    z ∈ names (upper false k G) := by
  induction hp with
  | first => exact hz
  | @ext G x A y f hp hy hf dy df ih =>
    rw [names_cons,names_cons,Finset.mem_insert,Finset.mem_insert] at hz
    by_cases hl : dim A < k
    · rw [upper, if_pos hl, names_cons,names_cons]
      simp only [Finset.mem_insert]
      exact hz.imp_right (Or.imp_right ih)
    · simp only [upper, if_neg hl, Bool.false_and, Bool.false_eq_true, ite_false]
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      exact ih hz
  | drop _ ih => exact ih hz

lemma raw_le (w : V → ℕ) (hz : x ∈ fv t) : w x ≤ weight w t := by
  induction t using subst.induct with
  | case1 => simp [fv] at hz
  | case2 => simp [fv] at hz; simp [weight,hz]
  | case3 A s t hA hs ht =>
    simp only [fv,Finset.mem_union] at hz
    rw [weight]
    rcases hz with (hz|hz)|hz
    · exact le_max_of_le_left (hA hz)
    · exact le_max_of_le_right (le_max_of_le_left (hs hz))
    · exact le_max_of_le_right (le_max_of_le_right (ht hz))
  | case4 op G U f ih =>
    rw [fv] at hz
    obtain ⟨y,hy,hz⟩ := Finset.mem_biUnion.mp hz
    exact (ih y hz).trans (Finset.single_le_sum (f := fun i => weight w (f i))
      (fun _ _ => Nat.zero_le _) hy)

def RedLegal (G : Ctx) (w : V → ℕ) (red : V → Prop) : Prop :=
  (∀ x, x.2 < 2 → ¬red x) ∧
    ∀ u l r a b s t, (u,E.arr (.arr (.arr .ob l r) a b) s t) ∈ G →
      weight w (.arr (.arr .ob l r) a b) ≤ 1 → (hit red s ↔ hit red t)

lemma legal_sub (hG : Clean G) (w : V → ℕ) (hw : Legal G w) (σ : V → E)
    (hσ : ∀ y B, (y,B) ∈ H → Term G (σ y) (subst σ B)) :
    Legal H (fun i => weight w (σ i)) := by
  constructor
  · intro i hi
    obtain ⟨v,hv,e⟩ := variable_of_obj (hσ i .ob hi)
    change weight w (σ i) = 0
    rw [e,weight,hw.1 _ hv]
  · intro f u v l r hf
    rw [← wt_sub,← wt_sub]
    exact (dom (hσ f _ hf) hG w hw (subst σ l) (subst σ r) _ _ rfl).1

lemma red_ps (hp : PS H x .ob)
    (w : V → ℕ) (hw : Legal H w) (red : V → Prop) (hred : RedLegal H w red)
    (l r a b : E) (hs : Term H s (.arr (.arr .ob l r) a b))
    (h1 : fv (.arr (.arr .ob l r) a b) ∪ fv s = active true false H)
    (hb : weight w (.arr (.arr .ob l r) a b) ≤ 1) :
    has red (active true false H) ↔ has red (active true true H) := by
  have hD : arityDim H ≤ 3 := by
    apply active_bound (k := 2) true hp
    rw [← h1]
    intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact ((valid hs (ps_clean hp)).2.1 _ hy).le
    · exact (valid hs (ps_clean hp)).2.2 _ hy
  apply face_hit red hp
  intro g B u v hg hd
  obtain ⟨u',v',eu,ev,hu,hv⟩ := globular hp _ _ _ _ hg
  cases eu
  cases ev
  by_cases e : dim B < 2
  · rw [iff_of_false (hred.1 u (by rw [labelled_ps hp _ _ hu]; exact e))
        (hred.1 v (by rw [labelled_ps hp _ _ hv]; exact e))]
  have e2 : dim B = 2 := by omega
  have hd2 : arityDim H - 1 = 2 := hd.symm.trans e2
  have bound (z : V) (L R : E) (hz : (z,E.arr .ob L R) ∈ H) : w z ≤ 1 := by
    have dz : z.2 = 1 := labelled_ps hp _ _ hz
    have hm : z ∈ active true false H :=
      low_sub hp _ (names_mem.mpr ⟨_,hz⟩) (by rw [hd2]; omega)
    rw [← h1] at hm
    rcases Finset.mem_union.mp hm with hm|hm
    · exact (raw_le _ hm).trans hb
    · have hb' : weight w b ≤ 1 := by simp only [weight,max_le_iff] at hb; exact hb.2.2
      exact ((dom hs (ps_clean hp) w hw l r a b rfl).2 _ hm dz).trans hb'
  cases (ps_form hp).2 _ _ hu with
  | ob => simp [dim] at e2
  | @arr C m n hC =>
    cases hC with
    | ob => simp [dim] at e2
    | @arr D p q hD =>
      cases hD with
      | arr => simp [dim] at e2
      | ob =>
        obtain ⟨k,j,rfl,rfl,hk,hj⟩ := globular hp _ _ _ _ hu
        obtain ⟨b,c,rfl,rfl,hb,hc⟩ := globular hp _ _ _ _ hk
        have hm := bound _ _ _ hk
        have hn := bound _ _ _ hj
        have e := hred.2 _ _ _ _ _ _ _ hg (by simp [weight, hw.1 _ hb, hw.1 _ hc, hm, hn])
        simpa [hit, has, fv] using e

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma no_hit (red : V → Prop) (hred : ∀ x, x.2 < 2 → ¬ red x)
    (A s : E) (hA : ∀ z ∈ fv A, z.2 < 2) :
    hit red s ↔ has red (fv A ∪ fv s) := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,Finset.mem_union.mpr (.inr hz),h⟩
  · rintro ⟨z,hz,h⟩
    rcases Finset.mem_union.mp hz with hz|hz
    · exact (hred _ (hA z hz) h).elim
    exact ⟨z,hz,h⟩

/-- Transport the marking condition through arbitrary OP and COH.
Pull back the marking and the cost along the substitution. -/
lemma invariant (ht : Term G t A) (hG : Clean G) (w : V → ℕ) (hw : Legal G w)
    (red : V → Prop) (hred : RedLegal G w red)
    (l r a b s u : E) (he : A = .arr (.arr (.arr .ob l r) a b) s u)
    (hlo : weight w (.arr (.arr .ob l r) a b) ≤ 1) :
    hit red s ↔ hit red u := by
  induction ht generalizing l r a b s u with
  | @var G x A h =>
    subst A
    exact hred.2 _ _ _ _ _ _ _ h hlo
  | @app G H x op A m n σ hp hm hn ho h1 h2 hσ hdef ihm ihn ih =>
    rw [subst] at he
    obtain ⟨hd,rfl,rfl⟩ := E.arr.inj he
    have form := (valid hm (ps_clean hp)).1
    cases form with
    | ob => simp [subst] at hd
    | @arr B a' b' hB =>
      rw [subst] at hd
      obtain ⟨hd',rfl,rfl⟩ := E.arr.inj hd
      cases hB with
      | ob => simp [subst] at hd'
      | @arr C l' r' hC =>
        rw [subst] at hd'
        obtain ⟨hd'',rfl,rfl⟩ := E.arr.inj hd'
        cases hC with
        | arr => simp [subst] at hd''
        | ob =>
          let W := fun i => weight w (σ i)
          let R := fun i => hit red (σ i)
          have hW : Legal H W := legal_sub hG w hw σ hσ
          have hR : RedLegal H W R := by
            constructor
            · intro i hi hi'
              obtain ⟨j,hj,hj'⟩ := hi'
              by_cases he : i ∈ names H
              · obtain ⟨D,hD⟩ := names_mem.mp he
                have hh := (valid (hσ _ _ hD) hG).2.2 j hj
                rw [Form.dim_subst σ ((ps_form hp).2 _ _ hD),
                  ← labelled_ps hp _ _ hD] at hh
                exact hred.1 j (lt_of_le_of_lt hh hi) hj'
              · simp [hdef _ he,fv] at hj
            · intro f l r a b s t hf hle
              rw [← hit_sub,← hit_sub]
              have hle' : weight w (subst σ (.arr (.arr .ob l r) a b)) ≤ 1 := by
                rw [wt_sub]
                exact hle
              exact ih f _ hf hG hw hred (subst σ l) (subst σ r) (subst σ a) (subst σ b)
                _ _ rfl hle'
          rw [hit_sub,hit_sub]
          have hA := (valid hm (ps_clean hp)).2.1
          rw [no_hit R hR.1 _ m hA,no_hit R hR.1 _ n hA,h1,h2]
          cases op with
          | false => rfl
          | true =>
            apply red_ps hp W hW R hR l' r' a' b' hm h1
            unfold W
            rw [← wt_sub]
            exact hlo

end CatProof

open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

/- Specialise the canonical operations in dimensions one and two.
We verify the types by giving the actual pasting schemes and tuples. -/
def arc (x y : E) : E := .arr .ob x y

def bigon (x y f g : E) : E := .arr (arc x y) f g

def binary (x y z f g : E) : E :=
  (star 1 0 (f,arc x y) (g,arc y z)).1

def ident (x y f : E) : E := (identity (f,arc x y)).1

def vert (x y f g h a b : E) : E :=
  (star 2 1 (a,bigon x y f g) (b,bigon x y g h)).1

def horiz (x y z f f' g g' a b : E) : E :=
  (star 2 0 (a,bigon x y f f') (b,bigon y z g g')).1

lemma ps1 : PS (disk 1) (0,1) (diskTy 1) :=
  PS.ext (PS.first rfl) (by decide) (by decide) rfl rfl

lemma ps2 : PS (disk 2) (0,2) (diskTy 2) :=
  PS.ext ps1 (by decide) (by decide) rfl rfl

lemma ps10 : PS (arity 1 0) (3,0) .ob := by
  have p : PS (arity 1 0) (2,1) (otherTy 0 1) :=
    PS.ext (PS.drop ps1) (by decide) (by decide) rfl rfl
  exact PS.drop p

lemma ps21 : PS (arity 2 1) (1,0) .ob := by
  have p : PS (arity 2 1) (2,2) (otherTy 1 2) :=
    PS.ext (PS.drop ps2) (by decide) (by decide) rfl rfl
  exact PS.drop (PS.drop p)

lemma ps20 : PS (arity 2 0) (3,0) .ob := by
  have p : PS (extra 0 1 ++ disk 2) (2,1) (otherTy 0 1) :=
    PS.ext (PS.drop (PS.drop ps2)) (by decide) (by decide) rfl rfl
  have q : PS (arity 2 0) (2,2) (otherTy 0 2) :=
    PS.ext p (by decide) (by decide) rfl rfl
  exact PS.drop (PS.drop q)

lemma appl {P Q : Cell} {op : Bool} (hp : PS H x .ob) (hs : Term H s A) (ht : Term H t A)
    (ho : op = true → 0 < arityDim H)
    (hl : fv A ∪ fv s = active op false H) (hr : fv A ∪ fv t = active op true H)
    (h : ∀ i B, (i,B) ∈ H → Term G (inputs H P Q i) (subst (inputs H P Q) B))
    (he : subst (inputs H P Q) (.arr A s t) = B) :
    Term G (.app op H (.arr A s t) (inputs H P Q)) B := by
  subst B
  exact Term.app hp hs ht ho hl hr h (fun i hi => by rw [inputs,if_neg hi])

variable {X Y Z F D J M N U : E}

lemma binary_term (hx : Term G X .ob) (hy : Term G Y .ob) (hz : Term G Z .ob)
    (hf : Term G F (arc X Y)) (hg : Term G D (arc Y Z)) :
    Term G (binary X Y Z F D) (arc X Z) := by
  refine appl (P := (F,arc X Y)) (Q := (D,arc Y Z)) (op := true) ps10
    (Term.var (x := (0,0)) (A := .ob) (by simp [arity, extra, disk]))
    (Term.var (x := (3,0)) (by simp [arity, extra, disk, otherTy, diskTy]))
    (fun _ => by decide) (by decide) (by decide) ?_ rfl
  intro i B h
  simp [arity, extra, disk] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hg
  · exact hz
  · exact hf
  · exact hy
  · exact hx

lemma ident_term (hx : Term G X .ob) (hy : Term G Y .ob) (hf : Term G F (arc X Y)) :
    Term G (ident X Y F) (bigon X Y F F) := by
  have h : Term (disk 1) (.var (0,1)) (diskTy 1) := .var (by simp [disk])
  refine appl (H := disk 1) (A := diskTy 1) (s := .var (0,1)) (t := .var (0,1))
    (P := (F,arc X Y)) (Q := (F,arc X Y)) (op := false) (PS.drop ps1)
    h h (by simp) (by decide) (by decide) ?_ rfl
  intro i B h
  simp [disk] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hf
  · exact hy
  · exact hx

lemma vert_term (hx : Term G X .ob) (hy : Term G Y .ob)
    (hf : Term G F (arc X Y)) (hg : Term G D (arc X Y)) (hh : Term G J (arc X Y))
    (ha : Term G M (bigon X Y F D)) (hb : Term G N (bigon X Y D J)) :
    Term G (vert X Y F D J M N) (bigon X Y F J) := by
  refine appl (H := arity 2 1) (A := diskTy 1) (s := .var (0,1)) (t := .var (3,1))
    (P := (M,bigon X Y F D)) (Q := (N,bigon X Y D J)) (op := true) ps21
    (.var (by simp [arity, extra, disk]))
    (.var (by simp [arity, extra, disk, otherTy]))
    (fun _ => by decide) (by decide) (by decide) ?_ rfl
  intro i B h
  simp [arity, extra, disk] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hb
  · exact hh
  · exact ha
  · exact hg
  · exact hf
  · exact hy
  · exact hx

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

variable {X Y Z F D J M N U : E}

lemma subst_binary (σ : V → E) (X Y Z F D : E) :
    subst σ (binary X Y Z F D) =
      binary (subst σ X) (subst σ Y) (subst σ Z) (subst σ F) (subst σ D) := by
  simp only [binary,OMA.S_arxiv_2412_13310.star,composeAt,subst]
  congr 1
  funext i
  by_cases hi : i ∈ names (arity 1 0)
  · simp [names,arity,extra,disk] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  · simp [inputs, hi, subst]

lemma horiz_term (hx : Term G X .ob) (hy : Term G Y .ob) (hz : Term G Z .ob)
    (hf : Term G F (arc X Y)) (hg : Term G D (arc X Y))
    (hh : Term G J (arc Y Z)) (hu : Term G U (arc Y Z))
    (ha : Term G M (bigon X Y F D)) (hb : Term G N (bigon Y Z J U)) :
    Term G (horiz X Y Z F D J U M N)
      (bigon X Z (binary X Y Z F J) (binary X Y Z D U)) := by
  have hx' : Term (arity 2 0) (.var (0,0)) .ob := .var (by simp [arity,extra,disk])
  have hy' : Term (arity 2 0) (.var (1,0)) .ob := .var (by simp [arity,extra,disk,diskTy])
  have hz' : Term (arity 2 0) (.var (3,0)) .ob := .var (by simp [arity,extra,disk,otherTy])
  have hf' : Term (arity 2 0) (.var (0,1)) (arc (.var (0,0)) (.var (1,0))) :=
    .var (by simp [arity,extra,disk,diskTy,arc])
  have hg' : Term (arity 2 0) (.var (1,1)) (arc (.var (0,0)) (.var (1,0))) :=
    .var (by simp [arity,extra,disk,diskTy,arc])
  have hh' : Term (arity 2 0) (.var (2,1)) (arc (.var (1,0)) (.var (3,0))) :=
    .var (by simp [arity,extra,disk,diskTy,arc,otherTy])
  have hu' : Term (arity 2 0) (.var (3,1)) (arc (.var (1,0)) (.var (3,0))) :=
    .var (by simp [arity,extra,disk,diskTy,arc,otherTy])
  refine appl (H := arity 2 0) (A := arc (.var (0,0)) (.var (3,0)))
    (s := binary (.var (0,0)) (.var (1,0)) (.var (3,0)) (.var (0,1)) (.var (2,1)))
    (t := binary (.var (0,0)) (.var (1,0)) (.var (3,0)) (.var (1,1)) (.var (3,1)))
    (P := (M,bigon X Y F D)) (Q := (N,bigon Y Z J U)) (op := true) ps20
    (binary_term hx' hy' hz' hf' hh') (binary_term hx' hy' hz' hg' hu')
    (fun _ => by decide) (by decide) (by decide) ?_ ?_
  · intro i B h
    simp [arity, extra, disk] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hb
    · exact hu
    · exact hh
    · exact hz
    · exact ha
    · exact hg
    · exact hf
    · exact hy
    · exact hx
  · rw [subst,subst_binary,subst_binary]
    rfl

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

/- A loop f and a 2-endomorphism α. -/
def obj : V := (4,0)
def loop : V := (4,1)
def tag : V := (4,2)
def apex : V := (5,0)
def pr : V := (5,1)
def cell : V := (5,2)
def top : V := (5,3)

def X := E.var obj
def C := E.var apex
def F := E.var loop
def P := E.var pr
def S := E.var cell
def L := arc X X
def A2 := bigon X X F F
def G0 : Ctx := [(obj,.ob)]
def G1 : Ctx := (loop,L)::G0
def G2 : Ctx := (tag,A2)::G1

def PF := binary C X X P F
def PFF := binary C X X PF F
def ST := bigon C X P PF
def T0 : Ctx := [(pr,arc C X)]
def T1 : Ctx := (cell,ST)::T0

/-- Cross the loop twice using the same lower projection. -/
def Q := vert C X P PF PFF S (horiz C X X P PF F F S (ident X X F))
def R := vert C X P PFF PFF Q (horiz C X X PF PF F F (ident C X PF) (.var tag))
def B2 := bigon C X P PFF
def T2 : Ctx := (top, E.arr B2 Q R)::T1
def K := extend G2 apex T2

lemma wf0 : WF G0 := .cons .nil .ob (by decide) rfl

lemma wf1 : WF G1 :=
  .cons wf0 (.arr (.var (by simp [G0])) (.var (by simp [G0]))) (by decide) rfl

lemma wf2 : WF G2 :=
  .cons wf1 (.arr (.var (by simp [G1,L])) (.var (by simp [G1,L]))) (by decide) rfl

lemma as_cone0 : Cone G0 apex T0 := by
  refine Cone.ke (Cone.ek rfl) ?_ (by decide) (by decide) (by unfold isLinear; decide)
  exact WF.cons (WF.cons wf0 .ob (by decide) rfl)
    (.arr (.var (by simp)) (.var (by simp))) (by decide) rfl

lemma as_cone1 : Cone G1 apex T1 := by
  refine Cone.ke as_cone0 ?_ (by decide) (by decide) (by unfold isLinear; decide)
  have h : WF (extend G1 apex T0) :=
    WF.cons (WF.cons wf1 .ob (by decide) rfl)
      (.arr (.var (by simp)) (.var (by simp [G1,G0]))) (by decide) rfl
  let U := extend G1 apex T0
  have hx : Term U X .ob := .var (by simp [U,extend,T0,G1,G0])
  have hc : Term U C .ob := .var (by simp [U,extend,T0])
  have hf : Term U F L := .var (by simp [U,extend,T0,G1])
  have hp : Term U P (arc C X) := .var (by simp [U,extend,T0])
  exact WF.cons h (.arr hp (binary_term hc hx hx hp hf)) (by decide) rfl

lemma wf21 : WF (extend G2 apex T1) := by
  have h : WF (extend G2 apex T0) :=
    WF.cons (WF.cons wf2 .ob (by decide) rfl)
      (.arr (.var (by simp)) (.var (by simp [G2,G1,G0]))) (by decide) rfl
  let U := extend G2 apex T0
  have hx : Term U X .ob := .var (by simp [U,extend,T0,G2,G1,G0])
  have hc : Term U C .ob := .var (by simp [U,extend,T0])
  have hf : Term U F L := .var (by simp [U,extend,T0,G2,G1])
  have hp : Term U P (arc C X) := .var (by simp [U,extend,T0])
  exact WF.cons h (.arr hp (binary_term hc hx hx hp hf)) (by decide) rfl

lemma wf_final : WF K := by
  let U := extend G2 apex T1
  have hx : Term U X .ob := .var (by simp [U,extend,T1,T0,G2,G1,G0])
  have hc : Term U C .ob := .var (by simp [U,extend,T1,T0])
  have hf : Term U F L := .var (by simp [U,extend,T1,T0,G2,G1])
  have hp : Term U P (arc C X) := .var (by simp [U,extend,T1,T0])
  have hs : Term U S ST := .var (by simp [U,extend,T1])
  have ha : Term U (.var tag) A2 := .var (by simp [U,extend,T1,T0,G2])
  have hpf : Term U PF (arc C X) := binary_term hc hx hx hp hf
  have hpff : Term U PFF (arc C X) := binary_term hc hx hx hpf hf
  have hq : Term U Q B2 := vert_term hc hx hp hpf hpff hs
    (horiz_term hc hx hx hp hpf hf hf hs (ident_term hx hx hf))
  have hr : Term U R B2 := vert_term hc hx hp hpff hpff hq
    (horiz_term hc hx hx hpf hpf hf hf (ident_term hc hx hpf) ha)
  exact WF.cons wf21 (.arr hq hr) (by decide) rfl

lemma as_cone2 : Cone G2 apex T2 :=
  Cone.ke as_cone1 wf_final (by decide) (by decide) (by unfold isLinear; decide)

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma wf_clean (h : WF G) : Clean G := by
  induction h with
  | nil => simp [Clean]
  | @cons G x A h hA _ hx ih =>
    intro y B hy
    simp only [List.mem_cons, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl,rfl⟩|hy
    · refine ⟨hx,?_⟩
      cases hA with
      | ob => exact ⟨.ob, by simp [fv]⟩
      | arr hs ht =>
        obtain ⟨hf,hA,hs⟩ := valid hs ih
        have ht := (valid ht ih).2.2
        refine ⟨.arr hf, ?_⟩
        intro z hz
        simp only [fv, Finset.mem_union] at hz
        rcases hz with (hz|hz)|hz
        · exact Nat.lt_succ_of_lt (hA z hz)
        · exact Nat.lt_succ_of_le (hs z hz)
        · exact Nat.lt_succ_of_le (ht z hz)
    · exact ih y B hy

def cost (v : V) : ℕ := if v = loop then 1 else 0

def marked (v : V) : Prop := v = tag

lemma cost_zero (v : E) (hv : loop ∉ fv v) : weight cost v = 0 := by
  induction v using subst.induct with
  | case1 => rfl
  | case2 =>
    simp [fv] at hv
    simp [weight,cost,Ne.symm hv]
  | case3 A s t hA hs ht =>
    simp only [fv,Finset.mem_union,not_or] at hv
    simp [weight,hA hv.1.1,hs hv.1.2,ht hv.2]
  | case4 op H T f ih =>
    rw [weight]
    apply Finset.sum_eq_zero
    intro i hi
    exact ih i (fun h => hv (Finset.mem_biUnion.mpr ⟨i,hi,h⟩))

lemma cost_binary (t : E) (h : weight cost t = 0) :
    weight cost (binary C X X t F) = 1 := by
  have e : names (arity 1 0) = {(2,1),(3,0),(0,1),(1,0),(0,0)} := by decide
  unfold binary OMA.S_arxiv_2412_13310.star composeAt
  dsimp only
  rw [weight,e,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  change 1 + (0 + (weight cost t + (0 + 0))) = 1
  rw [h]

lemma cost_legal : Legal K cost := by
  constructor
  · intro i hi
    simp [K,extend,T2,T1,T0,G2,G1,G0,A2,L,ST,bigon,arc] at hi
    rcases hi with rfl|rfl <;> rfl
  · intro i a b l r hi
    simp [K,extend,T2,T1,T0,G2,G1,G0,A2,L,ST,B2,bigon,arc] at hi
    rcases hi with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩
    · exact Nat.zero_le _
    · exact le_rfl

lemma red_legal : RedLegal K cost marked := by
  constructor
  · intro i hi hm
    change i = tag at hm
    subst i
    exact (by decide : ¬tag.2 < 2) hi
  · intro i l r a b s t hi hlo
    simp [K,extend,T2,T1,T0,G2,G1,G0,A2,L,ST,B2,bigon,arc] at hi
    obtain ⟨_,⟨⟨rfl,rfl⟩,rfl,rfl⟩,_,_⟩ := hi
    exact ((by decide : ¬weight cost B2 ≤ 1) hlo).elim

lemma right_marked (q : ℕ → Cell) :
    hit marked (target 2 (.var tag,A2) q 2).1 := by
  refine ⟨tag,?_,rfl⟩
  let L := identities 1 (q 0)
  let R := OMA.S_arxiv_2412_13310.star 2 0 L (.var tag,A2)
  change tag ∈ fv (E.app true (arity 2 1) (binaryTy 1 2) (inputs (arity 2 1) (q 1) R))
  rw [fv]
  refine Finset.mem_biUnion.mpr ⟨(2,2), by decide, ?_⟩
  change tag ∈ fv (E.app true (arity 2 0) (binaryTy 0 2)
    (inputs (arity 2 0) L (.var tag,A2)))
  rw [fv]
  refine Finset.mem_biUnion.mpr ⟨(2,2), by decide, ?_⟩
  exact Finset.mem_singleton_self _

end CatProof
open OMA.S_arxiv_2412_13310

namespace CatProof

variable {G H : Ctx} {A B s t : E} {x y f : OMA.S_arxiv_2412_13310.Name}

lemma point_info {v : Cell} (h : Projection K apex T2 (X,.ob) v) :
    v.2 = arc C X ∧ weight cost v.1 = 0 := by
  cases h with
  | @point t p h =>
    refine ⟨rfl,cost_zero _ ?_⟩
    intro he
    have hu : loop ∈ support (p,.arr .ob (.var apex) X) := Finset.mem_union.mpr (.inl he)
    rw [h.2] at hu
    exact (by decide : loop ∉ deps (support (X,.ob)) T2) hu

lemma loop_info {v : Cell} (h : Projection K apex T2 (F,L) v) :
    (∃ a b, v.2 = bigon C X a b ∧ weight cost (bigon C X a b) ≤ 1) ∧ ¬ hit marked v.1 := by
  cases h with
  | @step A s t u L p B q hL hq hB h =>
    obtain ⟨eL,hL⟩ := point_info hL
    obtain ⟨e0,h0⟩ := point_info (hq 0 (by decide))
    have eq : (target 1 (F,arc X X) q 1).1 = binary C X X (q 0).1 F := by
      have eqp : q 0 = ((q 0).1,arc C X) := Prod.ext rfl e0
      exact congrArg (fun z => (OMA.S_arxiv_2412_13310.star 1 0 z (F,arc X X)).1) eqp
    constructor
    · change B = .arr L.2 L.1 (target 1 (F,arc X X) q 1).1 at hB
      rw [eq,eL] at hB
      refine ⟨L.1,binary C X X (q 0).1 F,hB,?_⟩
      unfold bigon
      rw [weight,hL,cost_binary _ h0]
      exact (by decide)
    · rintro ⟨i,hi,he⟩
      change i = tag at he
      subst i
      have hu : tag ∈ support (p,B) := Finset.mem_union.mpr (.inl hi)
      rw [h.2] at hu
      exact (by decide : tag ∉ deps (support (F,arc X X)) T2) hu

theorem refute : ¬ Conjecture := by
  intro h
  have ha : Term G2 (.var tag) A2 := .var (by simp [G2])
  obtain ⟨v,hv⟩ := h _ _ _ _ _ as_cone2 ha
  cases hv with
  | @step A s t u L p B q hL hq hB h =>
    obtain ⟨⟨a,b,e,hw⟩,hn⟩ := loop_info hL
    have hh := invariant h.1 (wf_clean wf_final) cost cost_legal marked red_legal C X a b L.1
      (target 2 (.var tag,A2) q 2).1 (by rw [e] at hB; exact hB) hw
    exact hn (hh.mpr (right_marked q))

end CatProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_13310.main) := by
  exact CatProof.refute
