import Bridge.Statement

/-!
# Bistellar flips do not change the polyhedron

`FlipsTo d K L` says that bistellar flips turn `K` into `L`. Two things are proved about it: `K` is a
PL sphere if `L` is one, and (for `d = 4`) the polyhedra of `K` and `L` are homeomorphic.
-/

open KhovanovSphere

namespace Bridge

/-- Bistellar flips turn `K` into `L`, up to the order in which the facets are listed. -/
inductive FlipsTo (d : ℕ) : KhovanovSphere.Complex → KhovanovSphere.Complex → Prop
  | perm (K L : KhovanovSphere.Complex) (h : K.Perm L) : FlipsTo d K L
  | flip (K L N : KhovanovSphere.Complex) (A B : Simplex) (h : Flip d K L A B) (r : FlipsTo d L N) :
      FlipsTo d K N

theorem isSphere_of_perm {d : ℕ} {K L : KhovanovSphere.Complex} (h : K.Perm L) (s : IsSphere d L) :
    IsSphere d K := by
  cases s with
  | simplexBoundary _ σ size p => exact .simplexBoundary K σ size (h.trans p)
  | flip _ N A B f s =>
    exact .flip K N A B
      { f with
        star := (h.filter _).trans f.star
        fresh := fun σ m => f.fresh σ (h.subset m)
        result := f.result.trans ((h.symm.filter _).append_right _) } s

/-- If flips turn `K` into a PL sphere, then `K` is a PL sphere. -/
theorem FlipsTo.isSphere {d : ℕ} {K L : KhovanovSphere.Complex} (h : FlipsTo d K L) (s : IsSphere d L) :
    IsSphere d K := by
  induction h with
  | perm K L p => exact isSphere_of_perm p s
  | flip K L N A B f _ ih => exact .flip K L A B f (ih s)

/-! ### Vertices as finite sets -/

/-- the vertices of a simplex, as a finite set -/
def verts (σ : Simplex) : Finset ℕ := (vertices σ).toFinset

theorem mem_vertices {σ : Simplex} {v : ℕ} : v ∈ vertices σ ↔ σ.testBit v = true := by
  unfold vertices
  rw [List.mem_filter, List.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have : 2 ^ v ≤ σ := Nat.ge_two_pow_of_testBit h
  have h0 : σ ≠ 0 := by rintro rfl; simp at h
  exact Nat.lt_succ_of_le ((Nat.le_log2 h0).2 this)

theorem nodup_vertices (σ : Simplex) : (vertices σ).Nodup := List.nodup_range.filter _

@[simp] theorem mem_verts {σ : Simplex} {v : ℕ} : v ∈ verts σ ↔ σ.testBit v = true := by
  rw [verts, List.mem_toFinset, mem_vertices]

theorem card_verts (σ : Simplex) : (verts σ).card = card σ :=
  List.toFinset_card_of_nodup (nodup_vertices σ)

/-- Points of the closed simplex `S`: nonnegative coordinates of sum 1, zero outside `S`. -/
def closedSimplex (S : Finset ℕ) : Set (ℕ → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ S, x v = 0) ∧ ∑ v ∈ S, x v = 1}

theorem facet_eq_closedSimplex {σ : Simplex} (h : card σ = 5) :
    {x | ∃ t ∈ solidSimplex, facetPoint σ t = x} = closedSimplex (verts σ) := by
  have nd := nodup_vertices σ
  have len : (vertices σ).length = 5 := h
  have hv : verts σ = (vertices σ).toFinset := rfl
  unfold facetPoint
  rw [hv]
  generalize vertices σ = l at nd len ⊢
  match l, len with
  | [a, b, c, d, e], _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at nd
    obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := nd
    ext x
    simp only [Set.mem_ofPred_eq, closedSimplex, solidSimplex]
    have sum_eq (y : ℕ → ℝ) : ∑ v ∈ [a, b, c, d, e].toFinset, y v = y a + (y b + (y c + (y d + y e))) := by
      simp [Finset.sum_insert, ab, ac, ad, ae, bc, bd, be, cd, ce, de]
    rw [sum_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have b0 := ht 0; have b1 := ht 1; have b2 := ht 2; have b3 := ht 3; have b4 := ht 4
      have total : bary t 0 + (bary t 1 + (bary t 2 + (bary t 3 + bary t 4))) = 1 := by
        simp only [bary, Fin.cons_zero, Fin.sum_univ_four]
        have e1 : (Fin.cons (1 - (t 0 + t 1 + t 2 + t 3)) t : Fin 5 → ℝ) 1 = t 0 := rfl
        have e2 : (Fin.cons (1 - (t 0 + t 1 + t 2 + t 3)) t : Fin 5 → ℝ) 2 = t 1 := rfl
        have e3 : (Fin.cons (1 - (t 0 + t 1 + t 2 + t 3)) t : Fin 5 → ℝ) 3 = t 2 := rfl
        have e4 : (Fin.cons (1 - (t 0 + t 1 + t 2 + t 3)) t : Fin 5 → ℝ) 4 = t 3 := rfl
        rw [e1, e2, e3, e4]; ring
      refine ⟨fun v => Finset.sum_nonneg fun i _ => ?_, fun v hv => ?_, ?_⟩
      · split
        · exact ht i
        · exact le_rfl
      · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := hv
        simp [Fin.sum_univ_five, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]
      · simp only [Fin.sum_univ_five]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        simp [ab, ac, ad, ae, bc, bd, be, cd, ce, de, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm ae,
          Ne.symm bc, Ne.symm bd, Ne.symm be, Ne.symm cd, Ne.symm ce, Ne.symm de]
        linarith
    · rintro ⟨pos, supp, one⟩
      refine ⟨WithLp.toLp 2 ![x b, x c, x d, x e], ?_, ?_⟩
      · have b0 : bary (WithLp.toLp 2 ![x b, x c, x d, x e]) = ![x a, x b, x c, x d, x e] := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [bary, Fin.cons_zero, Fin.sum_univ_four]
            simp; linarith
          · simp only [bary, Fin.cons_succ]; rfl
        intro i
        rw [b0]
        fin_cases i <;> simp [pos]
      · have b0 : bary (WithLp.toLp 2 ![x b, x c, x d, x e]) = ![x a, x b, x c, x d, x e] := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [bary, Fin.cons_zero, Fin.sum_univ_four]
            simp; linarith
          · simp only [bary, Fin.cons_succ]; rfl
        funext v
        rw [b0, Fin.sum_univ_five]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        by_cases va : a = v
        · subst va; simp [Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm ae]
        by_cases vb : b = v
        · subst vb; simp [ab, Ne.symm bc, Ne.symm bd, Ne.symm be]
        by_cases vc : c = v
        · subst vc; simp [ac, bc, Ne.symm cd, Ne.symm ce]
        by_cases vd : d = v
        · subst vd; simp [ad, bd, cd, Ne.symm de]
        by_cases ve : e = v
        · subst ve; simp [ae, be, ce, de]
        have : x v = 0 := supp v (by simp [Ne.symm va, Ne.symm vb, Ne.symm vc, Ne.symm vd, Ne.symm ve])
        simp [va, vb, vc, vd, ve, this]

theorem mem_polyhedron {K : KhovanovSphere.Complex} (pure : ∀ σ ∈ K, card σ = 5) {x : ℕ → ℝ} :
    x ∈ Polyhedron K ↔ ∃ σ ∈ K, x ∈ closedSimplex (verts σ) := by
  constructor
  · rintro ⟨σ, m, t⟩
    exact ⟨σ, m, (facet_eq_closedSimplex (pure σ m)).subset t⟩
  · rintro ⟨σ, m, t⟩
    exact ⟨σ, m, (facet_eq_closedSimplex (pure σ m)).superset t⟩

/-! ### The homeomorphism of a flip -/

/-- the smallest coordinate of `x` on the nonempty set `A` -/
noncomputable def least (A : Finset ℕ) (hA : A.Nonempty) (x : ℕ → ℝ) : ℝ := A.inf' hA x

/-- Move the smallest `A`-coordinate of `x` over to `B`. This exchanges `A * ∂B` with `∂A * B`, and does
nothing to points with a zero coordinate in `A`. -/
noncomputable def shift (A B : Finset ℕ) (hA : A.Nonempty) (x : ℕ → ℝ) : ℕ → ℝ := fun v =>
  x v - (if v ∈ A then least A hA x else 0) +
    (if v ∈ B then least A hA x * (A.card / B.card) else 0)

theorem continuous_least (A : Finset ℕ) (hA : A.Nonempty) : Continuous (least A hA) :=
  Continuous.finset_inf'_apply hA fun i _ => continuous_apply i

theorem continuous_shift (A B : Finset ℕ) (hA : A.Nonempty) : Continuous (shift A B hA) := by
  refine continuous_pi fun v => ((continuous_apply v).sub ?_).add ?_
  · split
    · exact continuous_least A hA
    · exact continuous_const
  · split
    · exact (continuous_least A hA).mul continuous_const
    · exact continuous_const

theorem least_le {A : Finset ℕ} {hA : A.Nonempty} {x : ℕ → ℝ} {v : ℕ} (h : v ∈ A) :
    least A hA x ≤ x v := Finset.inf'_le _ h

theorem exists_least {A : Finset ℕ} (hA : A.Nonempty) (x : ℕ → ℝ) : ∃ a ∈ A, x a = least A hA x :=
  let ⟨a, m, h⟩ := Finset.exists_mem_eq_inf' hA x
  ⟨a, m, h.symm⟩

theorem shift_of_least_eq_zero {A B : Finset ℕ} {hA : A.Nonempty} {x : ℕ → ℝ} (h : least A hA x = 0) :
    shift A B hA x = x := by
  funext v; simp [shift, h]

theorem least_eq_zero {A : Finset ℕ} {hA : A.Nonempty} {x : ℕ → ℝ} (pos : ∀ v, 0 ≤ x v) {a : ℕ}
    (m : a ∈ A) (h : x a = 0) : least A hA x = 0 :=
  le_antisymm (h ▸ least_le m) (Finset.le_inf' hA _ fun v _ => pos v)

/-- What a flip does, in terms of sets of vertices. -/
structure FlipSets (K L : Set (Finset ℕ)) (A B : Finset ℕ) : Prop where
  disjoint : Disjoint A B
  keep : ∀ σ ∈ K, ¬ A ⊆ σ → σ ∈ L
  star : ∀ σ ∈ K, A ⊆ σ → σ ⊆ A ∪ B
  fresh : ∀ σ ∈ K, ¬ B ⊆ σ
  new : ∀ a ∈ A, (A ∪ B).erase a ∈ L

theorem shift_mem {K L : Set (Finset ℕ)} {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (f : FlipSets K L A B) {x : ℕ → ℝ} (hx : ∃ σ ∈ K, x ∈ closedSimplex σ) :
    ∃ τ ∈ L, shift A B hA x ∈ closedSimplex τ := by
  obtain ⟨σ, m, pos, supp, one⟩ := hx
  by_cases sub : A ⊆ σ
  · obtain ⟨a, ha, e⟩ := exists_least hA x
    refine ⟨_, f.new a ha, ?_, ?_, ?_⟩
    · intro v
      have l0 : 0 ≤ least A hA x := e ▸ pos a
      unfold shift
      have h1 : 0 ≤ x v - (if v ∈ A then least A hA x else 0) := by
        split
        · exact sub_nonneg.2 (least_le ‹_›)
        · simpa using pos v
      have h2 : (0 : ℝ) ≤ if v ∈ B then least A hA x * (A.card / B.card) else 0 := by
        split <;> positivity
      linarith
    · intro v hv
      by_cases va : v = a
      · subst va
        have : v ∉ B := Finset.disjoint_left.1 f.disjoint ha
        simp [shift, ha, this, e]
      · have : v ∉ A ∪ B := fun h => hv (Finset.mem_erase.2 ⟨va, h⟩)
        have h0 : x v = 0 := supp v fun h => this (f.star σ m sub h)
        simp only [Finset.mem_union, not_or] at this
        simp [shift, this.1, this.2, h0]
    · have ha' : a ∈ A ∪ B := Finset.mem_union_left _ ha
      have za : shift A B hA x a = 0 := by
        have : a ∉ B := Finset.disjoint_left.1 f.disjoint ha
        simp [shift, ha, this, e]
      have s1 : ∑ v ∈ (A ∪ B).erase a, shift A B hA x v = ∑ v ∈ A ∪ B, shift A B hA x v := by
        rw [← Finset.add_sum_erase _ _ ha', za, zero_add]
      have s2 : ∑ v ∈ A ∪ B, x v = 1 := by
        rw [← one]
        exact (Finset.sum_subset (f.star σ m sub) fun v _ h => supp v h).symm
      have cB : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.card_pos.ne'
      rw [s1]
      unfold shift
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, s2, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 Finset.subset_union_left, Finset.inter_eq_right.2 Finset.subset_union_right]
      simp only [nsmul_eq_mul]
      field_simp
      ring
  · obtain ⟨a, ha, h⟩ := Finset.not_subset.1 sub
    rw [shift_of_least_eq_zero (least_eq_zero pos ha (supp a h))]
    exact ⟨σ, f.keep σ m sub, pos, supp, one⟩

theorem shift_shift {K L : Set (Finset ℕ)} {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (f : FlipSets K L A B) {x : ℕ → ℝ} (hx : ∃ σ ∈ K, x ∈ closedSimplex σ) :
    shift B A hB (shift A B hA x) = x := by
  obtain ⟨σ, m, pos, supp, one⟩ := hx
  obtain ⟨b, hb, h⟩ := Finset.not_subset.1 (f.fresh σ m)
  have zB : least B hB x = 0 := least_eq_zero pos hb (supp b h)
  have cA : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.card_pos.ne'
  have cB : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.card_pos.ne'
  have onB : ∀ v ∈ B, shift A B hA x v = x v + least A hA x * (A.card / B.card) := by
    intro v hv
    have : v ∉ A := Finset.disjoint_right.1 f.disjoint hv
    simp [shift, hv, this]
  have l : least B hB (shift A B hA x) = least A hA x * (A.card / B.card) := by
    obtain ⟨b', hb', e⟩ := exists_least hB (shift A B hA x)
    apply le_antisymm
    · obtain ⟨c, hc, e'⟩ := exists_least hB x
      have := least_le (hA := hB) (x := shift A B hA x) hc
      rw [onB c hc, e', zB, zero_add] at this
      exact this
    · rw [← e, onB b' hb']
      linarith [pos b']
  funext v
  by_cases va : v ∈ A
  · have vb : v ∉ B := Finset.disjoint_left.1 f.disjoint va
    have : shift A B hA x v = x v - least A hA x := by simp [shift, va, vb]
    rw [shift, l, this, ite_eq_right vb, ite_eq_left va]
    field_simp
    ring
  · by_cases vb : v ∈ B
    · rw [shift, l, onB v vb, ite_eq_left vb, ite_eq_right va]
      ring
    · simp [shift, va, vb]

/-- Points of a set of closed simplices. -/
def realization (K : Set (Finset ℕ)) : Set (ℕ → ℝ) := {x | ∃ σ ∈ K, x ∈ closedSimplex σ}

noncomputable def flipHomeomorph {K L : Set (Finset ℕ)} {A B : Finset ℕ} (hA : A.Nonempty)
    (hB : B.Nonempty) (f : FlipSets K L A B) (g : FlipSets L K B A) :
    realization K ≃ₜ realization L where
  toFun x := ⟨shift A B hA x, shift_mem hA hB f x.2⟩
  invFun y := ⟨shift B A hB y, shift_mem hB hA g y.2⟩
  left_inv x := Subtype.ext (shift_shift hA hB f x.2)
  right_inv y := Subtype.ext (shift_shift hB hA g y.2)
  continuous_toFun := ((continuous_shift A B hA).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shift B A hB).comp continuous_subtype_val).subtype_mk _

/-! ### Flips of complexes -/

/-- the facets of `K`, as sets of vertices -/
def facetSets (K : KhovanovSphere.Complex) : Set (Finset ℕ) := {S | ∃ σ ∈ K, verts σ = S}

theorem isFaceOf_iff {τ σ : Simplex} : IsFaceOf τ σ = true ↔ verts τ ⊆ verts σ := by
  unfold IsFaceOf
  rw [beq_iff_eq]
  constructor
  · intro h v hv
    rw [mem_verts] at hv ⊢
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hv
    exact hv.2
  · intro h
    refine Nat.eq_of_testBit_eq fun v => ?_
    rw [Nat.testBit_and]
    cases hv : τ.testBit v with
    | false => rfl
    | true => rw [mem_verts.1 (h (mem_verts.2 hv))]; rfl

theorem disjoint_verts {A B : Simplex} (h : A &&& B = 0) : Disjoint (verts A) (verts B) := by
  rw [Finset.disjoint_left]
  intro v ha hb
  rw [mem_verts] at ha hb
  have : (A &&& B).testBit v = true := by rw [Nat.testBit_and, ha, hb]; rfl
  rw [h, Nat.zero_testBit] at this
  exact absurd this (by decide)

theorem verts_erase {A B : Simplex} {b : ℕ} (h : b ∈ verts A ∪ verts B) :
    verts ((A ||| B) ^^^ 2 ^ b) = (verts A ∪ verts B).erase b := by
  ext v
  rw [mem_verts, Finset.mem_erase, Finset.mem_union, mem_verts, mem_verts, Nat.testBit_xor,
    Nat.testBit_or, Nat.testBit_two_pow]
  rw [Finset.mem_union, mem_verts, mem_verts] at h
  by_cases e : v = b
  · subst e
    rcases h with h | h <;> simp [h]
  · have : (decide (b = v)) = false := decide_eq_false (Ne.symm e)
    simp [this, e]

theorem mem_joinBoundary {A B σ : Simplex} :
    σ ∈ joinBoundary A B ↔ ∃ b ∈ verts B, (A ||| B) ^^^ 2 ^ b = σ := by
  unfold joinBoundary verts
  simp

theorem nonempty_verts {A : Simplex} (h : A ≠ 0) : (verts A).Nonempty := by
  obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero h
  exact ⟨v, mem_verts.2 hv⟩

section

variable {d : ℕ} {K L : KhovanovSphere.Complex} {A B : Simplex}

theorem mem_of_flip (f : Flip d K L A B) {σ : Simplex} :
    σ ∈ L ↔ (σ ∈ K ∧ IsFaceOf A σ = false) ∨ σ ∈ joinBoundary B A := by
  rw [f.result.mem_iff, List.mem_append, List.mem_filter]
  simp

theorem mem_star_of_flip (f : Flip d K L A B) {σ : Simplex} :
    (σ ∈ K ∧ IsFaceOf A σ = true) ↔ σ ∈ joinBoundary A B := by
  rw [← f.star.mem_iff, List.mem_filter]

theorem flipSets_of_flip (f : Flip d K L A B) : FlipSets (facetSets K) (facetSets L) (verts A) (verts B) where
  disjoint := disjoint_verts f.disjoint
  keep := by
    rintro _ ⟨σ, m, rfl⟩ h
    refine ⟨σ, (mem_of_flip f).2 (.inl ⟨m, ?_⟩), rfl⟩
    exact Bool.eq_false_iff.2 fun e => h (isFaceOf_iff.1 e)
  star := by
    rintro _ ⟨σ, m, rfl⟩ h
    obtain ⟨b, hb, rfl⟩ := mem_joinBoundary.1 ((mem_star_of_flip f).1 ⟨m, isFaceOf_iff.2 h⟩)
    rw [verts_erase (Finset.mem_union_right _ hb)]
    exact Finset.erase_subset _ _
  fresh := by
    rintro _ ⟨σ, m, rfl⟩ h
    rw [← isFaceOf_iff, f.fresh σ m] at h
    exact absurd h (by decide)
  new := by
    intro a ha
    refine ⟨_, (mem_of_flip f).2 (.inr (mem_joinBoundary.2 ⟨a, ha, rfl⟩)), ?_⟩
    rw [verts_erase (Finset.mem_union_right _ ha), Finset.union_comm]

theorem flipSets_of_flip_symm (f : Flip d K L A B) :
    FlipSets (facetSets L) (facetSets K) (verts B) (verts A) where
  disjoint := (disjoint_verts f.disjoint).symm
  keep := by
    rintro _ ⟨σ, m, rfl⟩ h
    rcases (mem_of_flip f).1 m with m | m
    · exact ⟨σ, m.1, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := mem_joinBoundary.1 m
      refine absurd ?_ h
      rw [verts_erase (Finset.mem_union_right _ ha)]
      intro v hv
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_union_left _ hv⟩
      rintro rfl
      exact Finset.disjoint_left.1 (disjoint_verts f.disjoint) ha hv
  star := by
    rintro _ ⟨σ, m, rfl⟩ h
    rcases (mem_of_flip f).1 m with m | m
    · rw [← isFaceOf_iff, f.fresh σ m.1] at h
      exact absurd h (by decide)
    · obtain ⟨a, ha, rfl⟩ := mem_joinBoundary.1 m
      rw [verts_erase (Finset.mem_union_right _ ha)]
      exact Finset.erase_subset _ _
  fresh := by
    rintro _ ⟨σ, m, rfl⟩ h
    rcases (mem_of_flip f).1 m with m | m
    · rw [← isFaceOf_iff, m.2] at h
      exact absurd h (by decide)
    · obtain ⟨a, ha, rfl⟩ := mem_joinBoundary.1 m
      rw [verts_erase (Finset.mem_union_right _ ha)] at h
      exact Finset.notMem_erase _ _ (h ha)
  new := by
    intro b hb
    refine ⟨_, ((mem_star_of_flip f).2 (mem_joinBoundary.2 ⟨b, hb, rfl⟩)).1, ?_⟩
    rw [verts_erase (Finset.mem_union_right _ hb), Finset.union_comm]

/-- After a flip all facets still have `d + 1` vertices. -/
theorem pure_of_flip (f : Flip d K L A B) (pure : ∀ σ ∈ K, card σ = d + 1) : ∀ σ ∈ L, card σ = d + 1 := by
  intro σ m
  rcases (mem_of_flip f).1 m with m | m
  · exact pure σ m.1
  · obtain ⟨a, ha, rfl⟩ := mem_joinBoundary.1 m
    have ha' := Finset.mem_union_right (verts B) ha
    rw [← card_verts, verts_erase ha', Finset.card_erase_of_mem ha',
      Finset.card_union_of_disjoint (disjoint_verts f.disjoint).symm, card_verts, card_verts]
    have := f.size
    omega

end

theorem polyhedron_eq {K : KhovanovSphere.Complex} (pure : ∀ σ ∈ K, card σ = 5) :
    Polyhedron K = realization (facetSets K) := by
  ext x
  rw [mem_polyhedron pure]
  constructor
  · rintro ⟨σ, m, h⟩; exact ⟨_, ⟨σ, m, rfl⟩, h⟩
  · rintro ⟨_, ⟨σ, m, rfl⟩, h⟩; exact ⟨σ, m, h⟩

/-- **Flips do not change the polyhedron, up to homeomorphism.** -/
theorem FlipsTo.homeomorph {K L : KhovanovSphere.Complex} (h : FlipsTo 4 K L)
    (pure : ∀ σ ∈ K, card σ = 5) : Nonempty (Polyhedron K ≃ₜ Polyhedron L) := by
  induction h with
  | perm K L p =>
    have : Polyhedron K = Polyhedron L := by
      unfold Polyhedron
      simp only [p.mem_iff]
    exact ⟨Homeomorph.setCongr this⟩
  | flip K L N A B f _ ih =>
    have pL := pure_of_flip f pure
    obtain ⟨e⟩ := ih pL
    refine ⟨((Homeomorph.setCongr (polyhedron_eq pure)).trans ?_).trans
      ((Homeomorph.setCongr (polyhedron_eq pL).symm).trans e)⟩
    exact flipHomeomorph (nonempty_verts f.nonempty_left) (nonempty_verts f.nonempty_right)
      (flipSets_of_flip f) (flipSets_of_flip_symm f)

end Bridge
