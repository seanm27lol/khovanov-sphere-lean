import KhovanovSphere.Defs

/-! # Counting the simplices of a complex -/

namespace KhovanovSphere

/-- All `τ < 2 ^ m` that are faces of `σ`. -/
def subfaces (σ : Nat) : Nat → List Nat
  | 0 => [0]
  | m + 1 => if σ.testBit m then subfaces σ m ++ (subfaces σ m).map (2 ^ m + ·) else subfaces σ m

theorem mem_subfaces {σ τ m : Nat} :
    τ ∈ subfaces σ m ↔ τ < 2 ^ m ∧ ∀ i, τ.testBit i = true → σ.testBit i = true := by
  induction m generalizing τ with
  | zero =>
    simp only [subfaces, List.mem_singleton, Nat.pow_zero, Nat.lt_one_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ m ih =>
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have low : τ < 2 ^ m → τ < 2 ^ (m + 1) := by omega
    -- a number with bit `m` clear and below `2 ^ (m + 1)` is below `2 ^ m`
    have clear : τ < 2 ^ (m + 1) → τ.testBit m = false → τ < 2 ^ m := by
      intro h1 h2
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h))
      · rw [← h]; exact h2
    simp only [subfaces]
    split
    · rename_i hm
      simp only [List.mem_append, List.mem_map, ih]
      constructor
      · rintro (h | ⟨ρ, h, rfl⟩)
        · exact ⟨low h.1, h.2⟩
        · refine ⟨by omega, fun i hi => ?_⟩
          rcases Nat.lt_trichotomy i m with h' | h' | h'
          · rw [Nat.testBit_two_pow_add_gt h'] at hi; exact h.2 i hi
          · rw [h']; exact hm
          · have : 2 ^ m + ρ < 2 ^ i :=
              Nat.lt_of_lt_of_le (by omega : 2 ^ m + ρ < 2 ^ (m + 1)) (Nat.pow_le_pow_right (by decide) h')
            rw [Nat.testBit_lt_two_pow this] at hi; cases hi
      · rintro ⟨h1, h2⟩
        cases hb : τ.testBit m with
        | false => exact .inl ⟨clear h1 hb, h2⟩
        | true =>
          have hge : 2 ^ m ≤ τ := Nat.ge_two_pow_of_testBit hb
          refine .inr ⟨τ - 2 ^ m, ⟨by omega, fun i hi => ?_⟩, by omega⟩
          have hi' : i < m := by
            apply Classical.byContradiction; intro h
            have : τ - 2 ^ m < 2 ^ i :=
              Nat.lt_of_lt_of_le (by omega : τ - 2 ^ m < 2 ^ m) (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow this] at hi; cases hi
          apply h2 i
          have e : τ = 2 ^ m + (τ - 2 ^ m) := by omega
          rw [e, Nat.testBit_two_pow_add_gt hi']; exact hi
    · rename_i hm
      rw [ih]
      refine ⟨fun h => ⟨low h.1, h.2⟩, fun h => ⟨clear h.1 ?_, h.2⟩⟩
      cases hb : τ.testBit m with
      | false => rfl
      | true => exact absurd (h.2 m hb) hm

theorem isFaceOf_iff {τ σ : Simplex} :
    IsFaceOf τ σ = true ↔ ∀ i, τ.testBit i = true → σ.testBit i = true := by
  simp only [IsFaceOf, beq_iff_eq]
  constructor
  · intro h i hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : τ.testBit i with
    | false => rfl
    | true => rw [h i hi]; rfl

/-! ## Merge sort that drops duplicates -/

def insertMerge (a : Nat) (rest : List Nat → List Nat) (as : List Nat) : List Nat → List Nat
  | [] => a :: as
  | b :: bs =>
    if a < b then a :: rest (b :: bs)
    else if b < a then b :: insertMerge a rest as bs
    else a :: rest bs

def merge : List Nat → List Nat → List Nat
  | [] => id
  | a :: as => insertMerge a (merge as) as

theorem mem_merge {x : Nat} (u v : List Nat) : x ∈ merge u v ↔ x ∈ u ∨ x ∈ v := by
  induction u generalizing v with
  | nil => simp [merge]
  | cons a as ih =>
    simp only [merge]
    induction v with
    | nil => simp [insertMerge]
    | cons b bs ihb =>
      simp only [insertMerge]
      split
      · simp [ih, or_assoc]
      · split
        · simp only [List.mem_cons, ihb]
          constructor
          · rintro (h | (h | h) | h) <;> simp [h]
          · rintro ((h | h) | h | h) <;> simp [h]
        · have : a = b := by omega
          subst this
          simp only [List.mem_cons, ih]
          constructor
          · rintro (h | h | h) <;> simp [h]
          · rintro ((h | h) | h | h) <;> simp [h]

def mergePairs : List (List Nat) → List (List Nat)
  | u :: v :: l => merge u v :: mergePairs l
  | l => l

theorem mem_mergePairs {x : Nat} : ∀ l : List (List Nat), x ∈ (mergePairs l).flatten ↔ x ∈ l.flatten
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | u :: v :: l => by simp [mergePairs, mem_merge, mem_mergePairs l, or_assoc]

def mergeRounds : Nat → List (List Nat) → List (List Nat)
  | 0, l => l
  | n + 1, l => mergeRounds n (mergePairs l)

theorem mem_mergeRounds {x n : Nat} {l : List (List Nat)} :
    x ∈ (mergeRounds n l).flatten ↔ x ∈ l.flatten := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [mergeRounds, ih, mem_mergePairs]

/-- Strictly increasing. -/
def increasing : List Nat → Bool
  | a :: b :: l => a < b && increasing (b :: l)
  | _ => true

theorem pairwise_of_increasing {l : List Nat} (h : increasing l = true) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have h' := ih h.2
      refine .cons (fun c hc => ?_) h'
      rcases List.mem_cons.1 hc with e | hc
      · rw [e]; exact h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 h').1 c hc)

/-- The simplices with highest vertex `v`, sorted and without repetition, when `S` lists the facets
containing `v`. Here `n` merging rounds have to suffice. -/
def block (n v : Nat) (S : Complex) : List Nat :=
  (mergeRounds n (S.map fun σ => (subfaces σ v).map (2 ^ v + ·))).flatten

theorem mem_block {n v : Nat} {K S : Complex} (hS : ∀ σ, σ ∈ S ↔ σ ∈ K ∧ σ.testBit v) {τ : Nat} :
    τ ∈ block n v S ↔ IsSimplexOf K τ ∧ 2 ^ v ≤ τ ∧ τ < 2 ^ (v + 1) := by
  have hp : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by rw [Nat.pow_succ]; omega
  have pos : 0 < 2 ^ v := Nat.two_pow_pos v
  rw [block, mem_mergeRounds]
  simp only [List.mem_flatten, List.mem_map, IsSimplexOf]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, h⟩
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h
    obtain ⟨hσK, hv⟩ := (hS σ).1 hσ
    have h2 : 2 ^ v + ρ ∈ subfaces σ (v + 1) := by simp only [subfaces, hv, ite_true]; simp [hρ]
    have h3 := mem_subfaces.1 h2
    have h4 := mem_subfaces.1 hρ
    exact ⟨⟨Nat.ne_of_gt (Nat.add_pos_left pos ρ), σ, hσK, isFaceOf_iff.2 h3.2⟩, Nat.le_add_right _ _, h3.1⟩
  · rintro ⟨⟨-, σ, hσ, h⟩, h1, h2⟩
    have hf := isFaceOf_iff.1 h
    have hb : τ.testBit v = true := by
      apply Classical.byContradiction; intro hb
      have : τ < 2 ^ v := by
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        rcases Nat.lt_or_eq_of_le hi with h' | h'
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) h'))
        · rw [← h']; exact Bool.eq_false_iff.2 hb
      omega
    have hm : τ ∈ subfaces σ (v + 1) := mem_subfaces.2 ⟨h2, hf⟩
    simp only [subfaces, hf v hb, ite_true, List.mem_append] at hm
    refine ⟨_, ⟨σ, (hS σ).2 ⟨hσ, hf v hb⟩, rfl⟩, ?_⟩
    rcases hm with hm | hm
    · have := (mem_subfaces.1 hm).1; omega
    · exact hm

/-- One pass that checks that a list increases and counts its entries by number of vertices;
`c` holds the expected numbers for `1, 2, 3, …` vertices. -/
def blockOK (l : List Nat) (c : Nat → Nat) (d : Nat) : Bool :=
  increasing l && (List.range (d + 1)).all fun k => (l.filter fun τ => card τ == k).length == c k

theorem hasFaceCount_of_blocks {n m d k : Nat} {K : Complex} (S : Nat → Complex) (c : Nat → Nat → Nat)
    (hK : ∀ σ ∈ K, σ < 2 ^ m) (hS : ∀ v < m, ∀ σ, σ ∈ S v ↔ σ ∈ K ∧ σ.testBit v)
    (h : ∀ v < m, blockOK (block n v (S v)) (c v) d = true) (hk : k ≤ d) :
    HasFaceCount K k ((List.range m).map fun v => c v k).sum := by
  refine ⟨(List.range m).flatMap fun v => (block n v (S v)).filter fun τ => card τ == k, ?_, ?_, ?_⟩
  · have key : ∀ j ≤ m, ((List.range j).flatMap fun v =>
        (block n v (S v)).filter fun τ => card τ == k).Nodup ∧
        ∀ τ ∈ (List.range j).flatMap fun v => (block n v (S v)).filter fun τ => card τ == k,
          τ < 2 ^ j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hb := h j (by omega)
        simp only [blockOK, Bool.and_eq_true] at hb
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have low : ∀ τ ∈ (block n j (S j)).filter fun τ => card τ == k,
            2 ^ j ≤ τ ∧ τ < 2 ^ (j + 1) := fun τ hτ =>
          ((mem_block (hS j (by omega))).1 (List.mem_filter.1 hτ).1).2
        constructor
        · rw [List.nodup_append]
          refine ⟨h1, ((pairwise_of_increasing hb.1).imp fun h => Nat.ne_of_lt h).sublist
            List.filter_sublist, fun a ha b hb' e => ?_⟩
          exact absurd (h2 a ha) (Nat.not_lt.2 (e ▸ (low b hb').1))
        · intro τ hτ
          rcases List.mem_append.1 hτ with hτ | hτ
          · exact Nat.lt_of_lt_of_le (h2 τ hτ) (Nat.pow_le_pow_right (by decide) (by omega))
          · exact (low τ hτ).2
    exact (key m (Nat.le_refl m)).1
  · intro τ
    simp only [List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      exact ⟨((mem_block (hS v hv)).1 h1).1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : τ < 2 ^ m := by
        obtain ⟨-, σ, hσ, hf⟩ := id h1
        simp only [IsFaceOf, beq_iff_eq] at hf
        exact Nat.lt_of_le_of_lt (hf ▸ Nat.and_le_right) (hK σ hσ)
      have h4 : τ.log2 < m := (Nat.log2_lt h1.1).2 h3
      exact ⟨τ.log2, h4, (mem_block (hS _ h4)).2 ⟨h1, Nat.log2_self_le h1.1, Nat.lt_log2_self⟩, h2⟩
  · rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hb := h v (List.mem_range.1 hv)
    simp only [blockOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hb
    exact hb.2 k (by omega)

end KhovanovSphere
