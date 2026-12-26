import KhovanovSphere.Words

/-! # A checker for simple connectivity -/

namespace KhovanovSphere

open Grp

/-! ## Edge paths -/

theorem EdgePath.trans {K : Complex} {a b c : Nat} (h : EdgePath K a b) (h' : EdgePath K b c) :
    EdgePath K a c := by
  induction h' with
  | refl => exact h
  | step b c σ _ hσ hb hc ih => exact .step a b c σ ih hσ hb hc

theorem EdgePath.symm {K : Complex} {a b : Nat} (h : EdgePath K a b) : EdgePath K b a := by
  induction h with
  | refl => exact .refl _
  | step b c σ _ hσ hb hc ih => exact (EdgePath.step c c b σ (.refl c) hσ hc hb).trans ih

/-- `p` lists the vertices of an edge path, last vertex first, that starts at `r`. -/
def isPath (K : Complex) (r : Nat) : List Nat → Bool
  | [] => false
  | [a] => a == r
  | c :: b :: p => K.any (fun σ => σ.testBit b && σ.testBit c) && isPath K r (b :: p)

theorem edgePath_of_isPath {K : Complex} {r c : Nat} {p : List Nat} (h : isPath K r (c :: p) = true) :
    EdgePath K r c := by
  induction p generalizing c with
  | nil => simp only [isPath, beq_iff_eq] at h; rw [h]; exact .refl _
  | cons b p ih =>
    simp only [isPath, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨σ, hσ, hb, hc⟩, h'⟩ := h
    exact .step _ b c σ (ih h') hσ hb hc

/-! ## Flat labellings -/

section
variable {G : Type} [Grp G] {K : Complex} {g : Nat → Nat → G}

theorem IsFlat.self (hg : IsFlat K g) {σ a : Nat} (hσ : σ ∈ K) (ha : σ.testBit a) : g a a = one :=
  one_of_mul_self (hg σ hσ a a a ha ha ha)

theorem IsFlat.swap (hg : IsFlat K g) {σ a b : Nat} (hσ : σ ∈ K) (ha : σ.testBit a)
    (hb : σ.testBit b) : g b a = inv (g a b) :=
  eq_inv_of_mul (by rw [hg σ hσ a b a ha hb ha, hg.self hσ ha])

/-- The product of the labels along a path that is listed last vertex first. -/
def walk (g : Nat → Nat → G) : List Nat → G
  | c :: b :: p => mul (walk g (b :: p)) (g b c)
  | _ => one

/-- The labelling, moved back to the root along the chosen paths. -/
def based (g : Nat → Nat → G) (path : Nat → List Nat) (a b : Nat) : G :=
  mul (walk g (path a)) (mul (g a b) (inv (walk g (path b))))

theorem based_flat (path : Nat → List Nat) (hg : IsFlat K g) : IsFlat K (based g path) := by
  intro σ hσ a b c ha hb hc
  simp only [based, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (g a b), hg σ hσ a b c ha hb hc]
end

/-! ## The certificate -/

/-- Why an edge `a b` carries its word: it is a step of the tree of paths, it is a chosen generator,
or it closes a triangle over the vertex `z` whose other edges were treated before. -/
inductive Reason where
  | tree
  | gen (i : Nat)
  | over (z : Nat)

structure EdgeInfo where
  rank : Nat
  reason : Reason
  word : List Nat

structure Certificate where
  /-- all vertices are below `bound` -/
  bound : Nat
  root : Nat
  /-- the chosen path from the root to each vertex, last vertex first -/
  path : Nat → List Nat
  /-- the edges that serve as generators -/
  gen : Nat → Nat × Nat
  /-- information on the edge `a b` for `a < b` -/
  edge : Nat → Nat → Option EdgeInfo
  /-- the equational proof -/
  line : Nat → Option Line
  numLines : Nat
  /-- the generators, each with a line that shows it to be trivial -/
  goals : List (Nat × Nat)

variable (C : Certificate)

/-- The word on an oriented edge, provided the rank is below `n`. -/
def Certificate.word (n a b : Nat) : Option (List Nat) :=
  if a < b then
    match C.edge a b with
    | some e => if e.rank < n then some e.word else none
    | none => none
  else if b < a then
    match C.edge b a with
    | some e => if e.rank < n then some (invWord e.word) else none
    | none => none
  else none

/-- Check the edge `a b`; `S` lists the facets containing `a`. -/
def Certificate.edgeOK (S : Complex) (a b : Nat) : Bool :=
  match C.edge a b with
  | none => S.all fun σ => !σ.testBit b
  | some e =>
    e.word.all (fun l => C.goals.any fun q => q.1 == l / 2) &&
    match e.reason with
    | .tree => e.word == [] && S.any (fun σ => σ.testBit b) &&
        ((C.path b == b :: C.path a && (C.path a).head? == some a) ||
         (C.path a == a :: C.path b && (C.path b).head? == some b))
    | .gen i => e.word == [2 * i] && C.gen i == (a, b)
    | .over z => S.any (fun σ => σ.testBit z && σ.testBit b) &&
        match C.word e.rank a z, C.word e.rank z b with
        | some u, some v => e.word == reduceWord (u ++ v)
        | _, _ => false

/-- Check line `n` of the equational proof. -/
def Certificate.lineOK (K : Complex) (n : Nat) : Bool :=
  match C.line n with
  | none => true
  | some (.triangle a b c w) =>
      a < b && b < c && K.any (fun σ => σ.testBit a && σ.testBit b && σ.testBit c) &&
      match C.edge a b, C.edge b c, C.edge a c with
      | some e, some f, some h => w == e.word ++ (f.word ++ invWord h.word)
      | _, _, _ => false
  | some (.rewriting s p q l r) =>
      runPath C.line n p s == some l && runPath C.line n q s == some r

def Certificate.goalOK (q : Nat × Nat) : Bool :=
  q.2 < C.numLines &&
  match C.line q.2 with
  | some e => (e.lhs == [2 * q.1] || e.lhs == [2 * q.1 + 1]) && e.rhs == []
  | none => false

structure Certificate.Valid (K : Complex) : Prop where
  bounded : ∀ σ ∈ K, σ < 2 ^ C.bound
  paths : ∀ v < C.bound, IsSimplexOf K (2 ^ v) → ∃ p, C.path v = v :: p ∧ isPath K C.root (v :: p) = true
  edges : ∀ a < C.bound, ∃ S : Complex, (∀ σ, σ ∈ S ↔ σ ∈ K ∧ σ.testBit a) ∧
    ∀ b < C.bound, a < b → C.edgeOK S a b = true
  lines : ∀ n < C.numLines, C.lineOK K n = true
  goals : ∀ q ∈ C.goals, C.goalOK q = true

section
variable {C} {G : Type} [Grp G] {K : Complex} {g : Nat → Nat → G}

theorem lt_bound (V : C.Valid K) {σ a : Nat} (hσ : σ ∈ K) (ha : σ.testBit a) : a < C.bound := by
  apply Classical.byContradiction
  intro h
  have : σ < 2 ^ a := Nat.lt_of_lt_of_le (V.bounded σ hσ) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow this] at ha
  cases ha

/-- The value of the `i`-th generator. -/
def genValue (C : Certificate) (g : Nat → Nat → G) (i : Nat) : G := based g C.path (C.gen i).1 (C.gen i).2

theorem word_sound (hg : IsFlat K g) {n : Nat}
    (ih : ∀ m < n, ∀ a b e σ, a < b → C.edge a b = some e → e.rank = m → σ ∈ K → σ.testBit a →
      σ.testBit b → based g C.path a b = eval (genValue C g) e.word)
    {a b σ : Nat} {w : List Nat} (hσ : σ ∈ K) (ha : σ.testBit a) (hb : σ.testBit b)
    (h : C.word n a b = some w) : based g C.path a b = eval (genValue C g) w := by
  unfold Certificate.word at h
  split at h
  · rename_i hab
    split at h
    · rename_i e he
      split at h
      · rename_i hr
        cases h
        exact ih e.rank hr a b e σ hab he rfl hσ ha hb
      · cases h
    · cases h
  · split at h
    · rename_i hab
      split at h
      · rename_i e he
        split at h
        · rename_i hr
          cases h
          rw [eval_invWord, ← ih e.rank hr b a e σ hab he rfl hσ hb ha]
          exact (based_flat C.path hg).swap hσ hb ha
        · cases h
      · cases h
    · cases h

theorem edge_sound (V : C.Valid K) (hg : IsFlat K g) (n : Nat) :
    ∀ a b e σ, a < b → C.edge a b = some e → e.rank = n → σ ∈ K → σ.testBit a → σ.testBit b →
      based g C.path a b = eval (genValue C g) e.word := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b e σ hab he hr hσ ha hb
    obtain ⟨S, hS, hE⟩ := V.edges a (lt_bound V hσ ha)
    have h := hE b (lt_bound V hσ hb) hab
    simp only [Certificate.edgeOK, he, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hw, -⟩, h⟩ := h
      rw [hw]
      show _ = one
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨p, hp⟩ : ∃ p, C.path a = a :: p := by
          cases h3 : C.path a with
          | nil => rw [h3] at h2; cases h2
          | cons c p => rw [h3] at h2; cases h2; exact ⟨p, rfl⟩
        have : walk g (C.path b) = mul (walk g (C.path a)) (g a b) := by rw [h1, hp]; rfl
        rw [based, this, ← mul_assoc, mul_inv]
      · obtain ⟨p, hp⟩ : ∃ p, C.path b = b :: p := by
          cases h3 : C.path b with
          | nil => rw [h3] at h2; cases h2
          | cons c p => rw [h3] at h2; cases h2; exact ⟨p, rfl⟩
        have : walk g (C.path a) = mul (walk g (C.path b)) (g b a) := by rw [h1, hp]; rfl
        rw [based, this, hg.swap hσ ha hb, mul_assoc, inv_mul_cancel_left, mul_inv]
    · rename_i i _
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]
      have : (2 * i) / 2 = i := by omega
      simp [eval, evalLetter, mul_one, this, genValue, h.2]
    · rename_i z _
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨⟨τ, hτ, hz, hb'⟩, h⟩ := h
      obtain ⟨hτ, ha'⟩ := (hS τ).1 hτ
      split at h
      · rename_i u v hu hv
        rw [beq_iff_eq] at h
        subst hr
        rw [h, eval_reduceWord, eval_append, ← word_sound hg ih hτ ha' hz hu,
          ← word_sound hg ih hτ hz hb' hv]
        exact (based_flat C.path hg τ hτ a z b ha' hz hb').symm
      · cases h

theorem line_sound (V : C.Valid K) (hg : IsFlat K g) (n : Nat) :
    n < C.numLines → ∀ e, C.line n = some e →
      eval (genValue C g) e.lhs = eval (genValue C g) e.rhs := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn e he
    have h := V.lines n hn
    unfold Certificate.lineOK at h
    rw [he] at h
    cases e with
    | triangle a b c w =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨⟨⟨hab, hbc⟩, σ, hσ, ⟨ha, hb⟩, hc⟩, h⟩ := h
      split at h
      · rename_i e f k h1 h2 h3
        rw [beq_iff_eq] at h
        have e1 := edge_sound V hg _ a b e σ hab h1 rfl hσ ha hb
        have e2 := edge_sound V hg _ b c f σ hbc h2 rfl hσ hb hc
        have e3 := edge_sound V hg _ a c k σ (Nat.lt_trans hab hbc) h3 rfl hσ ha hc
        show eval _ w = one
        rw [h, eval_append, eval_append, eval_invWord, ← e1, ← e2, ← e3, ← mul_assoc,
          based_flat C.path hg σ hσ a b c ha hb hc, mul_inv]
      · cases h
    | rewriting s p q l r =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ih' : ∀ k < n, ∀ e, C.line k = some e →
          eval (genValue C g) e.lhs = eval (genValue C g) e.rhs :=
        fun k hk e he => ih k hk (Nat.lt_trans hk hn) e he
      exact (eval_runPath _ C.line ih' h.1).symm.trans (eval_runPath _ C.line ih' h.2)

theorem gen_trivial (V : C.Valid K) (hg : IsFlat K g) {q : Nat × Nat} (hq : q ∈ C.goals) :
    genValue C g q.1 = one := by
  have h := V.goals q hq
  simp only [Certificate.goalOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have s := line_sound V hg _ hn e he
    rw [h.2] at s
    have h1 : (2 * q.1) / 2 = q.1 := by omega
    have h2 : (2 * q.1 + 1) / 2 = q.1 := by omega
    have h3 : (2 * q.1 + 1) % 2 ≠ 0 := by omega
    rcases h.1 with h | h
    · rw [h] at s
      simpa [eval, evalLetter, mul_one, h1] using s
    · rw [h] at s
      simp [eval, evalLetter, mul_one, h2] at s
      rw [← inv_inv (genValue C g q.1), s, inv_one]
  · cases h

theorem based_trivial (V : C.Valid K) (hg : IsFlat K g) {σ a b : Nat} (hσ : σ ∈ K)
    (ha : σ.testBit a) (hb : σ.testBit b) (hab : a < b) : based g C.path a b = one := by
  obtain ⟨S, hS, hE⟩ := V.edges a (lt_bound V hσ ha)
  have h := hE b (lt_bound V hσ hb) hab
  unfold Certificate.edgeOK at h
  split at h
  · rw [List.all_eq_true] at h
    have := h σ ((hS σ).2 ⟨hσ, ha⟩)
    rw [hb] at this; cases this
  · rename_i e he
    rw [edge_sound V hg _ a b e σ hab he rfl hσ ha hb]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    refine eval_eq_one _ fun l hl => ?_
    obtain ⟨q, hq, e⟩ := h.1 l hl
    rw [← e]; exact gen_trivial V hg hq

theorem eq_of_based {a b : Nat} (path : Nat → List Nat) (h : based g path a b = one) :
    g a b = mul (inv (walk g (path a))) (walk g (path b)) := by
  have := inv_mul_cancel_left (walk g (path a)) (mul (g a b) (inv (walk g (path b))))
  rw [show mul (walk g (path a)) (mul (g a b) (inv (walk g (path b)))) = one from h, mul_one] at this
  rw [this, mul_assoc, inv_mul, mul_one]
end

/-- A valid certificate proves simple connectivity. -/
theorem Certificate.Valid.isSimplyConnected {C : Certificate} {K : Complex} (V : C.Valid K) :
    IsSimplyConnected K := by
  constructor
  · have key : ∀ a, IsSimplexOf K (2 ^ a) → EdgePath K C.root a := by
      intro a ha
      obtain ⟨-, σ, hσ, h⟩ := id ha
      have ht : σ.testBit a := by
        simp only [IsFaceOf, beq_iff_eq] at h
        have := congrArg (·.testBit a) h
        simpa using this
      obtain ⟨p, -, hp⟩ := V.paths a (lt_bound V hσ ht) ha
      exact edgePath_of_isPath hp
    intro a b ha hb
    exact (key a ha).symm.trans (key b hb)
  · intro G _ g hg
    refine ⟨fun v => walk g (C.path v), fun σ hσ a b ha hb => eq_of_based C.path ?_⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact based_trivial V hg hσ ha hb h
    · subst h; exact (based_flat C.path hg).self hσ ha
    · rw [(based_flat C.path hg).swap hσ hb ha, based_trivial V hg hσ hb ha h, inv_one]

end KhovanovSphere
