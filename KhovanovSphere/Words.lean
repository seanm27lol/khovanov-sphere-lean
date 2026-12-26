import KhovanovSphere.Defs

/-! # Words in a group, and a checker for equational proofs

A letter is a natural number: `2 * i` stands for the generator `x i` and `2 * i + 1` for its inverse. -/

namespace KhovanovSphere

namespace Grp
variable {G : Type} [Grp G]

theorem inv_mul_cancel_left (a b : G) : mul (inv a) (mul a b) = b := by
  rw [← mul_assoc, inv_mul, one_mul]

theorem mul_inv_cancel_left (a b : G) : mul a (mul (inv a) b) = b := by
  rw [← mul_assoc, mul_inv, one_mul]

theorem eq_inv_of_mul {a b : G} (h : mul a b = one) : b = inv a := by
  rw [← inv_mul_cancel_left a b, h, mul_one]

theorem inv_inv (a : G) : inv (inv a) = a := (eq_inv_of_mul (inv_mul a)).symm

theorem inv_one : inv (one : G) = one := (eq_inv_of_mul (one_mul one)).symm

theorem mul_inv_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  refine (eq_inv_of_mul ?_).symm
  rw [mul_assoc, mul_inv_cancel_left, mul_inv]

theorem one_of_mul_self {a : G} (h : mul a a = a) : a = one := by
  have := inv_mul_cancel_left a a
  rw [h, inv_mul] at this
  exact this.symm

end Grp

open Grp

/-- The inverse letter. -/
def flipLetter (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

variable {G : Type} [Grp G] (x : Nat → G)

def evalLetter (l : Nat) : G := if l % 2 = 0 then x (l / 2) else inv (x (l / 2))

def eval : List Nat → G
  | [] => one
  | l :: w => mul (evalLetter x l) (eval w)

theorem evalLetter_flip (l : Nat) : evalLetter x (flipLetter l) = inv (evalLetter x l) := by
  unfold evalLetter flipLetter
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 ≠ 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2, inv_inv]

theorem eval_append (u v : List Nat) : eval x (u ++ v) = mul (eval x u) (eval x v) := by
  induction u with
  | nil => simp [eval, one_mul]
  | cons l u ih => simp [eval, ih, mul_assoc]

/-- The formal inverse of a word. -/
def invWord : List Nat → List Nat
  | [] => []
  | l :: w => invWord w ++ [flipLetter l]

theorem eval_invWord (w : List Nat) : eval x (invWord w) = inv (eval x w) := by
  induction w with
  | nil => simp [invWord, eval, inv_one]
  | cons l w ih => simp [invWord, eval, eval_append, ih, evalLetter_flip, mul_one, mul_inv_rev]

/-- Put a letter in front of a word, cancelling if possible. -/
def push (l : Nat) : List Nat → List Nat
  | [] => [l]
  | m :: w => if m == flipLetter l then w else l :: m :: w

theorem eval_push (l : Nat) (w : List Nat) : eval x (push l w) = mul (evalLetter x l) (eval x w) := by
  cases w with
  | nil => rfl
  | cons m w =>
    simp only [push]
    split
    · rename_i h
      rw [beq_iff_eq] at h
      simp [eval, h, evalLetter_flip, mul_inv_cancel_left]
    · rfl

/-- Free reduction. -/
def reduceWord (w : List Nat) : List Nat := w.foldr push []

theorem eval_reduceWord (w : List Nat) : eval x (reduceWord w) = eval x w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    show eval x (push l (reduceWord w)) = _
    rw [eval_push, ih]; rfl

theorem eval_eq_one {w : List Nat} (h : ∀ l ∈ w, x (l / 2) = one) : eval x w = one := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have h1 : evalLetter x l = one := by
      unfold evalLetter; split <;> simp [h l (by simp), inv_one]
    simp [eval, h1, ih fun m hm => h m (by simp [hm]), one_mul]

/-- Cancel the two letters at position `i`. -/
def cancelAt : Nat → List Nat → Option (List Nat)
  | 0, l :: m :: w => if m == flipLetter l then some w else none
  | i + 1, l :: w => (cancelAt i w).map (l :: ·)
  | _, _ => none

theorem eval_cancelAt {i : Nat} {w v : List Nat} (h : cancelAt i w = some v) : eval x w = eval x v := by
  induction i generalizing w v with
  | zero =>
    match w, h with
    | l :: m :: w, h =>
      simp only [cancelAt] at h
      split at h
      · rename_i e
        rw [beq_iff_eq] at e
        cases h
        simp [eval, e, evalLetter_flip, mul_inv_cancel_left]
      · cases h
  | succ i ih =>
    match w, h with
    | l :: w, h =>
      simp only [cancelAt, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      simp [eval, ih hu]

/-- Remove a prefix. -/
def stripPrefix : List Nat → List Nat → Option (List Nat)
  | [], w => some w
  | l :: u, m :: w => if l == m then stripPrefix u w else none
  | _ :: _, [] => none

theorem stripPrefix_eq {u w v : List Nat} (h : stripPrefix u w = some v) : w = u ++ v := by
  induction u generalizing w with
  | nil => simpa [stripPrefix] using h
  | cons l u ih =>
    match w, h with
    | m :: w, h =>
      simp only [stripPrefix] at h
      split at h
      · rename_i e
        rw [beq_iff_eq] at e
        simp [e, ih h]
      · cases h

/-- Replace `l` by `r` at position `i`. -/
def replaceAt (l r : List Nat) : Nat → List Nat → Option (List Nat)
  | 0, w => (stripPrefix l w).map (r ++ ·)
  | i + 1, m :: w => (replaceAt l r i w).map (m :: ·)
  | _ + 1, [] => none

theorem eval_replaceAt {l r : List Nat} (e : eval x l = eval x r) {i : Nat} {w v : List Nat}
    (h : replaceAt l r i w = some v) : eval x w = eval x v := by
  induction i generalizing w v with
  | zero =>
    simp only [replaceAt, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp [stripPrefix_eq hu, eval_append, e]
  | succ i ih =>
    match w, h with
    | m :: w, h =>
      simp only [replaceAt, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      simp [eval, ih hu]

/-- One line of an equational proof, with conclusion `lhs = rhs`. Either `lhs` is the word read
around a triangle `a b c`, or both sides come from a word `start` by rewriting. A rewriting step
`(k, i)` applies the earlier line `k` at position `i`, or cancels there if `k = 0`. -/
inductive Line where
  | triangle (a b c : Nat) (lhs : List Nat)
  | rewriting (start : List Nat) (toLhs toRhs : List (Nat × Nat)) (lhs rhs : List Nat)

def Line.lhs : Line → List Nat
  | triangle _ _ _ l => l
  | rewriting _ _ _ l _ => l

def Line.rhs : Line → List Nat
  | triangle _ _ _ _ => []
  | rewriting _ _ _ _ r => r

variable (D : Nat → Option Line)

def runPath (n : Nat) : List (Nat × Nat) → List Nat → Option (List Nat)
  | [], w => some w
  | (k, i) :: p, w =>
    match (if k == 0 then cancelAt i w
        else if k < n then
          match D k with
          | some e => replaceAt e.lhs e.rhs i w
          | none => none
        else none) with
    | some v => runPath n p v
    | none => none

theorem eval_runPath {n : Nat} (ih : ∀ k < n, ∀ e, D k = some e → eval x e.lhs = eval x e.rhs)
    {p : List (Nat × Nat)} {w v : List Nat} (h : runPath D n p w = some v) : eval x w = eval x v := by
  induction p generalizing w with
  | nil => simp only [runPath, Option.some.injEq] at h; rw [h]
  | cons s p ihp =>
    obtain ⟨k, i⟩ := s
    simp only [runPath] at h
    split at h
    · rename_i u hu
      rw [← ihp h]
      split at hu
      · exact eval_cancelAt x hu
      · split at hu
        · rename_i hk
          split at hu
          · rename_i e he
            exact eval_replaceAt x (ih k hk e he) hu
          · cases hu
        · cases hu
    · cases h

end KhovanovSphere
