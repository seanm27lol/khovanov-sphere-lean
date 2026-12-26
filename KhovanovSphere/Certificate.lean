import KhovanovSphere.Flips
import KhovanovSphere.Faces
import KhovanovSphere.Connectivity

/-! # Putting the checks for the single vertices together -/

namespace KhovanovSphere

/-- What is checked at the vertex `v` of `K`. -/
structure VertexOK (K : Complex) (C : Certificate) (c : Nat → Nat → Nat) (v : Nat) : Prop where
  link : star K v ≠ [] → IsSphere 3 (link K v)
  faces : blockOK (block 9 v (star K v)) (c v) 5 = true
  edges : (List.range C.bound).all (fun b => !decide (v < b) || C.edgeOK (star K v) v b) = true

/-- All checks at one vertex. The list `S` is its star, `σ` the simplex left by the flips `s`. -/
theorem vertexOK_of {K : Complex} {C : Certificate} {c : Nat → Nat → Nat} {v : Nat} (S : Complex)
    (σ : Simplex) (s : List (Simplex × Simplex)) (hS : star K v = S)
    (h1 : reduces 3 σ s (S.map fun σ => σ ^^^ 2 ^ v) = true)
    (h2 : blockOK (block 9 v S) (c v) 5 = true)
    (h3 : (List.range C.bound).all (fun b => !decide (v < b) || C.edgeOK S v b) = true) :
    VertexOK K C c v := by
  subst hS
  exact ⟨fun _ => isSphere_of_reduces s _ h1, h2, h3⟩

/-- Paths, checked for one vertex. -/
def pathOK (K : Complex) (C : Certificate) (v : Nat) : Bool :=
  match C.path v with
  | [] => (star K v).isEmpty
  | c :: p => c == v && isPath K C.root (c :: p)

theorem mem_star {K : Complex} {v : Nat} (σ : Simplex) : σ ∈ star K v ↔ σ ∈ K ∧ σ.testBit v := by
  simp [star]

theorem star_ne_nil {K : Complex} {v : Nat} (h : IsSimplexOf K (2 ^ v)) : star K v ≠ [] := by
  obtain ⟨-, σ, hσ, h⟩ := h
  have : σ.testBit v := isFaceOf_iff.1 h v (by simp)
  exact List.ne_nil_of_mem ((mem_star σ).2 ⟨hσ, this⟩)

theorem valid_of {K : Complex} {C : Certificate} {c : Nat → Nat → Nat}
    (hb : ∀ σ ∈ K, σ < 2 ^ C.bound) (hv : ∀ v < C.bound, VertexOK K C c v)
    (hp : (List.range C.bound).all (pathOK K C) = true)
    (hl : ∀ n < C.numLines, C.lineOK K n = true) (hg : C.goals.all C.goalOK = true) : C.Valid K where
  bounded := hb
  paths v h hs := by
    have := List.all_eq_true.1 hp v (List.mem_range.2 h)
    unfold pathOK at this
    split at this
    · exact absurd (List.isEmpty_iff.1 this) (star_ne_nil hs)
    · rename_i d p e
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨rfl, h'⟩ := this
      exact ⟨p, e, h'⟩
  edges a ha := ⟨star K a, mem_star, fun b hb hab => by
    have := List.all_eq_true.1 (hv a ha).edges b (List.mem_range.2 hb)
    simpa [hab] using this⟩
  lines := hl
  goals q hq := List.all_eq_true.1 hg q hq

theorem vertex_lt {K : Complex} {m v : Nat} (hK : ∀ σ ∈ K, σ < 2 ^ m) (h : IsSimplexOf K (2 ^ v)) :
    v < m := by
  obtain ⟨-, σ, hσ, h⟩ := h
  have ht : σ.testBit v := isFaceOf_iff.1 h v (by simp)
  apply Classical.byContradiction
  intro h
  have : σ < 2 ^ v := Nat.lt_of_lt_of_le (hK σ hσ) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow this] at ht
  cases ht

end KhovanovSphere
