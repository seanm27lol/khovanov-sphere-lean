import KhovanovSphere.Flips
import KhovanovSphere.Connectivity

/-! # The definitions are not vacuous

The boundary of a 4-simplex passes as a 3-sphere, and a circle fails to be simply connected. -/

namespace KhovanovSphere

/-- The boundary of the 4-simplex `{0, 1, 2, 3, 4}`. -/
example : IsSphere 3 [30, 29, 27, 23, 15] :=
  isSphere_of_reduces (σ := 31) [] _ (by decide)

/-- The integers under addition. -/
instance : Grp Int where
  mul := (· + ·)
  one := 0
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-- The circle with the edges `{0, 1}`, `{0, 2}` and `{1, 2}`. -/
def circle : Complex := [3, 5, 6]

/-- Label the edge from 0 to 1 by 1, its reverse by -1, and everything else by 0. -/
def winding (a b : Nat) : Int :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

theorem circle_not_simplyConnected : ¬ IsSimplyConnected circle := by
  intro h
  have bit : ∀ σ ∈ circle, ∀ a, σ.testBit a = true → a < 3 := by
    intro σ hσ a ha
    apply Classical.byContradiction; intro h3
    have h1 : σ < 2 ^ 3 := by
      simp only [circle, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with h | h | h <;> rw [h] <;> decide
    have : σ < 2 ^ a := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow this] at ha; cases ha
  have flat : IsFlat circle winding := by
    intro σ hσ a b c ha hb hc
    have key : circle.all (fun σ => (List.range 3).all fun a => (List.range 3).all fun b =>
        (List.range 3).all fun c => !(σ.testBit a && σ.testBit b && σ.testBit c) ||
          winding a b + winding b c == winding a c) = true := by decide
    have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 key σ hσ)
      a (List.mem_range.2 (bit σ hσ a ha))) b (List.mem_range.2 (bit σ hσ b hb)))
      c (List.mem_range.2 (bit σ hσ c hc))
    simp only [ha, hb, hc, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  obtain ⟨f, hf⟩ := h.flat_trivial Int winding flat
  have h01 : (1 : Int) = - f 0 + f 1 := hf 3 (by decide) 0 1 (by decide) (by decide)
  have h12 : (0 : Int) = - f 1 + f 2 := hf 6 (by decide) 1 2 (by decide) (by decide)
  have h02 : (0 : Int) = - f 0 + f 2 := hf 5 (by decide) 0 2 (by decide) (by decide)
  omega

end KhovanovSphere
