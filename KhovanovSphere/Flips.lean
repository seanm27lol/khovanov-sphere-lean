import KhovanovSphere.Defs

/-! # A checker for sequences of bistellar flips -/

namespace KhovanovSphere

/-- Carry out one flip, or fail if it is not allowed. -/
def doFlip (d : Nat) (K : Complex) (A B : Simplex) : Option Complex :=
  if A != 0 && B != 0 && A &&& B == 0 && card A + card B == d + 2
      && (K.filter fun σ => IsFaceOf A σ).isPerm (joinBoundary A B)
      && K.all (fun σ => !IsFaceOf B σ) then
    some ((K.filter fun σ => !IsFaceOf A σ) ++ joinBoundary B A)
  else none

theorem doFlip_sound {d : Nat} {K L : Complex} {A B : Simplex} (h : doFlip d K A B = some L) :
    Flip d K L A B := by
  unfold doFlip at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.isPerm_iff, List.all_eq_true,
      Bool.not_eq_true'] at c
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := c
    cases h
    exact ⟨h1, h2, h3, h4, h5, h6, List.Perm.refl _⟩
  · cases h

/-- Carry out a list of flips and check that the boundary of the simplex `σ` is left. -/
def reduces (d : Nat) (σ : Simplex) : List (Simplex × Simplex) → Complex → Bool
  | [], K => card σ == d + 2 && K.isPerm (joinBoundary 0 σ)
  | (A, B) :: s, K =>
    match doFlip d K A B with
    | some L => reduces d σ s L
    | none => false

theorem isSphere_of_reduces {d : Nat} {σ : Simplex} (s : List (Simplex × Simplex)) (K : Complex)
    (h : reduces d σ s K = true) : IsSphere d K := by
  induction s generalizing K with
  | nil =>
    simp only [reduces, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff] at h
    exact .simplexBoundary K σ h.1 h.2
  | cons m s ih =>
    obtain ⟨A, B⟩ := m
    simp only [reduces] at h
    split at h
    · rename_i L e
      exact .flip K L A B (doFlip_sound e) (ih L h)
    · cases h

end KhovanovSphere
