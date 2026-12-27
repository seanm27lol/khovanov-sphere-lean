import Bridge.Flips

/-!
# What "this file is a triangulation of that smooth manifold" means
-/

open scoped Manifold ContDiff
open KhovanovSphere (IsSphere IsClosedManifold card)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- `K` triangulates the smooth 4-manifold `M`, as a PL manifold: bistellar flips turn some smooth
triangulation of `M` into `K`. (The file with 69 vertices was made like this: a large triangulation was
glued together from standard pieces, and then flips made it small.) -/
def Triangulates (K : KhovanovSphere.Complex) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] : Prop :=
  ∃ K₀ : KhovanovSphere.Complex, (∀ σ ∈ K₀, card σ = 5) ∧ Nonempty (SmoothTriangulation K₀ M) ∧
    FlipsTo 4 K₀ K

/-- The polyhedron of a triangulation of `M` is homeomorphic to `M`. -/
theorem Triangulates.homeomorph {K : KhovanovSphere.Complex} (h : Triangulates K M) :
    Nonempty (Polyhedron K ≃ₜ M) := by
  obtain ⟨K₀, pure, ⟨t⟩, f⟩ := h
  obtain ⟨e⟩ := f.homeomorph pure
  exact ⟨e.symm.trans t.toHomeomorph⟩

/-- If `K` triangulates a manifold that is not diffeomorphic to the 4-sphere, then, granting the
smoothing theorem, no sequence of bistellar flips turns `K` into the boundary of the 5-simplex. -/
theorem Triangulates.not_isSphere (smoothing : SmoothingTheorem) [IsManifold (𝓡 4) ∞ M]
    (exotic : IsEmpty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere)) {K : KhovanovSphere.Complex}
    (h : Triangulates K M) : ¬ IsSphere 4 K := by
  obtain ⟨K₀, _, t, f⟩ := h
  exact fun s => (smoothing M K₀ (f.isSphere s) t).elim exotic.false

/-- An exotic smooth 4-sphere gives an exotic PL 4-sphere: granting the two textbook theorems, a smooth
4-manifold that is homeomorphic but not diffeomorphic to the 4-sphere has a triangulation that is a
combinatorial manifold, whose polyhedron is homeomorphic to the 4-sphere, and that flips never turn
into the boundary of the 5-simplex. -/
theorem exists_exotic_PL_sphere_of_exotic (triangulation : TriangulationTheorem)
    (smoothing : SmoothingTheorem) [IsManifold (𝓡 4) ∞ M] (top : Nonempty (M ≃ₜ StandardSphere))
    (exotic : IsEmpty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere)) :
    ∃ K : KhovanovSphere.Complex, IsClosedManifold 3 K ∧ Nonempty (Polyhedron K ≃ₜ StandardSphere) ∧
      ¬ IsSphere 4 K := by
  obtain ⟨e⟩ := top
  have : CompactSpace M := e.symm.compactSpace
  have : T2Space M := e.symm.t2Space
  have : Nonempty StandardSphere := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty M := this.map e.symm
  obtain ⟨K, mfd, t⟩ := triangulation M
  exact ⟨K, mfd, t.map fun t => t.toHomeomorph.trans e, fun s => (smoothing M K s t).elim exotic.false⟩

end Bridge
