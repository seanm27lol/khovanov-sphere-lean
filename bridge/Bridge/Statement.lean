import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import KhovanovSphere.Data.Facets

/-!
# Smooth triangulations, and the two textbook theorems about them

`SmoothTriangulation K M` is Whitehead's notion of a smooth triangulation: a homeomorphism from the
polyhedron of the finite complex `K` to the smooth 4-manifold `M` that is smooth, with injective
derivative, on every closed simplex.
-/

open scoped Manifold ContDiff
open KhovanovSphere (Simplex vertices IsSphere IsClosedManifold)

namespace Bridge

/-- Barycentric coordinates on the 4-simplex, from four of them. -/
def bary (t : EuclideanSpace ℝ (Fin 4)) : Fin 5 → ℝ := Fin.cons (1 - ∑ i, t i) t

/-- The solid 4-simplex in 4-space. -/
def solidSimplex : Set (EuclideanSpace ℝ (Fin 4)) := {t | ∀ i, 0 ≤ bary t i}

/-- The point of the facet `σ` with barycentric coordinates `bary t`: the `i`-th vertex of `σ`, in
increasing order, gets weight `bary t i`. -/
noncomputable def facetPoint (σ : Simplex) (t : EuclideanSpace ℝ (Fin 4)) : ℕ → ℝ :=
  fun v => ∑ i : Fin 5, if (vertices σ)[(i : ℕ)]? = some v then bary t i else 0

/-- The polyhedron of `K`: points with nonnegative coordinates of sum 1, indexed by the vertices, that
vanish outside the vertices of some facet. -/
def Polyhedron (K : KhovanovSphere.Complex) : Set (ℕ → ℝ) := {x | ∃ σ ∈ K, ∃ t ∈ solidSimplex, facetPoint σ t = x}

/-- A smooth triangulation of the smooth 4-manifold `M` by `K`. -/
structure SmoothTriangulation (K : KhovanovSphere.Complex) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] where
  toHomeomorph : Polyhedron K ≃ₜ M
  onFacet : Simplex → EuclideanSpace ℝ (Fin 4) → M
  onFacet_eq : ∀ σ (h : σ ∈ K) t (ht : t ∈ solidSimplex),
    onFacet σ t = toHomeomorph ⟨facetPoint σ t, σ, h, t, ht, rfl⟩
  smooth : ∀ σ ∈ K, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (onFacet σ) solidSimplex
  immersion : ∀ σ ∈ K, ∀ t ∈ solidSimplex,
    Function.Injective (mfderivWithin (𝓡 4) (𝓡 4) (onFacet σ) solidSimplex t)

/-- The standard smooth 4-sphere. -/
abbrev StandardSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- **A textbook theorem, not proved here.** A smooth closed 4-manifold with a smooth triangulation
that is a PL 4-sphere is diffeomorphic to the standard sphere. (Smoothings of a PL manifold are
classified by maps into PL/O, whose homotopy groups vanish up to degree 6; in this dimension the deep
ingredient is Cerf's theorem `Γ₄ = 0`.) -/
def SmoothingTheorem : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] (K : KhovanovSphere.Complex),
    IsSphere 4 K → Nonempty (SmoothTriangulation K M) →
      Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere)

/-- **Another textbook theorem, not proved here** (J. H. C. Whitehead, 1940). Every smooth closed
4-manifold has a finite smooth triangulation, and the triangulation is a combinatorial manifold. -/
def TriangulationTheorem : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M],
    ∃ K : KhovanovSphere.Complex, IsClosedManifold 3 K ∧ Nonempty (SmoothTriangulation K M)

end Bridge
