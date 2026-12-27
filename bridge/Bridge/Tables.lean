import OAI.Geometry.ExoticSphere.BarPairing

/-!
# The integers behind the file

Our triangulation was built from a list of small integer matrices: for each of the six attaching
regions that carry a bar, and each of its three boundary tori, the matrix from the two angles of that
torus to the two angles of the bar (the circle factor, and the angle along the boundary of the page).
Here Lean checks that list against the constants in OpenAI's files.

This only rules out copying mistakes. It does not say that the triangulation was built correctly from
the numbers.
-/

open OAI.Geometry.Manifold.TorusGluing OAI.Geometry.ExoticSphere OAI.Geometry.ExoticSphere.Lattice
  OAI.Geometry.ExoticSphere.Bars.Pairing OAI.Geometry.ExoticSphere.Lattice.AttachingRegions

namespace Bridge.Tables

/-- a bar's port, and the entries `a b c d` of a matrix `(x, y) ↦ (a x + b y, c x + d y)` -/
abbrev Leg := Fin 3 × ℤ × ℤ × ℤ × ℤ

def leg (port : Fin 3) (P : TorusMatrix) : Leg := (port, P.a, P.b, P.c, P.d)

/-- the list that the triangulation was built from -/
def used : Fin 6 → Fin 3 → Leg := ![
  ![(1, 1, 2, 0, 1), (2, 1, 0, 0, 1), (0, 1, 1, 0, 1)],
  ![(1, 1, 0, 0, 1), (2, 1, 0, 0, 1), (0, 1, 0, 0, 1)],
  ![(1, -1, 0, 0, 1), (2, -1, 0, 0, 1), (0, -1, 0, 0, 1)],
  ![(0, 0, 1, -1, -1), (1, -1, 0, -2, -1), (2, 1, 0, -2, 1)],
  ![(1, 0, 1, 1, 0), (0, 1, 1, 1, 0), (2, 1, -1, 0, 1)],
  ![(1, 0, -1, 1, 0), (0, 1, -1, 1, 0), (2, -1, -1, 0, 1)]]

/-- the same data, read off OpenAI's constants -/
noncomputable def fromOpenAI : Fin 6 → Fin 3 → Leg := ![
  fun i => leg (assembly03.leftEquiv.componentMap.index i)
    (assembly03.leftEquiv.componentMap.matrix i * (FourthHoleFilling.freeRoute.matrix i)⁻¹),
  fun i => leg (assembly12.leftEquiv.componentMap.index i)
    (assembly12.leftEquiv.componentMap.matrix i * (TorusMatrix.shear (height1 i))⁻¹),
  fun i => leg (assembly12.rightEquiv.componentMap.index i)
    (assembly12.rightEquiv.componentMap.matrix i * (TorusMatrix.shear (height2 i))⁻¹),
  fun i => leg (assembly03.rightEquiv.componentMap.index i)
    (assembly03.rightEquiv.componentMap.matrix i *
      (CuspA.boundaryMap.matrix i * TorusMatrix.shear (height3 i))⁻¹),
  fun i => leg (assembly45.leftEquiv.componentMap.index i)
    (assembly45.leftEquiv.componentMap.matrix i * (TorusMatrix.shear (height4 i))⁻¹ *
      ![CuspB.freeRoute.matrix 1, CuspB.freeRoute.matrix 2, CuspB.qRoute.matrix 0] i),
  fun i => leg (assembly45.rightEquiv.componentMap.index i)
    (assembly45.rightEquiv.componentMap.matrix i * (TorusMatrix.shear (height5 i))⁻¹ *
      ![CuspC.freeRoute.matrix 1, CuspC.freeRoute.matrix 3, CuspC.qRoute.matrix ()] i)]

theorem used_eq_fromOpenAI : ∀ r i, used r i = fromOpenAI r i := by decide

/-- The two cable spaces: the maps between their boundary tori, in torus angles, and the slope along which
the corner of the western piece is filled. -/
theorem cable_and_filling :
    leg (productEquiv67.componentMap.index 0)
      (CuspC.nodeMatrix⁻¹ * productEquiv67.componentMap.matrix 0 * CuspB.freeRoute.matrix 0) =
        (2, 0, -1, -1, 0) ∧
    leg (productEquiv67.componentMap.index 2)
      ((CuspC.freeRoute.matrix 2)⁻¹ * productEquiv67.componentMap.matrix 2 * CuspB.nodeMatrix) =
        (1, 0, -1, -1, 1) ∧
    (Surgery.fillingShear.a, Surgery.fillingShear.b, Surgery.fillingShear.c, Surgery.fillingShear.d) =
        (1, 3, 0, 1) := by decide

end Bridge.Tables
