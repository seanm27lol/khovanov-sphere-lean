import OAI.Geometry.ExoticSphere
import Bridge.Abstract
import Bridge.Choices

/-!
# OpenAI's proof, for every choice

OpenAI's two theorems about `CappedManifold` (it is homeomorphic, and not diffeomorphic, to the standard
4-sphere) are about the one manifold that their choices pick out. Here every definition and theorem
that those two theorems use, and that depends on the choices, is copied with an arbitrary `C : Choices`
in place of OpenAI's choices. The copies are called `Bridge.All.…`.

The program that makes the copies (`Bridge.Abstract`) does not have to be trusted. Each copy is an
ordinary declaration that Lean's kernel checks from scratch; it would be refused if the proof used
anything about the choices beyond the properties listed in `Choices`.
-/

open Lean Elab Command
open scoped Manifold ContDiff OAI.Geometry.ExoticSphere.Cap
open OAI.Geometry.ExoticSphere
open OAI.Topology.PuncturedSphere (Sphere₄)

/-! OpenAI's statements, with the topology and the smooth structure spelled out. -/

namespace Bridge.OpenAI

noncomputable section

/-- the topology of the glued manifold -/
@[instance_reducible] def topology : TopologicalSpace CappedManifold := inferInstance

/-- its smooth atlas, with charts in 4-space -/
@[instance_reducible] def charts : @ChartedSpace (EuclideanSpace ℝ (Fin 4)) _ CappedManifold topology :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 4)) CappedManifold)

theorem smooth : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin 4)) _ _ (EuclideanSpace ℝ (Fin 4)) _ (𝓡 4) ∞
    CappedManifold topology charts :=
  inferInstanceAs (IsManifold (𝓡 4) ∞ CappedManifold)

theorem homeomorphic : Nonempty (@Homeomorph CappedManifold Sphere₄ topology _) :=
  Recognition.nonempty_homeomorph_sphere

theorem not_diffeomorphic : IsEmpty (@Diffeomorph ℝ _ (EuclideanSpace ℝ (Fin 4)) _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ (EuclideanSpace ℝ (Fin 4)) _ (EuclideanSpace ℝ (Fin 4)) _
    (𝓡 4) (𝓡 4) CappedManifold topology charts Sphere₄ _ _ ∞) :=
  isEmpty_diffeomorph_sphere

end

end Bridge.OpenAI

set_option maxRecDepth 100000 in
set_option Elab.async false in -- have the kernel check each copy before going on
run_cmd liftCoreM do
  let c := mkConst
  let replacements : NameMap Expr := (({} : NameMap Expr)
    |>.insert ``Bars.PantsEquiv.baseHomeomorph (c ``Bridge.Choices.pants)
    |>.insert ``Bars.PantsEquiv.preservesCollar (c ``Bridge.Choices.pants_spec)
    |>.insert ``Bars.PantsEquiv.phase (c ``Bridge.Choices.barPhase)
    |>.insert ``Bars.PantsEquiv.phase_spec (c ``Bridge.Choices.barPhase_spec)
    |>.insert ``Lattice.FourthHoleFilling.phase (c ``Bridge.Choices.fillPhase)
    |>.insert ``Lattice.FourthHoleFilling.phase_spec (c ``Bridge.Choices.fillPhase_spec)
    |>.insert ``Lattice.RotatingPants.Profile.phase (c ``Bridge.Choices.holePhase)
    |>.insert ``Lattice.RotatingPants.Profile.smooth_phase (c ``Bridge.Choices.hole_smooth)
    |>.insert ``Lattice.RotatingPants.Profile.phase_puncture (c ``Bridge.Choices.hole_puncture)
    |>.insert ``Lattice.RotatingPants.Profile.phase_ends (c ``Bridge.Choices.hole_ends))
  let unfolded : AbstractOver.Patterns := [(``Lattice.RotatingPants.Profile.exists_phase,
    c ``Bridge.Choices.holePhase, c ``Bridge.Choices.holePhase_spec)]
  let (_, count) ← AbstractOver.run `OAI `Bridge.All `OAI.Geometry.ExoticSphere (c ``Bridge.Choices)
    replacements unfolded #[``Bridge.OpenAI.homeomorphic, ``Bridge.OpenAI.not_diffeomorphic,
      ``Bridge.OpenAI.smooth] true
  logInfo m!"{count} declarations copied"
