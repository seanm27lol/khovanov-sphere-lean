import OAI.Geometry.ExoticSphere.CapGluing

/-!
# The choices hidden in OpenAI's definition

`CappedManifold` is built with maps that OpenAI's code obtains from existence theorems through
`Classical.choose`.  This file collects those maps, with exactly the properties the existence
theorems promise, in one structure.
-/

open OAI.Geometry OAI.Geometry.ExoticSphere OAI.Geometry.ExoticSphere.Lattice
  OAI.Geometry.Manifold.Surface OAI.Geometry.Manifold.Surface.RiemannSphere

namespace Bridge
noncomputable section

structure Choices where
  /-- identifications of pairs of pants, standard near the boundary -/
  pants : ∀ (P Q : DiskFamily smoothStructure (Fin 3)) (_β : Bool) (_r : Equiv.Perm (Fin 3))
    (_ : Pants.HolomorphicCharts P) (_ : Pants.HolomorphicCharts Q), P.complement ≃ₜ Q.complement
  pants_spec : ∀ (P Q : DiskFamily smoothStructure (Fin 3)) (β : Bool) (r : Equiv.Perm (Fin 3))
    (L : Pants.HolomorphicCharts P) (R : Pants.HolomorphicCharts Q),
    P.collaredSurface.PreservesCollar Q.collaredSurface
      (Bars.PantsEquiv.boundaryMap β r) (pants P Q β r L R)
  /-- circle-valued functions with prescribed windings, used to twist the bars -/
  barPhase : ∀ (P : DiskFamily smoothStructure (Fin 3)) (_ : Pants.HolomorphicCharts P)
    (x : Fin 3 → ℤ) (_ : ∑ i, x i = 0), RiemannSphere → Circle
  barPhase_spec : ∀ (P : DiskFamily smoothStructure (Fin 3)) (L : Pants.HolomorphicCharts P)
    (x : Fin 3 → ℤ) (h : ∑ i, x i = 0), BoundaryDegree.Realizes P x (barPhase P L x h)
  /-- the same kind of function, used where the fourth hole is filled -/
  fillPhase : RiemannSphere → Circle
  fillPhase_spec : BoundaryDegree.Realizes DoubleCover.fourHoledSphere FourthHoleFilling.winding fillPhase
  /-- the correction near a rotating hole -/
  holePhase : RotatingPants.Profile → RiemannSphere → Circle
  holePhase_spec : ∀ P : RotatingPants.Profile,
    smoothStructure.SmoothMap circleStructure (holePhase P) ∧
    (∀ x : openDisk CollarWidth.chartRadius, ‖x.val‖ ≤ CollarWidth.thickness.outerRadius →
      holePhase P (P.punctureChart.map x) = normalize (P.puncturePoint x.val) (P.puncture_ne_zero x)) ∧
    ∀ x ∉ Set.range P.punctureChart.map, holePhase P x = 1

/-- The choices that OpenAI's file makes. -/
def openAIChoices : Choices where
  pants := Bars.PantsEquiv.baseHomeomorph
  pants_spec := Bars.PantsEquiv.preservesCollar
  barPhase := Bars.PantsEquiv.phase
  barPhase_spec := Bars.PantsEquiv.phase_spec
  fillPhase := FourthHoleFilling.phase
  fillPhase_spec := FourthHoleFilling.phase_spec
  holePhase := RotatingPants.Profile.phase
  holePhase_spec := fun P => P.exists_phase.choose_spec

theorem Choices.hole_smooth (C : Choices) (P : RotatingPants.Profile) :
    smoothStructure.SmoothMap circleStructure (C.holePhase P) := (C.holePhase_spec P).1

theorem Choices.hole_puncture (C : Choices) (P : RotatingPants.Profile) :
    ∀ x : openDisk CollarWidth.chartRadius, ‖x.val‖ ≤ CollarWidth.thickness.outerRadius →
      C.holePhase P (P.punctureChart.map x) = normalize (P.puncturePoint x.val) (P.puncture_ne_zero x) :=
  (C.holePhase_spec P).2.1

theorem Choices.hole_ends (C : Choices) (P : RotatingPants.Profile) (i : Fin 3) (h : i ≠ 0)
    (x : openDisk (P.pants.chart i).radius) : C.holePhase P ((P.pants.chart i).map x) = 1 := by
  apply (C.holePhase_spec P).2.2
  rintro ⟨w, W⟩
  exact h (P.pants.index_eq_of_map_eq i 0 W.symm)

end
end Bridge
