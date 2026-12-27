import Bridge.EveryChoice
import Bridge.Triangulates

/-!
# What is proved

OpenAI's construction leaves some maps open and picks them with the axiom of choice, so it describes a
family of smooth closed 4-manifolds `Glued C`, one for every admissible choice `C`; their manifold is the
member for `openAIChoices`. This file proves that *every* member is homeomorphic but not diffeomorphic to
the 4-sphere, and says what is still needed for the file with 69 vertices.
-/

open scoped Manifold ContDiff

namespace Bridge

/-- The smooth 4-manifold that OpenAI's construction gives for the choice `C`. -/
def Glued (C : Choices) : Type := All.CappedManifold C

noncomputable section

instance (C : Choices) : TopologicalSpace (Glued C) := All.Bridge.OpenAI.topology C

instance (C : Choices) : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (Glued C) :=
  All.Bridge.OpenAI.charts C

instance (C : Choices) : IsManifold (𝓡 4) ∞ (Glued C) := All.Bridge.OpenAI.smooth C

/-- OpenAI's manifold, with its topology and its smooth atlas, is the member of the family for the choice
that their file makes. -/
theorem glued_openAIChoices :
    Glued openAIChoices = OAI.Geometry.ExoticSphere.CappedManifold ∧
    HEq (inferInstance : TopologicalSpace (Glued openAIChoices)) OpenAI.topology ∧
    HEq (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (Glued openAIChoices)) OpenAI.charts :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Whatever the choice, the manifold is homeomorphic to the 4-sphere … -/
theorem glued_homeomorphic (C : Choices) : Nonempty (Glued C ≃ₜ StandardSphere) :=
  All.Bridge.OpenAI.homeomorphic C

/-- … and it is not diffeomorphic to it. -/
theorem glued_exotic (C : Choices) : IsEmpty (Glued C ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere) :=
  All.Bridge.OpenAI.not_diffeomorphic C

/-- **The PL Poincaré conjecture fails in dimension 4**, granting the two textbook theorems: there is a
finite combinatorial 4-manifold whose polyhedron is homeomorphic to the 4-sphere, and that no sequence
of bistellar flips turns into the boundary of the 5-simplex. -/
theorem exists_exotic_PL_sphere (triangulation : TriangulationTheorem) (smoothing : SmoothingTheorem) :
    ∃ K : KhovanovSphere.Complex, KhovanovSphere.IsClosedManifold 3 K ∧
      Nonempty (Polyhedron K ≃ₜ StandardSphere) ∧ ¬ KhovanovSphere.IsSphere 4 K :=
  exists_exotic_PL_sphere_of_exotic triangulation smoothing (glued_homeomorphic openAIChoices)
    (glued_exotic openAIChoices)

/-- **The file with 69 vertices is such a complex**, if two things are granted: the textbook smoothing
theorem, and `h`, that the file triangulates the manifold for *some* admissible choice.

`h` is what the construction of the file was meant to achieve. It is not proved in Lean. -/
theorem khovanovSphere_exotic (smoothing : SmoothingTheorem)
    (h : ∃ C : Choices, Triangulates KhovanovSphere.sphere (Glued C)) :
    Nonempty (Polyhedron KhovanovSphere.sphere ≃ₜ StandardSphere) ∧
      ¬ KhovanovSphere.IsSphere 4 KhovanovSphere.sphere := by
  obtain ⟨C, t⟩ := h
  obtain ⟨e⟩ := t.homeomorph
  obtain ⟨g⟩ := glued_homeomorphic C
  exact ⟨⟨e.trans g⟩, t.not_isSphere smoothing (glued_exotic C)⟩

end

end Bridge

/-! Checks: the generalized statements no longer mention OpenAI's picks, and nothing beyond Lean's
three standard axioms is used. -/

open OAI.Geometry.ExoticSphere in
run_cmd Lean.Elab.Command.liftCoreM do
  AbstractOver.assertIndependent [`OAI, `Bridge]
    [``Bars.PantsEquiv.baseHomeomorph, ``Bars.PantsEquiv.phase, ``Lattice.FourthHoleFilling.phase,
      ``Lattice.RotatingPants.Profile.phase, ``Lattice.RotatingPants.Profile.exists_phase]
    [``Bridge.Glued, ``Bridge.glued_homeomorphic, ``Bridge.glued_exotic]

#print axioms Bridge.glued_homeomorphic
#print axioms Bridge.glued_exotic
#print axioms Bridge.exists_exotic_PL_sphere
#print axioms Bridge.khovanovSphere_exotic
