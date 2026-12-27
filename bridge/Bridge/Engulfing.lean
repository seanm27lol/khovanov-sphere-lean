import Bridge.Main

/-!
# A way around Cerf's theorem

`SmoothingTheorem` says that a smooth 4-manifold with a standard PL triangulation is diffeomorphic to the
4-sphere, and contains Cerf's theorem `Γ₄ = 0`. OpenAI's proof needs much less. It shows that a certain
compact neighbourhood of a torus does not lie in any smooth copy of 4-space (`tube_not_engulfed`). So it is
enough to know that, in a smooth 4-manifold with a standard PL triangulation, every compact proper subset
does lie in such a copy. That is `EngulfingTheorem`. It is not proved in Lean; a candidate proof, which
does not use Cerf's theorem, is in `ENGULFING.md`.
-/

open scoped Manifold ContDiff OAI.Geometry.ExoticSphere.Cap
open OAI.Geometry OAI.Geometry.ExoticSphere
open KhovanovSphere (IsSphere IsClosedManifold)

namespace Bridge

/-- `C` lies in an open subset of `M` that is diffeomorphic to 4-space. -/
def Engulfed {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (C : Set M) : Prop :=
  ∃ a : PartialDiffeomorph (𝓡 4) (𝓡 4) M (EuclideanSpace ℝ (Fin 4)) ∞, a.target = Set.univ ∧ C ⊆ a.source

/-- **Not proved here.** In a smooth 4-manifold with a smooth triangulation that is a PL sphere, every
compact proper subset lies in a smooth copy of 4-space. -/
def EngulfingTheorem : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] (K : KhovanovSphere.Complex),
    IsSphere 4 K → Nonempty (SmoothTriangulation K M) →
      ∀ C : Set M, IsCompact C → C ≠ Set.univ → Engulfed C

namespace OpenAI

noncomputable section

open Function Set Skein Skein.SeparatingCut Skein.CoreLoop ParallelCore Skein.Sector Skein.Sector.Region
  Skein.Sector.Meridian Skein.Sector.Meridian.Transport Skein.Sector.Meridian.Arc
  Manifold.PartialDiffeomorph MarkedBall BallEvaluation
open CapEvaluation.DegreeZero (boundaryLink)
open OAI.Geometry.ExoticSphere.SectorClosure (pairedProfile semicircle)

/-- OpenAI's `exists_ball_containing`, for a copy of 4-space in any manifold instead of the punctured
sphere. -/
theorem exists_ball_of_engulfed {M : Type} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
    (o : Manifold.ChartOrientation AmbientSpace M) {s : Set M} (hs : IsCompact s) (h : Engulfed s) :
    ∃ B : EmbeddedBall o, s ⊆ B.inside := by
  obtain ⟨a, ha, hsa⟩ := h
  obtain ⟨d, hd⟩ := exists_negative_det AmbientSpace
  obtain ⟨b, hb, hb', hp⟩ := o.exists_positive_chart a ha d hd
  have hsb : s ⊆ b.source := hb ▸ hsa
  have hall : b.target = univ := hb'.trans ha
  have hk : Bornology.IsBounded (b '' s) :=
    (hs.image_of_continuousOn ((continuousOn b).mono hsb)).isBounded
  obtain ⟨r, hr, hr'⟩ := hk.subset_ball_lt 0 0
  let dr := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := AmbientSpace)) (Units.mk0 r hr.ne')
  have dr_eq (x : AmbientSpace) : dr x = r • x := rfl
  have dr_lin : dr.toContinuousLinearMap.toLinearMap =
      r • (LinearMap.id : AmbientSpace →ₗ[ℝ] AmbientSpace) := by
    ext x : 1
    exact dr_eq x
  have pos : (Manifold.ChartOrientation.standard AmbientSpace).PreservesOrientation
      (Manifold.ChartOrientation.standard AmbientSpace) (ofLinearEquiv dr) := by
    rw [Manifold.ChartOrientation.chart_preservesOrientation_iff]; intro x _
    change 0 < ((ofLinearEquiv dr).tangent x).det
    rw [tangent_ofLinearEquiv]
    change 0 < LinearMap.det _
    rw [dr_lin, LinearMap.det_smul, LinearMap.det_id]
    exact mul_pos (pow_pos hr _) (by norm_num)
  let B : EmbeddedBall o := ⟨(ofLinearEquiv dr).trans b.symm, by simp [hall],
    (Manifold.ChartOrientation.standard AmbientSpace).preservesOrientation_comp pos
      (o.preservesOrientation_symm hp)⟩
  use B
  intro x hx
  refine ⟨r⁻¹ • b x, ?_, ?_⟩
  · have hz : ‖b x‖ < r := by simpa using (hr' (Set.mem_image_of_mem b hx))
    change _ ∈ Metric.ball _ _
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rwa [← div_eq_inv_mul, div_lt_one hr]
  · change b.symm (dr (r⁻¹ • b x)) = x
    rw [dr_eq, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, b.symm_apply_apply (hsb hx)]

/-- The closed tube around OpenAI's torus. -/
def tube : Set CappedManifold := closedRegion (S := ClosedSkein.region) InsetTube.markedTube Tube.tubeRadius

theorem isCompact_tube : IsCompact tube :=
  compact_closedRegion (S := ClosedSkein.region) InsetTube.markedTube Tube.tubeRadius Tube.tubeRadius_lt_one

theorem tube_ne_univ : tube ≠ univ := by
  let T : FramedTube ClosedSkein.region.X := InsetTube.markedTube
  let r : ℝ := (Tube.tubeRadius + 1) / 2
  have q : 0 < r ∧ Tube.tubeRadius < r ∧ r < 1 := by norm_num [r, Tube.tubeRadius]
  obtain ⟨v, g⟩ := exists_norm_eq (Euclidean 2) q.1.le
  let p : TorusTube := ((1, 1), v)
  have p' : p ∈ T.chart.source :=
    T.source_contains (show p ∈ openProduct 1 from ⟨trivial, by
      change dist v (0 : Euclidean 2) < 1; rw [dist_zero_right, g]; exact q.2.2⟩)
  intro t
  obtain ⟨k, e, a⟩ : T.chart p ∈ closedRegion (S := ClosedSkein.region) T Tube.tubeRadius := by
    change T.chart p ∈ tube; rw [t]; trivial
  have h : k = p := T.chart.injOn_source
    (closedProduct_subset_source (S := ClosedSkein.region) T Tube.tubeRadius Tube.tubeRadius_lt_one e) p' a
  rw [h] at e
  exact q.2.1.not_ge (g ▸ mem_closedBall_zero_iff.mp e.2)

set_option maxHeartbeats 1000000 in
/-- **The tube does not lie in any smooth copy of 4-space.** If it did, the marked class would be four
times the vacuum class, which is what OpenAI's main argument rules out. -/
theorem tube_not_engulfed : ¬ Engulfed tube := by
  intro h
  obtain ⟨b, t⟩ := exists_ball_of_engulfed ClosedSkein.region.orientation isCompact_tube h
  let r := PositiveDiffeomorph.refl ClosedSkein.region
  obtain ⟨B, -, -, l⟩ := exists_ball_rimAvoidsSheet_of_encloses ClosedSkein.Torus.markedCut
    (m := r) (b := b) PositiveDiffeomorph.isotopicIn_refl
    (by rintro _ ⟨x, h, rfl⟩; exact t ((closedSector_subset_closedRegion _ _) h)) (by
      apply Set.disjoint_left.mpr; intro x e p
      have w : (pairedProfile.torusSheet InsetTube.markedTube).support =
          ((pairedProfile.torusSheet InsetTube.markedTube).pushforward r.chart).support := by
        rw [FramedSubmanifold.pushforward_diff_support (pairedProfile.torusSheet InsetTube.markedTube) r.f]
        exact (Set.image_id _).symm
      exact Set.disjoint_right.mp b.inside_disj_boundary e (t ((openRegion_subset _ _)
        ((BoundaryLink.support_subset_openRegion (S := ClosedSkein.region) (T := InsetTube.markedTube)
          (forgetPhase pairedProfile)) (w.symm ▸ p)))))
  have local_eq : vacuumMarkMap B (-4, 1) = 0 :=
    (TorusPair.eval_eq_zero_iff B (BallEvaluation.Sphere.tori_subset_ball B l) _ _).mpr (by norm_num)
  have closed_eq := attach_vacuumMarkMap B (-4, 1)
  rw [local_eq, map_zero] at closed_eq
  dsimp only at closed_eq
  rw [one_smul, neg_smul] at closed_eq
  refine marked_ne_four_smul_vacuum (eq_of_sub_eq_zero ?_)
  rw [sub_eq_add_neg, add_comm]
  exact closed_eq.symm

end

end OpenAI

/-! ### For every choice -/

open Lean Elab Command in
set_option maxRecDepth 100000 in
set_option Elab.async false in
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
  -- the copies made in `EveryChoice.lean` are reused
  let (_, count) ← AbstractOver.run `OAI `Bridge.All `OAI.Geometry.ExoticSphere (c ``Bridge.Choices)
    replacements unfolded #[``Bridge.OpenAI.isCompact_tube, ``Bridge.OpenAI.tube_ne_univ,
      ``Bridge.OpenAI.tube_not_engulfed]
  logInfo m!"{count} more declarations copied"

/-- For every choice, the glued manifold contains a compact proper subset that lies in no smooth copy of
4-space. -/
theorem glued_exists_not_engulfed (C : Choices) :
    ∃ T : Set (Glued C), IsCompact T ∧ T ≠ Set.univ ∧ ¬ Engulfed T :=
  ⟨All.Bridge.OpenAI.tube C, All.Bridge.OpenAI.isCompact_tube C, All.Bridge.OpenAI.tube_ne_univ C,
    All.Bridge.OpenAI.tube_not_engulfed C⟩

/-! ### Consequences, without the smoothing theorem -/

/-- No triangulation of a glued manifold is a PL sphere, granting the engulfing theorem. -/
theorem glued_not_isSphere (engulfing : EngulfingTheorem) (C : Choices) {K : KhovanovSphere.Complex}
    (h : Triangulates K (Glued C)) : ¬ IsSphere 4 K := by
  obtain ⟨K₀, _, t, f⟩ := h
  obtain ⟨T, compact, proper, no⟩ := glued_exists_not_engulfed C
  exact fun s => no (engulfing (Glued C) K₀ (f.isSphere s) t T compact proper)

/-- `exists_exotic_PL_sphere`, with the engulfing theorem in place of the smoothing theorem. -/
theorem exists_exotic_PL_sphere_of_engulfing (triangulation : TriangulationTheorem)
    (engulfing : EngulfingTheorem) :
    ∃ K : KhovanovSphere.Complex, IsClosedManifold 3 K ∧ Nonempty (Polyhedron K ≃ₜ StandardSphere) ∧
      ¬ IsSphere 4 K := by
  obtain ⟨e⟩ := glued_homeomorphic openAIChoices
  have : CompactSpace (Glued openAIChoices) := e.symm.compactSpace
  have : T2Space (Glued openAIChoices) := e.symm.t2Space
  have : Nonempty StandardSphere := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (Glued openAIChoices) := this.map e.symm
  obtain ⟨K, mfd, t⟩ := triangulation (Glued openAIChoices)
  exact ⟨K, mfd, t.map fun t => t.toHomeomorph.trans e,
    glued_not_isSphere engulfing openAIChoices ⟨K, mfd.pure, t, .perm _ _ (.refl _)⟩⟩

/-- `khovanovSphere_exotic`, with the engulfing theorem in place of the smoothing theorem. -/
theorem khovanovSphere_exotic_of_engulfing (engulfing : EngulfingTheorem)
    (h : ∃ C : Choices, Triangulates KhovanovSphere.sphere (Glued C)) :
    Nonempty (Polyhedron KhovanovSphere.sphere ≃ₜ StandardSphere) ∧ ¬ IsSphere 4 KhovanovSphere.sphere := by
  obtain ⟨C, t⟩ := h
  obtain ⟨e⟩ := t.homeomorph
  obtain ⟨g⟩ := glued_homeomorphic C
  exact ⟨⟨e.trans g⟩, glued_not_isSphere engulfing C t⟩

/-- The engulfing theorem follows from the smoothing theorem, so nothing more is being assumed than
before. -/
theorem engulfing_of_smoothing (smoothing : SmoothingTheorem) : EngulfingTheorem := by
  intro M _ _ _ K s t C _ proper
  obtain ⟨f⟩ := smoothing M K s t
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem C).1 proper
  let b := Manifold.PartialDiffeomorph.ofChartAt (EuclideanSpace ℝ (Fin 4)) StandardSphere (-(f x))
  refine ⟨(f.toPartialDiffeomorph).trans b, ?_, ?_⟩
  · have h := Skein.sphere_chart_target (f x)
    simp [b, h]
  · have h := Skein.sphere_chart_source (f x)
    intro y hy
    have : f y ≠ f x := fun e => hx (f.injective e ▸ hy)
    simp [b, h, this]

end Bridge

#print axioms Bridge.glued_exists_not_engulfed
#print axioms Bridge.exists_exotic_PL_sphere_of_engulfing
#print axioms Bridge.khovanovSphere_exotic_of_engulfing
#print axioms Bridge.engulfing_of_smoothing
