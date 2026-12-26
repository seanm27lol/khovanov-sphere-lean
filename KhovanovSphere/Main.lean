import KhovanovSphere.Data.All

/-! # The theorems about the triangulated Khovanov sphere -/

namespace KhovanovSphere

theorem sphere_bounded_pure : ∀ σ ∈ sphere, σ < 2 ^ certificate.bound ∧ card σ = 5 := by
  have h : sphere.all (fun σ => decide (σ < 2 ^ certificate.bound) && card σ == 5) = true := by
    decide +kernel
  intro σ hσ
  simpa using List.all_eq_true.1 h σ hσ

theorem sphere_bounded (σ : Simplex) (h : σ ∈ sphere) : σ < 2 ^ certificate.bound :=
  (sphere_bounded_pure σ h).1

/-- The complex is a closed combinatorial (PL) 4-manifold: its facets are distinct 4-simplices, and
bistellar flips turn the link of every vertex into the boundary of a 4-simplex. -/
theorem sphere_isClosedManifold : IsClosedManifold 3 sphere where
  nonempty := by decide +kernel
  nodup := (pairwise_of_increasing (by decide +kernel)).imp fun h => Nat.ne_of_lt h
  pure σ h := (sphere_bounded_pure σ h).2
  links v h := (vertices_ok v (vertex_lt sphere_bounded h)).link (star_ne_nil h)

theorem sphere_faceCount (k : Nat) (hk : k ≤ 5) :
    HasFaceCount sphere k ((List.range 70).map fun v => count v k).sum :=
  hasFaceCount_of_blocks (star sphere) count sphere_bounded (fun _ _ => mem_star)
    (fun v h => (vertices_ok v h).faces) hk

/-- The numbers of vertices, edges, triangles, tetrahedra and 4-simplices. -/
theorem sphere_faceCounts :
    HasFaceCount sphere 1 69 ∧ HasFaceCount sphere 2 1478 ∧ HasFaceCount sphere 3 5242 ∧
    HasFaceCount sphere 4 6385 ∧ HasFaceCount sphere 5 2554 :=
  ⟨sphere_faceCount 1 (by decide), sphere_faceCount 2 (by decide), sphere_faceCount 3 (by decide),
    sphere_faceCount 4 (by decide), sphere_faceCount 5 (by decide)⟩

/-- The alternating sum of these numbers, the Euler characteristic, is 2. -/
theorem eulerCharacteristic : (69 : Int) - 1478 + 5242 - 6385 + 2554 = 2 := by decide

/-- The complex is connected and its edge-path group is trivial. -/
theorem sphere_isSimplyConnected : IsSimplyConnected sphere :=
  (valid_of sphere_bounded vertices_ok (by decide +kernel) lines_ok (by decide +kernel)).isSimplyConnected

/-- The three facts together: a closed, simply connected combinatorial 4-manifold with Euler
characteristic 2. By Freedman's theorem (not formalized here) such a manifold is homeomorphic to the
4-sphere. Nothing here says whether it is *PL* homeomorphic to the standard one. -/
theorem khovanovSphere :
    IsClosedManifold 3 sphere ∧ IsSimplyConnected sphere ∧
    ∃ f₀ f₁ f₂ f₃ f₄ : Nat, HasFaceCount sphere 1 f₀ ∧ HasFaceCount sphere 2 f₁ ∧
      HasFaceCount sphere 3 f₂ ∧ HasFaceCount sphere 4 f₃ ∧ HasFaceCount sphere 5 f₄ ∧
      (f₀ : Int) - f₁ + f₂ - f₃ + f₄ = 2 :=
  ⟨sphere_isClosedManifold, sphere_isSimplyConnected, 69, 1478, 5242, 6385, 2554,
    sphere_faceCounts.1, sphere_faceCounts.2.1, sphere_faceCounts.2.2.1, sphere_faceCounts.2.2.2.1,
    sphere_faceCounts.2.2.2.2, eulerCharacteristic⟩

end KhovanovSphere
