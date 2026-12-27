# Avoiding Cerf's theorem: what is proved, and a candidate proof of the rest

*Written 26 December 2026. The Lean part is checked. The candidate proof below was drafted by Claude
and has not been reviewed by a topologist; treat it as a plan until someone has checked it.*

## The idea

`Bridge/Main.lean` assumes `SmoothingTheorem`: a smooth 4-manifold with a standard PL triangulation is
diffeomorphic to the 4-sphere. That contains Cerf's theorem Γ₄ = 0, which would be hard to formalize.

OpenAI's proof uses the standard sphere only once, to put a certain torus inside a smooth ball. So the
question is not "is this the round sphere?" but "does this torus fit in a ball?"

## What Lean checks (`Bridge/Engulfing.lean`)

Call a set *engulfed* if it lies in an open subset diffeomorphic to ℝ⁴.

- `glued_exists_not_engulfed`: for every choice `C`, the manifold `Glued C` has a compact proper subset (a
  closed tube around the torus) that is not engulfed.
- `exists_exotic_PL_sphere_of_engulfing` and `khovanovSphere_exotic_of_engulfing`: the two PL theorems of
  `Main.lean`, with `SmoothingTheorem` replaced by `EngulfingTheorem`.
- `engulfing_of_smoothing`: `SmoothingTheorem` implies `EngulfingTheorem`, so nothing more is assumed.

**Still assumed:** `EngulfingTheorem` (below), and `TriangulationTheorem` for the existence statement. For
the file with 69 vertices, the hypothesis that it triangulates some `Glued C` is untouched by all this.

## The missing statement

> **Engulfing theorem.** Let `h : |K| → M` be a smooth triangulation of a smooth 4-manifold by a PL
> 4-sphere `K`. Then every compact proper subset of `M` lies in an open subset diffeomorphic to ℝ⁴.

## Candidate proof

It uses standard PL topology and flows of vector fields, and no smoothing theory. Dimension 4 plays no
role. As a sanity check, that is consistent with exotic 7-spheres: they are PL standard, and any point
complement in them is diffeomorphic to ℝ⁷.

**Step 1: a collapsible piece.** Let `C ⊊ M` be compact. The open set `M \ C` is nonempty, so it contains a
point in the image of the interior of some 4-simplex `σ₀`. Choose a small 4-simplex `D ⊂ int σ₀` around it
with `h(D) ∩ C = ∅`, and let `B = |K| \ int D`. Then `C ⊆ h(B)`.

Since `|K|` is a PL sphere and `D` a PL ball in it, `B` is a PL 4-ball (Newman). A PL ball collapses, so some
linear subdivision of `K` contains a triangulation of `B` that collapses simplicially to a vertex. `h` is
still a smooth triangulation for the subdivision, because it is smooth and immersive on every smaller linear
simplex.

It remains to prove:

> **Lemma.** If a subcomplex `L` of a smooth triangulation of a closed manifold `M` collapses simplicially to
> a vertex, then `h(L)` is engulfed.

**Step 2: the lemma, one collapse at a time.** Induct on the number of elementary collapses. A vertex lies in a
coordinate ball. For the inductive step, let `L = L' ∪ {σ, τ}`, where `τ` is a codimension-one face of `σ` that
is a face of no other simplex of `L`, and suppose `h(L')` lies in an open `U'` diffeomorphic to ℝ⁴. Write
`σ = v * τ`. Then `σ ∩ L' = v * ∂τ`. For `x ∈ σ` let `m(x)` be its smallest barycentric coordinate at a vertex
of `τ`; so `m = 0` exactly on `v * ∂τ`.

1. *Choose ε.* The compact set `h({m = 0})` lies in `h(L') ⊆ U'`, so `h({x ∈ σ : m(x) ≤ ε}) ⊆ U'` for some
   `ε > 0`.
2. *Choose a vector field.* On `σ` take the constant field `v - c`, where `c` is the barycentre of `τ`. As `h`
   is a smooth embedding of the closed simplex `σ`, it extends to a smooth embedding of a neighbourhood of `σ`
   in its affine span, and the field extends to a smooth vector field on an open set of `M`. The compact set
   `h({m ≥ ε/2})` is disjoint from the closed set `h(L')`. Multiply by a cut-off function so that the field `X`
   is defined on all of `M`, vanishes near `h(L')` and on `h({m ≤ ε/2})`, and equals the original field on
   `h({m ≥ ε})`.
3. *Flow.* `M` is compact, so the flow of `X` exists for all time. If `τ` has `k` vertices, then along the flow in
   `σ` every coordinate at a vertex of `τ` decreases, all at the same rate, at most `1/k`, and at exactly `1/k`
   while `m ≥ ε`. Points of `σ` stay in `σ`, since the flow stops before `m` reaches 0 and the coordinates still
   add up to 1. So the time-`k` map `φ` satisfies `φ(h(σ)) ⊆ h({m ≤ ε}) ⊆ U'`, and `φ` is the identity on
   `h(L')`. Hence `φ(h(L)) ⊆ U'`.
4. *Pull back.* `φ` is a diffeomorphism of `M`, so `φ⁻¹(U')` is an open set diffeomorphic to ℝ⁴ that contains
   `h(L)`. ∎

## What a formal proof would need

- The extension of a smooth embedding of a closed simplex to a neighbourhood, and of a vector field along it
  to `M`.
- Complete flows of smooth vector fields on a compact manifold, smooth in the initial point.
- The PL facts in Step 1, starting from the definition by flips (`IsSphere`): after removing a small simplex,
  some subdivision collapses. It may be possible to get this directly from the sequence of flips, without
  Newman's theorem. This is probably the longest part.
- The bookkeeping between `SmoothTriangulation` and its subdivisions.

## Before picking this up again

Check whether someone has done it in the meantime:

- [TauCeti](https://github.com/TauCetiProject/TauCeti): their
  [geometric topology roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/GeometricTopology/README.md),
  "smooth implies PL", is working towards `TriangulationTheorem` (Cairns–Whitehead). In late December 2026 the
  last steps of the existence proof and the uniqueness were still open.
- Mathlib, for flows on compact manifolds and PL topology.
- [OpenAI's repository](https://github.com/openai/math), for a PL statement.
- arXiv, for papers citing
  [Faber and Murphy](https://arxiv.org/abs/2612.25448).

If `TriangulationTheorem` and `EngulfingTheorem` both get formal proofs, `exists_exotic_PL_sphere_of_engulfing`
becomes unconditional.

## References

- C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972), Chapter 3:
  collapsing, regular neighbourhoods, Newman's theorem.
- J. Munkres, *Elementary Differential Topology*, Ann. of Math. Studies 54 (1966), Chapter II: smooth
  triangulations.
