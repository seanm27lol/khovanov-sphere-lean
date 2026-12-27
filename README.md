# A triangulated Khovanov sphere, checked in Lean

This repository contains an explicit triangulation of a 4-sphere with 69 vertices and 2,554
four-dimensional simplices, together with Lean 4 proofs that it is what it should be:

- a closed combinatorial (PL) 4-manifold: the link of every vertex is a PL 3-sphere;
- simply connected;
- of Euler characteristic 2.

By Freedman's theorem, such a manifold is homeomorphic to the 4-sphere. That last step is a
citation and is not formalized here.

The triangulation was built to be the sphere `OAI.Geometry.ExoticSphere.CappedManifold` in OpenAI's
December 12, 2026 Lean proof, the one whose exoticness argument runs on Khovanov homology.

## What is *not* proved here

- **That this sphere is exotic.** Nothing in this repository shows that it is not PL homeomorphic to
  the standard 4-sphere. That claim rests entirely on OpenAI's proof.
- **That this triangulation is OpenAI's sphere.** The gluing recipe was translated by hand from
  their Lean source. The homology classes of the seam circles, the framings and the bar pairings
  were compared with that source and agreed, but there is no formal proof of the identification.

The [`bridge`](bridge/README.md) folder, a separate Lean project on top of OpenAI's files, narrows this
down. OpenAI's definition leaves some gluing maps to the axiom of choice; the folder proves that the
result is exotic for every choice, and that this triangulation is an exotic PL sphere *if* it triangulates
one of those manifolds, granting a textbook smoothing theorem. That *if* is still open.
A note there also has a [candidate proof](bridge/ENGULFING.md), not yet reviewed, that would make the
smoothing theorem unnecessary.

Repeated attempts to simplify the triangulation to the 6-vertex sphere got stuck at 69 vertices.
That is not evidence of exoticness: the Akbulut–Kirby spheres AK(2) and AK(3), which are known to be
standard, got stuck in the same tests (at 28 and 32 vertices).

## The theorem

```lean
theorem KhovanovSphere.khovanovSphere :
    IsClosedManifold 3 sphere ∧ IsSimplyConnected sphere ∧
    ∃ f₀ f₁ f₂ f₃ f₄ : Nat, HasFaceCount sphere 1 f₀ ∧ HasFaceCount sphere 2 f₁ ∧
      HasFaceCount sphere 3 f₂ ∧ HasFaceCount sphere 4 f₃ ∧ HasFaceCount sphere 5 f₄ ∧
      (f₀ : Int) - f₁ + f₂ - f₃ + f₄ = 2
```

The numbers of simplices are 69, 1478, 5242, 6385 and 2554 (`sphere_faceCounts`).

To trust the result, read [`KhovanovSphere/Defs.lean`](KhovanovSphere/Defs.lean), which has every
definition used in the statement, and check that `sphere` in `KhovanovSphere/Data/Facets.lean` is the
list in [`data/facets.txt`](data/facets.txt), with vertex sets written in binary. The rest is checked
by Lean.

Two definitions deserve a look:

- **`IsSphere d`** means that bistellar flips (Pachner moves) turn the complex into the boundary of
  a simplex. By Pachner's theorem, these are exactly the PL triangulated spheres.
- **`IsSimplyConnected`** says that any two vertices are joined by an edge path, and that every flat
  labelling of the edges by elements of a group, for every group, is a coboundary. The second part
  says that the edge-path group has no nontrivial homomorphism to any group, so it is trivial.
  `Sanity.lean` shows that a circle fails this definition.

## How the proof works

Each fact has a certificate that was found by a search outside Lean. Lean then checks it with a small
program that is proved correct in this repository.

| Fact | Certificate | Checker |
|---|---|---|
| Vertex links are 3-spheres | 12,335 bistellar flips over 69 links | `Flips.lean` |
| Simply connected | a word for each edge and a 1,083-line equational proof in 3 generators | `Words.lean`, `Connectivity.lean` |
| Numbers of simplices | none; merge sort inside the kernel | `Faces.lean` |
| Assembly and final statements | | `Certificate.lean`, `Main.lean` |

The main project uses core Lean only, without Mathlib. It has no `sorry`, no added axioms and no
`native_decide`. The computations run in Lean's kernel (`decide +kernel`), and the final theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```text
lake --wfail build
lake env lean scripts/axioms.lean
```

This took about five and a half minutes on two cores. The files in `KhovanovSphere/Data` are
generated from the plain-text certificates in `data/` by `python3 scripts/generate.py`; the script
does not have to be trusted.

The compiled proofs were also replayed with `lake env leanchecker KhovanovSphere`, and the export of
`khovanovSphere` was accepted by [nanoda](https://github.com/ammkrn/nanoda_lib), a separate Lean type
checker written in Rust.

## Where this could go

- A formal proof that this triangulation triangulates one of the manifolds that OpenAI's construction
  gives (the hypothesis `h` in [`bridge`](bridge/README.md)).
- A proof of exoticness that stays in the PL category and applies to this complex directly.

## Credits

The sphere and the proof that it is exotic are OpenAI's. The triangulation, the certificates and the
Lean code here are by Sean Mahdavian and Claude (Anthropic).

- U. Pachner, *P.L. homeomorphic manifolds are equivalent by elementary shellings*, European J.
  Combin. 12 (1991).
- M. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982).
- R. Gompf, *Killing the Akbulut–Kirby 4-sphere, with relevance to the Andrews–Curtis and Schoenflies
  problems*, Topology 30 (1991).

## License

Apache-2.0; see [`LICENSE`](LICENSE).
