# From OpenAI's exotic 4-sphere to a file with 69 vertices: what Lean can say

The [main project](../README.md) contains a 4-sphere with 69 vertices that was built to be the exotic
sphere of OpenAI's Khovanov-homology proof. This folder is an attempt to prove in Lean that it really is
that sphere, on top of OpenAI's own Lean files. It is a separate Lean project: it needs Mathlib and an
older Lean version, and building the main project does not touch it.

The attempt gets part of the way. **It does not prove that the file is an exotic sphere.** What is
missing is one geometric statement, spelled out below, plus a textbook theorem that Mathlib does not have.

## What is proved

OpenAI's definition of their manifold leaves some gluing maps open and picks them with the axiom of
choice. So Lean never says *which* maps were picked, and "the file is their sphere" cannot be the right
statement. What the definition describes is a family of smooth closed 4-manifolds `Glued C`, one for
every admissible choice `C : Choices`; their manifold is, by definition, the member
`Glued openAIChoices` (`glued_openAIChoices`).

**1. Every member of the family is exotic.** OpenAI proved this for the member they picked.

```lean
theorem glued_homeomorphic (C : Choices) : Nonempty (Glued C ≃ₜ StandardSphere)
theorem glued_exotic (C : Choices) : IsEmpty (Glued C ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere)
```

**2. The PL version of the Poincaré conjecture fails in dimension 4**, if two textbook theorems are
granted. There is a finite combinatorial 4-manifold whose polyhedron is homeomorphic to the 4-sphere,
and that no sequence of bistellar flips (Pachner moves) turns into the boundary of the 5-simplex.

```lean
theorem exists_exotic_PL_sphere (triangulation : TriangulationTheorem) (smoothing : SmoothingTheorem) :
    ∃ K, IsClosedManifold 3 K ∧ Nonempty (Polyhedron K ≃ₜ StandardSphere) ∧ ¬ IsSphere 4 K
```

**3. The file with 69 vertices is such a complex**, if the textbook smoothing theorem and one more thing
are granted: the file triangulates `Glued C` for *some* choice `C`.

```lean
theorem khovanovSphere_exotic (smoothing : SmoothingTheorem)
    (h : ∃ C : Choices, Triangulates KhovanovSphere.sphere (Glued C)) :
    Nonempty (Polyhedron KhovanovSphere.sphere ≃ₜ StandardSphere) ∧
      ¬ KhovanovSphere.IsSphere 4 KhovanovSphere.sphere
```

**4. Cerf's theorem is not needed.** In 2 and 3, the smoothing theorem can be replaced by a weaker statement:
in a smooth 4-manifold with a standard PL triangulation, every compact proper subset lies in an open copy of
ℝ⁴. This works because OpenAI's argument really shows that a tube around a certain torus lies in no such copy.

```lean
theorem glued_exists_not_engulfed (C : Choices) :
    ∃ T : Set (Glued C), IsCompact T ∧ T ≠ Set.univ ∧ ¬ Engulfed T
```

The weaker statement is still a hypothesis. [`ENGULFING.md`](ENGULFING.md) has a candidate proof of it, on
paper and not yet reviewed.

There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. The things
that are granted appear as hypotheses, in plain sight.

## What is not proved

- **`h`: that the file triangulates one of the glued manifolds.** This is the real gap. A proof would
  have to triangulate each smooth piece of the construction explicitly (a bundle of four-holed spheres
  over a pair of pants, three bars, four caps), match the pieces along their boundaries, and follow the
  flips down to 69 vertices. The construction was done by hand and by computer, outside Lean.
- **`SmoothingTheorem`**: a smooth closed 4-manifold with a smooth triangulation that is a PL sphere is
  diffeomorphic to the 4-sphere. (Munkres, Hirsch–Mazur; in this dimension the deep part is Cerf's
  theorem Γ₄ = 0.) By 4, `EngulfingTheorem` is enough.
- **`TriangulationTheorem`**: every smooth closed 4-manifold has a finite smooth triangulation that is a
  combinatorial manifold. (Whitehead 1940. Only used in 2.)

There is some evidence for `h`, none of it a proof. The small integer matrices that the triangulation was
built from are the ones in OpenAI's files (`Bridge/Tables.lean`, checked by Lean). And a second
triangulation, built independently from those matrices, again came out as a simply connected closed
4-manifold of Euler characteristic 2 (checked by computer, outside Lean). No sequence of flips between
the two triangulations was found.

Whether different choices give different exotic spheres is not addressed here.

## How "for every choice" works

`Bridge/Choices.lean` collects the four families of maps that OpenAI's definition picks, with exactly the
properties that the picks are guaranteed to have. `Bridge/EveryChoice.lean` then copies every definition
and theorem of theirs that depends on the picks, 8,176 of them, with an arbitrary `C : Choices` in
their place. The program that does this need not be trusted: each copy is an ordinary Lean declaration
that the kernel checks from scratch, and it would be refused if the proof used anything else about the
picks.

## What to read

To trust the statements, read `Bridge/Statement.lean` (smooth triangulations, the two textbook theorems),
`Bridge/Choices.lean`, the first lines of `Bridge/Flips.lean` and `Bridge/Triangulates.lean`,
`Bridge/Main.lean`, and `KhovanovSphere/Defs.lean` (complexes, flips, PL spheres; the same file as in
the main project).

| File | Content |
|---|---|
| `Bridge/Statement.lean` | definitions, and the two textbook theorems as statements |
| `Bridge/Standard.lean` | sanity check: the boundary of the 5-simplex smoothly triangulates the round 4-sphere |
| `Bridge/Flips.lean` | flips do not change the polyhedron, up to homeomorphism |
| `Bridge/Triangulates.lean` | what "the file triangulates this smooth manifold" means, and its consequences |
| `Bridge/Choices.lean` | the picks in OpenAI's definition |
| `Bridge/Abstract.lean`, `Bridge/EveryChoice.lean` | their proof, for every choice |
| `Bridge/Tables.lean` | the integers behind the triangulation, compared with OpenAI's constants |
| `Bridge/Main.lean` | theorems 1 to 3 |
| `Bridge/Engulfing.lean` | theorem 4 |

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```text
./setup.sh            # fetches 3,636 of OpenAI's Lean files, at a fixed commit
lake update
lake exe cache get    # Mathlib
lake build
```

Most of the time goes into OpenAI's files (about 1.5 million lines): plan for many hours on a normal
machine, and for memory, since single files needed up to 19 GB. `Bridge/EveryChoice.lean` took 25 minutes
and `Bridge/Main.lean` 4.

The part that does not need OpenAI's files, including the step from an exotic smooth 4-sphere to an exotic
PL one (`exists_exotic_PL_sphere_of_exotic`), builds in half a minute:

```text
lake build Bridge.Triangulates Bridge.Standard
```

### How it was checked here

Everything was compiled from source with Lean 4.34.1 on two cores and 16 GB of memory. All files of this
project, including the 8,176 copies, and all but the last 94 of OpenAI's files went through Lean's own
kernel. In those 94 the kernel needs far more memory than compiling does, so they were compiled with the
kernel check switched off (`debug.skipKernelTC`).

Then the theorems in 1 to 3, and everything they rest on, were checked from the axioms up by `con-ron`,
a separate type checker that comes with Lean 4.37.1. It accepted all 353,514 declarations, those from the
94 files included, in 14 minutes:

```text
con-ron --olean --search-path=… --constant=Bridge.glued_exotic --constant=Bridge.glued_homeomorphic \
  --constant=Bridge.exists_exotic_PL_sphere --constant=Bridge.khovanovSphere_exotic Bridge.Main
```

The same check was run on the theorems in `Bridge/Engulfing.lean`: 353,516 declarations, all accepted.

An ordinary `lake build` runs Lean's kernel on every file.

## Related work

V. Faber and M. Murphy, [*An 83-vertex triangulation of the OpenAI Lean Exotic
4-sphere*](https://arxiv.org/abs/2612.25448) (15 December 2026), triangulate OpenAI's other formally verified
exotic 4-sphere, the one from monopoles, and show on paper that the result is an exotic PL sphere. That an
exotic smooth 4-sphere gives an exotic PL one is classical.

## Credits

The exotic sphere and the proof that it is exotic are
[OpenAI's](https://github.com/openai/math); their Lean files are fetched, not included. The code here is
by Sean Mahdavian and Claude (Anthropic).

- J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940).
- J. Munkres, *Obstructions to the smoothing of piecewise-differentiable homeomorphisms*, Ann. of Math. 72
  (1960).
- J. Cerf, *Sur les difféomorphismes de la sphère de dimension trois (Γ₄ = 0)*, Lecture Notes in Math. 53
  (1968).
- M. Hirsch and B. Mazur, *Smoothings of piecewise linear manifolds*, Ann. of Math. Studies 80 (1974).
- U. Pachner, *P.L. homeomorphic manifolds are equivalent by elementary shellings*, European J. Combin. 12
  (1991).

Licensed under Apache-2.0 (see [`LICENSE`](../LICENSE)), like the files it builds on.
