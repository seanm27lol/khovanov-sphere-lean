/-!
# Finite simplicial complexes, combinatorial manifolds and simple connectivity

Everything a reader has to trust is in this file. It uses only core Lean.

A *simplex* is a finite set of natural numbers (its vertices), written in binary: vertex `v`
belongs to `σ` exactly when bit `v` of `σ` is set. A *complex* is the list of its facets.
-/

namespace KhovanovSphere

/-- A finite set of vertices, encoded in binary. -/
abbrev Simplex := Nat

/-- A complex, given by its facets. -/
abbrev Complex := List Simplex

/-- The vertices of a simplex, in increasing order. -/
def vertices (σ : Simplex) : List Nat := (List.range (σ.log2 + 1)).filter fun v => σ.testBit v

/-- The number of vertices of a simplex. -/
def card (σ : Simplex) : Nat := (vertices σ).length

/-- `τ` is a face of `σ`: every vertex of `τ` is a vertex of `σ`. -/
def IsFaceOf (τ σ : Simplex) : Bool := τ &&& σ == τ

/-- `τ` is a nonempty simplex of the complex `K`. -/
def IsSimplexOf (K : Complex) (τ : Simplex) : Prop := τ ≠ 0 ∧ ∃ σ ∈ K, IsFaceOf τ σ

/-- The facets of `K` that contain the vertex `v`. -/
def star (K : Complex) (v : Nat) : Complex := K.filter fun σ => σ.testBit v

/-- The link of the vertex `v`: the facets containing `v`, with `v` removed. -/
def link (K : Complex) (v : Nat) : Complex := (star K v).map fun σ => σ ^^^ 2 ^ v

/-- The facets of `A * ∂B`, for disjoint `A` and `B`. -/
def joinBoundary (A B : Simplex) : Complex := (vertices B).map fun b => (A ||| B) ^^^ 2 ^ b

/-- `L` arises from the `d`-dimensional complex `K` by the bistellar flip (Pachner move) that
replaces `A * ∂B` by `∂A * B`. The star of `A` has to be exactly `A * ∂B`, and `B` has to be new. -/
structure Flip (d : Nat) (K L : Complex) (A B : Simplex) : Prop where
  nonempty_left : A ≠ 0
  nonempty_right : B ≠ 0
  disjoint : A &&& B = 0
  size : card A + card B = d + 2
  star : (K.filter fun σ => IsFaceOf A σ).Perm (joinBoundary A B)
  fresh : ∀ σ ∈ K, IsFaceOf B σ = false
  result : L.Perm ((K.filter fun σ => !IsFaceOf A σ) ++ joinBoundary B A)

/-- Combinatorial (PL) `d`-spheres: complexes that bistellar flips turn into the boundary of a
`(d+1)`-simplex. By Pachner's theorem these are exactly the PL triangulated `d`-spheres. -/
inductive IsSphere (d : Nat) : Complex → Prop
  | simplexBoundary (K : Complex) (σ : Simplex) (size : card σ = d + 2)
      (h : K.Perm (joinBoundary 0 σ)) : IsSphere d K
  | flip (K L : Complex) (A B : Simplex) (h : Flip d K L A B) (hL : IsSphere d L) : IsSphere d K

/-- `K` is a closed combinatorial (PL) manifold of dimension `d + 1`: its facets are distinct and
have `d + 2` vertices, and the link of every vertex is a combinatorial `d`-sphere. -/
structure IsClosedManifold (d : Nat) (K : Complex) : Prop where
  nonempty : K ≠ []
  nodup : K.Nodup
  pure : ∀ σ ∈ K, card σ = d + 2
  links : ∀ v, IsSimplexOf K (2 ^ v) → IsSphere d (link K v)

/-- `K` has exactly `n` simplices with `k` vertices. -/
def HasFaceCount (K : Complex) (k n : Nat) : Prop :=
  ∃ F : List Simplex, F.Nodup ∧ (∀ τ, τ ∈ F ↔ IsSimplexOf K τ ∧ card τ = k) ∧ F.length = n

/-- Two vertices joined by a path of edges of `K`. -/
inductive EdgePath (K : Complex) : Nat → Nat → Prop
  | refl (a : Nat) : EdgePath K a a
  | step (a b c : Nat) (σ : Simplex) (h : EdgePath K a b) (hσ : σ ∈ K)
      (hb : σ.testBit b) (hc : σ.testBit c) : EdgePath K a c

/-- Groups (core Lean has no such class; this is Mathlib's `Group`, stripped down). -/
class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A labelling of ordered edges by elements of `G` is *flat* if going round any triangle, possibly
degenerate, gives the identity. Flat labellings are the homomorphisms from the edge-path
groupoid of `K` to `G`. -/
def IsFlat {G : Type} [Grp G] (K : Complex) (g : Nat → Nat → G) : Prop :=
  ∀ σ ∈ K, ∀ a b c, σ.testBit a → σ.testBit b → σ.testBit c → Grp.mul (g a b) (g b c) = g a c

/-- `K` is simply connected: any two vertices are joined by an edge path, and every flat labelling,
in every group, is a coboundary. The second condition says that every homomorphism from the
edge-path group of `K` is trivial, which happens exactly when that group is trivial. -/
structure IsSimplyConnected (K : Complex) : Prop where
  connected : ∀ a b, IsSimplexOf K (2 ^ a) → IsSimplexOf K (2 ^ b) → EdgePath K a b
  flat_trivial : ∀ (G : Type) [Grp G] (g : Nat → Nat → G), IsFlat K g →
    ∃ h : Nat → G, ∀ σ ∈ K, ∀ a b, σ.testBit a → σ.testBit b → g a b = Grp.mul (Grp.inv (h a)) (h b)

end KhovanovSphere
