import Bridge.Statement

/-!
# A check of the definition: the boundary of the 5-simplex smoothly triangulates the standard sphere

The simplex with vertices `e₀, …, e₄, -(1,1,1,1,1)` in 5-space contains the origin; projecting its
boundary radially to the unit sphere is a smooth triangulation in the sense of `SmoothTriangulation`.
-/

open scoped Manifold ContDiff
open KhovanovSphere (vertices joinBoundary)

namespace Bridge.Standard
noncomputable section

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- the `i`-th vertex of the facet opposite `b` -/
def vert (b : Fin 6) (i : Fin 5) : ℕ := if (i : ℕ) < b then i else i + 1
def facet (b : Fin 6) : ℕ := 63 ^^^ 2 ^ (b : ℕ)

lemma vertices_facet : ∀ (b : Fin 6) (i : Fin 5), (vertices (facet b))[(i : ℕ)]? = some (vert b i) := by
  decide
lemma vert_injective (b : Fin 6) : Function.Injective (vert b) := by revert b; unfold Function.Injective; decide
lemma vert_ne (b : Fin 6) (i : Fin 5) : vert b i ≠ b := by revert b i; decide
lemma vert_lt (b : Fin 6) (i : Fin 5) : vert b i < 6 := by revert b i; decide
lemma vert_surj : ∀ (b : Fin 6) (v : Fin 6), (v : ℕ) ≠ b → ∃ i, vert b i = v := by decide
lemma mem_boundary (σ : ℕ) : σ ∈ joinBoundary 0 63 ↔ ∃ b : Fin 6, facet b = σ := by
  have : joinBoundary 0 63 = (List.finRange 6).map facet := by decide
  rw [this]; simp

lemma bary_sum (t : E4) : ∑ i, bary t i = 1 := by simp [bary, Fin.sum_univ_succ]

lemma point_eq (b : Fin 6) (t : E4) (v : ℕ) :
    facetPoint (facet b) t v = ∑ i : Fin 5, if vert b i = v then bary t i else 0 := by
  simp [facetPoint, vertices_facet]

lemma point_vert (b : Fin 6) (t : E4) (i : Fin 5) : facetPoint (facet b) t (vert b i) = bary t i := by
  rw [point_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ h; rw [ite_eq_right fun e => h (vert_injective b e)]
  · simp

lemma point_zero (b : Fin 6) (t : E4) (v : ℕ) (h : ∀ i, vert b i ≠ v) : facetPoint (facet b) t v = 0 := by
  rw [point_eq]; exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

lemma point_self (b : Fin 6) (t : E4) : facetPoint (facet b) t b = 0 := point_zero b t b (vert_ne b)

lemma point_large (b : Fin 6) (t : E4) (v : ℕ) (h : 6 ≤ v) : facetPoint (facet b) t v = 0 :=
  point_zero b t v fun i e => absurd (vert_lt b i) (by omega)

lemma sum_range_eq (b : Fin 6) (f : ℕ → ℝ) (hb : f b = 0) :
    ∑ v ∈ Finset.range 6, f v = ∑ i : Fin 5, f (vert b i) := by
  fin_cases b <;> simp_all [Finset.sum_range_succ, Fin.sum_univ_succ, vert, Fin.succ] <;> ring

lemma point_sum (b : Fin 6) (t : E4) : ∑ v ∈ Finset.range 6, facetPoint (facet b) t v = 1 := by
  rw [sum_range_eq b _ (point_self b t)]; simp [point_vert, bary_sum]

/-- the polyhedron in coordinates -/
lemma mem_polyhedron (x : ℕ → ℝ) : x ∈ Polyhedron (joinBoundary 0 63) ↔
    (∀ v, 0 ≤ x v) ∧ (∀ v, 6 ≤ v → x v = 0) ∧ ∑ v ∈ Finset.range 6, x v = 1 ∧ ∃ b : Fin 6, x b = 0 := by
  constructor
  · rintro ⟨σ, hσ, t, ht, rfl⟩
    obtain ⟨b, rfl⟩ := (mem_boundary σ).1 hσ
    refine ⟨fun v => ?_, point_large b t, point_sum b t, b, point_self b t⟩
    rw [point_eq]; exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [ht i, le_rfl]
  · rintro ⟨h0, hl, hs, b, hb⟩
    rw [sum_range_eq b x hb] at hs
    let t : E4 := WithLp.toLp 2 fun i => x (vert b i.succ)
    have e : ∀ i, bary t i = x (vert b i) := by
      intro i; refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.sum_univ_succ] at hs; simp only [bary, Fin.cons_zero, t]; linarith
      · simp [bary, t]
    refine ⟨facet b, (mem_boundary _).2 ⟨b, rfl⟩, t, fun i => by rw [e]; exact h0 _, ?_⟩
    funext v
    by_cases hv : ∃ i, vert b i = v
    · obtain ⟨i, rfl⟩ := hv; rw [point_vert, e]
    · rw [point_zero b t v fun i hi => hv ⟨i, hi⟩]
      by_cases h6 : 6 ≤ v
      · rw [hl v h6]
      · by_cases hvb : v = b
        · rw [hvb, hb]
        · exact absurd (vert_surj b ⟨v, by omega⟩ hvb) hv

/-- the linear map that sends the vertices to `e₀, …, e₄, -(1,…,1)` -/
def lin (x : ℕ → ℝ) : E5 := WithLp.toLp 2 fun v => x v - x 5
/-- a point of 5-space as a function of `v`, with value 0 at `v = 5` -/
def ext (y : E5) (v : ℕ) : ℝ := if h : v < 5 then y ⟨v, h⟩ else 0

lemma ext_lin (x : ℕ → ℝ) (c : ℝ) (v : ℕ) (h : v < 6) : ext (c • lin x) v = c * (x v - x 5) := by
  unfold ext; split_ifs with k
  · simp [lin]
  · rw [show v = 5 by omega]; ring

lemma lin_ne_zero {x : ℕ → ℝ} (hs : ∑ v ∈ Finset.range 6, x v = 1) (hb : ∃ b : Fin 6, x b = 0) :
    lin x ≠ 0 := by
  intro h; obtain ⟨b, hb⟩ := hb
  have e : ∀ v < 6, x v = x 5 := fun v hv => by
    have := ext_lin x 1 v hv; rw [h] at this; simp [ext] at this; linarith
  have z : ∀ v < 6, x v = 0 := fun v hv => by rw [e v hv, ← e b b.2, hb]
  rw [Finset.sum_eq_zero fun v hv => z v (Finset.mem_range.1 hv)] at hs; norm_num at hs

/-- radial projection -/
def proj (x : ℕ → ℝ) : E5 := ‖lin x‖⁻¹ • lin x

lemma proj_mem {x : ℕ → ℝ} (h : lin x ≠ 0) : proj x ∈ Metric.sphere (0 : E5) 1 := by
  rw [mem_sphere_zero_iff_norm, proj, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- recover barycentric coordinates from a positive multiple of a point with `x b = 0` -/
def level (b : ℕ) (y : E5) : ℝ := ∑ v ∈ Finset.range 6, (ext y v - ext y b)

lemma level_smul {x : ℕ → ℝ} (hs : ∑ v ∈ Finset.range 6, x v = 1) {b : Fin 6} (hb : x b = 0) (c : ℝ) :
    level b (c • lin x) = c := by
  unfold level
  rw [Finset.sum_congr rfl fun v hv => show _ = c * x v by
    rw [ext_lin x c v (Finset.mem_range.1 hv), ext_lin x c b b.2, hb]; ring, ← Finset.mul_sum, hs, mul_one]

lemma recover {x : ℕ → ℝ} (hs : ∑ v ∈ Finset.range 6, x v = 1) {b : Fin 6} (hb : x b = 0) {c : ℝ}
    (hc : c ≠ 0) {v : ℕ} (hv : v < 6) :
    (ext (c • lin x) v - ext (c • lin x) b) / level b (c • lin x) = x v := by
  rw [level_smul hs hb, ext_lin x c v hv, ext_lin x c b b.2, hb]; field_simp; ring

/-- the projection, on one facet, as a map from 4-space -/
def onFacet (b : Fin 6) (t : E4) : E5 := proj (facetPoint (facet b) t)

lemma facet_ne (b : Fin 6) (t : E4) : lin (facetPoint (facet b) t) ≠ 0 :=
  lin_ne_zero (point_sum b t) ⟨b, point_self b t⟩

lemma contDiff_bary (i : Fin 5) : ContDiff ℝ ∞ fun t : E4 => bary t i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [bary, Fin.cons_zero]; fun_prop
  · simp only [bary, Fin.cons_succ]; fun_prop

lemma contDiff_point (b : Fin 6) (v : ℕ) : ContDiff ℝ ∞ fun t : E4 => facetPoint (facet b) t v := by
  simp only [point_eq]
  exact ContDiff.sum fun i _ => by split_ifs; exacts [contDiff_bary i, contDiff_const]

lemma contDiff_lin (b : Fin 6) : ContDiff ℝ ∞ fun t : E4 => lin (facetPoint (facet b) t) := by
  rw [contDiff_euclidean]; exact fun v => (contDiff_point b v).sub (contDiff_point b 5)

lemma contDiff_onFacet (b : Fin 6) : ContDiff ℝ ∞ (onFacet b) := by
  have h := contDiff_lin b
  exact ((h.norm ℝ (facet_ne b)).inv fun t => norm_ne_zero_iff.2 (facet_ne b t)).smul h

instance : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩

def sphereMap (b : Fin 6) : E4 → StandardSphere :=
  Set.codRestrict (onFacet b) _ fun t => proj_mem (facet_ne b t)

lemma contMDiff_sphereMap (b : Fin 6) : ContMDiff (𝓡 4) (𝓡 4) ∞ (sphereMap b) :=
  (contDiff_onFacet b).contMDiff.codRestrict_sphere _

/-- central projection back to the facet -/
def back (b : Fin 6) (y : E5) : E4 := WithLp.toLp 2 fun i => (ext y (vert b i.succ) - ext y b) / level b y

lemma back_onFacet (b : Fin 6) (t : E4) : back b (sphereMap b t) = t := by
  ext i
  have := recover (point_sum b t) (point_self b t)
    (inv_ne_zero (norm_ne_zero_iff.2 (facet_ne b t))) (vert_lt b i.succ)
  rw [point_vert] at this
  exact this

lemma differentiable_ext (v : ℕ) : Differentiable ℝ fun y : E5 => ext y v := by
  unfold ext; split_ifs <;> fun_prop

lemma differentiableAt_back (b : Fin 6) (t : E4) : DifferentiableAt ℝ (back b) (sphereMap b t) := by
  have hl : level b (sphereMap b t : E5) ≠ 0 := by
    have := level_smul (point_sum b t) (point_self b t) ‖lin (facetPoint (facet b) t)‖⁻¹
    change level b (‖lin (facetPoint (facet b) t)‖⁻¹ • lin (facetPoint (facet b) t)) ≠ 0
    rw [this]; exact inv_ne_zero (norm_ne_zero_iff.2 (facet_ne b t))
  have hd : Differentiable ℝ (level b) := by
    unfold level; exact Differentiable.fun_sum fun v _ => (differentiable_ext v).sub (differentiable_ext b)
  rw [differentiableAt_euclidean]
  intro i
  have h1 : DifferentiableAt ℝ (fun y : E5 => ext y (vert b i.succ) - ext y b) (sphereMap b t) :=
    ((differentiable_ext _).sub (differentiable_ext _)) _
  have h2 : DifferentiableAt ℝ (fun y : E5 => (level b y)⁻¹) (sphereMap b t) := (hd _).fun_inv hl
  have h3 := h1.fun_mul h2
  simpa only [back, div_eq_mul_inv] using h3

lemma injective_mfderiv (b : Fin 6) (t : E4) :
    Function.Injective (mfderiv (𝓡 4) (𝓡 4) (sphereMap b) t) := by
  have h1 : MDifferentiableAt (𝓡 4) (𝓡 4) (sphereMap b) t :=
    (contMDiff_sphereMap b).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (Subtype.val : StandardSphere → E5) (sphereMap b t) :=
    (contMDiff_coe_sphere (n := 4) (m := ∞)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E5) (𝓡 4) (back b) (sphereMap b t) :=
    (differentiableAt_back b t).mdifferentiableAt
  have h4 := h3.comp (sphereMap b t) h2
  have e : (back b ∘ (Subtype.val : StandardSphere → E5)) ∘ sphereMap b = id := funext (back_onFacet b)
  have k := mfderiv_comp t h4 h1
  rw [e, mfderiv_id] at k
  intro u v huv
  have := congrArg (mfderiv (𝓡 4) (𝓡 4) (back b ∘ (Subtype.val : StandardSphere → E5)) (sphereMap b t)) huv
  have hu := DFunLike.congr_fun k u; have hv := DFunLike.congr_fun k v
  simp only [ContinuousLinearMap.id_apply] at hu hv
  exact hu.trans (this.trans hv.symm)

/-! ### The homeomorphism -/

lemma continuous_lin : Continuous lin := by
  unfold lin; exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v => (continuous_apply _).sub (continuous_apply _))

lemma facts (x : Polyhedron (joinBoundary 0 63)) :
    ∑ v ∈ Finset.range 6, x.val v = 1 ∧ ∃ b : Fin 6, x.val b = 0 :=
  ((mem_polyhedron _).1 x.2).2.2

lemma lin_ne (x : Polyhedron (joinBoundary 0 63)) : lin x.val ≠ 0 := lin_ne_zero (facts x).1 (facts x).2

def toSphere (x : Polyhedron (joinBoundary 0 63)) : StandardSphere := ⟨proj x.val, proj_mem (lin_ne x)⟩

lemma continuous_toSphere : Continuous toSphere := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : Polyhedron (joinBoundary 0 63) => lin x.val :=
    continuous_lin.comp continuous_subtype_val
  exact (h.norm.inv₀ fun x => norm_ne_zero_iff.2 (lin_ne x)).smul h

lemma injective_toSphere : Function.Injective toSphere := by
  intro x y h
  obtain ⟨hx0, hxl, hxs, b, hb⟩ := (mem_polyhedron _).1 x.2
  obtain ⟨hy0, hyl, hys, c, hc⟩ := (mem_polyhedron _).1 y.2
  have h' : ‖lin x.val‖⁻¹ • lin x.val = ‖lin y.val‖⁻¹ • lin y.val := congrArg Subtype.val h
  set p := ‖lin x.val‖⁻¹ with hp
  set q := ‖lin y.val‖⁻¹ with hq
  have pp : 0 < p := inv_pos.2 (norm_pos_iff.2 (lin_ne x))
  have qp : 0 < q := inv_pos.2 (norm_pos_iff.2 (lin_ne y))
  have e : ∀ v < 6, p * (x.val v - x.val 5) = q * (y.val v - y.val 5) := fun v hv => by
    rw [← ext_lin _ _ v hv, ← ext_lin _ _ v hv, h']
  -- comparing at the zeros of both sides, the two constants agree
  have k : p * x.val 5 = q * y.val 5 := by
    have h1 := e b b.2; have h2 := e c c.2; rw [hb] at h1; rw [hc] at h2
    have h3 := mul_nonneg qp.le (hy0 b); have h4 := mul_nonneg pp.le (hx0 c); nlinarith
  have e' : ∀ v < 6, p * x.val v = q * y.val v := fun v hv => by have := e v hv; nlinarith
  have pq : p = q := by
    have h1 := Finset.sum_congr rfl fun v hv => e' v (Finset.mem_range.1 hv)
    rwa [← Finset.mul_sum, ← Finset.mul_sum, hxs, hys, mul_one, mul_one] at h1
  apply Subtype.ext; funext v
  by_cases hv : v < 6
  · have := e' v hv; rw [pq] at this; exact mul_left_cancel₀ qp.ne' this
  · rw [hxl v (by omega), hyl v (by omega)]

lemma surjective_toSphere : Function.Surjective toSphere := by
  intro y
  obtain ⟨b, -, hb⟩ := (Finset.univ : Finset (Fin 6)).exists_min_image (fun v => ext y.val v) ⟨0, Finset.mem_univ _⟩
  have hb' : ∀ v < 6, ext y.val b ≤ ext y.val v := fun v hv => hb ⟨v, hv⟩ (Finset.mem_univ _)
  have h5 : ext y.val 5 = 0 := by simp [ext]
  have hl : 0 < level b y.val := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun v hv => sub_nonneg.2 (hb' v (Finset.mem_range.1 hv))) fun h => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.2 (hb' v (Finset.mem_range.1 hv))).1 h.symm
    have b0 : ext y.val b = 0 := by have := z 5 (by simp); linarith
    have y0 : (y.val : E5) = 0 := by
      ext v; have := z v (Finset.mem_range.2 (by omega)); rw [b0] at this; simpa [ext] using this
    have := y.2; rw [mem_sphere_zero_iff_norm, y0, norm_zero] at this; norm_num at this
  let x : ℕ → ℝ := fun v => if v < 6 then (ext y.val v - ext y.val b) / level b y.val else 0
  have hx : ∀ v < 6, x v = (ext y.val v - ext y.val b) / level b y.val := fun v hv => ite_eq_left hv
  have mem : x ∈ Polyhedron (joinBoundary 0 63) := by
    refine (mem_polyhedron x).2 ⟨fun v => ?_, fun v hv => ite_eq_right (by omega), ?_, b, ?_⟩
    · by_cases hv : v < 6
      · rw [hx v hv]; exact div_nonneg (sub_nonneg.2 (hb' v hv)) hl.le
      · exact (ite_eq_right hv).ge
    · rw [Finset.sum_congr rfl fun v hv => hx v (Finset.mem_range.1 hv), ← Finset.sum_div]; exact div_self hl.ne'
    · rw [hx b b.2, sub_self, zero_div]
  refine ⟨⟨x, mem⟩, Subtype.ext ?_⟩
  have e : lin x = (level b y.val)⁻¹ • y.val := by
    ext v; have hv : (v : ℕ) < 6 := by omega
    simp only [lin, hx v hv, hx 5 (by norm_num), h5, PiLp.smul_apply, smul_eq_mul]
    rw [show ext y.val v = y.val v by simp [ext]]; ring
  change ‖lin x‖⁻¹ • lin x = y.val
  rw [e, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, norm_inv, Real.norm_of_nonneg hl.le, inv_inv,
    smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

lemma isCompact_solidSimplex : IsCompact solidSimplex := by
  have c : IsClosed solidSimplex := by
    rw [show solidSimplex = ⋂ i, {t | 0 ≤ bary t i} by ext; simp [solidSimplex]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (contDiff_bary i).continuous
  refine Metric.isCompact_of_isClosed_isBounded c (Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨2, fun t ht => ?_⟩)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have h0 : ∀ i, 0 ≤ t i := fun i => by simpa [bary] using ht i.succ
  have h1 : ∑ i, t i ≤ 1 := by simpa [bary] using ht 0
  have h2 : ∀ i, t i ≤ 1 := fun i => (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans h1
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖t i‖ ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_of_nonneg (h0 i)]; exact pow_le_one₀ (h0 i) (h2 i)
    _ = 4 := by simp

instance : CompactSpace (Polyhedron (joinBoundary 0 63)) := by
  rw [← isCompact_iff_compactSpace]
  have e : Polyhedron (joinBoundary 0 63) = ⋃ b : Fin 6, facetPoint (facet b) '' solidSimplex := by
    ext x; simp only [Polyhedron, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨σ, h, t, ht, rfl⟩; obtain ⟨b, rfl⟩ := (mem_boundary σ).1 h; exact ⟨b, t, ht, rfl⟩
    · rintro ⟨b, t, ht, rfl⟩; exact ⟨_, (mem_boundary _).2 ⟨b, rfl⟩, t, ht, rfl⟩
  rw [e]
  exact isCompact_iUnion fun b => isCompact_solidSimplex.image (continuous_pi fun v => (contDiff_point b v).continuous)

def homeomorph : Polyhedron (joinBoundary 0 63) ≃ₜ StandardSphere :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toSphere ⟨injective_toSphere, surjective_toSphere⟩)
    continuous_toSphere

lemma uniqueDiffOn_solidSimplex : UniqueDiffOn ℝ solidSimplex := by
  refine uniqueDiffOn_convex ?_ ?_
  · rw [show solidSimplex = ⋂ i, {t | 0 ≤ bary t i} by ext; simp [solidSimplex]]
    refine convex_iInter fun i => ?_
    intro s hs t ht p q hp hq hpq
    have : bary (p • s + q • t) i = p * bary s i + q * bary t i := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [bary, Fin.cons_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]; linear_combination -hpq
      · simp [bary]
    simp only [Set.mem_ofPred_eq] at hs ht ⊢; rw [this]; positivity
  · let c : E4 := WithLp.toLp 2 fun _ => (1 / 5 : ℝ)
    have o : IsOpen {t : E4 | ∀ i, 0 < bary t i} := by
      rw [show {t : E4 | ∀ i, 0 < bary t i} = ⋂ i, {t | 0 < bary t i} by ext; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (contDiff_bary i).continuous
    refine ⟨c, mem_interior.2 ⟨_, fun t ht i => (ht i).le, o, fun i => ?_⟩⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [bary, c]; norm_num
    · simp [bary, c]

/-- The boundary of the 5-simplex is a smooth triangulation of the standard 4-sphere. -/
theorem smoothTriangulation : Nonempty (SmoothTriangulation (joinBoundary 0 63) StandardSphere) := by
  classical
  let f : ℕ → E4 → StandardSphere := fun σ => if h : ∃ b, facet b = σ then sphereMap h.choose else sphereMap 0
  have hf : ∀ σ ∈ joinBoundary 0 63, ∃ b, facet b = σ ∧ f σ = sphereMap b := fun σ hσ => by
    have h := (mem_boundary σ).1 hσ; exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩
  refine ⟨⟨homeomorph, f, fun σ h t ht => ?_, fun σ h => ?_, fun σ h t ht => ?_⟩⟩
  · obtain ⟨b, rfl, e⟩ := hf σ h; rw [e]; rfl
  · obtain ⟨b, rfl, e⟩ := hf σ h; rw [e]; exact (contMDiff_sphereMap b).contMDiffOn
  · obtain ⟨b, rfl, e⟩ := hf σ h; rw [e, mfderivWithin_eq_mfderiv]
    · exact injective_mfderiv b t
    · exact (uniqueDiffOn_solidSimplex t ht).uniqueMDiffWithinAt
    · exact (contMDiff_sphereMap b).mdifferentiableAt (by simp)

/-- It is also a PL sphere in the sense used for our file, so the hypotheses of `SmoothingTheorem` can be met. -/
theorem isSphere : KhovanovSphere.IsSphere 4 (joinBoundary 0 63) := .simplexBoundary _ 63 (by decide) (List.Perm.refl _)

end
end Bridge.Standard
