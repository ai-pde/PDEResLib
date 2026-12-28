import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergenceCharts

/-!
# Divergence theorem in ℝⁿ — local computations

Second part of `GeneralizedDivergence` (split for file size; no statement was changed):
cutoffs and the reduction to compact support, the flat/shear case of the local computation,
the partition of unity subordinate to the chart cover, and the surface integral in a chart.
-/

noncomputable section

namespace GeneralizedDivergenceStandalone

/-
=== GeneralizedDivergence.Cutoff ===


-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold

/-
# Step 1: reduction to compactly supported functions (paper proof step 1, §3.1)

A smooth cutoff `φ ∈ C_c^∞(O)` with `φ ≡ 1` on the compact set `Ω̄ ⊆ O`
lets us replace `u ∈ C¹(O)` by `φu ∈ C¹_c(ℝⁿ)` without changing either
side of the divergence theorem.

This file also proves the **vanishing-integral lemma** (paper's Lemma
"Partial FTC for Compactly Supported C¹ Functions", total form): the
integral of a directional derivative of a compactly supported `C¹`
function is zero, on *any* finite-dimensional normed space.  Instead of
the paper's Fubini-and-FTC argument we integrate by parts
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) against a cutoff
that is `≡ 1` on a neighborhood of the support, so both sides collapse.

Everything is recorded at `C¹` regularity (mathlib's Urysohn lemma is
smoothness-polymorphic, so we can ask for `C¹` directly). -/

variable {m : ℕ}

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth cutoff** (paper's Lemma "Smooth Cutoff Function", §3.1), on
any finite-dimensional normed space: for `K` compact inside open `O`
there is `φ ∈ C¹_c(O)`, `0 ≤ φ ≤ 1`, with `φ ≡ 1` on `K`. -/
theorem exists_cutoff' {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      EqOn φ 1 K ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  have hdisj : Disjoint (interior L)ᶜ K :=
    Set.disjoint_left.mpr fun x hx hxK ↦ hx (hKL hxK)
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := 1) 𝓘(ℝ, E)
      isOpen_interior.isClosed_compl hK.isClosed hdisj
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, ?_, hf1, hf01⟩
  · refine HasCompactSupport.intro hL fun x hx ↦ ?_
    have hmem : x ∈ (interior L)ᶜ := fun hint ↦ hx (interior_subset hint)
    simpa using hf0 hmem
  · refine subset_trans (closure_minimal ?_ hL.isClosed) hLO
    intro x hx
    by_contra hxL
    have hmem : x ∈ (interior L)ᶜ := fun hint ↦ hxL (interior_subset hint)
    exact hx (by simpa using hf0 hmem)

omit [FiniteDimensional ℝ E] in
/-- Off the (closed) support, the derivative vanishes. -/
theorem fderiv_eq_zero_of_notMem_tsupport {u : E → ℝ} {x : E}
    (hx : x ∉ tsupport u) : fderiv ℝ u x = 0 := by
  have h : u =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [h.fderiv_eq]
  simp

omit [FiniteDimensional ℝ E] in
/-- The directional derivative of a compactly supported function is
compactly supported. -/
theorem hasCompactSupport_fderiv_apply {u : E → ℝ}
    (hcs : HasCompactSupport u) (v : E) :
    HasCompactSupport fun x ↦ fderiv ℝ u x v := by
  refine HasCompactSupport.intro hcs fun x hx ↦ ?_
  rw [fderiv_eq_zero_of_notMem_tsupport hx]
  rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The vanishing-integral lemma** (paper's "Partial FTC", total
form): `∫ Du·v = 0` for compactly supported `C¹` functions, on any
finite-dimensional space with a Haar measure.  Proof: integrate by
parts against a cutoff `φ ≡ 1` near `supp u`; both boundary-free sides
collapse. -/
theorem integral_fderiv_eq_zero' {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hcs : HasCompactSupport u) (v : E) :
    ∫ x, fderiv ℝ u x v ∂μ = 0 := by
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hcs isOpen_univ (subset_univ _)
  obtain ⟨φ, hφC, hφcs, -, hφ1, -⟩ := exists_cutoff' hL isOpen_univ (subset_univ _)
  have hφu : ∀ x, φ x * fderiv ℝ u x v = fderiv ℝ u x v := by
    intro x
    by_cases hx : x ∈ tsupport u
    · rw [hφ1 (interior_subset (hKL hx)), Pi.one_apply, one_mul]
    · rw [fderiv_eq_zero_of_notMem_tsupport hx]
      simp
  have hφ'u : ∀ x, fderiv ℝ φ x v * u x = 0 := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hloc : φ =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [isOpen_interior.mem_nhds (hKL hx)] with y hy
        exact hφ1 (interior_subset hy)
      rw [hloc.fderiv_eq]
      simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hDu : Continuous fun x ↦ fderiv ℝ u x v :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have int1 : Integrable (fun x ↦ fderiv ℝ φ x v * u x) μ :=
    (integrable_zero _ _ _).congr (ae_of_all _ fun x ↦ (hφ'u x).symm)
  have int2' : Integrable (fun x ↦ fderiv ℝ u x v) μ :=
    hDu.integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply hcs v)
  have int2 : Integrable (fun x ↦ φ x * fderiv ℝ u x v) μ :=
    int2'.congr (ae_of_all _ fun x ↦ (hφu x).symm)
  have int3 : Integrable (fun x ↦ φ x * u x) μ :=
    (hφC.continuous.mul hu.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable int1 int2 int3
    (fun x _ ↦ (hφC.differentiable one_ne_zero) x)
    (fun x _ ↦ (hu.differentiable one_ne_zero) x)
  calc ∫ x, fderiv ℝ u x v ∂μ
      = ∫ x, φ x * fderiv ℝ u x v ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ (hφu x).symm)
    _ = - ∫ x, fderiv ℝ φ x v * u x ∂μ := key
    _ = 0 := by simp [hφ'u]

end Generic

/-- **Smooth cutoff on ℝⁿ** (paper's Lemma "Smooth Cutoff Function",
§3.1). -/
theorem exists_cutoff {K O : Set (EN m)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ φ : (EN m) → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      EqOn φ 1 K ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 :=
  exists_cutoff' hK hO hKO

/-- On `Ω`, `φ ≡ 1` forces `D(φu) = Du` (paper part 1: "Left side").
No differentiability of `u` is needed: `φ * u` and `u` agree on a
neighborhood of `x`, so their derivatives agree. -/
theorem fderiv_cutoff_mul {φ u : (EN m) → ℝ} {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hφ1 : EqOn φ 1 (closure Ω)) {x : (EN m)} (hx : x ∈ Ω) :
    fderiv ℝ (fun y ↦ φ y * u y) x = fderiv ℝ u x := by
  have hev : (fun y ↦ φ y * u y) =ᶠ[𝓝 x] u := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hφ1 (subset_closure hy), Pi.one_apply, one_mul]
  exact hev.fderiv_eq

/-- On `∂Ω ⊆ Ω̄`, `φ ≡ 1` gives `φu = u` (paper part 1: "Right side"). -/
theorem eqOn_cutoff_mul_frontier {φ u : (EN m) → ℝ} {Ω : Set (EN m)}
    (hφ1 : EqOn φ 1 (closure Ω)) :
    EqOn (fun y ↦ φ y * u y) u (frontier Ω) := by
  intro x hx
  show φ x * u x = u x
  rw [hφ1 (frontier_subset_closure hx), Pi.one_apply, one_mul]

/-- The cutoff product is `C¹` with compact support (paper part 1,
Claims 1–2: product rule plus `supp(φu) ⊆ supp φ`; the extension by
zero outside `O` is handled by gluing the two open regions `O` and
`(supp φ)ᶜ`, no explicit `tilde f` construction needed). -/
theorem contDiff_cutoff_mul {φ u : (EN m) → ℝ} {O : Set (EN m)} (hO : IsOpen O)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O)
    (hu : ContDiffOn ℝ 1 u O) :
    ContDiff ℝ 1 (fun y ↦ φ y * u y) ∧
      HasCompactSupport (fun y ↦ φ y * u y) := by
  constructor
  · rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn fun x _ ↦ ?_
    by_cases hx : x ∈ O
    · exact ⟨O, hO, hx, (hφ.contDiffOn.mul hu).mono Set.inter_subset_right⟩
    · refine ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl,
        fun h ↦ hx (hφO h), ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport hy.2, zero_mul]
  · exact hφc.mul_right

end


/-
=== GeneralizedDivergence.LocalComputation ===

# Step 3: the direct computation over a flat chart (paper proof step 3, §3.3)

The heart of the proof, with the rigid motion normalized away
(`T = id`): for `u ∈ C¹_c(ℝⁿ)` and `g ∈ C¹(ℝⁿ⁻¹)`,

    ∫_{Σ_g} Du·w  =  ∫_{ℝⁿ⁻¹} u(z, g z) ⟨(-∇g z, 1), w⟩ dz ,

split into the vertical direction (pure FTC) and the horizontal
directions (the shear `v(z, s) = u(z, g z + s)`, chain rule, and the
vanishing integral of `v_{x_i}` — the latter via the cutoff
integration-by-parts lemma from `Divergence.Cutoff`, sliced at fixed
height).

Everything here is stated for a *global* `C¹` function `g` and a
*globally* compactly supported `u` — no cylinder is needed at this
stage; localization happens in `Main`.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {m : ℕ}

/-! ### The product split `ℝⁿ = ℝⁿ⁻¹ × ℝ` as a measure identity -/

/-- Lebesgue measure on `(EN m)` is the product measure through the
`WithLp` identification — the Fubini workhorse for every iterated
integral in this file (paper: "By Fubini's theorem…"). -/
theorem measurePreserving_toLp :
    MeasurePreserving (WithLp.toLp 2 : (EM m) × ℝ → (EN m))
      (volume.prod volume) volume := by
  have h := WithLp.volume_preserving_toLp (EM m) ℝ
  rwa [Measure.volume_eq_prod] at h

/-! ### Elementary derivative helpers -/

/-- Derivative of an affine line `t ↦ p + t • v`. -/
private lemma hasDerivAt_line {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (p v : F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p + t • v) v t₀ := by
  simpa using ((hasDerivAt_id t₀).smul_const v).const_add p

private lemma contDiff_toLp_pair :
    ContDiff ℝ 1 fun q : (EM m) × ℝ ↦ (WithLp.toLp 2 q : (EN m)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).symm.contDiff

/-- The vertical line through `(z, ·)` as a curve in `(EN m)` has constant
derivative `e₃ = (0, 1)`. -/
private lemma hasDerivAt_vertLine (z : (EM m)) (a s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ (WithLp.toLp 2 (z, a + s') : (EN m)))
      (WithLp.toLp 2 (0, 1)) s := by
  have hEq : ∀ s' : ℝ, (WithLp.toLp 2 (z, a + s') : (EN m))
      = WithLp.toLp 2 (z, a) + s' • WithLp.toLp 2 (0, 1) := by
    intro s'
    apply EN_ext <;> simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hEq)
  exact hasDerivAt_line _ _ s

/-- Fixed-height slices of compactly supported functions on `(EN m)` are
compactly supported on `(EM m)`. -/
private lemma hasCompactSupport_slice_horiz {f : (EN m) → ℝ}
    (hcs : HasCompactSupport f) (s : ℝ) :
    HasCompactSupport fun z : (EM m) ↦ f (WithLp.toLp 2 (z, s)) := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : (EM m)) R) fun z hz ↦ ?_
  by_contra h0
  have hmem : (WithLp.toLp 2 (z, s) : (EN m)) ∈ tsupport f := subset_closure h0
  have hnorm : ‖(WithLp.toLp 2 (z, s) : (EN m))‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR hmem
  exact hz (by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le_norm_toLp z s).trans hnorm)

/-- Vertical slices of compactly supported functions on `(EN m)` are
compactly supported on `ℝ`. -/
private lemma hasCompactSupport_slice_vert {f : (EN m) → ℝ}
    (hcs : HasCompactSupport f) (z : (EM m)) :
    HasCompactSupport fun s : ℝ ↦ f (WithLp.toLp 2 (z, s)) := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun s hs ↦ ?_
  by_contra h0
  have hmem : (WithLp.toLp 2 (z, s) : (EN m)) ∈ tsupport f := subset_closure h0
  have hnorm : ‖(WithLp.toLp 2 (z, s) : (EN m))‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR hmem
  exact hs (by
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (abs_snd_le_norm_toLp z s).trans hnorm)

/-- Composition with `graphMap` preserves compact support (the graph of
`g` over a bounded set is bounded horizontally). -/
private lemma hasCompactSupport_comp_graphMap {f : (EN m) → ℝ}
    (hcs : HasCompactSupport f) (g : (EM m) → ℝ) :
    HasCompactSupport fun z : (EM m) ↦ f (graphMap g z) := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : (EM m)) R) fun z hz ↦ ?_
  by_contra h0
  have hmem : graphMap g z ∈ tsupport f := subset_closure h0
  have hnorm : ‖graphMap g z‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR hmem
  exact hz (by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le_norm_toLp z (g z)).trans hnorm)

/-- Differentiating a fixed-height slice: the slice derivative in the
direction `w'` is the ambient derivative in the direction `(w', 0)`. -/
private lemma fderiv_slice {f : (EN m) → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ)
    (z w' : (EM m)) :
    fderiv ℝ (fun z' : (EM m) ↦ f (WithLp.toLp 2 (z', s))) z w'
      = fderiv ℝ f (WithLp.toLp 2 (z, s)) (WithLp.toLp 2 (w', 0)) := by
  set ι : (EM m) → (EN m) := fun z' ↦ WithLp.toLp 2 (z', s) with hι
  have hιC : ContDiff ℝ 1 ι :=
    contDiff_toLp_pair.comp (contDiff_id.prodMk contDiff_const)
  have hcurve : ∀ t : ℝ, ι (z + t • w') = ι z + t • (WithLp.toLp 2 (w', 0) : (EN m)) := by
    intro t
    apply EN_ext <;> simp [hι]
  -- left side as a line derivative
  have hsliceC : ContDiff ℝ 1 fun z' ↦ f (ι z') := hf.comp hιC
  have hf' : HasFDerivAt (fun z' ↦ f (ι z'))
      (fderiv ℝ (fun z' ↦ f (ι z')) z) (z + (0 : ℝ) • w') := by
    simpa using ((hsliceC.differentiable one_ne_zero) z).hasFDerivAt
  have hL := hf'.comp_hasDerivAt (f := fun t : ℝ ↦ z + t • w') 0 (hasDerivAt_line z w' 0)
  -- right side as the line derivative of `f` along the moved line
  have hg' : HasFDerivAt f (fderiv ℝ f (ι z)) (ι z + (0 : ℝ) • WithLp.toLp 2 (w', 0)) := by
    simpa using ((hf.differentiable one_ne_zero) (ι z)).hasFDerivAt
  have hR := hg'.comp_hasDerivAt (f := fun t : ℝ ↦ ι z + t • (WithLp.toLp 2 (w', 0) : EN m)) 0
    (hasDerivAt_line (ι z) (WithLp.toLp 2 (w', 0)) 0)
  have hR' : HasDerivAt (fun t : ℝ ↦ f (ι (z + t • w')))
      (fderiv ℝ f (ι z) (WithLp.toLp 2 (w', 0))) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq hR (Eventually.of_forall fun t ↦ ?_)
    show f (ι (z + t • w')) = f (ι z + t • WithLp.toLp 2 (w', 0))
    rw [hcurve t]
  exact hL.unique hR'

/-- The vertical shear `(z, s) ↦ (z, g z + s)` as a homeomorphism of
`ℝⁿ⁻¹ × ℝ`. -/
private def shearHomeo {g : (EM m) → ℝ} (hg : Continuous g) :
    ((EM m) × ℝ) ≃ₜ ((EM m) × ℝ) where
  toFun q := (q.1, g q.1 + q.2)
  invFun q := (q.1, q.2 - g q.1)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk
    ((hg.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub (hg.comp continuous_fst))

/-! ### The shear map (paper part 3, "the function v") -/

/-- The shear `v(z, s) = u(z, g z + s)`, straightening the graph of `g`
to the plane `s = 0`. -/
def shear (g : (EM m) → ℝ) (u : (EN m) → ℝ) : (EN m) → ℝ :=
  fun p ↦ u (WithLp.toLp 2 (horiz p, g (horiz p) + vert p))

private lemma contDiff_shearMap {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun p : (EN m) ↦ (WithLp.toLp 2 (horiz p, g (horiz p) + vert p) : (EN m)) := by
  have hh : ContDiff ℝ 1 horiz :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).contDiff
  have hv : ContDiff ℝ 1 vert :=
    contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).contDiff
  exact contDiff_toLp_pair.comp (hh.prodMk ((hg.comp hh).add hv))

/-- The shear of a `C¹` function is `C¹` (composition of `C¹` maps;
paper's Lemma "Compact Support of v", first sentence). -/
theorem contDiff_shear {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) {u : (EN m) → ℝ}
    (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (shear g u) :=
  hu.comp (contDiff_shearMap hg)

/-- The shear of a compactly supported function is compactly supported.
(Unlike the paper, no cylinder is needed: `supp u ⊆ B(0, R)` forces
`‖z‖ ≤ R` and `|g z + s| ≤ R`, and `g` is bounded on the compact disk,
so `s` is bounded too.) -/
theorem hasCompactSupport_shear {g : (EM m) → ℝ} (hg : Continuous g)
    {u : (EN m) → ℝ} (hcs : HasCompactSupport u) :
    HasCompactSupport (shear g u) := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (EM m)) R).exists_bound_of_continuousOn
    hg.continuousOn
  set K : Set (EN m) := {p | ‖horiz p‖ ≤ R ∧ |vert p| ≤ R + C} with hK
  have hKclosed : IsClosed K :=
    (isClosed_le (continuous_norm.comp continuous_horiz) continuous_const).inter
      (isClosed_le continuous_vert.abs continuous_const)
  have hKbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : (EN m))) (r := R + (R + C))).subset ?_
    rintro p ⟨h1, h2⟩
    have : ‖p‖ ≤ ‖horiz p‖ + |vert p| := by
      conv_lhs => rw [← toLp_horiz_vert p]
      exact norm_toLp_le _ _
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  refine HasCompactSupport.intro
    (Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd) fun p hp ↦ ?_
  by_contra h0
  have hmem : (WithLp.toLp 2 (horiz p, g (horiz p) + vert p) : (EN m)) ∈ tsupport u :=
    subset_closure h0
  have hnorm : ‖(WithLp.toLp 2 (horiz p, g (horiz p) + vert p) : (EN m))‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR hmem
  have h1 : ‖horiz p‖ ≤ R := (norm_fst_le_norm_toLp _ _).trans hnorm
  have h2 : |g (horiz p) + vert p| ≤ R := (abs_snd_le_norm_toLp _ _).trans hnorm
  have h3 : |g (horiz p)| ≤ C := by
    have := hC (horiz p) (by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact h1)
    simpa [Real.norm_eq_abs] using this
  have h4 : |vert p| ≤ |g (horiz p) + vert p| + |g (horiz p)| := by
    have heq : vert p = g (horiz p) + vert p + -g (horiz p) := by ring
    calc |vert p| = ‖g (horiz p) + vert p + -g (horiz p)‖ := by
          rw [Real.norm_eq_abs, ← heq]
      _ ≤ ‖g (horiz p) + vert p‖ + ‖-g (horiz p)‖ := norm_add_le _ _
      _ = |g (horiz p) + vert p| + |g (horiz p)| := by
          rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hp ⟨h1, h4.trans (add_le_add h2 h3)⟩

/-- **Chain rule for the shear** (paper part 3, "By the chain rule"):
for a horizontal direction `w'`,
`D v (z,s) (w',0) = D u (z, g z + s) (w', ∇g z · w')`. -/
theorem fderiv_shear_horizontal {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g)
    {u : (EN m) → ℝ} (hu : ContDiff ℝ 1 u) (p : (EN m)) (w' : (EM m)) :
    fderiv ℝ (shear g u) p (WithLp.toLp 2 (w', 0))
      = fderiv ℝ u (WithLp.toLp 2 (horiz p, g (horiz p) + vert p))
          (WithLp.toLp 2 (w', fderiv ℝ g (horiz p) w')) := by
  set v : (EN m) := WithLp.toLp 2 (w', 0) with hv
  -- LHS as a line derivative
  have hL : HasDerivAt (fun t : ℝ ↦ shear g u (p + t • v))
      (fderiv ℝ (shear g u) p v) 0 := by
    have hf' : HasFDerivAt (shear g u) (fderiv ℝ (shear g u) p) (p + (0 : ℝ) • v) := by
      simpa using (((contDiff_shear hg hu).differentiable one_ne_zero) p).hasFDerivAt
    have h := hf'.comp_hasDerivAt (f := fun t : ℝ ↦ p + t • v) 0 (hasDerivAt_line p v 0)
    exact h
  -- the same curve written through the graph coordinates
  have hcurve : ∀ t : ℝ, shear g u (p + t • v)
      = u (WithLp.toLp 2 (horiz p + t • w', g (horiz p + t • w') + vert p)) := by
    intro t
    have h1 : horiz (p + t • v) = horiz p + t • w' := by simp [hv]
    have h2 : vert (p + t • v) = vert p := by simp [hv]
    show u (WithLp.toLp 2 (horiz (p + t • v), g (horiz (p + t • v)) + vert (p + t • v))) = _
    rw [h1, h2]
  -- RHS as the line derivative of `u` along the graph curve
  have hγ2 : HasDerivAt (fun t : ℝ ↦ g (horiz p + t • w') + vert p)
      (fderiv ℝ g (horiz p) w') 0 := by
    have hgd : HasFDerivAt g (fderiv ℝ g (horiz p)) (horiz p + (0 : ℝ) • w') := by
      simpa using ((hg.differentiable one_ne_zero) (horiz p)).hasFDerivAt
    simpa using (hgd.comp_hasDerivAt (f := fun t : ℝ ↦ horiz p + t • w') 0
      (hasDerivAt_line (horiz p) w' 0)).add_const (vert p)
  have hγ1 : HasDerivAt (fun t : ℝ ↦ horiz p + t • w') w' 0 := hasDerivAt_line _ _ 0
  have hpair := hγ1.prodMk hγ2
  have htoLp : HasDerivAt
      (fun t : ℝ ↦ (WithLp.toLp 2 (horiz p + t • w', g (horiz p + t • w') + vert p) : (EN m)))
      (WithLp.toLp 2 (w', fderiv ℝ g (horiz p) w')) 0 := by
    have hP : HasFDerivAt (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).symm
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).symm : ((EM m) × ℝ) →L[ℝ] (EN m))
        ((horiz p + (0 : ℝ) • w', g (horiz p + (0 : ℝ) • w') + vert p) : (EM m) × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).symm.hasFDerivAt
    exact hP.comp_hasDerivAt
      (f := fun t : ℝ ↦ (horiz p + t • w', g (horiz p + t • w') + vert p)) 0 hpair
  have hu' : HasFDerivAt u
      (fderiv ℝ u (WithLp.toLp 2 (horiz p, g (horiz p) + vert p)))
      (WithLp.toLp 2 (horiz p + (0 : ℝ) • w', g (horiz p + (0 : ℝ) • w') + vert p) : (EN m)) := by
    simpa using ((hu.differentiable one_ne_zero)
      (WithLp.toLp 2 (horiz p, g (horiz p) + vert p))).hasFDerivAt
  have hR := hu'.comp_hasDerivAt (f := fun t : ℝ ↦
    (WithLp.toLp 2 (horiz p + t • w', g (horiz p + t • w') + vert p) : EN m)) 0 htoLp
  have hL' : HasDerivAt
      (fun t : ℝ ↦ u (WithLp.toLp 2 (horiz p + t • w', g (horiz p + t • w') + vert p)))
      (fderiv ℝ (shear g u) p v) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq hL ?_
    exact Eventually.of_forall fun t ↦ (hcurve t).symm
  exact hL'.unique hR

/-! ### The two directional computations -/

/-- **Vertical direction** (paper part 3, "For i = n"): FTC along the
last coordinate, `∫_{Σ_g} ∂ₙu = ∫_{ℝⁿ⁻¹} u(z, g z) dz`. -/
theorem flat_vertical {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) {u : (EN m) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    ∫ x in subgraphSet g, fderiv ℝ u x (WithLp.toLp 2 (0, 1))
      = ∫ z : (EM m), u (graphMap g z) := by
  set e3 : (EN m) := WithLp.toLp 2 (0, 1) with he3
  set F : (EM m) × ℝ → ℝ := fun q ↦ fderiv ℝ u (WithLp.toLp 2 q) e3 with hF
  set R : Set ((EM m) × ℝ) := {q : (EM m) × ℝ | q.2 < g q.1} with hRdef
  -- Step A: transfer to the product space
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (EM m) × ℝ → (EN m)) :=
    (MeasurableEquiv.toLp 2 ((EM m) × ℝ)).measurableEmbedding
  have hstepA : ∫ x in subgraphSet g, fderiv ℝ u x e3
      = ∫ q in R, F q ∂(volume.prod volume) :=
    (measurePreserving_toLp.setIntegral_preimage_emb hemb
      (fun x ↦ fderiv ℝ u x e3) (subgraphSet g)).symm
  -- continuity, support, measurability
  have hDu : Continuous fun x : (EN m) ↦ fderiv ℝ u x e3 :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFc : Continuous F :=
    hDu.comp (WithLp.prod_continuous_toLp 2 (EM m) ℝ)
  have hFcs : HasCompactSupport F :=
    (hasCompactSupport_fderiv_apply hcs e3).comp_homeomorph
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).toHomeomorph.symm
  have hR : MeasurableSet R :=
    measurableSet_lt measurable_snd (hg.continuous.measurable.comp measurable_fst)
  have hFint : Integrable F (volume.prod volume) :=
    hFc.integrable_of_hasCompactSupport hFcs
  -- Step B: Fubini
  have hstepB : ∫ q in R, F q ∂(volume.prod volume)
      = ∫ z : (EM m), ∫ s in Iio (g z), F (z, s) := by
    rw [← integral_indicator hR, integral_prod _ (hFint.indicator hR)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    show (∫ s : ℝ, R.indicator F (z, s)) = ∫ s in Iio (g z), F (z, s)
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp [Set.indicator_apply, hRdef, Set.mem_Iio, Set.mem_ofPred_eq]
  -- Step C: the inner FTC
  have hstepC : ∀ z : (EM m), ∫ s in Iio (g z), F (z, s) = u (graphMap g z) := by
    intro z
    set h : ℝ → ℝ := fun s ↦ u (WithLp.toLp 2 (z, s)) with hh
    have hhC : ContDiff ℝ 1 h :=
      hu.comp (contDiff_toLp_pair.comp (contDiff_const.prodMk contDiff_id))
    have hhcs : HasCompactSupport h := hasCompactSupport_slice_vert hcs z
    have hderiv : ∀ s, F (z, s) = deriv h s := by
      intro s
      have hcurve : HasDerivAt (fun s' : ℝ ↦ (WithLp.toLp 2 (z, s') : (EN m))) e3 s := by
        have := hasDerivAt_vertLine z 0 s
        simpa using this
      have hu'' : HasFDerivAt u (fderiv ℝ u (WithLp.toLp 2 (z, s)))
          (WithLp.toLp 2 (z, s)) :=
        ((hu.differentiable one_ne_zero) _).hasFDerivAt
      exact ((hu''.comp_hasDerivAt s hcurve).deriv).symm
    calc ∫ s in Iio (g z), F (z, s)
        = ∫ s in Iio (g z), deriv h s :=
          setIntegral_congr_fun measurableSet_Iio fun s _ ↦ hderiv s
      _ = ∫ s in Iic (g z), deriv h s := setIntegral_congr_set Iio_ae_eq_Iic
      _ = h (g z) := HasCompactSupport.integral_Iic_deriv_eq hhC hhcs (g z)
      _ = u (graphMap g z) := rfl
  rw [hstepA, hstepB]
  exact integral_congr_ae (ae_of_all _ fun z ↦ hstepC z)

/-- **Horizontal directions** (paper part 3, "Now fix i ∈ {1,…,n−1}"):
shift by the shear, kill `∫ v_{x_i}` by the vanishing-integral lemma in
each horizontal slice, and what survives is the graph term,
`∫_{Σ_g} Du·(w',0) = −∫_{ℝⁿ⁻¹} u(z, g z) (∇g z · w') dz`. -/
theorem flat_horizontal {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) {u : (EN m) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (w' : (EM m)) :
    ∫ x in subgraphSet g, fderiv ℝ u x (WithLp.toLp 2 (w', 0))
      = -∫ z : (EM m), u (graphMap g z) * fderiv ℝ g z w' := by
  set v : (EN m) := WithLp.toLp 2 (w', 0) with hv
  set e3 : (EN m) := WithLp.toLp 2 (0, 1) with he3
  set F : (EM m) × ℝ → ℝ := fun q ↦ fderiv ℝ u (WithLp.toLp 2 q) v with hF
  set R : Set ((EM m) × ℝ) := {q : (EM m) × ℝ | q.2 < g q.1} with hRdef
  set R₀ : Set ((EM m) × ℝ) := {q : (EM m) × ℝ | q.2 < 0} with hR₀def
  -- Step A: transfer to the product space
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (EM m) × ℝ → (EN m)) :=
    (MeasurableEquiv.toLp 2 ((EM m) × ℝ)).measurableEmbedding
  have hstepA : ∫ x in subgraphSet g, fderiv ℝ u x v
      = ∫ q in R, F q ∂(volume.prod volume) :=
    (measurePreserving_toLp.setIntegral_preimage_emb hemb
      (fun x ↦ fderiv ℝ u x v) (subgraphSet g)).symm
  -- Step B: the shear change of variables
  set Sh : (EM m) × ℝ → (EM m) × ℝ := fun q ↦ (q.1, g q.1 + q.2) with hSh
  have hShmp : MeasurePreserving Sh (volume.prod volume) (volume.prod volume) := by
    have h := (MeasurePreserving.id (volume : Measure (EM m))).skew_product
      (g := fun z s ↦ g z + s)
      ((hg.continuous.measurable.comp measurable_fst).add measurable_snd)
      (ae_of_all _ fun z ↦ (measurePreserving_add_left volume (g z)).map_eq)
    exact h
  have hcoe : ⇑(shearHomeo hg.continuous) = Sh := rfl
  have hShemb : MeasurableEmbedding Sh := by
    have h := (shearHomeo hg.continuous).measurableEmbedding
    rwa [hcoe] at h
  have hShcont : Continuous Sh := by
    have h := (shearHomeo hg.continuous).continuous
    rwa [hcoe] at h
  have hSpre : Sh ⁻¹' R = R₀ := by
    ext q
    simp only [hSh, hRdef, hR₀def, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hstepB : ∫ q in R, F q ∂(volume.prod volume)
      = ∫ q in R₀, F (Sh q) ∂(volume.prod volume) := by
    rw [← hShmp.setIntegral_preimage_emb hShemb F R, hSpre]
  -- Step C: the pointwise chain-rule split
  set A : (EM m) × ℝ → ℝ := fun q ↦ fderiv ℝ (shear g u) (WithLp.toLp 2 q) v with hA
  set B : (EM m) × ℝ → ℝ :=
    fun q ↦ fderiv ℝ g q.1 w' * fderiv ℝ u (WithLp.toLp 2 (Sh q)) e3 with hB
  have hsplit : ∀ q : (EM m) × ℝ, F (Sh q) = A q - B q := by
    intro q
    have hfsh := fderiv_shear_horizontal hg hu (WithLp.toLp 2 q) w'
    have hq1 : horiz (WithLp.toLp 2 q) = q.1 := rfl
    have hq2 : vert (WithLp.toLp 2 q) = q.2 := rfl
    rw [hq1, hq2] at hfsh
    have hdir : (WithLp.toLp 2 (w', fderiv ℝ g q.1 w') : (EN m))
        = v + (fderiv ℝ g q.1 w') • e3 := by
      apply EN_ext <;> simp [hv, he3]
    rw [hdir, map_add, map_smul, smul_eq_mul] at hfsh
    have hFq : F (Sh q)
        = fderiv ℝ u (WithLp.toLp 2 (q.1, g q.1 + q.2)) v := rfl
    have hAq : A q = fderiv ℝ (shear g u) (WithLp.toLp 2 q)
        (WithLp.toLp 2 (w', 0)) := rfl
    have hBq : B q = fderiv ℝ g q.1 w'
        * fderiv ℝ u (WithLp.toLp 2 (q.1, g q.1 + q.2)) e3 := rfl
    rw [hFq, hAq, hBq]
    linarith [hfsh]
  -- integrability of the pieces
  have hAc : Continuous A :=
    (((contDiff_shear hg hu).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp (WithLp.prod_continuous_toLp 2 (EM m) ℝ)
  have hAcs : HasCompactSupport A :=
    (hasCompactSupport_fderiv_apply
      (hasCompactSupport_shear hg.continuous hcs) v).comp_homeomorph
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).toHomeomorph.symm
  have hAint : Integrable A (volume.prod volume) :=
    hAc.integrable_of_hasCompactSupport hAcs
  have hB2c : Continuous fun q : (EM m) × ℝ ↦ fderiv ℝ u (WithLp.toLp 2 (Sh q)) e3 :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      ((WithLp.prod_continuous_toLp 2 (EM m) ℝ).comp hShcont)
  have hB2cs : HasCompactSupport fun q : (EM m) × ℝ ↦ fderiv ℝ u (WithLp.toLp 2 (Sh q)) e3 := by
    have h := (hasCompactSupport_fderiv_apply hcs e3).comp_homeomorph
      ((shearHomeo hg.continuous).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).toHomeomorph.symm)
    have hcoe2 : ⇑((shearHomeo hg.continuous).trans
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).toHomeomorph.symm)
        = fun q : (EM m) × ℝ ↦ (WithLp.toLp 2 (Sh q) : (EN m)) := rfl
    rw [hcoe2] at h
    exact h
  have hBc : Continuous B :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      continuous_fst).mul hB2c
  have hBcs : HasCompactSupport B := hB2cs.mul_left
  have hBint : Integrable B (volume.prod volume) :=
    hBc.integrable_of_hasCompactSupport hBcs
  have hR₀ : MeasurableSet R₀ := measurableSet_lt measurable_snd measurable_const
  -- Step D: the shear term integrates to zero, slice by slice
  have hregion : R₀ = (univ : Set (EM m)) ×ˢ Iio (0 : ℝ) := by
    ext q
    simp [hR₀def]
  have hDzero : ∫ q in R₀, A q ∂(volume.prod volume) = 0 := by
    rw [hregion, ← Measure.prod_restrict, Measure.restrict_univ]
    have hAint' : Integrable A (volume.prod (volume.restrict (Iio (0 : ℝ)))) := by
      have h := hAint.restrict (s := (univ : Set (EM m)) ×ˢ Iio (0 : ℝ))
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
    have hswap := integral_integral_swap (f := fun z s ↦ A (z, s)) hAint'
    -- ∫ z ∫ s, A = ∫ s ∫ z, A ; inner z-integral vanishes for each s
    have hinner : ∀ s : ℝ, ∫ z : (EM m), A (z, s) = 0 := by
      intro s
      have hψC : ContDiff ℝ 1 fun z : (EM m) ↦ shear g u (WithLp.toLp 2 (z, s)) :=
        (contDiff_shear hg hu).comp
          (contDiff_toLp_pair.comp (contDiff_id.prodMk contDiff_const))
      have hψcs : HasCompactSupport fun z : (EM m) ↦ shear g u (WithLp.toLp 2 (z, s)) :=
        hasCompactSupport_slice_horiz
          (hasCompactSupport_shear hg.continuous hcs) s
      have hcongr : ∀ z : (EM m), A (z, s)
          = fderiv ℝ (fun z' : (EM m) ↦ shear g u (WithLp.toLp 2 (z', s))) z w' := by
        intro z
        exact (fderiv_slice (contDiff_shear hg hu) s z w').symm
      rw [integral_congr_ae (ae_of_all _ hcongr)]
      exact integral_fderiv_eq_zero' hψC hψcs w'
    calc ∫ q, A q ∂(volume.prod (volume.restrict (Iio (0:ℝ))))
        = ∫ z, ∫ s, A (z, s) ∂(volume.restrict (Iio (0:ℝ))) :=
          integral_prod _ hAint'
      _ = ∫ s, (∫ z : (EM m), A (z, s)) ∂(volume.restrict (Iio (0:ℝ))) := hswap
      _ = 0 := by simp [hinner]
  -- Step E: the graph term via FTC
  have hEterm : ∫ q in R₀, B q ∂(volume.prod volume)
      = ∫ z : (EM m), u (graphMap g z) * fderiv ℝ g z w' := by
    rw [hregion, ← Measure.prod_restrict, Measure.restrict_univ]
    have hBint' : Integrable B (volume.prod (volume.restrict (Iio (0 : ℝ)))) := by
      have := hBint.restrict (s := univ ×ˢ Iio (0:ℝ))
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
    rw [integral_prod _ hBint']
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    show (∫ s in Iio (0:ℝ), B (z, s)) = u (graphMap g z) * fderiv ℝ g z w'
    -- inner: ∫ s in Iio 0, Dg·w' * ∂ₙu(z, gz+s) = Dg·w' * u(z, g z)
    have hk : ∀ s : ℝ, fderiv ℝ u (WithLp.toLp 2 (z, g z + s)) e3
        = deriv (fun s' ↦ u (WithLp.toLp 2 (z, g z + s'))) s := by
      intro s
      have hcurve := hasDerivAt_vertLine z (g z) s
      have hu'' : HasFDerivAt u (fderiv ℝ u (WithLp.toLp 2 (z, g z + s)))
          (WithLp.toLp 2 (z, g z + s)) :=
        ((hu.differentiable one_ne_zero) _).hasFDerivAt
      exact ((hu''.comp_hasDerivAt s hcurve).deriv).symm
    have hkC : ContDiff ℝ 1 fun s' : ℝ ↦ u (WithLp.toLp 2 (z, g z + s')) :=
      hu.comp (contDiff_toLp_pair.comp
        (contDiff_const.prodMk (contDiff_const.add contDiff_id)))
    have hkcs : HasCompactSupport fun s' : ℝ ↦ u (WithLp.toLp 2 (z, g z + s')) := by
      have h := (hasCompactSupport_slice_vert hcs z).comp_homeomorph
        (Homeomorph.addLeft (g z))
      exact h
    calc ∫ s in Iio (0:ℝ), B (z, s)
        = ∫ s in Iio (0:ℝ), fderiv ℝ g z w'
            * deriv (fun s' ↦ u (WithLp.toLp 2 (z, g z + s'))) s := by
          refine setIntegral_congr_fun measurableSet_Iio fun s _ ↦ ?_
          have hBzs : B (z, s)
              = fderiv ℝ g z w' * fderiv ℝ u (WithLp.toLp 2 (z, g z + s)) e3 := rfl
          rw [hBzs, hk s]
      _ = fderiv ℝ g z w'
            * ∫ s in Iio (0:ℝ), deriv (fun s' ↦ u (WithLp.toLp 2 (z, g z + s'))) s :=
          integral_const_mul _ _
      _ = fderiv ℝ g z w' * u (graphMap g z) := by
          rw [setIntegral_congr_set Iio_ae_eq_Iic,
            HasCompactSupport.integral_Iic_deriv_eq hkC hkcs 0]
          simp only [add_zero]
          rfl
      _ = u (graphMap g z) * fderiv ℝ g z w' := mul_comm _ _
  -- assemble
  calc ∫ x in subgraphSet g, fderiv ℝ u x v
      = ∫ q in R₀, F (Sh q) ∂(volume.prod volume) := by rw [hstepA, hstepB]
    _ = ∫ q in R₀, (A q - B q) ∂(volume.prod volume) :=
        setIntegral_congr_fun hR₀ fun q _ ↦ hsplit q
    _ = (∫ q in R₀, A q ∂(volume.prod volume))
          - ∫ q in R₀, B q ∂(volume.prod volume) :=
        integral_sub hAint.integrableOn hBint.integrableOn
    _ = -∫ z : (EM m), u (graphMap g z) * fderiv ℝ g z w' := by
        rw [hDzero, hEterm, zero_sub]

/-- **The flat divergence identity** (paper part 3, "In summary"):
combining the two directions,

    ∫_{Σ_g} Du·w = ∫_{ℝⁿ⁻¹} u(z, g z) · (⟨ν_g z, w⟩ · J_g z) dz ,

since `⟨ν_g z, w⟩ · J_g z = ⟨(-∇g z, 1), w⟩` — the paper's "1 = a/a
trick" run in reverse. -/
theorem flat_divergence {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) {u : (EN m) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (w : (EN m)) :
    ∫ x in subgraphSet g, fderiv ℝ u x w
      = ∫ z : (EM m), u (graphMap g z) * (⟪unitNormal g z, w⟫ * jac g z) := by
  have hw : w = WithLp.toLp 2 (horiz w, 0) + vert w • WithLp.toLp 2 (0, 1) := by
    apply EN_ext <;> simp
  -- pointwise split of the direction
  have hptsplit : ∀ x : (EN m), fderiv ℝ u x w
      = fderiv ℝ u x (WithLp.toLp 2 (horiz w, 0))
        + vert w * fderiv ℝ u x (WithLp.toLp 2 (0, 1)) := by
    intro x
    conv_lhs => rw [hw]
    rw [map_add, map_smul, smul_eq_mul]
  -- integrand algebra on the right side
  have halg : ∀ z : (EM m), u (graphMap g z) * (⟪unitNormal g z, w⟫ * jac g z)
      = -(u (graphMap g z) * fderiv ℝ g z (horiz w))
        + vert w * u (graphMap g z) := by
    intro z
    have hJ : jac g z ≠ 0 := (jac_pos z).ne'
    have hinner : ⟪unitNormal g z, w⟫ * jac g z
        = -fderiv ℝ g z (horiz w) + vert w := by
      rw [inner_eq, horiz_unitNormal, vert_unitNormal, inner_neg_left,
        real_inner_smul_left, inner_gradient_eq]
      field_simp
    rw [hinner]
    ring
  -- integrability of the two directional pieces on the subgraph
  have hDh : Continuous fun x : (EN m) ↦ fderiv ℝ u x (WithLp.toLp 2 (horiz w, 0)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDv : Continuous fun x : (EN m) ↦ fderiv ℝ u x (WithLp.toLp 2 (0, 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have int1 : IntegrableOn (fun x ↦ fderiv ℝ u x (WithLp.toLp 2 (horiz w, 0)))
      (subgraphSet g) volume :=
    (hDh.integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hcs _)).integrableOn
  have int2 : IntegrableOn (fun x ↦ vert w * fderiv ℝ u x (WithLp.toLp 2 (0, 1)))
      (subgraphSet g) volume :=
    ((hDv.integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hcs _)).integrableOn).const_mul _
  -- integrability of the two graph pieces
  have hgu : Continuous fun z : (EM m) ↦ u (graphMap g z) :=
    hu.continuous.comp (continuous_graphMap hg.continuous)
  have hgucs : HasCompactSupport fun z : (EM m) ↦ u (graphMap g z) :=
    hasCompactSupport_comp_graphMap hcs g
  have intR1 : Integrable (fun z : (EM m) ↦ u (graphMap g z) * fderiv ℝ g z (horiz w))
      volume :=
    (hgu.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgucs.mul_right
  have intR2 : Integrable (fun z : (EM m) ↦ u (graphMap g z)) volume :=
    hgu.integrable_of_hasCompactSupport hgucs
  calc ∫ x in subgraphSet g, fderiv ℝ u x w
      = ∫ x in subgraphSet g,
          (fderiv ℝ u x (WithLp.toLp 2 (horiz w, 0))
            + vert w * fderiv ℝ u x (WithLp.toLp 2 (0, 1))) :=
        setIntegral_congr_fun (isOpen_subgraphSet hg.continuous).measurableSet
          fun x _ ↦ hptsplit x
    _ = (∫ x in subgraphSet g, fderiv ℝ u x (WithLp.toLp 2 (horiz w, 0)))
          + ∫ x in subgraphSet g, vert w * fderiv ℝ u x (WithLp.toLp 2 (0, 1)) :=
        integral_add int1 int2
    _ = (-∫ z : (EM m), u (graphMap g z) * fderiv ℝ g z (horiz w))
          + vert w * ∫ z : (EM m), u (graphMap g z) := by
        rw [flat_horizontal hg hu hcs (horiz w), integral_const_mul,
          flat_vertical hg hu hcs]
    _ = ∫ z : (EM m), (-(u (graphMap g z) * fderiv ℝ g z (horiz w))
          + vert w * u (graphMap g z)) := by
        have h1 : Integrable
            (fun z : (EM m) ↦ -(u (graphMap g z) * fderiv ℝ g z (horiz w)))
            volume := intR1.neg
        have h2 : Integrable (fun z : (EM m) ↦ vert w * u (graphMap g z)) volume :=
          intR2.const_mul (vert w)
        rw [integral_add h1 h2, integral_neg, integral_const_mul]
    _ = ∫ z : (EM m), u (graphMap g z) * (⟪unitNormal g z, w⟫ * jac g z) :=
        integral_congr_ae (ae_of_all _ fun z ↦ (halg z).symm)

/-! ### Localization and rigid-motion transport -/

/-- If `f` is supported inside the cylinder, integrating over the full
subgraph or over its cylinder part is the same (needed to pass between
`flat_divergence` and the chart-local statement in `Main`). -/
theorem setIntegral_subgraph_of_support {g : (EM m) → ℝ} (hgc : Continuous g)
    {r ht : ℝ} {f : (EN m) → ℝ} (hsupp : tsupport f ⊆ cylinder g r ht) :
    ∫ x in subgraphSet g ∩ cylinder g r ht, f x
      = ∫ x in subgraphSet g, f x := by
  have hfeq : ∀ x, f x = (cylinder g r ht).indicator f x := by
    intro x
    by_cases hx : x ∈ cylinder g r ht
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)]
  calc ∫ x in subgraphSet g ∩ cylinder g r ht, f x
      = ∫ x in subgraphSet g, (cylinder g r ht).indicator f x :=
        (setIntegral_indicator (isOpen_cylinder hgc r ht).measurableSet).symm
    _ = ∫ x in subgraphSet g, f x :=
        setIntegral_congr_fun (isOpen_subgraphSet hgc).measurableSet
          fun x _ ↦ (hfeq x).symm

/-- The affine decomposition `T x = T₀ x + T 0` of a rigid motion. -/
private lemma rigid_decomp (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) (x : (EN m)) :
    T x = T.linearIsometryEquiv x + T 0 := by
  simpa [add_comm] using T.map_vadd 0 x

/-- Rigid motions preserve Lebesgue measure: the linear part by
`LinearIsometryEquiv.measurePreserving`, the translation part by
right-invariance of Haar measure. -/
theorem measurePreserving_rigidMotion (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) :
    MeasurePreserving T volume volume := by
  have hdec : (T : (EN m) → (EN m)) = fun x ↦ T.linearIsometryEquiv x + T 0 :=
    funext fun x ↦ rigid_decomp T x
  rw [hdec]
  exact (measurePreserving_add_right volume (T 0)).comp
    T.linearIsometryEquiv.measurePreserving

/-- Rigid motions preserve Lebesgue integrals over images
(paper's Lemma "Invariance of the Divergence Theorem under Rigid
Motions", volume half): `∫_{T(S)} f = ∫_S f ∘ T`. -/
theorem setIntegral_image_rigidMotion (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) (S : Set (EN m))
    (f : (EN m) → ℝ) :
    ∫ x in T '' S, f x = ∫ y in S, f (T y) :=
  (measurePreserving_rigidMotion T).setIntegral_image_emb
    T.toHomeomorph.measurableEmbedding f S

/-- Chain rule under a rigid motion: `D(u ∘ T) y w = D u (T y) (T₀ w)`
with `T₀` the linear part (invariance lemma, derivative half). -/
theorem fderiv_comp_rigidMotion (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) {u : (EN m) → ℝ}
    (hu : ContDiff ℝ 1 u) (y : (EN m)) (w : (EN m)) :
    fderiv ℝ (fun x ↦ u (T x)) y w
      = fderiv ℝ u (T y) (T.linearIsometryEquiv w) := by
  have hT : HasFDerivAt (T : (EN m) → (EN m))
      (T.linearIsometryEquiv.toContinuousLinearEquiv : (EN m) →L[ℝ] (EN m)) y := by
    have h := (T.linearIsometryEquiv.toContinuousLinearEquiv.hasFDerivAt
      (x := y)).add_const (T 0)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact rigid_decomp T x
  have hu' : HasFDerivAt u (fderiv ℝ u (T y)) (T y) :=
    ((hu.differentiable one_ne_zero) _).hasFDerivAt
  have hcomp := hu'.comp y hT
  have hfd : fderiv ℝ (fun x ↦ u (T x)) y
      = (fderiv ℝ u (T y)).comp
          (T.linearIsometryEquiv.toContinuousLinearEquiv : (EN m) →L[ℝ] (EN m)) :=
    hcomp.fderiv
  rw [hfd]
  rfl

end


/-
=== GeneralizedDivergence.PartitionOfUnity ===


-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold

/-
# Step 2: chart cover, partition of unity, and the interior case
(paper proof step 2, §3.2)

Compactness of `∂Ω` gives finitely many cylinder charts `U₁, …, U_N`;
`{Ω, U₁, …, U_N}` covers `Ω̄`; a partition of unity subordinate to this
cover splits `u = Σ ψₖ u` into pieces supported either inside `Ω` or
inside one chart.  The interior pieces contribute `0` to both sides
(the vanishing-integral lemma from `Divergence.Cutoff` on the left,
`u = 0` near `∂Ω` on the right).

The partition comes from mathlib's `SmoothPartitionOfUnity` (ℝⁿ is
T2 + σ-compact, modelled by `𝓘(ℝ, (EN m))`); compact supports come for free
because every element of the cover is bounded (`Ω` by hypothesis, the
chart cylinders because `g` is bounded on the closed disk). -/

variable {m : ℕ}

variable {Ω : Set (EN m)}

/-- Graph cylinders are bounded sets. -/
private lemma isBounded_cylinder {g : (EM m) → ℝ} (hg : Continuous g) (r ht : ℝ) :
    Bornology.IsBounded (cylinder g r ht) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (EM m)) r).exists_bound_of_continuousOn
    hg.continuousOn
  refine (Metric.isBounded_closedBall (x := (0 : (EN m))) (r := r + (C + ht))).subset ?_
  rintro p ⟨h1, h2⟩
  have hb1 : ‖horiz p‖ ≤ r := h1.le
  have hgb : |g (horiz p)| ≤ C := by
    have h := hC (horiz p) (by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hb1)
    simpa [Real.norm_eq_abs] using h
  have hb2 : |vert p| ≤ C + ht := by
    have h3 : |vert p| ≤ |vert p - g (horiz p)| + |g (horiz p)| := by
      have heq : vert p = vert p - g (horiz p) + g (horiz p) := by ring
      calc |vert p| = ‖vert p - g (horiz p) + g (horiz p)‖ := by
            rw [Real.norm_eq_abs, ← heq]
        _ ≤ ‖vert p - g (horiz p)‖ + ‖g (horiz p)‖ := norm_add_le _ _
        _ = |vert p - g (horiz p)| + |g (horiz p)| := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [h2.le]
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hp : ‖p‖ ≤ ‖horiz p‖ + |vert p| := by
    conv_lhs => rw [← toLp_horiz_vert p]
    exact norm_toLp_le _ _
  linarith

/-- Chart neighborhoods are bounded sets (isometric images of bounded
cylinders). -/
private lemma isBounded_chart_U (c : CylinderChart Ω) :
    Bornology.IsBounded c.U :=
  (c.T.isometry.lipschitzWith.isBounded_image
    (isBounded_cylinder c.hg.continuous c.r c.ht))

/-- Finitely many cylinder charts cover the compact boundary
(paper: "Since ∂Ω is compact, we can cover ∂Ω with finitely many
neighborhoods U₁, …, U_N of the above form"). -/
theorem exists_finite_chart_cover (hb : Bornology.IsBounded Ω)
    (hC1 : HasC1Boundary Ω) :
    ∃ (N : ℕ) (c : Fin N → CylinderChart Ω),
      frontier Ω ⊆ ⋃ i, (c i).U := by
  choose ch hch using fun x : frontier Ω ↦ hC1 x x.2
  obtain ⟨t, ht⟩ := (isCompact_frontier hb).elim_finite_subcover
    (fun x : frontier Ω ↦ (ch x).U) (fun x ↦ (ch x).isOpen_U)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hch ⟨x, hx⟩⟩)
  refine ⟨t.card, fun i ↦ ch (t.equivFin.symm i).1, fun x hx ↦ ?_⟩
  obtain ⟨y, hyt, hyU⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
  simpa [Equiv.symm_apply_apply] using hyU

/-- **Partition of unity** (paper's Rudin 10.8, specialized): `C¹`
functions `ψ₀, …, ψ_N`, each compactly supported in one element of the
cover `{Ω, U₁, …, U_N}` (index `0` ↦ `Ω`, index `i.succ` ↦ `Uᵢ`),
with `Σ ψₖ = 1` on `Ω̄` and `0 ≤ ψₖ ≤ 1`.  Compact supports follow
from subordination since every element of the cover is bounded. -/
theorem exists_partition_of_unity (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {N : ℕ} (c : Fin N → CylinderChart Ω)
    (hcover : frontier Ω ⊆ ⋃ i, (c i).U) :
    ∃ ψ : Fin (N + 1) → (EN m) → ℝ,
      (∀ k, ContDiff ℝ 1 (ψ k)) ∧
      (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ k x, ψ k x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (ψ 0) ⊆ Ω ∧
      (∀ i : Fin N, tsupport (ψ i.succ) ⊆ (c i).U) ∧
      EqOn (fun x ↦ ∑ k, ψ k x) 1 (closure Ω) := by
  set U : Fin (N + 1) → Set (EN m) := Fin.cons Ω (fun i ↦ (c i).U) with hUdef
  have hUopen : ∀ k, IsOpen (U k) := by
    refine Fin.cases ?_ ?_
    · simpa [hUdef] using hΩ
    · intro i
      simpa [hUdef] using (c i).isOpen_U
  have hUbounded : ∀ k, Bornology.IsBounded (U k) := by
    refine Fin.cases ?_ ?_
    · simpa [hUdef] using hb
    · intro i
      simpa [hUdef] using isBounded_chart_U (c i)
  have hUcover : closure Ω ⊆ ⋃ k, U k := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [hUdef] using hxΩ⟩
    · have hxf : x ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxf)
      exact Set.mem_iUnion.mpr ⟨i.succ, by simpa [hUdef] using hi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, (EN m))
    isClosed_closure U hUopen hUcover
  refine ⟨fun k ↦ f k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (contMDiff_iff_contDiff.mp (f k).contMDiff).of_le
      (by exact_mod_cast le_top)
  · intro k
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((hUbounded k).subset (hf k))
  · exact fun k x ↦ ⟨f.nonneg k x, f.le_one k x⟩
  · simpa [hUdef] using hf 0
  · intro i
    simpa [hUdef] using hf i.succ
  · intro x hx
    have h := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h
    simpa using h

/-! ### The interior case (paper part 2, "compact support in Ω") -/

/-- **Partial FTC** (paper's Lemma "Partial FTC for Compactly Supported
C¹ Functions", total form on ℝⁿ): a compactly supported `C¹` function
has vanishing total directional-derivative integral.  Specializes the
cutoff-and-integrate-by-parts lemma from `Divergence.Cutoff`. -/
theorem integral_fderiv_eq_zero {u : (EN m) → ℝ} (hu : ContDiff ℝ 1 u)
    (hcs : HasCompactSupport u) (w : (EN m)) :
    ∫ x, fderiv ℝ u x w = 0 :=
  integral_fderiv_eq_zero' hu hcs w

/-- Interior case, left side: `∫_Ω Du·w = ∫_{ℝⁿ} Du·w = 0`
(paper part 2, first display). -/
theorem divergence_interior_case (hΩ : IsOpen Ω) {u : (EN m) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Ω) (w : (EN m)) :
    ∫ x in Ω, fderiv ℝ u x w = 0 := by
  have hout : ∀ x ∉ Ω, fderiv ℝ u x w = 0 := by
    intro x hx
    rw [fderiv_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)]
    rfl
  have hext : ∫ x in Ω, fderiv ℝ u x w = ∫ x, fderiv ℝ u x w := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hout x hx]
  rw [hext]
  exact integral_fderiv_eq_zero hu hcs w

/-- Interior case, right side: `u` vanishes on `∂Ω`, so the boundary
integral vanishes (paper part 2, last display). -/
theorem boundary_integral_interior_case (hΩ : IsOpen Ω) {u : (EN m) → ℝ}
    (hsupp : tsupport u ⊆ Ω) (ν : (EN m) → (EN m)) (w : (EN m)) :
    ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] = 0 := by
  have hzero : ∀ x ∈ frontier Ω, u x * ⟪ν x, w⟫ = 0 := by
    intro x hx
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      (hΩ.frontier_eq ▸ hx).2 (hsupp h)
    rw [hu0, zero_mul]
  calc ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m]
      = ∫ _ in frontier Ω, (0 : ℝ) ∂μHE[m] :=
        setIntegral_congr_fun isClosed_frontier.measurableSet hzero
    _ = 0 := by simp

end


/-
=== GeneralizedDivergence.SurfaceIntegral ===

# The surface integral: from `μHE[m]` on `∂Ω` to parameterized integrals
(paper §2.3, §3.3 Steps 4–8, and the Lemma "Surface Element on a Graph")

The boundary integral `∫_{∂Ω} f dS` is interpreted against Mathlib's
Euclidean 2-dimensional Hausdorff measure `μHE[m]` restricted to
`frontier Ω` — the canonical, chart-free surface measure.  This file
connects it to the concrete parameterized form the paper computes with:

    ∫_{graph g V} f dμHE[m]  =  ∫_V f(z, g z) √(1+|∇g|²) dz .

**This is where the completed GeneralizedGraph project is loaded**: its
`area_formula` (`μHE[m](Γ_g|_U) = ∫_U jac g`), applied to every open
set, upgrades by π-system uniqueness to the pushforward identity
`restrict_graph_eq_map`, and the weighted integral formula follows via
`MeasureTheory.integral_map`.

Hypothesis convention: `g` is globally `C¹` and `V` is bounded — this
matches the cylinder charts (whose `g` is global and whose base is a
disk) and keeps both measures finite, so the π-system argument needs no
exhaustion.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

/-- Global continuity of the Jacobian factor of a `C¹` function. -/
lemma continuous_jac {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (jac g) := by
  have h : Continuous fun z ↦ Real.sqrt (1 + ‖fderiv ℝ g z‖ ^ 2) :=
    Real.continuous_sqrt.comp
      (continuous_const.add ((hg.continuous_fderiv one_ne_zero).norm.pow 2))
  exact h

/-- The graph of a globally `C¹` function over a bounded set has finite
area (the Jacobian is bounded on the closure). -/
lemma graph_measure_lt_top (hm : 0 < m) {V : Set (EM m)} {g : (EM m) → ℝ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hg : ContDiff ℝ 1 g) :
    μHE[m] (graph g V) < ∞ := by
  obtain ⟨C, hC⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_jac hg).continuousOn
  have hvol : volume V < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hVb.isCompact_closure.measure_lt_top
  calc μHE[m] (graph g V)
      = ∫⁻ z in V, ENNReal.ofReal (jac g z) := area_formula hm hV hg.contDiffOn
    _ ≤ ∫⁻ _ in V, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun z hz ↦ ?_
        exact ENNReal.ofReal_le_ofReal (by
          have := hC z (subset_closure hz)
          rwa [Real.norm_eq_abs, abs_of_pos (jac_pos z)] at this)
    _ = ENNReal.ofReal C * volume V := by rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

/-- **Weighted area formula** (the surface-element lemma, measure
form): on the graph of a `C¹` function over a bounded open base,
`μHE[m]` is the pushforward of the Jacobian-weighted Lebesgue measure.
Strengthens `GeneralizedGraph.area_formula` from a single measure identity to
a pushforward identity, by applying it to every open set and invoking
π-system uniqueness. -/
theorem restrict_graph_eq_map (hm : 0 < m) {V : Set (EM m)} {g : (EM m) → ℝ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hg : ContDiff ℝ 1 g) :
    μHE[m].restrict (graph g V)
      = Measure.map (graphMap g)
          ((volume.restrict V).withDensity fun z ↦ ENNReal.ofReal (jac g z)) := by
  have hΦcont : Continuous (graphMap g) := continuous_graphMap hg.continuous
  -- agreement on every open set, via the area formula
  have h_eq : ∀ O : Set (EN m), IsOpen O →
      μHE[m].restrict (graph g V) O
        = Measure.map (graphMap g)
            ((volume.restrict V).withDensity fun z ↦ ENNReal.ofReal (jac g z)) O := by
    intro O hO
    have hpre : IsOpen (V ∩ graphMap g ⁻¹' O) := hV.inter (hO.preimage hΦcont)
    have himg : O ∩ graph g V = graph g (V ∩ graphMap g ⁻¹' O) := by
      show O ∩ graphMap g '' V = graphMap g '' (V ∩ graphMap g ⁻¹' O)
      rw [Set.image_inter_preimage, Set.inter_comm]
    calc μHE[m].restrict (graph g V) O
        = μHE[m] (O ∩ graph g V) := Measure.restrict_apply hO.measurableSet
      _ = μHE[m] (graph g (V ∩ graphMap g ⁻¹' O)) := by rw [himg]
      _ = ∫⁻ z in V ∩ graphMap g ⁻¹' O, ENNReal.ofReal (jac g z) :=
          area_formula hm hpre hg.contDiffOn
      _ = ∫⁻ z in graphMap g ⁻¹' O ∩ V, ENNReal.ofReal (jac g z) := by
          rw [Set.inter_comm]
      _ = ∫⁻ z in graphMap g ⁻¹' O, ENNReal.ofReal (jac g z) ∂(volume.restrict V) := by
          rw [Measure.restrict_restrict (hO.preimage hΦcont).measurableSet]
      _ = ((volume.restrict V).withDensity fun z ↦ ENNReal.ofReal (jac g z))
            (graphMap g ⁻¹' O) :=
          (withDensity_apply _ (hO.preimage hΦcont).measurableSet).symm
      _ = Measure.map (graphMap g)
            ((volume.restrict V).withDensity fun z ↦ ENNReal.ofReal (jac g z)) O :=
          (Measure.map_apply hΦcont.measurable hO.measurableSet).symm
  -- π-system extension
  refine Measure.ext_of_generateFrom_of_iUnion {s : Set (EN m) | IsOpen s}
    (fun _ ↦ univ) BorelSpace.measurable_eq ?_ ?_ ?_ ?_ ?_
  · rintro s (hs : IsOpen s) t (ht : IsOpen t) -
    exact hs.inter ht
  · exact Set.iUnion_const _
  · intro i
    show IsOpen (univ : Set (EN m))
    exact isOpen_univ
  · intro _
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (graph_measure_lt_top hm hV hVb hg).ne
  · exact fun s hs ↦ h_eq s hs

/-- **Surface integral over a graph patch** (paper §3.3 Step 5, the
definition the paper takes; here it is a theorem about `μHE[m]`):
`∫_{Γ_g|_V} F dμHE[m] = ∫_V F(z, g z) · J_g z dz`. -/
theorem integral_graph (hm : 0 < m) {V : Set (EM m)} {g : (EM m) → ℝ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hg : ContDiff ℝ 1 g)
    {F : (EN m) → ℝ} (hF : Continuous F) :
    ∫ x in graph g V, F x ∂μHE[m]
      = ∫ z in V, F (graphMap g z) * jac g z := by
  have hΦcont : Continuous (graphMap g) := continuous_graphMap hg.continuous
  rw [show (∫ x in graph g V, F x ∂μHE[m])
      = ∫ x, F x ∂(μHE[m].restrict (graph g V)) from rfl,
    restrict_graph_eq_map hm hV hVb hg,
    integral_map hΦcont.measurable.aemeasurable hF.aestronglyMeasurable]
  have hdens : (fun z : (EM m) ↦ ENNReal.ofReal (jac g z))
      = fun z : (EM m) ↦ ((Real.toNNReal (jac g z) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hdens, integral_withDensity_eq_integral_smul
    ((continuous_jac hg).measurable.real_toNNReal) fun z ↦ F (graphMap g z)]
  refine setIntegral_congr_fun hV.measurableSet fun z _ ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (jac_pos z).le, smul_eq_mul, mul_comm]

/-- Rigid motions preserve `μHE[m]` (mathlib's
`Isometry.euclideanHausdorffMeasure_image` applied to the inverse). -/
theorem measurePreserving_rigidMotion_muHE (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) :
    MeasurePreserving T (μHE[m] : Measure (EN m)) μHE[m] := by
  have hm : Measurable (T : (EN m) → (EN m)) := T.isometry.continuous.measurable
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  have hpre : (T : (EN m) → (EN m)) ⁻¹' A = T.symm '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨T x, hx, T.symm_apply_apply x⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [T.apply_symm_apply] using ha
  rw [hpre]
  exact T.symm.isometry.euclideanHausdorffMeasure_image A

/-- Rigid motions preserve `μHE[m]`-integrals over images (invariance
lemma, surface half). -/
theorem surfaceIntegral_image_rigidMotion (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) (S : Set (EN m))
    (f : (EN m) → ℝ) :
    ∫ x in T '' S, f x ∂μHE[m] = ∫ y in S, f (T y) ∂μHE[m] :=
  (measurePreserving_rigidMotion_muHE T).setIntegral_image_emb
    T.toHomeomorph.measurableEmbedding f S

/-- **Chart-local surface integral** (paper §3.3 Steps 6–8): for `F`
supported inside a chart `c`, the boundary integral is the
parameterized integral over the disk.  Combines `frontier_inter_U`
(the boundary piece is the moved graph), rigid-motion invariance of
`μHE[m]`, and `integral_graph`. -/
theorem surface_integral_chart (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (c : CylinderChart Ω) {F : (EN m) → ℝ} (hF : Continuous F)
    (hsupp : tsupport F ⊆ c.U) :
    ∫ x in frontier Ω, F x ∂μHE[m]
      = ∫ z in Metric.ball (0 : (EM m)) c.r,
          F (c.T (graphMap c.g z)) * jac c.g z := by
  have hfeq : ∀ x, F x = (c.U).indicator F x := by
    intro x
    by_cases hx : x ∈ c.U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)]
  have hsplit : ∫ x in frontier Ω, F x ∂μHE[m]
      = ∫ x in frontier Ω ∩ c.U, F x ∂μHE[m] := by
    calc ∫ x in frontier Ω, F x ∂μHE[m]
        = ∫ x in frontier Ω, (c.U).indicator F x ∂μHE[m] :=
          setIntegral_congr_fun isClosed_frontier.measurableSet
            fun x _ ↦ hfeq x
      _ = ∫ x in frontier Ω ∩ c.U, F x ∂μHE[m] :=
          setIntegral_indicator c.isOpen_U.measurableSet
  have hFT : Continuous fun y : (EN m) ↦ F (c.T y) :=
    hF.comp c.T.isometry.continuous
  rw [hsplit, c.frontier_inter_U hΩ,
    surfaceIntegral_image_rigidMotion c.T (graph c.g (Metric.ball (0 : (EM m)) c.r)) F,
    integral_graph hm Metric.isOpen_ball Metric.isBounded_ball c.hg hFT]

end


end GeneralizedDivergenceStandalone
