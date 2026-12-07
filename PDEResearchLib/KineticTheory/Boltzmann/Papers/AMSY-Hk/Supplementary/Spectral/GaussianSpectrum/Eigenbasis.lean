import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.RelativeCompactness
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-!
# AMSY Corollary 4.1 and Proposition 4.4: the spectrum of `L(µ)` on `L²_v`

**Corollary 4.1** (Weyl): `L(µ) = K - Λ` with `K` relatively compact with respect to `Λ`
(compactness from Theorem 4.1) and `σ(-Λ) ⊂ {Re z ≤ -c₀κ₀}` (Remark 4.1, "by the same token" as
Proposition 4.3), so the essential spectrum of `L(µ)` lies in `(-∞, -c₀κ₀]`: above it there are
only isolated eigenvalues with finite-rank Riesz projections, and `0`, if in the spectrum, is one.

**Proposition 4.4**: the eigenvectors of `L(µ)` form a basis of `L²_v`. The paper inverts `L(µ)` on
the orthogonal complement of its kernel and shows the inverse is compact (4.17)–(4.18). Here the
resolvent `(1 - L(µ))⁻¹` is used instead (the same estimate (4.17) with `λ₀` replaced by `1`; no
restriction to `Ker(L(µ))^⊥` is needed): it is compact, self-adjoint and injective, so the spectral
theorem for compact self-adjoint operators gives a Hilbert basis of eigenvectors, which are
eigenvectors of `L(µ)` with real eigenvalues.

Both compactness arguments use `HΛ` for the `H^s` part and the weighted spectral gap of `L(µ)`
for the weight (`tendsto_of_tendsto_inner_of_lintegral_le`); this needs `γ + 2s > 0`
(AMSY: `γ > 0`).

**Remark 4.1** is proved as the zero mode of Proposition 4.3: the weak mode operator `L₀` is
`L(µ)` (`modeOperator_zero_eq_linearizedOperator`: a dissipative extension of the m-dissipative
`L(µ)` equals it), so `-Λ = L₀ - K` and `mem_resolventSet_dissipativeModeOperator` applies.

## Main results

* `exists_hilbertBasis_eigenvectors_of_isCompactOperator`: spectral theorem with a Hilbert basis,
  complex scalars (generic);
* `mem_resolventSet_of_isSelfAdjoint`: the spectrum of a self-adjoint operator is real (generic);
* `modeOperator_zero_eq_linearizedOperator`: `L₀ = L(µ)`;
* `mem_resolventSet_gaussianDissipativePart`: **Remark 4.1**;
* `exists_hilbertBasis_linearizedOperator_eigenvectors`: **Proposition 4.4**;
* `essentialSpectrum_linearizedOperator_subset`: **Corollary 4.1**.
-/

open Filter Topology MeasureTheory Set PDEResLib Metric C0Semigroup
open scoped InnerProductSpace ENNReal NNReal FourierTransform ComplexConjugate LinearPMap

noncomputable section

/-! ### Two generic facts -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral theorem for compact self-adjoint operators**, Hilbert basis form over `ℂ`: a
compact, symmetric, injective operator has a Hilbert basis of eigenvectors with nonzero
eigenvalues. -/
theorem exists_hilbertBasis_eigenvectors_of_isCompactOperator (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hsym : (T : H →ₗ[ℂ] H).IsSymmetric)
    (hinj : Function.Injective T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (μ : ι → ℂ), (∀ i, μ i ≠ 0) ∧
      ∀ i, T (b i) = μ i • b i := by
  classical
  set Tl : H →ₗ[ℂ] H := (T : H →ₗ[ℂ] H)
  have hne0 : ∀ μv : ℂ, Module.End.HasEigenvalue Tl μv → μv ≠ 0 := by
    intro μv hμv h0
    obtain ⟨w0, hw1, hw2⟩ := hμv.exists_hasEigenvector
    simp only [Module.End.mem_genEigenspace_one] at hw1
    have : T w0 = 0 := by
      have h : Tl w0 = μv • w0 := hw1
      rw [h0, zero_smul] at h
      exact h
    exact hw2 (hinj (this.trans (map_zero T).symm))
  have hfdE : ∀ μv : {μv : ℂ // Module.End.HasEigenvalue Tl μv},
      FiniteDimensional ℂ (Module.End.eigenspace Tl μv.1) := fun μv =>
    ContinuousLinearMap.finite_dimensional_eigenspace hc μv.1 (hne0 μv.1 μv.2)
  let B : ∀ μv : {μv : ℂ // Module.End.HasEigenvalue Tl μv},
      OrthonormalBasis (Fin (Module.finrank ℂ (Module.End.eigenspace Tl μv.1))) ℂ
        (Module.End.eigenspace Tl μv.1) := fun μv =>
    letI := hfdE μv
    stdOrthonormalBasis ℂ _
  let v : (Σ μv : {μv : ℂ // Module.End.HasEigenvalue Tl μv},
      Fin (Module.finrank ℂ (Module.End.eigenspace Tl μv.1))) → H :=
    fun p => ↑(B p.1 p.2)
  have hv_on : Orthonormal ℂ v := by
    constructor
    · intro p
      change ‖(↑(B p.1 p.2) : H)‖ = 1
      rw [Submodule.norm_coe]
      exact (B p.1).orthonormal.norm_eq_one p.2
    · rintro ⟨μ₁, i₁⟩ ⟨μ₂, i₂⟩ hne'
      by_cases hμeq : μ₁ = μ₂
      · subst hμeq
        have hij : i₁ ≠ i₂ := by
          intro h
          exact hne' (by rw [h])
        change (inner ℂ (↑(B μ₁ i₁) : H) ↑(B μ₁ i₂) : ℂ) = 0
        rw [← Submodule.coe_inner]
        exact (B μ₁).orthonormal.inner_eq_zero hij
      · have hvals : (μ₁ : ℂ) ≠ μ₂ := fun h => hμeq (Subtype.ext h)
        exact hsym.orthogonalFamily_eigenspaces hvals (B μ₁ i₁) (B μ₂ i₂)
  have hdense : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    have hsup : (⨆ μv : ℂ, Module.End.eigenspace Tl μv)
        ≤ Submodule.span ℂ (Set.range v) := by
      refine iSup_le fun μv => ?_
      by_cases hμv : Module.End.HasEigenvalue Tl μv
      · set μE : {μv : ℂ // Module.End.HasEigenvalue Tl μv} := ⟨μv, hμv⟩
        have hcalc : Module.End.eigenspace Tl μv
            = Submodule.span ℂ ((Module.End.eigenspace Tl μv).subtype ''
                Set.range ⇑(B μE)) := by
          conv_lhs => rw [← Submodule.map_subtype_top (Module.End.eigenspace Tl μv)]
          rw [← (B μE).toBasis.span_eq, Submodule.map_span, (B μE).coe_toBasis]
        rw [hcalc]
        refine Submodule.span_mono ?_
        rintro y ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨⟨μE, i⟩, rfl⟩
      · have hbot : Module.End.eigenspace Tl μv = ⊥ := by
          by_contra hb
          exact hμv (Module.End.hasEigenvalue_iff.mpr hb)
        rw [hbot]
        exact bot_le
    have hspec := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym
    refine le_bot_iff.mp (le_trans (Submodule.orthogonal_le hsup) ?_)
    exact hspec.le
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := hdense.ge
  refine ⟨_, HilbertBasis.mk hv_on hsp, fun p => (p.1.1 : ℂ), fun p => hne0 _ p.1.2,
    fun p => ?_⟩
  rw [HilbertBasis.coe_mk]
  have hmem : (↑(B p.1 p.2) : H) ∈ Module.End.eigenspace Tl p.1.1 := (B p.1 p.2).2
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- **The spectrum of a self-adjoint operator is real**: every `z` with `Im z ≠ 0` is in the
resolvent set. -/
theorem mem_resolventSet_of_isSelfAdjoint {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ}
    (hz : z.im ≠ 0) : z ∈ Spectral.resolventSet A := by
  have hd := hA.dense_domain
  have hAA : A† = A := LinearPMap.isSelfAdjoint_def.1 hA
  have hf : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hd
    rwa [hAA] at h
  have hcl : A.IsClosed := by
    have h := LinearPMap.adjoint_isClosed hd (T := A)
    rwa [hAA] at h
  have hlow : ∀ (ζ : ℂ) (x : A.domain), |ζ.im| * ‖(x : H)‖ ≤ ‖ζ • (x : H) - A x‖ := by
    intro ζ x
    have him : RCLike.im ⟪(x : H), ζ • (x : H) - A x⟫_ℂ = ζ.im * ‖(x : H)‖ ^ 2 := by
      have hreal : RCLike.im ⟪(x : H), A x⟫_ℂ = 0 := by
        have h1 := hf x x
        rw [← inner_conj_symm] at h1
        have h2 := congrArg RCLike.im h1
        rw [RCLike.conj_im] at h2
        linarith
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, _root_.map_sub, hreal,
        sub_zero]
      simp [← Complex.ofReal_pow]
    have h1 : |RCLike.im ⟪(x : H), ζ • (x : H) - A x⟫_ℂ| ≤ ‖(x : H)‖ * ‖ζ • (x : H) - A x‖ :=
      (RCLike.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    rw [him, abs_mul, abs_of_nonneg (sq_nonneg ‖(x : H)‖)] at h1
    rcases (norm_nonneg (x : H)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · nlinarith
  have hδ : 0 < |z.im| := abs_pos.2 hz
  refine (Spectral.mem_resolventSet_of_forall hδ (hlow z) fun y => ?_).1
  -- the range is closed and dense
  let S : A.domain →ₗ[ℂ] H := z • A.domain.subtype - A.toFun
  have hS (x : A.domain) : S x = z • (x : H) - A x := rfl
  set V := LinearMap.range S
  have hVc : IsClosed (V : Set H) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hy
    choose x hx using fun k => (hw k)
    have hcau : CauchySeq fun k => (x k : H) := by
      refine Metric.cauchySeq_iff.2 fun e he => ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (|z.im| * e) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hlow z (x m - x n)
      have h2 : z • ((x m - x n : A.domain) : H) - A (x m - x n) = w m - w n := by
        rw [← hx m, ← hx n, ← hS, map_sub]
      rw [h2, ← dist_eq_norm] at h1
      have h3 := hN m hm n hn
      rw [dist_eq_norm, ← Submodule.coe_sub] at *
      have : |z.im| * ‖((x m - x n : A.domain) : H)‖ < |z.im| * e := lt_of_le_of_lt h1 h3
      exact lt_of_mul_lt_mul_left this hδ.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcau
    have hAx : Tendsto (fun k => A (x k)) atTop (𝓝 (z • x₀ - y)) := by
      have : Tendsto (fun k => z • (x k : H) - w k) atTop (𝓝 (z • x₀ - y)) :=
        (hx₀.const_smul z).sub hlim
      refine this.congr fun k => ?_
      rw [← hx k, hS]; abel
    have hg : (x₀, z • x₀ - y) ∈ A.graph :=
      hcl.mem_of_tendsto (hx₀.prodMk_nhds hAx) (Eventually.of_forall fun k => A.mem_graph (x k))
    obtain ⟨x', hx'1, hx'2⟩ := (A.mem_graph_iff).1 hg
    refine ⟨x', ?_⟩
    rw [hS]
    have h1 : (x' : H) = x₀ := hx'1
    have h2 : A x' = z • x₀ - y := hx'2
    rw [h1, h2]; abel
  have hVo : Vᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have horth (x : A.domain) : ⟪w, z • (x : H) - A x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).1 hw _ ⟨x, rfl⟩
    have hadj : ∀ x : A.domain, ⟪conj z • w, (x : H)⟫_ℂ = ⟪w, A x⟫_ℂ := by
      intro x
      have := horth x
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at this
      rw [inner_smul_left, RCLike.conj_conj, this]
    have hwd : w ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists w ⟨_, hadj⟩
    have hAw : A† ⟨w, hwd⟩ = conj z • w := LinearPMap.adjoint_apply_eq hd ⟨w, hwd⟩ hadj
    have hwd' : w ∈ A.domain := hAA ▸ hwd
    have h3 : A† ⟨w, hwd⟩ = A ⟨w, hwd'⟩ :=
      (LinearPMap.ext_iff.1 hAA).2 (x := w) (hf := hwd) (hg := hwd')
    have hAw' : A ⟨w, hwd'⟩ = conj z • w := h3.symm.trans hAw
    have h1 := hlow (conj z) ⟨w, hwd'⟩
    rw [hAw', sub_self, norm_zero, Complex.conj_im, abs_neg] at h1
    have : ‖w‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hδ) (norm_nonneg _)
    exact norm_eq_zero.1 this
  have hV : V = ⊤ := by
    rw [← hVc.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.2 hVo
  obtain ⟨x, hx⟩ : y ∈ V := hV ▸ Submodule.mem_top
  exact ⟨x, hx⟩

end Generic

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section Remark41

/-- `(2 : ℝ≥0∞)` is finite. -/
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}

/-- If `f - Lf = y` and `x - Lx = y`, then `(f - x) - (Lf - Lx)` vanishes. -/
private theorem sub_sub_sub_eq_zero {E : Type*} [AddCommGroup E] (f Lf x Lx y : E)
    (h1 : f - Lf = y) (h2 : x - Lx = y) : (f - x) - (Lf - Lx) = 0 := by
  rw [← sub_eq_zero.2 (h1.trans h2.symm)]; abel

/-- **The zero mode is `L(µ)`**: the weak mode operator `L₀` equals the Friedrichs realization
`L(µ) = -T†T`. `L₀` extends `L(µ)` and is dissipative, and `1 - L(µ)` is onto; a dissipative
extension of an m-dissipative operator is the operator itself. -/
theorem modeOperator_zero_eq_linearizedOperator (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    modeOperator K 0 = linearizedOperator K := by
  have hsub : ∀ f : (linearizedOperator K).domain, ∃ hf : (f : GaussianVelocitySpace 3) ∈
      (modeOperator K 0).domain, modeOperator K 0 ⟨f, hf⟩ = linearizedOperator K f := by
    intro f
    have hT : (f : GaussianVelocitySpace 3) ∈ (transportOp (0 : Fin 3 → ℤ)).domain := by
      rw [mem_transportOp_domain_iff]
      have h0 : (fun v => transportSymbol (0 : Fin 3 → ℤ) v * (f : GaussianVelocitySpace 3) v) =
          0 := funext fun v => by simp [transportSymbol, inner_waveVector]
      rw [h0]
      exact MemLp.zero
    obtain ⟨hf, he⟩ := modeOperator_eq_add h (by norm_num) hs' hγ hk (n := 0) f hT
    exact ⟨hf, by rw [he, transportOp_zero_apply, add_zero]⟩
  have hdom : (modeOperator K 0).domain ≤ (linearizedOperator K).domain := by
    intro f hf
    obtain ⟨x, hx⟩ := LinearPMap.exists_add_adjointCompSelf_eq
      (dense_coreCollisionDifferenceOp_domain h (by norm_num) hs' hγ hk)
      (isClosed_coreCollisionDifferenceOp K) (f - modeOperator K 0 ⟨f, hf⟩)
    have hxL : (x : GaussianVelocitySpace 3) ∈ (linearizedOperator K).domain := by
      rw [linearizedOperator_domain]; exact x.2
    have hLx : linearizedOperator K ⟨x, hxL⟩ = -(coreCollisionDifferenceOp K).adjointCompSelf x :=
      linearizedOperator_apply K ⟨x, hxL⟩
    obtain ⟨hx0, hx0e⟩ := hsub ⟨x, hxL⟩
    set u : (modeOperator K 0).domain := ⟨f, hf⟩ - ⟨x, hx0⟩
    have hu : (u : GaussianVelocitySpace 3) - modeOperator K 0 u = 0 := by
      have e1 : modeOperator K 0 u = modeOperator K 0 ⟨f, hf⟩ - modeOperator K 0 ⟨x, hx0⟩ :=
        LinearPMap.map_sub _ _ _
      rw [e1, hx0e, hLx]
      exact sub_sub_sub_eq_zero _ _ _ _ _ rfl (by rw [sub_neg_eq_add]; exact hx)
    have hdiss := re_inner_modeOperator_self h hs hs' hγ ha haπ hc hk hlow 0 u
    have hnorm : ‖(u : GaussianVelocitySpace 3)‖ ^ 2 ≤ 0 := by
      have e2 : ‖(u : GaussianVelocitySpace 3)‖ ^ 2 = RCLike.re ⟪(u : GaussianVelocitySpace 3) -
          modeOperator K 0 u, (u : GaussianVelocitySpace 3)⟫_ℂ +
            RCLike.re ⟪modeOperator K 0 u, (u : GaussianVelocitySpace 3)⟫_ℂ := by
        rw [← _root_.map_add, ← inner_add_left, sub_add_cancel, inner_self_eq_norm_sq]
      rw [e2, hu, inner_zero_left, _root_.map_zero, zero_add, hdiss]
      exact neg_nonpos.2 (sq_nonneg _)
    have hu0 : (u : GaussianVelocitySpace 3) = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hnorm (sq_nonneg _)))
    have hfx : f = (x : GaussianVelocitySpace 3) := sub_eq_zero.1 hu0
    rw [hfx]; exact hxL
  refine LinearPMap.ext (le_antisymm hdom fun f hf => (hsub ⟨f, hf⟩).1) fun f hf hg => ?_
  exact (hsub ⟨f, hg⟩).2

/-- **AMSY Remark 4.1**: for `re z > -κ`, `z` is in the resolvent set of `-Λ` on `L²_v`, with
`‖(z + Λ)⁻¹‖ ≤ (re z + κ)⁻¹`: the zero mode of Proposition 4.3 ("by the same token"). -/
theorem mem_resolventSet_gaussianDissipativePart (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) {κ : ℝ}
    (hκ0 : 0 < κ)
    (hκ : ∀ g : (coreCollisionDifferenceOp K).domain, κ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    {z : ℂ} (hz : -κ < z.re) :
    z ∈ Spectral.resolventSet (gaussianDissipativePart K χ ε) ∧
      ‖Spectral.resolvent (gaussianDissipativePart K χ ε) z‖ ≤ (z.re + κ)⁻¹ := by
  have he : gaussianDissipativePart K χ ε = dissipativeModeOperator K χ ε 0 := by
    unfold gaussianDissipativePart dissipativeModeOperator
    rw [modeOperator_zero_eq_linearizedOperator h hs hs' hγ ha haπ hc hk hlow]
  rw [he]
  exact mem_resolventSet_dissipativeModeOperator h hs hs' hγ ha haπ hc hk hlow hκ0 hκ 0 hz

/-- `1 ∈ ρ(L(µ))`, with `‖(1 - L(µ))⁻¹‖ ≤ 1`. -/
theorem mem_resolventSet_linearizedOperator_one (h : NonCutoff.HasAngularTailBound K s C)
    (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    (1 : ℂ) ∈ Spectral.resolventSet (linearizedOperator K) ∧
      ‖Spectral.resolvent (linearizedOperator K) 1‖ ≤ 1⁻¹ := by
  refine Spectral.mem_resolventSet_of_forall one_pos (fun x => ?_) (fun y => ?_)
  · have hL := inner_linearizedOperator h (by norm_num) hs' hγ hk x
      ⟨x, linearizedOperator_domain_le K x.2⟩
    have hre : RCLike.re ⟪(1 : ℂ) • (x : GaussianVelocitySpace 3) - linearizedOperator K x,
        (x : GaussianVelocitySpace 3)⟫_ℂ = ‖(x : GaussianVelocitySpace 3)‖ ^ 2 +
          ‖coreCollisionDifferenceOp K ⟨x, linearizedOperator_domain_le K x.2⟩‖ ^ 2 := by
      rw [one_smul, inner_sub_left, hL, sub_neg_eq_add, _root_.map_add, inner_self_eq_norm_sq,
        inner_self_eq_norm_sq]
    have h1 : RCLike.re ⟪(1 : ℂ) • (x : GaussianVelocitySpace 3) - linearizedOperator K x,
        (x : GaussianVelocitySpace 3)⟫_ℂ ≤ ‖(1 : ℂ) • (x : GaussianVelocitySpace 3) -
          linearizedOperator K x‖ * ‖(x : GaussianVelocitySpace 3)‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [hre] at h1
    rw [one_mul]
    rcases (norm_nonneg (x : GaussianVelocitySpace 3)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith [sq_nonneg ‖coreCollisionDifferenceOp K ⟨x, linearizedOperator_domain_le K x.2⟩‖]
  · obtain ⟨x, hx⟩ := LinearPMap.exists_add_adjointCompSelf_eq
      (dense_coreCollisionDifferenceOp_domain h (by norm_num) hs' hγ hk)
      (isClosed_coreCollisionDifferenceOp K) y
    have hxL : (x : GaussianVelocitySpace 3) ∈ (linearizedOperator K).domain := by
      rw [linearizedOperator_domain]; exact x.2
    refine ⟨⟨x, hxL⟩, ?_⟩
    have hLx : linearizedOperator K ⟨x, hxL⟩ = -(coreCollisionDifferenceOp K).adjointCompSelf x :=
      linearizedOperator_apply K ⟨x, hxL⟩
    rw [one_smul, hLx, sub_neg_eq_add]
    exact hx

end Remark41

section Proposition44

/-- `(2 : ℝ≥0∞)` is finite. -/
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}

/-- The `H^s` part of `HΛ` on `D(L(µ))`: `∫ |ξ|^{2s} |ĝ|² ≤ -re ⟪-Λ g, g⟫ / c₀`. -/
private theorem velocityFrequencyEnergy_le_of_dissipative {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hΛ : ∀ g : (gaussianDissipativePart K χ ε).domain,
      velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
      c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 +
        (velocityFrequencyEnergy s
          ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤
        -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    (g : (gaussianDissipativePart K χ ε).domain) {B : ℝ}
    (hB : -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ ≤ B) :
    velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≤
      ENNReal.ofReal (B / c₀) := by
  rw [← ENNReal.ofReal_toReal (hΛ g).1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc₀]
  nlinarith [(hΛ g).2, sq_nonneg ‖(g : GaussianVelocitySpace 3)‖]

/-- The premise `HΛ` (part PA's corollary of AMSY Theorem 4.1) for fixed `χ, ε` and constant
`c₀` (the paper's `c₀κ₀`): `c₀ (‖g‖² + ∫ |ξ|^{2s} |ĝ|²) ≤ -re ⟪-Λ g, g⟫` on `D(Λ)`, the energy
being finite. -/
abbrev DissipativeEstimate (K : CollisionKernel 3) (χ : SpeedCutoff) (ε s c₀ : ℝ) : Prop :=
  ∀ g : (gaussianDissipativePart K χ ε).domain,
    velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
    c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 +
      (velocityFrequencyEnergy s
        ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤
      -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ

/-- **The resolvent `(1 - L(µ))⁻¹` is compact** (AMSY (4.17)–(4.18), with `1` in place of the
spectral gap `λ₀`): `u = (1 - L(µ))⁻¹ f` satisfies `‖u‖ ≤ ‖f‖`, `‖T u‖² ≤ 2 ‖f‖²`, and by `HΛ`
`∫ |ξ|^{2s} |û|² ≤ (2 + ‖K‖) ‖f‖² / c₀`. -/
theorem isCompactOperator_resolvent_linearizedOperator (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    IsCompactOperator (Spectral.resolvent (linearizedOperator K) 1) := by
  have hR := mem_resolventSet_linearizedOperator_one h hs' hγ0.le hk
  obtain ⟨R, hRdef⟩ : ∃ R, R = Spectral.resolvent (linearizedOperator K) 1 := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  obtain ⟨kv, hkv⟩ : ∃ kv : ℝ, kv = ‖gaussianBoundedPart K χ ε‖ := ⟨_, rfl⟩
  have hkv0 : 0 ≤ kv := hkv ▸ norm_nonneg _
  refine CompactOperator.isCompactOperator_of_exists_subseq_tendsto R fun f B hf => ?_
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  have hdom (k : ℕ) : R (f k) ∈ (linearizedOperator K).domain := by
    rw [hRdef]; exact Spectral.resolvent_mem_domain hR.1 (f k)
  have heq (k : ℕ) : (1 : ℂ) • R (f k) - linearizedOperator K ⟨R (f k), hdom k⟩ = f k := by
    have := Spectral.smul_sub_apply_resolvent hR.1 (f k)
    subst hRdef
    exact this
  have hu (k : ℕ) : ‖R (f k)‖ ≤ B := by
    refine (R.le_opNorm _).trans ?_
    have : ‖R‖ ≤ 1 := by simpa using hR.2
    nlinarith [norm_nonneg R, norm_nonneg (f k), hf k]
  -- `‖T u‖² ≤ 2 B²`
  have hT (k : ℕ) : ‖coreCollisionDifferenceOp K ⟨R (f k), linearizedOperator_domain_le K
      (hdom k)⟩‖ ^ 2 ≤ 2 * B ^ 2 := by
    have hL := inner_linearizedOperator h (by norm_num) hs' hγ0.le hk ⟨_, hdom k⟩
      ⟨R (f k), linearizedOperator_domain_le K (hdom k)⟩
    have e : linearizedOperator K ⟨_, hdom k⟩ = R (f k) - f k := by
      have h0 := heq k
      rw [one_smul] at h0
      exact (sub_sub_cancel _ _).symm.trans (congrArg (R (f k) - ·) h0)
    have hre1 := congrArg RCLike.re hL
    rw [_root_.map_neg, inner_self_eq_norm_sq] at hre1
    have hre2 : RCLike.re ⟪linearizedOperator K ⟨_, hdom k⟩, R (f k)⟫_ℂ =
        ‖R (f k)‖ ^ 2 - RCLike.re ⟪f k, R (f k)⟫_ℂ := by
      rw [e, inner_sub_left, _root_.map_sub, inner_self_eq_norm_sq]
    have h2 : RCLike.re ⟪f k, R (f k)⟫_ℂ ≤ ‖f k‖ * ‖R (f k)‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h3 : ‖f k‖ * ‖R (f k)‖ ≤ B * B :=
      mul_le_mul (hf k) (hu k) (norm_nonneg _) hB
    change RCLike.re ⟪linearizedOperator K ⟨_, hdom k⟩, R (f k)⟫_ℂ = _ at hre1
    nlinarith [sq_nonneg ‖R (f k)‖]
  -- the `H^s` bound from `HΛ`
  have hE (k : ℕ) := velocityFrequencyEnergy_le_of_dissipative hc₀ hΛ ⟨R (f k), hdom k⟩
    (B := 2 * B ^ 2 + kv * B ^ 2) (by
      rw [neg_re_inner_gaussianDissipativePart h hs' hγ0.le hk]
      have hTk := hT k
      have h1 : RCLike.re ⟪gaussianBoundedPart K χ ε (R (f k)), R (f k)⟫_ℂ ≤ kv * B ^ 2 :=
        (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
          refine (mul_le_mul_of_nonneg_right ((gaussianBoundedPart K χ ε).le_opNorm _)
            (norm_nonneg _)).trans ?_
          calc ‖gaussianBoundedPart K χ ε‖ * ‖R (f k)‖ * ‖R (f k)‖ ≤
                ‖gaussianBoundedPart K χ ε‖ * B * B :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)) (hu k)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB)
            _ = kv * B ^ 2 := by rw [hkv]; ring))
      exact add_le_add hTk h1)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * B + (2 * B ^ 2 + kv * B ^ 2) / c₀ := ⟨_, rfl⟩
  have h0 : 0 ≤ (2 * B ^ 2 + kv * B ^ 2) / c₀ :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg hkv0 (sq_nonneg B))) hc₀.le
  have hBM : 2 * B ≤ M := by rw [hM]; linarith
  have hEM : (2 * B ^ 2 + kv * B ^ 2) / c₀ ≤ M := by rw [hM]; linarith
  have hM1 (k : ℕ) : ‖R (f k)‖ ≤ M := (hu k).trans (by linarith)
  have hM2 (k : ℕ) : ‖coreCollisionDifferenceOp K ⟨R (f k), linearizedOperator_domain_le K
      (hdom k)⟩‖ ≤ M := by
    have h1 := hT k
    generalize ‖coreCollisionDifferenceOp K ⟨R (f k), linearizedOperator_domain_le K
      (hdom k)⟩‖ = t at h1 ⊢
    by_contra hcon
    have : 2 * B < t := lt_of_le_of_lt hBM (not_le.1 hcon)
    nlinarith
  have hM3 (k : ℕ) := (hE k).trans (ENNReal.ofReal_le_ofReal hEM)
  let x : ℕ → (coreCollisionDifferenceOp K).domain :=
    fun k => ⟨R (f k), linearizedOperator_domain_le K (hdom k)⟩
  have hx1 : ∀ k, ‖((x k : _) : GaussianVelocitySpace 3)‖ ≤ M := hM1
  have hx2 : ∀ k, ‖coreCollisionDifferenceOp K (x k)‖ ≤ M := hM2
  have hx3 : ∀ k, velocityFrequencyEnergy s ⇑(𝓕 ((x k : _) : GaussianVelocitySpace 3) :
      GaussianVelocitySpace 3) ≤ ENNReal.ofReal M := hM3
  obtain ⟨ns, g, hns, hg⟩ := exists_subseq_tendsto_of_formDomain hs hs' hγ0 ha haπ hc hk hlow
    hx1 hx2 hx3
  exact ⟨ns, g, hns, hg⟩

/-- Assume `(1 : ℂ) ∈ Spectral.resolventSet A`, `μ ≠ 0`, and `Spectral.resolvent A 1 b = μ • b`.
Then there exists `hd : b ∈ A.domain` such that `A ⟨b, hd⟩` equals `(1 - μ⁻¹) • b`. -/
private theorem eq_smul_of_resolvent_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : E →ₗ.[ℂ] E} (hR : (1 : ℂ) ∈ Spectral.resolventSet A) {b : E} {μ : ℂ}
    (hμ : μ ≠ 0) (hb : Spectral.resolvent A 1 b = μ • b) :
    ∃ hd : b ∈ A.domain, A ⟨b, hd⟩ = (1 - μ⁻¹) • b := by
  have e1 : Spectral.resolvent A 1 (μ⁻¹ • b) = b := by
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hm := Spectral.resolvent_mem_domain hR (μ⁻¹ • b)
  have hs := Spectral.smul_sub_apply_resolvent hR (μ⁻¹ • b)
  refine ⟨e1 ▸ hm, ?_⟩
  have e2 : A ⟨b, e1 ▸ hm⟩ = A ⟨_, hm⟩ := congrArg A (Subtype.ext e1.symm)
  have e3 : A ⟨_, hm⟩ = (1 : ℂ) • Spectral.resolvent A 1 (μ⁻¹ • b) - μ⁻¹ • b :=
    (eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 hs).symm)
  rw [e2, e3, one_smul, e1, sub_smul, one_smul]

/-- **AMSY Proposition 4.4**: the eigenvectors of `L(µ)` form a basis of `L²_v`: there is a Hilbert
basis of `L²_v` consisting of eigenvectors of `L(µ)`, with real eigenvalues. -/
theorem exists_hilbertBasis_linearizedOperator_eigenvectors
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (GaussianVelocitySpace 3)) (lam : ι → ℝ),
      ∀ i, ∃ hi : (b i : GaussianVelocitySpace 3) ∈ (linearizedOperator K).domain,
        linearizedOperator K ⟨b i, hi⟩ = (lam i : ℂ) • b i := by
  have hR := mem_resolventSet_linearizedOperator_one h hs' hγ0.le hk
  set R := Spectral.resolvent (linearizedOperator K) 1
  have hc' := isCompactOperator_resolvent_linearizedOperator h hs hs' hγ0 ha haπ hc hk hlow hc₀
    hΛ
  have hsym : (R : GaussianVelocitySpace 3 →ₗ[ℂ] GaussianVelocitySpace 3).IsSymmetric := by
    intro f g
    have hf := Spectral.smul_sub_apply_resolvent hR.1 f
    have hg := Spectral.smul_sub_apply_resolvent hR.1 g
    have hcomm := inner_linearizedOperator_comm h (by norm_num) hs' hγ0.le hk
      ⟨R f, Spectral.resolvent_mem_domain hR.1 f⟩ ⟨R g, Spectral.resolvent_mem_domain hR.1 g⟩
    change ⟪R f, g⟫_ℂ = ⟪f, R g⟫_ℂ
    conv_lhs => rw [← hg]
    conv_rhs => rw [← hf]
    rw [inner_sub_right, inner_sub_left, one_smul, one_smul, hcomm]
  have hinj : Function.Injective R := by
    refine (injective_iff_map_eq_zero R).2 fun f hf => ?_
    have := Spectral.smul_sub_apply_resolvent hR.1 f
    have e : linearizedOperator K ⟨R f, Spectral.resolvent_mem_domain hR.1 f⟩ = 0 := by
      have : (⟨R f, Spectral.resolvent_mem_domain hR.1 f⟩ : (linearizedOperator K).domain) = 0 :=
        Subtype.ext hf
      rw [this, LinearPMap.map_zero]
    rw [e, hf, smul_zero, sub_zero] at this
    exact this.symm
  obtain ⟨ι, b, μ, hμ, hb⟩ := exists_hilbertBasis_eigenvectors_of_isCompactOperator R hc' hsym hinj
  have hreal (i : ι) : (starRingEnd ℂ) (μ i) = μ i := by
    have hne : (b i : GaussianVelocitySpace 3) ≠ 0 := b.orthonormal.ne_zero i
    exact hsym.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hb i), hne⟩)
  refine ⟨ι, b, fun i => 1 - ((μ i).re)⁻¹, fun i => ?_⟩
  obtain ⟨hd, he⟩ := eq_smul_of_resolvent_eq_smul hR.1 (hμ i) (hb i)
  refine ⟨hd, he.trans ?_⟩
  have : (μ i : ℂ) = ((μ i).re : ℂ) := (Complex.conj_eq_iff_re.1 (hreal i)).symm
  rw [this]
  push_cast
  rfl

/-- **`K` is relatively compact with respect to `Λ`** on `L²_v` (AMSY §4.1.2, before Corollary
4.1): if `hₙ` and `Λ hₙ` are bounded, `{hₙ}` is compact in `L²_v`. -/
theorem isRelativelyCompact_gaussianBoundedPart (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    Spectral.IsRelativelyCompact (gaussianDissipativePart K χ ε) (gaussianBoundedPart K χ ε) := by
  refine Spectral.isRelativelyCompact_of_forall fun x M hx hBx => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hx 0)
  obtain ⟨kv, hkv⟩ : ∃ kv : ℝ, kv = ‖gaussianBoundedPart K χ ε‖ := ⟨_, rfl⟩
  have hkv0 : 0 ≤ kv := hkv ▸ norm_nonneg _
  have hQ (k : ℕ) : -RCLike.re ⟪gaussianDissipativePart K χ ε (x k),
      ((x k : _) : GaussianVelocitySpace 3)⟫_ℂ ≤ M ^ 2 := by
    have h1 : -RCLike.re ⟪gaussianDissipativePart K χ ε (x k),
        ((x k : _) : GaussianVelocitySpace 3)⟫_ℂ ≤ ‖gaussianDissipativePart K χ ε (x k)‖ *
          ‖((x k : _) : GaussianVelocitySpace 3)‖ :=
      (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    exact h1.trans (by rw [sq]; exact mul_le_mul (hBx k) (hx k) (norm_nonneg _) hM0)
  have hE (k : ℕ) := velocityFrequencyEnergy_le_of_dissipative hc₀ hΛ (x k) (hQ k)
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = (1 + kv) * M + M ^ 2 / c₀ := ⟨_, rfl⟩
  have h0 : 0 ≤ M ^ 2 / c₀ := div_nonneg (sq_nonneg M) hc₀.le
  have hMM : M ≤ M' := by rw [hM']; nlinarith
  have hkM : (1 + kv) * M ≤ M' := by rw [hM']; linarith
  have hEM : M ^ 2 / c₀ ≤ M' := by rw [hM']; nlinarith
  have hT (k : ℕ) : ‖coreCollisionDifferenceOp K ⟨x k, linearizedOperator_domain_le K (x k).2⟩‖
      ≤ M' := by
    have h1 := neg_re_inner_gaussianDissipativePart (χ := χ) (ε := ε) h hs' hγ0.le hk (x k)
    have h2 : -RCLike.re ⟪gaussianBoundedPart K χ ε (x k), ((x k : _) : GaussianVelocitySpace 3)⟫_ℂ
        ≤ kv * M ^ 2 := by
      refine (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right ((gaussianBoundedPart K χ ε).le_opNorm _)
          (norm_nonneg _)).trans ?_)))
      rw [← hkv, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hx k) hkv0) (hx k) (norm_nonneg _)
        (mul_nonneg hkv0 hM0)
    have h3 := hQ k
    generalize ‖coreCollisionDifferenceOp K ⟨x k, linearizedOperator_domain_le K (x k).2⟩‖ = t
      at h1 ⊢
    by_contra hcon
    have h4 : (1 + kv) * M < t := lt_of_le_of_lt hkM (not_le.1 hcon)
    have h5 : M ≤ (1 + kv) * M := by nlinarith
    nlinarith
  have hx1 : ∀ k, ‖(((⟨x k, linearizedOperator_domain_le K (x k).2⟩ :
      (coreCollisionDifferenceOp K).domain) : _) : GaussianVelocitySpace 3)‖ ≤ M' :=
    fun k => (hx k).trans hMM
  have hx3 : ∀ k, velocityFrequencyEnergy s ⇑(𝓕 (((⟨x k, linearizedOperator_domain_le K (x k).2⟩ :
      (coreCollisionDifferenceOp K).domain) : _) : GaussianVelocitySpace 3) :
        GaussianVelocitySpace 3) ≤ ENNReal.ofReal M' :=
    fun k => (hE k).trans (ENNReal.ofReal_le_ofReal hEM)
  obtain ⟨ns, g, hns, hg⟩ := exists_subseq_tendsto_of_formDomain hs hs' hγ0 ha haπ hc hk hlow
    hx1 hT hx3
  exact ⟨ns, _, hns, ((gaussianBoundedPart K χ ε).continuous.tendsto g).comp hg⟩

/-- **AMSY Corollary 4.1**: the essential spectrum of `L(µ) = K - Λ` on `L²_v` lies in
`(-∞, -c₀]`; above `-c₀` the spectrum of `L(µ)` is a countable set of isolated eigenvalues with
finite-rank Riesz projections (in particular `0`, if it is in the spectrum, is such an
eigenvalue). Weyl's theorem with Remark 4.1 and the relative compactness of `K`. -/
theorem essentialSpectrum_linearizedOperator_subset (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    Spectral.essentialSpectrum (linearizedOperator K) ⊆ {z : ℂ | z.im = 0 ∧ z.re ≤ -c₀} ∧
      (Spectral.spectrum (linearizedOperator K) ∩ {z : ℂ | -c₀ < z.re}).Countable ∧
      Spectral.spectrum (linearizedOperator K) ∩ {z : ℂ | -c₀ < z.re} ⊆
        Spectral.discreteSpectrum (linearizedOperator K) := by
  have hκ := fun g => (formCoercive_of_dissipative (χ := χ) (ε := ε) h hs hs' hγ0.le hk hc₀ hΛ g).1
  have hK := isRelativelyCompact_gaussianBoundedPart h hs hs' hγ0 ha haπ hc hk hlow hc₀ hΛ
  have hΩo : IsOpen {z : ℂ | -c₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected {z : ℂ | -c₀ < z.re} := (convex_halfSpace_re_gt (-c₀)).isPreconnected
  have hΩ : {z : ℂ | -c₀ < z.re} ⊆ Spectral.resolventSet (gaussianDissipativePart K χ ε) :=
    fun z hz => (mem_resolventSet_gaussianDissipativePart h hs hs' hγ0.le ha haπ hc hk hlow hc₀
      hκ hz).1
  have hL : addBounded (gaussianDissipativePart K χ ε) (gaussianBoundedPart K χ ε) =
      linearizedOperator K := (linearizedOperator_eq_addBounded K χ ε).symm
  have h1 := (mem_resolventSet_linearizedOperator_one h hs' hγ0.le hk).1
  have hreg : ∃ z ∈ {z : ℂ | -c₀ < z.re}, ¬ Spectral.HasEigenvalue
      (addBounded (gaussianDissipativePart K χ ε) (gaussianBoundedPart K χ ε)) z :=
    ⟨1, by simp only [Set.mem_setOf_eq, Complex.one_re]; linarith,
      by rw [hL]; exact Spectral.not_hasEigenvalue_of_mem_resolventSet h1⟩
  have hW := Spectral.spectrum_addBounded_inter_subset_discreteSpectrum hK hΩo hΩc hΩ hreg
  have hE := Spectral.essentialSpectrum_addBounded_inter_eq_empty hK hΩo hΩc hΩ hreg
  rw [hL] at hW hE
  refine ⟨fun z hz => ⟨?_, ?_⟩, hW.1, hW.2⟩
  · by_contra him
    exact hz.1 (mem_resolventSet_of_isSelfAdjoint
      (isSelfAdjoint_linearizedOperator h (by norm_num) hs' hγ0.le hk) him)
  · by_contra hre
    have : z ∈ Spectral.essentialSpectrum (linearizedOperator K) ∩ {z : ℂ | -c₀ < z.re} :=
      ⟨hz, not_le.1 hre⟩
    rw [hE] at this
    exact this

end Proposition44

end KineticTheory.Boltzmann.AMSY
