import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinWeakSolution
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Weyl
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Potentials.Newtonian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# Interior regularity of the weak Robin solution: a smooth representative

Let `u ∈ H¹(Ω)` be a weak solution of the Robin problem `Δu = f` in `Ω`, `∂_νu + βu = g` on `∂Ω`
(`Elliptic.Robin.IsWeakSolution`, `RobinWeakSolution`) on a bounded Lipschitz domain
`Ω` of a finite-dimensional real inner product space `E`, `dim E ≥ 2`, with `f` continuous on `E`
and `C^∞` on `Ω`. This module proves
**interior regularity** in its strongest form: `u` has a representative which is `C^∞` on `Ω` and
solves `Δũ = f` pointwise on `Ω` (`IsWeakSolution.exists_smooth_rep`). In particular
`u|_V ∈ H^k(V)` for every `V ⋐ Ω` and every `k` (`IsWeakSolution.memWkp_of_closure_subset`).

## Route

1. **Weak Poisson equation** (on any finite-dimensional `E`). Testing the weak Robin identity
   against `φ ∈ 𝓓(Ω) ⊆ H¹₀(Ω)` kills the boundary terms (`trace_apply_eq_zero_of_mem_WkpZero`),
   and `a(u, φ) = −∫_Ω u Δφ` (`dirichletForm_testFunctionToWkpSpace_eq_neg_integral_mul_laplacian`),
   so `∫_Ω u Δφ = ∫_Ω f φ` (`IsWeakSolution.integral_mul_laplacian`,
   `PDEResLib.Laplace.IsWeakPoissonOn`).
2. **Particular solution.** For `f̃ ∈ C_c^∞(ℝⁿ)` the Newtonian potential `Φ ∗ f̃`
   (`Laplace/Potentials/Newtonian.lean`; the logarithmic potential for `n = 2`) is a `C^∞`
   solution of `Δw = −f̃` (`exists_contDiff_laplacian_eq_neg`).
3. **Weyl's lemma.** Near `x₀ ∈ Ω`, with `f̃ = χ f` for a smooth bump `χ = 1` on `B(x₀, r)`,
   `u + w` is weakly harmonic on `B(x₀, r)` (Green's second identity for the smooth `w`,
   `PDEResLib.integral_mul_laplacian_eq_integral_laplacian_mul`), hence equals a.e. a `C^∞` harmonic
   function (`PDEResLib.Laplace.IsWeaklyHarmonicOn.smooth_harmonic_harmonicRep_and_ae_eq`);
   `h = harmonicRep (u + w) − w` is the local smooth representative
   (`PDEResLib.Laplace.exists_smooth_rep_ball`).
4. **Gluing.** The local representatives all agree with the limit `harmonicRep u` of the ball
   averages of `u` (`PDEResLib.Laplace.contDiffOn_harmonicRep_of_locally`), which is therefore `C^∞`
   on `Ω` with `Δũ = f` and `u = ũ` a.e. (`PDEResLib.Laplace.exists_smooth_rep`).
-/

noncomputable section

open MeasureTheory Set Bornology Filter Topology InnerProductSpace TopologicalSpace PDEResLib
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian Distributions

/-! ### The weak Poisson equation -/

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `U` solves `ΔU = f` weakly on `Ω`: `∫_Ω U Δφ = ∫_Ω f φ` for every test function `φ ∈ 𝓓(Ω)`. -/
def IsWeakPoissonOn (U f : E → ℝ) (Ω : Opens E) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, U x * Δ (φ : E → ℝ) x = ∫ x in Ω, f x * φ x

/-- `U Δψ` is integrable on `Ω` for `U ∈ L¹_loc(Ω)` and `ψ ∈ C²_c(Ω)`. -/
theorem integrableOn_mul_laplacian {Ω : Set E} {U ψ : E → ℝ} (hU : LocallyIntegrableOn U Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    IntegrableOn (fun x ↦ U x * Δ ψ x) Ω := by
  have hK : IsCompact (tsupport ψ) := hψc
  have h1 : IntegrableOn (fun x ↦ U x * Δ ψ x) (tsupport ψ) :=
    (hU.integrableOn_compact_subset hψΩ hK).mul_continuousOn
      hψ.continuous_laplacian.continuousOn hK
  have hsupp : Function.support (fun x ↦ U x * Δ ψ x) ⊆ tsupport ψ := by
    intro x hx
    by_contra h
    exact hx (by simp only [laplacian_eq_zero_of_notMem_tsupport h, mul_zero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp h1).integrableOn

/-- Restricting the pairing with `Δψ` to a smaller set containing the support of `ψ`. -/
theorem setIntegral_mul_laplacian_eq_of_subset {s t : Set E} (hst : s ⊆ t) (U ψ : E → ℝ)
    (hψs : tsupport ψ ⊆ s) :
    ∫ x in s, U x * Δ ψ x = ∫ x in t, U x * Δ ψ x := by
  have h0 : ∀ x, x ∉ tsupport ψ → U x * Δ ψ x = 0 := fun x hx ↦ by
    rw [laplacian_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ h0 x fun h ↦ hx (hψs h),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ h0 x fun h ↦ hx (hst (hψs h))]

/-! ### Interior regularity for the weak Poisson equation (Weyl's lemma with a source) -/

/-- **A smooth solution of `Δw = −f` for `f ∈ C_c^∞(E)`**, `dim E ≥ 2`: the Newtonian
potential `Φ ∗ f` (the logarithmic potential for `dim E = 2`). -/
theorem exists_contDiff_laplacian_eq_neg (hE : 2 ≤ Module.finrank ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ ∀ x, Δ w x = -f x := by
  exact ⟨newtonianPotential f, contDiff_newtonianPotential hf hfc,
    laplacian_newtonianPotential hE (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hfc⟩

/-- **Green's second identity on a set containing the support**: `∫_S w Δψ = ∫_S Δw ψ` for
`w ∈ C²(E)` and `ψ ∈ C²_c(E)` with `supp ψ ⊆ S`. -/
theorem setIntegral_mul_laplacian_eq_setIntegral_laplacian_mul {S : Set E} {w ψ : E → ℝ}
    (hw : ContDiff ℝ 2 w) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ S) : ∫ x in S, w x * Δ ψ x = ∫ x in S, Δ w x * ψ x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [laplacian_eq_zero_of_notMem_tsupport fun h ↦ hx (hψS h), mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψS h), mul_zero]]
  exact integral_mul_laplacian_eq_integral_laplacian_mul hw hψ hψc

/-- **Local smooth representative** (Weyl's lemma with a smooth source): if `U ∈ L¹_loc(Ω)` solves
`ΔU = f` weakly on `Ω` with `f ∈ C^∞(Ω)`, then on every ball `B(x₀, r)` with
`B̄(x₀, 2r) ⊆ Ω` there is a `C^∞` function `h` with `Δh = f` and `U = h` a.e. -/
theorem exists_smooth_rep_ball (hE : 2 ≤ Module.finrank ℝ E) {Ω : Opens E} {U f : E → ℝ}
    (hU : LocallyIntegrableOn U Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hP : IsWeakPoissonOn U f Ω)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall x₀ (2 * r) ⊆ Ω) :
    ∃ h : E → ℝ, ContDiffOn ℝ ∞ h (Metric.ball x₀ r) ∧
      (∀ x ∈ Metric.ball x₀ r, Δ h x = f x) ∧
      ∀ᵐ x, x ∈ Metric.ball x₀ r → U x = h x := by
  let B : Opens E := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hBΩ : (B : Set E) ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hB
  -- the smooth cutoff `χ = 1` on `B(x₀, r)`, supported in `B̄(x₀, 2r) ⊆ Ω`
  let χ : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  have hχ1 : ∀ x ∈ B, χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  obtain ⟨w, hw, hΔw⟩ := exists_contDiff_laplacian_eq_neg hE
    (contDiff_cutoff_mul_of_contDiffOn Ω.isOpen χ.contDiff (χ.tsupport_eq.trans_subset hB) hf)
    χ.hasCompactSupport.mul_right
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.mpr le_top)
  have hwi (S : Set E) : LocallyIntegrableOn w S :=
    hw.continuous.locallyIntegrable.locallyIntegrableOn _
  -- `U + w` is weakly harmonic on `B(x₀, r)`: `∫_B (U + w) Δψ = ∫_Ω (f - χ f) ψ = 0`
  have hweak : IsWeaklyHarmonicOn (fun x ↦ U x + w x) B := by
    refine ⟨(hU.mono_set hBΩ).add (hwi _), fun ψ ↦ ?_⟩
    have hψΩ : tsupport ψ ⊆ Ω := ψ.tsupport_subset.trans hBΩ
    have hψ2 : ContDiff ℝ 2 ψ := ψ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
    have hPψ : ∫ x in Ω, U x * Δ (ψ : E → ℝ) x = ∫ x in Ω, f x * ψ x :=
      hP ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψΩ⟩
    have hwψ := setIntegral_mul_laplacian_eq_setIntegral_laplacian_mul hw2 hψ2
      ψ.hasCompactSupport hψΩ
    have hfw : ∫ x in Ω, f x * ψ x = -∫ x in Ω, Δ w x * ψ x := by
      rw [← integral_neg]
      congr 1 with x
      by_cases hx : x ∈ B
      · rw [hΔw, hχ1 x hx, one_mul, neg_mul, neg_neg]
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)]
        simp
    rw [setIntegral_mul_laplacian_eq_of_subset hBΩ _ _ ψ.tsupport_subset]
    simp_rw [add_mul]
    rw [integral_add (integrableOn_mul_laplacian hU hψ2 ψ.hasCompactSupport hψΩ)
      (integrableOn_mul_laplacian (hwi _) hψ2 ψ.hasCompactSupport hψΩ), hPψ, hwψ, hfw,
      neg_add_cancel]
  obtain ⟨hs, hharm, hae⟩ := hweak.smooth_harmonic_harmonicRep_and_ae_eq
  refine ⟨harmonicRep (fun x ↦ U x + w x) - w, hs.sub hw.contDiffOn, fun x hx ↦ ?_, ?_⟩
  · rw [ContDiffAt.laplacian_sub ((hs.contDiffAt (B.isOpen.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.mpr le_top)) hw2.contDiffAt, hharm x hx, hΔw, hχ1 x hx, one_mul,
      zero_sub, neg_neg]
  · filter_upwards [hae] with x hx hxB
    rw [Pi.sub_apply, ← hx hxB, add_sub_cancel_right]

/-- **Interior regularity for the weak Poisson equation**: if `U ∈ L¹_loc(Ω)` solves `ΔU = f`
weakly on the open set `Ω ⊆ E` (`dim E ≥ 2`) with `f ∈ C^∞(Ω)`, then `U` agrees a.e. on `Ω` with a
function `ũ ∈ C^∞(Ω)` satisfying `Δũ = f` pointwise on `Ω`. -/
theorem exists_smooth_rep (hE : 2 ≤ Module.finrank ℝ E) {Ω : Opens E} {U f : E → ℝ}
    (hU : LocallyIntegrableOn U Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hP : IsWeakPoissonOn U f Ω) :
    ∃ ũ : E → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ (∀ x ∈ Ω, Δ ũ x = f x) ∧
      ∀ᵐ x, x ∈ Ω → U x = ũ x := by
  refine ⟨harmonicRep U, contDiffOn_harmonicRep_of_locally fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
  exact ⟨R / 2, half_pos hR, exists_smooth_rep_ball hE hU hf hP (half_pos hR)
    (by rwa [mul_div_cancel₀ _ two_ne_zero])⟩

end PDEResLib.Laplace

/-! ### Interior regularity of the weak Robin solution -/

namespace Elliptic.Robin

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- **The weak Robin solution solves the Poisson equation weakly in the interior**: for every
`φ ∈ 𝓓(Ω)`, `∫_Ω u Δφ = ∫_Ω f φ`. -/
theorem IsWeakSolution.integral_mul_laplacian (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) u)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, u x * Δ (φ : E → ℝ) x = ∫ x in Ω, f x * φ x := by
  have h := hu (testFunctionToWkpSpace volume Ω 2 1 ℝ φ)
  rw [robinForm, robinRHS_apply, trace_apply_eq_zero_of_mem_WkpZero
      (testFunctionToWkpSpace_mem_WkpZero (μ := volume) (p := 2) (k := 1) φ),
    dirichletForm_testFunctionToWkpSpace_eq_neg_integral_mul_laplacian, inner_neg_left,
    inner_ofContinuousDomain_toLp hb hf
      (coeFn_testFunctionToWkpSpace (μ := volume) (p := 2) (k := 1) φ)] at h
  simpa only [inner_zero_right, mul_zero, add_zero, neg_inj] using h

/-- The weak Robin solution is a weak solution of Poisson's equation on `Ω`. -/
theorem IsWeakSolution.isWeakPoissonOn (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) u) :
    Laplace.IsWeakPoissonOn (u : E → ℝ) f Ω :=
  hu.integral_mul_laplacian hΩ hb hf hg

/-! ### Interior regularity -/

/-- **Interior regularity of the weak Robin solution.** Let `u ∈ H¹(Ω)` be a weak solution of the
Robin problem `Δu = f`, `∂_νu + βu = g` on a bounded Lipschitz domain `Ω ⊆ E`, `dim E ≥ 2`, with
`f` continuous on `E` and `C^∞` on `Ω` (`g` continuous). Then `u` has a representative
`ũ ∈ C^∞(Ω)` with `Δũ = f` pointwise on `Ω`: `u x = ũ x` for a.e. `x ∈ Ω`. -/
theorem IsWeakSolution.exists_smooth_rep (hE : 2 ≤ Module.finrank ℝ E)
    (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} {f g : E → ℝ} (hf : Continuous f)
    (hfΩ : ContDiffOn ℝ ∞ f Ω) (hg : Continuous g) {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) u) :
    ∃ ũ : E → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ (∀ x ∈ Ω, Δ ũ x = f x) ∧
      ∀ᵐ x, x ∈ Ω → u x = ũ x :=
  Laplace.exists_smooth_rep hE (u.memWkp.locallyIntegrableOn one_pos) hfΩ
    (hu.isWeakPoissonOn hΩ hb hf hg)

/-- Interior regularity in the form `ũ =ᵐ[volume.restrict Ω] u`. -/
theorem IsWeakSolution.exists_smooth_rep_ae_restrict (hE : 2 ≤ Module.finrank ℝ E)
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {β : ℝ}
    {f g : E → ℝ} (hf : Continuous f) (hfΩ : ContDiffOn ℝ ∞ f Ω) (hg : Continuous g)
    {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) u) :
    ∃ ũ : E → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ (∀ x ∈ Ω, Δ ũ x = f x) ∧
      ũ =ᵐ[volume.restrict (Ω : Set E)] u := by
  obtain ⟨ũ, hs, hlap, hae⟩ := hu.exists_smooth_rep hE hΩ hb hf hfΩ hg
  refine ⟨ũ, hs, hlap, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hae] with x hx hxΩ
  exact (hx hxΩ).symm

/-- Interior regularity for globally smooth `f`. -/
theorem IsWeakSolution.exists_smooth_rep_of_contDiff (hE : 2 ≤ Module.finrank ℝ E)
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {β : ℝ}
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Continuous g) {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf.continuous) (ofContinuousBoundary hΩ hb hg)
      u) :
    ∃ ũ : E → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ (∀ x ∈ Ω, Δ ũ x = f x) ∧
      ∀ᵐ x, x ∈ Ω → u x = ũ x :=
  hu.exists_smooth_rep hE hΩ hb hf.continuous hf.contDiffOn hg

/-- **`u|_V ∈ H^k(V)` for `V ⋐ Ω`**: on every bounded open `V` with `closure V ⊆ Ω`, the weak
solution lies in `W^{k,2}(V)` for every `k` (its smooth representative of
`IsWeakSolution.exists_smooth_rep` is bounded with all its derivatives on the compact set
`closure V`). -/
theorem IsWeakSolution.memWkp_of_closure_subset (hE : 2 ≤ Module.finrank ℝ E)
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {β : ℝ}
    {f g : E → ℝ} (hf : Continuous f) (hfΩ : ContDiffOn ℝ ∞ f Ω) (hg : Continuous g)
    {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) u)
    {V : Opens E} (hVb : IsBounded (V : Set E)) (hVΩ : closure (V : Set E) ⊆ Ω)
    (k : ℕ) : MemWkp volume V 2 k (u : E → ℝ) := by
  obtain ⟨ũ, hs, -, hae⟩ := hu.exists_smooth_rep hE hΩ hb hf hfΩ hg
  have h1 : MemWkp volume V 2 k ũ :=
    memWkp_of_contDiffOn_of_isCompact (hs.of_le (by exact_mod_cast le_top)) hVb.isCompact_closure
      subset_closure hVΩ
  refine h1.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
  filter_upwards [hae] with x hx hxV
  exact (hx (hVΩ (subset_closure hxV))).symm

end General

end Elliptic.Robin

end
