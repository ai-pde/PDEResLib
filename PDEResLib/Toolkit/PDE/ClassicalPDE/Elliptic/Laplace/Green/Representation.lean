import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension
import PDEResLib.Toolkit.Calculus.Integration.ParametricSetIntegral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Potentials.FundamentalSolution
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates

/-!
# Green's representation formula

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2`, `Δ` Mathlib's
Laplacian, `σ = μHE[n - 1]` the surface measure on spheres and `Φ` the fundamental solution of
`−Δ` (`Potentials/FundamentalSolution.lean`).

## Main results

* `PDEResLib.Laplace.setIntegral_laplacian_ball_eq`,
  `PDEResLib.Laplace.setIntegral_mul_laplacian_sub_ball_eq`: Gauss's theorem and Green's second
  identity on a ball, with the normal `ν(x) = (x − c)/r`;
* `PDEResLib.Laplace.hasDerivAt_integral_ball`: `d/dρ ∫_{B(c,ρ)} h = ∫_{∂B(c,ρ)} h dσ` for `h`
  continuous; `PDEResLib.Laplace.continuousOn_integral_sphere_param`: continuity of parametric
  sphere integrals;
* `PDEResLib.Laplace.eq_integral_sphere_sub_integral_ball_fundamentalSolution` (**Green's
  representation formula on a ball**; `eq_integral_sphere_sub_integral_ball_of_mem_ball` for an
  arbitrary pole in the ball): for `u ∈ C²` near `B̄(x₀,R)`,
  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ∂_ν u − u ∂_ν Φ(x−x₀)) dσ − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`;
* `PDEResLib.Laplace.representation_of_hasCompactSupport`: `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx` for
  `u ∈ C²_c(E)`;
* `PDEResLib.Laplace.eq_integral_boundaryMeasure_sub_integral_fundamentalSolution` (**Green's
  representation formula on a bounded `C¹` domain** `Ω`): for `x ∈ Ω`,
  `u(x) = ∫_{∂Ω} Φ(y−x) ∂_ν u dσ − ∫_{∂Ω} u ∂_ν Φ(y−x) dσ − ∫_Ω Φ(y−x) Δu(y) dy`.

## Implementation notes

The formula for `C²_c` functions comes first and is proved without excising a small ball, uniformly
in `n ≥ 2` (the logarithmic case included). With `φ = Φ̃` the radial profile of `Φ`, `ψ` the
spherical mean (`ψ(0) = σₙ u(x₀)`), `D = ψ'` and `K(ρ) = ρ^{n−1} φ(ρ)`, which is continuous at `0`,
the function `G = K D + ψ / σₙ` satisfies `G'(ρ) = K(ρ) ∫_{S(0,1)} Δu(x₀ + ρω) dσ(ω)`, because
`ρ^{n−1} D(ρ) = ∫_{B(x₀,ρ)} Δu` and `φ' = −ρ^{1−n}/σₙ`. In polar coordinates the integral of `G'` is
`∫ Φ(x − x₀) Δu`, and `G(0) = u(x₀)`, `G(R) = 0` for large `R`. The formula on `C¹` domains cuts off
the singularity with a bump function, uses Green's second identity on `Ω` away from `x` and the
formula for `C²_c` functions near `x`; the ball is a special case.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace Bornology
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient vanishes off the (closed) support. -/
theorem gradient_eq_zero_of_notMem_tsupport {u : E → ℝ} {x : E} (hx : x ∉ tsupport u) :
    gradient u x = 0 := by
  rw [gradient, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
  simp

/-! ### Gauss's theorem and Green's second identity on a ball -/

/-- **Gauss's theorem on a ball**: for `u` of class `C²` on an open set containing
`closedBall c r`, `∫_{B(c,r)} Δu = ∫_{∂B(c,r)} ⟪∇u, (x − c)/r⟫ dσ`. -/
theorem setIntegral_laplacian_ball_eq {c : E} {r : ℝ} (hr : 0 < r) {O : Set E} (hO : IsOpen O)
    (hBO : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in ball c r, Δ u x =
      ∫ x in sphere c r, ⟪gradient u x, r⁻¹ • (x - c)⟫ ∂μHE[finrank ℝ E - 1] := by
  rw [(hasCkBoundary_ball c r 1).setIntegral_laplacian_eq_inner_gradient isBounded_ball hO
    (by rwa [closure_ball c hr.ne']) hu, boundaryMeasure_ball c hr.ne']
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
    rw [outwardNormal_ball hr hx]

/-- **Green's second identity on a ball**: for `u`, `v` of class `C²` on an open set containing
`closedBall c r`, `∫_{B(c,r)} (u Δv − v Δu) = ∫_{∂B} u ⟪∇v, ν⟫ dσ − ∫_{∂B} v ⟪∇u, ν⟫ dσ`,
`ν(x) = (x − c)/r`. -/
theorem setIntegral_mul_laplacian_sub_ball_eq {c : E} {r : ℝ} (hr : 0 < r) {O : Set E}
    (hO : IsOpen O) (hBO : closedBall c r ⊆ O) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hv : ContDiffOn ℝ 2 v O) :
    ∫ x in ball c r, (u x * Δ v x - v x * Δ u x) =
      ∫ x in sphere c r, u x * ⟪gradient v x, r⁻¹ • (x - c)⟫ ∂μHE[finrank ℝ E - 1] -
        ∫ x in sphere c r, v x * ⟪gradient u x, r⁻¹ • (x - c)⟫ ∂μHE[finrank ℝ E - 1] := by
  rw [(hasCkBoundary_ball c r 1).setIntegral_mul_laplacian_sub_eq isBounded_ball hO
    (by rwa [closure_ball c hr.ne']) hu hv, boundaryMeasure_ball c hr.ne']
  congr 1 <;> exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
    rw [outwardNormal_ball hr hx]

/-! ### Two integration tools -/

/-- **Continuity of parametric sphere integrals**: if `F` is jointly continuous on
`[a,b] × S(0,1)`, then `ρ ↦ ∫_{S(0,1)} F ρ ω dσ(ω)` is continuous on `[a,b]`. -/
theorem continuousOn_integral_sphere_param {a b : ℝ} {F : ℝ → E → ℝ}
    (hF : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Icc a b ×ˢ sphere (0 : E) 1)) :
    ContinuousOn (fun ρ ↦ ∫ w in sphere (0 : E) 1, F ρ w ∂μHE[finrank ℝ E - 1]) (Icc a b) := by
  have := isFiniteMeasure_restrict_sphere (0 : E) one_pos
  exact ParametricIntegral.continuousOn_setIntegral_of_continuousOn (isCompact_sphere 0 1)
    subset_rfl isClosed_sphere.measurableSet (isFiniteMeasure_restrict.1 this) isCompact_Icc
    (hF.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩)

/-- **Differentiating integrals over expanding balls**: for `h` continuous on `closedBall c R`
and `0 < r < R`, `d/dρ ∫_{B(c,ρ)} h |_{ρ = r} = ∫_{∂B(c,r)} h dσ`. -/
theorem hasDerivAt_integral_ball [Nontrivial E] {c : E} {R : ℝ} {h : E → ℝ}
    (hh : ContinuousOn h (closedBall c R)) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ ↦ ∫ x in ball c ρ, h x) (∫ x in sphere c r, h x ∂μHE[finrank ℝ E - 1])
      r := by
  set g : ℝ → ℝ := fun ρ ↦ ρ ^ (finrank ℝ E - 1) * sphericalMean h c ρ with hg_def
  have hgc : ContinuousOn g (Icc 0 R) :=
    ((continuousOn_pow _).mul (continuousOn_sphericalMean_of_continuousOn hh)).mono
      (Icc_subset_Icc (by linarith) le_rfl)
  have hg_eq : ∀ ρ : ℝ, 0 < ρ → ∫ x in sphere c ρ, h x ∂μHE[finrank ℝ E - 1] = g ρ :=
    fun ρ hρ ↦ setIntegral_sphere_eq_sphericalMean h c hρ
  have hE : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∫ x in ball c ρ, h x = ∫ t in (0 : ℝ)..ρ, g t := by
    intro ρ hρ hρR
    rw [setIntegral_ball_eq_integral_Ioo_integral_sphere c
      (integrableOn_ball_of_continuousOn (hh.mono (closedBall_subset_closedBall hρR.le))),
      intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hg_eq t ht.1
  have hev : (fun ρ ↦ ∫ x in ball c ρ, h x) =ᶠ[𝓝 r] fun ρ ↦ ∫ t in (0 : ℝ)..ρ, g t := by
    filter_upwards [Ioo_mem_nhds hr hrR] with ρ hρ
    exact hE ρ hρ.1 hρ.2
  have hint : IntervalIntegrable g volume 0 r :=
    (hgc.mono (Icc_subset_Icc le_rfl hrR.le)).intervalIntegrable_of_Icc hr.le
  have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
    (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr, hrR⟩
  have hcont : ContinuousAt g r := hgc.continuousAt (Icc_mem_nhds hr hrR)
  rw [hg_eq r hr]
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).congr_of_eventuallyEq hev

/-! ### Compactly supported functions -/

/-- **Representation of `C²_c` functions** (`n ≥ 2`): `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx` for
`u ∈ C²(E)` with compact support. -/
theorem representation_of_hasCompactSupport (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport u) (x₀ : E) :
    u x₀ = -∫ x, fundamentalSolution (x - x₀) * Δ u x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) :=
    measureReal_sphere_pos 0 one_pos
  obtain ⟨R, hR, hRu⟩ := hsupp.isCompact.isBounded.subset_ball_lt 0 x₀
  have hlap : Continuous (Δ u) := hu.continuous_laplacian
  -- the spherical mean `ψ`, its derivative `D`, and `G = K D + ψ / σ`, `K ρ = ρⁿ⁻¹ Φ̃(ρ)`
  set D : ℝ → ℝ := fun ρ ↦ ∫ e in sphere (0 : E) 1, fderiv ℝ u (x₀ + ρ • e) e ∂μHE[finrank ℝ E - 1]
  set K : ℝ → ℝ := fun ρ ↦ ρ ^ (finrank ℝ E - 1) * fundamentalSolutionRadial E ρ
  have hKc : ContinuousOn K (Icc 0 R) :=
    (continuousOn_pow_mul_fundamentalSolutionRadial hn).mono Icc_subset_Ici_self
  have hψ (ρ : ℝ) : HasDerivAt (sphericalMean u x₀) (D ρ) ρ :=
    hasDerivAt_sphericalMean isOpen_univ (subset_univ _) (hu.of_le one_le_two).contDiffOn
      (lt_add_one |ρ|)
  have hDc : ContinuousOn D (Icc 0 R) := continuousOn_integral_sphere_param
    (((hu.continuous_fderiv two_ne_zero).comp (by fun_prop)).clm_apply
      continuous_snd).continuousOn
  have hD {ρ : ℝ} (hρ : 0 < ρ) :
      D ρ = (ρ ^ (finrank ℝ E - 1))⁻¹ * ∫ x in ball x₀ ρ, Δ u x :=
    integral_fderiv_sphere_eq isOpen_univ hρ (subset_univ _) hu.contDiffOn
  have hG (ρ) (hρ : ρ ∈ Ioo 0 R) : HasDerivAt (fun ρ ↦ K ρ * D ρ + sphericalMean u x₀ ρ /
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1)) (K ρ * sphericalMean (Δ u) x₀ ρ) ρ := by
    have hE := hasDerivAt_integral_ball (c := x₀) (R := ρ + 1) hlap.continuousOn hρ.1 (lt_add_one ρ)
    rw [setIntegral_sphere_eq_sphericalMean _ x₀ hρ.1] at hE
    have hp {t : ℝ} (ht : 0 < t) : t ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ ht.ne'
    have h := ((hasDerivAt_fundamentalSolutionRadial (E := E) (by omega) hρ.1).mul
      hE).congr_of_eventuallyEq (f₁ := fun ρ ↦ K ρ * D ρ) (by
        filter_upwards [Ioi_mem_nhds hρ.1] with t ht
        simp only [K, hD ht, Pi.mul_apply]
        field_simp [hp ht])
    refine (h.add ((hψ ρ).div_const _)).congr_deriv ?_
    simp only [hD hρ.1, K]
    field_simp [hp hρ.1]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    ((hKc.mul hDc).add ((HasDerivAt.continuousOn fun ρ _ ↦ hψ ρ).div_const _)) hG
    ((hKc.mul ((continuousOn_sphericalMean_of_continuousOn hlap.continuousOn).mono
      (Icc_subset_Icc (by linarith) le_rfl))).intervalIntegrable_of_Icc hR.le)
  -- everything vanishes outside `B(x₀, R)`
  have hout {x : E} (hx : x ∉ ball x₀ R) : x ∉ tsupport u := fun h ↦ hx (hRu h)
  have hS {e : E} (he : e ∈ sphere (0 : E) 1) : x₀ + R • e ∉ ball x₀ R := by
    simp [norm_smul, mem_sphere_zero_iff_norm.1 he, abs_of_pos hR]
  have hDR : D R = 0 := setIntegral_eq_zero_of_forall_eq_zero fun e he ↦ by
    rw [fderiv_of_notMem_tsupport ℝ (hout (hS he)), zero_apply]
  have hψR : sphericalMean u x₀ R = 0 := setIntegral_eq_zero_of_forall_eq_zero fun e he ↦
    image_eq_zero_of_notMem_tsupport (hout (hS he))
  have hK0 : K 0 = 0 := by simp [K, show finrank ℝ E - 1 ≠ 0 by omega]
  -- polar coordinates
  have hI : ∫ x, fundamentalSolution (x - x₀) * Δ u x =
      ∫ ρ in (0 : ℝ)..R, K ρ * sphericalMean (Δ u) x₀ ρ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x₀ R) fun x hx ↦ by
        rw [laplacian_eq_zero_of_notMem_tsupport (hout hx), mul_zero],
      setIntegral_ball_eq_integral_Ioo_integral_sphere x₀
        (integrableOn_fundamentalSolution_sub_mul x₀ R hlap.continuousOn),
      intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet
        (fun x hx ↦ by rw [fundamentalSolution_sub_of_mem_sphere hx]),
      integral_const_mul, setIntegral_sphere_eq_sphericalMean _ x₀ hρ.1]
    ring
  simp only [Pi.add_apply, Pi.mul_apply, hDR, hψR, hK0, sphericalMean_zero] at hFTC
  rw [hI, hFTC]
  field_simp
  ring

/-! ### Green's representation formula on a bounded `C¹` domain -/

/-- **Green's representation formula on a bounded `C¹` domain** (`n ≥ 2`). For `Ω` bounded and
open with `C¹` boundary, outward unit normal `ν = outwardNormal Ω` and surface measure
`boundaryMeasure Ω`, `u ∈ C²(O)` with `O ⊇ Ω̄` open, and `x ∈ Ω`:

  `u(x) = ∫_{∂Ω} Φ(y−x) ⟪∇u, ν⟫ dσ − ∫_{∂Ω} u ⟪∇Φ(y−x), ν⟫ dσ − ∫_Ω Φ(y−x) Δu(y) dy`. -/
theorem eq_integral_boundaryMeasure_sub_integral_fundamentalSolution (hn : 2 ≤ finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E} (hx : x ∈ Ω) :
    u x = (∫ y, fundamentalSolution (y - x) * ⟪gradient u y, outwardNormal Ω y⟫
        ∂boundaryMeasure Ω) -
      (∫ y, u y * ⟪gradient (fun z : E ↦ fundamentalSolution (z - x)) y, outwardNormal Ω y⟫
        ∂boundaryMeasure Ω) -
      ∫ y in Ω, fundamentalSolution (y - x) * Δ u y := by
  obtain ⟨δ, hδ, hδΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  -- cut-offs `χ` and `θ` around `x`, with `θ = 1` near `supp χ`
  let χ : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let θ : ContDiffBump x := ⟨3 * δ / 4, δ, by positivity, by linarith⟩
  have hχ0 {y : E} (hy : δ / 2 ≤ dist y x) : χ y = 0 := χ.zero_of_le_dist hy
  set w : E → ℝ := fun y ↦ (1 - χ y) * fundamentalSolution (y - x)
  have hw : ContDiff ℝ 2 w := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y = x
    · subst hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one] with z hz
      simp [w, hz]
    · exact (contDiffAt_const.sub χ.contDiffAt).mul (((contDiffOn_fundamentalSolution_sub
        x).contDiffAt (isOpen_ne.mem_nhds hy)).of_le (by simp))
  have hwΦ {y : E} (hy : δ / 2 < dist y x) : w =ᶠ[𝓝 y] fun z ↦ fundamentalSolution (z - x) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using hy)] with z hz
    simp [w, hχ0 (not_le.1 hz).le]
  have hθs : tsupport θ ⊆ Ω := θ.tsupport_eq.subset.trans hδΩ
  have hθO : tsupport θ ⊆ O := hθs.trans (subset_closure.trans hΩO)
  set U : E → ℝ := fun y ↦ θ y * u y
  have hU : ContDiff ℝ 2 U := contDiff_cutoff_mul_of_contDiffOn hO θ.contDiff hθO hu
  have hUs : tsupport U ⊆ tsupport θ := closure_mono fun z hz h0 ↦ hz (by simp [U, h0])
  have hUc : HasCompactSupport U := θ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hUs
  have hUu {y : E} (hy : dist y x < 3 * δ / 4) : U =ᶠ[𝓝 y] u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hy)] with z hz
    simp [U, θ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  -- Green's second identity for `(u, w)` on `Ω` and for `(U, w)` on `E`
  have hG := hC1.setIntegral_mul_laplacian_sub_eq hb hO hΩO hu hw.contDiffOn
  have hGE := integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) hw hU hUc
  have hfr {y : E} (hy : y ∈ frontier Ω) : δ / 2 < dist y x := by
    by_contra! h
    exact (hΩ.frontier_eq ▸ hy).2 (hδΩ (mem_closedBall.2 (by linarith)))
  have h1 : ∫ y, u y * ⟪gradient w y, outwardNormal Ω y⟫ ∂boundaryMeasure Ω =
      ∫ y, u y * ⟪gradient (fun z : E ↦ fundamentalSolution (z - x)) y, outwardNormal Ω y⟫
        ∂boundaryMeasure Ω :=
    integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun y hy ↦ by
      simp only [gradient, (hwΦ (hfr hy)).fderiv_eq])
  have h2 : ∫ y, w y * ⟪gradient u y, outwardNormal Ω y⟫ ∂boundaryMeasure Ω =
      ∫ y, fundamentalSolution (y - x) * ⟪gradient u y, outwardNormal Ω y⟫ ∂boundaryMeasure Ω :=
    integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun y hy ↦ by
      simp only [(hwΦ (hfr hy)).eq_of_nhds])
  have hres {f : E → ℝ} (hf : ∀ y ∉ tsupport U, f y = 0) : ∫ y in Ω, f y = ∫ y, f y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hf y fun h ↦ hy (hθs (hUs h))
  have h3 := representation_of_hasCompactSupport hn hU hUc x
  rw [(hUu (by simp; positivity)).eq_of_nhds, ← hres fun y hy ↦ by
    rw [laplacian_eq_zero_of_notMem_tsupport hy, mul_zero]] at h3
  rw [← hres (f := fun y ↦ w y * Δ U y) fun y hy ↦ by
      rw [laplacian_eq_zero_of_notMem_tsupport hy, mul_zero],
    ← hres (f := fun y ↦ Δ w y * U y) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]] at hGE
  -- integrability on `Ω`
  have hc {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
    (hf.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  obtain ⟨R, -, hR⟩ := hb.closure.subset_ball_lt 0 x
  have hΦ {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) :
      IntegrableOn (fun y ↦ fundamentalSolution (y - x) * f y) Ω :=
    (((integrableOn_fundamentalSolution_sub_ball x R).mono_set hR).mul_continuousOn
      hf hb.isCompact_closure).mono_set subset_closure
  have hΔu := (hu.continuousOn_laplacian hO).mono hΩO
  have hi1 : IntegrableOn (fun y ↦ w y * Δ U y) Ω :=
    hc (hw.continuous.mul hU.continuous_laplacian).continuousOn
  have hi2 : IntegrableOn (fun y ↦ Δ w y * U y) Ω :=
    hc (hw.continuous_laplacian.mul hU.continuous).continuousOn
  have hi3 := hΦ hU.continuous_laplacian.continuousOn
  have hkey : ∫ y in Ω, (u y * Δ w y - w y * Δ u y) =
      ∫ y in Ω, ((Δ w y * U y - w y * Δ U y) +
        (fundamentalSolution (y - x) * Δ U y - fundamentalSolution (y - x) * Δ u y)) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun y _ ↦ ?_
    rcases lt_or_ge (dist y x) (3 * δ / 4) with hy | hy
    · simp only [(hUu hy).eq_of_nhds, (laplacian_congr_nhds (hUu hy)).eq_of_nhds]
      ring
    · have hy' : δ / 2 < dist y x := by linarith
      have hyx : y ≠ x := dist_pos.1 (by linarith)
      simp only [(hwΦ hy').eq_of_nhds, (laplacian_congr_nhds (hwΦ hy')).eq_of_nhds,
        laplacian_fundamentalSolution_sub hyx]
      ring
  rw [hkey, integral_add (hi2.fun_sub hi1) (hi3.fun_sub (hΦ hΔu)), integral_sub hi2 hi1,
    integral_sub hi3 (hΦ hΔu), h1, h2] at hG
  linarith

/-- `g ⟪∇f, ν⟫` is integrable on the sphere `∂B(x₀,R)`, `ν(x) = (x − x₀)/R`, for `g` continuous on
the sphere and `f` of class `C²` near it. -/
theorem integrableOn_sphere_mul_inner_gradient {x₀ : E} {R : ℝ} (hR : 0 < R) {W : Set E}
    (hW : IsOpen W) (hS : sphere x₀ R ⊆ W) {f g : E → ℝ} (hf : ContDiffOn ℝ 2 f W)
    (hg : ContinuousOn g (sphere x₀ R)) :
    IntegrableOn (fun x ↦ g x * ⟪gradient f x, R⁻¹ • (x - x₀)⟫) (sphere x₀ R)
      μHE[finrank ℝ E - 1] :=
  integrableOn_sphere_of_continuousOn x₀ hR (hg.mul
    ((((toDual ℝ E).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hW (by norm_num))).mono hS).inner (by fun_prop)))

/-- **Green's representation formula on a ball, with an arbitrary pole** (`n ≥ 2`). For `u ∈ C²(O)`
with `O ⊇ B̄(x₀,R)` open and `x ∈ B(x₀,R)`,

  `u(x) = ∫_{∂B(x₀,R)} (Φ(y−x) ⟪∇u, ν⟫ − u ⟪∇Φ(y−x), ν⟫) dσ(y) − ∫_{B(x₀,R)} Φ(y−x) Δu(y) dy`,

`ν(y) = (y − x₀)/R` the outward unit normal. -/
theorem eq_integral_sphere_sub_integral_ball_of_mem_ball (hn : 2 ≤ finrank ℝ E) {O : Set E}
    (hO : IsOpen O) {x₀ x : E} {R : ℝ} (hO' : closedBall x₀ R ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hx : x ∈ ball x₀ R) :
    u x = (∫ y in sphere x₀ R,
        (fundamentalSolution (y - x) * ⟪gradient u y, R⁻¹ • (y - x₀)⟫ -
          u y * ⟪gradient (fun z : E ↦ fundamentalSolution (z - x)) y, R⁻¹ • (y - x₀)⟫)
        ∂μHE[finrank ℝ E - 1]) -
      ∫ y in ball x₀ R, fundamentalSolution (y - x) * Δ u y := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hsph : sphere x₀ R ⊆ O := sphere_subset_closedBall.trans hO'
  have hne : sphere x₀ R ⊆ {y | y ≠ x} := fun y hy h ↦ (mem_ball.1 hx).ne (h ▸ mem_sphere.1 hy)
  have hΦ : ContDiffOn ℝ 2 (fun y : E ↦ fundamentalSolution (y - x)) {y | y ≠ x} :=
    (contDiffOn_fundamentalSolution_sub x).of_le (by simp)
  rw [integral_sub (integrableOn_sphere_mul_inner_gradient hR hO hsph hu (hΦ.continuousOn.mono hne))
      (integrableOn_sphere_mul_inner_gradient hR isOpen_ne hne hΦ (hu.continuousOn.mono hsph)),
    eq_integral_boundaryMeasure_sub_integral_fundamentalSolution hn isOpen_ball isBounded_ball
      (hasCkBoundary_ball x₀ R 1) hO (by rwa [closure_ball x₀ hR.ne']) hu hx,
    boundaryMeasure_ball x₀ hR.ne']
  congr 2 <;> exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
    simp only [outwardNormal_ball hR hx]

/-- **Green's representation formula on a ball** (`n ≥ 2`). For `u ∈ C²(O)` with
`O ⊇ B̄(x₀,R)` open,

  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ⟪∇u, ν⟫ − u ⟪∇Φ(x−x₀), ν⟫) dσ − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`,

`ν(x) = (x − x₀)/R` the outward unit normal. -/
theorem eq_integral_sphere_sub_integral_ball_fundamentalSolution (hn : 2 ≤ finrank ℝ E) {O : Set E}
    (hO : IsOpen O) {x₀ : E}
    {R : ℝ} (hR : 0 < R) (hO' : closedBall x₀ R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    u x₀ = (∫ x in sphere x₀ R,
        (fundamentalSolution (x - x₀) * ⟪gradient u x, R⁻¹ • (x - x₀)⟫ -
          u x * ⟪gradient (fun y : E ↦ fundamentalSolution (y - x₀)) x, R⁻¹ • (x - x₀)⟫)
        ∂μHE[finrank ℝ E - 1]) -
      ∫ x in ball x₀ R, fundamentalSolution (x - x₀) * Δ u x :=
  eq_integral_sphere_sub_integral_ball_of_mem_ball hn hO hO' hu (mem_ball_self hR)

end PDEResLib.Laplace
