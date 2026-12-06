import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Potentials.FundamentalSolution
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates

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
  representation formula on a ball**): for `u ∈ C²` near `B̄(x₀,R)`,
  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ∂_ν u − u ∂_ν Φ(x−x₀)) dσ − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`;
* `PDEResLib.Laplace.representation_of_hasCompactSupport`: `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx` for
  `u ∈ C²_c(E)`;
* `PDEResLib.Laplace.eq_integral_boundaryMeasure_sub_integral_fundamentalSolution` (**Green's
  representation formula on a bounded `C¹` domain** `Ω`): for `x ∈ Ω`,
  `u(x) = ∫_{∂Ω} Φ(y−x) ∂_ν u dσ − ∫_{∂Ω} u ∂_ν Φ(y−x) dσ − ∫_Ω Φ(y−x) Δu(y) dy`.

## Implementation notes

The ball formula is proved without excising a small ball, uniformly in `n ≥ 2` (the logarithmic
case included). With `φ = Φ̃` the radial profile of `Φ`, `ψ(ρ) = ∫_{S(0,1)} u(x₀ + ρω) dσ(ω)` the
spherical mean (`ψ(0) = σₙ u(x₀)`, `ψ'(ρ) = ρ^{1−n} E(ρ)`) and `E(ρ) = ∫_{B(x₀,ρ)} Δu`, the
function `G = φ E + ψ / σₙ` satisfies `G' = φ E'` on `(0, R)` (because `φ' = −ρ^{1−n}/σₙ`) and
is continuous at `0` with `G(0) = u(x₀)` (because `|φ E| ≤ C ρ |ρ^{n−1} φ(ρ)| → 0`). Polar
coordinates turn `∫_{B_R} Φ(x − x₀) Δu` into `∫_0^R φ E'`, and the fundamental theorem of calculus
evaluates it; the boundary terms are matched through Gauss's theorem on the ball. The formula on
`C¹` domains cuts off the singularity with a bump function and compares Green's second identity
on `Ω` with the ball formula.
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
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx => by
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
  congr 1 <;> exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx => by
    rw [outwardNormal_ball hr hx]

/-! ### Two integration tools -/

/-- **Continuity of parametric sphere integrals**: if `F` is jointly continuous on
`[a,b] × S(0,1)`, then `ρ ↦ ∫_{S(0,1)} F ρ ω dσ(ω)` is continuous on `[a,b]`. -/
theorem continuousOn_integral_sphere_param {a b : ℝ} {F : ℝ → E → ℝ}
    (hF : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc a b ×ˢ sphere (0 : E) 1)) :
    ContinuousOn (fun ρ => ∫ w in sphere (0 : E) 1, F ρ w ∂μHE[finrank ℝ E - 1]) (Icc a b) := by
  haveI := isFiniteMeasure_restrict_sphere (0 : E) one_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
    hF
  refine continuousOn_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro ρ hρ
    have : ContinuousOn (F ρ) (sphere (0 : E) 1) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hρ, hw⟩
    exact this.aestronglyMeasurable isClosed_sphere.measurableSet
  · intro ρ hρ
    exact ae_restrict_of_forall_mem isClosed_sphere.measurableSet fun w hw =>
      hC (ρ, w) ⟨hρ, hw⟩
  · refine ae_restrict_of_forall_mem isClosed_sphere.measurableSet fun w hw => ?_
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn fun ρ hρ => ⟨hρ, hw⟩

/-- **Differentiating integrals over expanding balls**: for `h` continuous on `closedBall c R`
and `0 < r < R`, `d/dρ ∫_{B(c,ρ)} h |_{ρ = r} = ∫_{∂B(c,r)} h dσ`. -/
theorem hasDerivAt_integral_ball [Nontrivial E] {c : E} {R : ℝ} {h : E → ℝ}
    (hh : ContinuousOn h (closedBall c R)) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ => ∫ x in ball c ρ, h x) (∫ x in sphere c r, h x ∂μHE[finrank ℝ E - 1])
      r := by
  set g : ℝ → ℝ := fun ρ => ρ ^ (finrank ℝ E - 1) * sphericalMean h c ρ with hg_def
  have hgc : ContinuousOn g (Icc 0 R) :=
    ((continuousOn_pow _).mul (continuousOn_sphericalMean_of_continuousOn hh)).mono
      (Icc_subset_Icc (by linarith) le_rfl)
  have hg_eq : ∀ ρ : ℝ, 0 < ρ → ∫ x in sphere c ρ, h x ∂μHE[finrank ℝ E - 1] = g ρ :=
    fun ρ hρ => setIntegral_sphere_eq_sphericalMean h c hρ
  have hE : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∫ x in ball c ρ, h x = ∫ t in (0 : ℝ)..ρ, g t := by
    intro ρ hρ hρR
    rw [setIntegral_ball_eq_integral_Ioo_integral_sphere c
      (integrableOn_ball_of_continuousOn (hh.mono (closedBall_subset_closedBall hρR.le))),
      intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => hg_eq t ht.1
  have hev : (fun ρ => ∫ x in ball c ρ, h x) =ᶠ[𝓝 r] fun ρ => ∫ t in (0 : ℝ)..ρ, g t := by
    filter_upwards [Ioo_mem_nhds hr hrR] with ρ hρ
    exact hE ρ hρ.1 hρ.2
  have hint : IntervalIntegrable g volume 0 r :=
    (hgc.mono (Icc_subset_Icc le_rfl hrR.le)).intervalIntegrable_of_Icc hr.le
  have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
    (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr, hrR⟩
  have hcont : ContinuousAt g r := hgc.continuousAt (Icc_mem_nhds hr hrR)
  rw [hg_eq r hr]
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).congr_of_eventuallyEq hev

/-! ### Green's representation formula on a ball -/

/-- **Green's representation formula on a ball** (`n ≥ 2`). For `u ∈ C²(O)` with
`O ⊇ B̄(x₀,R)` open,

  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ⟪∇u, ν⟫ − u ⟪∇Φ(x−x₀), ν⟫) dσ − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`,

`ν(x) = (x − x₀)/R` the outward unit normal. -/
theorem eq_integral_sphere_sub_integral_ball_fundamentalSolution (hn : 2 ≤ finrank ℝ E) {O : Set E}
    (hO : IsOpen O) {x₀ : E}
    {R : ℝ} (hR : 0 < R) (hO' : closedBall x₀ R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    u x₀ = (∫ x in sphere x₀ R,
        (fundamentalSolution (x - x₀) * ⟪gradient u x, R⁻¹ • (x - x₀)⟫ -
          u x * ⟪gradient (fun y : E => fundamentalSolution (y - x₀)) x, R⁻¹ • (x - x₀)⟫)
        ∂μHE[finrank ℝ E - 1]) -
      ∫ x in ball x₀ R, fundamentalSolution (x - x₀) * Δ u x := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) with hσdef
  have hσ : 0 < σ := measureReal_sphere_pos 0 one_pos
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO hR.le hO'
  have hR' : 0 < R' := hR.trans hRR'
  have hlap_cont : ContinuousOn (Δ u) O := hu.continuousOn_laplacian hO
  have hlapB : ContinuousOn (Δ u) (closedBall x₀ R') := hlap_cont.mono hO''
  -- the radial functions
  set ψ : ℝ → ℝ := sphericalMean u x₀ with hψdef
  set S : ℝ → ℝ := sphericalMean (Δ u) x₀ with hSdef
  set Eb : ℝ → ℝ := fun ρ => ∫ x in ball x₀ ρ, Δ u x with hEdef
  set K : ℝ → ℝ := fun ρ => ρ ^ (finrank ℝ E - 1) * fundamentalSolutionRadial E ρ with hKdef
  set G : ℝ → ℝ := fun ρ => fundamentalSolutionRadial E ρ * Eb ρ + ψ ρ / σ with hGdef
  have hKc : ContinuousOn K (Ici 0) := continuousOn_pow_mul_fundamentalSolutionRadial hn
  have hSc : ContinuousOn S (Icc 0 R) :=
    (continuousOn_sphericalMean_of_continuousOn hlapB).mono (Icc_subset_Icc (by linarith) hRR'.le)
  -- derivatives on `(0, R')`
  have hEd : ∀ ρ, 0 < ρ → ρ < R' → HasDerivAt Eb (ρ ^ (finrank ℝ E - 1) * S ρ) ρ :=
      fun ρ hρ hρR => by
    have h := hasDerivAt_integral_ball hlapB hρ hρR
    rwa [setIntegral_sphere_eq_sphericalMean _ x₀ hρ] at h
  have hψd : ∀ ρ, 0 < ρ → ρ < R' → HasDerivAt ψ ((ρ ^ (finrank ℝ E - 1))⁻¹ * Eb ρ) ρ :=
      fun ρ hρ hρR =>
    hasDerivAt_sphericalMean_laplacian hO hO'' hu hρ hρR
  have hφd : ∀ ρ, 0 < ρ →
      HasDerivAt (fundamentalSolutionRadial E) (-(1 / (σ * ρ ^ (finrank ℝ E - 1)))) ρ := fun ρ hρ =>
    hasDerivAt_fundamentalSolutionRadial (by omega) hρ
  -- `|E(ρ)| ≤ C |B(0,1)| ρⁿ`
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn (hlapB.mono
    (closedBall_subset_closedBall hRR'.le))
  have hEbound : ∀ ρ, 0 < ρ → ρ ≤ R →
      |Eb ρ| ≤ C * (volume : Measure E).real (ball 0 1) * ρ ^ finrank ℝ E := by
    intro ρ hρ hρR
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball x₀ ρ)
      (f := Δ u) (C := C) measure_ball_lt_top
      (fun y hy => hC y (closedBall_subset_closedBall hρR (ball_subset_closedBall hy)))
    rw [Real.norm_eq_abs, measureReal_ball_eq_mul x₀ hρ] at h
    linarith
  -- `G` is continuous on `[0, R]` with `G 0 = u x₀`
  have hE0 : Eb 0 = 0 := by simp [hEdef]
  have hψ0 : ψ 0 = u x₀ * σ := sphericalMean_zero u x₀
  have hψc : ContinuousOn ψ (Icc 0 R) :=
    continuousOn_sphericalMean hO hO'' (hu.of_le (by norm_num)) le_rfl hRR'
  have hGcont : ContinuousOn G (Icc 0 R) := by
    refine ContinuousOn.add ?_ (hψc.div_const σ)
    intro ρ hρ
    rcases hρ.1.eq_or_lt with h0 | hpos
    · subst h0
      show Tendsto (fun ρ => fundamentalSolutionRadial E ρ * Eb ρ) (𝓝[Icc 0 R] 0)
        (𝓝 (fundamentalSolutionRadial E 0 * Eb 0))
      rw [hE0, mul_zero]
      set M := C * (volume : Measure E).real (ball 0 1)
      have hbnd : Tendsto (fun ρ : ℝ => M * (ρ * |K ρ|)) (𝓝[Icc 0 R] 0) (𝓝 0) := by
        have hK0 : K 0 = 0 := by
          simp only [hKdef]; rw [zero_pow (by omega), zero_mul]
        have h1 : ContinuousWithinAt (fun ρ : ℝ => M * (ρ * |K ρ|)) (Icc 0 R) 0 :=
          continuousWithinAt_const.mul (continuousWithinAt_id.mul
            ((hKc.mono Icc_subset_Ici_self) 0 ⟨le_rfl, hR.le⟩).abs)
        simpa [ContinuousWithinAt, hK0] using h1
      refine squeeze_zero_norm' ?_ hbnd
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rcases hρ.1.eq_or_lt with h0 | hpos
      · subst h0; simp [hE0]
      · rw [Real.norm_eq_abs, abs_mul]
        have hK : |K ρ| = ρ ^ (finrank ℝ E - 1) * |fundamentalSolutionRadial E ρ| := by
          rw [hKdef, abs_mul, abs_of_nonneg (pow_nonneg hpos.le _)]
        calc |fundamentalSolutionRadial E ρ| * |Eb ρ|
            ≤ |fundamentalSolutionRadial E ρ| * (M * ρ ^ finrank ℝ E) :=
              mul_le_mul_of_nonneg_left (hEbound ρ hpos hρ.2) (abs_nonneg _)
          _ = M * (ρ * |K ρ|) := by
              rw [hK, show ρ ^ finrank ℝ E = ρ * ρ ^ (finrank ℝ E - 1) by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
              ring
    · exact ((hφd ρ hpos).continuousAt.mul
        (hEd ρ hpos (hρ.2.trans_lt hRR')).continuousAt).continuousWithinAt
  -- `G' = K S` on `(0, R)`
  have hGd : ∀ ρ ∈ Ioo (0 : ℝ) R, HasDerivAt G (K ρ * S ρ) ρ := by
    intro ρ hρ
    have hρR' : ρ < R' := hρ.2.trans hRR'
    have h := ((hφd ρ hρ.1).mul (hEd ρ hρ.1 hρR')).add ((hψd ρ hρ.1 hρR').div_const σ)
    refine h.congr_deriv ?_
    have : ρ ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hρ.1.ne'
    simp only [hKdef]
    field_simp
    ring
  have hKS : ContinuousOn (fun ρ => K ρ * S ρ) (Icc 0 R) :=
    (hKc.mono Icc_subset_Ici_self).mul hSc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hGcont hGd
    (hKS.intervalIntegrable_of_Icc hR.le)
  -- the volume integral in polar coordinates
  have hI : ∫ x in ball x₀ R, fundamentalSolution (x - x₀) * Δ u x =
      ∫ ρ in (0 : ℝ)..R, K ρ * S ρ := by
    rw [setIntegral_ball_eq_integral_Ioo_integral_sphere x₀
        (integrableOn_fundamentalSolution_sub_mul x₀ R (hlapB.mono
          (closedBall_subset_closedBall hRR'.le))),
      intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet
        (fun x hx => by rw [fundamentalSolution_sub_of_mem_sphere hx]),
      integral_const_mul, setIntegral_sphere_eq_sphericalMean _ x₀ hρ.1]
    simp only [hKdef]
    ring
  -- the boundary terms
  have hsph : sphere x₀ R ⊆ O := sphere_subset_closedBall.trans hO'
  have hgrad_c : ContinuousOn (gradient u) O :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hbdry : ∫ x in sphere x₀ R,
        (fundamentalSolution (x - x₀) * ⟪gradient u x, R⁻¹ • (x - x₀)⟫ -
          u x * ⟪gradient (fun y : E => fundamentalSolution (y - x₀)) x, R⁻¹ • (x - x₀)⟫)
        ∂μHE[finrank ℝ E - 1] = fundamentalSolutionRadial E R * Eb R + ψ R / σ := by
    have h1 : ∀ x ∈ sphere x₀ R,
        fundamentalSolution (x - x₀) * ⟪gradient u x, R⁻¹ • (x - x₀)⟫ -
          u x * ⟪gradient (fun y : E => fundamentalSolution (y - x₀)) x, R⁻¹ • (x - x₀)⟫ =
        fundamentalSolutionRadial E R * ⟪gradient u x, R⁻¹ • (x - x₀)⟫ +
          (1 / (σ * R ^ (finrank ℝ E - 1))) * u x := by
      intro x hx
      rw [fundamentalSolution_sub_of_mem_sphere hx,
        inner_gradient_fundamentalSolution_sub_normal hR hx, ← hσdef]
      ring
    have hint1 : IntegrableOn (fun x => ⟪gradient u x, R⁻¹ • (x - x₀)⟫) (sphere x₀ R)
        μHE[finrank ℝ E - 1] :=
      integrableOn_sphere_of_continuousOn x₀ hR ((hgrad_c.mono hsph).inner
        (by fun_prop : Continuous fun x : E => R⁻¹ • (x - x₀)).continuousOn)
    have hint2 : IntegrableOn u (sphere x₀ R) μHE[finrank ℝ E - 1] :=
      integrableOn_sphere_of_continuousOn x₀ hR (hu.continuousOn.mono hsph)
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet h1,
      integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, ← setIntegral_laplacian_ball_eq hR hO hO' hu,
      setIntegral_sphere_eq_sphericalMean u x₀ hR]
    have : R ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hR.ne'
    field_simp
    simp only [hEdef, hψdef]
    ring
  -- assemble
  rw [hbdry, hI, hFTC]
  simp only [hGdef, hE0, hψ0, mul_zero, zero_add]
  field_simp
  ring

/-! ### Compactly supported functions -/

/-- **Representation of `C²_c` functions** (`n ≥ 2`): `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx` for
`u ∈ C²(E)` with compact support. -/
theorem representation_of_hasCompactSupport (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport u) (x₀ : E) :
    u x₀ = -∫ x, fundamentalSolution (x - x₀) * Δ u x := by
  obtain ⟨R, hR, hRsupp⟩ := hsupp.isCompact.isBounded.subset_ball_lt 0 x₀
  have hout : ∀ x, x ∉ ball x₀ R → x ∉ tsupport u := fun x hx h => hx (hRsupp h)
  rw [eq_integral_sphere_sub_integral_ball_fundamentalSolution hn isOpen_univ hR (subset_univ _)
      hu.contDiffOn (x₀ := x₀)]
  have hS : ∫ x in sphere x₀ R,
      (fundamentalSolution (x - x₀) * ⟪gradient u x, R⁻¹ • (x - x₀)⟫ -
        u x * ⟪gradient (fun y : E => fundamentalSolution (y - x₀)) x, R⁻¹ • (x - x₀)⟫)
      ∂μHE[finrank ℝ E - 1] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx' : x ∉ ball x₀ R := fun h => by
      rw [mem_ball] at h; rw [mem_sphere] at hx; linarith
    rw [gradient_eq_zero_of_notMem_tsupport (hout x hx'),
      image_eq_zero_of_notMem_tsupport (hout x hx')]
    simp
  rw [hS, zero_sub, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [laplacian_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]

/-! ### Green's representation formula on a bounded `C¹` domain -/

/-- **Green's representation formula on a bounded `C¹` domain** (`n ≥ 2`). For `Ω` bounded and
open with `C¹` boundary, outward unit normal `ν = outwardNormal Ω` and surface measure
`boundaryMeasure Ω`, `u ∈ C²(O)` with `O ⊇ Ω̄` open, and `x ∈ Ω`:

  `u(x) = ∫_{∂Ω} Φ(y−x) ⟪∇u, ν⟫ dσ − ∫_{∂Ω} u ⟪∇Φ(y−x), ν⟫ dσ − ∫_Ω Φ(y−x) Δu(y) dy`.

The proof cuts off the singularity: with a smooth bump `χ` equal to `1` near `x` and supported in
a small ball `B(x,δ/2) ⊆ Ω`, `w = (1 − χ) Φ(· − x)` is `C²` on `E`, Green's second identity on
`Ω` applies to `(u, w)`, and on `B(x,δ)` the identity for `(u, w)` is compared with the ball
representation formula for `u`. -/
theorem eq_integral_boundaryMeasure_sub_integral_fundamentalSolution (hn : 2 ≤ finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E} (hx : x ∈ Ω) :
    u x = (∫ y, fundamentalSolution (y - x) * ⟪gradient u y, outwardNormal Ω y⟫
        ∂boundaryMeasure Ω) -
      (∫ y, u y * ⟪gradient (fun z : E => fundamentalSolution (z - x)) y, outwardNormal Ω y⟫
        ∂boundaryMeasure Ω) -
      ∫ y in Ω, fundamentalSolution (y - x) * Δ u y := by
  -- a closed ball `B̄(x,δ) ⊆ Ω`
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hBΩ : closedBall x δ ⊆ Ω := (closedBall_subset_ball (by rw [hδdef]; linarith)).trans hεΩ
  have hBO : closedBall x δ ⊆ O := hBΩ.trans (subset_closure.trans hΩO)
  have hΦ2 : ContDiffOn ℝ 2 (fun y : E => fundamentalSolution (y - x)) {y | y ≠ x} :=
    (contDiffOn_fundamentalSolution_sub x).of_le (WithTop.coe_le_coe.mpr le_top)
  -- the cut-off `w = (1 − χ) Φ(· − x)`
  let χ : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set w : E → ℝ := fun y => (1 - χ y) * fundamentalSolution (y - x) with hwdef
  have hw : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = x
    · have h1 : χ =ᶠ[𝓝 y] 1 := by rw [hy]; exact χ.eventuallyEq_one
      have h0 : w =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [h1] with z hz
        simp only [hwdef, hz, Pi.one_apply, sub_self, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact (contDiffAt_const.sub χ.contDiffAt).mul (hΦ2.contDiffAt (isOpen_ne.mem_nhds hy))
  have hw_eq : ∀ y : E, δ / 2 ≤ ‖y - x‖ → w y = fundamentalSolution (y - x) := by
    intro y hy
    have : χ y = 0 := χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hy)
    simp only [hwdef, this, sub_zero, one_mul]
  -- on `U = {‖y − x‖ > δ/2}`, `w` coincides with `Φ(· − x)` near every point
  set U : Set E := {y | δ / 2 < ‖y - x‖} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hwU : ∀ y ∈ U, w =ᶠ[𝓝 y] fun z => fundamentalSolution (z - x) := fun y hy =>
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hw_eq z (le_of_lt hz)
  have hgradU : ∀ y ∈ U, gradient w y = gradient (fun z : E => fundamentalSolution (z - x)) y :=
    fun y hy => by rw [gradient, gradient, (hwU y hy).fderiv_eq]
  have hne : ∀ y ∈ U, y ≠ x := fun y hy h => by
    have : δ / 2 < ‖y - x‖ := hy
    rw [h, sub_self, norm_zero] at this
    linarith
  have hlapU : ∀ y ∈ U, Δ w y = 0 := fun y hy => by
    rw [(laplacian_congr_nhds (hwU y hy)).eq_of_nhds]
    exact laplacian_fundamentalSolution_sub (hne y hy)
  have hfrU : frontier Ω ⊆ U := by
    intro y hy
    rw [hΩ.frontier_eq] at hy
    have hyB : y ∉ closedBall x δ := fun h => hy.2 (hBΩ h)
    rw [mem_closedBall, dist_eq_norm, not_le] at hyB
    show δ / 2 < ‖y - x‖
    linarith
  have hsphU : sphere x δ ⊆ U := by
    intro y hy
    show δ / 2 < ‖y - x‖
    rw [mem_sphere_iff_norm.mp hy]
    linarith
  have hdiffU : Ω \ ball x δ ⊆ U := by
    intro y hy
    have : ¬ ‖y - x‖ < δ := fun h => hy.2 (by rw [mem_ball, dist_eq_norm]; exact h)
    show δ / 2 < ‖y - x‖
    linarith [not_lt.mp this]
  -- Green's second identity on `Ω` for `(u, w)`
  have hG := hC1.setIntegral_mul_laplacian_sub_eq hb hO hΩO hu hw.contDiffOn
  have hfr1 : ∫ y, u y * ⟪gradient w y, outwardNormal Ω y⟫ ∂boundaryMeasure Ω =
      ∫ y, u y * ⟪gradient (fun z : E => fundamentalSolution (z - x)) y, outwardNormal Ω y⟫
        ∂boundaryMeasure Ω :=
    integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun y hy => by
      dsimp only
      rw [hgradU y (hfrU hy)])
  have hfr2 : ∫ y, w y * ⟪gradient u y, outwardNormal Ω y⟫ ∂boundaryMeasure Ω =
      ∫ y, fundamentalSolution (y - x) * ⟪gradient u y, outwardNormal Ω y⟫ ∂boundaryMeasure Ω :=
    integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun y hy => by
      dsimp only
      rw [hw_eq y (le_of_lt (hfrU hy))])
  rw [hfr1, hfr2] at hG
  -- split `∫_Ω (u Δw − w Δu)` over `Ω ∖ B(x,δ)` and `B(x,δ)`
  have hlap_cont : ContinuousOn (Δ u) O := hu.continuousOn_laplacian hO
  have hint : IntegrableOn (fun y => u y * Δ w y - w y * Δ u y) Ω := by
    have hc : ContinuousOn (fun y => u y * Δ w y - w y * Δ u y) (closure Ω) :=
      ((hu.continuousOn.mul (hw.continuous_laplacian.continuousOn)).sub
        (hw.continuous.continuousOn.mul hlap_cont)).mono hΩO
    exact (hc.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hsplit := setIntegral_sdiff measurableSet_ball hint (ball_subset_closedBall.trans hBΩ)
  have hD : ∫ y in Ω \ ball x δ, (u y * Δ w y - w y * Δ u y) =
      -∫ y in Ω \ ball x δ, fundamentalSolution (y - x) * Δ u y := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (hΩ.measurableSet.diff measurableSet_ball) fun y hy => ?_
    rw [hlapU y (hdiffU hy), hw_eq y (le_of_lt (hdiffU hy))]
    ring
  -- on `B(x,δ)`: Green's identity for `(u, w)` and the ball representation for `u`
  have hGB := setIntegral_mul_laplacian_sub_ball_eq hδ hO hBO hu hw.contDiffOn
  have hS1 : ∫ y in sphere x δ, u y * ⟪gradient w y, δ⁻¹ • (y - x)⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere x δ, u y * ⟪gradient (fun z : E => fundamentalSolution (z - x)) y,
        δ⁻¹ • (y - x)⟫ ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy => by
      rw [hgradU y (hsphU hy)]
  have hS2 : ∫ y in sphere x δ, w y * ⟪gradient u y, δ⁻¹ • (y - x)⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere x δ, fundamentalSolution (y - x) * ⟪gradient u y, δ⁻¹ • (y - x)⟫
        ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy => by
      rw [hw_eq y (le_of_lt (hsphU hy))]
  rw [hS1, hS2] at hGB
  have hrep := eq_integral_sphere_sub_integral_ball_fundamentalSolution hn hO hδ hBO hu
  -- split the sphere integral of the representation formula
  have hsph : sphere x δ ⊆ O := sphere_subset_closedBall.trans hBO
  have hgrad_c : ContinuousOn (gradient u) O :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hint1 : IntegrableOn
      (fun y => fundamentalSolution (y - x) * ⟪gradient u y, δ⁻¹ • (y - x)⟫) (sphere x δ)
      μHE[finrank ℝ E - 1] := by
    refine integrableOn_sphere_of_continuousOn x hδ (ContinuousOn.mul ?_
      ((hgrad_c.mono hsph).inner
        (by fun_prop : Continuous fun y : E => δ⁻¹ • (y - x)).continuousOn))
    exact hΦ2.continuousOn.mono fun y hy => hne y (hsphU hy)
  have hint2 : IntegrableOn
      (fun y => u y * ⟪gradient (fun z : E => fundamentalSolution (z - x)) y, δ⁻¹ • (y - x)⟫)
      (sphere x δ) μHE[finrank ℝ E - 1] := by
    refine integrableOn_sphere_of_continuousOn x hδ ((hu.continuousOn.mono hsph).mul
      (ContinuousOn.inner ?_
        (by fun_prop : Continuous fun y : E => δ⁻¹ • (y - x)).continuousOn))
    have hgΦ : ContinuousOn (gradient fun z : E => fundamentalSolution (z - x)) {y | y ≠ x} :=
      (toDual ℝ E).symm.continuous.comp_continuousOn
        (hΦ2.continuousOn_fderiv_of_isOpen isOpen_ne (by norm_num))
    exact hgΦ.mono fun y hy => hne y (hsphU hy)
  rw [integral_sub hint1 hint2] at hrep
  -- split `∫_Ω Φ(y−x) Δu` as well
  have hPhi_int_B : IntegrableOn (fun y => fundamentalSolution (y - x) * Δ u y) (ball x δ) :=
    integrableOn_fundamentalSolution_sub_mul x δ (hlap_cont.mono hBO)
  have hPhi_int_D : IntegrableOn (fun y => fundamentalSolution (y - x) * Δ u y)
      (Ω \ ball x δ) := by
    refine ((hint.mono_set sdiff_subset).neg).congr_fun ?_
      (hΩ.measurableSet.diff measurableSet_ball)
    intro y hy
    simp only [Pi.neg_apply]
    rw [hlapU y (hdiffU hy), hw_eq y (le_of_lt (hdiffU hy))]
    ring
  have hPhi_int : IntegrableOn (fun y => fundamentalSolution (y - x) * Δ u y) Ω := by
    have := hPhi_int_D.union hPhi_int_B
    rwa [sdiff_union_of_subset (ball_subset_closedBall.trans hBΩ)] at this
  have hsplit2 := setIntegral_sdiff measurableSet_ball hPhi_int (ball_subset_closedBall.trans hBΩ)
  -- assemble
  rw [hD] at hsplit
  linarith [hG, hGB, hrep, hsplit, hsplit2]

end PDEResLib.Laplace
