import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates
import PDEResearchLib.Toolkit.Calculus.Differentiation.RealAnalyticDerivativeBounds

/-!
# Real analyticity of harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian. A `C²` function `u` with `Δu = 0` on an open set `O ⊆ E` is real analytic on `O`
(Evans §2.2.3c–d).

## Main results

* `PDEResLib.Laplace.iteratedFDeriv_apply_harmonic`: `x ↦ D^k u(x)[w]` is smooth and harmonic.
* `PDEResLib.Laplace.norm_iteratedFDeriv_succ_le`: one step of the iteration,
  `‖D^{k+1} u(a)‖ ≤ (n/δ) sup_{B̄(a,δ)} ‖D^k u‖`.
* `PDEResLib.Laplace.norm_iteratedFDeriv_le_pow`,
  `PDEResLib.Laplace.norm_iteratedFDeriv_le_factorial`: the **Cauchy estimates**
  `‖D^k u(a)‖ ≤ (n/δ)^k sup_{B̄(a,kδ)} |u|` and `‖D^k u(a)‖ ≤ (2en/L)^k k! sup_{B̄(a,L)} |u|`.
* `PDEResLib.Laplace.analyticAt_of_harmonic`, `PDEResLib.Laplace.analyticOnNhd_of_harmonic`:
  **harmonic functions are real analytic**.

## Implementation notes

A `C²` harmonic function is `C^∞` (`PDEResLib.Laplace.contDiffOn_of_harmonic`) and its iterated
directional derivatives are harmonic; the interior gradient estimate
(`PDEResLib.Laplace.fderiv_apply_bound_sup`) is iterated over the nested balls `B̄(a, jδ)`,
`δ = L/(2k)`, and the factorial bounds give analyticity through Taylor's theorem with remainder
(`RealAnalytic.analyticAt_of_iteratedFDeriv_le`). Mathlib proves analyticity of harmonic
functions only on `ℂ` (`HarmonicAt.analyticAt`).
-/

open MeasureTheory Set Filter Metric Module Topology InnerProductSpace
open scoped ContDiff Nat Laplacian

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Iterated directional derivatives of a harmonic function are smooth and harmonic**: for
`u ∈ C²(O)` with `Δu = 0` on the open set `O` and `w : Fin k → E`, the function
`x ↦ D^k u(x)[w₀, …, w_{k-1}]` is `C^∞` on `O` and harmonic on `O`. -/
theorem iteratedFDeriv_apply_harmonic {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) (k : ℕ) (w : Fin k → E) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k u x w) O ∧
      ∀ x ∈ O, Δ (fun x => iteratedFDeriv ℝ k u x w) x = 0 := by
  have hsm := contDiffOn_of_harmonic hO hu hharm
  induction k with
  | zero =>
    exact ⟨by simpa only [iteratedFDeriv_zero_apply] using hsm,
      by simpa only [iteratedFDeriv_zero_apply] using hharm⟩
  | succ k ih =>
    obtain ⟨hsm', hh⟩ := ih (Fin.tail w)
    have heq : ∀ x ∈ O, iteratedFDeriv ℝ (k + 1) u x w
        = fderiv ℝ (fun y => iteratedFDeriv ℝ k u y (Fin.tail w)) x (w 0) := by
      intro x hx
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) x :=
        ((hsm.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right (m := 1)
          (by exact_mod_cast le_top)).differentiableAt one_ne_zero
      rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hdiff]
    have hd : ContDiffOn ℝ ∞
        (fun x => fderiv ℝ (fun y => iteratedFDeriv ℝ k u y (Fin.tail w)) x (w 0)) O :=
      (hsm'.fderiv_of_isOpen hO (by exact_mod_cast le_top)).clm_apply contDiffOn_const
    refine ⟨hd.congr heq, fun x hx => ?_⟩
    have hev : (fun x => iteratedFDeriv ℝ (k + 1) u x w)
        =ᶠ[𝓝 x] fun x => fderiv ℝ (fun y => iteratedFDeriv ℝ k u y (Fin.tail w)) x (w 0) := by
      filter_upwards [hO.mem_nhds hx] with y hy using heq y hy
    rw [(laplacian_congr_nhds hev).eq_of_nhds]
    exact laplacian_fderiv_eq_zero hO (hsm'.of_le (WithTop.coe_le_coe.mpr le_top)) hh (w 0) x hx

/-- **One step of the Cauchy estimates**: if `u` is harmonic on `O ⊇ B̄(a, δ)` and `‖D^k u‖ ≤ N`
on `B̄(a, δ)`, then `‖D^{k+1} u(a)‖ ≤ (n/δ) N` (interior gradient estimate applied to the harmonic
functions `x ↦ D^k u(x)[w₁, …, w_k]`). -/
theorem norm_iteratedFDeriv_succ_le {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) {a : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : closedBall a δ ⊆ O) {k : ℕ} {N : ℝ}
    (hN : ∀ y ∈ closedBall a δ, ‖iteratedFDeriv ℝ k u y‖ ≤ N) :
    ‖iteratedFDeriv ℝ (k + 1) u a‖ ≤ (finrank ℝ E / δ) * N := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN a (mem_closedBall_self hδ.le))
  have haO : a ∈ O := hball (mem_closedBall_self hδ.le)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  obtain ⟨hsm, hh⟩ := iteratedFDeriv_apply_harmonic hO hu hharm k (Fin.tail w)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) a :=
    (((contDiffOn_of_harmonic hO hu hharm).contDiffAt (hO.mem_nhds haO)).iteratedFDeriv_right
      (m := 1) (by exact_mod_cast le_top)).differentiableAt one_ne_zero
  have hrepr : iteratedFDeriv ℝ (k + 1) u a w
      = fderiv ℝ (fun y => iteratedFDeriv ℝ k u y (Fin.tail w)) a (w 0) := by
    rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hdiff]
  have hM : ∀ y ∈ closedBall a δ,
      |iteratedFDeriv ℝ k u y (Fin.tail w)| ≤ N * ∏ i : Fin k, ‖Fin.tail w i‖ := by
    intro y hy
    rw [← Real.norm_eq_abs]
    exact ContinuousMultilinearMap.le_of_opNorm_le (hN y hy) _
  have hbound := fderiv_apply_bound_sup hO hδ hball
    (hsm.of_le (WithTop.coe_le_coe.mpr le_top)) hh hM (w 0)
  rw [hrepr, Real.norm_eq_abs]
  refine hbound.trans (le_of_eq ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.tail]
  ring

/-- **Iterated Cauchy estimate**: if `u` is harmonic on `O ⊇ B̄(a, kδ)` and `|u| ≤ M` on
`B̄(a, kδ)`, then `‖D^k u(a)‖ ≤ (n/δ)^k M`. -/
theorem norm_iteratedFDeriv_le_pow {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) (k : ℕ) :
    ∀ (a : E) {δ : ℝ}, 0 < δ → closedBall a (k * δ) ⊆ O →
      ∀ {M : ℝ}, (∀ y ∈ closedBall a (k * δ), |u y| ≤ M) →
        ‖iteratedFDeriv ℝ k u a‖ ≤ (finrank ℝ E / δ) ^ k * M := by
  induction k with
  | zero =>
    intro a δ _ _ M hM
    simp only [Nat.cast_zero, zero_mul, closedBall_zero] at hM
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul]
    exact hM a rfl
  | succ k ih =>
    intro a δ hδ hball M hM
    have hsub : closedBall a δ ⊆ closedBall a ((k + 1 : ℕ) * δ) :=
      closedBall_subset_closedBall (by push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    refine (norm_iteratedFDeriv_succ_le hO hu hharm hδ (hsub.trans hball) (k := k)
      (N := (finrank ℝ E / δ) ^ k * M) fun y hy => ?_).trans (le_of_eq (by ring))
    have hsub' : closedBall y (k * δ) ⊆ closedBall a ((k + 1 : ℕ) * δ) :=
      closedBall_subset_closedBall' (by push_cast; linarith [mem_closedBall.mp hy])
    exact ih y hδ (hsub'.trans hball) fun z hz => hM z (hsub' hz)

/-- **Cauchy estimates with factorials**: for `u ∈ C²(O)` harmonic on the open set `O ⊇ B̄(a, L)`
with `|u| ≤ M` on `B̄(a, L)`, `‖D^k u(a)‖ ≤ (2en/L)^k k! M` for every `k`. -/
theorem norm_iteratedFDeriv_le_factorial {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) {a : E} {L : ℝ} (hL : 0 < L)
    (hball : closedBall a L ⊆ O) {M : ℝ} (hM : ∀ y ∈ closedBall a L, |u y| ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℝ k u a‖ ≤ (2 * Real.exp 1 * finrank ℝ E / L) ^ k * k ! * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (mem_closedBall_self hL.le))
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs]
    exact hM a (mem_closedBall_self hL.le)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hδpos : 0 < L / (2 * k) := by positivity
  have hkδ : (k : ℝ) * (L / (2 * k)) = L / 2 := by field_simp
  have hsub : closedBall a (k * (L / (2 * k))) ⊆ closedBall a L :=
    closedBall_subset_closedBall (by rw [hkδ]; linarith)
  have h1 := norm_iteratedFDeriv_le_pow hO hu hharm k a hδpos (hsub.trans hball)
    fun y hy => hM y (hsub hy)
  have hkk : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k ! := by
    have := Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < k !)] at this
    rwa [← Real.exp_nat_mul, mul_one]
  have hδeq : (finrank ℝ E : ℝ) / (L / (2 * k)) = (2 * finrank ℝ E / L) * k := by field_simp
  calc ‖iteratedFDeriv ℝ k u a‖ ≤ (finrank ℝ E / (L / (2 * k))) ^ k * M := h1
    _ = (2 * finrank ℝ E / L) ^ k * (k : ℝ) ^ k * M := by rw [hδeq, mul_pow]
    _ ≤ (2 * finrank ℝ E / L) ^ k * (Real.exp 1 ^ k * k !) * M := by gcongr
    _ = (2 * Real.exp 1 * finrank ℝ E / L) ^ k * k ! * M := by
        rw [show 2 * Real.exp 1 * (finrank ℝ E : ℝ) / L = Real.exp 1 * (2 * finrank ℝ E / L) by
          ring, mul_pow]
        ring

/-- **Harmonic functions are real analytic**: a `C²` function with `Δu = 0` on the open set `O`
is real analytic at every point of `O` (factorial Cauchy estimates on `B(x₀, R/2)` with
`L = R/2`, then Taylor's theorem with remainder). -/
theorem analyticAt_of_harmonic {O : Set E} (hO : IsOpen O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) {x₀ : E} (hx₀ : x₀ ∈ O) : AnalyticAt ℝ u x₀ := by
  obtain ⟨R, hR, hball⟩ : ∃ R > 0, closedBall x₀ R ⊆ O := by
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hεO⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hu.continuousOn.mono hball)
  have hR2 : 0 < R / 2 := by positivity
  have hB : ball x₀ (R / 2) ⊆ O :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball)
  refine RealAnalytic.analyticAt_of_iteratedFDeriv_le hR2
    ((contDiffOn_of_harmonic hO hu hharm).mono hB) (C := M)
    (K := 2 * Real.exp 1 * (finrank ℝ E + 1) / (R / 2)) (by positivity) fun k x hx => ?_
  have hsub : closedBall x (R / 2) ⊆ closedBall x₀ R :=
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hx])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR.le))
  calc ‖iteratedFDeriv ℝ k u x‖
      ≤ (2 * Real.exp 1 * finrank ℝ E / (R / 2)) ^ k * k ! * M :=
        norm_iteratedFDeriv_le_factorial hO hu hharm hR2 (hsub.trans hball)
          (fun y hy => by rw [← Real.norm_eq_abs]; exact hM y (hsub hy)) k
    _ ≤ (2 * Real.exp 1 * (finrank ℝ E + 1) / (R / 2)) ^ k * k ! * M := by
        gcongr; linarith
    _ = M * (2 * Real.exp 1 * (finrank ℝ E + 1) / (R / 2)) ^ k * k ! := by ring

/-- **Harmonic functions are real analytic** on open subsets of `E`. -/
theorem analyticOnNhd_of_harmonic {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) : AnalyticOnNhd ℝ u O :=
  fun _ hx => analyticAt_of_harmonic hO hu hharm hx

end PDEResLib.Laplace
