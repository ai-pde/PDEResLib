import PDE.Basics.Laplace.MeanValuePropertyND
import PDE.Basics.Wave.WaveIVP1D
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Domain of dependence and finite propagation speed for the wave equation in every dimension

We work on the divergence-theorem model space `EN m = WithLp 2 (EM m × ℝ)` (Euclidean
`ℝ^{m+1}`, `0 < m`) of `GeneralizedDivergenceStandalone`, so that the divergence theorem on
balls (`BallND.divergence_theorem_ball_vector_field`) and the dilation formula on spheres
(`MeanValueND.integral_sphere_dil`) are available.

For `u : EN m → ℝ → ℝ` with `(x,t) ↦ u x t` of class `C²` on an open set `O` and
`u_tt = Δu` for `t > 0` (`IsLocalWaveSolution u O`), fix an apex `(x₀, t₀)` whose closed
backward light cone

  `K = {(x,t) : 0 ≤ t ≤ t₀, ‖x − x₀‖ ≤ t₀ − t}`

lies in `O`, and consider the local energy

  `e(t) = ½ ∫_{B(x₀, t₀ − t)} (u_t(x,t)² + ‖∇u(x,t)‖²) dx`.

Main results:

* `IsLocalWaveSolution.hasDerivAt_localEnergy` — for `0 < t < t₀`,
  `e'(t) = ∫_{S(x₀,t₀−t)} (u_t ∂_ν u − ½(u_t² + ‖∇u‖²)) dσ`.  The moving ball is handled by
  the dilation `x = x₀ + (t₀ − t) y` onto the fixed unit ball, differentiation under the
  integral sign, and the divergence theorem for the radial field `e·y` on the unit ball; the
  interior term `∫_B ∂_t e = 2∫_B div(u_t ∇u)` is turned into a flux by the divergence theorem
  on `B(x₀, t₀ − t)` (this is Green's identity with `u_t` and `u`).
* `IsLocalWaveSolution.deriv_localEnergy_nonpos`, `IsLocalWaveSolution.localEnergy_antitoneOn`
  — `e' ≤ 0` (Cauchy–Schwarz, `‖ν‖ = 1`) and `e` is nonincreasing on `[0, t₀)`.
* `IsLocalWaveSolution.eq_zero_on_cone` (**domain of dependence**): if `u(·,0) = 0` and
  `u_t(·,0) = 0` on `B(x₀,t₀)`, then `u = 0` on the whole closed cone `K`.
* `IsLocalWaveSolution.eq_zero_of_norm_ge` (**finite propagation speed**): if the data vanish
  for `‖x‖ ≥ R`, then `u(x,t) = 0` whenever `‖x‖ ≥ R + t`, `t ≥ 0`.
* `IsLocalWaveSolution.sub`, `eq_on_cone_of_same_data`, `eq_of_same_data` (**uniqueness**): two
  solutions with the same data on `B(x₀,t₀)` agree on `K`; two solutions with the same Cauchy
  data agree for all `t ≥ 0` (no growth conditions).
* `IsLocalWaveSolution.of_mathlibLaplacian`, `IsLocalWaveSolution.of_contDiff` — constructors
  with the wave equation written with Mathlib's `Δ`.
* `eq_zero_on_cone_1D` — the one-dimensional case (`n = 1`, not covered by the model `EN m`,
  `0 < m`), obtained from d'Alembert's formula (`IsSolutionWaveIVPHalfPlane1D.eq_dAlembert`).
-/

namespace Wave

namespace FiniteSpeedND

open GeneralizedDivergenceStandalone MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {m : ℕ}

/-- A classical (locally `C²`) solution of the wave equation `u_tt = Δu` on an open set
`O ⊆ ℝ^{m+1} × ℝ` of space-time: `(x,t) ↦ u x t` is `C²` on `O`, and the wave equation holds at
the points of `O` with `t > 0`.  Here `laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone` (equal to Mathlib's `Δ` by
`Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`). -/
structure IsLocalWaveSolution (u : EN m → ℝ → ℝ) (O : Set (EN m × ℝ)) : Prop where
  /-- the space-time domain is open -/
  isOpen : IsOpen O
  /-- joint `C²` regularity on `O` -/
  contDiff : ContDiffOn ℝ 2 (Function.uncurry u) O
  /-- the wave equation `u_tt = Δu` at the points of `O` with positive time -/
  waveEq : ∀ x t, (x, t) ∈ O → 0 < t →
    deriv (deriv (u x)) t = laplacian (fun y => u y t) x

/-- The closed backward light cone with apex `(x₀, t₀)`:
`{(x,t) : 0 ≤ t ≤ t₀, ‖x − x₀‖ ≤ t₀ − t}`. -/
def backwardCone (x₀ : EN m) (t₀ : ℝ) : Set (EN m × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ t₀ ∧ ‖p.1 - x₀‖ ≤ t₀ - p.2}

/-- The energy density `u_t² + ‖∇u‖²` as a function of `(x, t)`. -/
noncomputable def energyDensity (u : EN m → ℝ → ℝ) (p : EN m × ℝ) : ℝ :=
  (deriv (u p.1) p.2) ^ 2 + ‖gradient (fun y => u y p.2) p.1‖ ^ 2

/-- The local energy `e(t) = ½ ∫_{B(x₀, t₀ − t)} (u_t² + ‖∇u‖²) dx` in the backward cone. -/
noncomputable def localEnergy (u : EN m → ℝ → ℝ) (x₀ : EN m) (t₀ t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in Metric.ball x₀ (t₀ - t), energyDensity u (x, t)

lemma localEnergy_def (u : EN m → ℝ → ℝ) (x₀ : EN m) (t₀ t : ℝ) :
    localEnergy u x₀ t₀ t = (1 / 2) * ∫ x in Metric.ball x₀ (t₀ - t),
      ((deriv (u x) t) ^ 2 + ‖gradient (fun y => u y t) x‖ ^ 2) := rfl

/-- Points of the cone. -/
lemma mem_backwardCone {x₀ : EN m} {t₀ : ℝ} {x : EN m} {t : ℝ} :
    (x, t) ∈ backwardCone x₀ t₀ ↔ 0 ≤ t ∧ t ≤ t₀ ∧ ‖x - x₀‖ ≤ t₀ - t := Iff.rfl

/-- The dilated point `x₀ + (t₀ − s) • y`, `‖y‖ ≤ 1`, `0 ≤ s ≤ t₀`, lies in the cone. -/
lemma dil_mem_backwardCone (x₀ : EN m) {t₀ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ t₀) {y : EN m}
    (hy : ‖y‖ ≤ 1) : (x₀ + (t₀ - s) • y, s) ∈ backwardCone x₀ t₀ := by
  refine ⟨hs0, hs1, ?_⟩
  show ‖x₀ + (t₀ - s) • y - x₀‖ ≤ t₀ - s
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc (t₀ - s) * ‖y‖ ≤ (t₀ - s) * 1 := by gcongr
    _ = t₀ - s := mul_one _

/-- Points of the open ball at time `t ∈ [0, t₀]` lie in the cone. -/
lemma ball_mem_backwardCone {x₀ : EN m} {t₀ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₀) {x : EN m}
    (hx : x ∈ Metric.closedBall x₀ (t₀ - t)) : (x, t) ∈ backwardCone x₀ t₀ :=
  ⟨ht0, ht1, by rw [Metric.mem_closedBall, dist_eq_norm] at hx; exact hx⟩

namespace IsLocalWaveSolution

variable {u : EN m → ℝ → ℝ} {O : Set (EN m × ℝ)}

/-! ### Regularity toolkit -/

theorem contDiffAt_uncurry (hu : IsLocalWaveSolution u O) {p : EN m × ℝ} (hp : p ∈ O) :
    ContDiffAt ℝ 2 (Function.uncurry u) p :=
  hu.contDiff.contDiffAt (hu.isOpen.mem_nhds hp)

theorem differentiableAt_uncurry (hu : IsLocalWaveSolution u O) {p : EN m × ℝ} (hp : p ∈ O) :
    DifferentiableAt ℝ (Function.uncurry u) p :=
  (hu.contDiffAt_uncurry hp).differentiableAt (by norm_num)

/-- The time curve `s ↦ (x, s)`. -/
lemma hasDerivAt_timeCurve (x : EN m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((x : EN m), s)) ((0 : EN m), (1 : ℝ)) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id t)

/-- The space slice `y ↦ (y, t)`. -/
lemma hasFDerivAt_sliceMap (x : EN m) (t : ℝ) :
    HasFDerivAt (fun y : EN m => (y, t)) (ContinuousLinearMap.inl ℝ (EN m) ℝ) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)

/-- `{s | (x, s) ∈ O}` is a neighbourhood of `t` when `(x, t) ∈ O`. -/
lemma time_nhds (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    ∀ᶠ s in 𝓝 t, (x, s) ∈ O :=
  (hu.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds h

/-- `{y | (y, t) ∈ O}` is a neighbourhood of `x` when `(x, t) ∈ O`. -/
lemma space_nhds (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    ∀ᶠ y in 𝓝 x, (y, t) ∈ O :=
  (hu.isOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds h

/-- The time slice `{y | (y, t) ∈ O}` is open. -/
lemma isOpen_slice (hu : IsLocalWaveSolution u O) (t : ℝ) : IsOpen {y : EN m | (y, t) ∈ O} :=
  hu.isOpen.preimage (continuous_id.prodMk continuous_const)

/-- `u_t(x,t) = D u(x,t)(0,1)`. -/
theorem hasDerivAt_time (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    HasDerivAt (u x) (fderiv ℝ (Function.uncurry u) (x, t) ((0 : EN m), (1 : ℝ))) t :=
  (hu.differentiableAt_uncurry h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeCurve x t)

theorem deriv_time_eq (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    deriv (u x) t = fderiv ℝ (Function.uncurry u) (x, t) ((0 : EN m), (1 : ℝ)) :=
  (hu.hasDerivAt_time h).deriv

/-- The space slice `u(·,t)` is differentiable at `x` with derivative `D u(x,t) ∘ inl`. -/
theorem hasFDerivAt_slice (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    HasFDerivAt (fun y => u y t)
      ((fderiv ℝ (Function.uncurry u) (x, t)).comp (ContinuousLinearMap.inl ℝ (EN m) ℝ)) x := by
  have h1 : HasFDerivAt (Function.uncurry u ∘ fun y : EN m => (y, t))
      ((fderiv ℝ (Function.uncurry u) (x, t)).comp (ContinuousLinearMap.inl ℝ (EN m) ℝ)) x :=
    (hu.differentiableAt_uncurry h).hasFDerivAt.comp x (hasFDerivAt_sliceMap x t)
  exact h1

/-- `⟪∇u(x,t), v⟫ = D u(x,t)(v,0)`. -/
theorem inner_gradient_slice (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O)
    (v : EN m) :
    ⟪gradient (fun y => u y t) x, v⟫ = fderiv ℝ (Function.uncurry u) (x, t) (v, (0 : ℝ)) := by
  rw [inner_gradient_apply, (hu.hasFDerivAt_slice h).fderiv]
  rfl

/-- `D u` is `C¹` on `O`. -/
theorem contDiffOn_fderiv (hu : IsLocalWaveSolution u O) :
    ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry u)) O :=
  hu.contDiff.fderiv_of_isOpen hu.isOpen (by norm_num)

/-- `u_t` is `C¹` on `O` as a function of `(x, t)`. -/
theorem contDiffOn_ut (hu : IsLocalWaveSolution u O) :
    ContDiffOn ℝ 1 (fun p : EN m × ℝ => deriv (u p.1) p.2) O := by
  refine (hu.contDiffOn_fderiv.clm_apply
    (contDiffOn_const (c := ((0 : EN m), (1 : ℝ))))).congr fun p hp => ?_
  exact hu.deriv_time_eq hp

/-- `∇u` is `C¹` on `O` as a function of `(x, t)`. -/
theorem contDiffOn_grad (hu : IsLocalWaveSolution u O) :
    ContDiffOn ℝ 1 (fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1) O := by
  have h1 : ContDiffOn ℝ 1 (fun p : EN m × ℝ =>
      (fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inl ℝ (EN m) ℝ)) O :=
    hu.contDiffOn_fderiv.clm_comp contDiffOn_const
  have h2 := (InnerProductSpace.toDual ℝ (EN m)).symm.contDiff.comp_contDiffOn h1
  refine h2.congr fun p hp => ?_
  show gradient (fun y => u y p.2) p.1 = (InnerProductSpace.toDual ℝ (EN m)).symm
    ((fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inl ℝ (EN m) ℝ))
  rw [gradient, (hu.hasFDerivAt_slice hp).fderiv]

/-- The energy density is `C¹` on `O`. -/
theorem contDiffOn_energyDensity (hu : IsLocalWaveSolution u O) :
    ContDiffOn ℝ 1 (energyDensity u) O :=
  (hu.contDiffOn_ut.pow 2).add (hu.contDiffOn_grad.norm_sq (𝕜 := ℝ))

theorem continuousOn_energyDensity (hu : IsLocalWaveSolution u O) :
    ContinuousOn (energyDensity u) O :=
  hu.contDiffOn_energyDensity.continuousOn

theorem differentiableAt_energyDensity (hu : IsLocalWaveSolution u O) {p : EN m × ℝ}
    (hp : p ∈ O) : DifferentiableAt ℝ (energyDensity u) p :=
  (hu.contDiffOn_energyDensity.contDiffAt (hu.isOpen.mem_nhds hp)).differentiableAt one_ne_zero

theorem continuousOn_fderiv_energyDensity (hu : IsLocalWaveSolution u O) :
    ContinuousOn (fderiv ℝ (energyDensity u)) O :=
  hu.contDiffOn_energyDensity.continuousOn_fderiv_of_isOpen hu.isOpen le_rfl

theorem differentiableAt_ut (hu : IsLocalWaveSolution u O) {p : EN m × ℝ} (hp : p ∈ O) :
    DifferentiableAt ℝ (fun p : EN m × ℝ => deriv (u p.1) p.2) p :=
  (hu.contDiffOn_ut.contDiffAt (hu.isOpen.mem_nhds hp)).differentiableAt one_ne_zero

theorem differentiableAt_grad (hu : IsLocalWaveSolution u O) {p : EN m × ℝ} (hp : p ∈ O) :
    DifferentiableAt ℝ (fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1) p :=
  (hu.contDiffOn_grad.contDiffAt (hu.isOpen.mem_nhds hp)).differentiableAt one_ne_zero

/-- The slice `u_t(·, t)` is differentiable at `x`. -/
theorem differentiableAt_ut_slice (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ}
    (h : (x, t) ∈ O) : DifferentiableAt ℝ (fun y => deriv (u y) t) x := by
  have h1 : DifferentiableAt ℝ ((fun p : EN m × ℝ => deriv (u p.1) p.2) ∘ fun y : EN m => (y, t)) x :=
    (hu.differentiableAt_ut h).comp x (hasFDerivAt_sliceMap x t).differentiableAt
  exact h1

/-- The slice `∇u(·, t)` is differentiable at `x`. -/
theorem differentiableAt_grad_slice (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ}
    (h : (x, t) ∈ O) : DifferentiableAt ℝ (fun y => gradient (fun z => u z t) y) x := by
  have h1 : DifferentiableAt ℝ
      ((fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1) ∘ fun y : EN m => (y, t)) x :=
    (hu.differentiableAt_grad h).comp x (hasFDerivAt_sliceMap x t).differentiableAt
  exact h1

/-- The slice `u_t(·, t)` is `C¹` on the open slice `{y | (y,t) ∈ O}`. -/
theorem contDiffOn_ut_slice (hu : IsLocalWaveSolution u O) (t : ℝ) :
    ContDiffOn ℝ 1 (fun y => deriv (u y) t) {y : EN m | (y, t) ∈ O} :=
  hu.contDiffOn_ut.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy => hy

/-- The slice `u(·, t)` is `C²` on the open slice `{y | (y,t) ∈ O}`. -/
theorem contDiffOn_slice (hu : IsLocalWaveSolution u O) (t : ℝ) :
    ContDiffOn ℝ 2 (fun y => u y t) {y : EN m | (y, t) ∈ O} :=
  hu.contDiff.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy => hy

/-- `u_t` is differentiable in time, with derivative `u_tt`. -/
theorem hasDerivAt_ut_time (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    HasDerivAt (deriv (u x)) (deriv (deriv (u x)) t) t := by
  have h2 : HasDerivAt (fun s => deriv (u x) s)
      (fderiv ℝ (fun p : EN m × ℝ => deriv (u p.1) p.2) (x, t) ((0 : EN m), (1 : ℝ))) t :=
    (hu.differentiableAt_ut h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeCurve x t)
  rw [h2.deriv]
  exact h2

/-- **Commutation `∂_t ∇u = ∇ u_t`** (symmetry of second derivatives). -/
theorem hasDerivAt_grad_time (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ}
    (h : (x, t) ∈ O) :
    HasDerivAt (fun s => gradient (fun y => u y s) x) (gradient (fun y => deriv (u y) t) x) t := by
  set D2 := fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) with hD2
  have hsymm : ∀ v w, D2 v w = D2 w v :=
    (hu.contDiffAt_uncurry h).isSymmSndFDerivAt (by simp)
  have hD2' : HasFDerivAt (fderiv ℝ (Function.uncurry u)) D2 (x, t) :=
    ((hu.contDiffOn_fderiv.contDiffAt (hu.isOpen.mem_nhds h)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun s => gradient (fun y => u y s) x)
      (fderiv ℝ (fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1) (x, t)
        ((0 : EN m), (1 : ℝ))) t :=
    (hu.differentiableAt_grad h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeCurve x t)
  convert h2 using 1
  apply ext_inner_right ℝ
  intro v
  -- right-hand side: `⟪∂_t ∇u, v⟫ = D²u (0,1) (v,0)`
  have h3 : HasDerivAt (fun s => ⟪gradient (fun y => u y s) x, v⟫)
      ⟪fderiv ℝ (fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1) (x, t)
        ((0 : EN m), (1 : ℝ)), v⟫ t := by
    have := h2.inner ℝ (hasDerivAt_const t v)
    simpa only [inner_zero_right, zero_add] using this
  have h4 : HasDerivAt (fun s => fderiv ℝ (Function.uncurry u) (x, s) (v, (0 : ℝ)))
      (D2 ((0 : EN m), (1 : ℝ)) (v, (0 : ℝ))) t := by
    have h5 : HasDerivAt (fun s => fderiv ℝ (Function.uncurry u) (x, s))
        (D2 ((0 : EN m), (1 : ℝ))) t :=
      hD2'.comp_hasDerivAt t (hasDerivAt_timeCurve x t)
    exact (ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t h5
  have h6 : (fun s => fderiv ℝ (Function.uncurry u) (x, s) (v, (0 : ℝ)))
      =ᶠ[𝓝 t] (fun s => ⟪gradient (fun y => u y s) x, v⟫) := by
    filter_upwards [hu.time_nhds h] with s hs
    exact (hu.inner_gradient_slice hs v).symm
  have hR : ⟪fderiv ℝ (fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1) (x, t)
      ((0 : EN m), (1 : ℝ)), v⟫ = D2 ((0 : EN m), (1 : ℝ)) (v, (0 : ℝ)) :=
    (h3.congr_of_eventuallyEq h6).unique h4
  -- left-hand side: `⟪∇ u_t, v⟫ = D²u (v,0) (0,1)`
  have h7 : HasFDerivAt (fun y => fderiv ℝ (Function.uncurry u) (y, t) ((0 : EN m), (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : EN m), (1 : ℝ))).comp
        (D2.comp (ContinuousLinearMap.inl ℝ (EN m) ℝ))) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : EN m), (1 : ℝ))).hasFDerivAt.comp x
      (hD2'.comp x (hasFDerivAt_sliceMap x t))
  have h8 : (fun y => deriv (u y) t) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (Function.uncurry u) (y, t) ((0 : EN m), (1 : ℝ))) := by
    filter_upwards [hu.space_nhds h] with y hy
    exact hu.deriv_time_eq hy
  have hL : ⟪gradient (fun y => deriv (u y) t) x, v⟫ = D2 (v, (0 : ℝ)) ((0 : EN m), (1 : ℝ)) := by
    rw [inner_gradient_apply, (h7.congr_of_eventuallyEq h8).fderiv]
    rfl
  rw [hL, hR, hsymm]

/-- Time derivative of the energy density at a fixed point `x`:
`∂_t (u_t² + ‖∇u‖²) = 2 u_t u_tt + 2 ⟪∇u, ∇u_t⟫`. -/
theorem hasDerivAt_energyDensity_time (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ}
    (h : (x, t) ∈ O) :
    HasDerivAt (fun s => energyDensity u (x, s))
      (2 * deriv (u x) t * deriv (deriv (u x)) t
        + 2 * ⟪gradient (fun y => u y t) x, gradient (fun y => deriv (u y) t) x⟫) t := by
  have h1 : HasDerivAt (fun s => (deriv (u x) s) ^ 2)
      (((2 : ℕ) : ℝ) * deriv (u x) t ^ (2 - 1) * deriv (deriv (u x)) t) t :=
    (hu.hasDerivAt_ut_time h).pow 2
  have h2 : HasDerivAt (fun s => ‖gradient (fun y => u y s) x‖ ^ 2)
      (2 * ⟪gradient (fun y => u y t) x, gradient (fun y => deriv (u y) t) x⟫) t :=
    (hu.hasDerivAt_grad_time h).norm_sq
  have h3 : HasDerivAt (fun s => energyDensity u (x, s))
      (((2 : ℕ) : ℝ) * deriv (u x) t ^ (2 - 1) * deriv (deriv (u x)) t
        + 2 * ⟪gradient (fun y => u y t) x, gradient (fun y => deriv (u y) t) x⟫) t := h1.add h2
  convert h3 using 1
  push_cast
  ring

/-- **Pointwise energy identity**: at a point of `O` with `t > 0`,
`∂_t (u_t² + ‖∇u‖²) = 2 div (u_t ∇u)` (uses the wave equation `u_tt = Δu`). -/
theorem fderiv_energyDensity_time (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ}
    (h : (x, t) ∈ O) (ht : 0 < t) :
    fderiv ℝ (energyDensity u) (x, t) ((0 : EN m), (1 : ℝ))
      = 2 * div (fun y => deriv (u y) t • gradient (fun z => u z t) y) x := by
  have h1 : HasDerivAt (fun s => energyDensity u (x, s))
      (fderiv ℝ (energyDensity u) (x, t) ((0 : EN m), (1 : ℝ))) t :=
    (hu.differentiableAt_energyDensity h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeCurve x t)
  rw [h1.unique (hu.hasDerivAt_energyDensity_time h),
    div_smul_eq (hu.differentiableAt_ut_slice h) (hu.differentiableAt_grad_slice h)]
  have hlap : div (fun y => gradient (fun z => u z t) y) x = laplacian (fun z => u z t) x := rfl
  rw [hlap, ← hu.waveEq x t h ht,
    real_inner_comm (gradient (fun z => u z t) x) (gradient (fun y => deriv (u y) t) x)]
  show 2 * deriv (u x) t * deriv (deriv (u x)) t
      + 2 * ⟪gradient (fun y => u y t) x, gradient (fun y => deriv (u y) t) x⟫
    = 2 * (⟪gradient (fun y => u y t) x, gradient (fun y => deriv (u y) t) x⟫
      + deriv (u x) t * deriv (deriv (u x)) t)
  ring

/-- **Local energy conservation law**: `∂_t (u_t² + ‖∇u‖²) = 2 div (u_t ∇u)` as a time derivative
at a fixed point `x` (`(x,t) ∈ O`, `t > 0`). -/
theorem hasDerivAt_energyDensity_div (hu : IsLocalWaveSolution u O) {x : EN m} {t : ℝ}
    (h : (x, t) ∈ O) (ht : 0 < t) :
    HasDerivAt (fun s => energyDensity u (x, s))
      (2 * div (fun y => deriv (u y) t • gradient (fun z => u z t) y) x) t := by
  rw [← hu.fderiv_energyDensity_time h ht]
  exact (hu.differentiableAt_energyDensity h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeCurve x t)

/-- The divergence of `−F` is `−div F`. -/
theorem div_neg' (F : EN m → EN m) (x : EN m) :
    div (fun y => -F y) x = -div F x := by
  unfold div
  rw [fderiv_fun_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_apply, inner_neg_left]

end IsLocalWaveSolution

/-! ### The moving ball: dilation onto the unit ball -/

/-- **Change of variables** `x = x₀ + r y` on balls:
`∫_{B(x₀,r)} g = r^{m+1} ∫_{B(0,1)} g(x₀ + r y) dy`. -/
theorem integral_ball_smul (x₀ : EN m) {r : ℝ} (hr : 0 < r) (g : EN m → ℝ) :
    ∫ x in Metric.ball x₀ r, g x
      = r ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1, g (x₀ + r • y) := by
  have h1 : ∫ y in Metric.ball (0 : EN m) 1, g (x₀ + r • y)
      = (r ^ (m + 1))⁻¹ * ∫ z in Metric.ball (0 : EN m) r, g (x₀ + z) := by
    have := Measure.setIntegral_comp_smul_of_pos volume (fun z : EN m => g (x₀ + z))
      (Metric.ball (0 : EN m) 1) hr
    rw [smul_unitBall_of_pos hr, MeanValueND.finrank_EN, smul_eq_mul] at this
    exact this
  have h2 : ∫ z in Metric.ball (0 : EN m) r, g (x₀ + z) = ∫ x in Metric.ball x₀ r, g x := by
    have himg : (fun y : EN m => x₀ + y) '' Metric.ball (0 : EN m) r = Metric.ball x₀ r := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        rwa [Metric.mem_ball, dist_zero_right] at hz
      · intro hy
        refine ⟨y - x₀, ?_, add_sub_cancel x₀ y⟩
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
        exact hy
    rw [← himg]
    exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
      (measurableEmbedding_addLeft x₀) g _).symm
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- A function continuous on the closed unit ball is integrable on the open unit ball. -/
lemma integrableOn_unitBall_of_continuousOn {g : EN m → ℝ}
    (hg : ContinuousOn g (Metric.closedBall (0 : EN m) 1)) :
    IntegrableOn g (Metric.ball (0 : EN m) 1) volume :=
  (hg.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

/-- The energy on the dilated ball: `J(s) = ∫_{B(0,1)} e(x₀ + (t₀ − s) y, s) dy`, so that
`localEnergy u x₀ t₀ s = ½ (t₀ − s)^{m+1} J(s)`. -/
noncomputable def dilEnergy (u : EN m → ℝ → ℝ) (x₀ : EN m) (t₀ s : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : EN m) 1, energyDensity u (x₀ + (t₀ - s) • y, s)

theorem localEnergy_eq_dilEnergy (u : EN m → ℝ → ℝ) (x₀ : EN m) {t₀ s : ℝ} (hs : s < t₀) :
    localEnergy u x₀ t₀ s = (1 / 2) * ((t₀ - s) ^ (m + 1) * dilEnergy u x₀ t₀ s) := by
  unfold localEnergy dilEnergy
  rw [integral_ball_smul x₀ (sub_pos.mpr hs) (fun x => energyDensity u (x, s))]

/-- The dilation curve `s ↦ (x₀ + (t₀ − s) y, s)` has velocity `(−y, 1)`. -/
lemma hasDerivAt_dilCurve (x₀ : EN m) (t₀ : ℝ) (y : EN m) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (x₀ + (t₀ - s) • y, s)) ((-y, (1 : ℝ)) : EN m × ℝ) s := by
  have h1 : HasDerivAt (fun s : ℝ => x₀ + (t₀ - s) • y) ((-1 : ℝ) • y) s :=
    (((hasDerivAt_id s).const_sub t₀).smul_const y).const_add x₀
  rw [neg_one_smul] at h1
  exact h1.prodMk (hasDerivAt_id s)

lemma continuous_dilCurve (x₀ : EN m) (t₀ : ℝ) (y : EN m) :
    Continuous (fun s : ℝ => (x₀ + (t₀ - s) • y, s)) := by fun_prop

lemma continuous_dilSlice (x₀ : EN m) (r s : ℝ) :
    Continuous (fun y : EN m => (x₀ + r • y, s)) := by fun_prop

namespace IsLocalWaveSolution

variable {u : EN m → ℝ → ℝ} {O : Set (EN m × ℝ)} {x₀ : EN m} {t₀ : ℝ}

/-- Dilated points of the cone lie in `O`. -/
lemma dil_mem (hK : backwardCone x₀ t₀ ⊆ O) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ t₀) {y : EN m}
    (hy : ‖y‖ ≤ 1) : (x₀ + (t₀ - s) • y, s) ∈ O :=
  hK (dil_mem_backwardCone x₀ hs0 hs1 hy)

/-- Uniform bound of a function continuous on `O` along the dilated cone
`{(x₀ + (t₀ − s) y, s) : ‖y‖ ≤ 1, a ≤ s ≤ b}`, `0 ≤ a`, `b ≤ t₀`. -/
lemma exists_bound_dil (hK : backwardCone x₀ t₀ ⊆ O) {F : Type*} [NormedAddCommGroup F]
    {f : EN m × ℝ → F} (hf : ContinuousOn f O) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ t₀) :
    ∃ C, ∀ y : EN m, ‖y‖ ≤ 1 → ∀ s ∈ Icc a b, ‖f (x₀ + (t₀ - s) • y, s)‖ ≤ C := by
  have hS : IsCompact ((fun q : EN m × ℝ => (x₀ + (t₀ - q.2) • q.1, q.2)) ''
      (Metric.closedBall (0 : EN m) 1 ×ˢ Icc a b)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hsub : (fun q : EN m × ℝ => (x₀ + (t₀ - q.2) • q.1, q.2)) ''
      (Metric.closedBall (0 : EN m) 1 ×ˢ Icc a b) ⊆ O := by
    rintro p ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact dil_mem hK (ha.trans hq2.1) (hq2.2.trans hb) (mem_closedBall_zero_iff.mp hq1)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨C, fun y hy s hs => hC _ ⟨(y, s), ⟨mem_closedBall_zero_iff.mpr hy, hs⟩, rfl⟩⟩

/-- **Differentiation under the integral sign** for the dilated energy: for `0 < t < t₀`,
`J'(t) = ∫_{B(0,1)} De(x₀ + (t₀ − t) y, t)(−y, 1) dy`. -/
theorem hasDerivAt_dilEnergy (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) :
    HasDerivAt (dilEnergy u x₀ t₀)
      (∫ y in Metric.ball (0 : EN m) 1,
        fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((-y, (1 : ℝ)) : EN m × ℝ)) t := by
  set a := t / 2 with ha_def
  set b := (t + t₀) / 2 with hb_def
  have ha : 0 ≤ a := by rw [ha_def]; linarith
  have hb : b ≤ t₀ := by rw [hb_def]; linarith
  have hta : a < t := by rw [ha_def]; linarith
  have htb : t < b := by rw [hb_def]; linarith
  have hs : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds hta htb
  obtain ⟨C, hC⟩ := exists_bound_dil hK hu.continuousOn_fderiv_energyDensity ha hb
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC 0 (by rw [norm_zero]; exact zero_le_one) t ⟨hta.le, htb.le⟩)
  have hmemO : ∀ s ∈ Ioo a b, ∀ y ∈ Metric.ball (0 : EN m) 1, (x₀ + (t₀ - s) • y, s) ∈ O :=
    fun s hs y hy => dil_mem hK (ha.trans hs.1.le) (hs.2.le.trans hb) (mem_ball_zero_iff.mp hy).le
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun y => energyDensity u (x₀ + (t₀ - s) • y, s))
      (volume.restrict (Metric.ball (0 : EN m) 1)) := by
    filter_upwards [hs] with s hs'
    exact (hu.continuousOn_energyDensity.comp (continuous_dilSlice x₀ (t₀ - s) s).continuousOn
      (fun y hy => hmemO s hs' y hy)).aestronglyMeasurable measurableSet_ball
  have hF_int : Integrable (fun y => energyDensity u (x₀ + (t₀ - t) • y, t))
      (volume.restrict (Metric.ball (0 : EN m) 1)) := by
    refine integrableOn_unitBall_of_continuousOn ?_
    exact hu.continuousOn_energyDensity.comp (continuous_dilSlice x₀ (t₀ - t) t).continuousOn
      (fun y hy => dil_mem hK ht0.le ht1.le (mem_closedBall_zero_iff.mp hy))
  have hF'_meas : AEStronglyMeasurable
      (fun y : EN m => fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((-y, (1 : ℝ)) : EN m × ℝ))
      (volume.restrict (Metric.ball (0 : EN m) 1)) := by
    have hcont : ContinuousOn (fun y : EN m =>
        fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((-y, (1 : ℝ)) : EN m × ℝ))
        (Metric.ball (0 : EN m) 1) :=
      (hu.continuousOn_fderiv_energyDensity.comp (continuous_dilSlice x₀ (t₀ - t) t).continuousOn
        (fun y hy => hmemO t ⟨hta, htb⟩ y hy)).clm_apply
        (continuous_neg.prodMk continuous_const).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_ball
  have h_bound : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EN m) 1)), ∀ s ∈ Ioo a b,
      ‖fderiv ℝ (energyDensity u) (x₀ + (t₀ - s) • y, s) ((-y, (1 : ℝ)) : EN m × ℝ)‖ ≤ C := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy s hs' => ?_
    have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
    have hn : ‖((-y, (1 : ℝ)) : EN m × ℝ)‖ ≤ 1 := by
      rw [Prod.norm_def, norm_neg, norm_one]
      exact max_le hy1 le_rfl
    calc ‖fderiv ℝ (energyDensity u) (x₀ + (t₀ - s) • y, s) ((-y, (1 : ℝ)) : EN m × ℝ)‖
        ≤ ‖fderiv ℝ (energyDensity u) (x₀ + (t₀ - s) • y, s)‖ * ‖((-y, (1 : ℝ)) : EN m × ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := mul_le_mul (hC y hy1 s (Ioo_subset_Icc_self hs')) hn (norm_nonneg _) hC0
      _ = C := mul_one C
  have h_diff : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EN m) 1)), ∀ s ∈ Ioo a b,
      HasDerivAt (fun s => energyDensity u (x₀ + (t₀ - s) • y, s))
        (fderiv ℝ (energyDensity u) (x₀ + (t₀ - s) • y, s) ((-y, (1 : ℝ)) : EN m × ℝ)) s := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy s hs' => ?_
    have h := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (x₀ + (t₀ - s) • y, s)) s
      (hu.differentiableAt_energyDensity (hmemO s hs' y hy)).hasFDerivAt
      (hasDerivAt_dilCurve x₀ t₀ y s)
    exact h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    (integrableOn_const measure_ball_lt_top.ne) h_diff).2

/-- The dilated energy is continuous on `[0, t₀]`. -/
theorem continuousOn_dilEnergy (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O) :
    ContinuousOn (dilEnergy u x₀ t₀) (Icc 0 t₀) := by
  obtain ⟨C, hC⟩ := exists_bound_dil hK hu.continuousOn_energyDensity le_rfl le_rfl
  refine continuousOn_of_dominated (bound := fun _ => C) ?_ ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_
  · intro s hs
    exact (hu.continuousOn_energyDensity.comp (continuous_dilSlice x₀ (t₀ - s) s).continuousOn
      (fun y hy => dil_mem hK hs.1 hs.2 (mem_ball_zero_iff.mp hy).le)).aestronglyMeasurable
      measurableSet_ball
  · intro s hs
    exact ae_restrict_of_forall_mem measurableSet_ball
      fun y hy => hC y (mem_ball_zero_iff.mp hy).le s hs
  · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    exact hu.continuousOn_energyDensity.comp (continuous_dilCurve x₀ t₀ y).continuousOn
      fun s hs => dil_mem hK hs.1 hs.2 (mem_ball_zero_iff.mp hy).le

end IsLocalWaveSolution

/-! ### The energy identity on the moving ball -/

namespace IsLocalWaveSolution

variable {u : EN m → ℝ → ℝ} {O : Set (EN m × ℝ)} {x₀ : EN m} {t₀ : ℝ}

/-- The closed ball `B̄(x₀, t₀ − t)` lies in the time-`t` slice of `O`. -/
lemma closedBall_subset_slice (hK : backwardCone x₀ t₀ ⊆ O) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₀) :
    Metric.closedBall x₀ (t₀ - t) ⊆ {y : EN m | (y, t) ∈ O} :=
  fun _ hx => hK (ball_mem_backwardCone ht0 ht1 hx)

/-- **Interior term as a flux** (Green's identity with `u_t` and `u`):
`(t₀−t)^{m+1} ∫_{B(0,1)} ∂_t e(x₀ + (t₀−t) y, t) dy = 2 ∫_{S(x₀,t₀−t)} u_t ⟪∇u, ν⟫ dσ`. -/
theorem integral_fderiv_time_eq (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) {t : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) :
    (t₀ - t) ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1,
        fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((0 : EN m), (1 : ℝ))
      = 2 * ∫ x in Metric.sphere x₀ (t₀ - t),
          deriv (u x) t * ⟪gradient (fun z => u z t) x, (1 / (t₀ - t)) • (x - x₀)⟫ ∂μHE[m] := by
  have hr : 0 < t₀ - t := sub_pos.mpr ht1
  rw [show ((t₀ - t) ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1,
        fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((0 : EN m), (1 : ℝ)))
      = ∫ x in Metric.ball x₀ (t₀ - t), fderiv ℝ (energyDensity u) (x, t) ((0 : EN m), (1 : ℝ))
      from (integral_ball_smul x₀ hr
        (fun x => fderiv ℝ (energyDensity u) (x, t) ((0 : EN m), (1 : ℝ)))).symm]
  have hO' : IsOpen {y : EN m | (y, t) ∈ O} := hu.isOpen_slice t
  have hsub := closedBall_subset_slice hK ht0.le ht1.le
  have hF : ContDiffOn ℝ 1 (fun y => deriv (u y) t • gradient (fun z => u z t) y)
      {y : EN m | (y, t) ∈ O} :=
    (hu.contDiffOn_ut_slice t).smul (contDiffOn_gradient hO' (hu.contDiffOn_slice t))
  have hdiv := BallND.divergence_theorem_ball_vector_field hm x₀ hr hO' hsub hF
  have h1 : ∫ x in Metric.ball x₀ (t₀ - t), fderiv ℝ (energyDensity u) (x, t) ((0 : EN m), (1 : ℝ))
      = ∫ x in Metric.ball x₀ (t₀ - t),
          2 * div (fun y => deriv (u y) t • gradient (fun z => u z t) y) x := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    exact hu.fderiv_energyDensity_time (hsub (Metric.ball_subset_closedBall hx)) ht0
  rw [h1, integral_const_mul, hdiv]
  congr 1
  refine setIntegral_congr_fun (MeanValueND.measurableSet_sphere' x₀ _) fun x _ => ?_
  exact real_inner_smul_left _ _ _

/-- **Boundary term of the moving ball** (divergence theorem for the radial field `e·y` on the
unit ball): `(m+1)(t₀−t)^m J(t) + (t₀−t)^{m+1} ∫_{B(0,1)} D_x e(x₀ + (t₀−t) y, t)(y) dy
= ∫_{S(x₀,t₀−t)} e dσ`. -/
theorem integral_radial_eq (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) {t : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) :
    ((m : ℝ) + 1) * (t₀ - t) ^ m * dilEnergy u x₀ t₀ t
      + (t₀ - t) ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1,
          fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) (y, (0 : ℝ))
      = ∫ x in Metric.sphere x₀ (t₀ - t), energyDensity u (x, t) ∂μHE[m] := by
  set r := t₀ - t with hr_def
  have hr : 0 < r := sub_pos.mpr ht1
  have hO' : IsOpen {y : EN m | (x₀ + r • y, t) ∈ O} :=
    hu.isOpen.preimage (continuous_dilSlice x₀ r t)
  have hsub : Metric.closedBall (0 : EN m) 1 ⊆ {y : EN m | (x₀ + r • y, t) ∈ O} :=
    fun y hy => dil_mem hK ht0.le ht1.le (mem_closedBall_zero_iff.mp hy)
  have hg : ContDiffOn ℝ 1 (fun y : EN m => energyDensity u (x₀ + r • y, t))
      {y : EN m | (x₀ + r • y, t) ∈ O} :=
    hu.contDiffOn_energyDensity.comp
      (by fun_prop : ContDiff ℝ 1 (fun y : EN m => (x₀ + r • y, t))).contDiffOn fun y hy => hy
  have hF : ContDiffOn ℝ 1 (fun y : EN m => energyDensity u (x₀ + r • y, t) • y)
      {y : EN m | (x₀ + r • y, t) ∈ O} :=
    hg.smul contDiffOn_id
  have hdiv := BallND.divergence_theorem_ball_vector_field hm (0 : EN m) one_pos hO' hsub hF
  -- pointwise divergence of the radial field
  have hpt : ∀ y ∈ Metric.ball (0 : EN m) 1,
      div (fun y : EN m => energyDensity u (x₀ + r • y, t) • y) y
        = ((m : ℝ) + 1) * energyDensity u (x₀ + r • y, t)
          + r * fderiv ℝ (energyDensity u) (x₀ + r • y, t) (y, (0 : ℝ)) := by
    intro y hy
    have hyO : y ∈ {y : EN m | (x₀ + r • y, t) ∈ O} := hsub (Metric.ball_subset_closedBall hy)
    have hgd : DifferentiableAt ℝ (fun y : EN m => energyDensity u (x₀ + r • y, t)) y :=
      differentiableAt_of_contDiffOn hO' hg hyO
    have hid' : DifferentiableAt ℝ (fun y : EN m => y) y := differentiableAt_id
    rw [div_smul_eq hgd hid']
    have hid : div (fun y : EN m => y) y = (m : ℝ) + 1 := by
      have := MeanValueND.div_sub_const (0 : EN m) y
      simpa using this
    have hcurve : HasFDerivAt (fun y : EN m => (x₀ + r • y, t))
        ((r • ContinuousLinearMap.id ℝ (EN m)).prod (0 : EN m →L[ℝ] ℝ)) y :=
      (((hasFDerivAt_id y).const_smul r).const_add x₀).prodMk (hasFDerivAt_const t y)
    have hcomp : HasFDerivAt (fun y : EN m => energyDensity u (x₀ + r • y, t))
        ((fderiv ℝ (energyDensity u) (x₀ + r • y, t)).comp
          ((r • ContinuousLinearMap.id ℝ (EN m)).prod (0 : EN m →L[ℝ] ℝ))) y :=
      HasFDerivAt.comp (f := fun y : EN m => (x₀ + r • y, t)) y
        (hu.differentiableAt_energyDensity hyO).hasFDerivAt hcurve
    have hgrad : ⟪gradient (fun y : EN m => energyDensity u (x₀ + r • y, t)) y, y⟫
        = r * fderiv ℝ (energyDensity u) (x₀ + r • y, t) (y, (0 : ℝ)) := by
      rw [inner_gradient_apply, hcomp.fderiv]
      have h2 : ((r • ContinuousLinearMap.id ℝ (EN m)).prod (0 : EN m →L[ℝ] ℝ)) y
          = r • ((y, (0 : ℝ)) : EN m × ℝ) := by
        simp [Prod.smul_mk]
      rw [ContinuousLinearMap.comp_apply, h2, map_smul, smul_eq_mul]
    rw [hgrad, hid]
    ring
  -- integrability of the two pieces on the unit ball
  have hint1 : IntegrableOn (fun y : EN m => energyDensity u (x₀ + r • y, t))
      (Metric.ball (0 : EN m) 1) volume :=
    integrableOn_unitBall_of_continuousOn (hg.continuousOn.mono hsub)
  have hint2 : IntegrableOn (fun y : EN m => fderiv ℝ (energyDensity u) (x₀ + r • y, t) (y, (0 : ℝ)))
      (Metric.ball (0 : EN m) 1) volume := by
    refine integrableOn_unitBall_of_continuousOn ?_
    exact ((hu.continuousOn_fderiv_energyDensity.comp (continuous_dilSlice x₀ r t).continuousOn
      fun y hy => hsub hy).clm_apply (continuous_id.prodMk continuous_const).continuousOn)
  have hL : ((m : ℝ) + 1) * r ^ m * dilEnergy u x₀ t₀ t
      + r ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1,
          fderiv ℝ (energyDensity u) (x₀ + r • y, t) (y, (0 : ℝ))
      = r ^ m * ∫ y in Metric.ball (0 : EN m) 1,
          div (fun y : EN m => energyDensity u (x₀ + r • y, t) • y) y := by
    rw [setIntegral_congr_fun measurableSet_ball hpt, integral_add (hint1.const_mul _)
      (hint2.const_mul _), integral_const_mul, integral_const_mul]
    unfold dilEnergy
    ring
  rw [hL, hdiv, MeanValueND.integral_sphere_dil x₀ hr (fun x => energyDensity u (x, t))]
  congr 1
  refine setIntegral_congr_fun (MeanValueND.measurableSet_sphere' _ _) fun ω hω => ?_
  have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
  simp only [one_div, inv_one, one_smul, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hω1, one_pow, mul_one]

/-- The integrand `De(x₀ + r y, t)(−y, 1)` splits as `∂_t e − D_x e (y)`. -/
lemma integral_fderiv_split (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) :
    ∫ y in Metric.ball (0 : EN m) 1,
        fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((-y, (1 : ℝ)) : EN m × ℝ)
      = (∫ y in Metric.ball (0 : EN m) 1,
          fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((0 : EN m), (1 : ℝ)))
        - ∫ y in Metric.ball (0 : EN m) 1,
          fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) (y, (0 : ℝ)) := by
  have hsub : Metric.closedBall (0 : EN m) 1 ⊆ {y : EN m | (x₀ + (t₀ - t) • y, t) ∈ O} :=
    fun y hy => dil_mem hK ht0.le ht1.le (mem_closedBall_zero_iff.mp hy)
  have hcont : ContinuousOn (fun y : EN m => fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t))
      (Metric.closedBall (0 : EN m) 1) :=
    hu.continuousOn_fderiv_energyDensity.comp (continuous_dilSlice x₀ (t₀ - t) t).continuousOn
      fun y hy => hsub hy
  have hint1 : IntegrableOn (fun y : EN m =>
      fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((0 : EN m), (1 : ℝ)))
      (Metric.ball (0 : EN m) 1) volume :=
    integrableOn_unitBall_of_continuousOn (hcont.clm_apply continuousOn_const)
  have hint2 : IntegrableOn (fun y : EN m =>
      fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) (y, (0 : ℝ)))
      (Metric.ball (0 : EN m) 1) volume :=
    integrableOn_unitBall_of_continuousOn
      (hcont.clm_apply (continuous_id.prodMk continuous_const).continuousOn)
  rw [← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
  show fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((-y, (1 : ℝ)) : EN m × ℝ)
    = fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((0 : EN m), (1 : ℝ))
      - fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) (y, (0 : ℝ))
  rw [← map_sub]
  congr 1
  simp [Prod.mk_sub_mk]

/-- Continuity on the sphere of the boundary integrands. -/
lemma continuousOn_sphere_ut_grad (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₀) :
    ContinuousOn (fun x => deriv (u x) t * ⟪gradient (fun z => u z t) x, (1 / (t₀ - t)) • (x - x₀)⟫)
      (Metric.sphere x₀ (t₀ - t)) := by
  have hsub : Metric.sphere x₀ (t₀ - t) ⊆ {y : EN m | (y, t) ∈ O} :=
    Metric.sphere_subset_closedBall.trans (closedBall_subset_slice hK ht0 ht1)
  have h1 : ContinuousOn (fun x => deriv (u x) t) (Metric.sphere x₀ (t₀ - t)) :=
    (hu.contDiffOn_ut_slice t).continuousOn.mono hsub
  have h2 : ContinuousOn (fun x => gradient (fun z => u z t) x) (Metric.sphere x₀ (t₀ - t)) :=
    (contDiffOn_gradient (hu.isOpen_slice t) (hu.contDiffOn_slice t)).continuousOn.mono hsub
  have h3 : ContinuousOn (fun x : EN m => (1 / (t₀ - t)) • (x - x₀)) (Metric.sphere x₀ (t₀ - t)) :=
    Continuous.continuousOn (by fun_prop)
  have h4 : ContinuousOn (fun x => ⟪gradient (fun z => u z t) x, (1 / (t₀ - t)) • (x - x₀)⟫)
      (Metric.sphere x₀ (t₀ - t)) := ContinuousOn.inner (𝕜 := ℝ) h2 h3
  exact h1.mul h4

lemma continuousOn_sphere_energyDensity (hu : IsLocalWaveSolution u O)
    (hK : backwardCone x₀ t₀ ⊆ O) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₀) :
    ContinuousOn (fun x => energyDensity u (x, t)) (Metric.sphere x₀ (t₀ - t)) := by
  have hsub : Metric.sphere x₀ (t₀ - t) ⊆ {y : EN m | (y, t) ∈ O} :=
    Metric.sphere_subset_closedBall.trans (closedBall_subset_slice hK ht0 ht1)
  exact (hu.continuousOn_energyDensity.comp (continuous_id.prodMk continuous_const).continuousOn
    fun y hy => hsub hy)

/-- **Derivative of the local energy**: for `0 < t < t₀`,
`e'(t) = ∫_{S(x₀, t₀ − t)} (u_t ⟪∇u, ν⟫ − ½ (u_t² + ‖∇u‖²)) dσ`, `ν = (x − x₀)/(t₀ − t)`. -/
theorem hasDerivAt_localEnergy (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) {t : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) :
    HasDerivAt (localEnergy u x₀ t₀)
      (∫ x in Metric.sphere x₀ (t₀ - t),
        (deriv (u x) t * ⟪gradient (fun z => u z t) x, (1 / (t₀ - t)) • (x - x₀)⟫
          - (1 / 2) * energyDensity u (x, t)) ∂μHE[m]) t := by
  have hr : 0 < t₀ - t := sub_pos.mpr ht1
  have hJ := hu.hasDerivAt_dilEnergy hK ht0 ht1
  have hpow : HasDerivAt (fun s : ℝ => (t₀ - s) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (t₀ - t) ^ (m + 1 - 1) * (-1)) t :=
    ((hasDerivAt_id t).const_sub t₀).pow (m + 1)
  have hE : HasDerivAt (fun s => (1 / 2) * ((t₀ - s) ^ (m + 1) * dilEnergy u x₀ t₀ s))
      ((1 / 2) * ((((m + 1 : ℕ) : ℝ) * (t₀ - t) ^ (m + 1 - 1) * (-1)) * dilEnergy u x₀ t₀ t
        + (t₀ - t) ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1,
          fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((-y, (1 : ℝ)) : EN m × ℝ))) t :=
    (hpow.mul hJ).const_mul (1 / 2)
  have heq : localEnergy u x₀ t₀ =ᶠ[𝓝 t]
      fun s => (1 / 2) * ((t₀ - s) ^ (m + 1) * dilEnergy u x₀ t₀ s) := by
    filter_upwards [Iio_mem_nhds ht1] with s hs
    exact localEnergy_eq_dilEnergy u x₀ hs
  refine (hE.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [integral_fderiv_split hu hK ht0 ht1]
  have hI1 := integral_fderiv_time_eq hu hK hm ht0 ht1
  have hI2 := integral_radial_eq hu hK hm ht0 ht1
  rw [integral_sub (MeanValueND.integrableOn_sphere_of_continuousOn hm x₀ hr
      (continuousOn_sphere_ut_grad hu hK ht0.le ht1.le))
    ((MeanValueND.integrableOn_sphere_of_continuousOn hm x₀ hr
      (continuousOn_sphere_energyDensity hu hK ht0.le ht1.le)).const_mul _),
    integral_const_mul, ← hI2]
  have hI1' : (t₀ - t) ^ (m + 1) * ∫ y in Metric.ball (0 : EN m) 1,
      fderiv ℝ (energyDensity u) (x₀ + (t₀ - t) • y, t) ((0 : EN m), (1 : ℝ))
      = 2 * ∫ x in Metric.sphere x₀ (t₀ - t),
          deriv (u x) t * ⟪gradient (fun z => u z t) x, (1 / (t₀ - t)) • (x - x₀)⟫ ∂μHE[m] := hI1
  have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm1]
  push_cast
  linear_combination (1 / 2 : ℝ) * hI1'

/-- **The local energy is nonincreasing**: `e'(t) ≤ 0` for `0 < t < t₀`
(Cauchy–Schwarz: `u_t ⟪∇u, ν⟫ ≤ ½(u_t² + ‖∇u‖²)` since `‖ν‖ = 1`). -/
theorem deriv_localEnergy_nonpos (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) {t : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) :
    deriv (localEnergy u x₀ t₀) t ≤ 0 := by
  rw [(hu.hasDerivAt_localEnergy hK hm ht0 ht1).deriv]
  refine setIntegral_nonpos (MeanValueND.measurableSet_sphere' _ _) fun x hx => ?_
  have hr : 0 < t₀ - t := sub_pos.mpr ht1
  have hx' : ‖x - x₀‖ = t₀ - t := by
    rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx
  have hν : ‖(1 / (t₀ - t)) • (x - x₀)‖ = 1 := by
    rw [norm_smul, hx', Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    exact one_div_mul_cancel hr.ne'
  set P := deriv (u x) t
  set Q := gradient (fun z => u z t) x
  have hCS : |⟪Q, (1 / (t₀ - t)) • (x - x₀)⟫| ≤ ‖Q‖ := by
    have := abs_real_inner_le_norm Q ((1 / (t₀ - t)) • (x - x₀))
    rwa [hν, mul_one] at this
  have h1 : P * ⟪Q, (1 / (t₀ - t)) • (x - x₀)⟫ ≤ |P| * ‖Q‖ := by
    calc P * ⟪Q, (1 / (t₀ - t)) • (x - x₀)⟫ ≤ |P * ⟪Q, (1 / (t₀ - t)) • (x - x₀)⟫| := le_abs_self _
      _ = |P| * |⟪Q, (1 / (t₀ - t)) • (x - x₀)⟫| := abs_mul _ _
      _ ≤ |P| * ‖Q‖ := mul_le_mul_of_nonneg_left hCS (abs_nonneg _)
  have h2 : |P| * ‖Q‖ ≤ (1 / 2) * (P ^ 2 + ‖Q‖ ^ 2) := by
    nlinarith [sq_nonneg (|P| - ‖Q‖), sq_abs P]
  show P * ⟪Q, (1 / (t₀ - t)) • (x - x₀)⟫ - (1 / 2) * (P ^ 2 + ‖Q‖ ^ 2) ≤ 0
  linarith

/-- The local energy is nonnegative. -/
theorem localEnergy_nonneg (u : EN m → ℝ → ℝ) (x₀ : EN m) (t₀ t : ℝ) :
    0 ≤ localEnergy u x₀ t₀ t := by
  unfold localEnergy
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_ball fun x _ => ?_)
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The local energy is continuous on `[0, b]` for `b < t₀`. -/
theorem continuousOn_localEnergy (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    {b : ℝ} (hb : b < t₀) : ContinuousOn (localEnergy u x₀ t₀) (Icc 0 b) := by
  have h : ContinuousOn (fun s => (1 / 2) * ((t₀ - s) ^ (m + 1) * dilEnergy u x₀ t₀ s))
      (Icc 0 b) :=
    continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow _).mul
      ((hu.continuousOn_dilEnergy hK).mono (Icc_subset_Icc le_rfl hb.le)))
  exact h.congr fun s hs => localEnergy_eq_dilEnergy u x₀ (hs.2.trans_lt hb)

/-- **Monotonicity of the local energy** on `[0, b]`, `b < t₀`. -/
theorem localEnergy_antitoneOn (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) {b : ℝ} (hb : b < t₀) : AntitoneOn (localEnergy u x₀ t₀) (Icc 0 b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (hu.continuousOn_localEnergy hK hb) ?_ ?_
  · rw [interior_Icc]
    intro t ht
    exact (hu.hasDerivAt_localEnergy hK hm ht.1 (ht.2.trans hb)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact hu.deriv_localEnergy_nonpos hK hm ht.1 (ht.2.trans hb)

/-- `e(t) ≤ e(0)` for `0 ≤ t < t₀`. -/
theorem localEnergy_le_initial (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < t₀) :
    localEnergy u x₀ t₀ t ≤ localEnergy u x₀ t₀ 0 :=
  (hu.localEnergy_antitoneOn hK hm ht1) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0

end IsLocalWaveSolution

/-! ### Domain of dependence -/

namespace IsLocalWaveSolution

variable {u : EN m → ℝ → ℝ} {O : Set (EN m × ℝ)} {x₀ : EN m} {t₀ : ℝ}

/-- If the data vanish on `B(x₀, t₀)`, the initial local energy vanishes. -/
theorem localEnergy_zero_of_data (u : EN m → ℝ → ℝ) (x₀ : EN m) (t₀ : ℝ)
    (h0 : ∀ x, ‖x - x₀‖ < t₀ → u x 0 = 0) (h1 : ∀ x, ‖x - x₀‖ < t₀ → deriv (u x) 0 = 0) :
    localEnergy u x₀ t₀ 0 = 0 := by
  unfold localEnergy
  rw [sub_zero]
  have hzero : ∀ x ∈ Metric.ball x₀ t₀, energyDensity u (x, 0) = 0 := by
    intro x hx
    have hx' : ‖x - x₀‖ < t₀ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
    have hgrad : gradient (fun y => u y 0) x = 0 := by
      have heq : (fun y => u y 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact h0 y (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy)
      rw [heq.gradient_eq]
      exact gradient_fun_const x 0
    show (deriv (u x) 0) ^ 2 + ‖gradient (fun y => u y 0) x‖ ^ 2 = 0
    rw [h1 x hx', hgrad, norm_zero]
    ring
  rw [setIntegral_congr_fun measurableSet_ball hzero, integral_zero, mul_zero]

/-- **Vanishing of `u_t` in the cone**: if the data vanish on `B(x₀,t₀)`, then `u_t(x,t) = 0`
for `0 ≤ t < t₀`, `‖x − x₀‖ < t₀ − t`. -/
theorem deriv_eq_zero_of_data (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) (h0 : ∀ x, ‖x - x₀‖ < t₀ → u x 0 = 0)
    (h1 : ∀ x, ‖x - x₀‖ < t₀ → deriv (u x) 0 = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < t₀)
    {x : EN m} (hx : ‖x - x₀‖ < t₀ - t) : deriv (u x) t = 0 := by
  have hE : localEnergy u x₀ t₀ t = 0 :=
    le_antisymm ((hu.localEnergy_le_initial hK hm ht0 ht1).trans_eq
      (localEnergy_zero_of_data u x₀ t₀ h0 h1)) (localEnergy_nonneg u x₀ t₀ t)
  have hint : ∫ y in Metric.ball x₀ (t₀ - t), energyDensity u (y, t) = 0 := by
    unfold localEnergy at hE
    linarith
  have hcont : ContinuousOn (fun y => energyDensity u (y, t)) (Metric.closedBall x₀ (t₀ - t)) :=
    hu.continuousOn_energyDensity.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => closedBall_subset_slice hK ht0 ht1.le hy
  have hnonneg : 0 ≤ fun y => energyDensity u (y, t) :=
    fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hinteg : Integrable (fun y => energyDensity u (y, t))
      (volume.restrict (Metric.ball x₀ (t₀ - t))) :=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hae : (fun y => energyDensity u (y, t)) =ᵐ[volume.restrict (Metric.ball x₀ (t₀ - t))] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hinteg).mp hint
  have heq : EqOn (fun y => energyDensity u (y, t)) (0 : EN m → ℝ) (Metric.ball x₀ (t₀ - t)) :=
    Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball (hcont.mono Metric.ball_subset_closedBall)
      continuousOn_const
  have hx' : x ∈ Metric.ball x₀ (t₀ - t) := by rw [Metric.mem_ball, dist_eq_norm]; exact hx
  have h := heq hx'
  simp only [Pi.zero_apply] at h
  change (deriv (u x) t) ^ 2 + ‖gradient (fun y => u y t) x‖ ^ 2 = 0 at h
  nlinarith [sq_nonneg (deriv (u x) t), sq_nonneg ‖gradient (fun y => u y t) x‖]

/-- `u = 0` in the open cone `{0 ≤ t < t₀, ‖x − x₀‖ < t₀ − t}`. -/
theorem eq_zero_of_data_open (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) (h0 : ∀ x, ‖x - x₀‖ < t₀ → u x 0 = 0)
    (h1 : ∀ x, ‖x - x₀‖ < t₀ → deriv (u x) 0 = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < t₀)
    {x : EN m} (hx : ‖x - x₀‖ < t₀ - t) : u x t = 0 := by
  have hmem : ∀ s ∈ Icc 0 t, (x, s) ∈ O := fun s hs =>
    hK ⟨hs.1, by linarith [hs.2], by linarith [hs.2]⟩
  have hcont : ContinuousOn (u x) (Icc 0 t) := fun s hs =>
    (hu.hasDerivAt_time (hmem s hs)).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt (u x) 0 (Ici s) s := by
    intro s hs
    have hd : HasDerivAt (u x) (deriv (u x) s) s :=
      (hu.hasDerivAt_time (hmem s ⟨hs.1, hs.2.le⟩)).differentiableAt.hasDerivAt
    rw [hu.deriv_eq_zero_of_data hK hm h0 h1 hs.1 (by linarith [hs.2]) (by linarith [hs.2])] at hd
    exact hd.hasDerivWithinAt
  have := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht0, le_rfl⟩
  rw [this]
  exact h0 x (by linarith)

/-- **Domain of dependence.**  Let `u` be a `C²` solution of `u_tt = Δu` on an open set
containing the closed backward cone `K = {(x,t) : 0 ≤ t ≤ t₀, ‖x − x₀‖ ≤ t₀ − t}`, `t₀ > 0`.
If `u(·,0) = 0` and `u_t(·,0) = 0` on the open ball `B(x₀, t₀)`, then `u = 0` on `K`. -/
theorem eq_zero_on_cone (hu : IsLocalWaveSolution u O) (hK : backwardCone x₀ t₀ ⊆ O)
    (hm : 0 < m) (ht₀ : 0 < t₀) (h0 : ∀ x, ‖x - x₀‖ < t₀ → u x 0 = 0)
    (h1 : ∀ x, ‖x - x₀‖ < t₀ → deriv (u x) 0 = 0) {x : EN m} {t : ℝ}
    (hxt : (x, t) ∈ backwardCone x₀ t₀) : u x t = 0 := by
  obtain ⟨ht0, ht1, hx⟩ := hxt
  -- approach `(x,t)` along the segment `λ ↦ (x₀ + λ (x − x₀), λ t)`, `λ ↑ 1`
  let γ : ℝ → EN m × ℝ := fun l => (x₀ + l • (x - x₀), l * t)
  have hγ1 : γ 1 = (x, t) := by
    simp only [γ, one_smul, add_sub_cancel, one_mul]
  have hγc : Continuous γ := by fun_prop
  have hUc : ContinuousAt (Function.uncurry u) (x, t) :=
    hu.contDiff.continuousOn.continuousAt (hu.isOpen.mem_nhds (hK ⟨ht0, ht1, hx⟩))
  have hlim : Tendsto (fun l => Function.uncurry u (γ l)) (𝓝[<] 1) (𝓝 (u x t)) := by
    have hγc1 : ContinuousAt γ 1 := hγc.continuousAt
    have hUc' : ContinuousAt (Function.uncurry u) (γ 1) := by rw [hγ1]; exact hUc
    have : Tendsto (fun l => Function.uncurry u (γ l)) (𝓝 1) (𝓝 (Function.uncurry u (γ 1))) :=
      (hUc'.comp hγc1).tendsto
    rw [hγ1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun l => Function.uncurry u (γ l)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with l hl
    obtain ⟨hl0, hl1⟩ := hl
    show (0 : ℝ) = u (x₀ + l • (x - x₀)) (l * t)
    symm
    refine hu.eq_zero_of_data_open hK hm h0 h1 (mul_nonneg hl0 ht0) ?_ ?_
    · calc l * t ≤ l * t₀ := mul_le_mul_of_nonneg_left ht1 hl0
        _ < 1 * t₀ := by rw [one_mul]; exact mul_lt_of_lt_one_left ht₀ hl1
        _ = t₀ := one_mul _
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0]
      calc l * ‖x - x₀‖ ≤ l * (t₀ - t) := mul_le_mul_of_nonneg_left hx hl0
        _ < t₀ - l * t := by nlinarith
  exact tendsto_nhds_unique hlim hzero

/-- **Finite speed of propagation.**  If `u` is a `C²` solution of `u_tt = Δu` on an open set
containing `{t ≥ 0}` whose data vanish for `‖x‖ ≥ R`, then `u(x,t) = 0` whenever `‖x‖ ≥ R + t`,
`t ≥ 0`: the support at time `t` is contained in `B(0, R + t)`. -/
theorem eq_zero_of_norm_ge (hu : IsLocalWaveSolution u O) (hO : {p : EN m × ℝ | 0 ≤ p.2} ⊆ O)
    (hm : 0 < m) {R : ℝ} (h0 : ∀ x, R ≤ ‖x‖ → u x 0 = 0)
    (h1 : ∀ x, R ≤ ‖x‖ → deriv (u x) 0 = 0) {x : EN m} {t : ℝ} (ht : 0 ≤ t)
    (hx : R + t ≤ ‖x‖) : u x t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact h0 x (by linarith)
  · have hK : backwardCone x t ⊆ O := fun p hp => hO hp.1
    have hdata : ∀ y, ‖y - x‖ < t → R ≤ ‖y‖ := by
      intro y hy
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at hy
      linarith
    exact hu.eq_zero_on_cone hK hm htpos (fun y hy => h0 y (hdata y hy))
      (fun y hy => h1 y (hdata y hy)) ⟨ht, le_rfl, by rw [sub_self, norm_zero, sub_self]⟩

end IsLocalWaveSolution

/-! ### Linearity and uniqueness -/

namespace IsLocalWaveSolution

variable {u v : EN m → ℝ → ℝ} {O : Set (EN m × ℝ)}

/-- The gradient of a difference of time slices, near a point of `O`. -/
lemma gradient_sub_slice (hu : IsLocalWaveSolution u O) (hv : IsLocalWaveSolution v O)
    {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    gradient (fun y => u y t - v y t) x
      = gradient (fun y => u y t) x - gradient (fun y => v y t) x := by
  simp only [gradient]
  rw [fderiv_fun_sub (hu.hasFDerivAt_slice h).differentiableAt
    (hv.hasFDerivAt_slice h).differentiableAt, map_sub]

/-- The Laplacian is linear: `Δ(u − v) = Δu − Δv` on the time slices. -/
lemma laplacian_sub_slice (hu : IsLocalWaveSolution u O) (hv : IsLocalWaveSolution v O)
    {x : EN m} {t : ℝ} (h : (x, t) ∈ O) :
    laplacian (fun y => u y t - v y t) x
      = laplacian (fun y => u y t) x - laplacian (fun y => v y t) x := by
  have heq : (fun y => gradient (fun z => u z t - v z t) y) =ᶠ[𝓝 x]
      fun y => gradient (fun z => u z t) y - gradient (fun z => v z t) y := by
    filter_upwards [hu.space_nhds h] with y hy
    exact gradient_sub_slice hu hv hy
  unfold GeneralizedDivergenceStandalone.laplacian GeneralizedDivergenceStandalone.div
  rw [heq.fderiv_eq, fderiv_fun_sub (hu.differentiableAt_grad_slice h)
    (hv.differentiableAt_grad_slice h), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_apply, inner_sub_left]

/-- **Linearity**: the difference of two solutions on `O` is a solution on `O`. -/
theorem sub (hu : IsLocalWaveSolution u O) (hv : IsLocalWaveSolution v O) :
    IsLocalWaveSolution (fun x t => u x t - v x t) O where
  isOpen := hu.isOpen
  contDiff := by
    have h := hu.contDiff.sub hv.contDiff
    exact h
  waveEq := by
    intro x t h ht
    have h1 : deriv (fun s => u x s - v x s) =ᶠ[𝓝 t] fun s => deriv (u x) s - deriv (v x) s := by
      filter_upwards [hu.time_nhds h] with s hs
      exact deriv_fun_sub (hu.hasDerivAt_time hs).differentiableAt
        (hv.hasDerivAt_time hs).differentiableAt
    rw [h1.deriv_eq, deriv_fun_sub (hu.hasDerivAt_ut_time h).differentiableAt
      (hv.hasDerivAt_ut_time h).differentiableAt, hu.waveEq x t h ht, hv.waveEq x t h ht,
      laplacian_sub_slice hu hv h]

/-- **Uniqueness in the cone**: two solutions with the same data on `B(x₀, t₀)` agree on the
closed backward cone with apex `(x₀, t₀)`. -/
theorem eq_on_cone_of_same_data (hu : IsLocalWaveSolution u O) (hv : IsLocalWaveSolution v O)
    {x₀ : EN m} {t₀ : ℝ} (hK : backwardCone x₀ t₀ ⊆ O) (hm : 0 < m) (ht₀ : 0 < t₀)
    (h0 : ∀ x, ‖x - x₀‖ < t₀ → u x 0 = v x 0)
    (h1 : ∀ x, ‖x - x₀‖ < t₀ → deriv (u x) 0 = deriv (v x) 0) {x : EN m} {t : ℝ}
    (hxt : (x, t) ∈ backwardCone x₀ t₀) : u x t = v x t := by
  have hw := (hu.sub hv).eq_zero_on_cone hK hm ht₀ (fun x hx => sub_eq_zero.mpr (h0 x hx))
    (fun x hx => ?_) hxt
  · exact sub_eq_zero.mp hw
  · have hd : (x, (0 : ℝ)) ∈ O := hK ⟨le_rfl, ht₀.le, by rw [sub_zero]; exact hx.le⟩
    rw [deriv_fun_sub (hu.hasDerivAt_time hd).differentiableAt
      (hv.hasDerivAt_time hd).differentiableAt, h1 x hx, sub_self]

/-- **Uniqueness for the Cauchy problem without growth conditions**: two `C²` solutions of
`u_tt = Δu` on `{t ≥ 0}` with the same initial displacement and velocity agree for all `t ≥ 0`. -/
theorem eq_of_same_data (hu : IsLocalWaveSolution u O) (hv : IsLocalWaveSolution v O)
    (hO : {p : EN m × ℝ | 0 ≤ p.2} ⊆ O) (hm : 0 < m) (h0 : ∀ x, u x 0 = v x 0)
    (h1 : ∀ x, deriv (u x) 0 = deriv (v x) 0) {x : EN m} {t : ℝ} (ht : 0 ≤ t) : u x t = v x t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact h0 x
  · exact hu.eq_on_cone_of_same_data hv (x₀ := x) (t₀ := t) (fun p hp => hO hp.1) hm htpos
      (fun y _ => h0 y) (fun y _ => h1 y) ⟨ht, le_rfl, by rw [sub_self, norm_zero, sub_self]⟩

end IsLocalWaveSolution

/-! ### Constructors with Mathlib's Laplacian `Δ` -/

section MathlibLaplacian

open InnerProductSpace
open scoped Laplacian

/-- `IsLocalWaveSolution` from the wave equation written with Mathlib's Laplacian `Δ`. -/
theorem IsLocalWaveSolution.of_mathlibLaplacian {u : EN m → ℝ → ℝ} {O : Set (EN m × ℝ)}
    (hO : IsOpen O) (hu : ContDiffOn ℝ 2 (Function.uncurry u) O)
    (hw : ∀ x t, (x, t) ∈ O → 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x) :
    IsLocalWaveSolution u O :=
  ⟨hO, hu, fun x t h ht => (hw x t h ht).trans
    (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib (fun y => u y t) x).symm⟩

/-- A globally `C²` solution of `u_tt = Δu` on `ℝ^{m+1} × (0, ∞)` is an `IsLocalWaveSolution`
on all of space-time. -/
theorem IsLocalWaveSolution.of_contDiff {u : EN m → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x) :
    IsLocalWaveSolution u univ :=
  IsLocalWaveSolution.of_mathlibLaplacian isOpen_univ hu.contDiffOn fun x t _ ht => hw x t ht

end MathlibLaplacian

/-! ### The one-dimensional case via d'Alembert's formula -/

section OneDimensional

/-- A continuous function vanishing on the open interval `(x₀ − t₀, x₀ + t₀)`, `t₀ > 0`,
vanishes on the closed interval. -/
lemma eq_zero_of_abs_le_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {x₀ t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ y, |y - x₀| < t₀ → f y = 0) {y : ℝ} (hy : |y - x₀| ≤ t₀) : f y = 0 := by
  have hcl : Metric.closedBall x₀ t₀ ⊆ {y | f y = 0} := by
    rw [← closure_ball x₀ ht₀.ne']
    refine closure_minimal (fun z hz => h z ?_) (isClosed_eq hf continuous_const)
    rw [Metric.mem_ball, Real.dist_eq] at hz
    exact hz
  exact hcl (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hy)

/-- **Domain of dependence in one space dimension** (d'Alembert).  If `u` is jointly `C²` on
`ℝ × ℝ`, `u_tt = u_xx` for `t > 0`, and `u(·,0) = 0`, `u_t(·,0) = 0` on `(x₀ − t₀, x₀ + t₀)`,
`t₀ > 0`, then `u = 0` on the closed cone `{0 ≤ t, |x − x₀| ≤ t₀ − t}` (which forces `t ≤ t₀`). -/
theorem eq_zero_on_cone_1D {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = deriv (deriv (fun ξ => u ξ t)) x)
    {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) (h0 : ∀ x, |x - x₀| < t₀ → u x 0 = 0)
    (h1 : ∀ x, |x - x₀| < t₀ → deriv (u x) 0 = 0) {x t : ℝ} (ht0 : 0 ≤ t)
    (hx : |x - x₀| ≤ t₀ - t) : u x t = 0 := by
  have hdiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1 p.2) p :=
    fun p => (hu.differentiable (by norm_num)) p
  have hsol : IsSolutionWaveIVPHalfPlane1D 1 (fun x => u x 0) (fun x => deriv (u x) 0) u :=
    { contDiffOn := hu.contDiffOn
      waveEq := fun x t ht => by
        have := hw x t ht
        simp only [tderiv, xderiv, one_pow, one_mul]
        exact this
      initPos := fun _ => rfl
      initVel := fun x => (hasDerivAt_slice_snd (hdiff (x, 0))).differentiableAt.hasDerivAt.hasDerivWithinAt }
  -- continuity of the data
  have hφc : Continuous (fun x => u x 0) :=
    hu.continuous.comp (continuous_id.prodMk continuous_const)
  have hψc : Continuous (fun x => deriv (u x) 0) := by
    have heq : (fun x => deriv (u x) 0)
        = fun x => fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, 0) ((0 : ℝ), (1 : ℝ)) :=
      funext fun x => (hasDerivAt_slice_snd (hdiff (x, 0))).deriv
    rw [heq]
    exact ((hu.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hφ0 : ∀ y, |y - x₀| ≤ t₀ → u y 0 = 0 :=
    fun y hy => eq_zero_of_abs_le_of_continuous hφc ht₀ h0 hy
  have hψ0 : ∀ y, |y - x₀| ≤ t₀ → deriv (u y) 0 = 0 :=
    fun y hy => eq_zero_of_abs_le_of_continuous hψc ht₀ h1 hy
  rw [hsol.eq_dAlembert one_pos ht0, dAlembert]
  have ha : |x + 1 * t - x₀| ≤ t₀ := by
    rw [one_mul]
    calc |x + t - x₀| = |(x - x₀) + t| := by ring_nf
      _ ≤ |x - x₀| + |t| := abs_add_le _ _
      _ ≤ (t₀ - t) + t := by rw [abs_of_nonneg ht0]; linarith
      _ = t₀ := by ring
  have hb : |x - 1 * t - x₀| ≤ t₀ := by
    rw [one_mul]
    calc |x - t - x₀| = |(x - x₀) + (-t)| := by ring_nf
      _ ≤ |x - x₀| + |-t| := abs_add_le _ _
      _ ≤ (t₀ - t) + t := by rw [abs_neg, abs_of_nonneg ht0]; linarith
      _ = t₀ := by ring
  have hint : ∫ s in (x - 1 * t)..(x + 1 * t), deriv (u s) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    apply hψ0
    rw [one_mul] at hs
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, abs_le.mp hx]
  rw [hφ0 _ ha, hφ0 _ hb, hint]
  ring

end OneDimensional

end FiniteSpeedND

end Wave
