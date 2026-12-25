import PDE.Basics.Wave.WaveSphericalMeans3D
import PDE.Basics.Wave.WaveBVP1D

/-!
# Kirchhoff's Formula for the 3D Wave Equation

This file assembles **Kirchhoff's formula** (Choksi, Theorem 4.1) from the
Euler–Poisson–Darboux pipeline of `PDE/Basics/Wave/WaveSphericalMeans3D.lean`
and the fixed-end half-line theory of `PDE/Basics/Wave/WaveBVP1D.lean`:

For a classical solution `u` of the 3D wave equation IVP with wave speed
`c > 0`, data `φ, ψ`, every center `x₀`, and every `t > 0`,

  `u(x₀, t) = (1/(4π c² t²)) ∫_{∂B(x₀, ct)} (φ(y) + ∇φ(y)·(y − x₀) + t ψ(y)) dσ(y)`.

## Proof route

1. The scaled spherical mean `W(r,t) = r · Ū(x₀; r, t)` (`Wave.sphericalMeanW`)
   is a solution of the fixed-end half-line problem
   (`Wave.IsSolutionWaveBVP1D c Φ Ψ W` with `Φ(r) = r φ̄(r)`, `Ψ(r) = r ψ̄(r)`):
   regularity from differentiation under the compact sphere integral, the wave
   equation from `Wave.epd_W_reduction`, the boundary condition from
   `Wave.sphericalMeanW_zero`, and the data from
   `Wave.sphericalMeanW_initPos/initVel`.
2. Uniqueness for the half-line problem
   (`Wave.IsSolutionWaveBVP1D.eq_fixedEndSolution`) identifies `W` with the
   odd-reflection d'Alembert expression in the data `Φ, Ψ`.
3. In the focusing region `r < ct` the odd reflection unfolds; dividing by `r`
   and letting `r → 0⁺` (equivalently, evaluating the mean's continuity at
   `r = 0`, `Ū(x₀; 0, t) = u(x₀, t)`) recovers the classical two-step form
   `u(x₀,t) = ∂_s[s φ̄(s)]|_{s=ct} + t ψ̄(ct)`.
4. Differentiating the spherical mean in its radius converts the middle term
   into the gradient surface integral, giving Kirchhoff's formula (4.10).
-/

open Real MeasureTheory InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology

namespace Wave

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section ParametricRegularity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The affine parameter-to-point map of the spherical mean: for a fixed
direction `ω`, the map `(r, t) ↦ (x₀ + r • ω, t)` as a function of the
parameter pair. Its derivative in the parameter is the constant linear map
`sphereSlope ω`. -/
noncomputable def sphereSlope (ω : EuclideanSpace ℝ (Fin 3)) :
    (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma sphereSlope_apply (ω : EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ) :
    sphereSlope ω q = (q.1 • ω, q.2) := rfl

/-- **Differentiation under the sphere integral** (level-1 engine): for a `C¹`
integrand `Φ : E3 × ℝ → G` and fixed center `x₀`, the parametric sphere
integral `p ↦ ∫_{S²} Φ(x₀ + p.1 • ω, p.2) dσ(ω)` has Fréchet derivative
`∫_{S²} (DΦ)(x₀ + p.1 • ω, p.2) ∘ sphereSlope ω dσ(ω)` at every `p`. -/
lemma hasFDerivAt_parametric_sphere_integral {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → G}
    (hΦ : ContDiff ℝ 1 Φ) (x₀ : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ × ℝ =>
        ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Φ (x₀ + q.1 • ω, q.2) ∂surfaceArea)
      (∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (fderiv ℝ Φ (x₀ + p.1 • ω, p.2)).comp (sphereSlope ω) ∂surfaceArea)
      p := by
  -- Abbreviate the sphere
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  -- The affine map ω-slice: q ↦ (x₀ + q.1 • ω, q.2)
  have hA : ∀ ω : EuclideanSpace ℝ (Fin 3), ∀ q : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => (x₀ + q.1 • ω, q.2))
        (sphereSlope ω) q := by
    intro ω q
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 • ω)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω) q :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const ω
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => x₀ + q.1 • ω)
        ((0 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω) q :=
      (hasFDerivAt_const x₀ q).add h1
    rw [zero_add] at h2
    exact h2.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  -- Pointwise chain rule: for all ω, q
  have hPtAll : ∀ ω, ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => Φ (x₀ + q.1 • ω, q.2))
      ((fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω)) q := by
    intro ω q
    exact ((hΦ.differentiable one_ne_zero _).hasFDerivAt).comp q (hA ω q)
  -- Continuity of the integrand as a function of (ω, q) to get measurability
  have hΦ_cont : Continuous Φ := hΦ.continuous
  have hfderiv_cont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  -- Continuity of ω ↦ (fderiv Φ at base point) ∘ (sphereSlope ω)
  have hF'_ω_cont : Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
      (fderiv ℝ Φ (x₀ + p.1 • ω, p.2)).comp (sphereSlope ω) := by
    have h_fderiv_ω : Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
        fderiv ℝ Φ (x₀ + p.1 • ω, p.2) :=
      hfderiv_cont.comp ((continuous_const.add (continuous_id.const_smul p.1)).prodMk
        continuous_const)
    have h_slope : Continuous fun ω : EuclideanSpace ℝ (Fin 3) => sphereSlope ω := by
      show Continuous fun ω => ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hfst : Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω :=
        (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3))
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous
      exact (ContinuousLinearMap.prodₗ (R := ℝ) (S := ℝ)
        (M := ℝ × ℝ) (M₂ := EuclideanSpace ℝ (Fin 3)) (M₃ := ℝ)).toContinuousLinearMap.continuous.comp
        (hfst.prodMk continuous_const)
    exact (ContinuousLinearMap.compL ℝ _ _ _).continuous₂.comp₂ h_fderiv_ω h_slope
  -- Bound on the ball `Metric.closedBall p 1`
  -- ‖(fderiv Φ y).comp (sphereSlope ω)‖ ≤ ‖fderiv Φ y‖ · ‖sphereSlope ω‖
  -- For ω on the unit sphere, ‖sphereSlope ω‖ ≤ 1 (operator norm bound)
  have hslope_norm : ∀ ω ∈ S, ‖sphereSlope ω‖ ≤ 1 := by
    intro ω hω
    have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
    simp only [sphereSlope_apply, one_mul]
    rw [Prod.norm_mk, max_le_iff]
    exact ⟨(norm_smul_le q.1 ω).trans (by rw [hω1, mul_one]; exact norm_fst_le q),
           norm_snd_le q⟩
  -- Compact set for bound
  set K := (Metric.closedBall p 1 : Set (ℝ × ℝ))
  have hK_compact : IsCompact K := isCompact_closedBall p 1
  have hSK_compact : IsCompact (S ×ˢ K) := (isCompact_sphere _ _).prod hK_compact
  -- Continuous function whose sup we bound: (ω, q) ↦ fderiv Φ (x₀ + q.1 • ω, q.2)
  have hfderiv_joint : Continuous fun (wq : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ)) =>
      fderiv ℝ Φ (x₀ + wq.2.1 • wq.1, wq.2.2) :=
    hfderiv_cont.comp ((continuous_const.add (continuous_snd.fst.smul continuous_fst)).prodMk
      continuous_snd.snd)
  obtain ⟨C, hC⟩ := hSK_compact.exists_bound_of_continuousOn hfderiv_joint.continuousOn
  -- The bound: ‖F' q ω‖ ≤ C for ω ∈ S, q ∈ ball p 1
  have hbound : ∀ ω ∈ S, ∀ q ∈ Metric.ball p 1,
      ‖(fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω)‖ ≤ C := by
    intro ω hω q hq
    have hmem : (ω, q) ∈ S ×ˢ K :=
      ⟨hω, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hq).le⟩
    calc ‖(fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω)‖
        ≤ ‖fderiv ℝ Φ (x₀ + q.1 • ω, q.2)‖ * ‖sphereSlope ω‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (x₀ + q.1 • ω, q.2)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hslope_norm ω hω) (norm_nonneg _)
      _ = ‖fderiv ℝ Φ (x₀ + q.1 • ω, q.2)‖ := mul_one _
      _ ≤ C := hC ⟨ω, q⟩ hmem
  -- Slice continuity
  have hslice : ∀ q : ℝ × ℝ, Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
      Φ (x₀ + q.1 • ω, q.2) := by
    intro q
    apply hΦ_cont.comp
    exact (continuous_const.add (continuous_id.const_smul q.1)).prodMk continuous_const
  -- Apply the differentiation-under-the-integral theorem
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q ω => Φ (x₀ + q.1 • ω, q.2))
    (F' := fun q ω => (fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω))
    (bound := fun _ => C)
    (Metric.ball_mem_nhds p one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q => (hslice q).aestronglyMeasurable
  · haveI : IsFiniteMeasure (surfaceArea.restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      instSurfaceAreaSphereIsFiniteMeasure
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_bound_of_continuousOn
      (hslice p).continuousOn
    exact Integrable.of_bound (hslice p).aestronglyMeasurable.restrict C
      (by filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with x hx
          using hC x hx)
  · exact hF'_ω_cont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with ω hω
    exact hbound ω hω
  · exact MeasureTheory.integrable_const C
  · exact Eventually.of_forall fun ω q _ => hPtAll ω q

/-- Continuity of the parametric sphere integral for a continuous integrand. -/
lemma continuous_parametric_sphere_integral {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → G}
    (hΦ : Continuous Φ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun q : ℝ × ℝ =>
      ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Φ (x₀ + q.1 • ω, q.2) ∂surfaceArea) := by
  have h0 : Continuous
      (Function.uncurry fun (q : ℝ × ℝ) (ω : EuclideanSpace ℝ (Fin 3)) =>
        Φ (x₀ + q.1 • ω, q.2)) :=
    hΦ.comp ((continuous_const.add (continuous_fst.fst.smul continuous_snd)).prodMk
      continuous_fst.snd)
  have h2 := continuous_parametric_integral_of_continuous
    (μ := surfaceArea.restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) h0
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rwa [show (surfaceArea.restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).restrict
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      = surfaceArea.restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) by
    rw [Measure.restrict_restrict Metric.isClosed_sphere.measurableSet, Set.inter_self]] at h2

set_option maxHeartbeats 800000 in
/-- **Joint `C²` regularity of the parametric sphere integral**: for a jointly
`C²` function `u : E3 → ℝ → ℝ` and fixed center `x₀`, the map
`(r, t) ↦ ∫_{S²} u(x₀ + r • ω) t dσ(ω)` is `C²` on `ℝ × ℝ`. -/
theorem contDiff_two_parametric_sphere_integral {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u (x₀ + p.1 • ω) p.2 ∂surfaceArea) := by
  -- Abbreviate: Φ = uncurry u, S = unit sphere
  set Φ := Function.uncurry u with hΦ_def
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  set F : ℝ × ℝ → ℝ := fun p => ∫ ω in S, Φ (x₀ + p.1 • ω, p.2) ∂surfaceArea with hF_def
  -- Show F = target
  suffices hF : ContDiff ℝ 2 F by exact hF
  -- Hypotheses we'll use repeatedly
  have hΦ1 : ContDiff ℝ 1 Φ := hu.of_le one_le_two
  have hΦ2 : ContDiff ℝ 2 Φ := hu
  -- Level 1: F is C^1 with identified derivative
  -- The derivative of F at q is ∫ ω, (fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω) dσ
  set F' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun q => ∫ ω in S, (fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω) ∂surfaceArea
    with hF'_def
  have hF_deriv : ∀ q, HasFDerivAt F (F' q) q := fun q =>
    hasFDerivAt_parametric_sphere_integral hΦ1 x₀ q
  -- Level 2: show F is C^2 via contDiff_succ_iff_hasFDerivAt
  -- 2 = (1 : ℕ) + 1 in ℕ∞ω
  have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2eq, contDiff_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)]
  refine ⟨F', ?_, hF_deriv⟩
  -- Need: ContDiff ℝ 1 F'
  -- F'(q) = ∫ ω, (fderiv ℝ Φ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω) dσ
  -- = ∫ ω, R ω (Ψ (x₀ + q.1 • ω, q.2)) dσ
  -- where Ψ = fderiv ℝ Φ is C^1, R ω(T) = T.comp(sphereSlope ω) is a CLM

  -- Setup abbreviations
  set Ψ := fderiv ℝ Φ
  have hΨ1 : ContDiff ℝ 1 Ψ := (contDiff_succ_iff_fderiv.mp hΦ2).2.2
  have hΨ_diff : Differentiable ℝ Ψ := hΨ1.differentiable one_ne_zero
  have hΨ_cont : Continuous Ψ := hΨ1.continuous
  have hΨ_fderiv_cont : Continuous (fderiv ℝ Ψ) := hΨ1.continuous_fderiv one_ne_zero

  set R : EuclideanSpace ℝ (Fin 3) →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    fun ω => (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ) ℝ).flip
      (sphereSlope ω) with hR_def

  -- Continuity of sphereSlope in ω
  have h_slope_cont : Continuous fun ω : EuclideanSpace ℝ (Fin 3) => sphereSlope ω := by
    show Continuous fun ω => ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (ContinuousLinearMap.prodₗ (R := ℝ) (S := ℝ)
      (M := ℝ × ℝ) (M₂ := EuclideanSpace ℝ (Fin 3))
      (M₃ := ℝ)).toContinuousLinearMap.continuous.comp
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3))
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.prodMk continuous_const)

  -- Operator norm of sphereSlope ω ≤ 1 for ω on unit sphere
  have hslope_norm : ∀ ω ∈ S, ‖sphereSlope ω‖ ≤ 1 := by
    intro ω hω
    have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
    simp only [sphereSlope_apply, one_mul]
    rw [Prod.norm_mk, max_le_iff]
    exact ⟨(norm_smul_le q.1 ω).trans (by rw [hω1, mul_one]; exact norm_fst_le q),
           norm_snd_le q⟩

  -- A_ω : (ℝ × ℝ) → (E3 × ℝ) with constant derivative sphereSlope ω
  have hAω : ∀ ω : EuclideanSpace ℝ (Fin 3), ∀ q : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => ((x₀ + q.1 • ω : EuclideanSpace ℝ (Fin 3)),
        (q.2 : ℝ))) (sphereSlope ω) q := by
    intro ω q
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 • ω)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω) q :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const ω
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => x₀ + q.1 • ω)
        ((0 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω) q :=
      (hasFDerivAt_const x₀ q).add h1
    rw [zero_add] at h2
    exact h2.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

  -- Pointwise HasFDerivAt for the integrand of F'
  have hPt_F' : ∀ ω, ∀ q : ℝ × ℝ,
      HasFDerivAt (fun q => R ω (Ψ (x₀ + q.1 • ω, q.2)))
        ((R ω).comp ((fderiv ℝ Ψ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω))) q := by
    intro ω q
    exact (R ω).hasFDerivAt.comp q
      ((hΨ_diff (x₀ + q.1 • ω, q.2)).hasFDerivAt.comp q (hAω ω q))

  -- Joint continuity of second-derivative integrand in (ω, q)
  have h_deriv_joint : Continuous fun (wq : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ)) =>
      (R wq.1).comp ((fderiv ℝ Ψ (x₀ + wq.2.1 • wq.1, wq.2.2)).comp (sphereSlope wq.1)) := by
    have h_fΨ : Continuous fun (wq : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ)) =>
        fderiv ℝ Ψ (x₀ + wq.2.1 • wq.1, wq.2.2) :=
      hΨ_fderiv_cont.comp
        ((continuous_const.add (continuous_snd.fst.smul continuous_fst)).prodMk continuous_snd.snd)
    have h_sl : Continuous fun (wq : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ)) =>
        sphereSlope wq.1 := h_slope_cont.comp continuous_fst
    have h_inner := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ)
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)).continuous₂.comp₂ h_fΨ h_sl
    have hR_wq := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 3) × ℝ) ℝ).flip.continuous).comp h_sl
    exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ)
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)
      ((ℝ × ℝ) →L[ℝ] ℝ)).continuous₂.comp₂ hR_wq h_inner

  -- Slice continuity for measurability
  have hslice_F' : ∀ q' : ℝ × ℝ, Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
      R ω (Ψ (x₀ + q'.1 • ω, q'.2)) := by
    intro q'
    show Continuous fun ω => (Ψ (x₀ + q'.1 • ω, q'.2)).comp (sphereSlope ω)
    exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ)
      ℝ).continuous₂.comp₂
      (hΨ_cont.comp ((continuous_const.add (continuous_id.const_smul q'.1)).prodMk
        continuous_const))
      h_slope_cont

  haveI : IsFiniteMeasure (surfaceArea.restrict S) := instSurfaceAreaSphereIsFiniteMeasure

  -- Continuity of R
  have hR_cont : Continuous fun ω : EuclideanSpace ℝ (Fin 3) => R ω :=
    ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ) ℝ).flip.continuous).comp
      h_slope_cont

  -- Slice continuity for F'' integrand (ω-slice for fixed q')
  have hslice_F''_cont : ∀ q' : ℝ × ℝ, Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
      (R ω).comp ((fderiv ℝ Ψ (x₀ + q'.1 • ω, q'.2)).comp (sphereSlope ω)) := by
    intro q'
    have h_fΨ' : Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
        fderiv ℝ Ψ (x₀ + q'.1 • ω, q'.2) :=
      hΨ_fderiv_cont.comp ((continuous_const.add
        (continuous_id.const_smul q'.1)).prodMk continuous_const)
    exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ)
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)
      ((ℝ × ℝ) →L[ℝ] ℝ)).continuous₂.comp₂ hR_cont
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ)
        ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)).continuous₂.comp₂ h_fΨ' h_slope_cont)

  -- Slice continuity for F'' integrand (q-slice for fixed ω)
  have hslice_F''_q : ∀ ω : EuclideanSpace ℝ (Fin 3), Continuous fun q' : ℝ × ℝ =>
      (R ω).comp ((fderiv ℝ Ψ (x₀ + q'.1 • ω, q'.2)).comp (sphereSlope ω)) := by
    intro ω
    have h_fΨ_ω : Continuous fun q' : ℝ × ℝ =>
        fderiv ℝ Ψ (x₀ + q'.1 • ω, q'.2) :=
      hΨ_fderiv_cont.comp ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
        continuous_snd)
    exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ)
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)
      ((ℝ × ℝ) →L[ℝ] ℝ)).continuous₂.comp₂ continuous_const
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ)
        ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)).continuous₂.comp₂
        h_fΨ_ω continuous_const)

  -- Show ContDiff ℝ ↑1 F'. First cast ↑1 to the literal 1 in ℕ∞ω
  rw [show (↑(1 : ℕ) : WithTop ℕ∞) = 1 from Nat.cast_one, contDiff_one_iff_hasFDerivAt]
  refine ⟨fun q => ∫ ω in S,
      (R ω).comp ((fderiv ℝ Ψ (x₀ + q.1 • ω, q.2)).comp (sphereSlope ω)) ∂surfaceArea,
    ?_, ?_⟩
  -- Part 1: Continuity of the second derivative integral
  · rw [continuous_iff_continuousAt]
    intro q₀
    set U := Metric.closedBall q₀ 1
    have hSU_compact : IsCompact (S ×ˢ U) := (isCompact_sphere _ _).prod (isCompact_closedBall q₀ 1)
    -- Get bound from compactness of image under h_deriv_joint
    obtain ⟨M, hM⟩ := @IsCompact.isBounded _ ContinuousLinearMap.toPseudoMetricSpace
      _ (hSU_compact.image h_deriv_joint) |>.subset_closedBall 0
    apply continuousAt_of_dominated
    · filter_upwards with q'
      exact (hslice_F''_cont q').aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds q₀ one_pos] with q' hq'
      filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with ω hω
      have := hM (Set.mem_image_of_mem _ (show (ω, q') ∈ S ×ˢ U from ⟨hω, hq'⟩))
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    · exact MeasureTheory.integrable_const M
    · filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with ω hω
      exact (hslice_F''_q ω).continuousAt

  -- Part 2: HasFDerivAt of F' at every q
  · intro q
    have hSK_compact : IsCompact (S ×ˢ (Metric.closedBall q 1 : Set (ℝ × ℝ))) :=
      (isCompact_sphere _ _).prod (isCompact_closedBall q 1)
    -- Get bound from compactness of image
    obtain ⟨C, hC⟩ := @IsCompact.isBounded _ ContinuousLinearMap.toPseudoMetricSpace
      _ (hSK_compact.image h_deriv_joint) |>.subset_closedBall 0
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun q' ω => R ω (Ψ (x₀ + q'.1 • ω, q'.2)))
      (F' := fun q' ω => (R ω).comp ((fderiv ℝ Ψ (x₀ + q'.1 • ω, q'.2)).comp (sphereSlope ω)))
      (bound := fun _ => C)
      (Metric.ball_mem_nhds q one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun q' => (hslice_F' q').aestronglyMeasurable
    · -- Integrability at base point
      obtain ⟨C₀, hC₀⟩ := @IsCompact.isBounded _ ContinuousLinearMap.toPseudoMetricSpace
        _ ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).image (hslice_F' q))
        |>.subset_closedBall 0
      exact Integrable.of_bound (hslice_F' q).aestronglyMeasurable.restrict _
        (by filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with ω hω
            have := hC₀ (Set.mem_image_of_mem _ hω)
            rwa [Metric.mem_closedBall, dist_zero_right] at this)
    · exact (hslice_F''_cont q).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with ω hω q' hq'
      have hmem := hC (Set.mem_image_of_mem _ (show (ω, q') ∈ S ×ˢ (Metric.closedBall q 1 : Set (ℝ × ℝ))
        from ⟨hω, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hq').le⟩))
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    · exact MeasureTheory.integrable_const C
    · exact Eventually.of_forall fun ω q' _ => hPt_F' ω q'

end ParametricRegularity

section Assembly

/-- The spherical mean of the initial displacement, as a function of the
radius: `φ̄(r) = (1/4π) ∫_{S²} φ(x₀ + r ω) dσ(ω)`. -/
noncomputable def meanData (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : ℝ :=
  1 / (4 * π) * ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    φ (x₀ + r • y) ∂surfaceArea

/-- The degenerate spherical mean: at radius `0` the time-parametrized mean
is the value of `u` at the center. -/
theorem timeSphericalMean_zero_radius (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeSphericalMean u x₀ 0 t = u x₀ t := by
  simp only [timeSphericalMean, zero_smul, add_zero]
  rw [setIntegral_const, smul_eq_mul]
  simp only [Measure.real, unit_sphere_area_hausdorff]
  field_simp

/-- **The spherical mean of a radial function at the origin is the function
itself**: for radial data `y ↦ φ(‖y‖)` and center `x₀ = 0`, the integrand
`φ(‖s • ω‖) = φ(|s|)` is constant on the unit sphere, so
`meanData (φ ∘ ‖·‖) 0 s = φ(|s|)`. This is the simplification that turns
Kirchhoff's formula into the explicit radial (spherical-wave) solution. -/
theorem meanData_radial_zero (φ : ℝ → ℝ) (s : ℝ) :
    meanData (fun y : EuclideanSpace ℝ (Fin 3) => φ ‖y‖) 0 s = φ |s| := by
  unfold meanData
  have hconst : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ ‖(0 : EuclideanSpace ℝ (Fin 3)) + s • y‖ = φ |s| := fun y hy => by
    rw [zero_add, norm_smul, mem_sphere_zero_iff_norm.mp hy, mul_one,
      Real.norm_eq_abs]
  rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet hconst,
    setIntegral_const, smul_eq_mul]
  simp only [Measure.real, unit_sphere_area_hausdorff]
  field_simp

/-- **Step 1 of Kirchhoff's assembly**: the reduced unknown
`W = sphericalMeanW u x₀` of a classical 3D wave solution is a classical
solution of the fixed-end half-line problem with data
`Φ(r) = r φ̄(r)`, `Ψ(r) = r ψ̄(r)`. -/
theorem sphericalMeanW_isSolutionWaveBVP1D {c : ℝ} (hc : 0 < c)
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsSolutionWaveBVP1D c (fun r => r * meanData φ x₀ r)
      (fun r => r * meanData ψ x₀ r) (sphericalMeanW u x₀) := by
  -- Global C² regularity of the uncurried sphericalMeanW
  have hF_C2 : ContDiff ℝ 2 (Function.uncurry (sphericalMeanW u x₀)) := by
    have hI := contDiff_two_parametric_sphere_integral hu.contDiff x₀
    -- sphericalMeanW u x₀ r t = r * (1/(4π) * ∫ ω, u(x₀+r•ω) t dσ)
    -- uncurry (sphericalMeanW u x₀) p = p.1 * (1/(4π) * F p) where F is C²
    show ContDiff ℝ 2 fun p : ℝ × ℝ => sphericalMeanW u x₀ p.1 p.2
    simp only [sphericalMeanW, timeSphericalMean]
    exact contDiff_fst.mul (hI.const_smul (1 / (4 * π)))
  refine ⟨hF_C2.contDiffOn, ?_, ?_, ?_, ?_⟩
  · -- waveEq
    intro x t hx ht
    exact epd_W_reduction u c hc.ne' x₀ x t hu.contDiff hu.waveEq ht hx
  · -- boundary: W(0, t) = 0
    intro t _
    exact sphericalMeanW_zero u x₀ t
  · -- initPos: W(x, 0) = x * meanData φ x₀ x
    intro x _
    rw [sphericalMeanW_initPos hu x₀ x]
    rfl
  · -- initVel: HasDerivWithinAt (fun τ => W x τ) (x * meanData ψ x₀ x) (Ici 0) 0
    intro x _
    -- The global C² gives differentiable slices
    have hdiff : DifferentiableAt ℝ (Function.uncurry (sphericalMeanW u x₀)) (x, 0) :=
      hF_C2.differentiable (by norm_num) (x, 0)
    -- HasDerivAt of the time slice
    have hda : HasDerivAt (fun τ => sphericalMeanW u x₀ x τ)
        (fderiv ℝ (Function.uncurry (sphericalMeanW u x₀)) (x, 0) (0, 1)) 0 :=
      hasDerivAt_slice_snd hdiff
    -- The derivative value equals tderiv, which equals x * meanData ψ x₀ x
    have hval : fderiv ℝ (Function.uncurry (sphericalMeanW u x₀)) (x, 0) (0, 1)
        = x * meanData ψ x₀ x := by
      have heq : deriv (fun τ => sphericalMeanW u x₀ x τ) 0 = x * meanData ψ x₀ x := by
        have := sphericalMeanW_initVel hu x₀ x
        simp only [tderiv] at this
        rw [this]; rfl
      rw [← hda.deriv]; exact heq
    rw [hval] at hda
    exact hda.hasDerivWithinAt

/-- **Step 3 of Kirchhoff's assembly (recovery at the center)**: the radial
derivative of the reduced unknown at `r = 0` recovers the solution value,
`∂_r W(0, t) = u(x₀, t)`. -/
theorem hasDerivAt_sphericalMeanW_zero {c : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun r => sphericalMeanW u x₀ r t) (u x₀ t) 0 := by
  -- sphericalMeanW u x₀ r t = r * timeSphericalMean u x₀ r t
  -- Product rule at r = 0: d/dr[r * g(r)] = 1·g(0) + 0·g'(0) = g(0) = u x₀ t
  -- Global C² of the uncurried sphericalMeanW
  have hF_C2 : ContDiff ℝ 2 (Function.uncurry (sphericalMeanW u x₀)) := by
    have hI := contDiff_two_parametric_sphere_integral hu.contDiff x₀
    show ContDiff ℝ 2 fun p : ℝ × ℝ => sphericalMeanW u x₀ p.1 p.2
    simp only [sphericalMeanW, timeSphericalMean]
    exact contDiff_fst.mul (hI.const_smul (1 / (4 * π)))
  -- The r-slice r ↦ sphericalMeanW u x₀ r t is differentiable everywhere
  have hdiff_r : DifferentiableAt ℝ (fun r => sphericalMeanW u x₀ r t) 0 := by
    have hd : DifferentiableAt ℝ (Function.uncurry (sphericalMeanW u x₀)) (0, t) :=
      hF_C2.differentiable (by norm_num) (0, t)
    exact (hasDerivAt_slice_fst hd).differentiableAt
  -- Express as product: HasDerivAt (r ↦ r * g r) at 0
  -- where g r = timeSphericalMean u x₀ r t
  -- From the product rule: derivative = 1 * g(0) + 0 * g'(0) = g(0)
  have hg_diff : DifferentiableAt ℝ (fun r => timeSphericalMean u x₀ r t) 0 := by
    -- timeSphericalMean u x₀ r t = (1/(4π)) * F(r,t) where F(p) = ∫ ω, u(x₀+p.1•ω) p.2 dσ is C²
    have hI := contDiff_two_parametric_sphere_integral hu.contDiff x₀
    -- F ∘ (r ↦ (r,t)) is differentiable as composition of C² and smooth
    have hslice : ContDiff ℝ 2 (fun r : ℝ =>
        ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          u (x₀ + r • ω) t ∂surfaceArea) :=
      hI.comp (contDiff_id.prodMk contDiff_const)
    exact (hslice.differentiable (by norm_num) _).const_mul (1 / (4 * π))
  have hprod : HasDerivAt (fun r => r * timeSphericalMean u x₀ r t)
      (1 * timeSphericalMean u x₀ 0 t + 0 * deriv (fun r => timeSphericalMean u x₀ r t) 0) 0 :=
    (hasDerivAt_id 0).mul hg_diff.hasDerivAt
  simp only [one_mul, zero_mul, add_zero, timeSphericalMean_zero_radius] at hprod
  exact hprod

/-- **Step 2 of Kirchhoff's assembly**: the reduced unknown coincides with the
odd-reflection d'Alembert solution of the half-line problem on the closed
quadrant. -/
theorem sphericalMeanW_eq_fixedEndSolution {c : ℝ} (hc : 0 < c)
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : EuclideanSpace ℝ (Fin 3))
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    sphericalMeanW u x₀ r t
      = fixedEndSolution c (fun ρ => ρ * meanData φ x₀ ρ)
          (fun ρ => ρ * meanData ψ x₀ ρ) r t := by
  exact (sphericalMeanW_isSolutionWaveBVP1D hc hu x₀).eq_fixedEndSolution hc hr ht

end Assembly

section TwoStepFormula

/-- The radial spherical-mean profile of `C²` data is twice continuously
differentiable in the radius. -/
theorem contDiff_meanData {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 (fun s => meanData φ x₀ s) := by
  -- meanData φ x₀ s = (1/(4π)) * ∫_{S²} φ(x₀ + s • ω) dσ(ω)
  -- Instantiate the parametric sphere integral with u := fun y _ => φ y
  -- so that uncurry u = φ ∘ Prod.fst, which is C².
  have hu : ContDiff ℝ 2 (Function.uncurry (fun (y : EuclideanSpace ℝ (Fin 3)) (_ : ℝ) => φ y)) :=
    hφ.comp contDiff_fst
  have hI := contDiff_two_parametric_sphere_integral hu x₀
  -- hI : ContDiff ℝ 2 (fun p : ℝ × ℝ => ∫ ω in S², φ(x₀ + p.1 • ω) dσ)
  -- Compose with s ↦ (s, 0) to get C² of s ↦ ∫ ω, φ(x₀ + s • ω) dσ
  have hslice : ContDiff ℝ 2 (fun s : ℝ =>
      ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x₀ + s • ω) ∂surfaceArea) := by
    have hembed : ContDiff ℝ 2 (fun s : ℝ => (s, (0 : ℝ))) :=
      contDiff_id.prodMk contDiff_const
    exact hI.comp hembed
  -- meanData φ x₀ s = (1/(4π)) * (that C² function s)
  -- Show the goal function equals constant * hslice
  suffices h : ContDiff ℝ 2 (fun s => 1 / (4 * π) *
      (∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x₀ + s • ω) ∂surfaceArea)) from h
  exact contDiff_const.mul hslice

/-- **Differentiating the spherical mean in the radius**: for `C²` data `φ`,
the radial derivative of the spherical mean is the mean of the radial
directional derivative of the data,
`φ̄'(r) = (1/4π) ∫_{S²} ⟪∇φ(x₀ + r ω), ω⟫ dσ(ω)`. -/
theorem deriv_meanData {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    deriv (fun s => meanData φ x₀ s) r
      = 1 / (4 * π) * ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪gradient φ (x₀ + r • ω), ω⟫ ∂surfaceArea := by
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 with hS_def
  -- The τ-independent integrand Φ(y, τ) = φ(y) is C¹.
  have hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1) :=
    (hφ.of_le one_le_two).comp contDiff_fst
  -- Differentiate under the integral at the parameter (r, 0).
  have hF := hasFDerivAt_parametric_sphere_integral hΦ x₀ (r, 0)
  -- Compose with the line s ↦ (s, 0), of derivative (1, 0).
  have hline : HasDerivAt (fun s : ℝ => ((s : ℝ), (0 : ℝ))) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r (0 : ℝ))
  have hcomp := hF.comp_hasDerivAt r hline
  -- Integrability of the CLM-valued derivative integrand on the unit sphere.
  have hfderiv_cont : Continuous (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1)) :=
    hΦ.continuous_fderiv one_ne_zero
  have h_slope_cont : Continuous fun ω : EuclideanSpace ℝ (Fin 3) => sphereSlope ω := by
    show Continuous fun ω => ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ω).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (ContinuousLinearMap.prodₗ (R := ℝ) (S := ℝ)
      (M := ℝ × ℝ) (M₂ := EuclideanSpace ℝ (Fin 3))
      (M₃ := ℝ)).toContinuousLinearMap.continuous.comp
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3))
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.prodMk continuous_const)
  have hcont : Continuous fun ω : EuclideanSpace ℝ (Fin 3) =>
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1) (x₀ + r • ω, (0 : ℝ))).comp
        (sphereSlope ω) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ)
      ℝ).continuous₂.comp₂
      (hfderiv_cont.comp ((continuous_const.add (continuous_id.const_smul r)).prodMk
        continuous_const)) h_slope_cont
  have hint : Integrable (fun ω : EuclideanSpace ℝ (Fin 3) =>
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1) (x₀ + r • ω, (0 : ℝ))).comp
        (sphereSlope ω)) (surfaceArea.restrict S) :=
    SphereIntegral.integrableOn_sphere_of_continuous hcont
  -- Evaluate the integral of CLMs at the direction (1, 0).
  have hval : (∫ ω in S,
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1) (x₀ + r • ω, (0 : ℝ))).comp
          (sphereSlope ω) ∂surfaceArea) ((1 : ℝ), (0 : ℝ))
      = ∫ ω in S, ⟪gradient φ (x₀ + r • ω), ω⟫ ∂surfaceArea := by
    rw [ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hφd : DifferentiableAt ℝ φ (x₀ + r • ω) := hφ.differentiable (by norm_num) _
    have hΦd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1)
        ((fderiv ℝ φ (x₀ + r • ω)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
        (x₀ + r • ω, (0 : ℝ)) := by
      have hfst : HasFDerivAt (Prod.fst : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
          ((x₀ + r • ω, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ) := hasFDerivAt_fst
      have h := hφd.hasFDerivAt.comp
        ((x₀ + r • ω, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ) hfst
      simpa [Function.comp_def] using h
    show ((fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => φ p.1)
        (x₀ + r • ω, (0 : ℝ))).comp (sphereSlope ω)) ((1 : ℝ), (0 : ℝ))
      = ⟪gradient φ (x₀ + r • ω), ω⟫
    rw [hΦd.fderiv]
    simp
  -- Assemble: the derivative of meanData is the claimed integral.
  have hd : HasDerivAt (fun s => meanData φ x₀ s)
      (1 / (4 * π) * ∫ ω in S, ⟪gradient φ (x₀ + r • ω), ω⟫ ∂surfaceArea) r := by
    have h1 := hcomp.const_mul (1 / (4 * π))
    rw [hval] at h1
    simpa [meanData, Function.comp_def] using h1
  exact hd.deriv

/-- The odd-reflection d'Alembert solution in the focusing region `0 ≤ r < ct`:
the reflection unfolds to
`(Φ(ct+r) − Φ(ct−r))/2 + (1/2c) ∫_{ct−r}^{ct+r} Ψ`.

The `ContinuousOn` hypothesis is used to split the integral of the odd extension
at the reflection point; the consumer (`eq_kirchhoff_mean`) provides it via
`contDiff_meanData`. -/
theorem fixedEndSolution_eval_focus {c : ℝ} (hc : 0 < c) {Φ Ψ : ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hΨ0 : Ψ 0 = 0) (hΨc : ContinuousOn Ψ (Set.Ici 0))
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r < c * t) :
    fixedEndSolution c Φ Ψ r t
      = (Φ (c * t + r) - Φ (c * t - r)) / 2
        + (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), Ψ s := by
  -- Reuse the existing theorem `fixedEndSolution_eq_of_le_t` which handles the
  -- integral splitting and odd-extension unfolding. The conclusions differ only
  -- by `add_comm` in the arguments of `Φ` and the integral bounds.
  have h := fixedEndSolution_eq_of_le_t hc hΦ0 hΨc hΨ0 hr hrt.le
  -- h : fixedEndSolution c Φ Ψ r t
  --     = (Φ (r + c * t) - Φ (c * t - r)) / 2
  --       + (1 / (2 * c)) * ∫ s in (c * t - r)..(r + c * t), Ψ s
  rw [h]
  congr 2
  · congr 2
    ring
  · congr 1
    ring

set_option maxHeartbeats 800000 in
/-- **The two-step Kirchhoff formula** (Choksi, Theorem 4.1, mean form): a
classical solution of the 3D wave IVP is recovered from the spherical means
of its data,

  `u(x₀, t) = φ̄(ct) + ct·φ̄'(ct) + t·ψ̄(ct)`

(the `∂_s[s φ̄(s)]|_{s=ct} + t ψ̄(ct)` form), where `φ̄ = meanData φ x₀` and
`ψ̄ = meanData ψ x₀`. -/
theorem IsSolutionWaveIVP3D.eq_kirchhoff_mean {c : ℝ} (hc : 0 < c)
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) :
    u x₀ t = meanData φ x₀ (c * t) + (c * t) * deriv (fun s => meanData φ x₀ s) (c * t)
      + t * meanData ψ x₀ (c * t) := by
  -- ===== Regularity setup =====
  have hφC2 : ContDiff ℝ 2 φ := by
    have : φ = fun x => u x 0 := funext fun x => (hu.initPos x).symm
    rw [this]; exact hu.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hψ_cont : Continuous ψ := by
    have : ψ = fun x => deriv (u x) 0 := funext fun x => (hu.initVel x).symm
    rw [this]
    have hd : ∀ x, DifferentiableAt ℝ (Function.uncurry u) (x, 0) :=
      fun x => hu.contDiff.differentiable (by norm_num) (x, 0)
    have heq : (fun x => deriv (u x) 0) = fun x =>
        fderiv ℝ (Function.uncurry u) (x, 0) (0, 1) := by
      funext x
      have hline : HasDerivAt (fun τ : ℝ => ((x : EuclideanSpace ℝ (Fin 3)), τ)) (0, 1) (0 : ℝ) :=
        (hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)
      have h := (hd x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.uncurry, Function.comp_def] at h
      exact h.deriv
    rw [heq]
    exact ((hu.contDiff.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  -- C² regularity of the spherical mean of φ
  have hmPC2 : ContDiff ℝ 2 (fun s => meanData φ x₀ s) := contDiff_meanData hφC2 x₀
  -- Continuity of the spherical mean of ψ
  have hmPc : Continuous (fun s => meanData ψ x₀ s) := by
    simp only [meanData]
    exact continuous_const.mul
      ((continuous_parametric_sphere_integral (hψ_cont.comp continuous_fst) x₀).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))))
  -- Abbreviations
  set mP := fun s => meanData φ x₀ s with hmP_def
  set mQ := fun s => meanData ψ x₀ s with hmQ_def
  -- Data functions for the half-line BVP
  have hP0 : (fun ρ => ρ * mP ρ) 0 = 0 := by simp
  have hQ0 : (fun ρ => ρ * mQ ρ) 0 = 0 := by simp
  have hQ_contOn : ContinuousOn (fun ρ => ρ * mQ ρ) (Set.Ici 0) :=
    (continuous_id.mul (hmPc.comp (Homeomorph.refl ℝ).continuous)).continuousOn
  have hct : 0 < c * t := mul_pos hc ht
  -- ===== Step 1: HasDerivAt of W at r = 0 =====
  have hW0 := hasDerivAt_sphericalMeanW_zero hu x₀ t
  -- ===== Step 2–3: W(r, t) = closed form for 0 ≤ r < ct =====
  have hWC : ∀ r, 0 ≤ r → r < c * t →
      sphericalMeanW u x₀ r t =
        ((c * t + r) * mP (c * t + r) - (c * t - r) * mP (c * t - r)) / 2
          + (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), s * mQ s := by
    intro r hr hrt
    rw [sphericalMeanW_eq_fixedEndSolution hc hu x₀ hr ht.le]
    exact fixedEndSolution_eval_focus hc hP0 hQ0 hQ_contOn hr hrt
  -- ===== Step 4: Compute HasDerivAt of the closed form at r = 0 =====
  -- Derivative of r ↦ (ct+r) * mP(ct+r): product rule gives mP(ct) + ct * mP'(ct) at r=0
  have hmP_diff : ∀ s, DifferentiableAt ℝ mP s := fun s => hmPC2.differentiable (by norm_num) s
  have hProd : ∀ a, HasDerivAt (fun s => s * mP s) (mP a + a * deriv mP a) a := by
    intro a
    have h1 : HasDerivAt (fun s => s) 1 a := hasDerivAt_id a
    have h2 : HasDerivAt mP (deriv mP a) a := (hmP_diff a).hasDerivAt
    have h := h1.mul h2
    simp only [one_mul] at h
    exact h
  -- Term A: d/dr[(ct+r)*mP(ct+r) - (ct-r)*mP(ct-r)] / 2 at r=0
  have hA1 : HasDerivAt (fun r => (c * t + r) * mP (c * t + r))
      (mP (c * t) + c * t * deriv mP (c * t)) 0 := by
    have hplus : HasDerivAt (fun r => c * t + r) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add (c * t)
    have h := (hProd (c * t)).comp_of_eq 0 hplus (by ring)
    simp only [mul_one, Function.comp_def] at h
    exact h
  have hA2 : HasDerivAt (fun r => (c * t - r) * mP (c * t - r))
      (-(mP (c * t) + c * t * deriv mP (c * t))) 0 := by
    have hminus : HasDerivAt (fun r : ℝ => c * t - r) (-1) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_sub (c * t)
    have h := (hProd (c * t)).comp_of_eq 0 hminus (by ring)
    simp only [Function.comp_def] at h
    exact h.congr_deriv (by ring)
  have hA : HasDerivAt (fun r =>
      ((c * t + r) * mP (c * t + r) - (c * t - r) * mP (c * t - r)) / 2)
      (mP (c * t) + c * t * deriv mP (c * t)) 0 := by
    have h := (hA1.sub hA2).div_const 2
    exact h.congr_deriv (by ring)
  -- Term B: d/dr[1/(2c) * ∫_{ct-r}^{ct+r} s*mQ(s) ds] at r=0
  have hQc : Continuous (fun s => s * mQ s) := continuous_id.mul hmPc
  -- FTC: d/du ∫_0^u f = f(u)
  have hFTC : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, s * mQ s)
      (c * t * mQ (c * t)) (c * t) :=
    intervalIntegral.integral_hasDerivAt_right
      (hQc.intervalIntegrable 0 (c * t))
      (hQc.stronglyMeasurableAtFilter _ _)
      hQc.continuousAt
  -- Split: ∫_{ct-r}^{ct+r} = ∫_0^{ct+r} - ∫_0^{ct-r}
  have hQsplit : ∀ r, ∫ s in (c * t - r)..(c * t + r), s * mQ s
      = (∫ s in (0:ℝ)..(c * t + r), s * mQ s) - ∫ s in (0:ℝ)..(c * t - r), s * mQ s := by
    intro r
    have h1 : IntervalIntegrable (fun s => s * mQ s) volume 0 (c * t - r) :=
      hQc.intervalIntegrable 0 (c * t - r)
    have h2 : IntervalIntegrable (fun s => s * mQ s) volume (c * t - r) (c * t + r) :=
      hQc.intervalIntegrable (c * t - r) (c * t + r)
    have := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  -- Compose FTC with inner functions
  have hFTC_plus : HasDerivAt (fun r => ∫ s in (0:ℝ)..(c * t + r), s * mQ s)
      (c * t * mQ (c * t)) 0 := by
    have hplus : HasDerivAt (fun r => c * t + r) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add (c * t)
    have h := hFTC.comp_of_eq 0 hplus (by ring)
    simp only [mul_one, Function.comp_def] at h; exact h
  have hFTC_minus : HasDerivAt (fun r => ∫ s in (0:ℝ)..(c * t - r), s * mQ s)
      (-(c * t * mQ (c * t))) 0 := by
    have hminus : HasDerivAt (fun r : ℝ => c * t - r) (-1) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_sub (c * t)
    have h := hFTC.comp_of_eq 0 hminus (by ring)
    simp only [Function.comp_def] at h
    exact h.congr_deriv (by ring)
  have hIntB : HasDerivAt (fun r => ∫ s in (c * t - r)..(c * t + r), s * mQ s)
      (2 * (c * t * mQ (c * t))) 0 := by
    simp_rw [hQsplit]
    exact (hFTC_plus.sub hFTC_minus).congr_deriv (by ring)
  have hB : HasDerivAt (fun r =>
      (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), s * mQ s)
      ((1 / (2 * c)) * (2 * (c * t * mQ (c * t)))) 0 :=
    hIntB.const_mul (1 / (2 * c))
  -- ===== Combine: HasDerivAt of the full closed form at r = 0 =====
  have hC_deriv : HasDerivAt (fun r =>
      ((c * t + r) * mP (c * t + r) - (c * t - r) * mP (c * t - r)) / 2
        + (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), s * mQ s)
      (mP (c * t) + c * t * deriv mP (c * t)
        + (1 / (2 * c)) * (2 * (c * t * mQ (c * t)))) 0 :=
    hA.add hB
  -- ===== Step 5: Derivative uniqueness =====
  have hW_within : HasDerivWithinAt (fun r => sphericalMeanW u x₀ r t)
      (u x₀ t) (Set.Ici 0) 0 := hW0.hasDerivWithinAt
  -- Agreement on [0, ct)
  have hWC_eq : (fun r =>
      ((c * t + r) * mP (c * t + r) - (c * t - r) * mP (c * t - r)) / 2
        + (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), s * mQ s)
      =ᶠ[nhdsWithin 0 (Set.Ici 0)] (fun r => sphericalMeanW u x₀ r t) := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hct)] with r hr
    exact (hWC r hr.1 hr.2).symm
  have hC_within : HasDerivWithinAt (fun r =>
      ((c * t + r) * mP (c * t + r) - (c * t - r) * mP (c * t - r)) / 2
        + (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), s * mQ s)
      (u x₀ t) (Set.Ici 0) 0 :=
    hW_within.congr_of_eventuallyEq hWC_eq (hWC 0 le_rfl hct).symm
  have hC_within2 : HasDerivWithinAt (fun r =>
      ((c * t + r) * mP (c * t + r) - (c * t - r) * mP (c * t - r)) / 2
        + (1 / (2 * c)) * ∫ s in (c * t - r)..(c * t + r), s * mQ s)
      (mP (c * t) + c * t * deriv mP (c * t)
        + (1 / (2 * c)) * (2 * (c * t * mQ (c * t)))) (Set.Ici 0) 0 :=
    hC_deriv.hasDerivWithinAt
  have huniq : UniqueDiffWithinAt ℝ (Set.Ici (0:ℝ)) 0 :=
    (uniqueDiffOn_Ici (0:ℝ)) 0 (Set.mem_Ici.mpr le_rfl)
  have key : u x₀ t = mP (c * t) + c * t * deriv mP (c * t)
      + (1 / (2 * c)) * (2 * (c * t * mQ (c * t))) := by
    have h1 := hC_within.derivWithin huniq
    have h2 := hC_within2.derivWithin huniq
    linarith
  -- ===== Step 6: Algebra =====
  -- 1/(2c) * (2 * ct * mQ(ct)) = t * mQ(ct) since 2ct/(2c) = t
  rw [key]; field_simp; ring

set_option maxHeartbeats 800000 in
/-- **Kirchhoff's formula** (Choksi, Theorem 4.1, surface-integral form): a
classical solution of the 3D wave IVP with wave speed `c > 0` is given at
`(x₀, t)`, `t > 0`, by the surface integral over the backward light sphere
`∂B(x₀, ct)`,

  `u(x₀, t) = (1/(4π c² t²)) ∫_{∂B(x₀,ct)} (φ(y) + ∇φ(y)·(y − x₀) + t ψ(y)) dσ(y)`. -/
theorem IsSolutionWaveIVP3D.eq_kirchhoff {c : ℝ} (hc : 0 < c)
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) :
    u x₀ t = 1 / (4 * π * c ^ 2 * t ^ 2)
      * ∫ y in Metric.sphere x₀ (c * t),
          (φ y + ⟪gradient φ y, y - x₀⟫ + t * ψ y) ∂surfaceArea := by
  have hct : 0 < c * t := mul_pos hc ht
  -- ===== Regularity of the data (extracted from the solution) =====
  have hφC2 : ContDiff ℝ 2 φ := by
    have : φ = fun x => u x 0 := funext fun x => (hu.initPos x).symm
    rw [this]; exact hu.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hψ_cont : Continuous ψ := by
    have : ψ = fun x => deriv (u x) 0 := funext fun x => (hu.initVel x).symm
    rw [this]
    have hd : ∀ x, DifferentiableAt ℝ (Function.uncurry u) (x, 0) :=
      fun x => hu.contDiff.differentiable (by norm_num) (x, 0)
    have heq : (fun x => deriv (u x) 0) = fun x =>
        fderiv ℝ (Function.uncurry u) (x, 0) (0, 1) := by
      funext x
      have hline : HasDerivAt (fun τ : ℝ => ((x : EuclideanSpace ℝ (Fin 3)), τ)) (0, 1) (0 : ℝ) :=
        (hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)
      have h := (hd x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.uncurry, Function.comp_def] at h
      exact h.deriv
    rw [heq]
    exact ((hu.contDiff.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  -- Continuity of the gradient of φ (via the Riesz isometry)
  have hgrad_cont : Continuous (gradient φ) := by
    have hf : Continuous (fderiv ℝ φ) := hφC2.continuous_fderiv (by norm_num)
    show Continuous fun x =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ φ x)
    exact (LinearIsometryEquiv.continuous _).comp hf
  -- ===== Change of variables on the light sphere =====
  set s := c * t with hs_def
  have hcov := integral_sphere_change_vars x₀ s hct
    (fun y => φ y + ⟪gradient φ y, y - x₀⟫ + t * ψ y)
  -- Pull back and simplify the direction factor
  have hpt : (fun ω : EuclideanSpace ℝ (Fin 3) =>
        φ (x₀ + s • ω) + ⟪gradient φ (x₀ + s • ω), x₀ + s • ω - x₀⟫ + t * ψ (x₀ + s • ω))
      = fun ω => φ (x₀ + s • ω) + s * ⟪gradient φ (x₀ + s • ω), ω⟫ + t * ψ (x₀ + s • ω) := by
    funext ω
    rw [add_sub_cancel_left, real_inner_smul_right]
  -- ===== Integrability of the three pieces on the unit sphere =====
  have haff : Continuous fun ω : EuclideanSpace ℝ (Fin 3) => x₀ + s • ω :=
    continuous_const.add (continuous_id.const_smul s)
  have h1 : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin 3) => φ (x₀ + s • ω))
      (Metric.sphere 0 1) surfaceArea :=
    SphereIntegral.integrableOn_sphere_of_continuous (hφC2.continuous.comp haff)
  have h2 : IntegrableOn
      (fun ω : EuclideanSpace ℝ (Fin 3) => s * ⟪gradient φ (x₀ + s • ω), ω⟫)
      (Metric.sphere 0 1) surfaceArea :=
    SphereIntegral.integrableOn_sphere_of_continuous
      (continuous_const.mul ((hgrad_cont.comp haff).inner continuous_id))
  have h3 : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin 3) => t * ψ (x₀ + s • ω))
      (Metric.sphere 0 1) surfaceArea :=
    SphereIntegral.integrableOn_sphere_of_continuous
      (continuous_const.mul (hψ_cont.comp haff))
  -- ===== Split the unit-sphere integral into the three mean terms =====
  have hsplit : ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (φ (x₀ + s • ω) + s * ⟪gradient φ (x₀ + s • ω), ω⟫ + t * ψ (x₀ + s • ω)) ∂surfaceArea
      = (∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ (x₀ + s • ω) ∂surfaceArea)
        + s * (∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ⟪gradient φ (x₀ + s • ω), ω⟫ ∂surfaceArea)
        + t * (∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ψ (x₀ + s • ω) ∂surfaceArea) := by
    have h12 : IntegrableOn
        (fun ω : EuclideanSpace ℝ (Fin 3) =>
          φ (x₀ + s • ω) + s * ⟪gradient φ (x₀ + s • ω), ω⟫)
        (Metric.sphere 0 1) surfaceArea := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
      integral_const_mul]
  -- ===== Identify with the two-step mean form =====
  have key : 1 / (4 * π * c ^ 2 * t ^ 2)
      * (∫ y in Metric.sphere x₀ s,
          (φ y + ⟪gradient φ y, y - x₀⟫ + t * ψ y) ∂surfaceArea)
      = meanData φ x₀ s + s * deriv (fun σ => meanData φ x₀ σ) s
        + t * meanData ψ x₀ s := by
    rw [hcov, hpt, hsplit, deriv_meanData hφC2 x₀ s]
    simp only [meanData]
    rw [hs_def]
    have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
    field_simp
  rw [hu.eq_kirchhoff_mean hc x₀ ht]
  exact key.symm

end TwoStepFormula

/-!
## Scoping note: 2D descent (`WaveIVP2D.eq_poisson2D`)

`Wave.IsSolutionWaveIVP2D.eq_poisson2D` (PDE/Basics/Wave/WaveIVP2D.lean, the
only remaining `sorry` in the pipeline) asserts, for a classical 2D solution,

  `u(x,t) = (2/(4πct)) ∫_{B(x,ct) ⊂ ℝ²}
              (φ(y) + ⟪∇φ(y), y − x⟫ + t ψ(y)) / √(c²t² − ‖y−x‖²) dy`.

The descent from `eq_kirchhoff` above needs two independent pieces.

### (1) Lifting a 2D solution to 3D

With `P : E3 →L[ℝ] E2` the coordinate projection `(x₁,x₂,x₃) ↦ (x₁,x₂)`, set
`u₃ x t := u₂ (P x) t`. Joint `C²` of `Function.uncurry u₃` is immediate
(`hu.contDiff.comp` with the `C∞` map `(x,t) ↦ (P x, t)`), and
`initPos`/`initVel` are definitional. The only real content is the Laplacian
under precomposition with the projection:

* **L1** `laplacian_comp_coord_proj` : for `f : E2 → ℝ` with `ContDiffAt ℝ 2 f (P x)`,
  `Δ (f ∘ P) x = Δ f (P x)`.
  Mathlib's `Mathlib/Analysis/InnerProductSpace/Laplacian.lean` only provides
  *post*-composition lemmas (`ContDiffAt.laplacian_CLM_comp_left`,
  `laplacian_CLE_comp_left`); precomposition with a coisometry must be proven,
  e.g. via `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`
  (`Δ f x = ∑ i, iteratedFDeriv ℝ 2 f x ![eᵢ, eᵢ]`) plus
  `iteratedFDeriv` of `f ∘ P` in directions `P eᵢ`: the first two 3D basis
  vectors project to the 2D basis, the third to `0`.

* **L2** `IsSolutionWaveIVP2D.lift` : `IsSolutionWaveIVP2D c φ ψ u →
  IsSolutionWaveIVP3D c (φ ∘ P) (ψ ∘ P) (fun x t => u (P x) t)` — assembled
  from L1 (waveEq transfers pointwise since `c² Δ₃ u₃(·,t) x = c² Δ₂ u₂(·,t) (P x)`).

Applying `eq_kirchhoff` to the lift at the lifted center `ι x = (x₁, x₂, 0)`
then expresses `u₂ x t` as a surface integral over `Metric.sphere (ι x) (ct) ⊂ E3`
of an integrand depending only on `P y`; the gradient term needs

* **L3** `inner_gradient_comp_proj` : `⟪gradient (φ ∘ P) y, v⟫ = ⟪gradient φ (P y), P v⟫`
  (both sides are `fderiv ℝ (φ ∘ P) y v` by `inner_gradient_left` and the chain
  rule), specialized to `v = y − ι x` where `P (y − ι x) = P y − x`.

### (2) Sphere-to-disk collapse

The needed weighted-disk identity, for continuous `G : E2 → ℝ` and `ρ = ct > 0`:

* **L4** `integral_sphere_cylindrical_collapse` :
  `∫ y in Metric.sphere x₀ ρ, G (P y) ∂surfaceArea
     = 2 * ∫ z in Metric.ball (P x₀) ρ, G z * (ρ / √(ρ² − ‖z − P x₀‖²))`.

The repo's `PolarIntegration.lean` hemisphere machinery is close but not
identical. Its two key lemmas are ENNReal-valued graph integrals at center `0`
on the product-type model `GeneralizedGraphFull.EN m = WithLp 2 (EM m × ℝ)`:

  `surface_integral_upperHemisphere (m r) (hr : 0 < r) (hm : 0 < m)
     {g : EN m → ENNReal} (hg : Measurable g) :
   ∫⁻ x in graph (upperHemisphereGraph m r) (baseBall m r), g x ∂μHE[m]
     = ∫⁻ z in baseBall m r,
         g (graphMap (upperHemisphereGraph m r) z)
           * ENNReal.ofReal (r / √(r² − ‖z‖²)) ∂volume`

and the identical `surface_integral_lowerHemisphere` (with
`lowerHemisphereGraph m r = fun z => −√(r² − ‖z‖²)`). Together with
`sphere_eq_union_graphs` (sphere = upper graph ∪ lower graph ∪ equator) and
`hausdorffMeasure_sphere_equator_zero` (equator is `μHE`-null), these give L4
at the `lintegral`/ENNReal level on `EN 2` centered at `0`. The gaps to L4:

1. **Type/measure transport**: L4 lives on `EuclideanSpace ℝ (Fin 3)` with
   `surfaceArea = Measure.euclideanHausdorffMeasure 2`, the hemisphere lemmas
   on `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)` with `μHE[2]`. Need the
   isometry equivalence `E3 ≃ᵢ EN 2` (split off the last coordinate; an
   `ℓ²`-product isometry) and that it maps `surfaceArea` to `μHE[2]`
   (isometries preserve Hausdorff measure — the repo already uses
   `Isometry.map_euclideanHausdorffMeasure` in `integral_sphere_change_vars`).
2. **Centering**: hemisphere lemmas are at center `0`; translate by `ι x`
   (translation invariance of `surfaceArea` is already in
   `SphereSurfaceMeasure.lean`).
3. **Bochner transfer**: the hemisphere lemmas are `∫⁻` statements for
   measurable `ENNReal`-valued `g`; the Kirchhoff integrand is a real Bochner
   integral. Split into positive/negative parts or mimic the repo's own
   `integral_ball_polar_transfer` / `integral_ball_polar`
   (PolarIntegration.lean:1636/1686), which perform exactly this
   lintegral → Bochner conversion for the ball polar formula. Integrability of
   the weighted disk integrand `z ↦ G z · ρ/√(ρ² − ‖z−x‖²)` on the open disk
   (the weight blows up at the rim but is integrable; compare
   `integrableOn_one_div_norm_ball`-style lemmas in `SphereSurfaceMeasure.lean`)
   must be established for the transfer.

Final assembly is bookkeeping: `ρ = ct`, `(1/(4πc²t²)) · 2 · (ct)/√(⋯) =
(2/(4πct)) · 1/√(⋯)` and matching `poisson2D`'s division by `√(c²t² − ‖y−x‖²)`.
-/

end Wave
