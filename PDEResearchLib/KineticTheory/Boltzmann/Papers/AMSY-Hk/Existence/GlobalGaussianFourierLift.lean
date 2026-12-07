import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSpatialEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianWeightedLift
import PDEResearchLib.Toolkit.MeasureTheory.L2NormSqIntegral

/-! # Summing Hilbert-valued velocity modes in the time-integrated phase space -/

open MeasureTheory Filter PDEResLib
open scoped ENNReal NNReal Topology InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The space of square-integrable functions `Lp H 2 (volume : Measure Position)`. -/
local notation "Phase(" H ")" => Lp H 2 (volume : Measure Position)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Insertion of a single spatial Fourier mode in each time fiber, as a continuous linear map. -/
private def timeModeCLM (μ : Measure ℝ) (n : Modes) : Lp H 2 μ →L[ℂ] Lp Phase(H) 2 μ :=
  (UnitAddTorus.mFourierModeLp n).toContinuousLinearMap.compLpL 2 μ

/-- Isometric insertion of a single spatial Fourier mode in each time fiber. -/
private def timeMode (μ : Measure ℝ) (n : Modes) : Lp H 2 μ →ₗᵢ[ℂ] Lp Phase(H) 2 μ :=
  { toLinearMap := (timeModeCLM μ n).toLinearMap
    norm_map' := fun z => by
      let A : H →L[ℂ] Phase(H) := (UnitAddTorus.mFourierModeLp n).toContinuousLinearMap
      change ‖A.compLpL 2 μ z‖ = ‖z‖
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_norm_ae
      filter_upwards [A.coeFn_compLpL z] with t ht
      rw [ht]
      exact (UnitAddTorus.mFourierModeLp n).norm_map _ }

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The underlying function of `timeMode μ n z` agrees with the map `fun t =>
UnitAddTorus.mFourierModeLp n (z t)` almost everywhere with respect to `μ`. -/
private theorem timeMode_eval {μ : Measure ℝ} (n : Modes) (z : Lp H 2 μ) :
    ⇑(timeMode μ n z) =ᵐ[μ] fun t => UnitAddTorus.mFourierModeLp n (z t) := by
  let A : H →L[ℂ] Phase(H) := (UnitAddTorus.mFourierModeLp n).toContinuousLinearMap
  change ⇑(A.compLpL 2 μ z) =ᵐ[μ] fun t => A (z t)
  exact A.coeFn_compLpL z

/-- Distinct spatial modes give orthogonal subspaces in time-dependent phase $L^2$. -/
private theorem orthogonal_timeMode (μ : Measure ℝ) :
    OrthogonalFamily ℂ (fun _ : Modes => Lp H 2 μ) (timeMode μ) := by
  intro i j hij x y
  rw [L2.inner_def]
  have he : (fun t => ⟪timeMode μ i x t, timeMode μ j y t⟫_ℂ) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [timeMode_eval i x, timeMode_eval j y] with t hx hy
    rw [hx, hy]
    exact UnitAddTorus.orthogonalFamily_mFourierModeLp hij (x t) (y t)
  rw [integral_congr_ae he, integral_zero]

/-- `(torusModeCoeff H n).compLpL 2 μ (timeMode μ m z)` equals `if n = m then z else 0`. -/
private theorem modeProjection_timeMode (μ : Measure ℝ) (n m : Modes) (z : Lp H 2 μ) :
    (torusModeCoeff H n).compLpL 2 μ (timeMode μ m z) = if n = m then z else 0 := by
  classical
  apply Lp.ext
  filter_upwards [(torusModeCoeff H n).coeFn_compLpL (timeMode μ m z),
    timeMode_eval m z, Lp.coeFn_zero H 2 μ] with t ht he hz
  rw [ht, he, torusModeCoeff_mFourierModeLp]
  by_cases h : n = m
  · simp only [h, if_true]
  · rw [if_neg h, if_neg h, hz]
    rfl

/-- A family of time-L² velocity modes with summable squared norms
synthesizes a time-L² phase field with precisely those modes. -/
theorem exists_timePhase_of_squareSummable_modes {μ : Measure ℝ} (z : Modes → Lp H 2 μ)
    (hz : Summable (fun n => ‖z n‖ ^ 2)) :
    ∃ U : Lp Phase(H) 2 μ,
      (∀ n, ∀ᵐ t ∂μ, torusModeCoeff H n (U t) = z n t) ∧
      ‖U‖ ^ 2 = ∑' n, ‖z n‖ ^ 2 := by
  classical
  have ho : OrthogonalFamily ℂ (fun _ : Modes => Lp H 2 μ) (timeMode μ) :=
    orthogonal_timeMode μ
  have hsum := (ho.summable_iff_norm_sq_summable z).2 hz
  let U := ∑' n, timeMode μ n (z n)
  refine ⟨U, ?_, ?_⟩
  · intro n
    let Q := (torusModeCoeff H n).compLpL 2 μ
    have he : Q U = z n := by
      have hs : HasSum (fun m => Q (timeMode μ m (z m))) (Q U) :=
        hsum.hasSum.map Q Q.continuous
      have heq : (fun m => Q (timeMode μ m (z m))) = (fun m => if m = n then z n else 0) := by
        funext m
        rw [show Q (timeMode μ m (z m)) = _ from modeProjection_timeMode μ n m (z m)]
        by_cases h : m = n
        · subst m; simp
        · simp [h, Ne.symm h]
      rw [heq] at hs
      exact ((hasSum_ite_eq n (z n)).unique hs).symm
    exact ((torusModeCoeff H n).coeFn_compLpL U).symm.trans (he ▸ Filter.EventuallyEq.rfl)
  · have h1 := hsum.hasSum.norm.pow 2
    have h2 := hz.hasSum
    exact tendsto_nhds_unique h1
      (h2.congr fun A => (ho.norm_sum z A).symm)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Gaussian mode dissipation produces a polynomial weighted Sobolev
trajectory in the whole phase space for each spatial component. -/
theorem exists_gaussianWeightedPhase_of_modeFormGraph
    {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Set.Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (k : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} {u : ℝ → GaussianPhaseSpace 3}
      (d : Modes → Lp (Lp ℂ 2 K.collisionMeasure) 2 μ),
      MemLp u 2 μ → Summable (fun n => ‖d n‖ ^ 2) →
      (∀ᵐ t ∂μ, ∀ n, (torusModeCoeff (GaussianVelocitySpace 3) n (u t), d n t) ∈
        (coreCollisionDifferenceOp K).graph) →
      ∃ v : Lp (PhaseL2 s k) 2 μ,
        (∀ᵐ t ∂μ, ∀ n, (phaseFourierCoeff s k n (v t)).toDistribution =
          (phaseFourierCoeff 0 k n ((gaussianPhaseEmbedding 3 k) (u t))).toDistribution) ∧
        ‖v‖ ^ 2 ≤ C * ((∫ t, ‖u t‖ ^ 2 ∂μ) + ∑' n, ‖d n‖ ^ 2) := by
  let V := GaussianVelocitySpace 3
  let W := WeightedBesselPotentialSpace (Vel 3) ℂ s k 2
  obtain ⟨C, hC, hLift⟩ := exists_memLp_weightedSobolev_of_formGraph hK hs₀ hs hγ hγ₁
    ha haπ hc hkm hkin hang k
  refine ⟨C, hC, fun {μ u} d hu hd hGraph => ?_⟩
  have hU (n : Modes) : MemLp (fun t => torusModeCoeff V n (u t)) 2 μ :=
    (torusModeCoeff V n).comp_memLp' hu
  have hW (n : Modes) := hLift (hU n) (Lp.memLp (d n))
    (hGraph.mono fun _ ht => ht n)
  choose w hw using hW
  let z (n : Modes) : Lp W 2 μ := (hw n).1.toLp (w n)
  have hN (n : Modes) : ‖z n‖ ^ 2 ≤
      C * ((∫ t, ‖torusModeCoeff V n (u t)‖ ^ 2 ∂μ) + ‖d n‖ ^ 2) := by
    have he : ‖z n‖ ^ 2 = ∫ t, ‖w n t‖ ^ 2 ∂μ :=
      (L2NormSq.norm_sq_eq_integral _).trans (integral_congr_ae
        ((hw n).1.coeFn_toLp.mono fun _ h => congrArg (fun x : W => ‖x‖ ^ 2) h))
    rw [he, L2NormSq.norm_sq_eq_integral (d n)]
    exact (hw n).2.2
  let b := C * ((∫ t, ‖u t‖ ^ 2 ∂μ) + ∑' n, ‖d n‖ ^ 2)
  have hSum (A : Finset Modes) : ∑ n ∈ A, ‖z n‖ ^ 2 ≤ b := by
    refine (Finset.sum_le_sum fun n _ => hN n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (sum_integral_sq_norm_mode_le hu A)
      (hd.sum_le_tsum A (fun _ _ => sq_nonneg _))) hC
  obtain ⟨v, hv, hvN⟩ := exists_timePhase_of_squareSummable_modes z
    (summable_of_sum_le (fun _ => sq_nonneg _) hSum)
  refine ⟨v, ae_all_iff.2 (fun n => ?_), hvN.le.trans (Real.tsum_le_of_sum_le
    (fun n => sq_nonneg ‖z n‖) hSum)⟩
  filter_upwards [hv n, (hw n).1.coeFn_toLp, (hw n).2.1] with t hvt hzt hwt
  have h₀ : phaseFourierCoeff s k n (v t) = torusModeCoeff W n (v t) :=
    (phaseFourierCoeff_eq s k n (v t)).trans (torusModeCoeff_apply n (v t)).symm
  have hEq := (h₀.trans hvt).trans hzt
  exact ((congrArg (fun x : W => x.toDistribution) hEq).trans hwt).trans
    (congrArg (fun x : WeightedVelocitySpace 3 k => x.toDistribution)
      (phaseFourierCoeff_gaussianPhaseEmbedding k (u t) n)).symm

end KineticTheory.Boltzmann.AMSY
