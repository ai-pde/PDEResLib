import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CutoffEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.VelocityRegularization

/-! # The velocity-cutoff energy identity with quadratic damping -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "PTest" => WeakSolutions.PhaseTest 3

private theorem transportWeight_velocityCutoff (n : ℕ) (z : Phase) :
    transportWeight (velocityCutoff n) z = 0 := by
  have hc : Differentiable ℝ (fun v : V => velocityCutoff n (0, v)) :=
    ((contDiff_velocityCutoff n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  unfold transportWeight
  apply Finset.sum_eq_zero
  intro j _
  have he : fderiv ℝ (velocityCutoff n) z (phaseDirection (.inl j)) = 0 := by
    change fderiv ℝ ((fun v : V => velocityCutoff n (0, v)) ∘ Prod.snd) z
      (phaseDirection (.inl j)) = 0
    rw [fderiv_comp z (hc z.2) differentiable_snd.differentiableAt, fderiv_snd]
    simp [phaseDirection]
  rw [he, mul_zero]

private theorem hasPhaseWeakEquation_velocityCutoff {T : ℝ} (n : ℕ)
    {f : ℝ → Phase → ℝ} {source : PTest T → ℝ}
    (hEq : HasPhaseWeakEquation 3 T 0 f source) :
    HasPhaseWeakEquation 3 T 0 (fun t z => velocityCutoff n z * f t z)
      (fun φ => source (weightPhaseTest φ (velocityCutoff n) (contDiff_velocityCutoff n))) := by
  refine ⟨hEq.1, ((contDiff_velocityCutoff n).continuous.measurable.comp measurable_snd).mul
    hEq.2.1, fun φ => ?_⟩
  have h := hEq.2.2 (weightPhaseTest φ (velocityCutoff n) (contDiff_velocityCutoff n))
  dsimp only at h ⊢
  have hd (t : ℝ) (z : Phase) :
      f t z *
        (weightPhaseTest φ (velocityCutoff n) (contDiff_velocityCutoff n)).freeDerivative t z =
        velocityCutoff n z * f t z * φ.freeDerivative t z := by
    rw [freeDerivative_weightPhaseTest, transportWeight_velocityCutoff, zero_mul, add_zero,
      mul_left_comm, mul_assoc]
  simpa only [hd, Pi.zero_apply, zero_mul] using h

private theorem phaseTest_eq_of_toFun_eq {T : ℝ} {φ ψ : PTest T}
    (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

private theorem exists_velocityCutoff_damping_bound (κ : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ z : Phase, ‖κ * (1 + ‖z.2‖ ^ 2) * velocityCutoff n z‖ ≤ C := by
  obtain ⟨U, hU, hzero⟩ := velocityCutoff_eq_zero_of_notMem n
  have hc : Continuous (fun v : V => ‖κ * (1 + ‖v‖ ^ 2) * velocityCutoff n (0, v)‖) := by
    exact ((continuous_const.mul (continuous_const.add (continuous_norm.pow 2))).mul
      ((contDiff_velocityCutoff n).continuous.comp (continuous_const.prodMk continuous_id))).norm
  obtain ⟨C, hC⟩ := hU.bddAbove_image hc.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : z.2 ∈ U
  · exact (hC (mem_image_of_mem _ hz)).trans (le_max_left C 0)
  · rw [hzero z hz, mul_zero, norm_zero]
    exact le_max_right _ _

private def velocityDampingCutoffL2 (κ : ℝ) (n : ℕ) : H →L[ℝ] H :=
  C0Semigroup.mulL2 (fun z : Phase => κ * (1 + ‖z.2‖ ^ 2) * velocityCutoff n z)
    ((continuous_const.mul (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2))).mul
      (contDiff_velocityCutoff n).continuous).aestronglyMeasurable
    (exists_velocityCutoff_damping_bound κ n).choose
    (exists_velocityCutoff_damping_bound κ n).choose_spec

private theorem velocityDampingCutoffL2_ae (κ : ℝ) (n : ℕ) (v : H) :
    (velocityDampingCutoffL2 κ n v : Phase → ℝ) =ᵐ[volume]
      fun z => κ * (1 + ‖z.2‖ ^ 2) * velocityCutoff n z * v z := by
  unfold velocityDampingCutoffL2
  exact C0Semigroup.coeFn_mulL2 _ _ _ _ _

/-- At a fixed velocity cutoff the damping is a phase L² source.
The collision and transport source is tested against the square of the cutoff. -/
theorem ae_energy_eq_of_velocityCutoff_damping {K : CollisionKernel 3} {s γ T κ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hT : 0 < T)
    {f : ℝ → Phase → ℝ} {source : PTest T → ℝ}
    (hEq : HasPhaseWeakEquation 3 T 0 f source)
    {u : ℝ → W K} {Q : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] f t)
    (hSource : ∀ (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
      source (separatedPhaseTest φ η hη hηc hEnd) =
        ∫ t in Ioo 0 T, (Q t (hK.smoothGraphLinear 0 0 0 φ) -
          ∫ z : Phase, κ * (1 + ‖z.2‖ ^ 2) * f t z * φ.val z) * η t) (n : ℕ) :
    let P := plainVelocityCutoff hK n
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖plainFieldL2 K (P (u t))‖ ^ 2 =
      2 * ∫ τ in 0..t, Q τ (P (P (u τ))) -
        ∫ z : Phase, κ * (1 + ‖z.2‖ ^ 2) * (velocityCutoff n z * f τ z) ^ 2 := by
  intro P
  let J := (plainCollisionTriple hK).j
  let R := ((ContinuousLinearMap.compL ℝ (W K) (W K) ℝ).flip P)
  let B := (velocityDampingCutoffL2 κ n).comp (plainFieldL2 K)
  let S (t : ℝ) := R (Q t) - J (B (u t))
  have hS : MemLp S 2 (volume.restrict (Ioo 0 T)) :=
    (R.comp_memLp' hQ).sub ((J.comp B).comp_memLp' hu)
  have hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (plainFieldL2 K (P (u t)) : Phase → ℝ) =ᵐ[volume] (fun z => velocityCutoff n z * f t z) := by
    filter_upwards [hRep] with t ht
    rw [show plainFieldL2 K (P (u t)) = _ from plainFieldL2_plainVelocityCutoff hK n (u t)]
    exact (phaseVelocityCutoffL2_apply_ae n (plainFieldL2 K (u t))).trans
      (EventuallyEq.rfl.mul ht)
  have hB : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (B (u t) : Phase → ℝ) =ᵐ[volume]
      fun z => κ * (1 + ‖z.2‖ ^ 2) * (velocityCutoff n z * f t z) := by
    filter_upwards [hRep] with t ht
    refine (velocityDampingCutoffL2_ae κ n (plainFieldL2 K (u t))).trans (ht.mono fun z hz => ?_)
    change κ * (1 + ‖z.2‖ ^ 2) * velocityCutoff n z * plainFieldL2 K (u t) z = _
    rw [hz, mul_assoc]
  have htest (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) :
      source (weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd)
        (velocityCutoff n) (contDiff_velocityCutoff n)) =
        ∫ t in Ioo 0 T, S t (hK.smoothGraphLinear 0 0 0 φ) * η t := by
    have he : weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd)
        (velocityCutoff n) (contDiff_velocityCutoff n) =
        separatedPhaseTest (compactVelocityCutoff n φ) η hη hηc hEnd := by
      apply phaseTest_eq_of_toFun_eq
      funext y
      simp [weightPhaseTest, separatedPhaseTest, compactVelocityCutoff]
      ring
    rw [he, hSource]
    apply integral_congr_ae
    filter_upwards [hB] with t ht
    change _ = (Q t (P (hK.smoothGraphLinear 0 0 0 φ)) -
      J (B (u t)) (hK.smoothGraphLinear 0 0 0 φ)) * η t
    rw [plainVelocityCutoff_smoothGraphLinear]
    congr 2
    change _ = ⟪B (u t), plainFieldL2 K (hK.smoothGraphLinear 0 0 0 φ)⟫
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht, (hK.smoothGraphLinear_spec 0 0 0 φ).1] with z hz hz'
    simp only [compactVelocityCutoff, Pi.mul_apply, Real.inner_apply, hz,
      plainFieldL2_representative, hz']
    ring
  have hE := ae_energy_eq_of_graph_source (u₀ := (0 : H)) hK hT
    (hasPhaseWeakEquation_velocityCutoff n hEq) (Lp.coeFn_zero ℝ 2 (volume : Measure Phase))
    (P.comp_memLp' hu) hS hU htest
  have hwork : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), S τ (P (u τ)) = Q τ (P (P (u τ))) -
      ∫ z : Phase, κ * (1 + ‖z.2‖ ^ 2) * (velocityCutoff n z * f τ z) ^ 2 := by
    filter_upwards [hB, hU] with τ hb hu'
    have hrep : (B (u τ) : Phase → ℝ) =ᵐ[volume]
        fun z => κ * (1 + ‖z.2‖ ^ 2) * plainFieldL2 K (P (u τ)) z :=
      hb.trans (hu'.symm.mono fun z hz => congrArg (κ * (1 + ‖z.2‖ ^ 2) * ·) hz)
    change Q τ (P (P (u τ))) - ⟪B (u τ), plainFieldL2 K (P (u τ))⟫ = _
    rw [inner_weightedDamping_eq _ _ hrep]
    congr 1
    exact integral_congr_ae (hu'.mono fun z hz =>
      congrArg (fun x => κ * (1 + ‖z.2‖ ^ 2) * x ^ 2) hz)
  filter_upwards [hE, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have hsub : uIoc 0 t ⊆ Ioo (0 : ℝ) T := by
    rw [uIoc_of_le ht'.1.le]
    exact fun _ hx => ⟨hx.1, hx.2.trans_lt ht'.2⟩
  have he := intervalIntegral.integral_congr_ae_restrict
    (hwork.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  simp only [Function.comp_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at ht
  rwa [he] at ht

end KineticTheory.Boltzmann.AMUXY.ARMA
