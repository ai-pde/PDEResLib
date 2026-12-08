import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.PhaseSobolevEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.LaplacianTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.Transport
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-! # Fourier testing in the weighted energy of §7 -/

open MeasureTheory PDEResLib
open scoped NNReal InnerProductSpace SchwartzMap ContDiff PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Pairing a component of a test mode with an energy phase Sobolev field identifies the
corresponding pair of velocity coefficients. This applies to each of the
zeroth and second derivatives in the weighted adjoint energy. -/
theorem PhaseSobolev.inner_derivative_spatialMode {s k : ℝ} {m₀ : ℝ≥0}
    (f g : PhaseSobolev s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    ⟪(f.spatialMode n).derivative a, g.derivative a⟫_ℂ =
      ⟪phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a),
        phaseFourierCoeff s (derivativeWeight m₀ k a) n (g.derivative a)⟫_ℂ := by
  change ⟪UnitAddTorus.mFourierModeLp n
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)), g.derivative a⟫_ℂ = _
  rw [UnitAddTorus.inner_mFourierModeLp_left, phaseFourierCoeff_eq s _ n (g.derivative a)]

/-- A component of a smooth test mode acts on the top Fourier moment,
with the spatial derivative multiplier and the squared component weight. -/
theorem PhaseSobolev.inner_derivative_spatialMode_eq_moment {k : ℝ} {m₀ : ℝ≥0}
    (f g : PhaseSobolev 0 m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ)
    (φ : 𝓢(Vel 3, ℂ))
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (f.derivative a) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ⟪(f.spatialMode n).derivative a, g.derivative a⟫_ℂ =
      a.symbol n * g.moment n
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
          (SchwartzMap.conjCLM φ)) := by
  rw [f.inner_derivative_spatialMode g a n, hφ, inner_weighted_ofSchwartz_left,
    g.toDistribution_phaseFourierCoeff_derivative, two_mul]
  rfl

private theorem schwartz_toDistribution_smul (c : ℂ) (φ : 𝓢(Vel 3, ℂ)) :
    ((c • φ : 𝓢(Vel 3, ℂ)) : 𝓢'(Vel 3, ℂ)) = c • (φ : 𝓢'(Vel 3, ℂ)) :=
  map_smul (SchwartzMap.toTemperedDistributionCLM (Vel 3) ℂ) c φ

theorem phaseFourierCoeff_ofSchwartz_derivative {s k : ℝ} {m₀ : ℝ≥0}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ)
    (φ : 𝓢(Vel 3, ℂ))
    (hφ : phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.derivative none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a) =
      WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • φ) := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [f.toDistribution_phaseFourierCoeff_derivative, hφ]
  rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz, schwartz_toDistribution_smul]

local notation "S" => 𝓢(Vel 3, ℂ)

/-- The velocity test associated to one component of the weighted energy. -/
def adjointComponentTest (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) (φ : S) : S :=
  a.symbol n • SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
    (SchwartzMap.conjCLM (a.symbol n • φ))

/-- The physical test corresponding to a Fourier mode in the energy
pairing (6.3). The sum uses the zeroth derivative and the second derivatives. -/
def weightedAdjointModeTest (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (φ : S) : S :=
  adjointComponentTest m₀ k none n φ +
    ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
      adjointComponentTest m₀ k (some (.inr ij)) n φ

private theorem PhaseSobolev.inner_derivative_eq_adjointComponentTest {k : ℝ} {m₀ : ℝ≥0}
    (f g : PhaseSobolev 0 m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ⟪(f.spatialMode n).derivative a, g.derivative a⟫_ℂ =
      g.moment n (adjointComponentTest m₀ k a n φ) := by
  rw [f.inner_derivative_spatialMode_eq_moment g a n _ (
    phaseFourierCoeff_ofSchwartz_derivative f a n φ hφ)]
  exact (map_smul ((phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    (g.derivative none)).toDistribution) _ _).symm

/-- Testing the derivatives of a mode as in (6.3) is equivalent to testing
the weak equation once with the combined physical velocity test. -/
theorem PhaseSobolev.inner_energy_spatialMode_eq_moment {k : ℝ} {m₀ : ℝ≥0}
    (f g : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ⟪(f.spatialMode n).derivative none, g.derivative none⟫_ℂ +
      ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ⟪(f.spatialMode n).derivative (some (.inr ij)), g.derivative (some (.inr ij))⟫_ℂ =
      g.moment n (weightedAdjointModeTest m₀ k n φ) := by
  simp only [f.inner_derivative_eq_adjointComponentTest g _ n φ hφ]
  let L := (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    (g.derivative none)).toDistribution
  change L _ + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, L _ =
    L (weightedAdjointModeTest m₀ k n φ)
  rw [weightedAdjointModeTest, map_add, map_sum]

private def adjointComponentWeight (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) (v : Vel 3) : ℝ :=
  ‖a.symbol n‖ ^ 2 * bracket v ^ (2 * derivativeWeight m₀ k a)

private theorem adjointComponentTest_apply (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) (φ : S) (v : Vel 3) :
    adjointComponentTest m₀ k a n φ v =
      (adjointComponentWeight m₀ k a n v : ℂ) * (starRingEnd ℂ) (φ v) := by
  simp only [adjointComponentTest, smul_apply, smul_eq_mul, smulLeftCLM_bracketWeight_apply,
    SchwartzMap.conjCLM_apply, Complex.real_smul, map_mul, adjointComponentWeight,
    Complex.ofReal_mul]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

private def adjointModeWeight (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (v : Vel 3) : ℝ :=
  adjointComponentWeight m₀ k none n v +
    ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
      adjointComponentWeight m₀ k (some (.inr ij)) n v

theorem weightedAdjointModeTest_apply (m₀ : ℝ≥0) (k : ℝ)
    (n : Fin 3 → ℤ) (φ : S) (v : Vel 3) :
    weightedAdjointModeTest m₀ k n φ v =
      (adjointModeWeight m₀ k n v : ℂ) * (starRingEnd ℂ) (φ v) := by
  simp only [weightedAdjointModeTest, add_apply, sum_apply, adjointComponentTest_apply,
    adjointModeWeight, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul]

/-- The adjoint velocity test is linear over the reals. -/
def weightedAdjointModeTestₗ (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) : S →ₗ[ℝ] S where
  toFun := weightedAdjointModeTest m₀ k n
  map_add' := by
    intro φ ψ
    ext v
    simp only [weightedAdjointModeTest_apply, add_apply, map_add, mul_add]
  map_smul' := by
    intro c φ
    ext v
    simp only [weightedAdjointModeTest_apply, smul_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal, RingHom.id_apply]
    ring

@[simp]
theorem weightedAdjointModeTestₗ_apply (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (φ : S) :
    weightedAdjointModeTestₗ m₀ k n φ = weightedAdjointModeTest m₀ k n φ := rfl

/-- Summing the component tests gives the weighted conjugate of its Fourier reconstruction. -/
theorem sum_modulated_adjointComponentTest (m₀ : ℝ≥0) (k : ℝ)
    (a : SpatialDerivative) (D : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → S)
    (x : Position) :
    (∑ n ∈ D, UnitAddTorus.mFourier (-n) x • adjointComponentTest m₀ k a n (φ n)) =
      SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
        (SchwartzMap.conjCLM
          (∑ n ∈ D, UnitAddTorus.mFourier n x • ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • φ n)) := by
  ext v
  simp only [sum_apply, smul_apply, adjointComponentTest_apply, adjointComponentWeight,
    smul_eq_mul, smulLeftCLM_bracketWeight_apply, SchwartzMap.conjCLM_apply, map_sum,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← UnitAddTorus.mFourier_neg]
  ring

private theorem adjointModeWeight_pos (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (v : Vel 3) :
    0 < adjointModeWeight m₀ k n v := by
  apply add_pos_of_pos_of_nonneg
  · simp only [adjointComponentWeight, SpatialDerivative.symbol, norm_one, one_pow, one_mul]
    exact bracket_rpow_pos v _
  · exact Finset.sum_nonneg fun ij _ => mul_nonneg (sq_nonneg _) (bracket_rpow_nonneg v _)

private theorem exists_temperate_inverse_on_Icc {b : ℝ} :
    ∃ ψ : ℝ → ℝ, ψ.HasTemperateGrowth ∧ Set.EqOn ψ Inv.inv (Set.Icc 1 b) := by
  obtain ⟨χ, hχ, hcomp, hsup, hone⟩ := exists_contDiff_eqOn_one_tsupport_subset
    (isCompact_Icc (a := (1 : ℝ)) (b := b)) isOpen_Ioi
    (show Set.Icc (1 : ℝ) b ⊆ Set.Ioi 0 from fun _ hx => zero_lt_one.trans_le hx.1)
  let ψ (t : ℝ) := χ t * t⁻¹
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport χ
    · exact hχ.contDiffAt.mul (contDiffAt_id.inv (ne_of_gt (hsup ht)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ht] with x hx
      change χ x * x⁻¹ = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  refine ⟨ψ, (hcomp.mono fun x hx hz => hx (by simp [ψ, hz])).hasTemperateGrowth hψ, ?_⟩
  intro t ht
  change χ t * t⁻¹ = t⁻¹
  rw [show χ t = 1 from hone ht, one_mul]

private theorem hasTemperateGrowth_inv_adjointModeWeight (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) :
    (fun v : Vel 3 => (adjointModeWeight m₀ k n v)⁻¹).HasTemperateGrowth := by
  let C := ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
    ‖SpatialDerivative.symbol (some (.inr ij)) n‖ ^ 2
  let w (v : Vel 3) : ℝ := 1 + C * bracket v ^ (-4 * (m₀ : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : w.HasTemperateGrowth := by
    have h : (fun v : Vel 3 => bracket v ^ (-4 * (m₀ : ℝ))).HasTemperateGrowth := by
      simp_rw [bracket_rpow_eq]
      exact Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _
    exact (Function.HasTemperateGrowth.const (1 : ℝ)).add
      ((Function.HasTemperateGrowth.const C).mul h)
  have hI (v : Vel 3) : w v ∈ Set.Icc 1 (1 + C) := by
    change 1 ≤ 1 + C * bracket v ^ (-4 * (m₀ : ℝ)) ∧
      1 + C * bracket v ^ (-4 * (m₀ : ℝ)) ≤ 1 + C
    have hm : -4 * (m₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) m₀.property
    exact ⟨le_add_of_nonneg_right (mul_nonneg hC (bracket_rpow_nonneg _ _)),
      add_le_add_right (mul_le_of_le_one_right hC
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) hm)) 1⟩
  obtain ⟨ψ, hψ, hψeq⟩ := exists_temperate_inverse_on_Icc (b := 1 + C)
  have hEq (v : Vel 3) : adjointModeWeight m₀ k n v = bracket v ^ (2 * k) * w v := by
    simp only [adjointModeWeight, adjointComponentWeight, derivativeWeight, SpatialDerivative.order,
      Nat.cast_zero, Nat.cast_ofNat, mul_zero, sub_zero]
    rw [show SpatialDerivative.symbol none n = 1 from rfl]
    simp only [norm_one, one_pow, one_mul, w, C]
    rw [mul_add, mul_one]
    congr 1
    simp_rw [show 2 * (k - (m₀ : ℝ) * 2) = 2 * k + (-4 * (m₀ : ℝ)) by ring,
      Real.rpow_add (bracket_pos v)]
    rw [← Finset.sum_mul]
    ring
  have he : (fun v : Vel 3 => (adjointModeWeight m₀ k n v)⁻¹) =
      fun v => bracket v ^ (-(2 * k)) * (ψ ∘ w) v := by
    funext v
    rw [hEq, mul_inv, Function.comp_apply, hψeq (hI v)]
    simp only [Real.rpow_neg (bracket_pos v).le]
  rw [he]
  have h : (fun v : Vel 3 => bracket v ^ (-(2 * k))).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _
  exact h.mul (hψ.comp hw)

/-- The weighted adjoint test map reaches every Schwartz velocity test.
Factoring off the zeroth-order weight leaves a positive bounded multiplier. -/
theorem exists_weightedAdjointModeTest_eq (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (ψ : S) :
    ∃ φ : S, weightedAdjointModeTest m₀ k n φ = ψ := by
  let b (v : Vel 3) := (adjointModeWeight m₀ k n v)⁻¹
  have hb := hasTemperateGrowth_inv_adjointModeWeight m₀ k n
  let φ := SchwartzMap.smulLeftCLM ℂ b (SchwartzMap.conjCLM ψ)
  refine ⟨φ, ?_⟩
  ext v
  rw [weightedAdjointModeTest_apply]
  change (adjointModeWeight m₀ k n v : ℂ) * (starRingEnd ℂ)
    (SchwartzMap.smulLeftCLM ℂ b (SchwartzMap.conjCLM ψ) v) = ψ v
  rw [SchwartzMap.smulLeftCLM_apply_apply hb, Complex.real_smul, SchwartzMap.conjCLM_apply,
    map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  rw [← mul_assoc, show (adjointModeWeight m₀ k n v : ℂ) * ↑(b v) = 1 by
    rw [← Complex.ofReal_mul, show adjointModeWeight m₀ k n v * b v = 1 from
      mul_inv_cancel₀ (adjointModeWeight_pos m₀ k n v).ne', Complex.ofReal_one], one_mul]

local notation "Λ" => (Fin 3 → ℤ)
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- The sum of the physical tests pairs two phase Sobolev fields in the energy of (6.3). -/
theorem PhaseSobolev.inner_energy_eq_sum_moment {k : ℝ} {m₀ : ℝ≥0}
    (f g : PhaseSobolev 0 m₀ k) (D : Finset Λ) (φ : Λ → S)
    (hφ : ∀ n, phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none) =
      WeightedBesselPotentialSpace.ofSchwartz (φ n))
    (hD : ∀ n ∉ D, φ n = 0) :
    ⟪f.derivative none, g.derivative none⟫_ℂ +
      (∑ ij : Second,
        ⟪f.derivative (some (.inr ij)), g.derivative (some (.inr ij))⟫_ℂ) =
    ∑ n ∈ D, g.moment n (weightedAdjointModeTest m₀ k n (φ n)) := by
  have hz (a : SpatialDerivative) (n : Λ) (hn : n ∉ D) :
      phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (f.derivative a) = 0 := by
    rw [phaseFourierCoeff_ofSchwartz_derivative f a n (φ n) (hφ n), hD n hn, smul_zero]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_zero,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_zero]
  have he (a : SpatialDerivative) :
      ⟪f.derivative a, g.derivative a⟫_ℂ =
      ∑ n ∈ D, ⟪(f.spatialMode n).derivative a, g.derivative a⟫_ℂ := by
    rw [f.derivative_eq_sum_spatialMode a D (hz a), sum_inner]
  simp only [he, ← f.inner_energy_spatialMode_eq_moment g _ _ (hφ _), Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

end KineticTheory.Boltzmann.AMSY
