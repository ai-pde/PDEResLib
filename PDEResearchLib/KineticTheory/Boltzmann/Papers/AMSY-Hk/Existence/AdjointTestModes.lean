import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.JetEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.Transport
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-! # Fourier testing in the weighted energy of §7 -/

open MeasureTheory PDEResLib
open scoped NNReal InnerProductSpace SchwartzMap ContDiff PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Pairing a component of a test mode with an energy jet identifies the
corresponding pair of velocity coefficients. This applies to each of the
zeroth and second derivatives in the weighted adjoint energy. -/
theorem WeightedJet.inner_component_spatialMode {s k : ℝ} {m₀ : ℝ≥0}
    (f g : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    ⟪(f.spatialMode n).component a, g.component a⟫_ℂ =
      ⟪phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a),
        phaseFourierCoeff s (derivativeWeight m₀ k a) n (g.component a)⟫_ℂ := by
  change ⟪UnitAddTorus.mFourierModeLp n
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)), g.component a⟫_ℂ = _
  rw [UnitAddTorus.inner_mFourierModeLp_left, phaseFourierCoeff_eq s _ n (g.component a)]

/-- A component of a smooth test mode acts on the top Fourier moment,
with the spatial derivative multiplier and the squared component weight. -/
theorem WeightedJet.inner_component_spatialMode_eq_moment {k : ℝ} {m₀ : ℝ≥0}
    (f g : WeightedJet 0 m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ)
    (φ : 𝓢(Vel 3, ℂ))
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (f.component a) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ⟪(f.spatialMode n).component a, g.component a⟫_ℂ =
      a.symbol n * g.moment n
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
          (SchwartzMap.conjCLM φ)) := by
  rw [f.inner_component_spatialMode g a n, hφ, inner_weighted_ofSchwartz_left,
    g.toDistribution_phaseFourierCoeff_component, two_mul]
  rfl

/-- `((c • φ : 𝓢(Vel 3, ℂ)) : 𝓢'(Vel 3, ℂ))` equals `c • (φ : 𝓢'(Vel 3, ℂ))`. -/
private theorem schwartz_toDistribution_smul (c : ℂ) (φ : 𝓢(Vel 3, ℂ)) :
    ((c • φ : 𝓢(Vel 3, ℂ)) : 𝓢'(Vel 3, ℂ)) = c • (φ : 𝓢'(Vel 3, ℂ)) :=
  map_smul (SchwartzMap.toTemperedDistributionCLM (Vel 3) ℂ) c φ

/-- Assume `phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)` equals
`WeightedBesselPotentialSpace.ofSchwartz φ`. Then `phaseFourierCoeff s (derivativeWeight m₀ k a) n
(f.component a)` equals `WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • φ)`. -/
theorem phaseFourierCoeff_ofSchwartz_derivative {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ)
    (φ : 𝓢(Vel 3, ℂ))
    (hφ : phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a) =
      WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • φ) := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [f.toDistribution_phaseFourierCoeff_component, hφ]
  rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz, schwartz_toDistribution_smul]

/-- Complex Schwartz functions on `Vel 3`. -/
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

/-- Assume `phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none)` equals
`WeightedBesselPotentialSpace.ofSchwartz φ`. Then `⟪(f.spatialMode n).component a, g.component
a⟫_ℂ` equals `g.moment n (adjointComponentTest m₀ k a n φ)`. -/
private theorem WeightedJet.inner_component_eq_adjointComponentTest {k : ℝ} {m₀ : ℝ≥0}
    (f g : WeightedJet 0 m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ⟪(f.spatialMode n).component a, g.component a⟫_ℂ =
      g.moment n (adjointComponentTest m₀ k a n φ) := by
  rw [f.inner_component_spatialMode_eq_moment g a n _ (
    phaseFourierCoeff_ofSchwartz_derivative f a n φ hφ)]
  exact (map_smul ((phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    (g.component none)).toDistribution) _ _).symm

/-- Testing the derivatives of a mode as in (6.3) is equivalent to testing
the weak equation once with the combined physical velocity test. -/
theorem WeightedJet.inner_energy_spatialMode_eq_moment {k : ℝ} {m₀ : ℝ≥0}
    (f g : WeightedJet 0 m₀ k) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ⟪(f.spatialMode n).component none, g.component none⟫_ℂ +
      ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ⟪(f.spatialMode n).component (some (.inr ij)), g.component (some (.inr ij))⟫_ℂ =
      g.moment n (weightedAdjointModeTest m₀ k n φ) := by
  simp only [f.inner_component_eq_adjointComponentTest g _ n φ hφ]
  let L := (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    (g.component none)).toDistribution
  change L _ + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, L _ =
    L (weightedAdjointModeTest m₀ k n φ)
  rw [weightedAdjointModeTest, map_add, map_sum]

/-- The squared Fourier derivative symbol times the squared velocity weight of the component. -/
private def adjointComponentWeight (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) (v : Vel 3) : ℝ :=
  ‖a.symbol n‖ ^ 2 * bracket v ^ (2 * derivativeWeight m₀ k a)

/-- `adjointComponentTest m₀ k a n φ v` equals `(adjointComponentWeight m₀ k a n v : ℂ) *
(starRingEnd ℂ) (φ v)`. -/
private theorem adjointComponentTest_apply (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) (φ : S) (v : Vel 3) :
    adjointComponentTest m₀ k a n φ v =
      (adjointComponentWeight m₀ k a n v : ℂ) * (starRingEnd ℂ) (φ v) := by
  simp only [adjointComponentTest, smul_apply, smul_eq_mul, smulLeftCLM_bracketWeight_apply,
    SchwartzMap.conjCLM_apply, Complex.real_smul, map_mul, adjointComponentWeight,
    Complex.ofReal_mul]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- The combined velocity weight of the adjoint jet components at spatial frequency `n`. -/
private def adjointModeWeight (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (v : Vel 3) : ℝ :=
  adjointComponentWeight m₀ k none n v +
    ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
      adjointComponentWeight m₀ k (some (.inr ij)) n v

/-- `weightedAdjointModeTest m₀ k n φ v` equals `(adjointModeWeight m₀ k n v : ℂ) * (starRingEnd
ℂ) (φ v)`. -/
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

/-- `weightedAdjointModeTestₗ m₀ k n φ` equals `weightedAdjointModeTest m₀ k n φ`. -/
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

/-- `adjointModeWeight m₀ k n v` is positive. -/
private theorem adjointModeWeight_pos (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (v : Vel 3) :
    0 < adjointModeWeight m₀ k n v := by
  apply add_pos_of_pos_of_nonneg
  · simp only [adjointComponentWeight, SpatialDerivative.symbol, norm_one, one_pow, one_mul]
    exact bracket_rpow_pos v _
  · exact Finset.sum_nonneg fun ij _ => mul_nonneg (sq_nonneg _) (bracket_rpow_nonneg v _)

/-- `adjointModeWeight m₀ k n` is of differentiability order `↑(⊤ : ℕ∞)`. -/
private theorem contDiff_adjointModeWeight (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (adjointModeWeight m₀ k n) := by
  have hc (a : SpatialDerivative) : ContDiff ℝ (↑(⊤ : ℕ∞)) (adjointComponentWeight m₀ k a n) :=
    contDiff_const.mul (contDiff_bracket_rpow _)
  unfold adjointModeWeight
  exact (hc none).add (ContDiff.sum fun ij _ => hc (some (.inr ij)))

/-- Arbitrary compactly supported separated velocity tests can be used in
the weak equation after testing the adjoint in the paper's weighted energy. -/
theorem exists_weightedAdjointModeTest_eq_of_hasCompactSupport (m₀ : ℝ≥0) (k : ℝ)
    (n : Fin 3 → ℤ) (ψ : S) (hψ : HasCompactSupport ψ) :
    ∃ φ : S, HasCompactSupport φ ∧ weightedAdjointModeTest m₀ k n φ = ψ := by
  let w (v : Vel 3) := (adjointModeWeight m₀ k n v : ℂ)
  have hw (v : Vel 3) : w v ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (adjointModeWeight_pos m₀ k n v).ne'
  have hInv : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun v => 1 / adjointModeWeight m₀ k n v) :=
    contDiff_const.div (contDiff_adjointModeWeight m₀ k n)
      (fun v => (adjointModeWeight_pos m₀ k n v).ne')
  let u (v : Vel 3) := SchwartzMap.conjCLM ψ v / w v
  have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u := by
    have hC := Complex.ofRealCLM.contDiff.comp hInv
    simpa only [u, w, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_inv, one_div, div_eq_mul_inv, one_mul] using
      ((SchwartzMap.conjCLM ψ).smooth ⊤).mul hC
  have huc : HasCompactSupport u := by
    apply hψ.mono
    intro v hv hz
    exact hv (by simp [u, SchwartzMap.conjCLM_apply, hz])
  let φ := huc.toSchwartzMap hu
  refine ⟨φ, huc, ?_⟩
  ext v
  rw [weightedAdjointModeTest_apply]
  change w v * (starRingEnd ℂ) (SchwartzMap.conjCLM ψ v / w v) = ψ v
  rw [SchwartzMap.conjCLM_apply, map_div₀, starRingEnd_self_apply]
  rw [show (starRingEnd ℂ) (w v) = w v by exact Complex.conj_ofReal _]
  exact mul_div_cancel₀ _ (hw v)

/-- There exists `ψ : ℝ → ℝ` such that `ψ.HasTemperateGrowth` and `ψ` agrees with `Inv.inv` on
`Set.Icc 1 b`. -/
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

/-- The reciprocal of the adjoint mode weight has temperate growth in velocity. -/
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

/-- Transport cancels in the real weighted adjoint energy for each
Schwartz Fourier coefficient. -/
theorem WeightedJet.re_moment_transport_weightedAdjointModeTest {k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet 0 m₀ k) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    (f.moment n (transportTest n (weightedAdjointModeTest m₀ k n φ))).re = 0 := by
  let T := transportTest n (weightedAdjointModeTest m₀ k n φ)
  have hI : Integrable (fun v => T v * φ v) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) T φ).integrable
  change (f.moment n T).re = 0
  rw [WeightedJet.moment, hφ, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  change (∫ v, T v * φ v).re = 0
  have he := integral_re hI
  change (∫ v, (T v * φ v).re) = (∫ v, T v * φ v).re at he
  rw [← he]
  trans ∫ _ : Vel 3, (0 : ℝ)
  · apply integral_congr_ae (ae_of_all _ fun v => ?_)
    change (transportTest n (weightedAdjointModeTest m₀ k n φ) v * φ v).re = 0
    rw [transportTest_eq_transportSchwartz, transportSchwartz_apply,
      weightedAdjointModeTest_apply]
    have he : transportSymbol n v * ((adjointModeWeight m₀ k n v : ℂ) *
        (starRingEnd ℂ) (φ v)) * φ v =
        transportSymbol n v * ((adjointModeWeight m₀ k n v : ℂ) *
          (φ v * (starRingEnd ℂ) (φ v))) := by ring
    rw [he, Complex.mul_conj, ← Complex.ofReal_mul, transportSymbol]
    simp [Complex.mul_re]
  · simp

/-- The viscous energy contribution of a single derivative component at one spatial frequency. -/
private def modeComponentViscousEnergy (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) (φ : S) : ℝ :=
  ‖a.symbol n‖ ^ 2 *
    ‖(WeightedBesselPotentialSpace.ofSchwartz φ :
      WeightedBesselPotentialSpace (Vel 3) ℂ 1 (derivativeWeight m₀ (k + 3 * m₀) a) 2)‖ ^ 2

/-- If `1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam`, then `modeComponentViscousEnergy m₀ k a
n φ` is bounded above by `(∫ v, φ v * viscosityTest m₀ lam (adjointComponentTest m₀ k a n φ)
v).re`. -/
private theorem modeComponentViscousEnergy_le {m₀ : ℝ≥0} {k lam : ℝ}
    (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S)
    (hLambda : 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam) :
    modeComponentViscousEnergy m₀ k a n φ ≤
      (∫ v, φ v * viscosityTest m₀ lam (adjointComponentTest m₀ k a n φ) v).re := by
  let w := derivativeWeight m₀ k a
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM φ)
  let c := ‖a.symbol n‖ ^ 2
  have he : adjointComponentTest m₀ k a n φ = (c : ℂ) • ψ := by
    ext v
    simp only [adjointComponentTest_apply, adjointComponentWeight, Complex.ofReal_mul, smul_apply,
      smul_eq_mul, ψ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      SchwartzMap.conjCLM_apply, bracketWeight_eq, ← mul_assoc]
    rfl
  have hV := (viscosityTestCLM m₀ lam).map_smul (c : ℂ) ψ
  simp only [viscosityTestCLM_apply] at hV
  rw [he, hV]
  have hm : (∫ v, φ v * ((c : ℂ) • viscosityTest m₀ lam ψ) v) =
      (c : ℂ) * ∫ v, φ v * viscosityTest m₀ lam ψ v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun _ => ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hw : derivativeWeight m₀ (k + 3 * m₀) a = w + 3 * m₀ := by
    unfold w derivativeWeight
    ring
  unfold modeComponentViscousEnergy
  rw [hw]
  exact mul_le_mul_of_nonneg_left (norm_sq_weighted_bessel_one_le_viscosityTest _ _ _ _ hLambda)
    (sq_nonneg _)

/-- The viscous energy of a smooth mode, using the derivative components
of the paper's norm. -/
def modeViscousEnergy (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) (φ : S) : ℝ :=
  modeComponentViscousEnergy m₀ k none n φ +
    ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
      modeComponentViscousEnergy m₀ k (some (.inr ij)) n φ

/-- Assume `phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)` equals
`WeightedBesselPotentialSpace.ofSchwartz φ`. Then the squared norm of `(f.spatialMode n).component
a` equals `‖a.symbol n‖ ^ 2 * ‖(WeightedBesselPotentialSpace.ofSchwartz φ :
WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2)‖ ^ 2`. -/
private theorem norm_sq_spatialMode_component_ofSchwartz {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    ‖(f.spatialMode n).component a‖ ^ 2 = ‖a.symbol n‖ ^ 2 *
      ‖(WeightedBesselPotentialSpace.ofSchwartz φ :
        WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2)‖ ^ 2 := by
  change ‖UnitAddTorus.mFourierModeLp n
    (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a))‖ ^ 2 = _
  rw [LinearIsometry.norm_map, phaseFourierCoeff_ofSchwartz_derivative f a n φ hφ]
  have he : (WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • φ) :
      WeightedBesselPotentialSpace (Vel 3) ℂ s (derivativeWeight m₀ k a) 2) =
      a.symbol n • WeightedBesselPotentialSpace.ofSchwartz φ := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_smul, schwartz_toDistribution_smul]
  rw [he, norm_smul, mul_pow]

/-- The Fourier expression in the adjoint lower bound is the viscous jet
energy (6.3) of the mode. -/
theorem WeightedJet.modeViscousEnergy_eq_spatialMode_energy {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet 1 m₀ (k + 3 * m₀)) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ) :
    modeViscousEnergy m₀ k n φ = (f.spatialMode n).energy := by
  unfold modeViscousEnergy modeComponentViscousEnergy WeightedJet.energy
  simp only [norm_sq_spatialMode_component_ofSchwartz f _ n φ hφ]

/-- The viscous contribution to the weighted adjoint lower bound, for one
Schwartz Fourier mode. -/
theorem WeightedJet.modeViscousEnergy_le_re_moment {m₀ : ℝ≥0} {k lam : ℝ}
    (f : WeightedJet 0 m₀ k) (n : Fin 3 → ℤ) (φ : S)
    (hφ : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz φ)
    (hLambda : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam) :
    modeViscousEnergy m₀ k n φ ≤
      (f.moment n (viscosityTest m₀ lam (weightedAdjointModeTest m₀ k n φ))).re := by
  let L := (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    (f.component none)).toDistribution.comp (viscosityTestCLM m₀ lam)
  have h (a : SpatialDerivative) :
      modeComponentViscousEnergy m₀ k a n φ ≤ (L (adjointComponentTest m₀ k a n φ)).re := by
    change _ ≤ (((phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
      (f.component none)).toDistribution) (viscosityTestCLM m₀ lam _)).re
    rw [hφ, WeightedBesselPotentialSpace.toDistribution_ofSchwartz, viscosityTestCLM_apply]
    have hEq (ψ : S) : ((φ : 𝓢'(Vel 3, ℂ)) ψ) = ∫ v, φ v * ψ v :=
      integral_congr_ae (ae_of_all _ fun v => mul_comm (ψ v) (φ v))
    rw [hEq]
    exact modeComponentViscousEnergy_le a n φ (hLambda a)
  rw [← viscosityTestCLM_apply]
  change _ ≤ (L (weightedAdjointModeTest m₀ k n φ)).re
  rw [weightedAdjointModeTest, map_add, map_sum, Complex.add_re, Complex.re_sum, modeViscousEnergy]
  exact add_le_add (h none) (Finset.sum_le_sum fun ij _ => h (some (.inr ij)))

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- If `∀ n ∉ D, phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a) = 0`, then the
squared norm of `f.component a` expands as the sum `∑ n ∈ D, ‖(f.spatialMode n).component a‖ ^ 2`.
-/
private theorem WeightedJet.norm_sq_component_eq_sum_spatialMode {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (D : Finset Λ)
    (hD : ∀ n ∉ D, phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a) = 0) :
    ‖f.component a‖ ^ 2 = ∑ n ∈ D, ‖(f.spatialMode n).component a‖ ^ 2 := by
  have hp : HasSum (fun n => ‖phaseFourierCoeff s (derivativeWeight m₀ k a)
      n (f.component a)‖ ^ 2) (‖f.component a‖ ^ 2) := by
    simpa only [phaseFourierCoeff_eq] using
      UnitAddTorus.hasSum_sq_norm_mFourierCoeff (f.component a)
  rw [← hp.tsum_eq, tsum_eq_sum (s := D)]
  · apply Finset.sum_congr rfl
    intro n _
    change _ = ‖UnitAddTorus.mFourierModeLp n
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a))‖ ^ 2
    rw [LinearIsometry.norm_map]
  · intro n hn
    simp only [hD n hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- On the finite Fourier tests the viscous energies in (7.5) add up to
the full viscous jet energy. -/
theorem WeightedJet.energy_eq_sum_modeViscousEnergy {k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet 1 m₀ (k + 3 * m₀)) (D : Finset Λ) (φ : Λ → S)
    (hφ : ∀ n, phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n
      (f.component none) = WeightedBesselPotentialSpace.ofSchwartz (φ n))
    (hD : ∀ n ∉ D, φ n = 0) :
    f.energy = ∑ n ∈ D, modeViscousEnergy m₀ k n (φ n) := by
  have hz (a : SpatialDerivative) (n : Λ) (hn : n ∉ D) :
      phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) a) n (f.component a) = 0 := by
    rw [phaseFourierCoeff_ofSchwartz_derivative f a n (φ n) (hφ n), hD n hn, smul_zero]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_zero,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_zero]
  simp only [f.modeViscousEnergy_eq_spatialMode_energy _ _ (hφ _), WeightedJet.energy,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (f.norm_sq_component_eq_sum_spatialMode none D (hz none)) ?_
  calc
    _ = ∑ ij : Second, ∑ n ∈ D, ‖(f.spatialMode n).component (some (.inr ij))‖ ^ 2 :=
      Finset.sum_congr rfl fun ij _ =>
        f.norm_sq_component_eq_sum_spatialMode (some (.inr ij)) D (hz (some (.inr ij)))
    _ = _ := Finset.sum_comm

/-- The sum of the physical tests pairs two jets in the energy of (6.3). -/
theorem WeightedJet.inner_energy_eq_sum_moment {k : ℝ} {m₀ : ℝ≥0}
    (f g : WeightedJet 0 m₀ k) (D : Finset Λ) (φ : Λ → S)
    (hφ : ∀ n, phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none) =
      WeightedBesselPotentialSpace.ofSchwartz (φ n))
    (hD : ∀ n ∉ D, φ n = 0) :
    ⟪f.component none, g.component none⟫_ℂ +
      (∑ ij : Second,
        ⟪f.component (some (.inr ij)), g.component (some (.inr ij))⟫_ℂ) =
    ∑ n ∈ D, g.moment n (weightedAdjointModeTest m₀ k n (φ n)) := by
  have hz (a : SpatialDerivative) (n : Λ) (hn : n ∉ D) :
      phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (f.component a) = 0 := by
    rw [phaseFourierCoeff_ofSchwartz_derivative f a n (φ n) (hφ n), hD n hn, smul_zero]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_zero,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_zero]
  have he (a : SpatialDerivative) :
      ⟪f.component a, g.component a⟫_ℂ =
      ∑ n ∈ D, ⟪(f.spatialMode n).component a, g.component a⟫_ℂ := by
    rw [f.component_eq_sum_spatialMode a D (hz a), sum_inner]
  simp only [he, ← f.inner_energy_spatialMode_eq_moment g _ _ (hφ _), Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- The time contribution of the smooth adjoint tests gives the
derivative of half the energy appearing in (7.6). -/
theorem hasDerivAt_half_energy_eq_sum_adjoint_moment {k t : ℝ} {m₀ : ℝ≥0}
    (f : ℝ → WeightedJet 0 m₀ k) (g : WeightedJet 0 m₀ k)
    (D : Finset Λ) (φ : Λ → S)
    (hφ : ∀ n, phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (g.component none) =
      WeightedBesselPotentialSpace.ofSchwartz (φ n))
    (hD : ∀ n ∉ D, φ n = 0)
    (h₀ : HasDerivAt (fun τ => (f τ).component none) (g.component none) t)
    (h₂ : ∀ ij : Second,
      HasDerivAt (fun τ => (f τ).component (some (.inr ij)))
        (g.component (some (.inr ij))) t) :
    HasDerivAt (fun τ => (f τ).energy / 2)
      (∑ n ∈ D, ((f t).moment n (weightedAdjointModeTest m₀ k n (φ n))).re) t := by
  have hd := hasDerivAt_half_jetEnergy (fun a => g.component a) h₀ h₂
  have he := congrArg Complex.re (g.inner_energy_eq_sum_moment (f t) D φ hφ hD)
  simp only [Complex.add_re, Complex.re_sum] at he
  have hre (a : SpatialDerivative) :
      (⟪g.component a, (f t).component a⟫_ℂ).re =
        (⟪(f t).component a, g.component a⟫_ℂ).re := by
    simpa only [Complex.conj_re] using
      (congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (g.component a) ((f t).component a))).symm
  simpa only [hre, ← he] using hd

end KineticTheory.Boltzmann.AMSY
