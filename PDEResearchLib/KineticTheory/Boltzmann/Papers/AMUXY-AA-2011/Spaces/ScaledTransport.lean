import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ComponentScaling
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.PhaseBilinearExtension
/-! # Quasi-skew transport for the positive combination of derivative energies -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "A" => PhaseMultiIndex 3 3
local notation "X" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
local notation "B" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
/-- Cancellation of the leading transport term holds in each fixed-weight
derivative coordinate. The coordinate changes only by its commutator. -/
private theorem abs_inner_fixedTransportComponent_le {n : ℕ} {ℓ : ℝ}
    (u : TransportSpace n n (fun _ => ℓ)) (a : Ix (derivativeOrders n n)) :
    let ht : IsTransportWeight (fun _ => ℓ) := ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩
    |⟪(spatialTransport ht u).components a, (transportToEnergy u).components a⟫| ≤
      3 * (n : ℝ) * ‖transportToEnergy u‖ ^ 2 := by
  intro ht
  let v := transportToEnergy u
  let D := transportComponentRepresentative u
  let L (i : Fin 3) (z : Phase) := bracket z.2 ^ ℓ * z.2 i * D (a.val + X i) z
  let R (i : Fin 3) (z : Phase) := bracket z.2 ^ ℓ * (a.val (.inr i) : ℝ) *
    phaseComponentRepresentative (w ∘ fun _ => ℓ) v.components (a.val - B i + X i) z
  let f : Phase → ℝ := v.components a
  have hf : MemLp f 2 volume := Lp.memLp _
  have hL (i : Fin 3) : MemLp (L i) 2 volume :=
    (transport_leading_estimate u a.property i (ht.spatial a.val i)).1
  have hR (i : Fin 3) :=
    transport_commutator_estimate v a.property i (ht.commutator a.val i)
  have hRnorm (i : Fin 3) : ((eLpNorm (R i) 2 volume).toReal) ≤ n * ‖v‖ := by
    have hfin : (n : ℝ≥0∞) * ‖v‖ₑ ≠ ⊤ := ENNReal.mul_ne_top (by simp) enorm_ne_top
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_enorm] using
      ENNReal.toReal_mono hfin (hR i).2
  have hEq : f =ᵐ[volume] fun z => bracket z.2 ^ ℓ * D a.val z := by
    filter_upwards [transportToEnergy_partials u a] with z hz
    change v.components a z = _
    rw [← phaseWeight_mul_componentRepresentative _ v.components a z, hz]
    rfl
  have hLzero (i : Fin 3) : (∫ z, L i z * f z) = 0 := by
    calc
      _ = ∫ z, L i z * (bracket z.2 ^ ℓ * D a.val z) :=
        integral_congr_ae (hEq.mono fun z hz => congrArg (L i z * ·) hz)
      _ = _ := integral_transport_leading_mul_eq_zero ht u a.property i
  have hcomm (i : Fin 3) : (fun z => bracket z.2 ^ ℓ * (a.val (.inr i) : ℝ) *
      D (a.val - B i + X i) z) =ᵐ[volume] R i := by
    by_cases hi : a.val (.inr i) = 0
    · exact ae_of_all _ fun z => by simp [R, hi]
    · exact (transportToEnergy_partials u
        ⟨_, transport_commutator_mem_derivativeOrders a.property hi⟩).symm.mono fun z hz =>
          congrArg (bracket z.2 ^ ℓ * (a.val (.inr i) : ℝ) * ·) hz
  have hT : (fun z : Phase => (spatialTransport ht u).components a z) =ᵐ[volume]
      fun z => ∑ i : Fin 3, (L i z + R i z) := by
    filter_upwards [spatialTransport_components ht u a, ae_all_iff.mpr hcomm] with z hz h
    rw [hz]
    simp only [transportDerivatives, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_add, mul_assoc, L, D] using
      congrArg (bracket z.2 ^ ℓ * (z.2 i * D (a.val + X i) z) + ·) (h i)
  have hInner : inner ℝ ((spatialTransport ht u).components a) (v.components a) =
      ∑ i, ∫ z, R i z * f z := by
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ z, ∑ i, (L i z * f z + R i z * f z) := by
        refine integral_congr_ae (hT.mono fun z hz => ?_)
        change (spatialTransport ht u).components a z = ∑ i, (L i z + R i z) at hz
        change inner ℝ ((spatialTransport ht u).components a z) (f z) =
          ∑ i, (L i z * f z + R i z * f z)
        rw [Real.inner_apply, hz, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        have hInt := integral_finsetSum (Finset.univ : Finset (Fin 3))
          (f := fun (i : Fin 3) (z : Phase) => L i z * f z + R i z * f z)
          (fun i _ => ((hL i).integrable_mul hf).add ((hR i).1.integrable_mul hf))
        refine hInt.trans (Finset.sum_congr rfl fun i _ => ?_)
        have hAdd := integral_add ((hL i).integrable_mul hf) ((hR i).1.integrable_mul hf)
        change (∫ z, L i z * f z + R i z * f z) =
          (∫ z, L i z * f z) + (∫ z, R i z * f z) at hAdd
        rw [hAdd, hLzero i, zero_add]
  have hNorm : (eLpNorm f 2 volume).toReal ≤ ‖v‖ := by
    rw [← Lp.norm_def]
    exact PiLp.norm_apply_le v.components a
  rw [hInner]
  calc
    _ ≤ ∑ i : Fin 3, |∫ z, R i z * f z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ((n : ℝ) * ‖v‖) * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (L2Convergence.abs_integral_mul_le (hR i).1 hf).trans
        (mul_le_mul (hRnorm i) hNorm ENNReal.toReal_nonneg (by positivity))
    _ = _ := by simp [nsmul_eq_mul, v]; ring
/-- Polarize the scaled transport diagonal in the pivot norm. -/
private theorem abs_scaledTransport_symmetric_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j T : V →L[ℝ] H} (hj : Function.Injective j)
    {C : ℝ} (hC : ∀ v, |⟪T v, j v⟫| ≤ C * ‖j v‖ ^ 2) (v u : V) :
    |⟪T v, j u⟫ + ⟪T u, j v⟫| ≤ 2 * C * ‖j v‖ * ‖j u‖ := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hu : u = 0
  · simp [hu]
  have hNonzero (a : V) (ha : a ≠ 0) : ‖j a‖ ≠ 0 :=
    fun h => ha (hj ((norm_eq_zero.mp h).trans (map_zero j).symm))
  have hv₀ := hNonzero v hv
  have hu₀ := hNonzero u hu
  let v₁ := ‖j v‖⁻¹ • v
  let u₁ := ‖j u‖⁻¹ • u
  have hnV : ‖j v₁‖ = 1 := by simp [v₁, norm_smul, hv₀]
  have hnU : ‖j u₁‖ = 1 := by simp [u₁, norm_smul, hu₀]
  have hp : ‖j (v₁ + u₁)‖ ^ 2 + ‖j (v₁ - u₁)‖ ^ 2 = 4 := by
    rw [map_add, map_sub, parallelogram_law_with_norm ℝ, hnV, hnU]
    norm_num
  have he : 2 * (⟪T v₁, j u₁⟫ + ⟪T u₁, j v₁⟫) =
      ⟪T (v₁ + u₁), j (v₁ + u₁)⟫ - ⟪T (v₁ - u₁), j (v₁ - u₁)⟫ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hb := (abs_sub _ _).trans (add_le_add (hC (v₁ + u₁)) (hC (v₁ - u₁)))
  rw [← he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← mul_add, hp] at hb
  have hb' : |⟪T v₁, j u₁⟫ + ⟪T u₁, j v₁⟫| ≤ 2 * C := by linarith
  have hV : ‖j v‖ • v₁ = v := by simp [v₁, smul_smul, hv₀]
  have hU : ‖j u‖ • u₁ = u := by simp [u₁, smul_smul, hu₀]
  conv_lhs => rw [← hV, ← hU]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [show ‖j u‖ * (‖j v‖ * ⟪T v₁, j u₁⟫) + ‖j v‖ * (‖j u‖ * ⟪T u₁, j v₁⟫) =
      (‖j v‖ * ‖j u‖) * (⟪T v₁, j u₁⟫ + ⟪T u₁, j v₁⟫) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖j v‖ * ‖j u‖)]
  exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring)
/-- The auxiliary test inclusion enjoys the same transport cancellation
with arbitrary positive coefficients in the fixed-weight derivative sum. -/
theorem exists_scaledFixedTransportForm (n : ℕ) (ℓ s γ : ℝ) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    let H' := PhaseSobolevSpace (derivativeOrders n n) (scalePhaseWeight c hc (fun _ => w ℓ))
    let j := (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ)
    let T := (scaleEnergy c hc).comp (fixedTransport n ℓ s γ)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ σ : FixedTest n ℓ s γ →L[ℝ] H' →L[ℝ] ℝ,
      (∀ v, |σ v (j v)| ≤ C₀ * ‖j v‖ ^ 2) ∧
      ∀ v u, -σ v (j u) = ⟪T u, j v⟫ := by
  intro H' j T
  let E : FixedEnergy n ℓ ≃L[ℝ] H' := scaleEnergyEquiv c hc
  let C := (∑ a : Ix (derivativeOrders n n), c a.val ^ 2) * (3 * (n : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  let M := C * ‖E.symm.toContinuousLinearMap‖ ^ 2
  have hM : 0 ≤ M := by unfold M; positivity
  have hd (v : FixedTest n ℓ s γ) : |⟪T v, j v⟫| ≤ M * ‖j v‖ ^ 2 := by
    let U := energyRestriction
      (I := derivativeOrders (n + 1) (n + 1)) (J := derivativeOrders (n + 1) (n + 1))
      (p := fun _ => ℓ + 1) (q := fun _ => ℓ + fixedTestShift s γ)
      (fun _ h => h) (fun _ _ => add_le_add_right (le_max_left _ _) ℓ) v
    let u := regularizedToTransport n n (fun _ => ℓ) U
    let ht : IsTransportWeight (fun _ => ℓ) := ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩
    have hv : transportToEnergy u = fixedTestToEnergy n ℓ s γ v := by
      rw [transportToEnergy_regularizedToTransport]
      apply PhaseSobolevSpace.ext_ae
      refine ((regularizedToEnergy_representative U).trans ?_).trans
        (fixedTestToEnergy_representative n ℓ s γ v).symm
      exact energyRestriction_representative _ _ v
    have hT : spatialTransport ht u = fixedTransport n ℓ s γ v := rfl
    let f := fixedTestToEnergy n ℓ s γ v
    have hBound : |⟪T v, j v⟫| ≤ C * ‖f‖ ^ 2 := by
      change |inner ℝ (T v).components (j v).components| ≤ _
      rw [PiLp.inner_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ a : Ix (derivativeOrders n n), c a.val ^ 2 * (3 * (n : ℝ) * ‖f‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro a _
          change |inner ℝ ((scaleEnergy c hc (fixedTransport n ℓ s γ v)).components a)
            ((scaleEnergy c hc f).components a)| ≤ _
          rw [scaleEnergy_component, scaleEnergy_component, real_inner_smul_left,
            real_inner_smul_right, ← mul_assoc, ← pow_two, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [hT, hv, ht, f] using abs_inner_fixedTransportComponent_le u a)
            (sq_nonneg _)
        _ = _ := by rw [← Finset.sum_mul]; unfold C; ring
    have hInv : ‖f‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖j v‖ := by
      have h := E.symm.toContinuousLinearMap.le_opNorm (j v)
      change ‖E.symm (E f)‖ ≤ _ at h
      rwa [E.symm_apply_apply] at h
    exact hBound.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hInv 2) hC).trans_eq (by
        rw [mul_pow, ← mul_assoc]))
  let V := FixedTest n ℓ s γ
  let F : V →L[ℝ] H' →L[ℝ] ℝ := (innerSL ℝ).comp T
  let R : V →L[ℝ] V →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ V H' ℝ).flip j).comp F
  let R₂ := R + R.flip
  have hR (v u : V) : R₂ v u = ⟪T v, j u⟫ + ⟪T u, j v⟫ := rfl
  have hj : Function.Injective j := E.injective.comp (fixedTestToEnergy_injective n ℓ s γ)
  have hjDense : DenseRange j :=
    E.surjective.denseRange.comp (denseRange_fixedTestToEnergy n ℓ s γ) E.continuous
  obtain ⟨B₀, _, hB⟩ := exists_extend_phaseCoreBilinear j.toLinearMap j.toLinearMap hjDense hjDense
    (LinearMap.mk₂ ℝ (fun v u => R₂ v u)
      (fun _ _ _ => by simp only [map_add, add_apply])
      (fun _ _ _ => by simp only [map_smul, smul_apply])
      (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _))
    (show 0 ≤ 2 * M by positivity) (fun v u => by
      change ‖R₂ v u‖ ≤ _
      rw [hR, Real.norm_eq_abs]
      exact abs_scaledTransport_symmetric_le hj hd v u)
  let σ := F - B₀.comp j
  have hσ (v u : V) : -σ v (j u) = ⟪T u, j v⟫ := by
    change -(⟪T v, j u⟫ - B₀ (j v) (j u)) = _
    have he : B₀ (j v) (j u) = R₂ v u := hB v u
    rw [he, hR]
    ring
  refine ⟨M, hM, σ, fun v => ?_, hσ⟩
  have he : σ v (j v) = -⟪T v, j v⟫ := by linarith [hσ v v]
  rw [he, abs_neg]
  exact hd v
end KineticTheory.Boltzmann.AMUXY.AA
