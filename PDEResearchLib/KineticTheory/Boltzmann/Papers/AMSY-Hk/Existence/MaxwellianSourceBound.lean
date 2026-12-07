import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension

/-! # The angular coefficient of the Maxwellian source on spatial modes -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Complex Schwartz functions on `V`. -/
local notation "Sℂ" => 𝓢(V, ℂ)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- The weighted embedding of Schwartz functions into the velocity Lebesgue space. -/
local notation "j" => weightedSchwartzToLp (E := V)
/-- Local notation for `(WeightedBesselPotentialSpace.ofSchwartz φ : H 0 w 2)`. -/
local notation "J[" w "," φ "]" => (WeightedBesselPotentialSpace.ofSchwartz φ : H 0 w 2)

/-- The norm of `J[w, cS f]` equals the norm of `j w 2 f`. -/
private theorem norm_orderZero_ofReal (w : ℝ) (f : S) :
    ‖J[w, cS f]‖ = ‖j w 2 f‖ := by
  rw [← toReal_enorm, WeightedBesselPotentialSpace.enorm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz, BesselPotentialSpace.enorm_ofSchwartz_zero,
    norm_weightedSchwartzToLp]
  congr 1
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun v => ?_)
  rw [smulLeftCLM_bracketWeight_apply, Complex.real_smul,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_mul,
    Complex.norm_real]

/-- The norm of `j a 2 (weightedSchwartzCLM b h)` equals the norm of `j (a + b) 2 h`. -/
private theorem norm_weightedSchwartzToLp_shift (a b : ℝ) (h : S) :
    ‖j a 2 (weightedSchwartzCLM b h)‖ = ‖j (a + b) 2 h‖ := by
  simp only [norm_weightedSchwartzToLp, weightedSchwartzCLM_apply, ← mul_assoc,
    ← Real.rpow_add (bracket_pos _)]

/-- The real part of the Schwartz test for index zero and its imaginary part otherwise. -/
private def velocityPart (i : Fin 2) (φ : Sℂ) : S :=
  if i = 0 then φ.postcompCLM Complex.reCLM else φ.postcompCLM Complex.imCLM

/-- The norm of `j r 2 (velocityPart i φ)` is bounded above by the norm of `J[r, φ]`. -/
private theorem norm_velocityPart (r : ℝ) (i : Fin 2) (φ : Sℂ) :
    ‖j r 2 (velocityPart i φ)‖ ≤ ‖J[r, φ]‖ := by
  rw [← norm_orderZero_ofReal]
  by_cases hi : i = 0
  · simpa only [velocityPart, hi, if_true] using (norm_ofSchwartz_real_imag_le 0 r φ).1
  · simpa only [velocityPart, hi, if_false] using (norm_ofSchwartz_real_imag_le 0 r φ).2

/-- The complex Fourier source has the same angular coefficient as the
real estimate, up to the four real/imaginary pairings. -/
theorem exists_norm_Maxwellian_mode_le {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 + γ / 2 + 2 * s < w) :
    let μ := cS (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : Sℂ,
      ‖weightedCollisionFourierTest K w f μ h‖ ≤
        (4 * (partnerAngularMoment K γ w).toReal * ‖J[w + γ / 2, f]‖ +
          C * ‖J[w, f]‖) * ‖J[w + γ / 2, h]‖ := by
  intro μ
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hM₀ : velocityPart 0 μ = M := by
    ext v
    simp [μ, M, velocityPart, SchwartzMap.postcompCLM_apply]
  have hM₁ : velocityPart 1 μ = 0 := by
    ext v
    simp [μ, velocityPart, SchwartzMap.postcompCLM_apply]
  obtain ⟨D, hD, hB⟩ := exists_norm_maxwellian_collision_schwartz_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨L, hL⟩ := exists_weighted_schwartzCollision_trilinear
    hK hfwd hs₀ hs hγ (show 0 ≤ w by linarith) hkin
  let P := (partnerAngularMoment K γ w).toReal
  refine ⟨4 * D, by positivity, fun f h => ?_⟩
  let Z (i l : Fin 2) :=
    weakCollision K (velocityPart i f) M
      (cS (weightedSchwartzCLM w (weightedSchwartzCLM w (velocityPart l h))))
  have hz (i l : Fin 2) : ‖Z i l‖ ≤
      (P * ‖J[w + γ / 2, f]‖ + D * ‖J[w, f]‖) * ‖J[w + γ / 2, h]‖ := by
    have hb := hB (velocityPart i f) (weightedSchwartzCLM w (velocityPart l h))
    rw [norm_weightedSchwartzToLp_shift, add_comm (γ / 2) w, ← add_mul] at hb
    refine hb.trans (mul_le_mul ?_ (norm_velocityPart _ l h) (norm_nonneg _) (by positivity))
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_velocityPart _ i f) (by positivity))
      (mul_le_mul_of_nonneg_left (norm_velocityPart _ i f) hD)
  have he : weightedCollisionFourierTest K w f μ h =
      ∑ i : Fin 2, ∑ l : Fin 2, (Complex.I ^ i.val * (-Complex.I) ^ l.val) * Z i l := by
    change (∑ i : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
      (Complex.I ^ (i.val + b.val) * (-Complex.I) ^ l.val) *
        weakCollision K (velocityPart i f) (velocityPart b μ)
          (cS (weightedSchwartzCLM w (weightedSchwartzCLM w (velocityPart l h))))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, add_zero, hM₀, hM₁, ← hL, map_zero, LinearMap.zero_apply, mul_zero,
      Finset.sum_const_zero, Z]
  rw [he]
  calc
    _ ≤ ∑ i : Fin 2, ∑ l : Fin 2, ‖Z i l‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      simp
    _ ≤ ∑ _i : Fin 2, ∑ _l : Fin 2,
        (P * ‖J[w + γ / 2, f]‖ + D * ‖J[w, f]‖) * ‖J[w + γ / 2, h]‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hz i l
    _ = _ := by simp [P]; ring

/-- If `0 ≤ s` and `w ≤ v`, then `spatialCollisionWeakInclusion hs hw
(WeightedBesselPotentialSpace.ofSchwartz φ)` equals `J[w, φ]`. -/
private theorem orderZero_inclusion_core {s w v : ℝ} (hs : 0 ≤ s) (hw : w ≤ v)
    (φ : Sℂ) :
    spatialCollisionWeakInclusion hs hw (WeightedBesselPotentialSpace.ofSchwartz φ) =
      J[w, φ] := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [toDistribution_spatialCollisionWeakInclusion,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

/-- The estimate of the Maxwellian source on each mode extends to the
continuous velocity collision form while retaining the angular factor. -/
theorem maxwellian_mode_bound_of_core {K : CollisionKernel 3} {γ σ w d e C : ℝ}
    (hσ : 0 ≤ σ) (hw : w ≤ d)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ f g h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w f g h)
    (hB : ∀ f h : Sℂ,
      ‖weightedCollisionFourierTest K w f
          (cS (stdMaxwellianPowerRealSchwartz 3 1 one_pos)) h‖ ≤
        (4 * (partnerAngularMoment K γ w).toReal * ‖J[d, f]‖ +
          C * ‖J[w, f]‖) * ‖J[d, h]‖) :
    let M : H σ e 2 :=
      WeightedBesselPotentialSpace.ofSchwartz (cS (stdMaxwellianPowerRealSchwartz 3 1 one_pos))
    ∀ f h : H σ d 2, ‖Q f M h‖ ≤
      (4 * (partnerAngularMoment K γ w).toReal * ‖spatialCollisionWeakInclusion hσ le_rfl f‖ +
        C * ‖spatialCollisionWeakInclusion hσ hw f‖) *
      ‖spatialCollisionWeakInclusion hσ le_rfl h‖ := by
  intro M f h
  let Y := spatialCollisionWeakInclusion hσ (le_rfl : d ≤ d)
  let X := spatialCollisionWeakInclusion hσ hw
  let P := 4 * (partnerAngularMoment K γ w).toReal
  let U := H σ d 2
  let lhs (p : U × U) := ‖Q p.1 M p.2‖
  let rhs (p : U × U) := (P * ‖Y p.1‖ + C * ‖X p.1‖) * ‖Y p.2‖
  have hBdd : Continuous lhs :=
    (((Q.flip M).continuous.comp continuous_fst).clm_apply continuous_snd).norm
  have hProf : Continuous rhs :=
    (((Y.continuous.comp continuous_fst).norm.const_mul P).add
      ((X.continuous.comp continuous_fst).norm.const_mul C)).mul
      ((Y.continuous.comp continuous_snd).norm)
  let j₀ (φ : Sℂ) : U := WeightedBesselPotentialSpace.ofSchwartz φ
  have hj : DenseRange j₀ := WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)
  exact show (f, h) ∈ {p : U × U | lhs p ≤ rhs p} from
    (hj.prodMap hj).induction_on (f, h) (isClosed_le hBdd hProf) (fun ph => by
      rcases ph with ⟨φ, ψ⟩
      change ‖Q (j₀ φ) M (j₀ ψ)‖ ≤
        (P * ‖Y (j₀ φ)‖ + C * ‖X (j₀ φ)‖) * ‖Y (j₀ ψ)‖
      simpa only [j₀, M, hQ, Y, X, orderZero_inclusion_core, P] using hB φ ψ)

end KineticTheory.Boltzmann.AMSY
