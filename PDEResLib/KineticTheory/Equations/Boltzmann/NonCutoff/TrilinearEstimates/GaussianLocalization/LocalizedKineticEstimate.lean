import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.LowKineticAssembly
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-!
# Singular-velocity contribution for perturbative trilinear bounds

AMUXY JFA (2012), Lemma 3.10, uses a velocity cutoff near zero. The low
kinetic block estimate with explicit decay rates gives the bound at the
Sobolev orders used in Theorem 1.2.
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The singular-velocity estimate in the range of AMUXY JFA (2012),
Theorem 1.2. The low kinetic block is bounded with L¹ and L² on the
first input and complementary Sobolev orders on the remaining inputs. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_localized_power_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      ∀ f g k : 𝓢(Vel 3, ℂ), (∀ v, (f v).im = 0) →
        (∀ v, (g v).im = 0) → (∀ v, (k v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (f v).re) (fun v => (g v).re) k‖ₑ ≤
          D * (eLpNorm f 1 volume + eLpNorm f 2 volume) *
            (‖(BesselPotentialSpace.ofSchwartz g :
              BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(BesselPotentialSpace.ofSchwartz k :
              BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr₁ : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨D, hD, φ, hφ, hφrep, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_low_kineticPower_le_of_rates
      (r := r) (R := r) hf hs₀ hs hγ hβ le_rfl hr h hs₀ hs hβ (min_le_left _ _)
      hr₁ (by linarith) (by linarith) hb hab χ hχ hρ
  refine ⟨D, hD, φ, hφ, hφrep, fun f g k hf hg hk => (hbound f g k hf hg hk).trans ?_⟩
  gcongr
  split_ifs
  · exact le_add_self
  · rfl

/-- The low-velocity contribution in AMUXY JFA (2012), equation (3.6).
Gaussian localization lets the Sobolev factors be bounded by the full
non-isotropic energy. The first input uses precisely the paper's polynomial weight. -/
theorem exists_enorm_signedWeakCollision_localized_maxwellianPower_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧ ∀ f g k : 𝓢(Vel 3, ℝ),
      ‖signedWeakCollision K φ (fun v => stdMaxwellian 3 v ^ p * f v)
          (fun v => stdMaxwellian 3 v ^ q * g v)
          (SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 r hr : Vel 3 → ℂ)
            (k.postcompCLM Complex.ofRealCLM))‖ₑ ≤
        D * eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume *
          ((nonIsotropicEnergy K g) ^ (1 / 2 : ℝ) * (nonIsotropicEnergy K k) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, _⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
    K hs hb₀ hb hmass hasymp
  obtain ⟨D, hD, φ, hφ, hrep, hlow⟩ := hC.exists_enorm_signedWeakCollision_localized_power_le
    (a := s) (b := s) hfwd hs hs' hγ hβ hs.le hs.le (by ring) χ hχ hρ
  obtain ⟨A, hA, hfirst⟩ := exists_eLpNorm_maxwellianPower_mul_le (d := 3) p hp (s + γ / 2)
  obtain ⟨B, hB, hBg⟩ := exists_enorm_sq_ofSchwartz_maxwellianPower_le_nonIsotropicEnergy
    K hs hs' hγ hb₀ hfwd hb hmass hk hasymp q hq
  obtain ⟨L, hL, hLk⟩ := exists_enorm_sq_ofSchwartz_maxwellianPower_le_nonIsotropicEnergy
    K hs hs' hγ hb₀ hfwd hb hmass hk hasymp r hr
  have hBroot : B ^ (1 / 2 : ℝ) ≠ ⊤ := ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB)
  have hLroot : L ^ (1 / 2 : ℝ) ≠ ⊤ := ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL)
  refine ⟨D * A * B ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ), by finiteness,
    φ, hφ, hrep, fun f g k => ?_⟩
  let F (z : ℝ) (hz : 0 < z) (u : 𝓢(Vel 3, ℝ)) :=
    SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 z hz : Vel 3 → ℂ)
      (u.postcompCLM Complex.ofRealCLM)
  have hF (z : ℝ) (hz : 0 < z) (u : 𝓢(Vel 3, ℝ)) (v : Vel 3) :
      F z hz u v = ((stdMaxwellian 3 v ^ z * u v : ℝ) : ℂ) := by
    unfold F
    rw [SchwartzMap.smulLeftCLM_apply_apply (stdMaxwellianPowerSchwartz 3 z hz).hasTemperateGrowth,
      stdMaxwellianPowerSchwartz_apply, smul_eq_mul, Complex.ofReal_mul]
    rfl
  have hre (z : ℝ) (hz : 0 < z) (u : 𝓢(Vel 3, ℝ)) :
      (fun v => (F z hz u v).re) = fun v => stdMaxwellian 3 v ^ z * u v := by
    funext v
    rw [hF, Complex.ofReal_re]
  have him (z : ℝ) (hz : 0 < z) (u : 𝓢(Vel 3, ℝ)) (v : Vel 3) :
      (F z hz u v).im = 0 := by rw [hF, Complex.ofReal_im]
  have hmain := hlow (F p hp f) (F q hq g) (F r hr k) (him p hp f) (him q hq g) (him r hr k)
  rw [hre, hre] at hmain
  have hroot {n m e : ℝ≥0∞} (h : n ^ 2 ≤ m * e) :
      n ≤ m ^ (1 / 2 : ℝ) * e ^ (1 / 2 : ℝ) := by
    have hi := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hi
    simpa using hi
  have hg := hroot (hBg g)
  have hh := hroot (hLk k)
  refine hmain.trans ((mul_le_mul' (mul_le_mul_right (hfirst f) D) (mul_le_mul' hg hh)).trans_eq ?_)
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff
