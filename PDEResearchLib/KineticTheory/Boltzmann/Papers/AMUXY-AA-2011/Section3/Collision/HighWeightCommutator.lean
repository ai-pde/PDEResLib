import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedVelocity
/-! # Differentiated weight commutator in the high first-input estimate -/
open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "W" => weightedSchwartzCLM
local notation "B" => fun (p : ℝ) (g : V → ℝ) => weightedVelocityEnergy p g ^ (1 / 2 : ℝ)
local notation "D" => fun K (g : V → ℝ) => nonIsotropicEnergy K g ^ (1 / 2 : ℝ)
private theorem weightedVelocityRoot_mono (g : V → ℝ) {p q : ℝ} (hpq : p ≤ q) :
    B p g ≤ B q g :=
  ENNReal.rpow_le_rpow (lintegral_mono fun v => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (bracket_rpow_mono hpq) (sq_nonneg _))) (by norm_num)
/-- The square root of weighted velocity energy is the extended-real weighted `L²` norm. -/
theorem weightedVelocityRoot_eq_eLpNorm (p : ℝ) (g : V → ℝ) :
    weightedVelocityEnergy (2 * p) g ^ (1 / 2 : ℝ) =
      eLpNorm (fun v => bracket v ^ p * g v) 2 volume := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, mul_div_cancel_left₀ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
/-- The commutator of Proposition 2.5 with the differentiated Gaussian.
Keep one ordinary weighted norm on each input for the high-first branch. -/
theorem exists_hardBackgroundCommutator_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (dirs : List V) :
    let β := γ + 2 * s
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖backgroundWeightCommutator K ℓ (maxwellianDerivative dirs) f g h‖ₑ ≤
        C * B β f * B (β + 2 * ℓ) g * D K h := by
  intro β
  let m := maxwellianDerivative dirs
  let A₀ : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hA₀ : MeasurableSet A₀ := measurableSet_lt measurable_const (by fun_prop)
  have hAc : A₀ᶜ = {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1} := by ext x; simp [A₀]
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := (by norm_num : -(3 / 2 : ℝ) < 0).trans hhard
  obtain ⟨P, Q, hP, hQ, hAmp, hDiff⟩ := exists_maxwellianDerivative_commutator_bounds dirs
  have hI {ε : ℝ} (hε : 0 < ε) (f g h : S) :=
    (hK.testedCollisionT_cutoff_commutator_eq hε ℓ m f g h).1
  obtain ⟨A, hA, hFar⟩ := hK.exists_enorm_far_cutoff_background_commutator_le ℓ hℓ m
    m.continuous.measurable (ρ := 1 / 4) (by norm_num) hP hQ hAmp hDiff
    (fun {ε} hε f g h => (hI hε f g h).integrableOn (s := A₀))
  obtain ⟨C, hC, hNear⟩ := hK.exists_enorm_near_cutoff_background_commutator_le_sharp
    hβ ℓ hℓ dirs β (β + 2 * ℓ)
  obtain ⟨_, _, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨2 * A + C, by finiteness, fun f g h => ?_⟩
  have hh : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  let a := 2 * (ℓ - s)
  have hg : B (a + β) g ≤ B (β + 2 * ℓ) g :=
    weightedVelocityRoot_mono _ (by dsimp only [a]; linarith [hK.s_pos])
  let R := B β f * B (β + 2 * ℓ) g
  have hcut {ε : ℝ} (hε : 0 < ε) :
      ‖∫ x, backgroundWeightGain ℓ m f g h x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        (2 * A + C) * R * D K h := by
    let μ := (K.angularTruncation ε).collisionMeasure
    let F := backgroundWeightGain ℓ m f g h
    have hnear : ‖∫ x in A₀ᶜ, F x ∂μ‖ₑ ≤ C * R * D K h := by
      rw [hAc]
      simpa only [F, μ, m, R, mul_assoc] using hNear hε f g h
    have hfar : ‖∫ x in A₀, F x ∂μ‖ₑ ≤ (2 * A) * R * D K h := by
      have hf : B 0 f ≤ B β f := weightedVelocityRoot_mono _ hhard.le
      have he := hFar hε f g h hh
      have hmin : min (B 0 f * B (a + β) g) (B β f * B a g) ≤ R :=
        (min_le_left ..).trans (mul_le_mul' hf hg)
      calc
        _ ≤ A * (R + R) * D K h :=
          he.trans (mul_le_mul' (mul_le_mul' le_rfl
            (add_le_add (mul_le_mul' le_rfl hg) hmin)) le_rfl)
        _ = _ := by rw [← two_mul]; ac_rfl
    rw [← integral_add_compl hA₀ (hI hε f g h)]
    exact (enorm_add_le _ _).trans ((add_le_add hfar hnear).trans_eq (by simp only [add_mul]))
  have ht := continuous_enorm.continuousAt.tendsto.comp
    (hK.tendsto_backgroundWeightGain dirs ℓ f g h)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto ht
    (hε.mono fun _ h => by simpa only [Function.comp_apply, m, R, mul_assoc] using hcut h)
end KineticTheory.Boltzmann.AMUXY.AA
