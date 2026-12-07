import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.Splitting
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy

/-! # Kernel dependence of the grazing weight commutator in AMSY (4.24) -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- Both the angular normalization and the cutoff power in the grazing moment. -/
theorem commutatorAngularMoment_grazing_le {K : CollisionKernel 3} {s ε : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hs : s < 1)
    (hε : ε ∈ Ioc (0 : ℝ) Real.pi) :
    commutatorAngularMoment (grazingKernel K ε) 2 ≤
      C * ENNReal.ofReal (2 * Real.pi * (2 / (2 - 2 * s) * ε ^ (2 - 2 * s))) := by
  let J := grazingKernel K ε
  let b (t : ℝ) := ENNReal.ofReal (J.ang t * Real.arccos t ^ (2 : ℝ))
  have hb : Measurable b := ((measurable_grazingKernel_ang ε hK.measurable_ang).mul
    (Real.continuous_arccos.measurable.pow_const _)).ennreal_ofReal
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  have hcos := lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [Vel]) he hb
  have hpolar := lintegral_toSphere_comp_inner (by simp [Vel]) he hb
  rw [finrank_euclideanSpace_fin] at hpolar
  norm_num only [Nat.reduceSub, pow_one, UnitSphereArea.unitSphereArea_two] at hpolar
  change ENNReal.ofReal (2 * Real.pi) * (∫⁻ t in Ioo (-1 : ℝ) 1, b t) ≤ _
  rw [← hcos, hpolar]
  rw [show C * ENNReal.ofReal (2 * Real.pi * (2 / (2 - 2 * s) * ε ^ (2 - 2 * s))) =
      ENNReal.ofReal (2 * Real.pi) * (C * ENNReal.ofReal (2 / (2 - 2 * s) * ε ^ (2 - 2 * s))) by
        rw [ENNReal.ofReal_mul (by positivity)]
        ac_rfl]
  apply mul_le_mul_right
  let F (θ : ℝ) := ENNReal.ofReal (θ ^ (2 : ℝ)) *
    ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))
  have hbound := hK.lintegral_Ioc_rpow_mul_le (a := 2) (by norm_num) (by linarith) hε
  refine le_trans (b := ∫⁻ θ in Ioc (0 : ℝ) ε, F θ) ?_ ?_
  · change _ ≤ ∫⁻ θ in Ioc (0 : ℝ) ε, F θ
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun θ => ?_
    by_cases hθ : θ ∈ Ioo (0 : ℝ) Real.pi
    · rw [indicator_of_mem hθ]
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
      have hθ' := Real.arccos_cos hθ.1.le hθ.2.le
      change ENNReal.ofReal (Real.sin θ) *
        ENNReal.ofReal ((if ε < Real.arccos (Real.cos θ) then 0 else K.ang (Real.cos θ)) *
          Real.arccos (Real.cos θ) ^ (2 : ℝ)) ≤ _
      rw [hθ']
      by_cases h : ε < θ
      · simp [h]
      · rw [if_neg h, indicator_of_mem (show θ ∈ Ioc 0 ε from ⟨hθ.1, le_of_not_gt h⟩)]
        unfold F
        rw [← ENNReal.ofReal_mul hsin,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hθ.1.le _)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · rw [indicator_of_notMem hθ]
      exact zero_le
  · simpa only [F, show (3 : ℕ) - 2 = 1 by decide, pow_one] using hbound

/-- If `0 ≤ k` and `0 < η`, then `ENNReal.ofReal k * (E ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ))` is
bounded above by `ENNReal.ofReal η * E + ENNReal.ofReal (k ^ 2 / η) * L`. -/
private theorem absorb_odd_weight_factor {k η : ℝ} (hk : 0 ≤ k) (hη : 0 < η)
    (E L : ℝ≥0∞) :
    ENNReal.ofReal k * (E ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal η * E + ENNReal.ofReal (k ^ 2 / η) * L := by
  have hh : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have he : ENNReal.ofReal η ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (k ^ 2 / η) ^ (1 / 2 : ℝ) = ENNReal.ofReal k := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hh, ← ENNReal.ofReal_mul hη.le,
      show η * (k ^ 2 / η) = k ^ 2 by field_simp,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg k) hh, ← Real.rpow_two,
      ← Real.rpow_mul hk]
    norm_num
  have h := rpow_mul_rpow_le_add (ENNReal.ofReal η * E)
    (ENNReal.ofReal (k ^ 2 / η) * L) (θ := 1 / 2) hh (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ENNReal.mul_rpow_of_nonneg _ _ hh, ENNReal.mul_rpow_of_nonneg _ _ hh] at h
  refine le_trans (le_of_eq ?_) h
  rw [← he]
  ac_rfl

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- The grazing commutator with the energy absorbed at any positive
coefficient `η`. The remaining coefficients are linear in the cutoff bound
for the second angular moment from (4.24)–(4.25). -/
theorem exists_enorm_grazing_weight_commutator_le {γ k : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3} {s ε : ℝ} {C : ℝ≥0},
      HasAngularTailBound K s C → IsForwardSupported K → Measurable K.kin →
      (∀ r ≥ 0, K.kin r = r ^ γ) → s < 1 → ε ∈ Ioc (0 : ℝ) Real.pi →
      ∀ {η : ℝ}, 0 < η → ∀ f g h : 𝓢(V, ℝ),
      let K₂ := grazingKernel K ε
      let u := weightedSchwartzCLM k g
      let B := C * ENNReal.ofReal (2 * Real.pi * (2 / (2 - 2 * s) * ε ^ (2 - 2 * s)))
      let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * B
      ‖weakCollision K₂ f g (fun v => bracket v ^ k * h v) - weakCollision K₂ f u h‖ₑ ≤
        B * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * B * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) +
        (ENNReal.ofReal η * collisionDifferenceEnergyWith K₂ (fun v => |f v|) u +
          ENNReal.ofReal (k ^ 2 / η) * (J * N[γ / 2,2,h] ^ 2 * N[4 + γ,1,f]) +
          ENNReal.ofReal k * (ENNReal.ofReal (5 / 2) *
            (J * N[γ / 2,2,u] ^ 2 * N[3 + γ,1,f] +
              J * N[γ / 2,2,h] ^ 2 * N[3 + γ,1,f]))) := by
  obtain ⟨A, hA, hbound⟩ := exists_enorm_weight_commutator_energy_le hγ hγ₁ hweight
  refine ⟨A, hA, ?_⟩
  intro K s ε C hK hfwd hk hkin hs hε η hη f g h K₂ u B J
  have hk₀ : 0 ≤ k := by linarith
  have hb₂ (t : ℝ) : K₂.ang t ≤ K.ang t := by
    change (if ε < Real.arccos t then 0 else K.ang t) ≤ K.ang t
    split_ifs
    · exact K.ang_nonneg _
    · exact le_rfl
  have hf₂ : IsForwardSupported K₂ := by
    intro θ hθ
    change (if ε < Real.arccos (Real.cos θ) then 0 else K.ang (Real.cos θ)) = 0
    rw [hfwd θ hθ]
    split_ifs <;> rfl
  have hh := hbound (hK.of_ang_le (measurable_grazingKernel_ang ε hK.measurable_ang) hb₂)
    hf₂ hk hkin hs f g h
  have hB : commutatorAngularMoment K₂ 2 ≤ B := commutatorAngularMoment_grazing_le hK hs hε
  have hP : partnerAngularMoment K₂ γ k ≤ B :=
    (partnerAngularMoment_le_second K₂ (by linarith)).trans hB
  have hJ : ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) *
      commutatorAngularMoment K₂ 2 ≤ J := mul_le_mul_right hB _
  refine hh.trans ?_
  rw [mul_add (ENNReal.ofReal k)]
  refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hP _) _) _
  · exact mul_le_mul_left (mul_le_mul_right hB A) _
  · refine (mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _) _).trans
      (absorb_odd_weight_factor hk₀ hη _ _)
    exact mul_le_mul_left (mul_le_mul_left hJ _) _
  · exact mul_le_mul_right (mul_le_mul_right (add_le_add
      (mul_le_mul_left (mul_le_mul_left hJ _) _) (mul_le_mul_left (mul_le_mul_left hJ _) _)) _) _

end KineticTheory.Boltzmann.AMSY
