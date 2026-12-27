import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-! # Weighted Sobolev control by the non-isotropic norm -/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The extended norm of `(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM
Complex.ofRealCLM) : WeightedBesselPotentialSpace (Vel 3) ℂ s ℓ 2)` equals the extended norm of
`(PDEResLib.BesselPotentialSpace.ofSchwartz ((SchwartzMap.smulLeftCLM ℝ (fun v : Vel 3 => bracket v ^ ℓ)
g).postcompCLM Complex.ofRealCLM) : PDEResLib.BesselPotentialSpace (Vel 3) ℂ s 2)`. -/
private theorem norm_weighted_ofSchwartz_eq (s ℓ : ℝ) (g : 𝓢(Vel 3, ℝ)) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
      WeightedBesselPotentialSpace (Vel 3) ℂ s ℓ 2)‖ₑ =
      ‖(PDEResLib.BesselPotentialSpace.ofSchwartz
        ((SchwartzMap.smulLeftCLM ℝ (fun v : Vel 3 => bracket v ^ ℓ) g).postcompCLM
          Complex.ofRealCLM) : PDEResLib.BesselPotentialSpace (Vel 3) ℂ s 2)‖ₑ := by
  let u : WeightedBesselPotentialSpace (Vel 3) ℂ s ℓ 2 :=
    WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM)
  rw [show ‖u‖ₑ = ‖WeightedBesselPotentialSpace.toBessel u‖ₑ from
    ((WeightedBesselPotentialSpace.toBesselₗᵢ (Vel 3) ℂ s ℓ 2).enorm_map u).symm,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 2
  have hw : (fun v : Vel 3 => bracket v ^ ℓ).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  ext v
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_bracketWeight _)]
  change _ = (SchwartzMap.smulLeftCLM ℝ (fun v : Vel 3 => bracket v ^ ℓ) g v : ℂ)
  rw [SchwartzMap.smulLeftCLM_apply_apply hw]
  simp [bracketWeight_eq, smul_eq_mul]

/-- The lower bound of AMUXY JFA (2012), Proposition 2.2, on Schwartz
inputs. It gives both the (H^s_{\gamma/2}) and (L^2_{s+\gamma/2}) terms in
equation (2.2). -/
theorem exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2)‖ₑ ^ 2 +
        weightedVelocityEnergy (γ + 2 * s) g ≤ D * nonIsotropicEnergy K g := by
  let R := K.regularizedPower 0
  have hkR (r : ℝ) : R.kin r = 1 := by simp [R, CollisionKernel.regularizedPower]
  have hRf : IsForwardSupported R := hfwd
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlow⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let t := min a (Real.pi / 2)
  have ht : 0 < t := lt_min ha (by positivity)
  have htr : t ≤ Real.pi / 2 := min_le_right _ _
  have hlowR (θ : ℝ) (hθ : θ ∈ Ioc 0 t) :
      c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (3 - 2 : ℕ) * R.ang (Real.cos θ) :=
    hlow θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩
  have hR : HasAngularTailBound R s C := ⟨hC.measurable_ang, hC.lintegral_Ioc_le⟩
  obtain ⟨B, hB, hSob⟩ := hR.exists_enorm_sq_ofSchwartz_le_nonIsotropicEnergy
    (by decide) hs hs' hRf hkR ht htr hc hlowR
  obtain ⟨P, hP, hbr⟩ := exists_nonIsotropicEnergy_bracket_rpow_le (β := 0)
    K R hs hs' hγ (by norm_num) hb₀ hfwd hb rfl hmass hk
    (fun r _ => (hkR r).trans (Real.rpow_zero r).symm) hasymp
  let J : CollisionKernel 3 := ⟨fun r => |r| ^ γ, K.ang,
    fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have hkinJ (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by
    simp [J, abs_of_nonneg hr]
  have he := collisionMeasure_congr_kin_of_pos (J := J)
    (fun r hr => (hk r hr).trans (hkinJ r hr.le).symm) rfl
  have henergy (g : Vel 3 → ℝ) : nonIsotropicEnergy J g = nonIsotropicEnergy K g := by
    simp only [nonIsotropicEnergy, ← he]
  obtain ⟨L, hL, hweight⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy
    (K := J) hb (by decide) hs.le ha haπ hc hlow hkinJ
  refine ⟨B * P + L, by finiteness, fun g => ?_⟩
  let u := SchwartzMap.smulLeftCLM ℝ (fun v : Vel 3 => bracket v ^ (γ / 2)) g
  have hw : (fun v : Vel 3 => bracket v ^ (γ / 2)).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have hu : (u : Vel 3 → ℝ) = fun v => bracket v ^ ((γ - 0) / 2) * g v := by
    funext v
    simp only [sub_zero, u, SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]
  rw [norm_weighted_ofSchwartz_eq, add_mul, mul_assoc]
  apply add_le_add
  · exact (hSob u).trans (mul_le_mul_right (by rw [hu]; exact hbr g) B)
  · simpa only [weightedVelocityEnergy, henergy] using hweight g g.continuous.measurable

end KineticTheory.Boltzmann.NonCutoff
