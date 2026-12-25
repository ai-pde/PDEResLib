import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.GroupedNormBound
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.ComparableFrequencySum
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.HighFrequencySum

/-!
# Uniform finite frequency estimates for high kinetic blocks
-/

open MeasureTheory Besov.Cutoff Metric Filter
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Uniform finite frequency estimate for the high kinetic blocks. -/
theorem HasAngularTailBound.exists_enorm_groupedWeakCollisionSum_high_le_of_integrable_power
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t : ℕ, ∃ φ : ℝ → ℝ, ∃ φa : ℕ → ℝ → ℝ,
      Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block (t + 1) z) ∧
      (∀ j, Continuous (φa j) ∧ Integrable (fun z : Vel 3 => (φa j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φa j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (t + 1) v))) z) ∧
      ∀ (N : ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖groupedWeakCollisionSum χ K φ φa g h f N‖ₑ ≤
        B * (weight (γ + 2 * s) t * eLpNorm g 1 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  obtain ⟨C₁, hC₁, ψ₁, hrep₁, h₁⟩ :=
    h.exists_tsum_enorm_separated_high_collision_sq_le hf hs₀ hs hab χ hχ hρ
  obtain ⟨C₄, hC₄, ψ₄, hrep₄, h₄⟩ :=
    h.exists_tsum_enorm_small_output_high_collision_sq_le hf hs₀ hs hab χ hχ hρ
  obtain ⟨A₂, hA₂, h₂⟩ := exists_tsum_enorm_lowHigh_collision_sq_le χ a b
  obtain ⟨A₃, hA₃, h₃⟩ := exists_tsum_enorm_comparable_collision_sq_le χ a b
  obtain ⟨C, hC, hblock⟩ :=
    h.exists_low_high_and_comparable_kinetic_block_bounds_of_integrable_power hf hs₀ hs hγ hβ χ hχ
  let L := χ.lowConst 1
  let B₁ := C₁ ^ (1 / 2 : ℝ) * L
  let B₂ := A₂ ^ (1 / 2 : ℝ) * C * L
  let B₃ := A₃ ^ (1 / 2 : ℝ) * C
  let B₄ := C₄ ^ (1 / 2 : ℝ) * L
  have hL : L ≠ ⊤ := χ.lowConst_ne_top 1
  have hroot {x : ℝ≥0∞} (hx : x ≠ ⊤) : x ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  refine ⟨B₁ + B₂ + B₃ + B₄, ?_, fun t => ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (hroot hC₁) hL, ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (hroot hA₂) hC) hL⟩, ENNReal.mul_ne_top (hroot hA₃) hC⟩,
      ENNReal.mul_ne_top (hroot hC₄) hL⟩
  obtain ⟨φ, hφ, hrep, hB⟩ := hblock (t + 1)
  refine ⟨φ, ψ₁ t, hφ, hrep, hrep₁ t, ?_⟩
  have hB' : HasLowHighAndComparableBlockBound K φ s (C * weight (γ + 2 * s) t) 1 χ := by
    simpa only [Nat.succ_ne_zero, if_false, false_and, Nat.add_sub_cancel, weight,
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (γ + 2 * s)] using hB
  intro N g h f hg hh hreal
  let low (u : 𝓢(Vel 3, ℂ)) := χ.schwartzLowOp N u
  have hlow (u : 𝓢(Vel 3, ℂ)) (hr : ∀ v, (u v).im = 0) : ∀ v, (low u v).im = 0 := by
    simp only [low, Besov.Cutoff.schwartzLowOp]
    apply PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj
      (χ.lowSchwartz N).hasTemperateGrowth _ u hr
    intro ξ
    have he : χ (-(((2 : ℝ) ^ N)⁻¹ • ξ)) = χ (((2 : ℝ) ^ N)⁻¹ • ξ) :=
      hχ (LinearIsometryEquiv.neg ℝ : Vel 3 ≃ₗᵢ[ℝ] Vel 3) _
    simp only [Besov.Cutoff.lowSchwartz_apply, Besov.Cutoff.low, smul_neg,
      Complex.star_def, Complex.conj_ofReal]
    exact congrArg (fun r : ℝ => (r : ℂ)) he
  let M := Finset.range (N + 1)
  let S (p : ℕ) := M.filter (fun l => l < p + 5 ∧ p < l + 5)
  let U (p : ℕ) := M.filter (fun m => p ≤ m + 10 ∧ m ≤ p + 10)
  have hS (p : ℕ) : S p ⊆ Finset.Icc (p - 4) (p + 4) := by
    intro l hl
    have hm := (Finset.mem_filter.mp hl).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hU (p : ℕ) : U p ⊆ Finset.Icc (p - 10) (p + 10) := by
    intro l hl
    have hm := (Finset.mem_filter.mp hl).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP (j : ℕ) (G H T : 𝓢(Vel 3, ℂ)) :
      signedWeakCollision K (ψ₁ t j) (fun v => (G v).re) (fun v => (H v).re) T =
        signedWeakCollision K (ψ₄ t j) (fun v => (G v).re) (fun v => (H v).re) T := by
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
    have hp : ψ₁ t j ‖v - vs‖ = ψ₄ t j ‖v - vs‖ := Complex.ofReal_injective
      (((hrep₁ t j).2.2 (v - vs)).trans ((hrep₄ t j).2.2 (v - vs)).symm)
    dsimp only
    rw [hp]
  let D := weight (γ + 2 * s) t * eLpNorm g 1 volume
  let H (u : 𝓢(Vel 3, ℂ)) := ‖(PDEResLib.BesselPotentialSpace.ofSchwartz u :
      PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ
  let T (u : 𝓢(Vel 3, ℂ)) := ‖(PDEResLib.BesselPotentialSpace.ofSchwartz u :
      PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ
  let P := D * (H h * T f)
  have H₁ := ENNReal.le_rpow_half_mul_of_sq_le (A := C₁) (y := D * (H h * T (low f))) (by
    simpa only [D, H, T, mul_pow, mul_assoc] using h₁ t g h (low f) hg hh (hlow f hreal))
  have hgap (l : ℕ) : l - 5 + 5 ≤ l ↔ 5 ≤ l := by omega
  have H₂ := ENNReal.le_rpow_half_mul_of_sq_le (A := A₂) (y := C * D * (H h * T (low f))) (by
    simpa only [D, H, T, mul_pow, mul_assoc, hgap] using h₂ (q := 1) hab hB' (fun l => l - 5)
      g h (low f) (hlow f hreal))
  have H₃ := ENNReal.le_rpow_half_mul_of_sq_le (A := A₃) (y := C * D * (H h * T f)) (by
    simpa only [D, H, T, mul_pow, mul_assoc] using h₃ (q := 1) hab hB' S U hS hU g h f hreal)
  have H₄ := ENNReal.le_rpow_half_mul_of_sq_le (A := C₄) (y := D * (H (low h) * T f)) (by
    simpa only [D, H, T, mul_pow, mul_assoc] using h₄ t g (low h) f hg (hlow h hh) hreal)
  have hb₁ : T (low f) ≤ L * T f := χ.enorm_besselPotential_ofSchwartz_fourierLow_le b N f
  have hb₄ : H (low h) ≤ L * H h := χ.enorm_besselPotential_ofSchwartz_fourierLow_le a N h
  have j₁ : C₁ ^ (1 / 2 : ℝ) * (D * (H h * T (low f))) ≤ B₁ * P := by
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hb₁ _) _) _).trans_eq ?_
    dsimp only [B₁, P]
    ac_rfl
  have j₂ : A₂ ^ (1 / 2 : ℝ) * (C * D * (H h * T (low f))) ≤ B₂ * P := by
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hb₁ _) _) _).trans_eq ?_
    dsimp only [B₂, P]
    ac_rfl
  have j₃ : A₃ ^ (1 / 2 : ℝ) * (C * D * (H h * T f)) = B₃ * P := by
    dsimp only [B₃, P]
    ac_rfl
  have j₄ : C₄ ^ (1 / 2 : ℝ) * (D * (H (low h) * T f)) ≤ B₄ * P := by
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left hb₄ _) _) _).trans_eq ?_
    dsimp only [B₄, P]
    ac_rfl
  refine (enorm_groupedWeakCollisionSum_le χ K φ (ψ₁ t) g h f N).trans ?_
  dsimp only
  conv_lhs =>
    arg 2
    simp only [hP]
  simp only [χ.fourierMultiplier_block_sum]
  refine (add_le_add (add_le_add (add_le_add (H₁.trans j₁) (H₂.trans j₂))
    (H₃.trans_eq j₃)) (H₄.trans j₄)).trans_eq ?_
  rw [← add_mul, ← add_mul, ← add_mul]
  dsimp only [P, D, H, T]
  ac_rfl

/-- Uniform finite frequency estimate for the high kinetic block in (2.14).
The two Sobolev orders can have either sign. -/
theorem HasAngularTailBound.exists_enorm_groupedWeakCollisionSum_high_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t : ℕ, ∃ φ : ℝ → ℝ, ∃ φa : ℕ → ℝ → ℝ,
      Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block (t + 1) z) ∧
      (∀ j, Continuous (φa j) ∧ Integrable (fun z : Vel 3 => (φa j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φa j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (t + 1) v))) z) ∧
      ∀ (N : ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖groupedWeakCollisionSum χ K φ φa g h f N‖ₑ ≤
        B * (weight (γ + 2 * s) t * eLpNorm g 1 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  exact h.exists_enorm_groupedWeakCollisionSum_high_le_of_integrable_power
    hf hs₀ hs (by linarith) (by linarith) hab χ hχ hρ

/-- The full signed weak form bound for high kinetic blocks below the He threshold. -/
theorem
    HasAngularTailBound.exists_enorm_signedWeakCollision_high_kineticPower_le_of_integrable_power
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t : ℕ, ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block (t + 1) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (weight (γ + 2 * s) t * eLpNorm g 1 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  obtain ⟨B, hB, hb⟩ := h.exists_enorm_groupedWeakCollisionSum_high_le_of_integrable_power
    hf hs₀ hs hγ hβ hab χ hχ hρ
  refine ⟨B, hB, fun t => ?_⟩
  obtain ⟨φ, φa, hφ, hφrep, hRep, hgrouped⟩ := hb t
  refine ⟨φ, hφ, hφrep, ?_⟩
  have hK := h.hasFiniteMomentumTransfer (by decide) hs
  have hP₀ : (χ.blockSchwartz 1 : Vel 3 → ℂ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : Vel 3) (by norm_num : (0 : ℝ) < 1)] with v hv
    rw [Besov.Cutoff.blockSchwartz_apply, χ.block_succ_eq_zero_of_le (j := 0)
      (by simpa using (mem_ball_zero_iff.mp hv).le), Complex.ofReal_zero]
  obtain ⟨P, hP⟩ := exists_schwartz_norm_rpow_mul_dilate (χ.blockSchwartz 1)
    (χ.hasCompactSupport_block 1) hP₀ γ (L := (2 : ℝ) ^ t) (by positivity)
  have hR (z : Vel 3) : (φ ‖z‖ : ℂ) = P z := by
    rw [hP, hφrep, χ.block_succ_eq t z, Besov.Cutoff.blockSchwartz_apply, Complex.ofReal_mul]
  have hrad (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) : P (A v) = P v := by
    rw [← hR, ← hR, A.norm_map]
  have hre (v : Vel 3) : (P v).im = 0 := by rw [← hR, Complex.ofReal_im]
  have hpi : Integrable (fun v : Vel 3 => φ ‖v‖) := by
    refine P.integrable.re.congr (ae_of_all _ fun v => ?_)
    change (P v).re = φ ‖v‖
    rw [← hR, Complex.ofReal_re]
  have hpm := integrable_radial_schwartz_remainderWeight hK hφ P hR
  have hφa (j : ℕ) : Integrable (fun v : Vel 3 => φa j ‖v‖) := by
    simpa using ((hRep j).2.1).re
  have hex (j : ℕ) : ∃ W : 𝓢(Vel 3, ℂ), (∀ z, (φa j ‖z‖ : ℂ) = W z) ∧
      𝓕 (fun z : Vel 3 => (φa j ‖z‖ : ℂ)) =
        separatedKineticSymbol ρ j (𝓕 (fun z : Vel 3 => (φ ‖z‖ : ℂ))) := by
    obtain ⟨ψ, -, W, hW, hInv, hFourier⟩ :=
      exists_real_profile_fourierInv_cutoff_schwartz hρ j P hre hrad
    have hphys : (fun z : Vel 3 => ((‖z‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (t + 1) z) = P := by
      funext z
      rw [← hR, hφrep, Besov.Cutoff.blockSchwartz_apply, Complex.ofReal_mul]
    have he (z : Vel 3) : (φa j ‖z‖ : ℂ) = (ψ ‖z‖ : ℂ) := by
      rw [(hRep j).2.2 z, hphys, hInv]
      rfl
    refine ⟨W, fun z => (he z).trans (hW z), ?_⟩
    rw [funext he, funext hR]
    exact funext hFourier
  choose W hW hF using hex
  intro g h f hg hh hreal
  have hEven (v : Vel 3) : χ (-v) = χ v :=
    hχ (LinearIsometryEquiv.neg ℝ : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v
  have hma (j : ℕ) := integrable_radial_schwartz_remainderWeight hK
    (hRep j).1.measurable (W j) (hW j)
  have hl := tendsto_groupedWeakCollisionSum χ hEven hK hf hρ φ φa hφ
    (fun j => (hRep j).1.measurable) hpi hφa hpm hma hF g h f hg hh hreal
  exact le_of_tendsto hl.enorm (Eventually.of_forall fun N => hgrouped N g h f hg hh hreal)

/-- The high kinetic-block bound (2.14) on the real Schwartz core,
with the full signed weak form and the physical index shifted by one. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_high_kineticPower_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t : ℕ, ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block (t + 1) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (weight (γ + 2 * s) t * eLpNorm g 1 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  exact h.exists_enorm_signedWeakCollision_high_kineticPower_le_of_integrable_power
    hf hs₀ hs (by linarith) (by linarith) hab χ hχ hρ

end KineticTheory.Boltzmann.NonCutoff
