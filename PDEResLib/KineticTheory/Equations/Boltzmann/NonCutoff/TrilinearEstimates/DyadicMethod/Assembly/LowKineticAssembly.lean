import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.GroupedNormBound
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.ComparableFrequencySum
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.SeparatedFrequencySum

/-!
# Uniform finite frequency estimates for the low kinetic block
-/

open MeasureTheory Besov.Cutoff Filter
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Finite low kinetic-block sum with an explicit annular decay rate. -/
theorem HasAngularTailBound.exists_enorm_groupedWeakCollisionSum_low_le_of_rates
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hr : r ≤ min (γ + 2 * s + 3 / 2) (3 / 4)) (hr₀ : 0 < r)
    {t : ℝ} {C' : ℝ≥0} (h' : HasAngularTailBound K t C')
    (ht₀ : 0 < t) (ht : t < 1) (hγt : -(3 / 2 : ℝ) < γ + 2 * t)
    {R : ℝ} (hRb : R ≤ γ + 2 * t + 3 / 2) (hR : R < 1)
    (hRa : 0 < R + a) (horder : 2 * t - R ≤ 2 * s)
    (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, ∃ φa : ℕ → ℝ → ℝ,
      Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      (∀ j, Continuous (φa j) ∧ Integrable (fun z : Vel 3 => (φa j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φa j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
      ∀ (N : ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖groupedWeakCollisionSum χ K φ φa g h f N‖ₑ ≤
        B * (if γ + 2 * s ≤ 0 then eLpNorm g 2 volume
          else eLpNorm g 1 volume + eLpNorm g 2 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  obtain ⟨C₁, hC₁, ψ₁, hrep₁, h₁⟩ :=
    h.exists_tsum_enorm_separated_low_collision_sq_le_of_rate
      hf hs₀ hs hγ hγs hr hr₀ hb hab χ hχ hρ
  obtain ⟨C₄, hC₄, ψ₄, hrep₄, h₄⟩ :=
    h'.exists_tsum_enorm_small_output_low_collision_sq_le_of_rate
      hf ht₀ ht hγ hγt hRb hR hRa (by rw [hab]; exact horder) χ hχ hρ
  obtain ⟨A₂, hA₂, h₂⟩ := exists_tsum_enorm_lowHigh_collision_sq_le χ a b
  obtain ⟨A₃, hA₃, h₃⟩ := exists_tsum_enorm_comparable_collision_sq_le χ a b
  obtain ⟨C, hC, hblock⟩ :=
    h.exists_low_high_and_comparable_kinetic_block_bounds_of_integrable_power hf hs₀ hs hγ hγs χ hχ
  let L := χ.lowConst 1
  let B₁ := C₁ ^ (1 / 2 : ℝ) * L
  let B₂ := A₂ ^ (1 / 2 : ℝ) * C * L
  let B₃ := A₃ ^ (1 / 2 : ℝ) * C
  let B₄ := C₄ ^ (1 / 2 : ℝ) * L
  have hL : L ≠ ⊤ := χ.lowConst_ne_top 1
  have hroot {x : ℝ≥0∞} (hx : x ≠ ⊤) : x ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  refine ⟨B₁ + B₂ + B₃ + B₄, ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (hroot hC₁) hL, ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (hroot hA₂) hC) hL⟩, ENNReal.mul_ne_top (hroot hA₃) hC⟩,
      ENNReal.mul_ne_top (hroot hC₄) hL⟩
  obtain ⟨φ, hφ, hrep, hB⟩ := hblock 0
  refine ⟨φ, ψ₁, hφ, hrep, hrep₁, ?_⟩
  let q : ℝ≥0∞ := if γ + 2 * s ≤ 0 then 2 else 1
  have hq : 1 ≤ q := by dsimp only [q]; split_ifs <;> norm_num
  letI : Fact (1 ≤ q) := ⟨hq⟩
  have hB' : HasLowHighAndComparableBlockBound K φ s C q χ := by
    simpa only [true_and, if_true, ENNReal.ofReal_one, mul_one, q] using hB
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
      signedWeakCollision K (ψ₁ j) (fun v => (G v).re) (fun v => (H v).re) T =
        signedWeakCollision K (ψ₄ j) (fun v => (G v).re) (fun v => (H v).re) T := by
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
    have hp : ψ₁ j ‖v - vs‖ = ψ₄ j ‖v - vs‖ := Complex.ofReal_injective
      (((hrep₁ j).2.2 (v - vs)).trans ((hrep₄ j).2.2 (v - vs)).symm)
    dsimp only
    rw [hp]
  let D := if γ + 2 * s ≤ 0 then eLpNorm g 2 volume
    else eLpNorm g 1 volume + eLpNorm g 2 volume
  let H (u : 𝓢(Vel 3, ℂ)) := ‖(PDEResLib.BesselPotentialSpace.ofSchwartz u :
      PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ
  let T (u : 𝓢(Vel 3, ℂ)) := ‖(PDEResLib.BesselPotentialSpace.ofSchwartz u :
      PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ
  let P := D * (H h * T f)
  have hD₂ : eLpNorm g 2 volume ≤ D := by
    dsimp only [D]
    split_ifs
    · rfl
    · exact le_add_self
  have hDq : eLpNorm g q volume ≤ D := by
    dsimp only [q, D]
    split_ifs
    · rfl
    · exact le_self_add
  have H₁ := ENNReal.le_rpow_half_mul_of_sq_le (A := C₁)
    (y := eLpNorm g 2 volume * (H h * T (low f))) (by
      simpa only [H, T, mul_pow, mul_assoc] using h₁ g h (low f) hg hh (hlow f hreal))
  have hgap (l : ℕ) : l - 5 + 5 ≤ l ↔ 5 ≤ l := by omega
  have H₂ := ENNReal.le_rpow_half_mul_of_sq_le (A := A₂)
    (y := C * eLpNorm g q volume * (H h * T (low f))) (by
      simpa only [H, T, mul_pow, mul_assoc, hgap] using h₂ (q := q) hab hB' (fun l => l - 5)
        g h (low f) (hlow f hreal))
  have H₃ := ENNReal.le_rpow_half_mul_of_sq_le (A := A₃)
    (y := C * eLpNorm g q volume * (H h * T f)) (by
      simpa only [H, T, mul_pow, mul_assoc] using h₃ (q := q) hab hB' S U hS hU g h f hreal)
  have H₄ := ENNReal.le_rpow_half_mul_of_sq_le (A := C₄)
    (y := eLpNorm g 2 volume * (H (low h) * T f)) (by
      simpa only [H, T, mul_pow, mul_assoc] using h₄ g (low h) f hg (hlow h hh) hreal)
  have hb₁ : T (low f) ≤ L * T f := χ.enorm_besselPotential_ofSchwartz_fourierLow_le b N f
  have hb₄ : H (low h) ≤ L * H h := χ.enorm_besselPotential_ofSchwartz_fourierLow_le a N h
  have j₁ : C₁ ^ (1 / 2 : ℝ) * (eLpNorm g 2 volume * (H h * T (low f))) ≤ B₁ * P := by
    refine (mul_le_mul_right (mul_le_mul' hD₂ (mul_le_mul_right hb₁ _)) _).trans_eq ?_
    dsimp only [B₁, P]
    ac_rfl
  have j₂ : A₂ ^ (1 / 2 : ℝ) *
      (C * eLpNorm g q volume * (H h * T (low f))) ≤ B₂ * P := by
    refine (mul_le_mul_right (mul_le_mul' (mul_le_mul_right hDq _) (mul_le_mul_right hb₁ _))
      _).trans_eq ?_
    dsimp only [B₂, P]
    ac_rfl
  have j₃ : A₃ ^ (1 / 2 : ℝ) * (C * eLpNorm g q volume * (H h * T f)) ≤ B₃ * P := by
    refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hDq _) _) _).trans_eq ?_
    dsimp only [B₃, P]
    ac_rfl
  have j₄ : C₄ ^ (1 / 2 : ℝ) * (eLpNorm g 2 volume * (H (low h) * T f)) ≤ B₄ * P := by
    refine (mul_le_mul_right (mul_le_mul' hD₂ (mul_le_mul_left hb₄ _)) _).trans_eq ?_
    dsimp only [B₄, P]
    ac_rfl
  refine (enorm_groupedWeakCollisionSum_le χ K φ (ψ₁) g h f N).trans ?_
  dsimp only
  conv_lhs =>
    arg 2
    simp only [hP]
  simp only [χ.fourierMultiplier_block_sum]
  refine (add_le_add (add_le_add (add_le_add (H₁.trans j₁) (H₂.trans j₂))
    (H₃.trans j₃)) (H₄.trans j₄)).trans_eq ?_
  rw [← add_mul, ← add_mul, ← add_mul]
  dsimp only [P, D, H, T]
  ac_rfl

/-- Uniform finite frequency estimate for the low kinetic block in (2.15).
The first input is controlled by the sum of its L¹ and L² norms. -/
theorem HasAngularTailBound.exists_enorm_groupedWeakCollisionSum_low_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, ∃ φa : ℕ → ℝ → ℝ,
      Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      (∀ j, Continuous (φa j) ∧ Integrable (fun z : Vel 3 => (φa j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φa j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
      ∀ (N : ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖groupedWeakCollisionSum χ K φ φa g h f N‖ₑ ≤
        B * (eLpNorm g 1 volume + eLpNorm g 2 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  obtain ⟨B, hB, φ, φa, hφ, hRep, hRepa, hbd⟩ :=
    h.exists_enorm_groupedWeakCollisionSum_low_le_of_rates (r := r) (R := r)
      hf hs₀ hs (by linarith) (by linarith) le_rfl hr h hs₀ hs (by linarith)
      (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num))
      (by linarith) (by linarith) hb hab χ hχ hρ
  refine ⟨B, hB, φ, φa, hφ, hRep, hRepa, fun N g H T hg hH hT => (hbd N g H T hg hH hT).trans ?_⟩
  gcongr
  split_ifs
  · exact le_add_self
  · rfl

/-- The low kinetic-block bound in the angular limit with explicit annular decay. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_low_kineticPower_le_of_rates
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hr : r ≤ min (γ + 2 * s + 3 / 2) (3 / 4)) (hr₀ : 0 < r)
    {t : ℝ} {C' : ℝ≥0} (h' : HasAngularTailBound K t C')
    (ht₀ : 0 < t) (ht : t < 1) (hγt : -(3 / 2 : ℝ) < γ + 2 * t)
    {R : ℝ} (hRb : R ≤ γ + 2 * t + 3 / 2) (hR : R < 1)
    (hRa : 0 < R + a) (horder : 2 * t - R ≤ 2 * s)
    (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (if γ + 2 * s ≤ 0 then eLpNorm g 2 volume
          else eLpNorm g 1 volume + eLpNorm g 2 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  obtain ⟨B, hB, φ, φa, hφ, hφrep, hRep, hgrouped⟩ :=
    h.exists_enorm_groupedWeakCollisionSum_low_le_of_rates
      hf hs₀ hs hγ hγs hr hr₀ h' ht₀ ht hγt hRb hR hRa horder hb hab χ hχ hρ
  refine ⟨B, hB, φ, hφ, hφrep, ?_⟩
  have hK := h.hasFiniteMomentumTransfer (by decide) hs
  have hphys (z : Vel 3) : ((‖z‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 z = (φ ‖z‖ : ℂ) := by
    rw [hφrep, Besov.Cutoff.block_zero, Besov.Cutoff.lowSchwartz_apply, Complex.ofReal_mul]
  have hmoment (n : ℕ) : Integrable (fun z : Vel 3 => φ ‖z‖ * ‖z‖ ^ n) := by
    refine (integrable_norm_pow_mul_low_kineticPower χ hγ n).re.congr (ae_of_all _ fun z => ?_)
    change (((‖z‖ ^ n : ℝ) • (((‖z‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 z)) : ℂ).re = _
    rw [hphys, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hpi : Integrable (fun v : Vel 3 => φ ‖v‖) := by
    simpa only [pow_zero, mul_one] using hmoment 0
  have hpm := integrable_radial_remainderWeight_of_moments hK hφ
    (by simpa only [pow_one] using hmoment 1) (hmoment 2)
  have hφa (j : ℕ) : Integrable (fun v : Vel 3 => φa j ‖v‖) := by
    simpa using ((hRep j).2.1).re
  have hex (j : ℕ) : ∃ W : 𝓢(Vel 3, ℂ), (∀ z, (φa j ‖z‖ : ℂ) = W z) ∧
      𝓕 (fun z : Vel 3 => (φa j ‖z‖ : ℂ)) =
        separatedKineticSymbol ρ j (𝓕 (fun z : Vel 3 => (φ ‖z‖ : ℂ))) := by
    obtain ⟨ψ, -, -, hInv, hFourier⟩ :=
      exists_real_profile_fourier_annular_low_kineticPower χ hχ hρ hγ j
    obtain ⟨W, hW⟩ := exists_schwartz_fourierInv_cutoff_low_kineticPower χ hρ hγ j
    have he (z : Vel 3) : (φa j ‖z‖ : ℂ) = (ψ ‖z‖ : ℂ) :=
      ((hRep j).2.2 z).trans (hInv z).symm
    refine ⟨W, fun z => ((hRep j).2.2 z).trans (hW z).symm, ?_⟩
    rw [funext he, ← funext hphys]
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

/-- The low kinetic-block estimate (2.15) on real Schwartz inputs, with no angular cutoff. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_low_kineticPower_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (eLpNorm g 1 volume + eLpNorm g 2 volume) *
          (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  obtain ⟨B, hB, φ, hφ, hRep, hbd⟩ :=
    h.exists_enorm_signedWeakCollision_low_kineticPower_le_of_rates (r := r) (R := r)
      hf hs₀ hs (by linarith) (by linarith) le_rfl hr h hs₀ hs (by linarith)
      (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num))
      (by linarith) (by linarith) hb hab χ hχ hρ
  refine ⟨B, hB, φ, hφ, hRep, fun g H T hg hH hT => (hbd g H T hg hH hT).trans ?_⟩
  gcongr
  split_ifs
  · exact le_add_self
  · rfl

end KineticTheory.Boltzmann.NonCutoff
