import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Blocks
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.AnnularMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.LocalizedPowers
import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BesovNegativeIndexNorm

/-!
# Regular kinetic factors in annular Fourier windows

The high physical block in He, Proposition 2.2(i), has rapid decay when the
frequency window avoids zero. A window containing the lowest block requires
a different estimate because the dilated physical profile concentrates at zero
frequency. See the discussion in the project design note.
-/

open MeasureTheory Metric Set Module
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- For every `ξ ∈ tsupport ((χ.lowSchwartz 3 - χ.lowSchwartz 0 : 𝓢(Vel d, ℂ)) : Vel d → ℂ)`, `1`
is bounded above by the norm of `ξ`. -/
private theorem le_norm_of_mem_tsupport_lowSchwartz_sub {d : ℕ} (χ : Besov.Cutoff (Vel d)) :
    ∀ ξ ∈ tsupport ((χ.lowSchwartz 3 - χ.lowSchwartz 0 : 𝓢(Vel d, ℂ)) : Vel d → ℂ),
      1 ≤ ‖ξ‖ := by
  have hclosed : IsClosed {ξ : Vel d | 1 ≤ ‖ξ‖} := isClosed_le continuous_const continuous_norm
  apply closure_minimal _ hclosed
  intro ξ hξ
  change 1 ≤ ‖ξ‖
  by_contra! hh
  apply hξ
  have h₀ : χ.low 0 ξ = 1 := χ.low_eq_one (by simpa using hh.le)
  have h₃ : χ.low 3 ξ = 1 := χ.low_eq_one (hh.le.trans (by norm_num))
  simp [h₀, h₃]

/-- The sum of the neighboring Littlewood–Paley window symbols is a dilation of the difference of
two low-frequency cutoffs. -/
private theorem windowSymbol_eq_dilate {d : ℕ} (χ : Besov.Cutoff (Vel d)) (j : ℕ) (ξ : Vel d) :
    let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i
    m ξ = (χ.lowSchwartz 3 - χ.lowSchwartz 0) (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i
  let m₀ : 𝓢(Vel d, ℂ) := χ.lowSchwartz 3 - χ.lowSchwartz 0
  change m ξ = m₀ (((2 : ℝ) ^ j)⁻¹ • ξ)
  have hk := χ.fourierInv_sum_window_blockSchwartz j
  change 𝓕⁻ m = FourierSchwartz.scaledKernel m₀ (pow_pos two_pos j) at hk
  have hk' := congrArg (fun g : 𝓢(Vel d, ℂ) => 𝓕 g) hk
  rw [FourierTransform.fourier_fourierInv_eq] at hk'
  rw [hk', SchwartzMap.fourier_coe, FourierSchwartz.fourier_scaledKernel]

/-- The compactly supported Schwartz test $|v|^γ φ(v)$, where `φ` vanishes near the origin. -/
private def localizedPowerSchwartz {d : ℕ} (φ : 𝓢(Vel d, ℂ))
    (hφc : HasCompactSupport (φ : Vel d → ℂ)) (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    (γ : ℝ) : 𝓢(Vel d, ℂ) := by
  let P : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y
  have hPc : HasCompactSupport P := hφc.mul_left
  have hPs : ContDiff ℝ ∞ P := by
    rw [contDiff_infty]
    exact fun i => PDEResLib.contDiff_norm_rpow_mul_of_eventuallyEq_zero (φ.smooth i) hφ₀
  exact hPc.toSchwartzMap hPs

/-- A smooth compactly supported profile vanishing near zero stays Schwartz
after dilation and multiplication by an arbitrary radial power. -/
theorem exists_schwartz_norm_rpow_mul_dilate {d : ℕ} (φ : 𝓢(Vel d, ℂ))
    (hφc : HasCompactSupport (φ : Vel d → ℂ))
    (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0) (γ : ℝ)
    {L : ℝ} (hL : 0 < L) :
    ∃ P : 𝓢(Vel d, ℂ), ∀ v, P v = ((‖v‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • v) := by
  let Q := localizedPowerSchwartz φ hφc hφ₀ γ
  let P : 𝓢(Vel d, ℂ) :=
    ((L ^ γ : ℝ) : ℂ) • FourierSchwartz.dilate L⁻¹ (inv_ne_zero hL.ne') Q
  refine ⟨P, fun v => ?_⟩
  change ((L ^ γ : ℝ) : ℂ) * (((‖L⁻¹ • v‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • v)) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    Real.mul_rpow (inv_nonneg.mpr hL.le) (norm_nonneg v), ← mul_assoc, Real.inv_rpow hL.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hL _).ne', one_mul]

/-- On an annular frequency scale, the cancellation multiplier of a regular
kinetic block has arbitrary decay in the product of the physical and frequency scales.
This is the regular-block multiplier bound in He, Lemma 2.1. -/
theorem exists_norm_sub_fourier_high_kineticPower_le {d : ℕ}
    (φ : 𝓢(Vel d, ℂ)) (hφc : HasCompactSupport (φ : Vel d → ℂ))
    (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0) (γ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L N c : ℝ}, 0 < L → 0 < N → 1 / 2 ≤ c → c ≤ 1 →
      ∀ ξ : Vel d, N / 2 ≤ ‖ξ‖ →
        let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
        ‖𝓕 Φ (c • ξ) - 𝓕 Φ ξ‖ ≤ C * (1 - c) * L ^ (γ + d - n) * N ^ (-(n : ℝ)) := by
  let P := localizedPowerSchwartz φ hφc hφ₀ γ
  let f : 𝓢(Vel d, ℂ) := 𝓕 P
  obtain ⟨A, hA, h⟩ := FourierDecayTopOrder.exists_norm_sub_smul_schwartz_le f n
  refine ⟨A, hA, ?_⟩
  intro L N c hL hN hc hc₁ ξ hξ
  let x := L • ξ
  have hxN : L * N / 2 ≤ ‖x‖ := by
    simp only [x, norm_smul, Real.norm_of_nonneg hL.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hξ hL.le
  have hdecay := h (mul_pos hL hN) hc hc₁ x hxN
  let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
  have hΦ (ζ : Vel d) : 𝓕 Φ ζ = ((L ^ (γ + (d : ℝ)) : ℝ) : ℂ) * f (L • ζ) := by
    have hf : (P : Vel d → ℂ) = fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y := rfl
    simpa only [Φ, f, SchwartzMap.fourier_coe, hf, finrank_euclideanSpace_fin] using
      PDEResLib.fourier_norm_rpow_mul_rescaled γ (φ : Vel d → ℂ) hL ζ
  change ‖𝓕 Φ (c • ξ) - 𝓕 Φ ξ‖ ≤ _
  rw [hΦ, hΦ, smul_comm L c ξ, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
  change L ^ (γ + (d : ℝ)) * ‖f (c • x) - f x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hdecay (Real.rpow_nonneg hL.le _)).trans_eq ?_
  rw [show (L * N)⁻¹ ^ n = L ^ (-(n : ℝ)) * N ^ (-(n : ℝ)) by
    rw [inv_pow, ← Real.rpow_natCast (L * N) n, ← Real.rpow_neg (mul_pos hL hN).le,
      Real.mul_rpow hL.le hN.le]]
  calc
    _ = A * (1 - c) *
        (L ^ (γ + (d : ℝ)) * L ^ (-(n : ℝ))) * N ^ (-(n : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hL]; simp only [sub_eq_add_neg]

/-- A high physical kinetic block has rapid decay against any scaled
compact frequency multiplier whose support stays away from zero. -/
theorem exists_rpow_mul_norm_fourierInv_annular_high_kineticPower_le {d : ℕ}
    (m φ : 𝓢(Vel d, ℂ)) (hmc : HasCompactSupport (m : Vel d → ℂ))
    {r : ℝ} (hr : 0 < r) (hm₀ : ∀ ξ ∈ tsupport (m : Vel d → ℂ), r ≤ ‖ξ‖)
    (hφc : HasCompactSupport (φ : Vel d → ℂ)) (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    (γ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L N : ℝ, 1 ≤ L → 1 ≤ N →
      ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ v : Vel d,
      let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
      ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m (N⁻¹ • ξ) * 𝓕 Φ ξ) v‖ ≤
        C * L ^ (γ - n) * N ^ (-(n : ℝ)) := by
  let P := localizedPowerSchwartz φ hφc hφ₀ γ
  let f : 𝓢(Vel d, ℂ) := 𝓕 P
  obtain ⟨C, hC, h⟩ :=
    FourierDecayTopOrder.exists_rpow_mul_norm_fourierInv_dilate_mul_dilate_le_of_support_lower_bound
      m f hmc hr hm₀ n
  refine ⟨C, hC, fun L N hL hN a ha ha₂ v => ?_⟩
  let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hΦ (ξ : Vel d) : 𝓕 Φ ξ = ((L ^ (γ + (d : ℝ)) : ℝ) : ℂ) * f (L • ξ) := by
    have hf : (P : Vel d → ℂ) = fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y := rfl
    simpa only [Φ, f, SchwartzMap.fourier_coe, hf, finrank_euclideanSpace_fin] using
      PDEResLib.fourier_norm_rpow_mul_rescaled γ (φ : Vel d → ℂ) hL₀ ξ
  let G : Vel d → ℂ := fun ξ => m (N⁻¹ • ξ) * f (L • ξ)
  have hG : (fun ξ : Vel d => m (N⁻¹ • ξ) * 𝓕 Φ ξ) =
      fun ξ => ((L ^ (γ + (d : ℝ)) : ℝ) : ℂ) • G ξ := by
    funext ξ
    rw [hΦ]
    simp only [G, smul_eq_mul]
    ring
  have hGN := h L N hL hN a ha ha₂ v
  rw [finrank_euclideanSpace_fin] at hGN
  change ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m (N⁻¹ • ξ) * 𝓕 Φ ξ) v‖ ≤ _
  rw [hG, Real.fourierInv_eq_fourier_neg,
    FourierSchwartz.fourier_const_smul_apply, ← Real.fourierInv_eq_fourier_neg,
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL₀.le _), mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hGN (Real.rpow_nonneg hL₀.le _)).trans_eq ?_
  calc
    L ^ (γ + (d : ℝ)) * (C / (L ^ (d + n) * N ^ n)) =
        _ := by
      rw [← Real.rpow_natCast L (d + n), ← Real.rpow_natCast N n,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg hL₀.le, ← Real.rpow_neg hN₀.le]
      push_cast
      calc
        _ = C * (L ^ (γ + (d : ℝ)) * L ^ (-((d : ℝ) + n))) * N ^ (-(n : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hL₀, show γ + (d : ℝ) + -((d : ℝ) + n) = γ - n by ring]

/-- The rapid-decay estimate for the regular high kinetic block in an annular
frequency window. The bound is uniform in both dyadic indices for fixed cutoffs. -/
theorem exists_rpow_mul_norm_fourierInv_window_high_kineticPower_le {d : ℕ}
    (χ : Besov.Cutoff (Vel d)) (φ : 𝓢(Vel d, ℂ))
    (hφc : HasCompactSupport (φ : Vel d → ℂ)) (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    (γ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ v : Vel d,
      let L := (2 : ℝ) ^ k
      let N := (2 : ℝ) ^ j
      let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i
      let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
      ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 Φ ξ) v‖ ≤
        C * L ^ (γ + (d : ℝ) / 2 - n) * N ^ (-(n : ℝ)) := by
  let m₀ : 𝓢(Vel d, ℂ) := χ.lowSchwartz 3 - χ.lowSchwartz 0
  have hm₀c : HasCompactSupport (m₀ : Vel d → ℂ) :=
    (χ.hasCompactSupport_low 3).sub (χ.hasCompactSupport_low 0)
  obtain ⟨C, hC, h⟩ := exists_rpow_mul_norm_fourierInv_annular_high_kineticPower_le m₀ φ hm₀c
    zero_lt_one (le_norm_of_mem_tsupport_lowSchwartz_sub χ) hφc hφ₀ γ n
  refine ⟨C, hC, fun j k a ha ha₂ v => ?_⟩
  let L := (2 : ℝ) ^ k
  let N := (2 : ℝ) ^ j
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  dsimp only
  simp_rw [windowSymbol_eq_dilate χ j]
  refine (h L N hL hN a ha ha₂ v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hN) _)
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- The smooth low kinetic block in Proposition 2.2(i) has rapid frequency
decay, including windows that contain the lowest frequency block.
The result applies to any Schwartz profile, including the Maxwellian-molecule cutoff. -/
theorem exists_rpow_mul_norm_fourierInv_window_schwartz_le {d : ℕ}
    (χ : Besov.Cutoff (Vel d)) (φ : 𝓢(Vel d, ℂ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ v : Vel d,
      let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window j, χ.blockSchwartz i
      ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 (φ : Vel d → ℂ) ξ) v‖ ≤
        C * ((2 : ℝ) ^ (j - 2)) ^ (-(n : ℝ)) := by
  let f : 𝓢(Vel d, ℂ) := 𝓕 φ
  let m₀ : 𝓢(Vel d, ℂ) := χ.lowSchwartz 3 - χ.lowSchwartz 0
  have hm₀c : HasCompactSupport (m₀ : Vel d → ℂ) :=
    (χ.hasCompactSupport_low 3).sub (χ.hasCompactSupport_low 0)
  obtain ⟨C, hC, h⟩ := FourierDecayTopOrder.exists_rpow_mul_norm_fourierInv_dilate_mul_dilate_le
    m₀ f hm₀c (le_norm_of_mem_tsupport_lowSchwartz_sub χ) n
  let g (j : ℕ) : Vel d → ℂ := fun ξ => χ.lowSchwartz (j + 1) ξ * f ξ
  let A (j : ℕ) : ℝ := (∫ ξ, ‖g j ξ‖) + ∫ ξ, ‖iteratedFDeriv ℝ 2 (g j) ξ‖
  let D := max C (max (A 0) (A 1))
  refine ⟨D, hC.trans (le_max_left _ _), fun j a ha ha₂ v => ?_⟩
  by_cases hj : j < 2
  · let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window j, χ.blockSchwartz i
    have hm : m = χ.lowSchwartz (j + 1) :=
      χ.sum_window_blockSchwartz_eq_lowSchwartz (by omega)
    have hg : ContDiff ℝ (2 : ℕ) (g j) := ((χ.lowSchwartz (j + 1)).smooth 2).mul (f.smooth 2)
    have hgs : HasCompactSupport (g j) := (χ.hasCompactSupport_low (j + 1)).mul_right
    have hgi (i : ℕ) (hi : i ≤ 2) : Integrable (iteratedFDeriv ℝ i (g j)) :=
      (hg.continuous_iteratedFDeriv (by exact_mod_cast hi)).integrable_of_hasCompactSupport
        (hgs.iteratedFDeriv i)
    have hn := FourierDecayTopOrder.rpow_mul_norm_fourierInv_le ha
      (by simpa using ha₂) hg hgi v
    change ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 (φ : Vel d → ℂ) ξ) v‖ ≤ _
    rw [hm]
    simp only [Nat.sub_eq_zero_of_le hj.le, pow_zero, Real.one_rpow, mul_one]
    have hAD : A j ≤ D := by
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simpa only [g, f, SchwartzMap.fourier_coe] using hn.trans hAD
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 2 := ⟨j - 2, by omega⟩
    let m : 𝓢(Vel d, ℂ) := ∑ k ∈ Besov.Cutoff.window (i + 2), χ.blockSchwartz k
    let N := (2 : ℝ) ^ i
    have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hm (ξ : Vel d) : m ξ = m₀ (N⁻¹ • ξ) := windowSymbol_eq_dilate χ i ξ
    have hi := h 1 N le_rfl hN a ha ha₂ v
    simp only [one_smul, one_pow, one_mul] at hi
    change ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 (φ : Vel d → ℂ) ξ) v‖ ≤ _
    simp only [Nat.add_sub_cancel]
    simp_rw [hm]
    rw [← SchwartzMap.fourier_coe]
    refine hi.trans ?_
    change C / N ^ n ≤ D * N ^ (-(n : ℝ))
    rw [div_eq_mul_inv, Real.rpow_neg (zero_le_one.trans hN), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- A fixed frequency window, including a low window, has a weighted bound
at the physical scale of the expanding annular block. -/
theorem exists_rpow_mul_norm_fourierInv_mul_high_kineticPower_le {d : ℕ}
    (m φ : 𝓢(Vel d, ℂ))
    (hφc : HasCompactSupport (φ : Vel d → ℂ)) (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ v : Vel d,
      let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
      ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 Φ ξ) v‖ ≤ C * L ^ (γ + a) := by
  let P := localizedPowerSchwartz φ hφc hφ₀ γ
  let f : 𝓢(Vel d, ℂ) := 𝓕 P
  have hf : (f : Vel d → ℂ) = 𝓕 (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y) := by
    dsimp only [f]
    rw [SchwartzMap.fourier_coe]
    rfl
  obtain ⟨C, hC, h⟩ := FourierDecayTopOrder.exists_rpow_mul_norm_fourierInv_smul_mul_le m f
  refine ⟨C, hC, fun L hL a ha ha₂ v => ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let x := L⁻¹ • v
  have hv : L • x = v := by simp [x, smul_smul, hL₀.ne']
  have hr : ‖L • x‖ ^ a = L ^ a * ‖x‖ ^ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL₀, Real.mul_rpow hL₀.le (norm_nonneg _)]
  dsimp only
  rw [← hv, PDEResLib.fourierInv_mul_fourier_norm_rpow_mul_rescaled γ φ m hL₀ x, ← hf,
    hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL₀.le _)]
  have he := h L⁻¹ (inv_nonneg.mpr hL₀.le) (inv_le_one_of_one_le₀ hL) a ha ha₂ x
  calc
    _ = (L ^ γ * L ^ a) * (‖x‖ ^ a * ‖𝓕⁻ (fun ξ => m (L⁻¹ • ξ) * f ξ) x‖) := by ring
    _ ≤ (L ^ γ * L ^ a) * C := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀, mul_comm]

/-- A window equal to one at zero preserves the rescaled profile in the
large-physical-scale limit. This is the obstruction to extending the rapid
decay of He, Proposition 2.2(i), to low-containing windows. -/
theorem tendsto_fourierInv_mul_high_kineticPower_rescaled {d : ℕ}
    (m φ : 𝓢(Vel d, ℂ)) (hm : m 0 = 1)
    (hφc : HasCompactSupport (φ : Vel d → ℂ)) (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    (γ : ℝ) (v : Vel d) :
    Filter.Tendsto (fun L : ℝ =>
      ((L ^ (-γ) : ℝ) : ℂ) *
        𝓕⁻ (fun ξ : Vel d => m ξ *
          𝓕 (fun y : Vel d => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)) ξ) (L • v))
      Filter.atTop (𝓝 (((‖v‖ ^ γ : ℝ) : ℂ) * φ v)) := by
  let P := localizedPowerSchwartz φ hφc hφ₀ γ
  let f : 𝓢(Vel d, ℂ) := 𝓕 P
  have hf : (f : Vel d → ℂ) = 𝓕 (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y) := by
    dsimp only [f]
    rw [SchwartzMap.fourier_coe]
    rfl
  have hInv : 𝓕⁻ (f : Vel d → ℂ) v = ((‖v‖ ^ γ : ℝ) : ℂ) * φ v := by
    rw [← SchwartzMap.fourierInv_coe]
    change (𝓕⁻ (𝓕 P) : 𝓢(Vel d, ℂ)) v = _
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  have ht := (FourierDecayTopOrder.tendsto_fourierInv_mul_smul_of_eq_one m f hm v).comp
    tendsto_inv_atTop_zero
  rw [hInv] at ht
  apply ht.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only [Function.comp_apply]
  rw [PDEResLib.fourierInv_mul_fourier_norm_rpow_mul_rescaled γ φ m hL v, ← hf,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

end KineticTheory.Boltzmann.NonCutoff
