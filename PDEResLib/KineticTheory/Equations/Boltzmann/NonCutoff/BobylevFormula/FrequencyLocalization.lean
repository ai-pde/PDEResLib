import PDEResLib.KineticTheory.Equations.Boltzmann.CollisionGeometry.Geometry
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.KineticBlocks.RegularKineticWindow
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier

/-!
# Localization of the kinetic symbol in the separated Fourier interactions

In He, §2 before (2.3), the arguments of the kinetic Fourier transform are
`η` and `η - ξ⁻`. For the separated terms `W₁` and `W₄` both arguments stay
in an annulus. Thus the kinetic symbol can be multiplied by a smooth annular
cutoff independently of the frequency projection on the test function.
-/

open Set
open scoped FourierTransform RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- If the incoming and output frequencies are close, both arguments of the
kinetic Fourier transform are in a common annulus on the forward hemisphere. -/
theorem norm_sub_postVelStar_mem_Icc_of_close {η ξ σ : Vel d} {a b : ℝ}
    (ha : 0 ≤ a) (hηa : a ≤ ‖η‖) (hηb : ‖η‖ ≤ b) (hclose : ‖ξ - η‖ ≤ a / 8)
    (hσ : ‖σ‖ = 1) (hforward : 0 ≤ ⟪ξ, σ⟫) :
    ‖η - postVelStar ξ 0 σ‖ ∈ Icc (a / 4) (3 * b) := by
  have hξlower : ‖η‖ ≤ ‖ξ‖ + ‖ξ - η‖ := by
    simpa only [sub_sub_cancel, norm_sub_rev] using norm_sub_le ξ (ξ - η)
  have hξupper : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    simpa only [sub_sub_cancel, norm_sub_rev, add_comm] using norm_sub_le η (η - ξ)
  have hplus := half_norm_le_norm_postVel_zero hσ hforward
  have heq : postVel ξ 0 σ = (η - postVelStar ξ 0 σ) + (ξ - η) := by
    calc
      postVel ξ 0 σ = ξ - postVelStar ξ 0 σ :=
        eq_sub_iff_add_eq.mpr (by simpa using postVel_add_postVelStar ξ 0 σ)
      _ = _ := by abel
  have hlower : ‖postVel ξ 0 σ‖ ≤ ‖η - postVelStar ξ 0 σ‖ + ‖ξ - η‖ := by
    rw [heq]
    exact norm_add_le _ _
  have hupper := (norm_sub_le η (postVelStar ξ 0 σ)).trans
    (add_le_add_right (norm_postVelStar_zero_le ξ hσ) ‖η‖)
  exact ⟨by linarith, by linarith⟩

/-- If the output frequency is small relative to the incoming shell, the
arguments remain in an annulus for every direction on the sphere. -/
theorem norm_sub_postVelStar_mem_Icc_of_small {η ξ σ : Vel d} {a b : ℝ}
    (ha : 0 ≤ a) (hηa : a ≤ ‖η‖) (hηb : ‖η‖ ≤ b) (hsmall : ‖ξ‖ ≤ a / 2)
    (hσ : ‖σ‖ = 1) :
    ‖η - postVelStar ξ 0 σ‖ ∈ Icc (a / 4) (3 * b) := by
  have hminus := norm_postVelStar_zero_le ξ hσ
  have hlower : ‖η‖ ≤ ‖η - postVelStar ξ 0 σ‖ + ‖postVelStar ξ 0 σ‖ := by
    simpa only [sub_add_cancel] using norm_add_le (η - postVelStar ξ 0 σ) (postVelStar ξ 0 σ)
  have hupper := norm_sub_le η (postVelStar ξ 0 σ)
  exact ⟨by linarith, by linarith⟩

/-- The kinetic Fourier multiplier can be localized pointwise in both
separated interactions. The two alternatives correspond to `W₁` and `W₄`
in He, (2.3). -/
theorem sub_kineticSymbol_eq_of_annular_multiplier {η ξ σ : Vel d} {a b : ℝ}
    (ha : 0 ≤ a) (hηa : a ≤ ‖η‖) (hηb : ‖η‖ ≤ b) (hσ : ‖σ‖ = 1)
    (hsep : (‖ξ - η‖ ≤ a / 8 ∧ 0 ≤ ⟪ξ, σ⟫) ∨ ‖ξ‖ ≤ a / 2)
    {m : Vel d → ℂ} (hm : ∀ z, ‖z‖ ∈ Icc (a / 4) (3 * b) → m z = 1)
    (F : Vel d → ℂ) :
    m (η - postVelStar ξ 0 σ) * F (η - postVelStar ξ 0 σ) - m η * F η =
      F (η - postVelStar ξ 0 σ) - F η := by
  have hshift : ‖η - postVelStar ξ 0 σ‖ ∈ Icc (a / 4) (3 * b) := by
    rcases hsep with ⟨hc, hf⟩ | hs
    · exact norm_sub_postVelStar_mem_Icc_of_close ha hηa hηb hc hσ hf
    · exact norm_sub_postVelStar_mem_Icc_of_small ha hηa hηb hs hσ
  rw [hm _ hshift, hm η ⟨by linarith, by linarith⟩, one_mul, one_mul]

/-- A dilated radial cutoff can reproduce both evaluations of the kinetic
symbol on a shell of scale `R`. Its lower support radius is proportional to
`R` even when the test-function window contains zero. -/
theorem sub_kineticSymbol_eq_of_scaled_annular_cutoff
    {η ξ σ : Vel d} {a b R ε : ℝ} {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) (hε : 0 < ε)
    (hR : 0 < R) (hinner : ε < a / 4) (houter : 3 * b < ε⁻¹)
    (hηa : a * R ≤ ‖η‖) (hηb : ‖η‖ ≤ b * R) (hσ : ‖σ‖ = 1)
    (hsep : (‖ξ - η‖ ≤ a * R / 8 ∧ 0 ≤ ⟪ξ, σ⟫) ∨ ‖ξ‖ ≤ a * R / 2)
    (F : Vel d → ℂ) :
    let m : Vel d → ℂ := fun z => AnnularCutoff.cutoff ρ ε (R⁻¹ • z)
    m (η - postVelStar ξ 0 σ) * F (η - postVelStar ξ 0 σ) - m η * F η =
      F (η - postVelStar ξ 0 σ) - F η := by
  dsimp only
  refine sub_kineticSymbol_eq_of_annular_multiplier
    (m := fun z => (AnnularCutoff.cutoff ρ ε (R⁻¹ • z) : ℂ))
    (mul_nonneg (by linarith) hR.le) hηa hηb hσ hsep ?_ F
  intro z hz
  have hnorm : ‖R⁻¹ • z‖ = ‖z‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), div_eq_inv_mul]
  have hlower : a / 4 ≤ ‖z‖ / R :=
    (le_div_iff₀ hR).2 (by have hz' : a * R / 4 ≤ ‖z‖ := hz.1; linarith)
  have hupper : ‖z‖ / R ≤ 3 * b :=
    (div_le_iff₀ hR).2 (by have hz' : ‖z‖ ≤ 3 * (b * R) := hz.2; linarith)
  change (AnnularCutoff.cutoff ρ ε (R⁻¹ • z) : ℂ) = 1
  rw [AnnularCutoff.cutoff_eq_one hρ hε (by rw [hnorm]; exact hinner.trans_le hlower)
    (by rw [hnorm]; exact hupper.trans_lt houter), Complex.ofReal_one]

/-- With the radii in He, a five-step separation suffices for the smooth
kinetic cutoff in both separated interactions. The lower block may have index `-1`. -/
theorem sub_kineticSymbol_eq_of_dyadic_annular_cutoff
    {η ξ σ : Vel d} {p q : ℤ} {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) (hgap : q + 5 ≤ p)
    (hηa : (3 / 4 : ℝ) * (2 : ℝ) ^ p ≤ ‖η‖)
    (hηb : ‖η‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ p) (hσ : ‖σ‖ = 1)
    (hsep : (‖ξ - η‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ q ∧ 0 ≤ ⟪ξ, σ⟫) ∨
      ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ q)
    (F : Vel d → ℂ) :
    let m : Vel d → ℂ := fun z => AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ p)⁻¹ • z)
    m (η - postVelStar ξ 0 σ) * F (η - postVelStar ξ 0 σ) - m η * F η =
      F (η - postVelStar ξ 0 σ) - F η := by
  let R : ℝ := (2 : ℝ) ^ p
  have hR : 0 < R := zpow_pos two_pos _
  have hq : (2 : ℝ) ^ q ≤ R / 32 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgap
    rw [zpow_add₀ two_ne_zero] at h
    norm_num at h
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).2 h
  have hsmall : (8 / 3 : ℝ) * (2 : ℝ) ^ q ≤ (3 / 4 : ℝ) * R / 8 := by linarith
  refine sub_kineticSymbol_eq_of_scaled_annular_cutoff hρ (by norm_num : 0 < (1 / 16 : ℝ))
    hR (by norm_num) (by norm_num) hηa hηb hσ ?_ F
  rcases hsep with ⟨hc, hf⟩ | hs
  · exact Or.inl ⟨hc.trans hsmall, hf⟩
  · exact Or.inr (hs.trans (hsmall.trans (by linarith)))

/-- A scaled annular cutoff is one at both ends of a radial contraction
on the input shell used in the separated interactions. -/
theorem sub_kineticSymbol_smul_eq_of_scaled_annular_cutoff
    {ξ : Vel d} {R c : ℝ} {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (hR : 0 < R) (hξa : R / 2 ≤ ‖ξ‖) (hξb : ‖ξ‖ ≤ 3 * R)
    (hc₁ : 1 / 2 ≤ c) (hc₂ : c ≤ 1) (F : Vel d → ℂ) :
    let m : Vel d → ℂ := fun z => AnnularCutoff.cutoff ρ (1 / 16) (R⁻¹ • z)
    m (c • ξ) * F (c • ξ) - m ξ * F ξ = F (c • ξ) - F ξ := by
  have hm {z : Vel d} (hz₁ : R / 4 ≤ ‖z‖) (hz₂ : ‖z‖ ≤ 3 * R) :
      AnnularCutoff.cutoff ρ (1 / 16) (R⁻¹ • z) = 1 := by
    apply AnnularCutoff.cutoff_eq_one hρ (by norm_num)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), ← div_eq_inv_mul,
        lt_div_iff₀ hR]
      linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), ← div_eq_inv_mul,
        div_lt_iff₀ hR]
      norm_num
      linarith
  have hcξ : R / 4 ≤ ‖c • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ c)]
    nlinarith [mul_le_mul_of_nonneg_right hc₁ (norm_nonneg ξ)]
  have hcξ' : ‖c • ξ‖ ≤ 3 * R := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ c)]
    exact (mul_le_of_le_one_left (norm_nonneg ξ) hc₂).trans hξb
  dsimp only
  rw [hm hcξ hcξ', hm (by linarith) hξb, Complex.ofReal_one, one_mul, one_mul]

/-- On the incoming shell, the cutoff also reproduces the contraction
`ξ ↦ c • ξ` used in the cancellation term of He, Lemma 2.1. -/
theorem sub_kineticSymbol_smul_eq_of_dyadic_annular_cutoff
    {ξ : Vel d} {p : ℤ} {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ)
    (hξa : (3 / 4 : ℝ) * (2 : ℝ) ^ p ≤ ‖ξ‖)
    (hξb : ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ p) {c : ℝ}
    (hc₁ : 1 / 2 ≤ c) (hc₂ : c ≤ 1) (F : Vel d → ℂ) :
    let m : Vel d → ℂ := fun z => AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ p)⁻¹ • z)
    m (c • ξ) * F (c • ξ) - m ξ * F ξ = F (c • ξ) - F ξ := by
  have hR : 0 < (2 : ℝ) ^ p := zpow_pos two_pos _
  exact sub_kineticSymbol_smul_eq_of_scaled_annular_cutoff hρ hR
    (by linarith) (by linarith) hc₁ hc₂ F

/-- The same radial window that reproduces the separated kinetic symbol has
rapid decay on a smooth high physical block, for all nonnegative high frequency indices. -/
theorem exists_rpow_mul_norm_fourierInv_dyadic_annular_high_kineticPower_le
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (φ : 𝓢(Vel d, ℂ))
    (hφc : HasCompactSupport (φ : Vel d → ℂ)) (hφ₀ : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    (γ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ p : ℤ, 0 ≤ p →
      ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ v : Vel d,
      let R := (2 : ℝ) ^ p
      let m : Vel d → ℂ := fun z => AnnularCutoff.cutoff ρ (1 / 16) (R⁻¹ • z)
      let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (L⁻¹ • y)
      ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 Φ ξ) v‖ ≤
        C * L ^ (γ - n) * R ^ (-(n : ℝ)) := by
  let m : Vel d → ℂ := fun z => AnnularCutoff.cutoff ρ (1 / 16) z
  have hcomp : HasCompactSupport m := (AnnularCutoff.hasCompactSupport_cutoff (V := Vel d) hρ
    (show 0 < (1 / 16 : ℝ) by norm_num)).comp_left Complex.ofReal_zero
  have hs := Complex.ofRealCLM.contDiff.comp
    (AnnularCutoff.contDiff_cutoff (V := Vel d) hρ (show 0 < (1 / 16 : ℝ) by norm_num))
  have hsupport : ∀ ξ ∈ tsupport m, (1 / 32 : ℝ) ≤ ‖ξ‖ := by
    apply closure_minimal (t := {ξ : Vel d | (1 / 32 : ℝ) ≤ ‖ξ‖}) _
      (isClosed_le continuous_const continuous_norm)
    intro ξ hξ
    change (1 / 32 : ℝ) ≤ ‖ξ‖
    by_contra! h
    apply hξ
    have hz := AnnularCutoff.cutoff_eq_zero_of_le hρ
      (show 0 < (1 / 16 : ℝ) by norm_num) (by linarith : ‖ξ‖ ≤ (1 / 16 : ℝ) / 2)
    change (AnnularCutoff.cutoff ρ (1 / 16) ξ : ℂ) = 0
    rw [hz, Complex.ofReal_zero]
  let M : 𝓢(Vel d, ℂ) := hcomp.toSchwartzMap hs
  obtain ⟨C, hC, h⟩ := NonCutoff.exists_rpow_mul_norm_fourierInv_annular_high_kineticPower_le
    M φ hcomp (by norm_num) hsupport hφc hφ₀ γ n
  refine ⟨C, hC, fun L hL p hp a ha ha₂ v => ?_⟩
  exact h L ((2 : ℝ) ^ p) hL (one_le_zpow₀ (by norm_num) hp) a ha ha₂ v

end KineticTheory.Boltzmann
