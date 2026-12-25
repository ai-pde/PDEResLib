import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.BoundedCutoffInputBound
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.WeakForm.SchwartzTruncation
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SeparatedCutoffAssembly
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedLowBlocks
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.DifferentiatedBernstein

/-!
# Separated weak-form estimate with a bounded weighted profile

The input and cancellation terms retain separate coefficients for subsequent
kinetic and incoming frequency localization. The second theorem specializes to the
separated Littlewood–Paley blocks with an `L¹` incoming block; it is the common step of the
high, Maxwell and positive-power low blocks of He, Lemma 2.1.
-/

open MeasureTheory Filter Metric
open scoped Convolution ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Uniform assembly of the bounded-weight input difference and the
(L^2) cancellation pairing for He, Lemma 2.1. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_le_of_weighted_bound
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → ∀ P : 𝓢(Vel 3, ℂ), (∀ z, (φ ‖z‖ : ℂ) = P z) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ u > 0, |φ u| ≤ M * u ^ (-2 * s)) →
      ∀ {g : Vel 3 → ℝ}, Integrable g →
      ∀ {Q : ℝ≥0∞},
        (∀ ε, 0 < ε → ε < Real.pi / 2 → ∀ F : 𝓢(Vel 3, ℂ),
          let S : Vel 3 → ℂ := fun z =>
            (cancellationKernel 3 (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
          ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun w => (g w : ℂ))) v * F v‖ₑ ≤
            Q * (eLpNorm g 2 volume * eLpNorm F 2 volume)) →
      ∀ (l : ℕ) (H T : 𝓢(Vel 3, ℂ)), (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
      (∀ ξ, 𝓕 (H : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) →
      ‖signedWeakCollision K φ g (fun v => (H v).re) T‖ₑ ≤
        (A * ENNReal.ofReal (M * ((2 : ℝ) ^ l) ^ (2 * s)) * eLpNorm g 1 volume +
          B * Q * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ)) * eLpNorm g 2 volume) *
        (eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  let D := displacementConst 3 s C
  -- `E` is the Bernstein constant for the Hessian of a block with Fourier support in `|ξ| < 2L`.
  let E := ENNReal.ofReal (9 * (4 * Real.pi) ^ 2)
  let A := D * (ENNReal.ofReal (2 ^ (1 - s)) * E + 2 * ENNReal.ofReal (2 ^ s))
  let B := volume (ball (0 : Vel 3) 1) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ))
  have hA : A ≠ ⊤ := by
    have := displacementConst_ne_top 3 s C
    dsimp [A, D, E]
    finiteness
  have hB : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top
  refine ⟨A, B, hA, hB, ?_⟩
  intro φ hφ P hP M hM hΦ g hg Q hQ l H T hHr hTr hHs
  set L := (2 : ℝ) ^ l
  have hφi : Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) := P.integrable.congr
    (ae_of_all _ fun z => (hP z).symm)
  let Hᵣ := H.postcompCLM Complex.reCLM
  have hnH : eLpNorm Hᵣ 2 volume = eLpNorm H 2 volume := by
    apply eLpNorm_congr_norm_ae
    exact ae_of_all _ fun v => by
      have hv : ((H v).re : ℂ) = H v := Complex.ext (by simp) (by simp [hHr v])
      rw [← hv, Complex.norm_real]
      rfl
  have hgC : Integrable (fun v => (g v : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  let r := L⁻¹
  have hL : 0 < L := pow_pos (by norm_num) _
  have hr : 0 < r := inv_pos.mpr hL
  have hpow : r ^ (-2 * s) = L ^ (2 * s) := by
    rw [show r = L⁻¹ from rfl, Real.inv_rpow hL.le, ← Real.rpow_neg hL.le]
    congr 1
    ring
  have hscale : ENNReal.ofReal (r ^ (2 - 2 * s)) * ENNReal.ofReal (L ^ 2) =
      ENNReal.ofReal (L ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), show r = L⁻¹ from rfl, Real.inv_rpow hL.le,
      ← Real.rpow_neg hL.le, ← Real.rpow_natCast, ← Real.rpow_add hL]
    congr 2
    ring
  have hHess : eLpNorm (fderiv ℝ (fderiv ℝ Hᵣ)) 2 volume ≤
      E * ENNReal.ofReal (L ^ 2) * eLpNorm H 2 volume := by
    have hb := FourierL2.eLpNorm_fderiv_fderiv_re_le_of_fourier_support_ball H
      (R := 2 * L) (by positivity) (fun ξ hξ => (hHs ξ hξ).le)
    have he : (Module.finrank ℝ (Vel 3) : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((2 * Real.pi * (2 * L)) ^ 2) = E * ENNReal.ofReal (L ^ 2) := by
      rw [finrank_euclideanSpace_fin]
      norm_num only [Nat.cast_ofNat, show (3 : ℝ≥0∞) ^ 2 = 9 by norm_num]
      rw [← ENNReal.ofReal_ofNat (n := 9), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (9 * (2 * Real.pi * (2 * L)) ^ 2) =
        ENNReal.ofReal ((9 * (4 * Real.pi) ^ 2) * L ^ 2)
      congr 1
      ring
    rw [he] at hb
    exact hb
  have hlim := h.tendsto_signedWeakCollision_angularTruncation_of_schwartz
    (by decide) hs₀ hs hφ P hP hg Hᵣ.integrable T
  refine le_of_tendsto hlim.enorm ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.pi / 2 by positivity)] with ε hε
  rw [h.signedWeakCollision_angularTruncation_eq_partner_first
    (by decide) hε.1 hφ hφi hg Hᵣ T]
  refine (enorm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · -- The input difference `D₁`, with the bounded weight `|φ(u)| ≤ M u^{-2s}`.
    refine (h.enorm_partnerInputDifference_le_of_weighted_bound hforward
      (by decide) hs₀ hs hr hε.1 hφ hφi hM hΦ hg.aemeasurable Hᵣ T).trans ?_
    change ENNReal.ofReal M * D * (eLpNorm g 1 volume * eLpNorm T 2 volume) *
      (ENNReal.ofReal (2 ^ (1 - s) * r ^ (2 - 2 * s)) *
        eLpNorm (fderiv ℝ (fderiv ℝ Hᵣ)) 2 volume +
        2 * ENNReal.ofReal (2 ^ s * r ^ (-2 * s)) * eLpNorm Hᵣ 2 volume) ≤ _
    refine (mul_le_mul_right (add_le_add
      (mul_le_mul_right hHess _) (mul_le_mul_right (le_of_eq hnH) _)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hpow,
      ENNReal.ofReal_mul hM]
    rw [show ENNReal.ofReal ((2 : ℝ) ^ (1 - s)) * ENNReal.ofReal (r ^ (2 - 2 * s)) *
      (E * ENNReal.ofReal (L ^ 2) * eLpNorm H 2 volume) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 - s)) * E * ENNReal.ofReal (L ^ (2 * s)) *
        eLpNorm H 2 volume by rw [← hscale]; ac_rfl]
    dsimp only [A]
    simp only [mul_add, add_mul]
    congr 1 <;> ac_rfl
  · -- The product difference `D₂`, through the cancellation pairing and Bernstein.
    let F := SchwartzMap.smulLeftCLM ℂ (H : Vel 3 → ℂ) T
    have hF (v : Vel 3) : F v = H v * T v :=
      SchwartzMap.smulLeftCLM_apply_apply H.hasTemperateGrowth T v
    let p (v : Vel 3) := Hᵣ v * (T v).re
    have hp : Measurable p :=
      Hᵣ.continuous.measurable.mul
        (Complex.continuous_re.comp T.continuous).measurable
    have hFr (v : Vel 3) : F v = (p v : ℂ) := by
      have heH : ((H v).re : ℂ) = H v := Complex.ext (by simp) (by simp [hHr v])
      have heT : ((T v).re : ℂ) = T v := Complex.ext (by simp) (by simp [hTr v])
      change F v = ((H v).re * (T v).re : ℝ)
      rw [hF, Complex.ofReal_mul, heH, heT]
    rw [h.partnerProductDifference_angularTruncation_eq_ofReal
      (by decide) hε.1 hφ hφi g Hᵣ T hTr]
    rw [h.integral_cutoff_productDifference_eq_fourier
      hforward (by decide) hε.1 hε.2 φ hφ hφi hg hp F hFr,
      ← h.integral_cancellationKernel_convolution_mul_eq hε.1 hε.2 φ hφ hφi hgC F]
    have hb := FourierL2.eLpNorm_schwartz_mul_le_of_fourier_support_ball
      H T (show 0 < 2 * L by positivity) hHs
    simp_rw [← hF] at hb
    rw [finrank_euclideanSpace_fin, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hL.le,
      ENNReal.ofReal_mul (by positivity)] at hb
    exact (hQ ε hε.1 hε.2 F).trans ((mul_le_mul_right (mul_le_mul_right hb _) _).trans_eq
      (by dsimp only [B]; ac_rfl))

/-- A radial weighted bound `‖v‖^{2s} |φ(‖v‖)| ≤ a` is the pointwise bound
`|φ(u)| ≤ a u^{-2s}` of the bounded-weight estimate. -/
theorem abs_le_mul_rpow_neg_of_norm_rpow_mul_abs_le {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {a s : ℝ}
    (hb : ∀ v : Vel d, ‖v‖ ^ (2 * s) * |φ ‖v‖| ≤ a) (u : ℝ) (hu : 0 < u) :
    |φ u| ≤ a * u ^ (-2 * s) := by
  let e : Vel d := EuclideanSpace.single 0 1
  have hv : ‖u • e‖ = u := by simp [e, norm_smul, abs_of_pos hu]
  have h := hb (u • e)
  rw [hv] at h
  rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hu.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).2 (by simpa only [mul_comm] using h)

/-- He, Lemma 2.1, on the separated Littlewood–Paley blocks `Δ_j g`, `Δ_l h` (`l + 5 ≤ j`) and
the wide output projection of `f`, for a kinetic profile with `|φ(u)| ≤ a u^{-2s}` whose
cancellation pairing on the incoming shell is bounded by `Q`. Bernstein's inequality puts the
incoming block in `L¹`. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_blocks_le_of_bounds
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → ∀ W : 𝓢(Vel 3, ℂ), (∀ z, (φ ‖z‖ : ℂ) = W z) →
      ∀ {a : ℝ}, 0 ≤ a → (∀ u > 0, |φ u| ≤ a * u ^ (-2 * s)) →
      ∀ {j : ℕ} {Q : ℝ≥0∞},
        (∀ ε, 0 < ε → ε < Real.pi / 2 → ∀ {G : Vel 3 → ℂ}, Integrable G →
          Function.support (𝓕 G) ⊆ separatedInputShell j → ∀ F : 𝓢(Vel 3, ℂ),
          let S : Vel 3 → ℂ := fun z =>
            (cancellationKernel 3 (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
          ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] G) v * F v‖ₑ ≤
            Q * (eLpNorm G 2 volume * eLpNorm F 2 volume)) →
      ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          (A * ENNReal.ofReal (a * ((2 : ℝ) ^ l) ^ (2 * s)) +
            B * Q * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ))) *
          (eLpNorm (χ.schwartzBlockOp j g) 1 volume * eLpNorm (χ.schwartzBlockOp l h) 2 volume *
            eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  obtain ⟨A, B, hA, hB, hBound⟩ :=
    h.exists_enorm_signedWeakCollision_separated_le_of_weighted_bound hforward hs₀ hs
  obtain ⟨D, hD, hBern⟩ := χ.exists_eLpNorm_schwartzBlockOp_two_le_one
  refine ⟨A, B * D, hA, ENNReal.mul_ne_top hB hD, ?_⟩
  intro φ hφ W hWφ a ha hw j Q hCut l hgap g h f hg hh hf
  obtain ⟨hGr, hHr, hTr, hGs, hHs⟩ :=
    separated_schwartz_blocks_im_eq_zero_and_support χ hχ (show 1 ≤ j by omega) g h f hg hh hf
  set G := χ.schwartzBlockOp j g
  let gᵣ := G.postcompCLM Complex.reCLM
  have hGe : (fun v => ((gᵣ v : ℝ) : ℂ)) = (G : Vel 3 → ℂ) :=
    funext (PDEResLib.ofReal_postcompCLM_re_apply hGr)
  have hGn (p : ℝ≥0∞) : eLpNorm gᵣ p volume = eLpNorm G p volume :=
    PDEResLib.eLpNorm_postcompCLM_re_eq hGr p volume
  have hb := hBound hφ W hWφ ha hw gᵣ.integrable (Q := Q) (fun ε hε hεπ F => by
    dsimp only
    rw [hGe, hGn]
    exact hCut ε hε hεπ G.integrable hGs F) l _ _ hHr hTr hHs
  rw [hGn 1, hGn 2] at hb
  -- Bernstein: `‖Δ_j g‖_{L²} ≤ N^{3/2} D ‖Δ_j g‖_{L¹}`.
  have hG : eLpNorm G 2 volume ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (3 / 2 : ℝ)) *
      (D * eLpNorm G 1 volume) := by
    have hb := hBern j g
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hb
    exact hb
  refine hb.trans ((mul_le_mul_left (add_le_add le_rfl (mul_le_mul_right hG _)) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ l) ^ (3 / 2 : ℝ))]
  ring

end KineticTheory.Boltzmann.NonCutoff
