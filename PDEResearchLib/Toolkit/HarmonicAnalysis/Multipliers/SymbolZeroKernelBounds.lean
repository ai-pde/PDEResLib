import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.SymbolClassZero

import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.HomogeneousKernelAnnulusBounds
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers

/-!
# Calderón–Zygmund kernel bounds for symbols of order `0`

Let `a : V → ℂ` be a smooth, compactly supported symbol of order `0` on a `d`-dimensional real
inner product space (`SymbolClassZero.IsSymbolZero N A a`: `‖w‖^j ‖D^j a(w)‖ ≤ A j` for `j ≤ N`,
`w ≠ 0`). Its inverse Fourier transform `K = 𝓕⁻ a` satisfies the Calderón–Zygmund kernel bounds

  `‖x‖^d ‖K(x)‖ ≤ C`,  `‖x‖^{d+1} ‖∇K(x)‖ ≤ C'`   (`x ≠ 0`),

with constants depending only on `d`, the symbol constants `A` and a fixed smooth profile `η`
(`AnnularCutoff.IsProfile`) used to split frequencies — **not** on the support of `a`
(`exists_norm_fourierInv_le`, `exists_norm_fderiv_fourierInv_le`). This is the uniformity in `ε`
needed for the truncated multipliers `Ψ_ε m` of Calderón–Zygmund theory.

Proof: fix `x ≠ 0` and split `a = a(1 − φ) + aφ` with `φ(w) = η(‖x‖‖w‖)` (`= 0` for
`‖w‖ ≤ 1/(2‖x‖)`, `= 1` for `‖w‖ ≥ 1/‖x‖`).
* Low frequencies: `‖𝓕⁻(a(1−φ))(x)‖ ≤ ‖a(1−φ)‖₁ ≤ A₀(1+B) |B(0, 1/‖x‖)| = C ‖x‖^{−d}`.
* High frequencies: `aφ` is again a symbol of order `0` with constants independent of `x`
  (`IsSymbolZero.mul`, dilation structure of `φ`) and vanishes for `‖w‖ ≤ 1/(2‖x‖)`, so the
  top-order decay estimate `‖x‖^{d+1} ‖𝓕⁻(aφ)(x)‖ ≤ ∫ ‖D^{d+1}(aφ)‖` (`FourierDecayTopOrder`) and
  `∫_{‖w‖ > 1/(4‖x‖)} ‖w‖^{−d−1} dw = σ · 4‖x‖` (`HomogeneousKernelAnnulus`) give `C ‖x‖^{−d}`.
* Gradient: `∇𝓕⁻a (x) = 𝓕(−2πi ⟪·,y⟫ a)(−x)` in direction `y`; the symbol `⟪·,y⟫ aφ` has order `1`
  (Leibniz with the linear functional `⟪·,y⟫`, whose derivatives of order `≥ 2` vanish), and the
  same argument with `d+2` derivatives gives `C ‖x‖^{−d−1}`.
-/

open MeasureTheory Real Set Filter Topology SymbolClassZero AnnularCutoff Metric
open scoped FourierTransform ContDiff

noncomputable section

namespace SymbolZeroKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `(n : ℕ∞ω) ≤ ∞` (`∞ = ((⊤ : ℕ∞) : ℕ∞ω)`). -/
theorem natCast_le_infty (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ :=
  _root_.Library.SymbolZeroKernel.natCast_le_infty n

/-! ### Linearity, differentiability and derivative of `𝓕⁻` -/

/-- If `f` is integrable and `g` is integrable, then the inverse Fourier transform of `f + g`
equals `𝓕⁻ f + 𝓕⁻ g`. -/
theorem fourierInv_add {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g :=
  _root_.Library.SymbolZeroKernel.fourierInv_add hf hg

/-- If `f` is integrable and `g` is integrable, then the inverse Fourier transform of `f - g`
equals `𝓕⁻ f - 𝓕⁻ g`. -/
theorem fourierInv_sub {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f - g) = 𝓕⁻ f - 𝓕⁻ g :=
  _root_.Library.SymbolZeroKernel.fourierInv_sub hf hg

/-- If `f` is continuous and `f` has compact support, then `𝓕⁻ f` is differentiable. -/
theorem differentiable_fourierInv_of_hasCompactSupport {f : V → E} (hf : Continuous f)
    (hc : HasCompactSupport f) : Differentiable ℝ (𝓕⁻ f) :=
  _root_.Library.SymbolZeroKernel.differentiable_fourierInv_of_hasCompactSupport hf hc

/-! ### Derivatives of continuous linear maps vanish from order `2` on -/

/-- Derivatives vanish where the function vanishes on a ball. -/
theorem iteratedFDeriv_eq_zero_of_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : V → G} {w : V} {r : ℝ} (hr : 0 < r) (h : ∀ v ∈ ball w r, g v = 0) (N : ℕ) :
    iteratedFDeriv ℝ N g w = 0 :=
  _root_.Library.SymbolZeroKernel.iteratedFDeriv_eq_zero_of_ball hr h N

/-! ### Elementary integral bounds -/

/-- Integral of a nonnegative function supported in a closed ball and bounded a.e. there. -/
theorem integral_le_of_closedBall {g : V → ℝ} {R C : ℝ} (hg0 : ∀ w, 0 ≤ g w)
    (hg : ∀ᵐ w, w ∈ closedBall (0 : V) R → g w ≤ C) (hsupp : ∀ w : V, R < ‖w‖ → g w = 0) :
    ∫ w, g w ≤ C * volume.real (closedBall (0 : V) R) :=
  _root_.Library.SymbolZeroKernel.integral_le_of_closedBall hg0 hg hsupp

/-- **Exterior decay integral**: if `‖w‖^{d+1} ‖g w‖ ≤ K` for `‖w‖ > s` and `g = 0` for
`‖w‖ ≤ s`, then `∫ ‖g‖ ≤ K σ / s`, `σ = |S^{d−1}|`. -/
theorem integral_norm_le_of_decay [Nontrivial V] {g : V → E} (hg : Integrable g) {K s : ℝ}
    (hs : 0 < s)
    (hdecay : ∀ w : V, s < ‖w‖ → ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖g w‖ ≤ K)
    (hzero : ∀ w : V, ‖w‖ ≤ s → g w = 0) :
    ∫ w, ‖g w‖ ≤ K * ((volume : Measure V).toSphere.real univ * s⁻¹) :=
  _root_.Library.SymbolZeroKernel.integral_norm_le_of_decay hg hs hdecay hzero

/-! ### Smoothness of the dilated profile -/

/-- `w ↦ η(t‖w‖)` is `C^∞` (it vanishes near the origin). -/
theorem contDiff_profile_mul_norm {η : ℝ → ℝ} (hη : IsProfile η) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun w : V => η (t * ‖w‖)) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.SymbolZeroKernel.contDiff_profile_mul_norm hη ht

/-! ### The kernel bounds -/

/-- **Kernel bound.** For a profile `η` and symbol constants `A` there is `C = C(d, A, η)` such that
every smooth compactly supported symbol `a` of order `0` (up to order `d+1`, constants `A`) has
`‖x‖^d ‖𝓕⁻ a (x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 1) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ a x‖ ≤ C := by
  obtain ⟨Aη, hAη⟩ := exists_isSymbolZero_profileLow (V := V) hη (Module.finrank ℝ V + 1)
  obtain ⟨B, -, hB⟩ := exists_bound hη
  refine ⟨A 0 * (1 + B) * volume.real (ball (0 : V) 1) +
    4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1),
    fun a ha hac hsym x hx => ?_⟩
  haveI : Nontrivial V := nontrivial_of_ne x 0 hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  -- the frequency cutoff `φ(w) = η(‖x‖‖w‖)`
  obtain ⟨φ, hφdef⟩ : ∃ φ : V → ℝ, φ = fun w => η (‖x‖ * ‖w‖) := ⟨_, rfl⟩
  have hφsym : IsSymbolZero (Module.finrank ℝ V + 1) Aη φ := hφdef ▸ hAη ‖x‖ hx0
  have hφsmooth : ContDiff ℝ ∞ φ := hφdef ▸ contDiff_profile_mul_norm hη hx0
  have hφzero : ∀ w : V, ‖x‖ * ‖w‖ ≤ 1 / 2 → φ w = 0 := fun w hw => by
    rw [hφdef]; exact hη.eq_zero _ hw
  have hφone : ∀ w : V, 1 ≤ ‖x‖ * ‖w‖ → φ w = 1 := fun w hw => by
    rw [hφdef]; exact hη.eq_one _ hw
  have hφbound : ∀ w : V, |φ w| ≤ B := fun w => by rw [hφdef]; exact hB _
  -- the two pieces
  obtain ⟨L, hLdef⟩ : ∃ L : V → ℂ, L = fun w => a w * ((1 - φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : V → ℂ, H = fun w => a w * ((φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsplit : a = L + H := by
    funext w
    rw [hLdef, hHdef, Pi.add_apply]
    push_cast
    ring
  have hLc : Continuous L := by
    rw [hLdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub
      hφsmooth.continuous))
  have hHc : Continuous H := by
    rw [hHdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp hφsmooth.continuous)
  have hLs : HasCompactSupport L := by rw [hLdef]; exact hac.mul_right
  have hHs : HasCompactSupport H := by rw [hHdef]; exact hac.mul_right
  have hsum : 𝓕⁻ a x = 𝓕⁻ L x + 𝓕⁻ H x := by
    rw [hsplit, fourierInv_add (hLc.integrable_of_hasCompactSupport hLs)
      (hHc.integrable_of_hasCompactSupport hHs), Pi.add_apply]
  -- low frequencies
  have hA0 : ∀ w : V, w ≠ 0 → ‖a w‖ ≤ A 0 := fun w hw => by
    have := hsym.bound 0 (Nat.zero_le _) w hw
    simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] using this
  have hae : ∀ᵐ w : V, w ≠ 0 := by
    have : ({0}ᶜ : Set V) ∈ ae (volume : Measure V) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with w hw
    exact hw
  have hLbound : ∀ᵐ w : V, ‖L w‖ ≤ A 0 * (1 + B) := by
    filter_upwards [hae] with w hw
    rw [hLdef]
    simp only []
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - φ w| ≤ 1 + B := by
      calc |1 - φ w| ≤ |1| + |φ w| := abs_sub _ _
        _ ≤ 1 + B := by rw [abs_one]; exact add_le_add le_rfl (hφbound w)
    exact mul_le_mul (hA0 w hw) h1 (abs_nonneg _) (le_trans (norm_nonneg _) (hA0 w hw))
  have hLsupp : ∀ w : V, ‖x‖⁻¹ < ‖w‖ → L w = 0 := fun w hw => by
    have h1 : 1 ≤ ‖x‖ * ‖w‖ := by
      calc (1 : ℝ) = ‖x‖ * ‖x‖⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
        _ ≤ ‖x‖ * ‖w‖ := by gcongr
    rw [hLdef]
    simp only []
    rw [hφone w h1, sub_self, Complex.ofReal_zero, mul_zero]
  have hLow : ‖𝓕⁻ L x‖ ≤ A 0 * (1 + B) * (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1)) := by
    refine (FourierL2.norm_fourierInv_le L x).trans ?_
    rw [← Measure.addHaar_real_closedBall volume (0 : V) (inv_nonneg.mpr hx0.le)]
    exact integral_le_of_closedBall (fun _ => norm_nonneg _) (hLbound.mono fun w hw _ => hw)
      fun w hw => by rw [hLsupp w hw, norm_zero]
  -- high frequencies
  have hHsym : IsSymbolZero (Module.finrank ℝ V + 1) (mulConst A Aη) H := by
    rw [hHdef]; exact hsym.mul hφsym.ofReal
  have hHsmooth : ContDiff ℝ ∞ H := by
    rw [hHdef]; exact ha.mul (Complex.ofRealCLM.contDiff.comp hφsmooth)
  have hHint : ∀ j, Integrable (iteratedFDeriv ℝ j H) := fun j =>
    (hHsmooth.continuous_iteratedFDeriv (natCast_le_infty _))
      |>.integrable_of_hasCompactSupport (hHs.iteratedFDeriv j)
  have hHdecay := FourierDecayTopOrder.pow_mul_norm_fourierInv_le'
    (N := Module.finrank ℝ V + 1)
    (hHsmooth.of_le (natCast_le_infty _))
    (fun j _ => hHint j) x
  set s : ℝ := 1 / (4 * ‖x‖) with hs_def
  have hs : 0 < s := by positivity
  have hs2 : ‖x‖ * (2 * s) = 1 / 2 := by
    rw [hs_def, mul_one_div, ← mul_div_assoc, div_eq_iff (by positivity)]
    ring
  have hHzero : ∀ w : V, ‖w‖ ≤ s → iteratedFDeriv ℝ (Module.finrank ℝ V + 1) H w = 0 := by
    intro w hw
    refine iteratedFDeriv_eq_zero_of_ball hs (fun v hv => ?_) _
    rw [mem_ball, dist_eq_norm] at hv
    have hv' : ‖v‖ < 2 * s := by
      calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ < 2 * s := by linarith
    have hφv : φ v = 0 := hφzero v (by
      have : ‖x‖ * ‖v‖ < ‖x‖ * (2 * s) := by gcongr
      linarith)
    rw [hHdef]
    simp only []
    rw [hφv, Complex.ofReal_zero, mul_zero]
  have hHintegral : ∫ v, ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 1) H v‖ ≤
      mulConst A Aη (Module.finrank ℝ V + 1) * ((volume : Measure V).toSphere.real univ * s⁻¹) :=
    integral_norm_le_of_decay (hHint _) hs
      (fun w hw => hHsym.norm_iteratedFDeriv_le le_rfl (fun h => by
        rw [h, norm_zero] at hw; linarith)) hHzero
  have hs_inv : s⁻¹ = 4 * ‖x‖ := by rw [hs_def, one_div, inv_inv]
  have hHigh : ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖ ≤
      4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1) := by
    have h := hHdecay.trans hHintegral
    rw [hs_inv, pow_succ] at h
    have h' : (‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖) * ‖x‖ ≤
        (4 * (volume : Measure V).toSphere.real univ *
          mulConst A Aη (Module.finrank ℝ V + 1)) * ‖x‖ := by
      calc (‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖) * ‖x‖
          = ‖x‖ ^ Module.finrank ℝ V * ‖x‖ * ‖𝓕⁻ H x‖ := by ring
        _ ≤ mulConst A Aη (Module.finrank ℝ V + 1) *
            ((volume : Measure V).toSphere.real univ * (4 * ‖x‖)) := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' hx0
  -- conclusion
  have hne : ‖x‖ ^ Module.finrank ℝ V ≠ 0 := pow_ne_zero _ hx0.ne'
  calc ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ a x‖
      = ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x + 𝓕⁻ H x‖ := by rw [hsum]
    _ ≤ ‖x‖ ^ Module.finrank ℝ V * (‖𝓕⁻ L x‖ + ‖𝓕⁻ H x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x‖ + ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖ :=
        mul_add _ _ _
    _ ≤ A 0 * (1 + B) * volume.real (ball (0 : V) 1) +
        4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1) := by
        refine add_le_add ?_ hHigh
        calc ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x‖
            ≤ ‖x‖ ^ Module.finrank ℝ V *
              (A 0 * (1 + B) * (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1))) :=
              mul_le_mul_of_nonneg_left hLow (by positivity)
          _ = (‖x‖ ^ Module.finrank ℝ V * (‖x‖ ^ Module.finrank ℝ V)⁻¹) *
              (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) := by rw [inv_pow]; ring
          _ = A 0 * (1 + B) * volume.real (ball (0 : V) 1) := by
              rw [mul_inv_cancel₀ hne, one_mul]

/-- The symbol constants of `w ↦ ⟪y,w⟫ · H(w)` of order `1`: `Σ_i C(N,i) M_{N−i}`. -/
def gradConst (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  toolkit_unfold% (_root_.Library.SymbolZeroKernel.gradConst M N)

/-- **Gradient kernel bound.** For a profile `η` and symbol constants `A` there is
`C = C(d, A, η)` such that every smooth compactly supported symbol `a` of order `0` (up to order
`d+2`, constants `A`) has `‖x‖^{d+1} ‖∇(𝓕⁻ a)(x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fderiv_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 2) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ a) x‖ ≤ C := by
  simp only [AnnularCutoff.IsProfile.iffMigrated, SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolZeroKernel.exists_norm_fderiv_fourierInv_le hη A

end SymbolZeroKernel

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  SymbolZeroKernel.gradConst.eq_1
