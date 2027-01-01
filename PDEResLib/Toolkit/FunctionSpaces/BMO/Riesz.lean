import PDEResLib.Toolkit.FunctionSpaces.BMO.CalderonZygmund
import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszTransform
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.CutoffMultiplierPointwiseLimit

/-!
# Riesz transforms map `L² ∩ L^∞` into BMO

The Riesz symbol `rieszSymbol j = −i ξ_j / |ξ|`, its real profile `rieszReal`, and the Riesz
transform `riesz j` on `L²(ℝⁿ)` are defined in `Toolkit/HarmonicAnalysis/Riesz/RieszTransform.lean`
(namespace `RieszTransform`), together with their basic properties (boundedness, homogeneity,
smoothness off `0`, symbol class `0`); they are re-exported here under their old names
`BMO.rieszSymbol`, `BMO.riesz`, …. This file contains the BMO part:

* `memBMO_riesz` — `‖R_j f‖_BMO ≤ C(n) ‖f‖_∞` for `f ∈ L² ∩ L^∞`.

Proof: approximate the symbol by the smooth compactly supported truncations
`Ψ_ε(ξ) (−i ξ_j/|ξ|)` (`truncRiesz`, with the annular cutoffs `Ψ_ε` of `AnnularCutoff`). These are
symbols of order `0` uniformly in `ε` (`exists_isSymbolZero_truncRiesz`), so their kernels satisfy
the Calderón–Zygmund bounds uniformly in `ε` (`kernelBounds_truncRiesz`, from
`SymbolZeroKernel.exists_norm_fourierInv_le`, as in `CZLaplacianSchwartz.kernelBounds`).
Truncating `g` to sets of finite measure makes it integrable, `seminorm_conv_le` bounds the BMO
seminorm of each approximant, the approximants converge to `R_j g` in `L²` (dominated convergence
on the Fourier side), hence in `L¹` of every cube, and `seminormOn_le_liminf` passes the bound to
the limit.
-/

open MeasureTheory FourierTransform FourierMultiplierL2 ConvolutionL2 Filter Topology AnnularCutoff
open scoped ENNReal ContDiff

noncomputable section

namespace BMO

/- The Riesz symbol and the `L²` Riesz transform live in
`Toolkit/HarmonicAnalysis/Riesz/RieszTransform.lean`; their old names in `BMO` are
kept as aliases. -/
export RieszTransform (measurable_rieszSymbol_fun norm_rieszSymbol_fun_le rieszSymbol riesz
  rieszReal rieszSymbol_m rieszReal_smul contDiffAt_rieszReal)

variable {n : ℕ}

/-! ### The truncated Riesz symbols -/

/-- The truncated Riesz symbol `Ψ_ε(ξ) (−i ξ_j/|ξ|)`. -/
def truncRiesz (η : ℝ → ℝ) (j : Fin n) (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (cutoff η ε ξ : ℂ) * (rieszSymbol j).m ξ

/-- `truncRiesz η j ε ξ` equals `-Complex.I * ((cutoff η ε ξ * rieszReal j ξ : ℝ) : ℂ)`. -/
theorem truncRiesz_eq (η : ℝ → ℝ) (j : Fin n) (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    truncRiesz η j ε ξ = -Complex.I * ((cutoff η ε ξ * rieszReal j ξ : ℝ) : ℂ) := by
  rw [truncRiesz, rieszSymbol_m]
  push_cast
  ring

variable {η : ℝ → ℝ}

/-- If `IsProfile η` and `0 < ε`, then `truncRiesz η j ε` is smooth. -/
theorem contDiff_truncRiesz (hη : IsProfile η) (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (truncRiesz η j ε) := by
  rw [show truncRiesz η j ε = _ from funext (truncRiesz_eq η j ε)]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_cutoff_mul hη hε fun _ hξ ↦ contDiffAt_rieszReal j hξ))

/-- If `IsProfile η` and `0 < ε`, then `truncRiesz η j ε` has compact support. -/
theorem hasCompactSupport_truncRiesz (hη : IsProfile η) (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (truncRiesz η j ε) :=
  ((hasCompactSupport_cutoff hη hε).comp_left Complex.ofReal_zero).mul_right

/-- If `IsProfile η` and `0 < ε`, then `truncRiesz η j ε` is integrable. -/
theorem integrable_truncRiesz (hη : IsProfile η) (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    Integrable (truncRiesz η j ε) :=
  (contDiff_truncRiesz hη j hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_truncRiesz hη j hε)

/-- The truncated symbols are bounded uniformly in `ε`. -/
theorem norm_truncRiesz_le (hη : IsProfile η) (j : Fin n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin n)), ‖truncRiesz η j ε ξ‖ ≤ B := by
  obtain ⟨B, hB1, hB⟩ := abs_cutoff_le (V := EuclideanSpace ℝ (Fin n)) hη
  refine ⟨B, hB1, fun ε ξ ↦ ?_⟩
  rw [truncRiesz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |cutoff η ε ξ| * ‖(rieszSymbol j).m ξ‖ ≤ B * 1 :=
        mul_le_mul (hB ε ξ) (norm_rieszSymbol_fun_le j ξ) (norm_nonneg _) (by linarith)
    _ = B := mul_one B

/-- `Ψ_ε(ξ) (−i ξ_j/|ξ|) → −i ξ_j/|ξ|` as `ε → 0⁺`, for every `ξ`. -/
theorem tendsto_truncRiesz (hη : IsProfile η) (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ truncRiesz η j ε ξ) (𝓝[>] 0) (𝓝 ((rieszSymbol j).m ξ)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [truncRiesz, rieszSymbol]
  · exact tendsto_const_nhds.congr' ((eventually_cutoff_eq_one hη hξ).mono fun ε h ↦ by
      simp [truncRiesz, h])

/-- `Ψ_ε (−i ξ_j/|ξ|)` is a symbol of order `0` with constants independent of `ε > 0`. -/
theorem exists_isSymbolZero_truncRiesz (hη : IsProfile η) (j : Fin n) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → SymbolClassZero.IsSymbolZero N A (truncRiesz η j ε) := by
  obtain ⟨A₁, hA₁⟩ :=
    SymbolClassZero.exists_isSymbolZero_cutoff (V := EuclideanSpace ℝ (Fin n)) hη N
  obtain ⟨A₂, hA₂⟩ := RieszTransform.exists_isSymbolZero_rieszSymbol j N
  exact ⟨SymbolClassZero.mulConst A₁ A₂, fun ε hε ↦ (hA₁ ε hε).ofReal.mul hA₂⟩

/-- **Kernel bounds, uniform in `ε`**: `K_ε = 𝓕⁻(Ψ_ε (−i ξ_j/|ξ|))` is differentiable with
`|K_ε(x)| ≤ C|x|^{-n}` and `|∇K_ε(x)| ≤ C|x|^{-n-1}` for `x ≠ 0`. -/
theorem kernelBounds_truncRiesz (hη : IsProfile η) (j : Fin n) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      Differentiable ℝ (𝓕⁻ (truncRiesz η j ε)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ (truncRiesz η j ε) x‖ ≤ C / ‖x‖ ^ n ∧
          ‖fderiv ℝ (𝓕⁻ (truncRiesz η j ε)) x‖ ≤ C / ‖x‖ ^ (n + 1) := by
  obtain ⟨A, hA⟩ := exists_isSymbolZero_truncRiesz hη j (n + 2)
  obtain ⟨C₁, hC₁⟩ :=
    SymbolZeroKernel.exists_norm_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A
  obtain ⟨C₂, hC₂⟩ :=
    SymbolZeroKernel.exists_norm_fderiv_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A
  refine ⟨max C₁ C₂, fun ε hε ↦ ⟨?_, fun x hx ↦ ⟨?_, ?_⟩⟩⟩
  · exact SymbolZeroKernel.differentiable_fourierInv_of_hasCompactSupport
      (contDiff_truncRiesz hη j hε).continuous (hasCompactSupport_truncRiesz hη j hε)
  · have h := hC₁ _ (contDiff_truncRiesz hη j hε) (hasCompactSupport_truncRiesz hη j hε)
      ((hA ε hε).of_le (by rw [finrank_euclideanSpace_fin]; omega)) x hx
    rw [finrank_euclideanSpace_fin] at h
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) n), mul_comm]
    exact h.trans (le_max_left _ _)
  · have h := hC₂ _ (contDiff_truncRiesz hη j hε) (hasCompactSupport_truncRiesz hη j hε)
      ((hA ε hε).of_le (by rw [finrank_euclideanSpace_fin])) x hx
    rw [finrank_euclideanSpace_fin] at h
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) (n + 1)), mul_comm]
    exact h.trans (le_max_right _ _)

/-! ### Convolution and `L²` multipliers -/

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For an integrable symbol and `h ∈ L¹ ∩ L²`, the convolution `(𝓕⁻m) ∗ h` is the `L²`
multiplier `T_m h` (a.e.). -/
theorem conv_ae_eq_multiplier (s : BoundedSymbol V) (hm : Integrable s.m)
    (h : Lp ℂ 2 (volume : Measure V)) (hh : Integrable (h : V → ℂ)) :
    conv (𝓕⁻ s.m) (h : V → ℂ) =ᵐ[volume] (multiplier s h : V → ℂ) := by
  have hF : (mulL2 s (𝓕 h) : V → ℂ) =ᵐ[volume] fun w ↦ s.m w * 𝓕 (h : V → ℂ) w := by
    filter_upwards [coeFn_mulL2 s (𝓕 h), FourierL2.coeFn_fourier_ae_eq h hh] with w h1 h2
    rw [h1, h2]
  have hFi : Integrable (mulL2 s (𝓕 h) : V → ℂ) :=
    (CZKernel.integrable_mul_fourier hm hh).congr hF.symm
  filter_upwards [FourierL2.coeFn_fourierInv_ae_eq _ hFi] with x hx
  rw [multiplier, hx, Real.fourierInv_congr_ae hF x,
    CZKernel.conv_fourierInv_eq hm hh x]

/-- `multiplier s` preserves subtraction. -/
theorem multiplier_sub (s : BoundedSymbol V) (f g : Lp ℂ 2 (volume : Measure V)) :
    multiplier s (f - g) = multiplier s f - multiplier s g := by
  rw [eq_sub_iff_add_eq, ← multiplier_add, sub_add_cancel]

/-- `L²` convergence implies `L¹` convergence on every set of finite measure. -/
theorem tendsto_setLIntegral_of_tendsto_Lp {v : ℕ → Lp ℂ 2 (volume : Measure V)}
    {w : Lp ℂ 2 (volume : Measure V)} (hv : Tendsto v atTop (𝓝 w)) {u : ℕ → V → ℂ}
    (hu : ∀ k, u k =ᵐ[volume] v k) {s : Set V} (hs : volume s ≠ ⊤) :
    Tendsto (fun k ↦ ∫⁻ x in s, ‖u k x - w x‖ₑ) atTop (𝓝 0) := by
  have hle (g : Lp ℂ 2 (volume : Measure V)) :
      ∫⁻ x in s, ‖g x‖ₑ ≤ ‖g‖ₑ * volume s ^ (1 / 2 : ℝ) := by
    have hg := (Lp.aestronglyMeasurable g).restrict (s := s)
    rw [← eLpNorm_one_eq_lintegral_eNorm hg, Lp.eNorm_def]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num) hg).trans ?_
    rw [Measure.restrict_apply_univ]
    norm_num
    gcongr
    exact Measure.restrict_le_self
  have h0 : Tendsto (fun k ↦ ‖v k - w‖ₑ * volume s ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [eDist_eq_eNorm_sub] using ENNReal.Tendsto.mul_const (tendsto_iff_edist_tendsto_0.1 hv)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hs))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) fun k ↦
    (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans_le (hle (v k - w))
  filter_upwards [hu k, Lp.coeFn_sub (v k) w] with x h1 h2
  rw [h1, h2, Pi.sub_apply]

/-- A function `g ∈ Lᵖ`, `1 ≤ p < ∞`, with `|g| ≤ M` is the limit in `Lᵖ` of integrable functions
with the same bound. -/
theorem exists_seq_integrable_tendsto_Lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp' : p ≠ ⊤) (g : Lp E p μ) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) : ∃ u : ℕ → Lp E p μ, (∀ k, Integrable (u k) μ) ∧
      (∀ k, ∀ᵐ x ∂μ, ‖u k x‖ ≤ M) ∧ Tendsto u atTop (𝓝 g) := by
  choose S hSm hSfin hS using fun k : ℕ ↦ (Lp.memLp g).exists_eLpNorm_indicator_compl_lt hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (α := ℝ) (n := k))).ne'
  have hmem (k : ℕ) := (Lp.memLp g).indicator (hSm k).nullMeasurableSet
  refine ⟨fun k ↦ (hmem k).toLp _, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · have := isFiniteMeasure_restrict.2 (hSfin k).ne
    exact (IntegrableOn.integrable_indicator (((Lp.memLp g).restrict (S k)).integrable hp.out)
      (hSm k)).congr (hmem k).coeFn_toLp.symm
  · filter_upwards [hM, (hmem k).coeFn_toLp] with x hx h1
    rw [h1]
    exact (norm_indicator_le_norm_self _ _).trans hx
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    have hae : ((hmem k).toLp _ - g : Lp E p μ) =ᵐ[μ] -((S k)ᶜ.indicator g) := by
      filter_upwards [Lp.coeFn_sub ((hmem k).toLp _) g, (hmem k).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Set.indicator_compl]
      simp
    rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_neg]
    exact (ENNReal.toReal_lt_of_lt_ofReal (hS k)).le

end General

/-! ### The BMO bound -/

/-- The BMO bound for a single Riesz transform. -/
theorem seminorm_riesz_le (hn : 0 < n) (j : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (M : ℝ),
      (∀ᵐ x, ‖g x‖ ≤ M) →
        seminorm (riesz j g : EuclideanSpace ℝ (Fin n) → ℂ) ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨A, hA⟩ := kernelBounds_truncRiesz hη j
  obtain ⟨B, hB1, hB⟩ := norm_truncRiesz_le hη j
  obtain ⟨C, hC, hCZ⟩ := seminorm_conv_le hn A B
  refine ⟨C, hC, fun g M hM ↦ ?_⟩
  -- the cutoff parameters `ε_k = 1/(k+1) → 0⁺`
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hεlim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  obtain ⟨gL, hgi, hgb, hgL⟩ := exists_seq_integrable_tendsto_Lp ENNReal.ofNat_ne_top g hM
  -- the approximating symbols and operators
  let s : ℕ → BoundedSymbol (EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨truncRiesz η j (ε k), (contDiff_truncRiesz hη j (hε k)).continuous.measurable, B, hB (ε k)⟩
  have hsint : ∀ k, Integrable (s k).m := fun k ↦ integrable_truncRiesz hη j (hε k)
  set u : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun k ↦ conv (𝓕⁻ (s k).m) (gL k)
  have hu_bd : ∀ k, seminorm (u k) ≤ ENNReal.ofReal (C * M) := fun k ↦
    (hCZ _ (hsint k) (hB _) (hA _ (hε k)).1 (hA _ (hε k)).2 (gL k) M (hgi k) (hgb k)).2
  have hu_ae (k : ℕ) := conv_ae_eq_multiplier (s k) (hsint k) (gL k) (hgi k)
  -- `L²` convergence of the approximants to `R_j g`
  have h1 : Tendsto (fun k ↦ multiplier (s k) g) atTop (𝓝 (riesz j g)) :=
    tendsto_multiplier s (rieszSymbol j) (fun k ξ ↦ hB _ ξ)
      (fun ξ ↦ (tendsto_truncRiesz hη j ξ).comp hεlim) g
  have h2 : Tendsto (fun k ↦ multiplier (s k) (gL k) - multiplier (s k) g) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ B * ‖gL k - g‖) (fun k ↦ ?_) ?_
    · rw [← multiplier_sub]
      exact norm_multiplier_le _ _
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hgL).const_mul B
  have hlim : Tendsto (fun k ↦ multiplier (s k) (gL k)) atTop (𝓝 (riesz j g)) := by
    simpa using h2.add h1
  -- lower semicontinuity of the BMO seminorm
  have hL2cube (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (c) (r : ℝ) :
      IntegrableOn (w : EuclideanSpace ℝ (Fin n) → ℂ) (cube c r) := by
    have := isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
    exact ((Lp.memLp w).restrict _).integrable one_le_two
  calc seminorm (riesz j g : EuclideanSpace ℝ (Fin n) → ℂ)
      ≤ liminf (fun k ↦ seminorm (u k)) atTop :=
        seminormOn_le_liminf (fun c r _ _ ↦ hL2cube _ c r)
          (fun k c r _ _ ↦ (hL2cube _ c r).congr_fun_ae ((hu_ae k).symm.restrict))
          fun c r _ _ ↦ tendsto_setLIntegral_of_tendsto_Lp hlim hu_ae (volume_cube_ne_top c r)
    _ ≤ ENNReal.ofReal (C * M) := liminf_le_of_frequently_le' (Frequently.of_forall hu_bd)

/-- **Riesz transforms map `L² ∩ L^∞` into BMO**: `‖R_j f‖_BMO ≤ C(n) ‖f‖_∞`. -/
theorem memBMO_riesz (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Fin n)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (M : ℝ),
      (∀ᵐ x, ‖g x‖ ≤ M) →
        MemBMO (riesz j g : EuclideanSpace ℝ (Fin n) → ℂ) ∧
          seminorm (riesz j g : EuclideanSpace ℝ (Fin n) → ℂ) ≤ ENNReal.ofReal (C * M) := by
  choose C hC hbound using fun j ↦ seminorm_riesz_le hn j
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ ↦ hC j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩,
    fun j g M hM ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hM.exists
    exact (norm_nonneg _).trans hx
  have hle : seminorm (riesz j g : EuclideanSpace ℝ (Fin n) → ℂ) ≤
      ENNReal.ofReal ((∑ j, C j) * M) :=
    (hbound j g M hM).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ (hC i).le) (Finset.mem_univ j)) hM0))
  refine ⟨MemBMOOn.mk (fun c r hr _ ↦ ?_) (hle.trans_lt ENNReal.ofReal_lt_top), hle⟩
  have := isFiniteMeasure_restrict.2
    (show volume (cube c r) ≠ ⊤ by rw [volume_cube c hr.le]; exact ENNReal.ofReal_ne_top)
  exact ((Lp.memLp _).restrict _).integrable one_le_two

end BMO
