import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianMollification
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.SingularIntegralHolderWholeSpace
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.QuarticKernelSphericalMeans
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.CutoffMultiplierPointwiseLimit
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Auxiliary results for the whole-space Schauder estimate

For `i, j : Fin n` let `g_{ij}(ξ) = ξᵢξⱼ/|ξ|² − δᵢⱼ/n` (`gsym`). It is smooth off the origin,
homogeneous of degree `0`, bounded, and has vanishing mean over the unit sphere
(`integral_sphere_gsym`: reflection symmetry for `i ≠ j`, coordinate-swap symmetry and
`Σₖ ξₖ²/|ξ|² = 1` for `i = j`). Hence the truncated kernels `K_ε = 𝓕⁻(Ψ_ε g_{ij})` satisfy the
Calderón–Zygmund bounds uniformly in `ε` (`kernelBounds_of_homogeneous`) and have vanishing
spherical means (`integral_sphere_kernel_eq_zero`, via the radialisation identity
`AnnularCutoff.integral_sphere_fourierInv_cutoff_mul`).

For `w ∈ C_c^∞(ℝⁿ)` we have `K_ε ∗ Δw → ∂ᵢ∂ⱼw − (δᵢⱼ/n) Δw` pointwise as `ε → 0⁺`
(convolution theorem `CZKernel.conv_fourierInv_eq`, multiplier identity, and
`AnnularCutoff.tendsto_fourierInv_cutoff_mul`). The uniform Hölder bound
`SingularIntegralHolder.norm_conv_sub_conv_le_of_sphere` passes to the limit, giving
`[∂ᵢ∂ⱼw]_α ≤ (holderConst n α · A + 1) [Δw]_α` (`exists_holder_pair`).
-/

open MeasureTheory Set Filter Topology Metric AnnularCutoff SchwartzMap
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap

noncomputable section

namespace Schauder.WholeSpaceAux

variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-! ### Uniform kernel bounds for truncated homogeneous symbols -/

/-- **Kernel bounds, uniform in `ε`**, for `𝓕⁻(Ψ_ε g)` with `g` smooth off the origin and
homogeneous of degree `0` (generalising `CZLaplacianSchwartz.kernelBounds`). -/
theorem kernelBounds_of_homogeneous {η : ℝ → ℝ} (hη : IsProfile η) {g : Eu → ℝ}
    (hg : ∀ w : Eu, w ≠ 0 → ContDiffAt ℝ ∞ g w)
    (hhom : ∀ t : ℝ, 0 < t → ∀ w : Eu, g (t • w) = g w) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      Differentiable ℝ (𝓕⁻ (fun w : Eu => ((cutoff η ε w * g w : ℝ) : ℂ))) ∧
      ∀ x : Eu, x ≠ 0 →
        ‖𝓕⁻ (fun w : Eu => ((cutoff η ε w * g w : ℝ) : ℂ)) x‖ ≤ C / ‖x‖ ^ n ∧
          ‖fderiv ℝ (𝓕⁻ (fun w : Eu => ((cutoff η ε w * g w : ℝ) : ℂ))) x‖ ≤
            C / ‖x‖ ^ (n + 1) := by
  have hsym : ∀ N : ℕ, ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
      SymbolClassZero.IsSymbolZero N A (fun w : Eu => ((cutoff η ε w * g w : ℝ) : ℂ)) := by
    intro N
    obtain ⟨A₁, hA₁⟩ := SymbolClassZero.exists_isSymbolZero_cutoff (V := Eu) hη N
    obtain ⟨A₂, hA₂⟩ := SymbolClassZero.isSymbolZero_of_homogeneous (a := g) N
      (fun w hw => ((hg w hw).of_le
        (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))).contDiffWithinAt) hhom
    exact ⟨SymbolClassZero.mulConst A₁ A₂, fun ε hε =>
      ((hA₁ ε hε).mul hA₂).ofReal.congr fun w => rfl⟩
  have hcd : ∀ ε : ℝ, 0 < ε → ContDiff ℝ ∞ (fun w : Eu => ((cutoff η ε w * g w : ℝ) : ℂ)) :=
    fun ε hε => Complex.ofRealCLM.contDiff.comp (contDiff_cutoff_mul hη hε hg)
  have hcs : ∀ ε : ℝ, 0 < ε →
      HasCompactSupport (fun w : Eu => ((cutoff η ε w * g w : ℝ) : ℂ)) :=
    fun ε hε => (hasCompactSupport_cutoff_mul hη hε g).comp_left Complex.ofReal_zero
  obtain ⟨A, hA⟩ := hsym (n + 2)
  obtain ⟨C₁, hC₁⟩ := SymbolZeroKernel.exists_norm_fourierInv_le (V := Eu) hη A
  obtain ⟨C₂, hC₂⟩ := SymbolZeroKernel.exists_norm_fderiv_fourierInv_le (V := Eu) hη A
  refine ⟨max C₁ C₂, fun ε hε => ⟨?_, fun x hx => ⟨?_, ?_⟩⟩⟩
  · exact SymbolZeroKernel.differentiable_fourierInv_of_hasCompactSupport
      (hcd ε hε).continuous (hcs ε hε)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := hC₁ _ (hcd ε hε) (hcs ε hε)
      ((hA ε hε).of_le (by rw [finrank_euclideanSpace_fin]; omega)) x hx
    rw [finrank_euclideanSpace_fin] at h
    rw [le_div_iff₀ (pow_pos hx0 n), mul_comm]
    exact h.trans (le_max_left _ _)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := hC₂ _ (hcd ε hε) (hcs ε hε)
      ((hA ε hε).of_le (by rw [finrank_euclideanSpace_fin])) x hx
    rw [finrank_euclideanSpace_fin] at h
    rw [le_div_iff₀ (pow_pos hx0 (n + 1)), mul_comm]
    exact h.trans (le_max_right _ _)

/-! ### The symbol `ξᵢξⱼ/|ξ|² − δᵢⱼ/n` -/

/-- The constant `δᵢⱼ/n`. -/
def cst (n : ℕ) (i j : Fin n) : ℝ := if i = j then (n : ℝ)⁻¹ else 0

/-- `cst n i j` is nonnegative. -/
theorem cst_nonneg (i j : Fin n) : 0 ≤ cst n i j := by
  unfold cst; split_ifs <;> positivity

/-- `cst n i j` is bounded above by `1`. -/
theorem cst_le_one (i j : Fin n) : cst n i j ≤ 1 := by
  unfold cst
  split_ifs
  · rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  · norm_num

/-- The trace-free symbol `g_{ij}(ξ) = ξᵢξⱼ/|ξ|² − δᵢⱼ/n`. -/
def gsym (i j : Fin n) (w : Eu) : ℝ := CZLaplacianSchwartz.symbol i j w - cst n i j

/-- If `w ≠ 0`, then `gsym i j` is smooth at `w`. -/
theorem contDiffAt_gsym (i j : Fin n) {w : Eu} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (gsym i j) w :=
  (CZLaplacianSchwartz.contDiffAt_symbol i j hw).sub contDiffAt_const

/-- If `t ≠ 0`, then `gsym i j (t • w)` equals `gsym i j w`. -/
theorem gsym_smul (i j : Fin n) {t : ℝ} (ht : t ≠ 0) (w : Eu) : gsym i j (t • w) = gsym i j w := by
  simp only [gsym, CZLaplacianSchwartz.symbol_smul i j ht]

/-- `(CZLaplacianSchwartz.symbol i j : Eu → ℝ)` is measurable. -/
theorem measurable_symbol (i j : Fin n) : Measurable (CZLaplacianSchwartz.symbol i j : Eu → ℝ) := by
  have hc : ∀ k : Fin n, Continuous fun v : Eu => v k :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous
  unfold CZLaplacianSchwartz.symbol
  exact ((hc i).measurable.mul (hc j).measurable).div
    (Finset.measurable_sum _ fun k _ => (hc k).measurable.pow_const 2)

/-- `(gsym i j : Eu → ℝ)` is measurable. -/
theorem measurable_gsym (i j : Fin n) : Measurable (gsym i j : Eu → ℝ) :=
  (measurable_symbol i j).sub measurable_const

/-- The absolute value of `gsym i j w` is bounded above by `2`. -/
theorem abs_gsym_le (i j : Fin n) (w : Eu) : |gsym i j w| ≤ 2 := by
  unfold gsym
  calc |CZLaplacianSchwartz.symbol i j w - cst n i j|
      ≤ |CZLaplacianSchwartz.symbol i j w| + |cst n i j| := abs_sub _ _
    _ ≤ 1 + 1 := by
        gcongr
        · exact CZLaplacianSchwartz.abs_symbol_le_one i j w
        · rw [abs_of_nonneg (cst_nonneg i j)]; exact cst_le_one i j
    _ = 2 := by norm_num

/-! ### Vanishing spherical means of the symbol -/

/-- If `i ≠ j`, then `CZLaplacianSchwartz.symbol i j (PDEResLib.Laplace.coordReflection i w)`
equals `-CZLaplacianSchwartz.symbol i j w`. -/
theorem symbol_coordReflection {i j : Fin n} (hij : i ≠ j) (w : Eu) :
    CZLaplacianSchwartz.symbol i j (PDEResLib.Laplace.coordReflection i w) =
      -CZLaplacianSchwartz.symbol i j w := by
  unfold CZLaplacianSchwartz.symbol
  have hden : ∑ k, (PDEResLib.Laplace.coordReflection i w) k ^ 2 = ∑ k, w k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k = i
    · subst h; rw [PDEResLib.Laplace.coordReflection_apply_same, neg_sq]
    · rw [PDEResLib.Laplace.coordReflection_apply_of_ne h]
  rw [hden, PDEResLib.Laplace.coordReflection_apply_same,
      PDEResLib.Laplace.coordReflection_apply_of_ne (Ne.symm hij)]
  ring

/-- The coordinate swap `eᵢ ↔ eₖ` as a linear isometry of `ℝⁿ`. -/
def swapIso (i k : Fin n) : Eu ≃ₗᵢ[ℝ] Eu :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)

/-- `swapIso i k w l` equals `w (Equiv.swap i k l)`. -/
theorem swapIso_apply (i k : Fin n) (w : Eu) (l : Fin n) :
    swapIso i k w l = w (Equiv.swap i k l) := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- `CZLaplacianSchwartz.symbol i i (swapIso i k w)` equals `CZLaplacianSchwartz.symbol k k w`. -/
theorem symbol_swapIso (i k : Fin n) (w : Eu) :
    CZLaplacianSchwartz.symbol i i (swapIso i k w) = CZLaplacianSchwartz.symbol k k w := by
  unfold CZLaplacianSchwartz.symbol
  simp only [swapIso_apply, Equiv.swap_apply_left]
  congr 1
  exact Equiv.sum_comp (Equiv.swap i k) (fun l => w l ^ 2)

/-- `fun θ : sphere (0 : Eu) 1 => CZLaplacianSchwartz.symbol i j θ` is continuous. -/
theorem continuous_symbol_sphere (i j : Fin n) :
    Continuous fun θ : sphere (0 : Eu) 1 => CZLaplacianSchwartz.symbol i j θ := by
  rw [continuous_iff_continuousAt]
  intro θ
  exact (CZLaplacianSchwartz.contDiffAt_symbol i j
    (ne_zero_of_mem_sphere one_ne_zero θ)).continuousAt.comp continuous_subtype_val.continuousAt

/-- `(fun θ : sphere (0 : Eu) 1 => CZLaplacianSchwartz.symbol i j θ)` is integrable with respect
to `(volume : Measure Eu)` with respect to `.toSphere`. -/
theorem integrable_symbol_sphere (i j : Fin n) :
    Integrable (fun θ : sphere (0 : Eu) 1 => CZLaplacianSchwartz.symbol i j θ)
      (volume : Measure Eu).toSphere :=
  integrableOn_univ.1 ((continuous_symbol_sphere i j).continuousOn.integrableOn_compact
    isCompact_univ)

/-- If `w ≠ 0`, then `∑ k, CZLaplacianSchwartz.symbol k k w` equals one. -/
theorem sum_symbol_diag {w : Eu} (hw : w ≠ 0) :
    ∑ k, CZLaplacianSchwartz.symbol k k w = 1 := by
  unfold CZLaplacianSchwartz.symbol
  rw [← Finset.sum_div, div_eq_one_iff_eq (CZLaplacianSchwartz.sum_sq_pos hw).ne']
  exact Finset.sum_congr rfl fun k _ => (sq (w k)).symm

/-- `∫_S g_{ij} dσ = 0`. -/
theorem integral_sphere_gsym (i j : Fin n) :
    ∫ θ : sphere (0 : Eu) 1, gsym i j θ ∂(volume : Measure Eu).toSphere = 0 := by
  unfold gsym
  rw [integral_sub (integrable_symbol_sphere i j) (integrable_const _), integral_const,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hk : ∀ k : Fin n, ∫ θ : sphere (0 : Eu) 1, CZLaplacianSchwartz.symbol k k θ
        ∂(volume : Measure Eu).toSphere =
        ∫ θ : sphere (0 : Eu) 1, CZLaplacianSchwartz.symbol i i θ
          ∂(volume : Measure Eu).toSphere := by
      intro k
      have h := PDEResLib.integral_toSphere_comp_linearIsometryEquiv (swapIso i k)
        (CZLaplacianSchwartz.symbol i i)
      simp only [symbol_swapIso] at h
      exact h
    have hsum : ∑ k : Fin n, ∫ θ : sphere (0 : Eu) 1, CZLaplacianSchwartz.symbol k k (θ : Eu)
        ∂(volume : Measure Eu).toSphere = (volume : Measure Eu).toSphere.real univ := by
      rw [← integral_finsetSum _ (fun k _ => integrable_symbol_sphere k k)]
      have : (fun θ : sphere (0 : Eu) 1 => ∑ k, CZLaplacianSchwartz.symbol k k (θ : Eu)) =
          fun _ => (1 : ℝ) := by
        funext θ
        exact sum_symbol_diag (ne_zero_of_mem_sphere one_ne_zero θ)
      rw [this, integral_const, smul_eq_mul, mul_one]
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    unfold cst
    rw [if_pos rfl]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact i.elim0
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← hsum]
      field_simp
      ring
  · have h := PDEResLib.integral_toSphere_comp_linearIsometryEquiv
      (PDEResLib.Laplace.coordReflection i) (CZLaplacianSchwartz.symbol i j)
    simp only [symbol_coordReflection hij,
      integral_neg] at h
    unfold cst
    rw [if_neg hij, mul_zero, sub_zero]
    linarith

/-- The truncated kernel `K_ε = 𝓕⁻(Ψ_ε g_{ij})`. -/
def kernel (η : ℝ → ℝ) (i j : Fin n) (ε : ℝ) : Eu → ℂ :=
  𝓕⁻ (fun w : Eu => ((cutoff η ε w * gsym i j w : ℝ) : ℂ))

/-- **Vanishing spherical means** of the truncated kernels. -/
theorem integral_sphere_kernel_eq_zero [Nontrivial Eu] {η : ℝ → ℝ} (hη : IsProfile η)
    {ε : ℝ} (hε : 0 < ε) (i j : Fin n) (r : ℝ) :
    ∫ θ : sphere (0 : Eu) 1, kernel η i j ε (r • (θ : Eu)) ∂(volume : Measure Eu).toSphere = 0 := by
  have h := AnnularCutoff.integral_sphere_fourierInv_cutoff_mul hη hε (g := gsym i j)
    (fun w hw => contDiffAt_gsym i j hw) (fun u ρ hρ => gsym_smul i j hρ.ne' u) r
  rw [integral_sphere_gsym, Complex.ofReal_zero, zero_mul] at h
  have hσ : (((volume : Measure Eu).toSphere univ).toReal : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  exact (mul_eq_zero.1 h).resolve_left hσ

/-- If `IsProfile η` and `0 < ε`, then `(fun w : Eu => ((cutoff η ε w * gsym i j w : ℝ) : ℂ))` is
integrable. -/
theorem integrable_cutoff_gsym {η : ℝ → ℝ} (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε)
    (i j : Fin n) : Integrable (fun w : Eu => ((cutoff η ε w * gsym i j w : ℝ) : ℂ)) :=
  integrable_ofReal_cutoff_mul hη hε fun _ hw => contDiffAt_gsym i j hw

/-- If `IsProfile η` and `0 < ε`, then `kernel η i j ε` is integrable. -/
theorem integrable_kernel {η : ℝ → ℝ} (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) (i j : Fin n) :
    Integrable (kernel η i j ε) := by
  have hcd : ContDiff ℝ ∞ (fun w : Eu => ((cutoff η ε w * gsym i j w : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_cutoff_mul hη hε fun w hw => contDiffAt_gsym i j hw)
  have hcs : HasCompactSupport (fun w : Eu => ((cutoff η ε w * gsym i j w : ℝ) : ℂ)) :=
    (hasCompactSupport_cutoff_mul hη hε (gsym i j)).comp_left Complex.ofReal_zero
  have h := (𝓕⁻ (hcs.toSchwartzMap hcd)).integrable (μ := volume)
  rwa [SchwartzMap.fourierInv_coe] at h

/-! ### The multiplier identity and the pointwise limit -/

/-- `((gsym i j ξ : ℝ) : ℂ) * 𝓕 (CZLaplacianSchwartz.lap u : Eu → ℂ) ξ` equals `𝓕
(CZLaplacianSchwartz.hess i j u : Eu → ℂ) ξ - ((cst n i j : ℝ) : ℂ) * 𝓕 (CZLaplacianSchwartz.lap u
: Eu → ℂ) ξ`. -/
theorem gsym_mul_fourier_lap (i j : Fin n) (u : 𝓢(Eu, ℂ)) (ξ : Eu) :
    ((gsym i j ξ : ℝ) : ℂ) * 𝓕 (CZLaplacianSchwartz.lap u : Eu → ℂ) ξ =
      𝓕 (CZLaplacianSchwartz.hess i j u : Eu → ℂ) ξ -
        ((cst n i j : ℝ) : ℂ) * 𝓕 (CZLaplacianSchwartz.lap u : Eu → ℂ) ξ := by
  have h := CZLaplacianSchwartz.symbol_mul_sum_eq i j ξ
  rw [CZLaplacianSchwartz.fourier_hess, CZLaplacianSchwartz.fourier_lap, gsym,
    Complex.ofReal_sub, ← h]
  ring

/-- `𝓕⁻(g_{ij} 𝓕(Δu)) = ∂ᵢ∂ⱼu − (δᵢⱼ/n) Δu` for Schwartz `u`. -/
theorem fourierInv_gsym_mul (i j : Fin n) (u : 𝓢(Eu, ℂ)) (x : Eu) :
    𝓕⁻ (fun ξ => ((gsym i j ξ : ℝ) : ℂ) * 𝓕 (CZLaplacianSchwartz.lap u : Eu → ℂ) ξ) x =
      CZLaplacianSchwartz.hess i j u x - ((cst n i j : ℝ) : ℂ) * CZLaplacianSchwartz.lap u x := by
  set v : 𝓢(Eu, ℂ) :=
    CZLaplacianSchwartz.hess i j u - ((cst n i j : ℝ) : ℂ) • CZLaplacianSchwartz.lap u with hv
  have hfv : 𝓕 (v : Eu → ℂ) = fun ξ => ((gsym i j ξ : ℝ) : ℂ) *
      𝓕 (CZLaplacianSchwartz.lap u : Eu → ℂ) ξ := by
    funext ξ
    rw [gsym_mul_fourier_lap, ← SchwartzMap.fourier_coe, hv, sub_eq_add_neg,
      FourierTransform.fourier_add, ← neg_smul, FourierTransform.fourier_smul]
    simp only [add_apply, smul_apply, SchwartzMap.fourier_coe]
    ring
  have hinv : 𝓕⁻ (𝓕 (v : Eu → ℂ)) = (v : Eu → ℂ) :=
    v.continuous.fourierInv_fourier_eq v.integrable (by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 v).integrable)
  rw [← hfv, hinv, hv]
  simp

/-- **Pointwise representation**: `K_ε ∗ Δu → ∂ᵢ∂ⱼu − (δᵢⱼ/n) Δu` as `ε → 0⁺`. -/
theorem tendsto_conv_kernel [Nontrivial Eu] {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n)
    (u : 𝓢(Eu, ℂ)) (x : Eu) :
    Tendsto (fun ε => ConvolutionL2.conv (kernel η i j ε)
        (CZLaplacianSchwartz.lap u : Eu → ℂ) x) (𝓝[>] 0)
      (𝓝 (CZLaplacianSchwartz.hess i j u x -
        ((cst n i j : ℝ) : ℂ) * CZLaplacianSchwartz.lap u x)) := by
  have hint : Integrable (𝓕 (CZLaplacianSchwartz.lap u : Eu → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 (CZLaplacianSchwartz.lap u)).integrable
  have h := AnnularCutoff.tendsto_fourierInv_cutoff_mul hη (measurable_gsym i j)
    (abs_gsym_le i j) hint x
  rw [fourierInv_gsym_mul] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  exact (CZKernel.conv_fourierInv_eq (integrable_cutoff_gsym hη hε i j)
    (CZLaplacianSchwartz.lap u).integrable x).symm

/-! ### The Hölder estimate for one pair `(i, j)` -/

/-- For a fixed coordinate pair the Hölder norm of that Hessian entry is controlled by the Hölder
norm of the Laplacian on smooth compactly supported functions. -/
theorem exists_holder_pair (hn : 1 ≤ n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (i j : Fin n) :
    ∃ C : ℝ≥0, ∀ w : Eu → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      eHolderNorm α (CZLaplacian.coordHessian w i j)
        ≤ C * eHolderNorm α (CZLaplacian.laplacianCoord w) := by
  haveI : Nontrivial Eu := SingularIntegralHolder.nontrivial_E hn
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨A, hA⟩ := kernelBounds_of_homogeneous (n := n) hη (g := gsym i j)
    (fun w hw => contDiffAt_gsym i j hw) (fun t ht w => gsym_smul i j ht.ne' w)
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  set A' : ℝ := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  set H : ℝ := SingularIntegralHolder.holderConst n α with hHdef
  have hH : 0 ≤ H := SingularIntegralHolder.holderConst_nonneg hα0' hα1'
  set C : ℝ≥0 := ⟨H * A' + 1, by positivity⟩ with hC
  refine ⟨C, fun w hw hwc => ?_⟩
  set L := CZLaplacian.laplacianCoord w with hLdef
  by_cases hL : MemHolder α L
  swap
  · have hCpos : (0 : ℝ) < (C : ℝ) := by
      show 0 < H * A' + 1
      positivity
    have hC0 : (C : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.coe_eq_zero]
      intro h0
      rw [h0, NNReal.coe_zero] at hCpos
      exact lt_irrefl _ hCpos
    rw [eHolderNorm_eq_top.2 hL, ENNReal.mul_top hC0]
    exact le_top
  set M : ℝ≥0 := nnHolderNorm α L with hMdef
  have hLH : HolderWith M α L := hL.holderWith
  -- the complexification
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.mpr le_top)
  let u : 𝓢(Eu, ℂ) := (hwc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hw : ContDiff ℝ ∞ fun x => ((w x : ℝ) : ℂ))
  have hu : (u : Eu → ℂ) = fun x => ((w x : ℝ) : ℂ) := rfl
  have hhess : (CZLaplacianSchwartz.hess i j u : Eu → ℂ) =
      fun x => ((CZLaplacian.coordHessian w i j x : ℝ) : ℂ) := by
    rw [CZLaplacianSchwartz.hess_coe, hu]
    funext x
    exact CZLaplacian.coordHessian_ofReal_comp hw2 i j x
  have hlap : (CZLaplacianSchwartz.lap u : Eu → ℂ) = fun x => ((L x : ℝ) : ℂ) := by
    rw [CZLaplacianSchwartz.lap_coe, hu]
    funext x
    simp only [hLdef, CZLaplacian.laplacianCoord]
    push_cast
    exact Finset.sum_congr rfl fun k _ => CZLaplacian.coordHessian_ofReal_comp hw2 k k x
  -- boundedness and Hölder continuity of `Δu`
  have hLc : Continuous L := CZLaplacian.continuous_laplacianCoord hw2
  have hLcs : HasCompactSupport L := by
    -- compact support from that of `w`
    simp only [hLdef]
    refine HasCompactSupport.of_support_subset_isCompact hwc.isCompact ?_
    intro x hx
    by_contra hxs
    apply hx
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : x ∉ tsupport w := hxs
    have hev : w =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hev1 : (fun y => fderiv ℝ w y (EuclideanSpace.single k 1)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]; simp
    unfold CZLaplacian.coordHessian
    rw [hev1.fderiv_eq]; simp
  obtain ⟨B, hB⟩ := hLc.bounded_above_of_compact_support hLcs
  have hlapB : ∀ z, ‖(CZLaplacianSchwartz.lap u : Eu → ℂ) z‖ ≤ B := by
    intro z; rw [hlap, Complex.norm_real]; exact hB z
  have hlapM : ∀ x y : Eu, ‖(CZLaplacianSchwartz.lap u : Eu → ℂ) x -
      (CZLaplacianSchwartz.lap u : Eu → ℂ) y‖ ≤ (M : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    intro x y
    rw [hlap, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, ← dist_eq_norm]
    exact hLH.dist_le x y
  -- the uniform Hölder bound for the truncated singular integrals
  have hconv : ∀ ε : ℝ, 0 < ε → ∀ x y : Eu,
      ‖ConvolutionL2.conv (kernel η i j ε) (CZLaplacianSchwartz.lap u : Eu → ℂ) x -
        ConvolutionL2.conv (kernel η i j ε) (CZLaplacianSchwartz.lap u : Eu → ℂ) y‖ ≤
        H * A' * M * ‖x - y‖ ^ (α : ℝ) := by
    intro ε hε x y
    obtain ⟨hd, hb⟩ := hA ε hε
    refine SingularIntegralHolder.norm_conv_sub_conv_le_of_sphere hn hd
      (integrable_kernel hη hε i j) hA'0 (fun z hz => ?_) (fun z hz => ?_)
      (fun r _ => integral_sphere_kernel_eq_zero hη hε i j r) hα0' hα1'
      (CZLaplacianSchwartz.lap u).continuous.aestronglyMeasurable hlapB hlapM x y
    · exact (hb z hz).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hb z hz).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  -- pass to the limit
  have hlim : ∀ x y : Eu,
      |(CZLaplacian.coordHessian w i j x - cst n i j * L x) -
        (CZLaplacian.coordHessian w i j y - cst n i j * L y)| ≤
        H * A' * M * ‖x - y‖ ^ (α : ℝ) := by
    intro x y
    have hx := tendsto_conv_kernel hη i j u x
    have hy := tendsto_conv_kernel hη i j u y
    have ht := (hx.sub hy).norm
    have hle := le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hconv ε hε x y)
    rw [hhess, hlap] at hle
    simp only at hle
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact hle
  -- the Hölder bound for the Hessian entry
  have hHW : HolderWith (C * M) α (CZLaplacian.coordHessian w i j) := by
    intro x y
    have hxy := hlim x y
    have hLxy : |L x - L y| ≤ (M : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      rw [← Real.dist_eq, ← dist_eq_norm]; exact hLH.dist_le x y
    have hc0 := cst_nonneg (n := n) i j
    have hc1 := cst_le_one (n := n) i j
    have hpow : 0 ≤ ‖x - y‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hM0 : (0 : ℝ) ≤ M := M.2
    have hreal : dist (CZLaplacian.coordHessian w i j x) (CZLaplacian.coordHessian w i j y) ≤
        ((C * M : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul]
      change _ ≤ (H * A' + 1) * (M : ℝ) * _
      have e : CZLaplacian.coordHessian w i j x - CZLaplacian.coordHessian w i j y =
          ((CZLaplacian.coordHessian w i j x - cst n i j * L x) -
            (CZLaplacian.coordHessian w i j y - cst n i j * L y)) + cst n i j * (L x - L y) := by
        ring
      rw [e]
      calc _ ≤ |(CZLaplacian.coordHessian w i j x - cst n i j * L x) -
            (CZLaplacian.coordHessian w i j y - cst n i j * L y)| + |cst n i j * (L x - L y)| :=
            abs_add_le _ _
        _ ≤ H * A' * M * ‖x - y‖ ^ (α : ℝ) + 1 * (M * ‖x - y‖ ^ (α : ℝ)) := by
            gcongr
            rw [abs_mul, abs_of_nonneg hc0]
            exact mul_le_mul hc1 hLxy (abs_nonneg _) zero_le_one
        _ = (H * A' + 1) * M * ‖x - y‖ ^ (α : ℝ) := by ring
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc eHolderNorm α (CZLaplacian.coordHessian w i j) ≤ ((C * M : ℝ≥0) : ℝ≥0∞) :=
        hHW.eHolderNorm_le
    _ = C * eHolderNorm α L := by rw [ENNReal.coe_mul, hL.coe_nnHolderNorm_eq_eHolderNorm]

end Schauder.WholeSpaceAux

end
