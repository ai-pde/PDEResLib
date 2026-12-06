import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Mikado
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Sobolev
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits
import PDEResearchLib.ConvexIntegration.Library.Torus.EstimateTools

/-!
# The Mikado building blocks of the perturbations (Section 5.1, choice (49))

With `a = d − 1 = n`, `b = 0` (choice (49)) the Mikado density and field in direction `j` are
`Θʲ_μ = μⁿ pipeⱼ` and `Wʲ_μ = pipeⱼ eⱼ`. We use them through the following objects, on `𝕋^{n+1}`:

* `Wvec μ λ y = (pipeₖ(λ y))ₖ = Σⱼ Wʲ_μ(λ y)`, the oscillating Mikado field of the perturbation
  `w` (divergence free, `div_Wvec`);
* `θw μ j = Θʲ_μ (Wʲ_μ)ⱼ = μⁿ pipeⱼ²`, with `∫ θw = 1`;
* the product rule `(Σⱼ cⱼ Θʲ_μ) • Wvec = Σⱼ cⱼ θwⱼ eⱼ` (`sum_Θ_smul_Wvec`), which encodes
  `∫ Θʲ Wʲ = eⱼ` and the disjointness of the supports (Proposition 5.1(a), (c));
* `div ((f (θwⱼ(λ·) − 1)) eⱼ) = ∂ⱼ f (θwⱼ(λ·) − 1)` (`div_mul_θw_sub_one_smul`), the structure of the
  quadratic term (66);
* the norms: `‖Θʲ_μ(λ·)‖_{L¹} = ‖φ‖_{L¹}ⁿ` (50), `‖pipeⱼ‖_{L^r} = (μ⁻¹ ‖φ‖_r^r)^{n/r}` (51),
  `‖∂ᵢ pipeⱼ‖_{L^r} = μ^{1 − n/r} c'_r` (51), `‖θwⱼ(λ·) − 1‖_{L¹} ≤ 2`, and the uniform bound
  `|pipeⱼ| ≤ max(1, ‖φ‖_∞)^{n+1}` (50).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

variable {n : ℕ} (P : Profile)

/-! ### The oscillating Mikado field -/

variable {μ : ℝ}

/-- `Wvec μ λ y = (pipeₖ(λ y))ₖ = Σⱼ pipeⱼ(λ y) eⱼ`. -/
noncomputable def Wvec (μ : ℝ) (l : ℕ) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k => pipe P μ k ((l : ℝ) • y)

theorem contDiff_Wvec (hμ : 2 ≤ μ) (l : ℕ) : ContDiff ℝ ∞ (Wvec (n := n) P μ l) :=
  contDiff_pi.2 fun k => (contDiff_pipe P hμ k).comp (contDiff_const_smul _)

theorem isPeriodic_Wvec (μ : ℝ) (l : ℕ) : IsPeriodic (Wvec (n := n) P μ l) :=
  IsPeriodic.pi fun k => (IsPeriodic.pipe P μ k).nsmul l

theorem norm_Wvec_le (μ : ℝ) (l : ℕ) (y : Fin (n + 1) → ℝ) :
    ‖Wvec P μ l y‖ ≤ pipeMax P (n + 1) :=
  (pi_norm_le_iff_of_nonneg (pipeMax_nonneg P _)).2 fun k => by
    rw [Real.norm_eq_abs]; exact abs_pipe_le P μ k _

/-- `div Wvec = 0`. -/
theorem div_Wvec (hμ : 2 ≤ μ) (l : ℕ) : div (Wvec (n := n) P μ l) = 0 := by
  funext y
  simp only [div, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h := pd_comp_const_smul (f := pipe P μ k) (l : ℝ) k
  have e : (fun z => Wvec P μ l z k) = fun z => pipe P μ k ((l : ℝ) • z) := rfl
  rw [e, h, pd_pipe_self P hμ k]
  simp

/-! ### The profile `θw` -/

/-- `θwⱼ = Θʲ_μ (Wʲ_μ)ⱼ = μⁿ pipeⱼ²`. -/
noncomputable def θw (μ : ℝ) (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) : ℝ :=
  μ ^ (n : ℝ) * pipe P μ j y ^ 2

/-- `θw` is the shared product profile `mikadoQuad` with `a = n`, `b = 0`. -/
theorem θw_eq_mikadoQuad (μ : ℝ) (j : Fin (n + 1)) : θw P μ j = mikadoQuad P n 0 μ j := by
  funext y; simp [θw, mikadoQuad]

theorem hab_n (n : ℕ) : (n : ℝ) + 0 = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring

theorem Θ_mul_pipe (μ : ℝ) (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) :
    Θ P μ j y * pipe P μ j y = θw P μ j y := by
  simp only [Θ, mikadoDensity, θw]; ring

theorem θw_nonneg (hμ : 0 ≤ μ) (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) : 0 ≤ θw P μ j y := by
  rw [θw_eq_mikadoQuad]; exact mikadoQuad_nonneg P hμ j y

theorem contDiff_θw (hμ : 2 ≤ μ) (j : Fin (n + 1)) : ContDiff ℝ ∞ (θw P μ j) := by
  rw [θw_eq_mikadoQuad]; exact contDiff_mikadoQuad P hμ j

theorem isPeriodic_θw (μ : ℝ) (j : Fin (n + 1)) : IsPeriodic (θw P μ j) := by
  rw [θw_eq_mikadoQuad]; exact isPeriodic_mikadoQuad P j

theorem θw_add_smul_unitVec (μ : ℝ) (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (s : ℝ) :
    θw P μ j (y + s • unitVec j) = θw P μ j y := by
  rw [θw_eq_mikadoQuad]; exact mikadoQuad_add_smul_unitVec P j y s

/-- `∫ θwⱼ = 1`. -/
theorem integral_θw (hμ : 2 ≤ μ) (j : Fin (n + 1)) : ∫ y, θw P μ j y ∂(vol (Fin (n + 1))) = 1 := by
  rw [θw_eq_mikadoQuad]; exact integral_mikadoQuad P hμ (hab_n n) (Nat.succ_pos n) j

theorem integral_θw_nsmul (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) (j : Fin (n + 1)) :
    ∫ y, θw P μ j ((l : ℝ) • y) ∂(vol (Fin (n + 1))) = 1 := by
  rw [θw_eq_mikadoQuad]; exact integral_mikadoQuad_nsmul P hμ (hab_n n) (Nat.succ_pos n) hl j

/-- `‖θwⱼ(λ·) − 1‖_{L¹} ≤ 2`. -/
theorem eLpNorm_θw_sub_one_le (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) (j : Fin (n + 1)) :
    eLpNorm (fun y => θw P μ j ((l : ℝ) • y) - 1) 1 (vol (Fin (n + 1))) ≤ 2 := by
  rw [θw_eq_mikadoQuad]
  exact eLpNorm_mikadoQuad_nsmul_sub_one_le P hμ (hab_n n) (Nat.succ_pos n) hl j

/-- The product rule `(Σⱼ cⱼ Θʲ_μ(z)) • Wvec(z) = Σⱼ cⱼ θwⱼ(z) eⱼ` (disjoint pipes). -/
theorem sum_Θ_smul_pipe (hn : 2 ≤ n) (hμ : 2 * ((n + 1 : ℕ) : ℝ) < μ) (c : Fin (n + 1) → ℝ)
    (z : Fin (n + 1) → ℝ) :
    (∑ j, c j * Θ P μ j z) • (fun k => pipe P μ k z) = ∑ j, (c j * θw P μ j z) • unitVec j := by
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, unitVec_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_eq_single k]
  · rw [mul_assoc, Θ_mul_pipe]
  · intro j _ hjk
    have h := pipe_mul_pipe_eq_zero P (by omega) hμ hjk z
    simp only [Θ, mikadoDensity]
    calc c j * (μ ^ (n : ℝ) * pipe P μ j z) * pipe P μ k z
        = c j * μ ^ (n : ℝ) * (pipe P μ j z * pipe P μ k z) := by ring
      _ = 0 := by rw [h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-! ### The divergence structure of the quadratic term -/

/-- `div ((f (θwⱼ(λ·) − 1)) eⱼ) = ∂ⱼ f · (θwⱼ(λ·) − 1)`. -/
theorem div_mul_θw_sub_one_smul (hμ : 2 ≤ μ) (l : ℕ) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (j : Fin (n + 1)) :
    div (fun y => (f y * (θw P μ j ((l : ℝ) • y) - 1)) • unitVec j)
      = fun y => pd j f y * (θw P μ j ((l : ℝ) • y) - 1) := by
  rw [θw_eq_mikadoQuad]; exact div_mul_mikadoQuad_nsmul_sub_one_smul P hμ l hf j

/-- `∫ ∂ⱼ f · (θwⱼ(λ·) − 1) = 0` (it is the integral of a divergence). -/
theorem integral_pd_mul_θw_sub_one (hμ : 2 ≤ μ) (l : ℕ) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) (j : Fin (n + 1)) :
    ∫ y, pd j f y * (θw P μ j ((l : ℝ) • y) - 1) ∂(vol (Fin (n + 1))) = 0 := by
  rw [θw_eq_mikadoQuad]; exact integral_pd_mul_mikadoQuad_nsmul_sub_one P hμ l hf hfc j

/-! ### Norms -/

/-- `‖Θʲ_μ(λ·)‖_{L¹} = ‖φ‖_{L¹}ⁿ` (50). -/
theorem eLpNorm_Θ_nsmul_one (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) (j : Fin (n + 1)) :
    eLpNorm (fun y => Θ P μ j ((l : ℝ) • y)) 1 (vol (Fin (n + 1)))
      = ENNReal.ofReal ((∫ s, |P.φ s|) ^ n) := by
  rw [Torus.eLpNorm_nsmul (isPeriodic_Θ P j) hl ENNReal.one_ne_top, eLpNorm_Θ_one P hμ j]

/-- `‖pipeⱼ‖_{L^r} = (μ⁻¹ ‖φ‖_r^r)^{n/r}` (51). -/
theorem eLpNorm_pipe (hμ : 2 ≤ μ) (j : Fin (n + 1)) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (pipe P μ j) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal ((μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
  have h := eLpNorm_density P (a := 0) hμ j hr
  have e : mikadoDensity P 0 μ j = pipe P μ j := by
    funext y; simp [mikadoDensity]
  rw [e] at h
  rw [h, Real.rpow_zero, one_mul, Nat.add_sub_cancel]

/-- The constant `c'_r = ‖φ'‖_r ‖φ‖_r^{n−1}` of the derivative bound (`pipeDerivConst`). -/
noncomputable abbrev cpd (n : ℕ) (r : ℝ) : ℝ := pipeDerivConst P n r

theorem cpd_nonneg (r : ℝ) : 0 ≤ cpd P n r := pipeDerivConst_nonneg P n r

/-- `‖Wvec‖_{L^r} ≤ (n + 1) (μ⁻¹ ‖φ‖_r^r)^{n/r}`. -/
theorem eLpNorm_Wvec_le (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (Wvec (n := n) P μ l) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  refine (eLpNorm_le_sum_eLpNorm_apply (contDiff_Wvec P hμ l).continuous hp1).trans (le_of_eq ?_)
  calc ∑ k, eLpNorm (fun y => Wvec P μ l y k) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ∑ _k : Fin (n + 1), ENNReal.ofReal ((μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        show eLpNorm (fun y => pipe P μ k ((l : ℝ) • y)) (ENNReal.ofReal r) (vol (Fin (n + 1))) = _
        rw [Torus.eLpNorm_nsmul (IsPeriodic.pipe P μ k) hl ENNReal.ofReal_ne_top,
          eLpNorm_pipe P hμ k hr]
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ ((n : ℝ) / r)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `‖DWvec‖_{L^r} ≤ (n + 1)² λ μ^{1 − n/r} c'_r`. -/
theorem eLpNorm_fderiv_Wvec_le (hn : 1 ≤ n) (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) {r : ℝ}
    (hr : 1 ≤ r) :
    eLpNorm (fderiv ℝ (Wvec (n := n) P μ l)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ((n + 1 : ℕ) * (n + 1 : ℕ) : ℝ≥0∞) * (l * ENNReal.ofReal (μ ^ (1 - (n : ℝ) / r) * cpd P n r)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hWc := contDiff_Wvec (n := n) P hμ l
  refine (eLpNorm_fderiv_le_sum_pd (hWc.of_le (by exact_mod_cast le_top)) hp1).trans ?_
  have hk : ∀ i k, eLpNorm (fun y => pd i (Wvec P μ l) y k) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ l * ENNReal.ofReal (μ ^ (1 - (n : ℝ) / r) * cpd P n r) := by
    intro i k
    have e : (fun y => pd i (Wvec P μ l) y k) = fun y => (l : ℝ) • pd i (pipe P μ k) ((l : ℝ) • y) := by
      funext y
      rw [pd_apply_coord (hWc.differentiable (by simp)) i k y]
      have := congrFun (pd_comp_const_smul (f := pipe P μ k) (l : ℝ) i) y
      exact this
    rw [e, show (fun y => (l : ℝ) • pd i (pipe P μ k) ((l : ℝ) • y))
        = (l : ℝ) • fun y => pd i (pipe P μ k) ((l : ℝ) • y) from rfl, eLpNorm_const_smul,
      Torus.eLpNorm_nsmul ((IsPeriodic.pipe P μ k).pd i) hl ENNReal.ofReal_ne_top]
    have hl' : ‖(l : ℝ)‖ₑ = (l : ℝ≥0∞) := by simp
    rw [hl']
    by_cases hik : i = k
    · subst hik
      rw [pd_pipe_self P hμ i]
      simp
    · rw [eLpNorm_pd_pipe P hn hμ hik hr]
  calc ∑ i, eLpNorm (pd i (Wvec P μ l)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ∑ _i : Fin (n + 1), ∑ _k : Fin (n + 1),
          l * ENNReal.ofReal (μ ^ (1 - (n : ℝ) / r) * cpd P n r) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (eLpNorm_le_sum_eLpNorm_apply
          (continuous_pd hWc (by exact_mod_cast le_top) i) hp1).trans ?_
        exact Finset.sum_le_sum fun k _ => hk i k
    _ = ((n + 1 : ℕ) * (n + 1 : ℕ) : ℝ≥0∞)
          * (l * ENNReal.ofReal (μ ^ (1 - (n : ℝ) / r) * cpd P n r)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          nsmul_eq_mul, mul_assoc]

end ConvexIntegration.NonRenormalized
