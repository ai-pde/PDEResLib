import PDE.FunctionSpaces.SobolevSpace.ChainRuleLipschitz
import PDE.FunctionSpaces.SobolevSpace.CompactSupportInW0
import PDE.Equations.Elliptic.DivergenceForm.ConvexSubsolutions
import PDE.Equations.Elliptic.DirichletPrinciple

/-!
# Convex compositions of bounded weak solutions are weak subsolutions (Sobolev level)

Let `U ⊆ ℝᵈ` be a bounded open set, `A = (aᵢⱼ)` bounded measurable coefficients with
`λ|ξ|² ≤ ξ·A(x)ξ` a.e. (`λ ≥ 0`), and `v ∈ W^{1,2}(U)` a **bounded** (`|v| ≤ M` a.e.) weak solution of
`−div(A∇v) = 0`, i.e. `∫_U Σᵢⱼ aᵢⱼ ∂ᵢv ∂ⱼφ = 0` for all `φ ∈ W₀^{1,2}(U)`. Let `ψ ∈ C²(ℝ)` be convex
and `w ∈ W^{1,2}(U)` with `w = ψ(v)` a.e. Then `w` is a weak subsolution:

  `∫_U Σᵢⱼ aᵢⱼ ∂ᵢw ∂ⱼζ ≤ 0`  for every `ζ ∈ C_c^∞(U)`, `ζ ≥ 0`   (`convex_comp_flux_nonpos_bounded`).

Everything is **proven** from the library's Sobolev calculus — no tested identity is hypothesized:

* boundedness of `v` lets us replace `ψ` by the compactly supported truncation
  `ψ̃ = χ·ψ` (`truncate`), which agrees with `ψ` together with two derivatives on `[-M, M]` and has
  bounded `ψ̃'`, `ψ̃''`;
* the Sobolev chain rule (`Sobolev.compClass_mem_WkpU`, `Sobolev.weakDeriv_compClass_ae`) gives
  `ψ̃'(v) ∈ W^{1,2}(U)` with `∇(ψ̃'(v)) = ψ̃''(v)∇v`, and identifies `w` with `ψ̃(v)`, so
  `∇w = ψ̃'(v)∇v = ψ'(v)∇v`;
* the Leibniz rule for a smooth cutoff (`Sobolev.smoothMulElem`, `Sobolev.weakDeriv_smoothMulElem_ae`)
  gives the admissible test function `φ = ψ̃'(v) ζ ∈ W₀^{1,2}(U)`
  (`Sobolev.smoothMulElem_mem_WkpU0`) with `∇φ = ζ ψ̃''(v)∇v + ψ̃'(v)∇ζ`;
* testing the equation with `φ` and using `ψ'' ≥ 0` (convexity), `ζ ≥ 0` and `∇v·A∇v ≥ 0`
  (ellipticity) discards the curvature term with the right sign.

Also: `exists_comp_mem_WkpU_of_bounded` (`ψ(v) ∈ W^{1,2}(U)` for bounded `v`), the flux functional
`fluxForm` with its continuity in the `W^{1,2}` norm (`continuous_fluxForm_right`), its value on
elements a.e. equal to test functions (`fluxForm_eq_of_ae_eq_test`), and the extension of the
subsolution inequality from nonnegative test functions to their `W^{1,2}`-limits
(`fluxForm_nonpos_of_tendsto`).
-/

open MeasureTheory Filter Topology Sobolev
open scoped ENNReal InnerProductSpace

namespace Elliptic

/-! ### Truncation of a `C²` function to a compactly supported one -/

/-- A smooth bump on `ℝ` equal to `1` on `[-(|R|+1), |R|+1]`, supported in `(-(|R|+2), |R|+2)`. -/
noncomputable def realBump (R : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩

/-- The truncation `ψ̃ = χ_R · ψ`, equal to `ψ` on `[-R, R]` and compactly supported. -/
noncomputable def truncate (R : ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ := fun s => realBump R s * ψ s

theorem mem_ball_realBump_of_abs_le {R s : ℝ} (hs : |s| ≤ R) :
    s ∈ Metric.ball (0 : ℝ) (realBump R).rIn := by
  simp only [realBump, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  linarith [le_abs_self R]

theorem truncate_eventuallyEq_of_mem_ball {R : ℝ} (ψ : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) (realBump R).rIn) : truncate R ψ =ᶠ[𝓝 t] ψ := by
  filter_upwards [(realBump R).eventuallyEq_one_of_mem_ball ht] with s hs
  simp only [truncate, hs, Pi.one_apply, one_mul]

theorem truncate_eventuallyEq {R : ℝ} (ψ : ℝ → ℝ) {s : ℝ} (hs : |s| ≤ R) :
    truncate R ψ =ᶠ[𝓝 s] ψ :=
  truncate_eventuallyEq_of_mem_ball ψ (mem_ball_realBump_of_abs_le hs)

theorem truncate_eq {R : ℝ} (ψ : ℝ → ℝ) {s : ℝ} (hs : |s| ≤ R) : truncate R ψ s = ψ s :=
  (truncate_eventuallyEq ψ hs).eq_of_nhds

theorem deriv_truncate_eq {R : ℝ} (ψ : ℝ → ℝ) {s : ℝ} (hs : |s| ≤ R) :
    deriv (truncate R ψ) s = deriv ψ s :=
  (truncate_eventuallyEq ψ hs).deriv_eq

theorem deriv_deriv_truncate_eq {R : ℝ} (ψ : ℝ → ℝ) {s : ℝ} (hs : |s| ≤ R) :
    deriv (deriv (truncate R ψ)) s = deriv (deriv ψ) s := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_realBump_of_abs_le hs)] with t ht
  exact (truncate_eventuallyEq_of_mem_ball ψ ht).deriv_eq

theorem contDiff_truncate {n : ℕ∞} {R : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (truncate R ψ) :=
  (realBump R).contDiff.mul hψ

theorem contDiff_two_truncate {R : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (truncate R ψ) :=
  contDiff_truncate (n := 2) hψ

theorem hasCompactSupport_truncate (R : ℝ) (ψ : ℝ → ℝ) : HasCompactSupport (truncate R ψ) :=
  (realBump R).hasCompactSupport.mul_right

/-- `ψ̃'` is `C¹` with bounded derivative `ψ̃''`, and `ψ̃'` is itself bounded. -/
theorem truncate_deriv_bounds {R : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (deriv (truncate R ψ)) ∧
      (∃ M₁, ∀ s, |deriv (truncate R ψ) s| ≤ M₁) ∧
      ∃ M₂, ∀ s, |deriv (deriv (truncate R ψ)) s| ≤ M₂ := by
  have h2 : ContDiff ℝ (1 + 1) (truncate R ψ) := contDiff_two_truncate hψ
  have h1 : ContDiff ℝ 1 (deriv (truncate R ψ)) := h2.deriv'
  have h1' : ContDiff ℝ (0 + 1) (deriv (truncate R ψ)) := h1
  have h0 : ContDiff ℝ 0 (deriv (deriv (truncate R ψ))) := h1'.deriv'
  have hcs : HasCompactSupport (deriv (truncate R ψ)) := (hasCompactSupport_truncate R ψ).deriv
  obtain ⟨M₁, hM₁⟩ := h1.continuous.bounded_above_of_compact_support hcs
  obtain ⟨M₂, hM₂⟩ := h0.continuous.bounded_above_of_compact_support hcs.deriv
  exact ⟨h1, ⟨M₁, fun s => by simpa [Real.norm_eq_abs] using hM₁ s⟩,
    ⟨M₂, fun s => by simpa [Real.norm_eq_abs] using hM₂ s⟩⟩

/-! ### The Sobolev-level theorem -/

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **`ψ(v) ∈ W^{1,2}(U)` for bounded `v ∈ W^{1,2}(U)`, `ψ ∈ C²`, `U` bounded.** -/
theorem exists_comp_mem_WkpU_of_bounded (hb : Bornology.IsBounded U) (v : WkpU d 1 2 U hU)
    {M : ℝ} (hvM : ∀ᵐ x ∂(μU d U), |(v : (Fin d → ℝ) → ℝ) x| ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ w : WkpU d 1 2 U hU, ⇑w =ᵐ[μU d U] fun x => ψ ((v : (Fin d → ℝ) → ℝ) x) := by
  obtain ⟨-, ⟨M₁, hM₁⟩, -⟩ := truncate_deriv_bounds (R := M) hψ
  have hψt1 : ContDiff ℝ 1 (truncate M ψ) := (contDiff_two_truncate hψ).of_le (by norm_num)
  have hψtv : MemLp (fun x => truncate M ψ ((v : (Fin d → ℝ) → ℝ) x)) 2 (μU d U) :=
    memLp_comp_of_bounded hb hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) (WkpU.memLp v)
  refine ⟨⟨_, compClass_mem_WkpU v hψt1 hM₁ hψtv⟩, ?_⟩
  filter_upwards [compClass_coe hU hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) v.val,
    hvM] with x hx hxM
  exact hx.trans (truncate_eq ψ hxM)

set_option maxHeartbeats 800000 in
/-- **Convex compositions of bounded weak solutions are weak subsolutions.** `U` bounded open,
`aᵢⱼ` measurable with `|aᵢⱼ| ≤ Λ` a.e. and `λ Σξᵢ² ≤ Σᵢⱼ aᵢⱼ ξᵢ ξⱼ` a.e. (`λ ≥ 0`),
`v ∈ W^{1,2}(U)` with `|v| ≤ M` a.e. a weak solution of `−div(A∇v) = 0` (tested against all of
`W₀^{1,2}(U)`), `ψ ∈ C²(ℝ)` convex, and `w ∈ W^{1,2}(U)` with `w = ψ(v)` a.e. Then
`∫_U Σᵢⱼ aᵢⱼ ∂ᵢw ∂ⱼζ ≤ 0` for every nonnegative `ζ ∈ C_c^∞(U)`. -/
theorem convex_comp_flux_nonpos_bounded (hb : Bornology.IsBounded U)
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ᵐ x ∂(μU d U), ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (v : WkpU d 1 2 U hU) {M : ℝ} (hvM : ∀ᵐ x ∂(μU d U), |(v : (Fin d → ℝ) → ℝ) x| ≤ M)
    (hsol : ∀ φ : WkpU d 1 2 U hU, φ ∈ WkpU0 d 1 2 U hU →
      ∫ x, ∑ i, ∑ j, a i j x * (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        (WkpU.weakDeriv φ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x ∂(μU d U) = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hconv : ConvexOn ℝ Set.univ ψ)
    (w : WkpU d 1 2 U hU) (hw : ⇑w =ᵐ[μU d U] fun x => ψ ((v : (Fin d → ℝ) → ℝ) x))
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (hζ0 : ∀ x, 0 ≤ ζ x) :
    ∫ x, ∑ i, ∑ j, a i j x * (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ ζ x (Pi.single j 1) ∂(μU d U) ≤ 0 := by
  haveI : IsFiniteMeasure (μU d U) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  -- notation for the weak gradient of `v`
  set Dv : Fin d → (Fin d → ℝ) → ℝ :=
    fun i => (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) with hDv
  have hDv_memLp : ∀ i, MemLp (Dv i) 2 (μU d U) := fun i => WkpU.weakDeriv_memLp v 1 le_rfl _
  have hv_meas : AEStronglyMeasurable (v : (Fin d → ℝ) → ℝ) (μU d U) := (WkpU.memLp v).1
  -- the truncation `ψ̃` and its derivative `F = ψ̃'`
  obtain ⟨hF1, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := truncate_deriv_bounds (R := M) hψ
  set ψt := truncate M ψ with hψt_def
  set F := deriv ψt with hF_def
  have hψt1 : ContDiff ℝ 1 ψt := (contDiff_two_truncate hψ).of_le (by norm_num)
  have hψ'' : ∀ s, 0 ≤ deriv (deriv ψ) s :=
    deriv2_nonneg_of_convexOn hconv (hψ.differentiable (by norm_num))
  have hF'_nonneg : ∀ᵐ x ∂(μU d U), 0 ≤ deriv F ((v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [hvM] with x hx
    rw [hF_def, hψt_def, deriv_deriv_truncate_eq ψ hx]; exact hψ'' _
  have hF'_meas : AEStronglyMeasurable (fun x => deriv F ((v : (Fin d → ℝ) → ℝ) x)) (μU d U) :=
    (hF1.continuous_deriv le_rfl).comp_aestronglyMeasurable hv_meas
  have hF_meas : AEStronglyMeasurable (fun x => F ((v : (Fin d → ℝ) → ℝ) x)) (μU d U) :=
    hF1.continuous.comp_aestronglyMeasurable hv_meas
  -- `g = F(v) ∈ W^{1,2}(U)`, `∇g = F'(v)∇v`
  have hFv : MemLp (fun x => F ((v : (Fin d → ℝ) → ℝ) x)) 2 (μU d U) :=
    memLp_comp_of_bounded hb hF1.continuous (abs_sub_le_of_deriv_bound hF1 hM₂) (WkpU.memLp v)
  set g : WkpU d 1 2 U hU :=
    ⟨compClass hU hF1.continuous (abs_sub_le_of_deriv_bound hF1 hM₂) v.val,
      compClass_mem_WkpU v hF1 hM₂ hFv⟩ with hg_def
  have hg_coe : ⇑g =ᵐ[μU d U] fun x => F ((v : (Fin d → ℝ) → ℝ) x) :=
    compClass_coe hU hF1.continuous (abs_sub_le_of_deriv_bound hF1 hM₂) v.val
  have hg_grad : ∀ i, (WkpU.weakDeriv g 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => deriv F ((v : (Fin d → ℝ) → ℝ) x) * Dv i x :=
    fun i => weakDeriv_compClass_ae v hF1 hM₂ hFv i
  -- the test function `φ = ζ g ∈ W₀^{1,2}(U)`, `∇φ = ζ ∇g + g ∇ζ`
  set φ : WkpU d 1 2 U hU := smoothMulElem hζ g with hφ_def
  have hφ0 : φ ∈ WkpU0 d 1 2 U hU := smoothMulElem_mem_WkpU0 ENNReal.ofNat_ne_top hζ g
  have hφ_grad : ∀ j, (WkpU.weakDeriv φ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (WkpU.weakDeriv g 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single j 1) * (g : (Fin d → ℝ) → ℝ) x :=
    fun j => weakDeriv_smoothMulElem_ae hζ g j
  -- bounded continuous factors
  obtain ⟨Cζ, hCζ⟩ := hζ.2.2.continuous.bounded_above_of_compact_support hζ.1
  have hDζ : ∀ j, ∃ C, ∀ x, ‖fderiv ℝ ζ x (Pi.single j 1)‖ ≤ C := fun j =>
    (fderiv_single_mem_Cc_inftyU hζ j).2.2.continuous.bounded_above_of_compact_support
      (fderiv_single_mem_Cc_inftyU hζ j).1
  -- the curvature and flux integrands
  set Q : (Fin d → ℝ) → ℝ := fun x => ∑ i, ∑ j, a i j x * Dv i x * Dv j x with hQ
  set curv : (Fin d → ℝ) → ℝ :=
    fun x => ζ x * deriv F ((v : (Fin d → ℝ) → ℝ) x) * Q x with hcurv
  set flux : (Fin d → ℝ) → ℝ := fun x => ∑ i, ∑ j, a i j x * Dv i x *
    (F ((v : (Fin d → ℝ) → ℝ) x) * fderiv ℝ ζ x (Pi.single j 1)) with hflux
  -- integrability
  have hQ_int : ∀ i j, Integrable (fun x => a i j x * Dv i x * Dv j x) (μU d U) := by
    intro i j
    have h := ((hDv_memLp i).integrable_mul (hDv_memLp j)).bdd_mul (ha i j)
      ((haΛ i j).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
    exact h.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have hQ_int' : Integrable Q (μU d U) :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hQ_int i j
  have hcurv_int : Integrable curv (μU d U) := by
    refine hQ_int'.bdd_mul (hζ.2.2.continuous.aestronglyMeasurable.mul hF'_meas)
      (c := Cζ * M₂) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hCζ x) (by rw [Real.norm_eq_abs]; exact hM₂ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hCζ x))
  have hflux_int : Integrable flux (μU d U) := by
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    obtain ⟨C, hC⟩ := hDζ j
    have h1 : Integrable (Dv i) (μU d U) := (hDv_memLp i).integrable one_le_two
    have h2 := h1.bdd_mul (ha i j) ((haΛ i j).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
    have h3 := h2.bdd_mul (hF_meas.mul
      (fderiv_single_mem_Cc_inftyU hζ j).2.2.continuous.aestronglyMeasurable)
      (c := M₁ * C) (ae_of_all _ fun x => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hM₁ _) (hC x) (norm_nonneg _)
          ((abs_nonneg _).trans (hM₁ ((v : (Fin d → ℝ) → ℝ) x))))
    exact h3.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  -- the tested identity, rewritten
  have hint_eq : (fun x => ∑ i, ∑ j, a i j x * Dv i x *
      (WkpU.weakDeriv φ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => curv x + flux x := by
    filter_upwards [ae_all_iff.mpr hφ_grad, hg_coe, ae_all_iff.mpr hg_grad] with x hx hgx hgx'
    simp only [hx, hgx', hgx, hcurv, hflux, hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htest := hsol φ hφ0
  rw [integral_congr_ae hint_eq, integral_add hcurv_int hflux_int] at htest
  have hcurv_nonneg : 0 ≤ ∫ x, curv x ∂(μU d U) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hF'_nonneg, hell] with x hx hQx
    have hQ0 : 0 ≤ Q x :=
      le_trans (mul_nonneg hlam (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hQx (fun i => Dv i x))
    exact mul_nonneg (mul_nonneg (hζ0 x) hx) hQ0
  have hflux_nonpos : ∫ x, flux x ∂(μU d U) ≤ 0 := by linarith
  -- identify `w` with `ψ̃(v) ∈ W^{1,2}(U)` and its gradient
  have hψtv : MemLp (fun x => ψt ((v : (Fin d → ℝ) → ℝ) x)) 2 (μU d U) :=
    memLp_comp_of_bounded hb hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) (WkpU.memLp v)
  have hw_eq : w = ⟨compClass hU hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) v.val,
      compClass_mem_WkpU v hψt1 hM₁ hψtv⟩ := by
    apply Subtype.ext; apply Subtype.ext; apply AEEqFun.ext
    have h1 := compClass_coe hU hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) v.val
    filter_upwards [hw, h1, hvM] with x hx hx1 hxM
    rw [hx1]
    exact hx.trans (truncate_eq ψ hxM).symm
  have hw_grad : ∀ i, (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => F ((v : (Fin d → ℝ) → ℝ) x) * Dv i x := by
    intro i
    rw [hw_eq]
    exact weakDeriv_compClass_ae v hψt1 hM₁ hψtv i
  -- conclude
  have hgoal_eq : (fun x => ∑ i, ∑ j, a i j x *
      (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ ζ x (Pi.single j 1)) =ᵐ[μU d U] flux := by
    filter_upwards [ae_all_iff.mpr hw_grad] with x hx
    simp only [hx, hflux]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [integral_congr_ae hgoal_eq]
  exact hflux_nonpos

/-! ### The flux functional `T(φ) = ∫ Σᵢⱼ aᵢⱼ ∂ᵢw ∂ⱼφ` and its continuity in `W^{1,2}` -/

/-- The bilinear flux functional `B[w, φ] = ∫_U Σᵢⱼ aᵢⱼ ∂ᵢw ∂ⱼφ` on `W^{1,2}(U)`. -/
noncomputable def fluxForm (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (w φ : WkpU d 1 2 U hU) : ℝ :=
  ∫ x, ∑ i, ∑ j, a i j x * (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
    (WkpU.weakDeriv φ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x ∂(μU d U)

/-- `aᵢⱼ ∂ᵢw ∈ L²(U)` for bounded measurable `aᵢⱼ`. -/
theorem memLp_coeff_mul_weakDeriv (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) (w : WkpU d 1 2 U hU) (i j : Fin d) :
    MemLp (fun x => a i j x * (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) 2
      (μU d U) := by
  refine MemLp.of_le_mul (c := Λ) (WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i))
    ((ha i j).mul (WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).1) ?_
  filter_upwards [haΛ i j] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Each integrand `aᵢⱼ ∂ᵢw ∂ⱼφ` is integrable. -/
theorem integrable_fluxForm_term (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) (w φ : WkpU d 1 2 U hU) (i j : Fin d) :
    Integrable (fun x => a i j x * (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      (WkpU.weakDeriv φ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) (μU d U) :=
  (memLp_coeff_mul_weakDeriv a ha haΛ w i j).integrable_mul (WkpU.weakDeriv_memLp φ 1 le_rfl _)

/-- `B[w, φ] = Σᵢⱼ ⟪aᵢⱼ ∂ᵢw, ∂ⱼφ⟫_{L²}`. -/
theorem fluxForm_eq_sum_inner (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) (w φ : WkpU d 1 2 U hU) :
    fluxForm a w φ = ∑ i, ∑ j,
      ⟪(memLp_coeff_mul_weakDeriv a ha haΛ w i j).toLp _, gradComp φ j⟫_ℝ := by
  unfold fluxForm
  rw [integral_finsetSum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_fluxForm_term a ha haΛ w φ i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_fluxForm_term a ha haΛ w φ i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_coeff_mul_weakDeriv a ha haΛ w i j).coeFn_toLp,
    (WkpU.weakDeriv_memLp φ 1 le_rfl (fun _ => j)).coeFn_toLp] with x hx1 hx2
  simp only [gradComp, WkpU.derivtoLp, RCLike.inner_apply, RCLike.conj_to_real] at hx2 ⊢
  rw [hx1, hx2]; ring

/-- **Continuity of the flux functional** in its second argument for the `W^{1,2}` norm. -/
theorem continuous_fluxForm_right (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) (w : WkpU d 1 2 U hU) :
    Continuous (fun φ : WkpU d 1 2 U hU => fluxForm a w φ) := by
  have h : (fun φ : WkpU d 1 2 U hU => fluxForm a w φ) = fun φ => ∑ i, ∑ j,
      ⟪(memLp_coeff_mul_weakDeriv a ha haΛ w i j).toLp _, gradComp φ j⟫_ℝ :=
    funext fun φ => fluxForm_eq_sum_inner a ha haΛ w φ
  rw [h]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  have hLip : LipschitzWith 1 (fun φ : WkpU d 1 2 U hU => gradComp φ j) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← gradComp_sub]
    exact WkpU.norm_derivtoLp_le (w₁ - w₂) 1 le_rfl (fun _ => j)
  exact ((innerSL ℝ _).continuous).comp hLip.continuous

/-- The weak derivative of a `W^{1,2}` element a.e. equal to a test function `ζ ∈ C_c^∞(U)` is the
classical derivative `∂ⱼζ` a.e. -/
theorem weakDeriv_ae_eq_fderiv_of_ae_eq_test (φ : WkpU d 1 2 U hU) {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (hφ : ⇑φ =ᵐ[μU d U] ζ) (j : Fin d) :
    (WkpU.weakDeriv φ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ ζ x (Pi.single j 1) := by
  have hDCc := FderivCcinfty (fun _ : Fin 1 => j) hζ
  have hIs : IsWeakMultiDerivU U (fun _ : Fin 1 => j) φ.val
      (ccClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hζ (fun _ => j) hφ (ccClass_coe hDCc.2.2.continuous hDCc.1)
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => j) φ.val
    (WkpU.hasWeakDeriv φ 1 le_rfl (fun _ => j)) (ccClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  exact huniq.trans ((ccClass_coe hDCc.2.2.continuous hDCc.1).trans
    (.of_forall fun x => by dsimp only; rw [iteratedFDeriv_one_apply]; rfl))

/-- `B[w, φ] = ∫ Σᵢⱼ aᵢⱼ ∂ᵢw ∂ⱼζ` when `φ = ζ` a.e. for a test function `ζ`. -/
theorem fluxForm_eq_of_ae_eq_test (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (w φ : WkpU d 1 2 U hU)
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (hφ : ⇑φ =ᵐ[μU d U] ζ) :
    fluxForm a w φ = ∫ x, ∑ i, ∑ j, a i j x *
      (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ ζ x (Pi.single j 1) ∂(μU d U) := by
  unfold fluxForm
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (weakDeriv_ae_eq_fderiv_of_ae_eq_test φ hζ hφ)] with x hx
  simp only [hx]

/-- **Extension by continuity**: if `B[w, φₖ] ≤ 0` along a sequence `φₖ → v` in `W^{1,2}(U)`, then
`B[w, v] ≤ 0`. -/
theorem fluxForm_nonpos_of_tendsto (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) (w : WkpU d 1 2 U hU)
    {φseq : ℕ → WkpU d 1 2 U hU} {v : WkpU d 1 2 U hU} (hlim : Tendsto φseq atTop (𝓝 v))
    (hle : ∀ k, fluxForm a w (φseq k) ≤ 0) : fluxForm a w v ≤ 0 :=
  le_of_tendsto' (((continuous_fluxForm_right a ha haΛ w).tendsto v).comp hlim) hle

/-- **Convex compositions of bounded weak solutions: `B[w, φ] ≤ 0` for `φ ∈ W^{1,2}(U)` a.e. equal
to a nonnegative test function.** (`convex_comp_flux_nonpos_bounded` in `fluxForm` form.) -/
theorem fluxForm_nonpos_of_ae_eq_test (hb : Bornology.IsBounded U)
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (ha : ∀ i j, AEStronglyMeasurable (a i j) (μU d U))
    {Λ : ℝ} (haΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ᵐ x ∂(μU d U), ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (v : WkpU d 1 2 U hU) {M : ℝ} (hvM : ∀ᵐ x ∂(μU d U), |(v : (Fin d → ℝ) → ℝ) x| ≤ M)
    (hsol : ∀ φ : WkpU d 1 2 U hU, φ ∈ WkpU0 d 1 2 U hU → fluxForm a v φ = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hconv : ConvexOn ℝ Set.univ ψ)
    (w : WkpU d 1 2 U hU) (hw : ⇑w =ᵐ[μU d U] fun x => ψ ((v : (Fin d → ℝ) → ℝ) x))
    (φ : WkpU d 1 2 U hU) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (hζ0 : ∀ x, 0 ≤ ζ x)
    (hφ : ⇑φ =ᵐ[μU d U] ζ) :
    fluxForm a w φ ≤ 0 := by
  rw [fluxForm_eq_of_ae_eq_test a w φ hζ hφ]
  exact convex_comp_flux_nonpos_bounded hb a ha haΛ hlam hell v hvM hsol hψ hconv w hw hζ hζ0

/-! ### Chain rule for compositions of bounded Sobolev functions -/

/-- **Chain rule `∂ᵢ(ψ(v)) = ψ'(v) ∂ᵢv` for bounded `v ∈ W^{1,2}(U)`, `ψ ∈ C²`, `U` bounded.**
If `w ∈ W^{1,2}(U)` agrees a.e. with `ψ(v)`, then its weak derivatives are `ψ'(v) ∂ᵢv` a.e.
(The `C¹`-with-bounded-derivative chain rule is applied to the compactly supported truncation
`truncate M ψ`, which agrees with `ψ` together with its derivative on the range `[-M, M]` of `v`.) -/
theorem weakDeriv_ae_eq_of_ae_eq_comp_bounded (hb : Bornology.IsBounded U) (v : WkpU d 1 2 U hU)
    {M : ℝ} (hvM : ∀ᵐ x ∂(μU d U), |(v : (Fin d → ℝ) → ℝ) x| ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (w : WkpU d 1 2 U hU) (hw : ⇑w =ᵐ[μU d U] fun x => ψ ((v : (Fin d → ℝ) → ℝ) x))
    (i : Fin d) :
    (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => deriv ψ ((v : (Fin d → ℝ) → ℝ) x) *
          (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x := by
  obtain ⟨-, ⟨M₁, hM₁⟩, -⟩ := truncate_deriv_bounds (R := M) hψ
  have hψt1 : ContDiff ℝ 1 (truncate M ψ) := (contDiff_two_truncate hψ).of_le (by norm_num)
  have hψtv : MemLp (fun x => truncate M ψ ((v : (Fin d → ℝ) → ℝ) x)) 2 (μU d U) :=
    memLp_comp_of_bounded hb hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) (WkpU.memLp v)
  have hw_eq : w = ⟨compClass hU hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) v.val,
      compClass_mem_WkpU v hψt1 hM₁ hψtv⟩ := by
    apply Subtype.ext; apply Subtype.ext; apply AEEqFun.ext
    have h1 := compClass_coe hU hψt1.continuous (abs_sub_le_of_deriv_bound hψt1 hM₁) v.val
    filter_upwards [hw, h1, hvM] with x hx hx1 hxM
    rw [hx1]
    exact hx.trans (truncate_eq ψ hxM).symm
  rw [hw_eq]
  filter_upwards [weakDeriv_compClass_ae v hψt1 hM₁ hψtv i, hvM] with x hx hxM
  rw [hx, deriv_truncate_eq ψ hxM]

end Elliptic
