import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResLib.Toolkit.ODE.Flows.GlobalFlowRegularity
import PDEResLib.Toolkit.ODE.Flows.ParameterVariationalEquation

/-!
# Parameter-dependent ODEs along a reference solution: existence, `C¹` dependence and the
# derivative with respect to the parameter

Consider the non-autonomous parameter-dependent initial value problem
`y' = g(y, ε, t)`, `y(0) = y₀`, with `g : E × ℝ × ℝ → E` of class `C¹` on a finite-dimensional
space `E`, and suppose the unperturbed solution `ȳ` (`ε = 0`) exists on a compact interval
`[a, b] ∋ 0`.  We prove (`exists_flow_along_solution`) that for `(y, ε)` in a neighbourhood of
`(y₀, 0)` the solution `Φ_t(y; ε)` exists on all of `[a, b]`, is `C¹` in `(y, ε)` for every `t`,
and that with `M(t) = D_y Φ_t(y₀; 0)`:

* `M(0) = I`, `M' = D₁g(ȳ(t), 0, t) M` (the variational equation), `M(t)` is invertible;
* `∂_ε Φ_t(y₀; ε)|_{ε = 0} = ∫₀ᵗ M(t) M(s)⁻¹ D₂g(ȳ(s), 0, s) ds` (variation of constants).

Uniqueness of the solution is `eq_of_hasDerivAt_Icc`.  The classical **scalar-input form**
`y' = f(y, ε u(t))` is `exists_flow_along_solution_input` (with `D₂g = D₂f(ȳ, 0) u(t)`).

## Method

The problem is made autonomous on the augmented phase space `E × ℝ × ℝ` with the field
`augField g (y, ε, τ) = (g (y, ε, τ), 0, 1)`.  The field is cut off by a smooth bump `χ` equal to
`1` on a large ball containing the reference orbit `{(ȳ t, 0, t) : t ∈ [a, b]}` (only the first
component is multiplied by `χ`, so that `ε` and `τ` still evolve as `ε' = 0`, `τ' = 1`).  The
cut-off field is globally Lipschitz, so it has a global flow `φ`
(`ODEFlow.exists_isGlobalFlow_of_lipschitzWith`), which is `C¹` in space for every time and
satisfies the variational equation (`ODEFlow.IsGlobalFlow`).  Grönwall keeps the orbits of nearby
initial points inside the ball on `[a, b]`, where the cut-off field agrees with `augField g`; there
`Φ_t(y; ε) = (φ_t (y, ε, 0)).1` solves the original equation.  The derivatives `M` and
`z = ∂_ε Φ` are the `E`-components of `Dφ_t(y₀, 0, 0)` applied to `(v, 0, 0)` and `(0, 1, 0)`;
the variational equation of `φ` gives `M' = A M`, `z' = A z + b`, and
`ODE.Variational.eq_fundamental_integral` gives the formula.
-/

open Set Filter Topology Metric intervalIntegral
open scoped NNReal

namespace ODE.ParameterFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The augmented autonomous field and its cut-off -/

/-- The augmented autonomous field `(y, ε, τ) ↦ (g (y, ε, τ), 0, 1)` for `y' = g(y, ε, t)`. -/
def augField (g : E × ℝ × ℝ → E) (p : E × ℝ × ℝ) : E × ℝ × ℝ := (g p, 0, 1)

/-- If `g` is continuously differentiable, then `augField g` is continuously differentiable. -/
theorem contDiff_augField {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (augField g) :=
  hg.prodMk contDiff_const

/-- The derivative of the augmented field: `D (augField g) p = (Dg p, 0)`. -/
theorem hasFDerivAt_augField {g : E × ℝ × ℝ → E} (hg : Differentiable ℝ g) (p : E × ℝ × ℝ) :
    HasFDerivAt (augField g) ((fderiv ℝ g p).prod 0) p :=
  (hg p).hasFDerivAt.prodMk (hasFDerivAt_const _ _)

/-- The cut-off field `(y, ε, τ) ↦ (χ(y, ε, τ) • g (y, ε, τ), 0, 1)`. -/
def cutoffField (g : E × ℝ × ℝ → E) (χ : E × ℝ × ℝ → ℝ) (p : E × ℝ × ℝ) : E × ℝ × ℝ :=
  (χ p • g p, 0, 1)

/-- The cut-off vector field is `C¹`. -/
theorem contDiff_cutoffField {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hχ : ContDiff ℝ 1 χ) : ContDiff ℝ 1 (cutoffField g χ) :=
  (hχ.smul hg).prodMk contDiff_const

/-- Where the cutoff equals `1`, the cut-off field is the augmented field. -/
theorem cutoffField_eq_augField {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} {p : E × ℝ × ℝ}
    (h : χ p = 1) : cutoffField g χ p = augField g p := by
  simp [cutoffField, augField, h]

/-- A `C¹` function with compact support is globally Lipschitz. -/
theorem exists_lipschitzWith_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : E → G} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    ∃ K : ℝ≥0, LipschitzWith K h := by
  obtain ⟨C, hC⟩ := (hh.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (hh.differentiable one_ne_zero) fun p ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hC p).trans (le_max_left _ _)

/-- The cut-off field is globally Lipschitz when `χ` is `C¹` with compact support. -/
theorem exists_lipschitzWith_cutoffField {g : E × ℝ × ℝ → E}
    {χ : E × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffField g χ) := by
  have hc : HasCompactSupport fun p ↦ χ p • g p := hχc.smul_right
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_hasCompactSupport (hχ.smul hg) hc
  exact ⟨max K 0, hK.prodMk (LipschitzWith.const ((0 : ℝ), (1 : ℝ)))⟩

/-! ### Flows of the cut-off field -/

section Flow

variable {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ}

/-- Along the flow of the cut-off field, `ε` is constant and `τ` advances at unit speed:
`(φ_t x).2 = (x.2.1, x.2.2 + t)`. -/
theorem IsGlobalFlow.snd_apply (hφ : ODEFlow.IsGlobalFlow (cutoffField g χ) φ) (t : ℝ)
    (x : E × ℝ × ℝ) : (φ t x).2 = (x.2.1, x.2.2 + t) := by
  have hd : ∀ s, HasDerivAt (fun s ↦ (φ s x).2 - ((x.2.1 : ℝ), x.2.2 + s)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ (φ s x).2) ((cutoffField g χ (φ s x)).2) s :=
      (ContinuousLinearMap.snd ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hφ.hasDerivAt s x)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((x.2.1 : ℝ), x.2.2 + s)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s x.2.1).prodMk ((hasDerivAt_id s).const_add x.2.2)
    exact (h1.sub h2).congr_deriv (by simp [cutoffField])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rw [hφ.init, add_zero, Prod.mk.eta, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- The first component of the flow solves `y' = χ • g`. -/
theorem IsGlobalFlow.hasDerivAt_fst (hφ : ODEFlow.IsGlobalFlow (cutoffField g χ) φ) (t : ℝ)
    (x : E × ℝ × ℝ) : HasDerivAt (fun s ↦ (φ s x).1) (χ (φ t x) • g (φ t x)) t :=
  (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hφ.hasDerivAt t x)

end Flow

/-! ### Uniqueness for `y' = g(y, ε, t)` -/

/-- **Uniqueness on `[a, b]`** for `y' = g(y, ε, t)` with `g` of class `C¹`: two solutions with the
same value at `0 ∈ (a, b)` agree on `[a, b]`. -/
theorem eq_of_hasDerivAt_Icc [FiniteDimensional ℝ E] {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {ε : ℝ} {ψ₁ ψ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a b, HasDerivAt ψ₁ (g (ψ₁ t, ε, t)) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt ψ₂ (g (ψ₂ t, ε, t)) t) (h0 : ψ₁ 0 = ψ₂ 0) :
    ∀ t ∈ Icc a b, ψ₁ t = ψ₂ t := by
  intro t ht
  set c₁ : ℝ → E × ℝ × ℝ := fun t ↦ (ψ₁ t, ε, t) with hc₁
  set c₂ : ℝ → E × ℝ × ℝ := fun t ↦ (ψ₂ t, ε, t) with hc₂
  have hd : ∀ (ψ : ℝ → E), (∀ t ∈ Icc a b, HasDerivAt ψ (g (ψ t, ε, t)) t) →
      ∀ t ∈ Ioo a b, HasDerivAt (fun t ↦ ((ψ t, ε, t) : E × ℝ × ℝ))
        (augField g (ψ t, ε, t)) t := fun ψ hψ t ht ↦
    (hψ t (Ioo_subset_Icc_self ht)).prodMk ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))
  have hc : ∀ (ψ : ℝ → E), (∀ t ∈ Icc a b, HasDerivAt ψ (g (ψ t, ε, t)) t) →
      ContinuousOn (fun t ↦ ((ψ t, ε, t) : E × ℝ × ℝ)) (Icc a b) := fun ψ hψ t ht ↦
    ((hψ t ht).continuousAt.prodMk (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have h := LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided (contDiff_augField hg)
    (show (0 : ℝ) ∈ Ioo a b from ⟨ha, hb⟩) (hc ψ₁ h₁) (hd ψ₁ h₁) (hc ψ₂ h₂) (hd ψ₂ h₂)
    (by simp [h0]) ht
  exact congrArg Prod.fst h

/-! ### Variation of constants in evolution-operator form -/

section Variational

variable [FiniteDimensional ℝ E]

/-- The inverse of the fundamental solution is continuous. -/
theorem continuous_inverse_fundamental {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {M : ℝ → E →L[ℝ] E} (hM : ∀ t, HasDerivAt M ((A t).comp (M t)) t) (hM0 : M 0 = 1) :
    Continuous fun s ↦ Ring.inverse (M s) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun s ↦ (hM s).continuousAt
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  have h1 := NormedRing.inverse_continuousAt
    (ODE.Variational.isUnit_fundamental hA hM hM0 s).unit
  rw [IsUnit.unit_spec] at h1
  exact h1.comp hMc.continuousAt

/-- **Variation of constants, evolution-operator form**: if `z' = A(t) z + b(t)`, `z(0) = 0`, and
`M' = A(t) M`, `M(0) = 1`, then `z(t) = ∫₀ᵗ M(t) M(s)⁻¹ b(s) ds`. -/
theorem eq_integral_evolution {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {b : ℝ → E}
    (hb : Continuous b) {M : ℝ → E →L[ℝ] E} (hM : ∀ t, HasDerivAt M ((A t).comp (M t)) t)
    (hM0 : M 0 = 1) {z : ℝ → E} (hz : ∀ t, HasDerivAt z (A t (z t) + b t) t) (hz0 : z 0 = 0)
    (t : ℝ) : z t = ∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (b s) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [ODE.Variational.eq_fundamental_integral hA hb hM hM0 hz hz0 t]
  have hint : Continuous fun s ↦ Ring.inverse (M s) (b s) :=
    (continuous_inverse_fundamental hA hM hM0).clm_apply hb
  rw [← (M t).intervalIntegral_comp_comm (hint.intervalIntegrable 0 t)]
  rfl

end Variational

/-! ### The flow near a reference solution -/

section Main

variable [FiniteDimensional ℝ E]

/-- The flow started at `(y₀, 0, 0)` is the given solution `c` (step in the proof of
`exists_flow_along_solution`). -/
private theorem exists_flow_along_solution_href {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E × ℝ × ℝ → E} {y₀ : E} {ybar : ℝ → E} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hybar0 : ybar 0 = y₀)
    (hybar : ∀ t ∈ Icc a b, HasDerivAt ybar (g (ybar t, 0, t)) t)
    {c : ℝ → E × ℝ × ℝ} (hc_def : c = fun t ↦ (ybar t, 0, t)) (hcc : ContinuousOn c (Icc a b))
    {R : ℝ} (hcR : ∀ t ∈ Icc a b, ‖c t‖ ≤ R) (hR0 : 0 ≤ R) {χ : ContDiffBump (0 : E × ℝ × ℝ)}
    (hχ_def : χ = ⟨R + 1, R + 2, by linarith, by linarith⟩) {F : E × ℝ × ℝ → E × ℝ × ℝ}
    (hF_def : F = cutoffField g χ) (hFc : ContDiff ℝ 1 F) {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ}
    (hφ : ODEFlow.IsGlobalFlow (cutoffField g (↑χ : E × ℝ × ℝ → ℝ)) φ)
    (hFeq : ∀ p : E × ℝ × ℝ, ‖p‖ ≤ R + 1 → F p = augField g p) : ∀ t ∈ Icc a b, φ t (y₀, 0, 0) = c t
    := by
  subst hF_def hχ_def hc_def
  set c : ℝ → E × ℝ × ℝ := fun t ↦ (ybar t, 0, t) with hc_def
  set χ : ContDiffBump (0 : E × ℝ × ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩ with hχ_def
  set F : E × ℝ × ℝ → E × ℝ × ℝ := cutoffField g χ with hF_def
  have hφc : ContinuousOn (fun t ↦ φ t (y₀, 0, 0)) (Icc a b) :=
    (hφ.continuous_orbit _).continuousOn
  have hcd : ∀ t ∈ Ioo a b, HasDerivAt c (F (c t)) t := by
    intro t ht
    rw [hFeq (c t) ((hcR t (Ioo_subset_Icc_self ht)).trans (by linarith))]
    exact (hybar t (Ioo_subset_Icc_self ht)).prodMk
      ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
  have heq : φ 0 (y₀, 0, 0) = c 0 := by simp [hφ.init, hc_def, hybar0]
  exact LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided hFc ⟨ha, hb⟩ hφc
    (fun t _ ↦ hφ.hasDerivAt t _) hcc hcd heq

/-- Trajectories started near `(y₀, 0, 0)` stay in the ball of radius `R + 1` (step in the proof of
`exists_flow_along_solution`). -/
private theorem exists_flow_along_solution_htube {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E × ℝ × ℝ → E} {y₀ : E} (ybar : ℝ → E) {a b : ℝ}
    {c : ℝ → E × ℝ × ℝ} (hc_def : c = fun t ↦ (ybar t, 0, t)) {R : ℝ}
    (hcR : ∀ t ∈ Icc a b, ‖c t‖ ≤ R) (hR0 : 0 ≤ R) {χ : ContDiffBump (0 : E × ℝ × ℝ)}
    (hχ_def : χ = ⟨R + 1, R + 2, by linarith, by linarith⟩) {K : ℝ≥0}
    (hK : LipschitzWith K (cutoffField g (↑χ : E × ℝ × ℝ → ℝ))) {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ}
    (hφ : ODEFlow.IsGlobalFlow (cutoffField g (↑χ : E × ℝ × ℝ → ℝ)) φ)
    (href : ∀ t ∈ Icc a b, φ t (y₀, 0, 0) = c t) {T : ℝ} (hT_def : T = max (-a) b) {r : ℝ}
    (hr_def : r = Real.exp (-(K * T))) :
    ∀ x ∈ ball ((y₀, 0, 0) : E × ℝ × ℝ) r, ∀ t ∈ Icc a b, ‖φ t x‖ ≤ R + 1 := by
  subst hr_def hT_def hχ_def hc_def
  set c : ℝ → E × ℝ × ℝ := fun t ↦ (ybar t, 0, t) with hc_def
  set χ : ContDiffBump (0 : E × ℝ × ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩ with hχ_def
  set T : ℝ := max (-a) b with hT_def
  set r : ℝ := Real.exp (-(K * T)) with hr_def
  intro x hx t ht
  have h1 := hφ.dist_le_of_lipschitzWith hK x (y₀, 0, 0) t
  have h2 : |t| ≤ T :=
    abs_le.mpr ⟨by linarith [ht.1, le_max_left (-a) b], ht.2.trans (le_max_right _ _)⟩
  have h3 : dist (φ t x) (φ t (y₀, 0, 0)) < 1 := by
    calc dist (φ t x) (φ t (y₀, 0, 0)) ≤ dist x (y₀, 0, 0) * Real.exp (K * |t|) := h1
      _ ≤ dist x (y₀, 0, 0) * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)) dist_nonneg
      _ < r * Real.exp (K * T) := mul_lt_mul_of_pos_right (mem_ball.mp hx) (Real.exp_pos _)
      _ = 1 := by rw [hr_def, ← Real.exp_add]; simp
  rw [href t ht] at h3
  calc ‖φ t x‖ = ‖c t + (φ t x - c t)‖ := by rw [add_sub_cancel]
    _ ≤ ‖c t‖ + ‖φ t x - c t‖ := norm_add_le _ _
    _ ≤ R + 1 := add_le_add (hcR t ht) (by rw [← dist_eq_norm]; exact h3.le)

/-- The linearised field `L t` does not change the parameter component (step in the proof of
`exists_flow_along_solution`). -/
private theorem exists_flow_along_solution_hLsnd {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y₀ : E} {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ}
    (hsnd : ∀ t x, (φ t x).2 = (x.2.1, x.2.2 + t)) {L : ℝ → (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ)}
    (hφd : ∀ t, HasFDerivAt (φ t) (L t) (y₀, 0, 0)) : ∀ t (v : E × ℝ × ℝ), (L t v).2 = v.2 := by
  intro t v
  have h1 : HasFDerivAt (fun x : E × ℝ × ℝ ↦ (φ t x).2)
      ((ContinuousLinearMap.snd ℝ E (ℝ × ℝ)).comp (L t)) (y₀, 0, 0) :=
    (ContinuousLinearMap.snd ℝ E (ℝ × ℝ)).hasFDerivAt.comp _ (hφd t)
  have h2 : HasFDerivAt (fun x : E × ℝ × ℝ ↦ (φ t x).2)
      (ContinuousLinearMap.snd ℝ E (ℝ × ℝ)) (y₀, 0, 0) := by
    have : (fun x : E × ℝ × ℝ ↦ (φ t x).2) = fun x ↦ x.2 + ((0:ℝ), t) := by
      funext x; rw [hsnd]; ext <;> simp
    rw [this]; exact hasFDerivAt_snd.add_const _
  have := congrArg (fun L ↦ L v) (h1.unique h2)
  simpa using this

/-- **Existence, `C¹` dependence and the parameter derivative of the flow along a reference
solution.**  Let `g : E × ℝ × ℝ → E` be `C¹` and let `ȳ` solve `ȳ' = g(ȳ, 0, t)`, `ȳ 0 = y₀` on
`[a, b] ∋ 0`.  Then there are `r > 0` and a family `Φ_t(y; ε)` such that for `y ∈ B(y₀, r)`,
`|ε| < r`: `Φ_0(y; ε) = y` and `∂_t Φ_t(y; ε) = g(Φ_t(y; ε), ε, t)` on `[a, b]`; every `Φ_t` is
`C¹` in `(y, ε)`; `Φ_t(y₀; 0) = ȳ t`; and for `M(t) = D_y Φ_t(y₀; 0)`:
`M(0) = I`, `M' = D₁g(ȳ(t), 0, t) M` on `(a, b)`, `M(t)` is invertible, and
`∂_ε Φ_t(y₀; ε)|_{ε=0} = ∫₀ᵗ M(t) M(s)⁻¹ D₂g(ȳ(s), 0, s) ds` on `[a, b]`. -/
theorem exists_flow_along_solution {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g)
    {y₀ : E} {ybar : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hybar0 : ybar 0 = y₀)
    (hybar : ∀ t ∈ Icc a b, HasDerivAt ybar (g (ybar t, 0, t)) t) :
    ∃ r > 0, ∃ Φ : ℝ → E → ℝ → E,
      (∀ y ∈ ball y₀ r, ∀ ε ∈ Ioo (-r) r, Φ 0 y ε = y ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun t ↦ Φ t y ε) (g (Φ t y ε, ε, t)) t) ∧
      (∀ t, ContDiff ℝ 1 fun p : E × ℝ ↦ Φ t p.1 p.2) ∧
      (∀ t ∈ Icc a b, Φ t y₀ 0 = ybar t) ∧
      ∀ M : ℝ → E →L[ℝ] E, (∀ t ∈ Icc a b, HasFDerivAt (fun y ↦ Φ t y 0) (M t) y₀) →
        M 0 = 1 ∧
        (∀ t ∈ Ioo a b, HasDerivAt M
          (((fderiv ℝ g (ybar t, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))).comp (M t)) t) ∧
        (∀ t ∈ Icc a b, IsUnit (M t)) ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ Φ t y₀ ε)
          (∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (fderiv ℝ g (ybar s, 0, s) (0, 1, 0)))
          0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  -- the reference orbit in the augmented space and a ball containing it
  set c : ℝ → E × ℝ × ℝ := fun t ↦ (ybar t, 0, t) with hc_def
  have hybarc : ContinuousOn ybar (Icc a b) :=
    fun t ht ↦ (hybar t ht).continuousAt.continuousWithinAt
  have hcc : ContinuousOn c (Icc a b) :=
    hybarc.prodMk (continuousOn_const.prodMk continuousOn_id)
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E × ℝ × ℝ)).1
    (isCompact_Icc.image_of_continuousOn hcc).isBounded
  have hcR : ∀ t ∈ Icc a b, ‖c t‖ ≤ R := fun t ht ↦
    mem_closedBall_zero_iff.mp (hR ⟨t, ht, rfl⟩)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hcR 0 h0ab)
  -- the bump and the cut-off field
  let χ : ContDiffBump (0 : E × ℝ × ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ1 : ∀ p : E × ℝ × ℝ, ‖p‖ ≤ R + 1 → χ p = 1 := fun p hp ↦
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hp)
  set F := cutoffField g χ with hF_def
  have hFc : ContDiff ℝ 1 F := contDiff_cutoffField hg χ.contDiff
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffField hg χ.contDiff χ.hasCompactSupport
  obtain ⟨φ, hφ⟩ := ODEFlow.exists_isGlobalFlow_of_lipschitzWith hK
  have hFeq : ∀ p : E × ℝ × ℝ, ‖p‖ ≤ R + 1 → F p = augField g p := fun p hp ↦
    cutoffField_eq_augField (hχ1 p hp)
  have hFeq' : ∀ p : E × ℝ × ℝ, ‖p‖ ≤ R → F =ᶠ[𝓝 p] augField g := by
    intro p hp
    have : ∀ᶠ q in 𝓝 p, ‖q‖ < R + 1 :=
      (continuous_norm.tendsto p).eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with q hq
    exact hFeq q hq.le
  have hsnd : ∀ t x, (φ t x).2 = (x.2.1, x.2.2 + t) := fun t x ↦ IsGlobalFlow.snd_apply hφ t x
  -- the reference orbit is an orbit of the flow
  have href : ∀ t ∈ Icc a b, φ t (y₀, 0, 0) = c t := exists_flow_along_solution_href ha hb hybar0
      hybar hc_def hcc hcR hR0 rfl rfl hFc hφ hFeq
  -- the tube: nearby orbits stay in the ball of radius `R + 1` on `[a, b]` (Grönwall)
  set T : ℝ := max (-a) b with hT_def
  set r : ℝ := Real.exp (-(K * T)) with hr_def
  have hr0 : 0 < r := Real.exp_pos _
  have htube : ∀ x ∈ ball ((y₀, 0, 0) : E × ℝ × ℝ) r, ∀ t ∈ Icc a b, ‖φ t x‖ ≤ R + 1 :=
      exists_flow_along_solution_htube ybar rfl hcR hR0 rfl hK hφ href rfl hr_def
  have hmem : ∀ y ∈ ball y₀ r, ∀ ε ∈ Ioo (-r) r,
      ((y, ε, (0:ℝ)) : E × ℝ × ℝ) ∈ ball ((y₀, 0, 0) : E × ℝ × ℝ) r := by
    intro y hy ε hε
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_zero]
    exact max_lt (mem_ball.mp hy) (max_lt (abs_lt.mpr hε) hr0)
  -- the solution family
  refine ⟨r, hr0, fun t y ε ↦ (φ t (y, ε, 0)).1, ?_, ?_, ?_, ?_⟩
  · intro y hy ε hε
    refine ⟨by simp [hφ.init], fun t ht ↦ ?_⟩
    have h := IsGlobalFlow.hasDerivAt_fst hφ t (y, ε, 0)
    rw [hχ1 _ (htube _ (hmem y hy ε hε) t ht), one_smul] at h
    have hp : φ t (y, ε, 0) = ((φ t (y, ε, 0)).1, ε, t) := by
      ext
      · rfl
      · simp [hsnd]
      · simp [hsnd]
    exact h.congr_deriv (congrArg g hp)
  · intro t
    exact ((hφ.contDiff hFc t).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst
  · intro t ht
    change (φ t (y₀, 0, 0)).1 = ybar t
    rw [href t ht]
  -- the derivatives
  intro M hM
  set L : ℝ → (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ) := fun t ↦ fderiv ℝ (φ t) (y₀, 0, 0) with hL_def
  have hL : ∀ t, HasDerivAt L ((fderiv ℝ F (φ t (y₀, 0, 0))).comp (L t)) t :=
    fun t ↦ hφ.hasDerivAt_fderiv hFc t _
  have hL0 : L 0 = ContinuousLinearMap.id ℝ _ := hφ.fderiv_zero _
  have hφd : ∀ t, HasFDerivAt (φ t) (L t) (y₀, 0, 0) := fun t ↦
    ((hφ.contDiffAt hFc t _).differentiableAt one_ne_zero).hasFDerivAt
  have hLsnd : ∀ t (v : E × ℝ × ℝ), (L t v).2 = v.2 := exists_flow_along_solution_hLsnd hsnd hφd
  -- `Mt = D_y Φ_t(y₀; 0)` and `z = ∂_ε Φ_t(y₀; ε)|₀`, read off from `Dφ_t`
  set Mt : ℝ → E →L[ℝ] E := fun t ↦ (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).comp
    ((L t).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))) with hMt_def
  set z : ℝ → E := fun t ↦ (L t ((0 : E), (1 : ℝ), (0 : ℝ))).1 with hz_def
  have hL_inl : ∀ t (v : E), L t (v, 0, 0) = (Mt t v, 0, 0) := fun t v ↦
    Prod.ext rfl (by rw [hLsnd])
  have hL_e : ∀ t, L t (0, 1, 0) = (z t, 1, 0) := fun t ↦ Prod.ext rfl (by rw [hLsnd])
  have hMt_fderiv : ∀ t, HasFDerivAt (fun y ↦ (φ t (y, 0, 0)).1) (Mt t) y₀ := by
    intro t
    have h1 : HasFDerivAt (fun y : E ↦ ((y, ((0:ℝ), (0:ℝ))) : E × ℝ × ℝ))
        (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) y₀ := hasFDerivAt_prodMk_left y₀ _
    have h2 : HasFDerivAt (fun y : E ↦ φ t (y, 0, 0))
        ((L t).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))) y₀ := (hφd t).comp y₀ h1
    exact (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).hasFDerivAt.comp y₀ h2
  have hz_deriv : ∀ t, HasDerivAt (fun ε ↦ (φ t (y₀, ε, 0)).1) (z t) 0 := by
    intro t
    have h1 : HasDerivAt (fun ε : ℝ ↦ ((y₀, ε, (0:ℝ)) : E × ℝ × ℝ))
        ((0 : E), (1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_const 0 y₀).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0:ℝ)))
    have h2 : HasDerivAt (fun ε : ℝ ↦ φ t (y₀, ε, 0)) (L t (0, 1, 0)) 0 :=
      (hφd t).comp_hasDerivAt (0:ℝ) h1
    exact (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h2
  -- the coefficients of the variational equations (along the cut-off field)
  set At : ℝ → E →L[ℝ] E := fun t ↦ (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).comp
    ((fderiv ℝ F (φ t (y₀, 0, 0))).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))) with hAt_def
  set bt : ℝ → E := fun t ↦ (fderiv ℝ F (φ t (y₀, 0, 0)) (0, 1, 0)).1 with hbt_def
  have hDF : Continuous fun t ↦ fderiv ℝ F (φ t (y₀, 0, 0)) :=
    (hFc.continuous_fderiv one_ne_zero).comp (hφ.continuous_orbit _)
  have hAt : Continuous At := continuous_const.clm_comp (hDF.clm_comp continuous_const)
  have hbt : Continuous bt := (hDF.clm_apply continuous_const).fst
  have hMt' : ∀ t, HasDerivAt Mt ((At t).comp (Mt t)) t := by
    intro t
    have h := (hasDerivAt_const t (ContinuousLinearMap.fst ℝ E (ℝ × ℝ))).clm_comp
      ((hL t).clm_comp (hasDerivAt_const t (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))))
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add,
      add_zero] at h
    refine h.congr_deriv ?_
    ext v
    change (fderiv ℝ F (φ t (y₀, 0, 0)) (L t (v, 0, 0))).1 =
      (fderiv ℝ F (φ t (y₀, 0, 0)) (Mt t v, 0, 0)).1
    rw [hL_inl]
  have hz' : ∀ t, HasDerivAt z (At t (z t) + bt t) t := by
    intro t
    have h := (hL t).clm_apply (hasDerivAt_const t ((0 : E), (1 : ℝ), (0 : ℝ)))
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at h
    have h2 := (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
    refine h2.congr_deriv ?_
    change (fderiv ℝ F (φ t (y₀, 0, 0)) (L t (0, 1, 0))).1 =
      (fderiv ℝ F (φ t (y₀, 0, 0)) (z t, 0, 0)).1 + (fderiv ℝ F (φ t (y₀, 0, 0)) (0, 1, 0)).1
    rw [hL_e t, ← Prod.fst_add, ← map_add]
    congr 2
    ext <;> simp
  have hMt0 : Mt 0 = 1 := by
    ext v
    change (L 0 (v, 0, 0)).1 = v
    rw [hL0]; rfl
  have hz0 : z 0 = 0 := by
    change (L 0 (0, 1, 0)).1 = 0
    rw [hL0]; rfl
  -- identification with `M` on `[a, b]`
  have hMeq : ∀ t ∈ Icc a b, M t = Mt t := fun t ht ↦ (hM t ht).unique (hMt_fderiv t)
  -- on `[a, b]` the coefficients are those of `g` along `ybar`
  have hDFeq : ∀ t ∈ Icc a b,
      fderiv ℝ F (φ t (y₀, 0, 0)) = (fderiv ℝ g (ybar t, 0, t)).prod 0 := by
    intro t ht
    rw [href t ht, (hFeq' (c t) (hcR t ht)).fderiv_eq,
      (hasFDerivAt_augField (hg.differentiable one_ne_zero) (c t)).fderiv]
  have hAeq : ∀ t ∈ Icc a b,
      At t = (fderiv ℝ g (ybar t, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) := by
    intro t ht
    ext v
    simp [hAt_def, hDFeq t ht]
  have hbeq : ∀ t ∈ Icc a b, bt t = fderiv ℝ g (ybar t, 0, t) (0, 1, 0) := by
    intro t ht
    simp [hbt_def, hDFeq t ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMeq 0 h0ab, hMt0]
  · intro t ht
    have hev : M =ᶠ[𝓝 t] Mt := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hMeq s hs
    have := (hMt' t).congr_of_eventuallyEq hev
    rwa [hAeq t (Ioo_subset_Icc_self ht), ← hMeq t (Ioo_subset_Icc_self ht)] at this
  · intro t ht
    rw [hMeq t ht]
    exact ODE.Variational.isUnit_fundamental hAt hMt' hMt0 t
  · intro t ht
    have hform := eq_integral_evolution hAt hbt hMt' hMt0 hz' hz0 t
    have hsub : uIcc 0 t ⊆ Icc a b := uIcc_subset_Icc h0ab ht
    have hint : (∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (fderiv ℝ g (ybar s, 0, s) (0, 1, 0)))
        = ∫ s in (0:ℝ)..t, (Mt t * Ring.inverse (Mt s)) (bt s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      show (M t * Ring.inverse (M s)) (fderiv ℝ g (ybar s, 0, s) (0, 1, 0)) =
        (Mt t * Ring.inverse (Mt s)) (bt s)
      rw [hMeq t ht, hMeq s (hsub hs), hbeq s (hsub hs)]
    rw [hint, ← hform]
    exact hz_deriv t

end Main

/-! ### The scalar-input form `y' = f(y, ε u(t))` -/

section Input

variable {f : E × ℝ → E} {u : ℝ → ℝ}

/-- The field of `y' = f(y, ε u(t))` in the form `g(y, ε, t)`. -/
def inputField (f : E × ℝ → E) (u : ℝ → ℝ) (p : E × ℝ × ℝ) : E := f (p.1, p.2.1 * u p.2.2)

/-- The vector field with input is `C¹`. -/
theorem contDiff_inputField (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (inputField f u) :=
  hf.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).mul (hu.comp (contDiff_snd.comp contDiff_snd))))

/-- `D₁ (inputField f u) (y, 0, t) = D₁ f (y, 0)`. -/
theorem fderiv_inputField_comp_inl (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) (y : E) (t : ℝ) :
    (fderiv ℝ (inputField f u) (y, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) =
      (fderiv ℝ f (y, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hg := contDiff_inputField hf hu
  have h1 : HasFDerivAt (fun v : E ↦ inputField f u (v, 0, t))
      ((fderiv ℝ (inputField f u) (y, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))) y :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y ((0:ℝ), t))
  have h2 : HasFDerivAt (fun v : E ↦ inputField f u (v, 0, t))
      ((fderiv ℝ f (y, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)) y := by
    have : (fun v : E ↦ inputField f u (v, 0, t)) = fun v ↦ f (v, 0) := by
      funext v; simp [inputField]
    rw [this]
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y (0:ℝ))
  exact h1.unique h2

/-- `D₂ (inputField f u) (y, 0, t) · 1 = D₂ f (y, 0) · u(t)`. -/
theorem fderiv_inputField_apply (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) (y : E) (t : ℝ) :
    fderiv ℝ (inputField f u) (y, 0, t) (0, 1, 0) = fderiv ℝ f (y, 0) (0, u t) := by
  have hg := contDiff_inputField hf hu
  have h1 : HasDerivAt (fun ε : ℝ ↦ inputField f u (y, ε, t))
      (fderiv ℝ (inputField f u) (y, 0, t) (0, 1, 0)) 0 :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const 0 y).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)))
  have h2 : HasDerivAt (fun ε : ℝ ↦ inputField f u (y, ε, t)) (fderiv ℝ f (y, 0) (0, u t)) 0 := by
    have : (fun ε : ℝ ↦ inputField f u (y, ε, t)) = fun ε ↦ f (y, ε * u t) := by
      funext ε; simp [inputField]
    rw [this]
    have h := (hf.differentiable one_ne_zero (y, 0 * u t)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) y).prodMk ((hasDerivAt_id (0:ℝ)).mul_const (u t)))
    simp only [zero_mul, one_mul] at h
    exact h
  exact h1.unique h2

variable [FiniteDimensional ℝ E]

/-- **Uniqueness on `[a, b]`** for `y' = f(y, ε u(t))`. -/
theorem eq_of_hasDerivAt_Icc_input (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {ε : ℝ} {ψ₁ ψ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a b, HasDerivAt ψ₁ (f (ψ₁ t, ε * u t)) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt ψ₂ (f (ψ₂ t, ε * u t)) t) (h0 : ψ₁ 0 = ψ₂ 0) :
    ∀ t ∈ Icc a b, ψ₁ t = ψ₂ t :=
  eq_of_hasDerivAt_Icc (contDiff_inputField hf hu) ha hb (ε := ε) h₁ h₂ h0

/-- **The flow of `y' = f(y, ε u(t))` along a reference solution and its parameter derivative**:
the specialisation of `exists_flow_along_solution` to `g(y, ε, t) = f(y, ε u(t))`, with
`A(t) = D₁f(ȳ(t), 0)` and `D₂g(ȳ(s), 0, s) = D₂f(ȳ(s), 0) u(s)`. -/
theorem exists_flow_along_solution_input (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u)
    {y₀ : E} {ybar : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hybar0 : ybar 0 = y₀)
    (hybar : ∀ t ∈ Icc a b, HasDerivAt ybar (f (ybar t, 0)) t) :
    ∃ r > 0, ∃ Φ : ℝ → E → ℝ → E,
      (∀ y ∈ ball y₀ r, ∀ ε ∈ Ioo (-r) r, Φ 0 y ε = y ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun t ↦ Φ t y ε) (f (Φ t y ε, ε * u t)) t) ∧
      (∀ t, ContDiff ℝ 1 fun p : E × ℝ ↦ Φ t p.1 p.2) ∧
      (∀ t ∈ Icc a b, Φ t y₀ 0 = ybar t) ∧
      ∀ M : ℝ → E →L[ℝ] E, (∀ t ∈ Icc a b, HasFDerivAt (fun y ↦ Φ t y 0) (M t) y₀) →
        M 0 = 1 ∧
        (∀ t ∈ Ioo a b, HasDerivAt M
          (((fderiv ℝ f (ybar t, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (M t)) t) ∧
        (∀ t ∈ Icc a b, IsUnit (M t)) ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ Φ t y₀ ε)
          (∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (fderiv ℝ f (ybar s, 0) (0, u s))) 0 := by
  have hg := contDiff_inputField hf hu
  have hybar' : ∀ t ∈ Icc a b, HasDerivAt ybar (inputField f u (ybar t, 0, t)) t := fun t ht ↦ by
    simpa [inputField] using hybar t ht
  obtain ⟨r, hr, Φ, h1, h2, h3, h4⟩ := exists_flow_along_solution hg ha hb hybar0 hybar'
  refine ⟨r, hr, Φ, fun y hy ε hε ↦ ⟨(h1 y hy ε hε).1, fun t ht ↦ (h1 y hy ε hε).2 t ht⟩,
    h2, h3, fun M hM ↦ ?_⟩
  obtain ⟨hM0, hMvar, hMunit, hform⟩ := h4 M hM
  refine ⟨hM0, fun t ht ↦ ?_, hMunit, fun t ht ↦ ?_⟩
  · have := hMvar t ht
    rwa [fderiv_inputField_comp_inl hf hu] at this
  · have := hform t ht
    simp only [fderiv_inputField_apply hf hu] at this
    exact this

end Input

end ODE.ParameterFlow
