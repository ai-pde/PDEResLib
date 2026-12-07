import PDEResearchLib.ConvexIntegration.Transport.SpaceTime

/-!
# Weak solutions of the continuity equation on `(0,1) × 𝕋^ι`

The transport (continuity) equation with an incompressible field,

  `∂ₜρ + div (ρ u) = 0`, `div u = 0`,

is understood in the sense of distributions on `(0,1) × 𝕋^ι` (equation (8) of Modena–Székelyhidi):

  `∫₀¹ ∫_{𝕋} ρ (∂ₜφ + u · ∇φ) dx dt = 0` for every test function `φ ∈ C_c^∞((0,1) × 𝕋^ι)`,

and `div u = 0` means `∫_{𝕋} u(t) · ∇ψ = 0` for all smooth periodic `ψ` (`IsWeaklyDivFree`).
The convex-integration scheme works with the *continuity-defect equation* (25),

  `∂ₜρ + div (ρ u) = - div R`, `div u = 0`,

whose weak form is `∫∫ ρ (∂ₜφ + u · ∇φ) = - ∫∫ R · ∇φ`.

Main declarations:

* `ConvexIntegration.weakIntegrand ρ u φ t x = ρ (∂ₜφ + u · ∇φ)`;
* `ConvexIntegration.IsWeakSolution ρ u`, `ConvexIntegration.IsWeakDefectSolution ρ u R`: the
  weak formulations (with the integrability of the time integrands built in, so that the
  iterated integrals are meaningful);
* `ConvexIntegration.IsClassicalDefectSolution ρ u R`: smooth periodic `(ρ, u, R)` solving the
  continuity-defect equation pointwise, with `div u = 0`;
* `IsClassicalDefectSolution.isWeakDefectSolution`: classical solutions are weak solutions
  (integration by parts in `x` on the torus and in `t`), on `𝕋^{n+1}`;
* `IsClassicalDefectSolution.isWeaklyDivFree`: `u(t)` is weakly divergence-free.
-/

open MeasureTheory Set Torus
open scoped ContDiff

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `v : 𝕋^ι → ℝ^ι` is weakly divergence-free: `∫_{𝕋} v · ∇ψ = 0` for all smooth periodic `ψ`. -/
def IsWeaklyDivFree (v : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ ψ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ψ → IsPeriodic ψ → ∫ x, ∑ i, v x i * pd i ψ x ∂(vol ι) = 0

/-- The integrand `ρ (∂ₜφ + u · ∇φ)` of the weak formulation. -/
noncomputable def weakIntegrand (ρ : ℝ → (ι → ℝ) → ℝ) (u : ℝ → (ι → ℝ) → ι → ℝ)
    (φ : TestFunction ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  ρ t x * (dt φ t x + ∑ i, u t x i * pd i (φ t) x)

/-- The integrand `R · ∇φ` of the defect term. -/
noncomputable def defectIntegrand (R : ℝ → (ι → ℝ) → ι → ℝ) (φ : TestFunction ι) (t : ℝ)
    (x : ι → ℝ) : ℝ :=
  ∑ i, R t x i * pd i (φ t) x

/-- `(ρ, u)` is a weak solution of `∂ₜρ + div (ρ u) = 0` on `(0,1) × 𝕋^ι`, `u` being weakly
divergence-free. -/
structure IsWeakSolution (ρ : ℝ → (ι → ℝ) → ℝ) (u : ℝ → (ι → ℝ) → ι → ℝ) : Prop where
  /-- For every `φ : TestFunction ι`, `fun t => ∫ x, weakIntegrand ρ u φ t x ∂ (vol ι)` is
  integrable. -/
  integrable : ∀ φ : TestFunction ι, Integrable fun t => ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)
  /-- For every `φ : TestFunction ι`, `∫ t, ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)` vanishes. -/
  eq : ∀ φ : TestFunction ι, ∫ t, ∫ x, weakIntegrand ρ u φ t x ∂(vol ι) = 0
  /-- For every `t ∈ Ioo (0 : ℝ) 1`, `IsWeaklyDivFree (u t)`. -/
  divFree : ∀ t ∈ Ioo (0 : ℝ) 1, IsWeaklyDivFree (u t)

/-- `(ρ, u, R)` is a weak solution of the continuity-defect equation
`∂ₜρ + div (ρ u) = - div R` on `(0,1) × 𝕋^ι`, `u` being weakly divergence-free. -/
structure IsWeakDefectSolution (ρ : ℝ → (ι → ℝ) → ℝ) (u R : ℝ → (ι → ℝ) → ι → ℝ) : Prop where
  /-- For every `φ : TestFunction ι`, `fun t => ∫ x, weakIntegrand ρ u φ t x ∂ (vol ι)` is
  integrable. -/
  integrable : ∀ φ : TestFunction ι, Integrable fun t => ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)
  /-- For every `φ : TestFunction ι`, `fun t => ∫ x, defectIntegrand R φ t x ∂ (vol ι)` is
  integrable. -/
  integrable_defect :
    ∀ φ : TestFunction ι, Integrable fun t => ∫ x, defectIntegrand R φ t x ∂(vol ι)
  /-- For every `φ : TestFunction ι`, `∫ t, ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)` equals `- ∫ t,
  ∫ x, defectIntegrand R φ t x ∂(vol ι)`. -/
  eq : ∀ φ : TestFunction ι, ∫ t, ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)
    = - ∫ t, ∫ x, defectIntegrand R φ t x ∂(vol ι)
  /-- For every `t ∈ Ioo (0 : ℝ) 1`, `IsWeaklyDivFree (u t)`. -/
  divFree : ∀ t ∈ Ioo (0 : ℝ) 1, IsWeaklyDivFree (u t)

/-- A weak defect solution with vanishing defect is a weak solution. -/
theorem IsWeakDefectSolution.isWeakSolution {ρ : ℝ → (ι → ℝ) → ℝ} {u : ℝ → (ι → ℝ) → ι → ℝ}
    (h : IsWeakDefectSolution ρ u fun _ _ => 0) : IsWeakSolution ρ u where
  integrable := h.integrable
  eq φ := by rw [h.eq φ]; simp [defectIntegrand]
  divFree := h.divFree

/-- A classical solution of the continuity-defect equation: smooth periodic `(ρ, u, R)` with
`∂ₜρ + div (ρ u) = - div R` and `div u = 0` pointwise. -/
structure IsClassicalDefectSolution (ρ : ℝ → (ι → ℝ) → ℝ) (u R : ℝ → (ι → ℝ) → ι → ℝ) :
    Prop where
  /-- `ρ` is smooth and periodic. -/
  ρ_smooth : IsSmoothPeriodic ρ
  /-- `u` is smooth and periodic. -/
  u_smooth : IsSmoothPeriodic u
  /-- `R` is smooth and periodic. -/
  R_smooth : IsSmoothPeriodic R
  /-- For every `t x`, `dt ρ t x + div (fun y => ρ t y • u t y) x` equals `- div (R t) x`. -/
  eq : ∀ t x, dt ρ t x + div (fun y => ρ t y • u t y) x = - div (R t) x
  /-- For every `t x`, `div (u t) x` vanishes. -/
  divFree : ∀ t x, div (u t) x = 0

/-! ### Smoothness of the integrands -/

section integrands

variable {ρ : ℝ → (ι → ℝ) → ℝ} {u R : ℝ → (ι → ℝ) → ι → ℝ} (φ : TestFunction ι)

/-- If `ρ` is smooth and periodic and `u` is smooth and periodic, then `weakIntegrand ρ u φ` is
smooth and periodic. -/
theorem isSmoothPeriodic_weakIntegrand (hρ : IsSmoothPeriodic ρ) (hu : IsSmoothPeriodic u) :
    IsSmoothPeriodic (weakIntegrand ρ u φ) :=
  hρ.mul (φ.smooth.dt.add (IsSmoothPeriodic.sum Finset.univ fun i _ =>
    (hu.apply i).mul (φ.smooth.pd i)))

/-- If `R` is smooth and periodic, then `defectIntegrand R φ` is smooth and periodic. -/
theorem isSmoothPeriodic_defectIntegrand (hR : IsSmoothPeriodic R) :
    IsSmoothPeriodic (defectIntegrand R φ) :=
  IsSmoothPeriodic.sum Finset.univ fun i _ => (hR.apply i).mul (φ.smooth.pd i)

omit [Fintype ι] in
/-- The partial derivative of `(0 : (ι → ℝ) → ℝ)` in direction `i` vanishes. -/
theorem pd_zero (i : ι) : pd i (0 : (ι → ℝ) → ℝ) = 0 := pd_const (0 : ℝ) i

/-- If `t` lies outside `Icc φ.a φ.b`, then `weakIntegrand ρ u φ t` vanishes. -/
theorem weakIntegrand_eq_zero {t : ℝ} (ht : t ∉ Icc φ.a φ.b) : weakIntegrand ρ u φ t = 0 := by
  funext x
  simp [weakIntegrand, φ.dt_eq_zero ht, φ.support t ht, pd_zero]

/-- If `t` lies outside `Icc φ.a φ.b`, then `defectIntegrand R φ t` vanishes. -/
theorem defectIntegrand_eq_zero {t : ℝ} (ht : t ∉ Icc φ.a φ.b) : defectIntegrand R φ t = 0 := by
  funext x
  simp [defectIntegrand, φ.support t ht, pd_zero]

/-- If `ρ` is smooth and periodic and `u` is smooth and periodic, then `fun t => ∫ x,
weakIntegrand ρ u φ t x ∂ (vol ι)` is integrable. -/
theorem integrable_integral_weakIntegrand (hρ : IsSmoothPeriodic ρ) (hu : IsSmoothPeriodic u) :
    Integrable fun t => ∫ x, weakIntegrand ρ u φ t x ∂(vol ι) :=
  (isSmoothPeriodic_weakIntegrand φ hρ hu).integrable_integral_of_support
    (a := φ.a) (b := φ.b) fun _ ht => weakIntegrand_eq_zero φ ht

/-- If `R` is smooth and periodic, then `fun t => ∫ x, defectIntegrand R φ t x ∂ (vol ι)` is
integrable. -/
theorem integrable_integral_defectIntegrand (hR : IsSmoothPeriodic R) :
    Integrable fun t => ∫ x, defectIntegrand R φ t x ∂(vol ι) :=
  (isSmoothPeriodic_defectIntegrand φ hR).integrable_integral_of_support
    (a := φ.a) (b := φ.b) fun _ ht => defectIntegrand_eq_zero φ ht

end integrands

/-! ### Classical solutions are weak solutions (on `𝕋^{n+1}`) -/

namespace IsClassicalDefectSolution

variable {n : ℕ} {ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u R : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  (h : IsClassicalDefectSolution ρ u R)

include h

/-- `u(t)` is weakly divergence-free. -/
theorem isWeaklyDivFree (t : ℝ) : IsWeaklyDivFree (u t) := by
  intro ψ hψ hψp
  have := integral_mul_div (hψ.of_le (by simp)) ((h.u_smooth.contDiff_slice t).of_le (by simp))
    hψp (h.u_smooth.periodic t)
  simp only [h.divFree t, mul_zero, integral_zero] at this
  have e : ∀ x, ∑ i, u t x i * pd i ψ x = ∑ i, pd i ψ x * u t x i := fun x =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [e]
  linarith

/-- The pointwise identity behind the weak formulation, at each time `t`:
`∫_{𝕋} ρ (∂ₜφ + u · ∇φ) = ∫_{𝕋} ∂ₜ(ρ φ) - ∫_{𝕋} R · ∇φ`. -/
theorem integral_weakIntegrand_eq (φ : TestFunction (Fin (n + 1))) (t : ℝ) :
    ∫ x, weakIntegrand ρ u φ t x ∂(vol (Fin (n + 1)))
      = (∫ x, dt (fun t x => ρ t x * φ t x) t x ∂(vol (Fin (n + 1))))
        - ∫ x, defectIntegrand R φ t x ∂(vol (Fin (n + 1))) := by
  set F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y => ρ t y • u t y with hF
  have hρt := h.ρ_smooth.contDiff_slice t
  have hut := h.u_smooth.contDiff_slice t
  have hRt := h.R_smooth.contDiff_slice t
  have hφt := φ.smooth.contDiff_slice t
  have hF1 : ContDiff ℝ 1 F := (hρt.smul hut).of_le (by simp)
  have hFp : IsPeriodic F := fun m x => by
    simp only [hF, h.ρ_smooth.periodic t m x, h.u_smooth.periodic t m x]
  -- integration by parts in `x` for the two divergence terms
  have hdiv1 := integral_mul_div (hφt.of_le (by simp)) hF1 (φ.smooth.periodic t) hFp
  have hdiv2 := integral_mul_div (hφt.of_le (by simp)) (hRt.of_le (by simp))
    (φ.smooth.periodic t) (h.R_smooth.periodic t)
  -- the pointwise decomposition of the integrand
  have hpt : ∀ x, weakIntegrand ρ u φ t x
      = dt (fun t x => ρ t x * φ t x) t x
        + (φ t x * div F x + φ t x * div (R t) x)
        + ρ t x * ∑ i, u t x i * pd i (φ t) x := by
    intro x
    have e1 := h.ρ_smooth.dt_mul φ.smooth t x
    have e2 := h.eq t x
    have : dt ρ t x = - div F x - div (R t) x := by rw [hF]; linarith
    simp only [weakIntegrand]
    rw [e1, this]
    ring
  -- integrability of the pieces
  have cF : Continuous (div F) := continuous_div hF1
  have cR : Continuous (div (R t)) := continuous_div (hRt.of_le (by simp))
  have cφ : Continuous (φ t) := φ.smooth.continuous_slice t
  have cpd : ∀ i, Continuous (pd i (φ t)) := fun i => continuous_pd hφt (by simp) i
  have cρ : Continuous (ρ t) := h.ρ_smooth.continuous_slice t
  have cu : ∀ i, Continuous fun x => u t x i := fun i =>
    (continuous_apply i).comp (h.u_smooth.continuous_slice t)
  have cRi : ∀ i, Continuous fun x => R t x i := fun i =>
    (continuous_apply i).comp (h.R_smooth.continuous_slice t)
  have i1 : Integrable (fun x => dt (fun t x => ρ t x * φ t x) t x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((h.ρ_smooth.mul φ.smooth).dt.continuous_slice t)
  have i2 : Integrable (fun x => φ t x * div F x + φ t x * div (R t) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((cφ.mul cF).add (cφ.mul cR))
  have i2a : Integrable (fun x => φ t x * div F x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (cφ.mul cF)
  have i2b : Integrable (fun x => φ t x * div (R t) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (cφ.mul cR)
  have i3 : Integrable (fun x => ρ t x * ∑ i, u t x i * pd i (φ t) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (cρ.mul (continuous_finsetSum _ fun i _ => (cu i).mul (cpd i)))
  have i12 : Integrable (fun x => dt (fun t x => ρ t x * φ t x) t x
      + (φ t x * div F x + φ t x * div (R t) x)) (vol (Fin (n + 1))) := i1.add i2
  have hsum1 : (∫ x, ∑ i, pd i (φ t) x * F x i ∂(vol (Fin (n + 1))))
      = ∫ x, ρ t x * ∑ i, u t x i * pd i (φ t) x ∂(vol (Fin (n + 1))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum2 : (∫ x, ∑ i, pd i (φ t) x * R t x i ∂(vol (Fin (n + 1))))
      = ∫ x, defectIntegrand R φ t x ∂(vol (Fin (n + 1))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc ∫ x, weakIntegrand ρ u φ t x ∂(vol (Fin (n + 1)))
      = ∫ x, (dt (fun t x => ρ t x * φ t x) t x
          + (φ t x * div F x + φ t x * div (R t) x)
          + ρ t x * ∑ i, u t x i * pd i (φ t) x) ∂(vol (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ x, dt (fun t x => ρ t x * φ t x) t x ∂(vol (Fin (n + 1))))
          + ((∫ x, φ t x * div F x ∂(vol (Fin (n + 1))))
            + ∫ x, φ t x * div (R t) x ∂(vol (Fin (n + 1))))
          + ∫ x, ρ t x * ∑ i, u t x i * pd i (φ t) x ∂(vol (Fin (n + 1))) := by
        simp only [integral_add i12 i3, integral_add i1 i2, integral_add i2a i2b]
    _ = _ := by
        rw [hdiv1, hdiv2, hsum1, hsum2]
        ring

/-- **Classical solutions are weak solutions** of the continuity-defect equation. -/
theorem isWeakDefectSolution : IsWeakDefectSolution ρ u R where
  integrable φ := integrable_integral_weakIntegrand φ h.ρ_smooth h.u_smooth
  integrable_defect φ := integrable_integral_defectIntegrand φ h.R_smooth
  eq φ := by
    have hsupp : ∀ t, t ∉ Icc φ.a φ.b → (fun x => ρ t x * φ t x) = 0 := fun t ht => by
      funext x; simp [φ.support t ht]
    have h0 := (h.ρ_smooth.mul φ.smooth).integral_integral_dt_eq_zero φ.a_le_b hsupp
    have i1 : Integrable fun t => ∫ x, dt (fun t x => ρ t x * φ t x) t x ∂(vol (Fin (n + 1))) :=
      (h.ρ_smooth.mul φ.smooth).dt.integrable_integral_of_support (a := φ.a) (b := φ.b)
        fun t ht => funext fun x => IsSmoothPeriodic.dt_eq_zero_of_notMem_Icc hsupp ht x
    have i2 := integrable_integral_defectIntegrand φ h.R_smooth
    simp_rw [h.integral_weakIntegrand_eq φ]
    rw [integral_sub i1 i2, h0, zero_sub]
  divFree t _ := h.isWeaklyDivFree t

end IsClassicalDefectSolution

end ConvexIntegration
