import PDE.Methods.Galerkin.Parabolic.WeakFormulation
import PDE.Background.FunctionalAnalysis.WeakLimits

/-!
# Weak time derivatives of Hilbert-space-valued `L²(0,T;H)` functions — `H¹(0,T;H)`

For a real Hilbert space `H` and `f, f' ∈ L²(0,T;H)` (the Bochner space
`Lp H 2 (volume.restrict (Icc 0 T))`), `f'` is the **weak time derivative** of `f` when

  `∫₀ᵀ φ'(t) ⟪f(t), v⟫ dt = − ∫₀ᵀ φ(t) ⟪f'(t), v⟫ dt`

for every `v ∈ H` and every admissible time test function `φ ∈ C¹_c((0,T))` (`IsTimeTestFn`).
This is Evans §5.9.2 (weak derivatives of Banach-space-valued functions) tested against the
vectors of `H`; the pair `(f, f')` is an element of `H¹(0,T;H)` with
`‖f‖²_{H¹(0,T;H)} = ‖f‖²_{L²(0,T;H)} + ‖f'‖²_{L²(0,T;H)}`.

The case `H = L²(U)` is the regularity hypothesis `f ∈ H¹(0,T;L²(U))` of the improved parabolic
regularity theorem (Evans §7.1.3, Theorem 5(ii)). The Gelfand-triple variant
(`u ∈ L²(0,T;H¹₀)`, `u' ∈ L²(0,T;H⁻¹)`) is `IsWeakTimeDeriv` (`WeakFormulation`).

## Main declarations

* `HilbertBochner.IsWeakTimeDerivHilbert T f f'` — the weak time derivative relation;
* `HilbertBochner.integrable_inner_const`, `HilbertBochner.integrableOn_mul_inner_const` —
  integrability of the scalar coefficients `t ↦ ⟪f(t), v⟫` (and their products with continuous
  functions) on `[0,T]`;
* `HilbertBochner.IsWeakTimeDerivHilbert.ae_inner_eq` — two weak derivatives agree a.e. against
  every fixed `v` (fundamental lemma of the calculus of variations);
* `HilbertBochner.IsWeakTimeDerivHilbert.unique` — uniqueness of the weak time derivative in
  `L²(0,T;H)` for separable `H`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace HilbertBochner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

/-- **Weak time derivative in `L²(0,T;H)`.** `f' ∈ L²(0,T;H)` is the weak time derivative of
`f ∈ L²(0,T;H)` when `∫₀ᵀ φ'(t) ⟪f(t), v⟫ dt = −∫₀ᵀ φ(t) ⟪f'(t), v⟫ dt` for every `v ∈ H` and
every `φ ∈ C¹_c((0,T))`; i.e. `f ∈ H¹(0,T;H)` with derivative `f'`. -/
def IsWeakTimeDerivHilbert (T : ℝ) (f f' : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) : Prop :=
  ∀ (v : H) (φ : ℝ → ℝ), IsTimeTestFn T φ →
    ∫ t in Icc (0:ℝ) T, deriv φ t * ⟪f t, v⟫_ℝ = - ∫ t in Icc (0:ℝ) T, φ t * ⟪f' t, v⟫_ℝ

/-- The scalar coefficient `t ↦ ⟪f(t), v⟫` of `f ∈ L²(0,T;H)` is integrable on `[0,T]`
(`L² ⊂ L¹` on the finite interval, Cauchy–Schwarz). -/
lemma integrable_inner_const (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) (v : H) :
    Integrable (fun t => ⟪f t, v⟫_ℝ) (volume.restrict (Icc (0:ℝ) T)) :=
  ((Lp.memLp f).integrable one_le_two).inner_const v

/-- Multiplying the coefficient `t ↦ ⟪f(t), v⟫` by a continuous function keeps it integrable on
the compact interval `[0,T]`. -/
lemma integrableOn_mul_inner_const (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) (v : H)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun t => φ t * ⟪f t, v⟫_ℝ) (Icc (0:ℝ) T) :=
  IntegrableOn.continuousOn_mul hφ.continuousOn (integrable_inner_const f v) isCompact_Icc

/-- Two weak time derivatives of the same `f` have a.e. equal coefficients against every fixed
`v ∈ H` (fundamental lemma of the calculus of variations on `[0,T]`). -/
lemma IsWeakTimeDerivHilbert.ae_inner_eq {f f₁ f₂ : Lp H 2 (volume.restrict (Icc (0:ℝ) T))}
    (h₁ : IsWeakTimeDerivHilbert T f f₁) (h₂ : IsWeakTimeDerivHilbert T f f₂) (v : H) :
    ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ⟪f₁ t, v⟫_ℝ = ⟪f₂ t, v⟫_ℝ := by
  have hzero : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ⟪f₁ t, v⟫_ℝ - ⟪f₂ t, v⟫_ℝ = 0 := by
    refine fundamental_lemma_cov (fun t => ⟪f₁ t, v⟫_ℝ - ⟪f₂ t, v⟫_ℝ)
      ((integrable_inner_const f₁ v).sub (integrable_inner_const f₂ v)) ?_
    intro φ hφ1 hφ2 hφ3
    have e₁ := h₁ v φ ⟨hφ1, hφ2, hφ3⟩
    have e₂ := h₂ v φ ⟨hφ1, hφ2, hφ3⟩
    have hint₁ := integrableOn_mul_inner_const f₁ v hφ1.continuous
    have hint₂ := integrableOn_mul_inner_const f₂ v hφ1.continuous
    simp_rw [mul_sub]
    rw [integral_sub hint₁ hint₂]
    linarith
  filter_upwards [hzero] with t ht
  exact sub_eq_zero.mp ht

/-- **Uniqueness of the weak time derivative in `L²(0,T;H)`** for separable `H`: the exceptional
null set is made independent of the test vector through a countable dense subset. -/
theorem IsWeakTimeDerivHilbert.unique [TopologicalSpace.SeparableSpace H]
    {f f₁ f₂ : Lp H 2 (volume.restrict (Icc (0:ℝ) T))}
    (h₁ : IsWeakTimeDerivHilbert T f f₁) (h₂ : IsWeakTimeDerivHilbert T f f₂) : f₁ = f₂ := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
  haveI : Countable s := hs_count.to_subtype
  have hall : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ∀ v : s, ⟪f₁ t, v⟫_ℝ = ⟪f₂ t, v⟫_ℝ :=
    ae_all_iff.mpr fun v => h₁.ae_inner_eq h₂ v
  have hae : (f₁ : ℝ → H) =ᵐ[volume.restrict (Icc (0:ℝ) T)] f₂ := by
    filter_upwards [hall] with t ht
    -- `⟪f₁ t − f₂ t, v⟫ = 0` on a dense set, hence for all `v`, hence `f₁ t = f₂ t`
    have hdiff : ∀ v : H, ⟪f₁ t - f₂ t, v⟫_ℝ = 0 := by
      have hcont : Continuous fun v : H => ⟪f₁ t - f₂ t, v⟫_ℝ := continuous_const.inner continuous_id
      have hzero : s ⊆ {v : H | ⟪f₁ t - f₂ t, v⟫_ℝ = 0} := fun v hv => by
        show ⟪f₁ t - f₂ t, v⟫_ℝ = 0
        rw [inner_sub_left, ht ⟨v, hv⟩, sub_self]
      have hsub : closure s ⊆ {v : H | ⟪f₁ t - f₂ t, v⟫_ℝ = 0} :=
        closure_minimal hzero (isClosed_eq hcont continuous_const)
      intro v
      exact hsub (by rw [hs_dense.closure_eq]; trivial)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff (f₁ t - f₂ t)))
  exact Lp.ext hae

end HilbertBochner
