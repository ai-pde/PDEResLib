import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.LaxMilgramVariants
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Zero

/-!
# Lax–Milgram for `−Δu + α(x) u = F` with a nonnegative potential

The Dirichlet problem `−Δu + α u = F in Ω`, `u = 0 on ∂Ω` on a bounded open `Ω ⊆ ℝᵈ`
(`d ≥ 1`), in weak form on `H¹₀(Ω) = H1Zero volume Ω ℝ`:

  `∫_Ω ∇u·∇v + ∫_Ω α u v = ⟨F, v⟩   for all v ∈ H¹₀(Ω)`.

* `Elliptic.laplacePotentialCoeffs α hα` — the coefficients of `−Δ + α` (`aᵢⱼ = δᵢⱼ`, `b ≡ 0`,
  `c = α`) as `ParabolicCoeffs`, with `parabilinform_laplacePotentialCoeffs`
  (`B(u,v) = ∫ Σᵢ ∂ᵢu ∂ᵢv + ∫ α u v`), boundedness and ellipticity (`θ = 1`).
* `Elliptic.existsUnique_laplacePotential` — for `α` measurable, bounded and `≥ 0`, every
  `F ∈ H⁻¹(Ω)` has a unique weak solution (coercivity from `α ≥ 0` and Poincaré's inequality,
  `HkZero.exists_norm_toLp_sq_le_of_isBounded`).
* `Elliptic.existsUnique_laplacePotential_of_continuousOn` — the same for `α` continuous and
  `≥ 0` on `closure Ω` only (the source's hypothesis `α ∈ C(Ω̄)`, `α ≥ 0`): `α` is extended by `0`
  outside `closure Ω` (`Set.indicator`), which does not change the integrals over `Ω`.
* `Elliptic.existsUnique_laplace` — the case `α = 0` (the Dirichlet Poisson problem).
* `Elliptic.inner_Lp_toLp_eq_integral` — `(f, v)_{L²} = ∫_Ω f v` for `f ∈ L²`, `v ∈ H¹₀`.
-/

open MeasureTheory Filter TopologicalSpace ParabolicCoeffs PDEResLib

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### The `L²` pairing with data -/

/-- `(f, v)_{L²} = ∫_Ω f v` for `f ∈ L²(Ω)` and `v ∈ H¹₀(Ω)`. -/
theorem inner_Lp_toLp_eq_integral
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : H1Zero volume Ω ℝ) :
    inner ℝ f v.val.toLp = ∫ x in Ω, f x * v.val x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.inner_apply]

/-! ### The coefficients of `−Δ + α` -/

/-- Coefficients of `−Δu + α u`: `aᵢⱼ = δᵢⱼ`, no drift, potential `α`. -/
noncomputable def laplacePotentialCoeffs (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα : Measurable α) :
    ParabolicCoeffs d :=
  driftFreeCoeffs (fun i j _ ↦ if i = j then 1 else 0) (fun _ _ ↦ measurable_const) α hα

/-- If `α` is measurable, then `laplacePotentialCoeffs α hα` has vanishing drift. -/
theorem laplacePotentialCoeffs_isDriftFree (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (hα : Measurable α) : IsDriftFree (laplacePotentialCoeffs α hα) := fun _ _ ↦ rfl

/-- A bounded measurable potential gives bounded coefficients for the Laplacian with potential. -/
theorem laplacePotentialCoeffs_isBounded (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα : Measurable α)
    {M : ℝ} (hM : ∀ x, |α x| ≤ M) : (laplacePotentialCoeffs α hα).IsBounded (max 1 M) := by
  refine driftFreeCoeffs_isBounded _ _ α hα (fun i j x ↦ ?_) hM
  show |if i = j then (1 : ℝ) else 0| ≤ 1
  split_ifs
  · rw [abs_one]
  · rw [abs_zero]; exact zero_le_one

/-- Adding a zeroth-order potential to the Laplacian preserves uniform parabolicity. -/
theorem laplacePotentialCoeffs_isUniformlyParabolic (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (hα : Measurable α) : (laplacePotentialCoeffs α hα).IsUniformlyParabolic Ω 1 := by
  refine ⟨one_pos, Eventually.of_forall fun x ξ ↦ ?_⟩
  change 1 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j
  rw [sum_delta_mul, one_mul]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ sq (ξ i))

/-- The form of `−Δ + α`: `B(u,v) = ∫ Σᵢ ∂ᵢu ∂ᵢv + ∫ α u v`. -/
theorem parabilinform_laplacePotentialCoeffs (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (hα : Measurable α) {M : ℝ} (hM : ∀ x, |α x| ≤ M) (u v : H1Zero volume Ω ℝ) :
    parabilinform (laplacePotentialCoeffs α hα) u v
      = (∫ x in Ω, (∑ i, u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x))
        + ∫ x in Ω, α x * u.val x * v.val x := by
  have hI1 : Integrable (fun x ↦ ∑ i, u.val.partialDerivLp i le_rfl x *
      v.val.partialDerivLp i le_rfl x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ by
      have h := (Lp.memLp (u.val.partialDerivLp i le_rfl)).integrable_mul
        (Lp.memLp (v.val.partialDerivLp i le_rfl))
      exact h.congr (ae_of_all _ fun x ↦ Pi.mul_apply _ _ x))
  have hI2 : Integrable (fun x ↦ α x * u.val x * v.val x) (volume.restrict Ω) :=
    coeff_integrable α hα.aestronglyMeasurable hM _ _ (Lp.memLp u.val.toLp) (Lp.memLp v.val.toLp)
  rw [laplacePotentialCoeffs, parabilinform_driftFreeCoeffs, ← integral_add hI1 hI2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * u.val.partialDerivLp i le_rfl x *
        v.val.partialDerivLp j le_rfl x)
      + α x * u.val x * v.val x = _
  rw [sum_delta_mul]

variable [NeZero d]

/-- **Coercivity of `−Δ + α` for `α ≥ 0`** on a bounded domain (Poincaré). -/
theorem bilinCLM_laplacePotential_isCoercive
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα : Measurable α) {M : ℝ} (hM : ∀ x, |α x| ≤ M)
    (hα_nn : ∀ x, 0 ≤ α x) :
    IsCoercive (bilinCLM (Ω := Ω) (laplacePotentialCoeffs α hα)
      (laplacePotentialCoeffs_isBounded α hα hM)) := by
  obtain ⟨Cp, hCp, hPoincare⟩ := HkZero.exists_norm_toLp_sq_le_of_isBounded (μ := volume)
    (F := ℝ) hb
  refine bilinCLM_isCoercive_of_potential_ge _ _ (laplacePotentialCoeffs_isDriftFree α hα)
    (laplacePotentialCoeffs_isUniformlyParabolic α hα) hCp.le hPoincare (lam := 0) le_rfl
    (by rw [zero_mul]; exact one_pos) (Eventually.of_forall fun x ↦ ?_)
  change -(0 : ℝ) ≤ α x
  rw [neg_zero]; exact hα_nn x

/-- **Existence and uniqueness for `−Δu + α u = F`, `u = 0` on `∂Ω`** (`α` measurable, bounded,
`≥ 0`, `Ω` bounded, `F ∈ H⁻¹(Ω)`), in the weak form
`∫ Σᵢ ∂ᵢu ∂ᵢv + ∫ α u v = ⟨F, v⟩` for all `v ∈ H¹₀(Ω)`. -/
theorem existsUnique_laplacePotential
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (hα : Measurable α) {M : ℝ} (hM : ∀ x, |α x| ≤ M)
    (hα_nn : ∀ x, 0 ≤ α x) (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, ∀ v : H1Zero volume Ω ℝ,
      (∫ x in Ω, (∑ i, u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x))
        + (∫ x in Ω, α x * u.val x * v.val x) = F v := by
  have h := existsUnique_weakSolutionDual_of_isCoercive (laplacePotentialCoeffs α hα)
    (laplacePotentialCoeffs_isBounded α hα hM)
    (bilinCLM_laplacePotential_isCoercive hb α hα hM hα_nn) F
  refine (existsUnique_congr fun u ↦ forall_congr' fun v ↦ ?_).mp h
  rw [parabilinform_laplacePotentialCoeffs α hα hM]

omit [NeZero d] in
/-- A function continuous on the closed set `closure Ω`, extended by `0`, is measurable. -/
theorem measurable_indicator_closure {α : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : ContinuousOn α (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Measurable ((closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator α) := by
  classical
  have h := ContinuousOn.measurable_piecewise (g := (0 : EuclideanSpace ℝ (Fin d) → ℝ)) hα
    continuousOn_const isClosed_closure.measurableSet
  rwa [Set.piecewise_eq_indicator] at h

omit [NeZero d] in
/-- A function continuous on `closure Ω`, `Ω` bounded, extended by `0`, is bounded. -/
theorem exists_bound_indicator_closure
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : ContinuousOn α (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ M, ∀ x, |(closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator α x| ≤ M := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hα
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  · rw [Set.indicator_of_mem hx]
    exact le_trans (hC x hx) (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact le_max_right _ _

omit [NeZero d] in
/-- Integrals over `Ω` do not see the extension by zero outside `closure Ω`. -/
theorem integral_indicator_closure_mul (α f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Ω, (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator α x * f x
      = ∫ x in Ω, α x * f x := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), x ∈ Ω :=
    ae_restrict_mem Ω.isOpen.measurableSet
  filter_upwards [hae] with x hx
  rw [Set.indicator_of_mem (subset_closure hx)]

/-- **Existence and uniqueness for `−Δu + α u = F`** with `α` continuous and `≥ 0` on
`closure Ω` (`Ω` bounded), `F ∈ H⁻¹(Ω)`. -/
theorem existsUnique_laplacePotential_of_continuousOn
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα_cont : ContinuousOn α (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hα_nn : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ α x)
    (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, ∀ v : H1Zero volume Ω ℝ,
      (∫ x in Ω, (∑ i, u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x))
        + (∫ x in Ω, α x * u.val x * v.val x) = F v := by
  obtain ⟨M, hM⟩ := exists_bound_indicator_closure hb hα_cont
  have h := existsUnique_laplacePotential hb
    ((closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator α)
    (measurable_indicator_closure hα_cont) hM
    (fun x ↦ Set.indicator_nonneg (fun y hy ↦ hα_nn y hy) x) F
  refine (existsUnique_congr fun u ↦ forall_congr' fun v ↦ ?_).mp h
  have h1 : ∀ x, (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator α x * u.val x * v.val x
      = (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator α x * (u.val x * v.val x) :=
    fun x ↦ mul_assoc _ _ _
  have h2 : ∀ x, α x * u.val x * v.val x = α x * (u.val x * v.val x) := fun x ↦ mul_assoc _ _ _
  simp_rw [h1, h2]
  rw [integral_indicator_closure_mul]

/-- **The Dirichlet Poisson problem** `−Δu = F`, `u = 0` on `∂Ω` (`Ω` bounded, `F ∈ H⁻¹(Ω)`):
a unique `u ∈ H¹₀(Ω)` with `∫ Σᵢ ∂ᵢu ∂ᵢv = ⟨F, v⟩` for all `v ∈ H¹₀(Ω)`. -/
theorem existsUnique_laplace (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, ∀ v : H1Zero volume Ω ℝ,
      (∫ x in Ω, (∑ i, u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x)) =
      F v := by
  have h := existsUnique_laplacePotential hb (fun _ ↦ (0 : ℝ)) measurable_const (M := 0)
    (fun x ↦ by rw [abs_zero]) (fun x ↦ le_rfl) F
  refine (existsUnique_congr fun u ↦ forall_congr' fun v ↦ ?_).mp h
  simp only [zero_mul, integral_zero, add_zero]

omit [NeZero d] in
/-- The gradient form vanishes against the zero test function. -/
theorem integral_sum_partialDerivLp_mul_zero (u : H1Zero volume Ω ℝ) :
    ∫ x in Ω, (∑ i, u.val.partialDerivLp i le_rfl x *
      (0 : H1Zero volume Ω ℝ).val.partialDerivLp i le_rfl x) = 0 := by
  have hM : ∀ x : EuclideanSpace ℝ (Fin d), |(fun _ ↦ (0 : ℝ)) x| ≤ 0 := fun x ↦ by
    rw [abs_zero]
  have h := parabilinform_laplacePotentialCoeffs (Ω := Ω) (fun _ ↦ (0 : ℝ)) measurable_const hM
    u 0
  simp only [zero_mul, integral_zero, add_zero] at h
  rw [← h]
  have h0 : (0 : H1Zero volume Ω ℝ) = (0 : ℝ) • (0 : H1Zero volume Ω ℝ) := (zero_smul ℝ _).symm
  rw [h0, parabilinform_smul_right, zero_mul]

omit [NeZero d] in
/-- Any integrand against the zero test function integrates to zero. -/
theorem integral_mul_coeFn_zero (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Ω, g x * (0 : H1Zero volume Ω ℝ).val x = 0 := by
  calc ∫ x in Ω, g x * (0 : H1Zero volume Ω ℝ).val x
      = ∫ _x : EuclideanSpace ℝ (Fin d) in Ω, (0 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        change g x * (0 : Lp ℝ 2 _) x = 0
        rw [hx, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

end Elliptic
