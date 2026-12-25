import PDE.Equations.Elliptic.DivergenceForm.LaxMilgramVariants
import PDE.FunctionSpaces.SobolevSpace.PoincareInequalityL2

/-!
# Lax–Milgram for `−Δu + α(x) u = F` with a nonnegative potential

The Dirichlet problem `−Δu + α u = F in U`, `u = 0 on ∂U` on a bounded open `U ⊆ ℝᵈ`, in weak
form on `H¹₀(U)`:

  `∫_U ∇u·∇v + ∫_U α u v = ⟨F, v⟩   for all v ∈ H¹₀(U)`.

* `Elliptic.laplacePotentialCoeffs α hα` — the coefficients of `−Δ + α` (`aᵢⱼ = δᵢⱼ`, `b ≡ 0`,
  `c = α`) as `ParabolicCoeffs`, with `parabilinform_laplacePotentialCoeffs`
  (`B(u,v) = ∫ Σᵢ ∂ᵢu ∂ᵢv + ∫ α u v`), boundedness and ellipticity (`θ = 1`).
* `Elliptic.existsUnique_laplacePotential` — for `α` measurable, bounded and `≥ 0`, every
  `F ∈ H⁻¹(U)` has a unique weak solution (coercivity from `α ≥ 0` and Poincaré's inequality,
  `Sobolev.exists_poincare_const_sq`).
* `Elliptic.existsUnique_laplacePotential_of_continuousOn` — the same for `α` continuous and
  `≥ 0` on `closure U` only (the source's hypothesis `α ∈ C(Ū)`, `α ≥ 0`): `α` is extended by `0`
  outside `closure U` (`Set.indicator`), which does not change the integrals over `U`.
* `Elliptic.existsUnique_laplace` — the case `α = 0` (the Dirichlet Poisson problem).
* `Elliptic.inner_Lp_toLp_eq_integral` — `(f, v)_{L²} = ∫_U f v` for `f ∈ L²`, `v ∈ H¹₀`.
-/

open MeasureTheory Filter ParabolicCoeffs

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### The `L²` pairing with data -/

/-- `(f, v)_{L²} = ∫_U f v` for `f ∈ L²(U)` and `v ∈ H¹₀(U)`. -/
theorem inner_Lp_toLp_eq_integral (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    inner ℝ f (WkpU.toLp v.val)
      = ∫ x, (f : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(WkpU.memLp v.val).coeFn_toLp] with x hvx
  have hvx' : (WkpU.toLp v.val : (Fin d → ℝ) → ℝ) x = (v : (Fin d → ℝ) → ℝ) x := hvx
  rw [Real.inner_apply, hvx']

/-- `WkpU.toLp` of the zero element is zero. -/
theorem toLp_zero_H1U0 : WkpU.toLp (0 : H1U0 d U hU).val = 0 := by
  have h : (0 : H1U0 d U hU).val = (0 : ℝ) • (0 : H1U0 d U hU).val := (zero_smul ℝ _).symm
  rw [h, WkpU.toLp_smul, zero_smul]

/-! ### The coefficients of `−Δ + α` -/

/-- Coefficients of `−Δu + α u`: `aᵢⱼ = δᵢⱼ`, no drift, potential `α`. -/
noncomputable def laplacePotentialCoeffs (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) :
    ParabolicCoeffs d :=
  driftFreeCoeffs (fun i j _ => if i = j then 1 else 0) (fun _ _ => measurable_const) α hα

theorem laplacePotentialCoeffs_isDriftFree (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) :
    IsDriftFree (laplacePotentialCoeffs α hα) := fun _ _ => rfl

theorem laplacePotentialCoeffs_isBounded (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) {M : ℝ}
    (hM : ∀ x, |α x| ≤ M) : (laplacePotentialCoeffs α hα).IsBounded (max 1 M) := by
  refine driftFreeCoeffs_isBounded _ _ α hα (fun i j x => ?_) hM
  show |if i = j then (1 : ℝ) else 0| ≤ 1
  split_ifs
  · rw [abs_one]
  · rw [abs_zero]; exact zero_le_one

theorem laplacePotentialCoeffs_isUniformlyParabolic (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) :
    (laplacePotentialCoeffs α hα).IsUniformlyParabolic U 1 := by
  refine ⟨one_pos, Eventually.of_forall fun x ξ => ?_⟩
  show 1 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j
  rw [sum_delta_mul, one_mul]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => sq (ξ i))

/-- The form of `−Δ + α`: `B(u,v) = ∫ Σᵢ ∂ᵢu ∂ᵢv + ∫ α u v`. -/
theorem parabilinform_laplacePotentialCoeffs (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) {M : ℝ}
    (hM : ∀ x, |α x| ≤ M) (u v : H1U0 d U hU) :
    parabilinform (laplacePotentialCoeffs α hα) u v
      = (∫ x, (∑ i, partialU i u x * partialU i v x) ∂(μU d U))
        + ∫ x, α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have hpv : ∀ i, MemLp (partialU i v) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp v.val 1 (le_refl 1) (fun _ => i)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  have hvf : MemLp (fun x => (v : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp v.val
  have hI1 : Integrable (fun x => ∑ i, partialU i u x * partialU i v x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => (hpu i).integrable_mul (hpv i))
  have hI2 : Integrable
      (fun x => α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable α hα hM _ _ huf hvf
  rw [laplacePotentialCoeffs, parabilinform_driftFreeCoeffs, ← integral_add hI1 hI2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * partialU i u x * partialU j v x)
      + α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x = _
  rw [sum_delta_mul]

/-- **Coercivity of `−Δ + α` for `α ≥ 0`** on a bounded domain (Poincaré). -/
theorem bilinCLM_laplacePotential_isCoercive (hb : Bornology.IsBounded U)
    (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) {M : ℝ} (hM : ∀ x, |α x| ≤ M)
    (hα_nn : ∀ x, 0 ≤ α x) :
    IsCoercive (bilinCLM (hU := hU) (laplacePotentialCoeffs α hα)
      (laplacePotentialCoeffs_isBounded α hα hM)) := by
  obtain ⟨Cp, hCp, hPoincare⟩ := Sobolev.exists_poincare_const_sq (hU := hU) hb
  refine bilinCLM_isCoercive_of_potential_ge _ _ (laplacePotentialCoeffs_isDriftFree α hα)
    (laplacePotentialCoeffs_isUniformlyParabolic α hα) hCp hPoincare (lam := 0) le_rfl
    (by rw [zero_mul]; exact one_pos) (Eventually.of_forall fun x => ?_)
  show -(0 : ℝ) ≤ α x
  rw [neg_zero]; exact hα_nn x

/-- **Existence and uniqueness for `−Δu + α u = F`, `u = 0` on `∂U`** (`α` measurable, bounded,
`≥ 0`, `U` bounded, `F ∈ H⁻¹(U)`), in the weak form
`∫ Σᵢ ∂ᵢu ∂ᵢv + ∫ α u v = ⟨F, v⟩` for all `v ∈ H¹₀(U)`. -/
theorem existsUnique_laplacePotential (hb : Bornology.IsBounded U)
    (α : (Fin d → ℝ) → ℝ) (hα : Measurable α) {M : ℝ} (hM : ∀ x, |α x| ≤ M)
    (hα_nn : ∀ x, 0 ≤ α x) (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, ∀ v : H1U0 d U hU,
      (∫ x, (∑ i, partialU i u x * partialU i v x) ∂(μU d U))
        + (∫ x, α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)) = F v := by
  have h := existsUnique_weakSolutionDual_of_isCoercive (laplacePotentialCoeffs α hα)
    (laplacePotentialCoeffs_isBounded α hα hM)
    (bilinCLM_laplacePotential_isCoercive hb α hα hM hα_nn) F
  refine (existsUnique_congr fun u => forall_congr' fun v => ?_).mp h
  rw [parabilinform_laplacePotentialCoeffs α hα hM]

/-! ### Potentials given on `closure U` only -/

/-- A function continuous on the closed set `closure U`, extended by `0`, is measurable. -/
theorem measurable_indicator_closure {α : (Fin d → ℝ) → ℝ}
    (hα : ContinuousOn α (closure U)) : Measurable ((closure U).indicator α) := by
  classical
  have h := ContinuousOn.measurable_piecewise (g := (0 : (Fin d → ℝ) → ℝ)) hα continuousOn_const
    isClosed_closure.measurableSet
  rwa [Set.piecewise_eq_indicator] at h

/-- A function continuous on `closure U`, `U` bounded, extended by `0`, is bounded. -/
theorem exists_bound_indicator_closure (hb : Bornology.IsBounded U) {α : (Fin d → ℝ) → ℝ}
    (hα : ContinuousOn α (closure U)) : ∃ M, ∀ x, |(closure U).indicator α x| ≤ M := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hα
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ closure U
  · rw [Set.indicator_of_mem hx]
    exact le_trans (hC x hx) (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact le_max_right _ _

/-- Integrals over `U` do not see the extension by zero outside `closure U`. -/
theorem integral_indicator_closure_mul (hU : IsOpen U) (α f : (Fin d → ℝ) → ℝ) :
    ∫ x, (closure U).indicator α x * f x ∂(μU d U) = ∫ x, α x * f x ∂(μU d U) := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂(μU d U), x ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hae] with x hx
  rw [Set.indicator_of_mem (subset_closure hx)]

/-- **Existence and uniqueness for `−Δu + α u = F`** with `α` continuous and `≥ 0` on `closure U`
(`U` bounded), `F ∈ H⁻¹(U)`. -/
theorem existsUnique_laplacePotential_of_continuousOn (hb : Bornology.IsBounded U)
    {α : (Fin d → ℝ) → ℝ} (hα_cont : ContinuousOn α (closure U))
    (hα_nn : ∀ x ∈ closure U, 0 ≤ α x) (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, ∀ v : H1U0 d U hU,
      (∫ x, (∑ i, partialU i u x * partialU i v x) ∂(μU d U))
        + (∫ x, α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)) = F v := by
  obtain ⟨M, hM⟩ := exists_bound_indicator_closure hb hα_cont
  have h := existsUnique_laplacePotential hb ((closure U).indicator α)
    (measurable_indicator_closure hα_cont) hM
    (fun x => Set.indicator_nonneg (fun y hy => hα_nn y hy) x) F
  refine (existsUnique_congr fun u => forall_congr' fun v => ?_).mp h
  have h1 : ∀ x, (closure U).indicator α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x
      = (closure U).indicator α x * ((u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) :=
    fun x => mul_assoc _ _ _
  have h2 : ∀ x, α x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x
      = α x * ((u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) :=
    fun x => mul_assoc _ _ _
  simp_rw [h1, h2]
  rw [integral_indicator_closure_mul hU]

/-- **The Dirichlet Poisson problem** `−Δu = F`, `u = 0` on `∂U` (`U` bounded, `F ∈ H⁻¹(U)`):
a unique `u ∈ H¹₀(U)` with `∫ Σᵢ ∂ᵢu ∂ᵢv = ⟨F, v⟩` for all `v ∈ H¹₀(U)`. -/
theorem existsUnique_laplace (hb : Bornology.IsBounded U) (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, ∀ v : H1U0 d U hU,
      (∫ x, (∑ i, partialU i u x * partialU i v x) ∂(μU d U)) = F v := by
  have h := existsUnique_laplacePotential hb (fun _ => (0 : ℝ)) measurable_const (M := 0)
    (fun x => by rw [abs_zero]) (fun x => le_rfl) F
  refine (existsUnique_congr fun u => forall_congr' fun v => ?_).mp h
  simp only [zero_mul, integral_zero, add_zero]

/-- The gradient form vanishes against the zero test function. -/
theorem integral_sum_partialU_mul_zero (u : H1U0 d U hU) :
    ∫ x, (∑ i, partialU i u x * partialU i (0 : H1U0 d U hU) x) ∂(μU d U) = 0 := by
  have hM : ∀ x : Fin d → ℝ, |(fun _ => (0 : ℝ)) x| ≤ 0 := fun x => by rw [abs_zero]
  have h := parabilinform_laplacePotentialCoeffs (hU := hU) (fun _ => (0 : ℝ)) measurable_const hM
    u 0
  simp only [zero_mul, integral_zero, add_zero] at h
  rw [← h]
  have h0 : (0 : H1U0 d U hU) = (0 : ℝ) • (0 : H1U0 d U hU) := (zero_smul ℝ _).symm
  rw [h0, parabilinform_smul_right, zero_mul]

/-- The zero element of `H¹₀(U)` is a.e. zero as a function. -/
theorem coeFn_zero_H1U0 :
    ((0 : H1U0 d U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => (0 : ℝ) :=
  AEEqFun.coeFn_zero

/-- Any integrand against the zero test function integrates to zero. -/
theorem integral_mul_coeFn_zero (g : (Fin d → ℝ) → ℝ) :
    ∫ x, g x * ((0 : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x ∂(μU d U) = 0 := by
  calc ∫ x, g x * ((0 : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = ∫ _x, (0 : ℝ) ∂(μU d U) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_zero_H1U0 (hU := hU)] with x hx
        rw [hx, mul_zero]
    _ = 0 := integral_zero _ _

end Elliptic
