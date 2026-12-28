import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.DriftCoercivity
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.LaplacePotentialLaxMilgram
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.PoissonWeakSolution
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.DivergenceFormWeakSolution

/-!
# Poincaré-based energy estimates, small drift, and the Dirichlet principle on `H¹₀(Ω)`

Complements to `WeakSolutions.lean` / `LaxMilgramVariants.lean` for the divergence-form Dirichlet
problem `Lu = f in Ω`, `u = 0 on ∂Ω` on an open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` (bounded
where the Poincaré inequality is derived), on `H¹₀(Ω) = H1Zero volume Ω ℝ`:

* `Elliptic.norm_le_div_of_isCoercive` — the abstract **a priori bound** of Lax–Milgram: if
  `β‖v‖² ≤ B(v,v)` and `B(u,·) = F`, then `‖u‖ ≤ ‖F‖/β`.
* `Elliptic.IsWeakSolution.sum_integral_mul_self_le_of_norm_toLp_sq_le` — the **energy estimate with
  the Poincaré constant**: for a second-order-only, uniformly elliptic (`θ`) operator and a weak
  solution `u` of `Lu = f`, `∫_Ω |Du|² ≤ (C_P/θ²) ∫_Ω f²` (testing with `v = u`, Cauchy–Schwarz and
  Poincaré); the constant depends only on `θ` and on the domain.
* `Elliptic.bilinCLM_isCoercive_of_small_drift` — **coercivity with a small drift**: if the
  potential is `≥ 0`, `Σᵢ bᵢ(x)² ≤ Mb²` a.e. and `Mb² C_P < θ²`, the form is coercive on `H¹₀(Ω)`
  (Young's inequality on the drift term and Poincaré), hence
  `existsUnique_weakSolution_of_small_drift`.
* `Elliptic.isMinimizer_iff_forall_eq` — the **abstract Dirichlet principle**: for a symmetric,
  positive semidefinite bounded bilinear form `B` and `F ∈ V*`, `u` minimises
  `I(v) = ½ B(v,v) − F(v)` iff `B(u, v) = F(v)` for all `v`; specialised to the Poisson–Dirichlet
  problem in `isWeakSolutionPoisson_iff_isMinimizer`.
* `Elliptic.divDataCLM f G` — the data functional `v ↦ ∫ f v + ∫ G·Dv` of the right-hand side
  `f − ∇·G` (`f, gᵢ ∈ L²(Ω)`), with `‖divDataCLM f G‖ ≤ ‖f‖ + Σᵢ ‖gᵢ‖`; weak solutions of
  `−Δu = f − ∇·G` (`IsWeakSolutionDiv`), their existence and uniqueness
  (`existsUnique_weakSolutionDiv`) and the `H¹` bound `‖u‖_{H¹} ≤ (1 + C_P)(‖f‖ + Σᵢ‖gᵢ‖)`
  (`IsWeakSolutionDiv.norm_le`).
* `Elliptic.EllipticCoeffs.withDrift A b hb` — the coefficients of
  `−Σᵢⱼ ∂ⱼ(aᵢⱼ ∂ᵢu) + Σⱼ bⱼ ∂ⱼu` for a symmetric two-sided-elliptic matrix `A`
  (`λ|ξ|² ≤ Aξ·ξ ≤ Λ|ξ|²`) packaged as `ParabolicCoeffs`, with boundedness (`|aᵢⱼ| ≤ Λ`),
  ellipticity and the formula of its bilinear form; `EllipticCoeffs.toParabolicCoeffs` is the
  drift-free case.
* `Elliptic.dirichletEnergy_eq_sum_integral` — `∫_Ω |Du|² = Σᵢ ∫_Ω (∂ᵢu)²` on `H¹₀(Ω)`.
-/

open MeasureTheory Filter TopologicalSpace ParabolicCoeffs PDEResLib
open scoped InnerProductSpace

namespace Elliptic

/-! ### Abstract Lax–Milgram bounds -/

/-- **A priori bound.** If `β ‖v‖² ≤ B(v,v)` for all `v` (`β > 0`) and `B(u, v) = F(v)` for all
`v`, then `‖u‖ ≤ ‖F‖ / β`. -/
theorem norm_le_div_of_isCoercive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β) (hcoer : ∀ v : V, β * ‖v‖ ^ 2 ≤ B v v)
    (F : V →L[ℝ] ℝ) {u : V} (hu : ∀ v : V, B u v = F v) : ‖u‖ ≤ ‖F‖ / β := by
  have h1 : β * ‖u‖ ^ 2 ≤ ‖F‖ * ‖u‖ := by
    refine (hcoer u).trans ?_
    rw [hu u]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (F.le_opNorm u))
  rw [le_div_iff₀ hβ]
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0, zero_mul]; exact norm_nonneg _
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have h2 : β * ‖u‖ * ‖u‖ ≤ ‖F‖ * ‖u‖ := by rw [mul_assoc, ← sq]; exact h1
    have := le_of_mul_le_mul_right h2 hpos
    linarith

/-- **Abstract Dirichlet principle.** For a symmetric, positive semidefinite bounded bilinear
form `B` on a real inner product space and a bounded linear functional `F`, the functional
`I(v) = ½ B(v,v) − F(v)` is minimised at `u` iff `B(u, v) = F(v)` for every `v`. -/
theorem isMinimizer_iff_forall_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w : V, B v w = B w v) (hpos : ∀ v : V, 0 ≤ B v v)
    (F : V →L[ℝ] ℝ) (u : V) :
    (∀ v : V, (1 / 2 : ℝ) * B u u - F u ≤ (1 / 2 : ℝ) * B v v - F v) ↔ ∀ v : V, B u v = F v := by
  -- the expansion `I(u + w) = I(u) + (B(u,w) − F w) + ½ B(w,w)`
  have hexp : ∀ w : V, (1 / 2 : ℝ) * B (u + w) (u + w) - F (u + w)
      = ((1 / 2 : ℝ) * B u u - F u) + (B u w - F w) + (1 / 2 : ℝ) * B w w := by
    intro w
    simp only [map_add, add_apply]
    rw [hsymm w u]; ring
  constructor
  · intro hmin w
    -- `t (B(u,w) − F w) + ½ t² B(w,w) ≥ 0` for all `t`, hence the linear coefficient vanishes
    set a := B u w - F w with ha
    set b := (1 / 2 : ℝ) * B w w with hb
    have hb0 : 0 ≤ b := by rw [hb]; have := hpos w; positivity
    have hkey : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b := by
      intro t
      have h := hmin (u + t • w)
      rw [hexp (t • w)] at h
      simp only [map_smul, smul_apply, smul_eq_mul] at h
      have heq : t * a + t ^ 2 * b
          = (t * B u w - t * F w) + (1 / 2 : ℝ) * (t * (t * B w w)) := by
        rw [ha, hb]; ring
      linarith
    by_contra hne
    have hane : a ≠ 0 := sub_ne_zero.mpr hne
    have hapos : 0 < a ^ 2 := by positivity
    have h := hkey (-a / (b + 1))
    have hb1 : 0 < b + 1 := by linarith
    have : (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2) / (b + 1) ^ 2 := by
      field_simp; ring
    rw [this] at h
    have : -(a ^ 2) / (b + 1) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  · intro hsol v
    have h := hexp (v - u)
    rw [add_sub_cancel] at h
    rw [h, hsol (v - u), sub_self, add_zero]
    have := hpos (v - u)
    linarith

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Energy estimate with the Poincaré constant -/

/-- **Energy estimate** `∫_Ω |Du|² ≤ (C_P/θ²) ∫_Ω f²` for a weak solution `u ∈ H¹₀(Ω)` of
`Lu = f` (second-order-only, uniformly elliptic with constant `θ`, bounded coefficients) on a
domain with Poincaré constant `C_P`; here `Σᵢ ∫ (∂ᵢu)² = ∫|Du|²` and `‖f‖² = ∫ f²`. Proof: test
with `v = u`, `θ ∫|Du|² ≤ B(u,u) = (f,u) ≤ ‖f‖ ‖u‖_{L²} ≤ ‖f‖ √(C_P ∫|Du|²)`. -/
theorem IsWeakSolution.sum_integral_mul_self_le_of_norm_toLp_sq_le (P : ParabolicCoeffs d)
    {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P) (hell : P.IsUniformlyParabolic Ω θ)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (u : H1Zero volume Ω ℝ)
    (hu : IsWeakSolution P f u) :
    ∑ i : Fin d, ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x
      ≤ Cp / θ ^ 2 * ‖f‖ ^ 2 := by
  have hθ : 0 < θ := hell.1
  set T := ∑ i : Fin d, ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x
    with hT
  have hT0 : 0 ≤ T :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ mul_self_nonneg _
  set L := ‖u.val.toLp‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  -- Poincaré: `L² ≤ Cp T`
  have hPoin : L ^ 2 ≤ Cp * T := by
    have h := hPoincare u
    rw [WkpSpace.norm_derivLp_one_sq_eq_sum] at h
    exact h.trans (le_of_eq (congrArg (Cp * ·)
      (Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_integral_mul_self _)))
  -- `θ T ≤ B(u,u) = (f,u) ≤ ‖f‖ L`
  have hlow := parabilinform_principal_lower P hell hM.1 u
  have hchain : θ * T ≤ ‖f‖ * L := by
    refine hlow.trans ?_
    rw [← parabilinform_of_secondOrderOnly P h2 u u, hu u]
    exact real_inner_le_norm f u.val.toLp
  -- square: `θ² T² ≤ ‖f‖² L² ≤ ‖f‖² Cp T`
  have hθT : 0 ≤ θ * T := by positivity
  have hsq : (θ * T) ^ 2 ≤ (‖f‖ * L) ^ 2 := pow_le_pow_left₀ hθT hchain 2
  have hsq2 : (‖f‖ * L) ^ 2 ≤ ‖f‖ ^ 2 * (Cp * T) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hPoin (sq_nonneg _)
  have hmain : θ ^ 2 * T * T ≤ Cp * ‖f‖ ^ 2 * T := by nlinarith [hsq, hsq2]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  by_cases hT0' : T = 0
  · rw [hT0', zero_mul]; positivity
  · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT0')
    have := le_of_mul_le_mul_right hmain hTpos
    linarith

/-! ### Coercivity with a small drift (via Poincaré) -/

/-- **Coercivity with a small drift.** For bounded (`M`), uniformly elliptic (`θ`) coefficients
with nonnegative potential `c ≥ 0` a.e., drift `Σᵢ bᵢ(x)² ≤ Mb²` a.e. on `Ω`, and Poincaré
constant `C_P` of the domain with `Mb² C_P < θ²`, the form is coercive on `H¹₀(Ω)` with constant
`(θ² − Mb² C_P) / (2θ(1 + C_P))`: by Young, `|∫ (b·Du) u| ≤ (θ/2)∫|Du|² + (Mb²/(2θ))∫u²`, and
`∫u² ≤ C_P ∫|Du|²`. -/
theorem bilinCLM_isCoercive_of_small_drift (P : ParabolicCoeffs d) {M θ Mb Cp : ℝ}
    (hM : P.IsBounded M) (hell : P.IsUniformlyParabolic Ω θ)
    (hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hc : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), 0 ≤ P.c x)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (hkey : Mb ^ 2 * Cp < θ ^ 2) :
    IsCoercive (bilinCLM (Ω := Ω) P hM) := by
  have hMa := hM.1
  have hθ : 0 < θ := hell.1
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hnum : 0 < θ ^ 2 - Mb ^ 2 * Cp := by linarith
  refine ⟨(θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ * (1 + Cp)), div_pos hnum (by positivity), fun u ↦ ?_⟩
  -- gradient part `T` and `L²` part `L` of the `H¹` norm
  set T := ∑ i : Fin d, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 with hT
  set L := ‖u.val.toLp‖ ^ 2 with hL
  have hsplitN : ‖u‖ ^ 2 = L + T := WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  have hPoin : L ≤ Cp * T := by
    have h := hPoincare u
    rwa [WkpSpace.norm_derivLp_one_sq_eq_sum] at h
  have hgrad := parabilinform_principal_lower_norm P hell hMa u
  -- drift part: `−((θ/2) T + (Mb²/(2θ)) L) ≤ ∫ Σ bᵢ ∂ᵢu u` (Young)
  set A := θ / 2 with hA
  set C := Mb ^ 2 / (2 * θ) with hC
  have hA0 : 0 ≤ A := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hAC : Mb ^ 2 ≤ 4 * A * C := by
    have : 4 * A * C = Mb ^ 2 := by rw [hA, hC]; field_simp; ring
    exact this.symm.le
  have hdrift := neg_le_integral_drift P hM hb hA0 hC0 hAC u
  -- potential part: `0 ≤ ∫ c u u`
  have hpot : 0 ≤ ∫ x in Ω, P.c x * u.val x * u.val x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hc] with x hx
    have hsq : 0 ≤ u.val x * u.val x := mul_self_nonneg _
    calc (0 : ℝ) ≤ P.c x * (u.val x * u.val x) := mul_nonneg hx hsq
      _ = P.c x * u.val x * u.val x := by ring
  -- combine: `B(u,u) ≥ (θ − A) T − C L ≥ (θ/2 − C Cp) T = ((θ² − Mb² Cp)/(2θ)) T`
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hkey' : ‖u‖ ^ 2 ≤ (1 + Cp) * T := by rw [hsplitN]; linarith
  have hCL : C * L ≤ C * (Cp * T) := mul_le_mul_of_nonneg_left hPoin hC0
  have hlow : (θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ) * T ≤ bilinCLM (Ω := Ω) P hM u u := by
    rw [bilinCLM_apply, parabilinform_eq_add P hM]
    have heq : (θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ) * T = (θ - A) * T - C * (Cp * T) := by
      rw [hA, hC]; field_simp; ring
    rw [heq]
    linarith [hgrad, hdrift, hpot, hCL]
  calc (θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ * (1 + Cp)) * ‖u‖ * ‖u‖
      = (θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ * (1 + Cp)) * ‖u‖ ^ 2 := by ring
    _ ≤ (θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ * (1 + Cp)) * ((1 + Cp) * T) :=
        mul_le_mul_of_nonneg_left hkey' (div_nonneg hnum.le (by positivity))
    _ = (θ ^ 2 - Mb ^ 2 * Cp) / (2 * θ) * T := by field_simp
    _ ≤ bilinCLM (Ω := Ω) P hM u u := hlow

/-- **Existence and uniqueness with a small drift** (`L²` data): under the hypotheses of
`bilinCLM_isCoercive_of_small_drift`, `Lu = f in Ω`, `u = 0 on ∂Ω` has a unique weak solution in
`H¹₀(Ω)` for every `f ∈ L²(Ω)`. -/
theorem existsUnique_weakSolution_of_small_drift (P : ParabolicCoeffs d) {M θ Mb Cp : ℝ}
    (hM : P.IsBounded M) (hell : P.IsUniformlyParabolic Ω θ)
    (hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hc : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), 0 ≤ P.c x)
    (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (hkey : Mb ^ 2 * Cp < θ ^ 2)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolution P f u :=
  existsUnique_weakSolutionDual_of_isCoercive P hM
    (bilinCLM_isCoercive_of_small_drift P hM hell hb hc hCp hPoincare hkey)
    (HkNeg.ofLp volume Ω 1 ℝ f)

/-! ### The Dirichlet principle for `−Δu = f` on `H¹₀(Ω)` -/

/-- The energy functional `I(v) = ½ ∫_Ω |Dv|² − ∫_Ω f v` on `H¹₀(Ω)`. -/
noncomputable def poissonEnergyLM
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : H1Zero volume Ω ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * dirichletEnergy v.val - ⟪f, v.val.toLp⟫_ℝ

/-- **Dirichlet's principle on `H¹₀(Ω)`**: `u ∈ H¹₀(Ω)` is a weak solution of `−Δu = f`,
`u = 0` on `∂Ω` iff it minimises `I(v) = ½ ∫|Dv|² − ∫ f v` over `H¹₀(Ω)`. -/
theorem isWeakSolutionPoisson_iff_isMinimizer
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (u : H1Zero volume Ω ℝ) :
    IsWeakSolutionPoisson f u ↔
      ∀ v : H1Zero volume Ω ℝ, poissonEnergyLM f u ≤ poissonEnergyLM f v := by
  have h := isMinimizer_iff_forall_eq (dirichletFormCLM (Ω := Ω))
    (fun v w ↦ by rw [dirichletFormCLM_apply, dirichletFormCLM_apply, dirichletForm_comm])
    (fun v ↦ by rw [dirichletFormCLM_apply, dirichletForm_self]; exact dirichletEnergy_nonneg _)
    (HkNeg.ofLp volume Ω 1 ℝ f) u
  simp only [dirichletFormCLM_apply, dirichletForm_self, HkNeg.ofLp_apply] at h
  exact h.symm

/-! ### Data `f − ∇·G` with `f, gᵢ ∈ L²(Ω)` -/

/-- The data functional of the right-hand side `f − ∇·G`:
`v ↦ ∫_Ω f v + Σᵢ ∫_Ω gᵢ ∂ᵢv = ⟪f, v⟫_{L²} + Σᵢ ⟪gᵢ, ∂ᵢv⟫_{L²}`. -/
noncomputable def divDataCLM (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    H1Neg volume Ω ℝ :=
  HkNeg.ofLp volume Ω 1 ℝ f + LinearMap.mkContinuous
    { toFun := fun v : H1Zero volume Ω ℝ ↦ ∑ i, ⟪G i, v.val.partialDerivLp i le_rfl⟫_ℝ
      map_add' := fun v w ↦ by
        simp only [Submodule.coe_add, WkpSpace.partialDerivLp_add, inner_add_right,
          Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Submodule.coe_smul, WkpSpace.partialDerivLp_smul, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
    (∑ i, ‖G i‖) (fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (v.val.norm_partialDerivLp_le i le_rfl) (norm_nonneg _)))

/-- `divDataCLM f G v` equals `⟪f, v.1.toLp⟫_ℝ + ∑ i, ⟪G i, v.1.partialDerivLp i le_rfl⟫_ℝ`. -/
theorem divDataCLM_apply (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : H1Zero volume Ω ℝ) :
    divDataCLM f G v = ⟪f, v.val.toLp⟫_ℝ + ∑ i, ⟪G i, v.val.partialDerivLp i le_rfl⟫_ℝ := by
  rw [divDataCLM, add_apply, HkNeg.ofLp_apply, LinearMap.mkContinuous_apply]
  rfl

/-- `‖divDataCLM f G‖ ≤ ‖f‖_{L²} + Σᵢ ‖gᵢ‖_{L²}`. -/
theorem norm_divDataCLM_le (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖divDataCLM f G‖ ≤ ‖f‖ + ∑ i, ‖G i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [divDataCLM_apply, Real.norm_eq_abs]
  have h1 : |⟪f, v.val.toLp⟫_ℝ| ≤ ‖f‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) v) (norm_nonneg _))
  have h2 : ∀ i, |⟪G i, v.val.partialDerivLp i le_rfl⟫_ℝ| ≤ ‖G i‖ * ‖v‖ := fun i ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (v.val.norm_partialDerivLp_le i le_rfl) (norm_nonneg _))
  calc |⟪f, v.val.toLp⟫_ℝ + ∑ i, ⟪G i, v.val.partialDerivLp i le_rfl⟫_ℝ|
      ≤ |⟪f, v.val.toLp⟫_ℝ| + |∑ i, ⟪G i, v.val.partialDerivLp i le_rfl⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖f‖ * ‖v‖ + ∑ i, ‖G i‖ * ‖v‖ :=
        add_le_add h1 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ h2 i))
    _ = (‖f‖ + ∑ i, ‖G i‖) * ‖v‖ := by rw [← Finset.sum_mul]; ring

/-- **Weak solution of `−Δu = f − ∇·G`, `u = 0` on `∂Ω`**: `u ∈ H¹₀(Ω)` with
`∫_Ω Du·Dv = ∫_Ω f v + ∫_Ω G·Dv` for every `v ∈ H¹₀(Ω)`. -/
def IsWeakSolutionDiv (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : H1Zero volume Ω ℝ) : Prop :=
  ∀ v : H1Zero volume Ω ℝ,
    dirichletForm u.val v.val = ⟪f, v.val.toLp⟫_ℝ + ∑ i, ⟪G i, v.val.partialDerivLp i le_rfl⟫_ℝ

/-- **Existence and uniqueness** of the weak solution of `−Δu = f − ∇·G`, `u = 0` on `∂Ω`,
for bounded `Ω` (Lax–Milgram for the coercive Dirichlet form). -/
theorem existsUnique_weakSolutionDiv [NeZero d]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolutionDiv f G u :=
  (dirichletFormCLM_isCoercive_of_isBounded hb).existsUnique_forall_eq (divDataCLM f G)

/-- **`H¹` bound**: a weak solution of `−Δu = f − ∇·G` satisfies
`‖u‖_{H¹} ≤ (1 + C_P)(‖f‖_{L²} + Σᵢ ‖gᵢ‖_{L²})`, `C_P` the Poincaré constant of the domain. -/
theorem IsWeakSolutionDiv.norm_le {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {G : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : H1Zero volume Ω ℝ} (hu : IsWeakSolutionDiv f G u) :
    ‖u‖ ≤ (1 + Cp) * (‖f‖ + ∑ i, ‖G i‖) := by
  have h1 : (0 : ℝ) < 1 + Cp := by linarith
  have hcoer : ∀ v : H1Zero volume Ω ℝ,
      (1 + Cp)⁻¹ * ‖v‖ ^ 2 ≤ dirichletFormCLM (Ω := Ω) v v := by
    intro v
    rw [dirichletFormCLM_apply, dirichletForm_self]
    have hk := norm_sq_le_one_add_mul_dirichletEnergy_of_norm_toLp_sq_le v (hPoincare v)
    calc (1 + Cp)⁻¹ * ‖v‖ ^ 2 ≤ (1 + Cp)⁻¹ * ((1 + Cp) * dirichletEnergy v.val) :=
          mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr h1.le)
      _ = dirichletEnergy v.val := by field_simp
  have hsol : ∀ v : H1Zero volume Ω ℝ, dirichletFormCLM (Ω := Ω) u v = divDataCLM f G v := by
    intro v; rw [dirichletFormCLM_apply, divDataCLM_apply]; exact hu v
  have h := norm_le_div_of_isCoercive (dirichletFormCLM (Ω := Ω)) (inv_pos.mpr h1) hcoer
    (divDataCLM f G) hsol
  rw [div_inv_eq_mul] at h
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_divDataCLM_le f G) h1.le

/-! ### Divergence-form operators built from `EllipticCoeffs` -/

/-- `∫_Ω |Du|² = Σᵢ ∫_Ω (∂ᵢu)²` for `u ∈ H¹₀(Ω)`. -/
theorem dirichletEnergy_eq_sum_integral (u : H1Zero volume Ω ℝ) :
    dirichletEnergy u.val
      = ∑ i, ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x := by
  rw [dirichletEnergy_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_integral_mul_self _

variable {lam Lam : ℝ}

/-- The coefficients of `Lu = −Σᵢⱼ ∂ⱼ(aᵢⱼ ∂ᵢu) + Σⱼ bⱼ ∂ⱼu` (no potential) for a symmetric,
two-sided uniformly elliptic matrix `A` and measurable drift `b`. -/
noncomputable def EllipticCoeffs.withDrift (A : EllipticCoeffs d lam Lam)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hb : ∀ j, Measurable (b j)) :
    ParabolicCoeffs d where
  a := A.a
  b := b
  c := fun _ ↦ 0
  aMeasurable := A.measurable
  bMeasurable := hb
  cMeasurable := measurable_const

/-- Adding drift to the elliptic coefficients preserves the parabolicity bound on the principal
part. -/
theorem EllipticCoeffs.withDrift_isUniformlyParabolic (A : EllipticCoeffs d lam Lam)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hb : ∀ j, Measurable (b j)) (hlam : 0 < lam) :
    (A.withDrift b hb).IsUniformlyParabolic Ω lam :=
  ⟨hlam, Eventually.of_forall fun x ξ ↦ A.lower x ξ⟩

/-- Bounded measurable drift added to bounded elliptic coefficients gives bounded parabolic
coefficients. -/
theorem EllipticCoeffs.withDrift_isBounded [NeZero d] (A : EllipticCoeffs d lam Lam)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hb : ∀ j, Measurable (b j)) (hlam : 0 ≤ lam)
    {Mb : ℝ} (hMb : ∀ j x, |b j x| ≤ Mb) : (A.withDrift b hb).IsBounded (max Lam Mb) := by
  refine ⟨fun i j x ↦ (A.abs_le hlam i j x).trans (le_max_left _ _),
    fun j x ↦ (hMb j x).trans (le_max_right _ _), fun x ↦ ?_⟩
  change |(0 : ℝ)| ≤ max Lam Mb
  rw [abs_zero]
  exact (abs_nonneg _).trans ((A.abs_le hlam 0 0 x).trans (le_max_left _ _))

/-- `B(u,v) = ∫_Ω (Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + Σⱼ bⱼ ∂ⱼu v)`. -/
theorem EllipticCoeffs.parabilinform_withDrift (A : EllipticCoeffs d lam Lam)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hb : ∀ j, Measurable (b j))
    (u v : H1Zero volume Ω ℝ) :
    parabilinform (A.withDrift b hb) u v
      = ∫ x in Ω, ((∑ i, ∑ j,
          A.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
          + ∑ j, b j x * u.val.partialDerivLp j le_rfl x * v.val x) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (∑ i, ∑ j, A.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      + (∑ j, b j x * u.val.partialDerivLp j le_rfl x * v.val x)
      + (0 : ℝ) * u.val x * v.val x = _
  ring

/-- The drift-free operator `Lu = −Σᵢⱼ ∂ⱼ(aᵢⱼ ∂ᵢu)` of an `EllipticCoeffs` matrix. -/
noncomputable def EllipticCoeffs.toParabolicCoeffs (A : EllipticCoeffs d lam Lam) :
    ParabolicCoeffs d :=
  A.withDrift (fun _ _ ↦ 0) (fun _ ↦ measurable_const)

/-- `A.toParabolicCoeffs` has only a second-order part. -/
theorem EllipticCoeffs.toParabolicCoeffs_isSecondOrderOnly (A : EllipticCoeffs d lam Lam) :
    IsSecondOrderOnly A.toParabolicCoeffs :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Passing from elliptic to parabolic coefficients preserves the lower ellipticity bound. -/
theorem EllipticCoeffs.toParabolicCoeffs_isUniformlyParabolic (A : EllipticCoeffs d lam Lam)
    (hlam : 0 < lam) : A.toParabolicCoeffs.IsUniformlyParabolic Ω lam :=
  A.withDrift_isUniformlyParabolic _ _ hlam

/-- If `0 ≤ lam`, then `Lam` is bounded. -/
theorem EllipticCoeffs.toParabolicCoeffs_isBounded [NeZero d] (A : EllipticCoeffs d lam Lam)
    (hlam : 0 ≤ lam) : A.toParabolicCoeffs.IsBounded Lam := by
  have h := A.withDrift_isBounded (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ measurable_const) hlam
    (Mb := 0) (fun _ _ ↦ by simp)
  have hLam : 0 ≤ Lam := (abs_nonneg _).trans (A.abs_le hlam 0 0 0)
  rwa [max_eq_left hLam] at h

/-- `B(u,v) = ∫_Ω Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv` for the drift-free operator. -/
theorem EllipticCoeffs.parabilinform_toParabolicCoeffs (A : EllipticCoeffs d lam Lam)
    (u v : H1Zero volume Ω ℝ) :
    parabilinform A.toParabolicCoeffs u v
      = ∫ x in Ω, (∑ i, ∑ j,
          A.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x) :=
  parabilinform_of_secondOrderOnly _ A.toParabolicCoeffs_isSecondOrderOnly u v

end Elliptic
