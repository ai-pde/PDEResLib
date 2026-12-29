import Mathlib.Analysis.Convex.Measure
import PDEResLib.Toolkit.Calculus.Convex.ConvexAE
import PDEResLib.OptimalTransport.Existence
import PDEResLib.OptimalTransport.Rockafellar

/-!
# Brenier's theorem

On a finite-dimensional real inner product space `V` with an additive Haar measure `ℓ`, take the
quadratic cost `‖x − y‖²` (`quadCost`, valued in `ℝ≥0∞`). Let `μ, ν` be probability measures with
`μ ≪ ℓ` and finite optimal cost. Then (`OptimalTransport.exists_convexOn_isOptimal_map_gradient`):

* there are an open convex set `U` with `μ(Uᶜ) = 0`, a function `φ : V → ℝ` convex on `U`, and a
  measurable map `T` with `T = ∇φ` `μ`-almost everywhere;
* the plan `(id, T)_# μ` is optimal, so `T_# μ = ν` (`T` is an optimal transport map);
* **uniqueness**: every optimal coupling equals `(id, T)_# μ`.

`distCost_two_eq_quadCost` identifies the cost with that of `W₂`, so `T` also realises the
Wasserstein distance `W₂(μ, ν)`.

## Proof

* An optimal coupling `π` exists (`exists_isOptimal`). Its support `Γ` is cyclically monotone
  (`isCCyclicallyMonotone_support`, `isCCyclicallyMonotone_sq_iff`).
* Rockafellar's theorem (`isCyclicallyMonotone_iff_exists_potential`) gives a convex potential
  `φ̄ : V → EReal` with `Γ ⊆ ∂φ̄`. Let `D = {φ̄ < ∞}`, `U = interior D`, `φ = φ̄.toReal`.
* `μ`-almost every `x` is the first coordinate of a point of `Γ`, so it lies in `D`; and
  `ℓ(∂D) = 0` (`Convex.addHaar_frontier`). Hence `μ(Uᶜ) = 0`.
* `φ` is convex on the open set `U`, hence differentiable `ℓ`-a.e. there
  (`ConvexOn.ae_differentiableAt`), hence `μ`-a.e. At such a point every subgradient `y` with
  `(x, y) ∈ Γ` equals `∇φ(x)` (`gradient_eq_of_eventually_le`). So `π` is concentrated on the
  graph of `∇φ`, and `π = (id, ∇φ)_# μ` (`eq_map_graph`).
* Uniqueness: if `π'` is also optimal, then so is `ρ = (π + π')/2`, which is concentrated on the
  graph of some `∇ψ` by the above; since `π, π' ≤ 2ρ`, both are concentrated on that graph, so
  `π = (id, ∇ψ)_# μ = π'`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace OptimalTransport

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The quadratic cost `‖x − y‖²`, valued in `ℝ≥0∞`. -/
def quadCost (z : V × V) : ℝ≥0∞ := ((‖z.1 - z.2‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The quadratic cost is continuous. -/
theorem continuous_quadCost : Continuous (quadCost : V × V → ℝ≥0∞) :=
  ENNReal.continuous_coe.comp ((continuous_nnNorm.comp (continuous_fst.sub continuous_snd)).pow 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The `W₂` cost is the quadratic cost. -/
theorem distCost_two_eq_quadCost : (distCost 2 : V × V → ℝ≥0∞) = quadCost := by
  funext z
  rw [distCost, quadCost, eDist_eq_eNorm_sub, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, eNorm_eq_nnNorm, ENNReal.coe_pow]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- A measure with first marginal `μ`, concentrated on the graph of a measurable `T`, is
`(id, T)_# μ`. -/
theorem eq_map_graph {μ : Measure V} {π : Measure (V × V)} (hπ : π.map Prod.fst = μ)
    {T : V → V} (hT : Measurable T) (hae : ∀ᵐ z ∂π, z.2 = T z.1) :
    π = μ.map fun x ↦ (x, T x) := by
  have hg : Measurable fun x : V ↦ (x, T x) := measurable_id.prodMk hT
  calc π = π.map id := Measure.map_id.symm
    _ = π.map fun z ↦ (z.1, T z.1) :=
        Measure.map_congr (hae.mono fun z hz ↦ Prod.ext rfl hz)
    _ = (π.map Prod.fst).map fun x ↦ (x, T x) := (Measure.map_map hg measurable_fst).symm
    _ = μ.map fun x ↦ (x, T x) := by rw [hπ]

/-- **Structure of optimal couplings.** An optimal coupling for the quadratic cost, with
`μ ≪ ℓ` and finite cost, is concentrated on the graph of the gradient of a convex function. -/
theorem exists_convex_of_isOptimal {ℓ : Measure V} [ℓ.IsAddHaarMeasure] {μ ν : Measure V}
    [IsProbabilityMeasure μ] (hμ : μ ≪ ℓ) {π : Measure (V × V)} (hπ : IsOptimal quadCost μ ν π)
    (hfin : optimalCost quadCost μ ν ≠ ⊤) :
    ∃ (φ : V → ℝ) (U : Set V), IsOpen U ∧ Convex ℝ U ∧ ConvexOn ℝ U φ ∧ μ Uᶜ = 0 ∧
      (∀ᵐ x ∂μ, x ∈ U ∧ DifferentiableAt ℝ φ x) ∧ (∀ᵐ z ∂π, z.2 = gradient φ z.1) ∧
      π = μ.map fun x ↦ (x, gradient φ x) := by
  set c : V × V → ℝ≥0 := fun z ↦ ‖z.1 - z.2‖₊ ^ 2 with hc
  have hcc : Continuous c := (continuous_nnNorm.comp (continuous_fst.sub continuous_snd)).pow 2
  have hcost : transportCost (fun w ↦ (c w : ℝ≥0∞)) π ≠ ⊤ := by
    change transportCost quadCost π ≠ ⊤
    rw [hπ.cost_eq]; exact hfin
  set Γ : Set (V × V) := π.support with hΓ
  -- the support is cyclically monotone
  have hcm := isCCyclicallyMonotone_support hcc hπ hcost
  have hreal : (fun w ↦ ((c w : ℝ≥0) : ℝ)) = fun w : V × V ↦ ‖w.1 - w.2‖ ^ 2 := by
    funext w; simp [hc]
  rw [hreal] at hcm
  have hcyc : IsCyclicallyMonotone Γ := isCCyclicallyMonotone_sq_iff.mp hcm
  -- Rockafellar's potential
  obtain ⟨φb, -, hbot, hconv, hsub⟩ := isCyclicallyMonotone_iff_exists_potential.mp hcyc
  set D : Set V := {w | φb w ≠ ⊤} with hD
  have hDc : Convex ℝ D := hconv.1
  set U : Set V := interior D with hU
  set φ : V → ℝ := fun w ↦ (φb w).toReal with hφ
  have hUo : IsOpen U := isOpen_interior
  have hUc : Convex ℝ U := hDc.interior
  have hφc : ConvexOn ℝ U φ := hconv.subset interior_subset hUc
  have hcoup := hπ.isCoupling
  have : IsProbabilityMeasure π := hcoup.isProbabilityMeasure
  have hΓae : ∀ᵐ z ∂π, z ∈ Γ := Measure.support_mem_ae
  -- `μ(Uᶜ) = 0`
  have hU0 : μ Uᶜ = 0 := by
    have hfr : μ (frontier D) = 0 := hμ (hDc.addHaar_frontier ℓ)
    have hsubset : Prod.fst ⁻¹' Uᶜ ⊆ Γᶜ ∪ Prod.fst ⁻¹' frontier D := by
      intro z hz
      by_cases hzΓ : z ∈ Γ
      · right
        exact ⟨subset_closure (hsub z hzΓ).1, hz⟩
      · left; exact hzΓ
    rw [← hcoup.map_fst, Measure.map_apply measurable_fst hUo.isClosed_compl.measurableSet]
    refine le_antisymm ((measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)) bot_le
    rw [Measure.measure_compl_support, zero_add, ← Measure.map_apply measurable_fst
      isClosed_frontier.measurableSet, hcoup.map_fst, hfr]
  -- differentiability `μ`-a.e.
  have hUae : ∀ᵐ x ∂μ, x ∈ U := by
    have h := compl_mem_ae_iff.mpr hU0
    rwa [compl_compl] at h
  have hdiff : ∀ᵐ x ∂μ, x ∈ U ∧ DifferentiableAt ℝ φ x := by
    filter_upwards [hUae, hμ.ae_le (ConvexOn.ae_differentiableAt (μ := ℓ) hUo hφc)] with x hx hd
    exact ⟨hx, hd hx⟩
  -- `π` is concentrated on the graph of `∇φ`
  have hπdiff : ∀ᵐ z ∂π, z.1 ∈ U ∧ DifferentiableAt ℝ φ z.1 := by
    have h := hdiff
    rw [← hcoup.map_fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hgraph : ∀ᵐ z ∂π, z.2 = gradient φ z.1 := by
    filter_upwards [hΓae, hπdiff] with z hzΓ ⟨hzU, hzd⟩
    refine (gradient_eq_of_eventually_le hzd ?_).symm
    filter_upwards [hUo.mem_nhds hzU] with w hw
    have hwD : φb w ≠ ⊤ := interior_subset hw
    have h := (hsub z hzΓ).2 w
    rw [← EReal.coe_toReal (hsub z hzΓ).1 (hbot _), ← EReal.coe_toReal hwD (hbot _),
      ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  exact ⟨φ, U, hUo, hUc, hφc, hU0, hdiff, hgraph,
    eq_map_graph hcoup.map_fst (measurable_gradient φ) hgraph⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Averages of optimal couplings are optimal. -/
theorem isOptimal_half_add {μ ν : Measure V} {π π' : Measure (V × V)}
    (hπ : IsOptimal quadCost μ ν π) (hπ' : IsOptimal quadCost μ ν π') :
    IsOptimal quadCost μ ν ((2⁻¹ : ℝ≥0∞) • (π + π')) := by
  have h2 : (2⁻¹ : ℝ≥0∞) • ((2 : ℝ≥0∞) • (1 : ℝ≥0∞)) = 1 := by
    rw [smul_eq_mul, smul_eq_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hhalf : ∀ m : Measure V, (2⁻¹ : ℝ≥0∞) • (m + m) = m := fun m ↦ by
    rw [← two_smul ℝ≥0∞ m, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_smul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_add _ _ measurable_fst,
      hπ.isCoupling.map_fst,
      hπ'.isCoupling.map_fst, hhalf]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_add _ _ measurable_snd,
      hπ.isCoupling.map_snd,
      hπ'.isCoupling.map_snd, hhalf]
  · rw [transportCost, lintegral_smul_measure, lintegral_add_measure, ← transportCost,
      ← transportCost, hπ.cost_eq, hπ'.cost_eq, ← two_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Brenier's theorem.** For the quadratic cost on a finite-dimensional real inner product
space with an additive Haar measure `ℓ`, and probability measures `μ ≪ ℓ`, `ν` with finite optimal
cost, there are an open convex set `U` carrying `μ`, a function `φ` convex on `U`, and a measurable
map `T = ∇φ` (`μ`-a.e.) such that `(id, T)_# μ` is the unique optimal coupling; in particular
`T_# μ = ν`. -/
theorem exists_convexOn_isOptimal_map_gradient {ℓ : Measure V} [ℓ.IsAddHaarMeasure]
    (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ℓ)
    (hfin : optimalCost quadCost μ ν ≠ ⊤) :
    ∃ (φ : V → ℝ) (U : Set V) (T : V → V), IsOpen U ∧ Convex ℝ U ∧ ConvexOn ℝ U φ ∧
      μ Uᶜ = 0 ∧ Measurable T ∧ (∀ᵐ x ∂μ, HasGradientAt φ (T x) x) ∧
      IsOptimal quadCost μ ν (μ.map fun x ↦ (x, T x)) ∧ μ.map T = ν ∧
      ∀ π, IsOptimal quadCost μ ν π → π = μ.map fun x ↦ (x, T x) := by
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimal continuous_quadCost.lowerSemicontinuous μ ν
  obtain ⟨φ, U, hUo, hUc, hφc, hU0, hdiff, -, hπ₀eq⟩ := exists_convex_of_isOptimal hμ hπ₀ hfin
  set T : V → V := gradient φ with hT
  have hTm : Measurable T := measurable_gradient φ
  have hg : Measurable fun x : V ↦ (x, T x) := measurable_id.prodMk hTm
  have hopt : IsOptimal quadCost μ ν (μ.map fun x ↦ (x, T x)) := hπ₀eq ▸ hπ₀
  refine ⟨φ, U, T, hUo, hUc, hφc, hU0, hTm, ?_, hopt, ?_, fun π hπ ↦ ?_⟩
  · filter_upwards [hdiff] with x hx
    exact hx.2.hasGradientAt
  · have h := hopt.isCoupling.map_snd
    rwa [Measure.map_map measurable_snd hg] at h
  · -- uniqueness via the average of `π` and `(id, T)_# μ`
    have hρ := isOptimal_half_add hπ hopt
    obtain ⟨ψ, -, -, -, -, -, -, hρae, -⟩ := exists_convex_of_isOptimal hμ hρ hfin
    set ρ : Measure (V × V) := (2⁻¹ : ℝ≥0∞) • (π + μ.map fun x ↦ (x, T x)) with hρdef
    have h2ρ : (2 : ℝ≥0∞) • ρ = π + μ.map fun x ↦ (x, T x) := by
      rw [hρdef, smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
    have hac1 : π ≪ ρ :=
      Measure.absolutelyContinuous_of_le_smul (h2ρ ▸ Measure.le_add_right le_rfl)
    have hac2 : (μ.map fun x ↦ (x, T x)) ≪ ρ :=
      Measure.absolutelyContinuous_of_le_smul (h2ρ ▸ Measure.le_add_left le_rfl)
    rw [eq_map_graph hπ.isCoupling.map_fst (measurable_gradient ψ) (hac1.ae_le hρae),
      ← eq_map_graph hopt.isCoupling.map_fst (measurable_gradient ψ) (hac2.ae_le hρae)]

end OptimalTransport
