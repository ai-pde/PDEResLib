import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.NeumannLaxMilgramMeanZero
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.NeumannWeakForm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Compactness.Abstract

/-!
# The mixed Dirichlet–Neumann problem `−Δu = f`, `u = 0` on `C₁`, `∂_νu = 0` on `C₂`

Let `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` be bounded and open with `∂Ω = C₁ ∪ C₂`. The weak
formulation of

  `−Δu = f` in `Ω`,  `u = 0` on `C₁`,  `∂_νu = 0` on `C₂`

lives on the closed subspace `V = {v ∈ H¹(Ω) : v = 0 on C₁}` of `H¹(Ω) = WkpSpace volume Ω 2 1 ℝ`:
find `u ∈ V` with `∫_Ω Du·Dv = ∫_Ω f v` for all `v ∈ V` (the Neumann condition on `C₂` is
*natural*: it only enters through the choice of the test space). `V` is modelled as the kernel of
a bounded operator `T : H¹(Ω) →L Γ` (`Γ` playing the role of `L²(C₁)`, `T` the trace on `C₁`, e.g.
built from `PDEResLib.trace`), and the hypothesis `|C₁| > 0` is rendered as `T 1 ≠ 0` (the trace
of the constant function `1` on `C₁` is `1_{C₁} ≠ 0` in `L²(C₁)`).

* `IsMixedDNWeakSolution f V u`: `u ∈ V ∧ ∀ v ∈ V, dirichletForm u v = ⟪f, v⟫_{L²}`.
* `dirichletForm_coercive_on_subspace`: a Poincaré inequality `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on `V`
  makes the Dirichlet form coercive on `V` (constant `1/(1 + C_P)`).
* `existsUnique_mixedDNWeakSolution_of_norm_toLp_sq_le`: Lax–Milgram on the closed subspace `V`.
* `exists_norm_toLp_sq_le_mul_dirichletEnergy_of_isClosed`: for connected `Ω` with compact embedding
  `H¹(Ω) ↪ L²(Ω)` (`IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)`), the Poincaré
  inequality `‖v‖²_{L²} ≤ C_P ∫|Dv|²` holds on every closed subspace containing no nonzero
  constant (`WkpSpace.exists_eLpNorm_le_of_isClosed_of_isCompactOperator`);
  `exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_ker`: in particular on `ker T` when `T 1 ≠ 0`.
* `existsUnique_mixedDNWeakSolution`: existence and uniqueness of the weak solution for every
  `f ∈ L²(Ω)` under these hypotheses.
* `boundary_integral_normalDeriv_eq_zero_of_weak_identity` (classical, `C¹` domain): if
  `u ∈ C²(Ω̄)` solves `−Δu = f` in `Ω` and satisfies the weak identity against a test function
  `ψ ∈ C¹(Ω̄)` vanishing on `C₁`, then `∫_{C₂} ψ ∂_νu dS = 0` — the sense in which a (regular) weak
  solution satisfies the Neumann condition on `C₂`.
-/

open MeasureTheory Filter TopologicalSpace PDEResLib
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Weak solution of the mixed problem** `−Δu = f`, `u = 0` on `C₁`, `∂_νu = 0` on `C₂`, with
test/solution space `V ⊆ H¹(Ω)` (the functions vanishing on `C₁`): `u ∈ V` and
`∫_Ω Du·Dv = ∫_Ω f v` for all `v ∈ V`. -/
def IsMixedDNWeakSolution (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : Submodule ℝ (WkpSpace volume Ω 2 1 ℝ)) (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, dirichletForm u v = ⟪f, v.toLp⟫_ℝ

/-- **Coercivity of the Dirichlet form on a subspace with a Poincaré inequality**:
if `‖v‖²_{L²} ≤ C_P ∫|Dv|²` for `v ∈ V`, then `∫|Dv|² ≥ ‖v‖²_{H¹}/(1 + C_P)` on `V`. -/
theorem dirichletForm_coercive_on_subspace (V : Submodule ℝ (WkpSpace volume Ω 2 1 ℝ)) {Cp : ℝ}
    (hCp : 0 ≤ Cp) (hP : ∀ v ∈ V, ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (v : WkpSpace volume Ω 2 1 ℝ) (hv : v ∈ V) :
    1 / (1 + Cp) * ‖v‖ ^ 2 ≤ helmholtzBilin (Ω := Ω) 0 v v := by
  rw [helmholtzBilin_apply, helmholtzForm_self, zero_mul, add_zero]
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  have hP' := hP v hv
  have hkey : ‖v‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy v := by rw [hn]; linarith
  calc 1 / (1 + Cp) * ‖v‖ ^ 2 ≤ 1 / (1 + Cp) * ((1 + Cp) * dirichletEnergy v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = dirichletEnergy v := by field_simp

/-- **Lax–Milgram on the closed subspace `V`**: under a Poincaré inequality on `V`, the mixed
problem has exactly one weak solution for every `f ∈ L²(Ω)`. -/
theorem existsUnique_mixedDNWeakSolution_of_norm_toLp_sq_le
    (V : Submodule ℝ (WkpSpace volume Ω 2 1 ℝ))
    (hV : IsClosed (V : Set (WkpSpace volume Ω 2 1 ℝ))) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ v ∈ V, ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, IsMixedDNWeakSolution f V u := by
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  obtain ⟨u, ⟨hu_mem, hu_V⟩, huniq⟩ := existsUnique_of_isCoercive_on (helmholtzBilin (Ω := Ω) 0)
    V hV (by positivity : (0 : ℝ) < 1 / (1 + Cp))
    (fun v hv => dirichletForm_coercive_on_subspace V hCp hP v hv) 0 (l2RHS f)
  rw [sub_zero] at hu_mem
  refine ⟨u, ⟨hu_mem, fun v hv => ?_⟩, fun u' ⟨hu'_mem, hu'⟩ => ?_⟩
  · have h := hu_V v hv
    rw [helmholtzBilin_apply, helmholtzForm, zero_mul, add_zero, l2RHS_apply] at h
    exact h
  · refine huniq u' ⟨by rw [sub_zero]; exact hu'_mem, fun φ hφ => ?_⟩
    rw [helmholtzBilin_apply, helmholtzForm, zero_mul, add_zero, l2RHS_apply]
    exact hu' φ hφ

/-- An element of `H¹(Ω)` which is a.e. equal to the constant `c` is `c • 1`. -/
theorem eq_smul_oneH1_of_ae_eq_const
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {v : WkpSpace volume Ω 2 1 ℝ} {c : ℝ}
    (hc : (v : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ => c) :
    v = c • oneH1 hb := by
  refine WkpSpace.ext (Lp.ext ?_)
  rw [WkpSpace.toLp_smul]
  filter_upwards [hc, Lp.coeFn_smul c (oneH1 hb).toLp, oneH1_coeFn hb] with x hx hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, ← WkpSpace.coeFn_def, hx2, mul_one, ← hx]

/-- **Poincaré inequality on a closed subspace without nonzero constants**: for a connected open
`Ω` with compact embedding `H¹(Ω) ↪ L²(Ω)`, every closed subspace `V ⊆ H¹(Ω)` containing no
nonzero constant function satisfies `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on `V` for some `C_P ≥ 0`. -/
theorem exists_norm_toLp_sq_le_mul_dirichletEnergy_of_isClosed
    (hΩc : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ))
    (V : Submodule ℝ (WkpSpace volume Ω 2 1 ℝ)) (hV : IsClosed (V : Set (WkpSpace volume Ω 2 1 ℝ)))
    (hconst : ∀ u ∈ V, ∀ c : ℝ, (u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] (fun _ => c) → u = 0) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v ∈ V, ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  obtain ⟨C, hC0, hC⟩ :=
    WkpSpace.exists_eLpNorm_le_of_isClosed_of_isCompactOperator hΩc hcpt V hV hconst
  refine ⟨C ^ 2, sq_nonneg C, fun v hv => ?_⟩
  -- `‖D¹v‖_{L²}` in the operator norm is at most the Frobenius norm `‖derivLp 1 v‖`
  have hD : (eLpNorm (weakIteratedFDeriv volume Ω 1 (v : EuclideanSpace ℝ (Fin d) → ℝ)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ ‖v.derivLp 1 le_rfl‖ := by
    rw [← toReal_enorm, WkpSpace.enorm_derivLp]
    refine ENNReal.toReal_mono ?_ (eLpNorm_mono
      (v.memWkp.memLp_weakIteratedFDeriv (j := 1) le_rfl).aestronglyMeasurable fun x => ?_)
    · rw [← WkpSpace.enorm_derivLp 1 le_rfl v]
      exact enorm_ne_top
    · exact FrobeniusMultilinear.norm_le_norm_toFrobenius _
  have hfin := (v.memWkp.memLp_weakIteratedFDeriv (j := 1) le_rfl).eLpNorm_ne_top
  have h1 : ‖v.toLp‖ ≤ C * ‖v.derivLp 1 le_rfl‖ := by
    rw [Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hC v hv)).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
    exact mul_le_mul_of_nonneg_left hD hC0
  rw [dirichletEnergy_eq_norm_derivLp_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- **Poincaré inequality on the kernel of a trace operator.** If `Ω` is connected with compact
embedding `H¹(Ω) ↪ L²(Ω)` and the trace of the constant `1` is nonzero (`|C₁| > 0`), then
`ker T` contains no nonzero constant and there is `C_P ≥ 0` with `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on
`ker T`. -/
theorem exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_ker
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)) {Γ : Type*}
    [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ)
    (hT1 : T (oneH1 hb) ≠ 0) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v ∈ LinearMap.ker (T : WkpSpace volume Ω 2 1 ℝ →ₗ[ℝ] Γ),
      ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  refine exists_norm_toLp_sq_le_mul_dirichletEnergy_of_isClosed hΩc hcpt _ T.isClosed_ker
    fun v hv c hc => ?_
  have hv' := hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, eq_smul_oneH1_of_ae_eq_const hb hc,
    map_smul, smul_eq_zero] at hv'
  rw [eq_smul_oneH1_of_ae_eq_const hb hc, hv'.resolve_right hT1, zero_smul]

/-- **Existence and uniqueness for the mixed Dirichlet–Neumann problem.** For `Ω` bounded,
connected and open with compact embedding `H¹(Ω) ↪ L²(Ω)`, a bounded operator `T : H¹(Ω) →L Γ`
(the trace on `C₁`) with `T 1 ≠ 0` (`|C₁| > 0`), and `f ∈ L²(Ω)`, there is exactly one
`u ∈ V = ker T` with `∫_Ω Du·Dv = ∫_Ω f v` for all `v ∈ V`. -/
theorem existsUnique_mixedDNWeakSolution
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)) {Γ : Type*}
    [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ)
    (hT1 : T (oneH1 hb) ≠ 0)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ,
      IsMixedDNWeakSolution f (LinearMap.ker (T : WkpSpace volume Ω 2 1 ℝ →ₗ[ℝ] Γ)) u := by
  obtain ⟨Cp, hCp, hP⟩ := exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_ker hb hΩc hcpt T hT1
  exact existsUnique_mixedDNWeakSolution_of_norm_toLp_sq_le _ T.isClosed_ker hCp hP f

end Elliptic

namespace Elliptic

/-! ### The natural boundary condition for regular weak solutions (classical model) -/

section Classical

open Set Bornology
open scoped RealInnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **The Neumann condition on `C₂` in the weak sense.** Let `Ω` be bounded open with `C¹`
boundary `∂Ω = C₁ ∪ C₂`, `u ∈ C²(Ω̄)` with `−Δu = f` in `Ω`, and `ψ ∈ C¹(Ω̄)` with `ψ = 0` on
`C₁`. If `u` satisfies the weak identity `∫_Ω ∇u·∇ψ = ∫_Ω f ψ`, then `∫_{C₂} ψ ∂_νu dS = 0`. -/
theorem boundary_integral_normalDeriv_eq_zero_of_weak_identity (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O)
    {C₁ C₂ : Set E}
    (hbd : frontier Ω = C₁ ∪ C₂) {u ψ f : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hψ : ContDiffOn ℝ 1 ψ O) (hf : ContinuousOn f O)
    (hpde : ∀ x ∈ Ω, -Δ u x = f x) (hψC₁ : ∀ x ∈ C₁, ψ x = 0)
    (hweak : ∫ x in Ω, ⟪gradient u x, gradient ψ x⟫ = ∫ x in Ω, f x * ψ x) :
    ∫ x in C₂, ψ x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
        ∂μHE[Module.finrank ℝ E - 1] = 0 := by
  have hG := integral_boundaryMeasure_mul_inner_gradient_eq (B := fun _ => (0 : E))
    (c := fun _ => (0 : ℝ))
    (f := fun x => -f x) hΩ hb hC1 hO hΩO hu hψ continuousOn_const continuousOn_const
    hf.neg (fun x hx => by simp only [inner_zero_left, zero_mul, add_zero]; linarith [hpde x hx])
  have hint : ∫ x in Ω, (-f x - ⟪(fun _ => (0 : E)) x, gradient u x⟫ -
      (fun _ => (0 : ℝ)) x * u x) * ψ x = -∫ x in Ω, f x * ψ x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    simp only [inner_zero_left, sub_zero, zero_mul]
    ring
  rw [hint, hweak, add_neg_cancel] at hG
  have hC₂ : C₂ ⊆ frontier Ω := hbd ▸ subset_union_right
  have hsub : ∫ x, ψ x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω =
      ∫ x in C₂, ψ x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
          ∂μHE[Module.finrank ℝ E - 1] := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      isClosed_frontier.measurableSet.nullMeasurableSet hC₂ (Eventually.of_forall fun x hx => ?_)
    have hx1 : x ∈ C₁ := by
      have := hx.1
      rw [hbd] at this
      exact this.resolve_right hx.2
    rw [hψC₁ x hx1, zero_mul]
  rw [← hsub]
  exact hG

end Classical

end Elliptic
