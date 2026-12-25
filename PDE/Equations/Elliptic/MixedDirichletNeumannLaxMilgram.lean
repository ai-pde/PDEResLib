import PDE.Equations.Elliptic.NeumannLaxMilgramMeanZero
import PDE.Equations.Elliptic.NeumannWeakForm
import PDE.FunctionSpaces.SobolevSpace.PoincareClosedSubspace

/-!
# The mixed Dirichlet–Neumann problem `−Δu = f`, `u = 0` on `C₁`, `∂_νu = 0` on `C₂`

Let `U ⊆ ℝᵈ` be bounded and open with `∂U = C₁ ∪ C₂`. The weak formulation of

  `−Δu = f` in `U`,  `u = 0` on `C₁`,  `∂_νu = 0` on `C₂`

lives on the closed subspace `V = {v ∈ H¹(U) : v = 0 on C₁}`: find `u ∈ V` with
`∫_U Du·Dv = ∫_U f v` for all `v ∈ V` (the Neumann condition on `C₂` is *natural*: it only enters
through the choice of the test space). In the library, trace theory is not available, so `V` is
modelled as the kernel of a bounded trace operator `T : H¹(U) →L Γ` (`Γ` a Hilbert space playing
the role of `L²(C₁)`), and the hypothesis `|C₁| > 0` is rendered as `T 1 ≠ 0` (the trace of the
constant function `1` on `C₁` is `1_{C₁} ≠ 0` in `L²(C₁)`).

* `IsMixedDNWeakSolution f V u`: `u ∈ V ∧ ∀ v ∈ V, dirichletForm u v = ⟪f, v⟫_{L²}`.
* `dirichletForm_coercive_on_subspace`: a Poincaré inequality `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on `V`
  makes the Dirichlet form coercive on `V` (constant `1/(1 + C_P)`).
* `existsUnique_mixedDNWeakSolution_of_poincare`: Lax–Milgram on the closed subspace `V`.
* `exists_poincare_const_of_ker_trace`: for connected `U` with compact embedding
  `H¹(U) ↪ L²(U)` and `T 1 ≠ 0`, the Poincaré inequality holds on `ker T` (the kernel contains no
  nonzero constant, `Sobolev.exists_poincare_const_of_closed_subspace`).
* `existsUnique_mixedDNWeakSolution`: existence and uniqueness of the weak solution for every
  `f ∈ L²(U)` under these hypotheses.
* `boundary_integral_normalDeriv_eq_zero_of_weak_identity` (classical, `EN m` model): if
  `u ∈ C²(Ū)` solves `−Δu = f` in `U` and satisfies the weak identity against a test function
  `ψ ∈ C¹(Ū)` vanishing on `C₁`, then `∫_{C₂} ψ ∂_νu dS = 0` — the sense in which a (regular) weak
  solution satisfies the Neumann condition on `C₂`.
-/

open MeasureTheory Filter Sobolev
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **Weak solution of the mixed problem** `−Δu = f`, `u = 0` on `C₁`, `∂_νu = 0` on `C₂`, with
test/solution space `V ⊆ H¹(U)` (the functions vanishing on `C₁`): `u ∈ V` and
`∫_U Du·Dv = ∫_U f v` for all `v ∈ V`. -/
def IsMixedDNWeakSolution (f : Lp ℝ 2 (μU d U)) (V : Submodule ℝ (HkU d 1 U hU))
    (u : HkU d 1 U hU) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, dirichletForm u v = ⟪f, WkpU.toLp v⟫_ℝ

/-- **Coercivity of the Dirichlet form on a subspace with a Poincaré inequality**:
if `‖v‖²_{L²} ≤ C_P ∫|Dv|²` for `v ∈ V`, then `∫|Dv|² ≥ ‖v‖²_{H¹}/(1 + C_P)` on `V`. -/
theorem dirichletForm_coercive_on_subspace (V : Submodule ℝ (HkU d 1 U hU)) {Cp : ℝ}
    (hCp : 0 ≤ Cp) (hP : ∀ v ∈ V, ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (v : HkU d 1 U hU) (hv : v ∈ V) :
    1 / (1 + Cp) * ‖v‖ ^ 2 ≤ helmholtzBilin (hU := hU) 0 v v := by
  rw [helmholtzBilin_apply, helmholtzForm_self, zero_mul, add_zero]
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  have hP' := hP v hv
  have hkey : ‖v‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy v := by rw [hn]; linarith
  calc 1 / (1 + Cp) * ‖v‖ ^ 2 ≤ 1 / (1 + Cp) * ((1 + Cp) * dirichletEnergy v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = dirichletEnergy v := by field_simp

/-- **Lax–Milgram on the closed subspace `V`**: under a Poincaré inequality on `V`, the mixed
problem has exactly one weak solution for every `f ∈ L²(U)`. -/
theorem existsUnique_mixedDNWeakSolution_of_poincare (V : Submodule ℝ (HkU d 1 U hU))
    (hV : IsClosed (V : Set (HkU d 1 U hU))) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ v ∈ V, ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v) (f : Lp ℝ 2 (μU d U)) :
    ∃! u : HkU d 1 U hU, IsMixedDNWeakSolution f V u := by
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  obtain ⟨u, ⟨hu_mem, hu_V⟩, huniq⟩ := existsUnique_of_isCoercive_on (helmholtzBilin (hU := hU) 0)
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

/-- An element of `H¹(U)` which is a.e. equal to the constant `c` is `c • 1`. -/
theorem eq_smul_oneH1_of_ae_eq_const (hb : Bornology.IsBounded U) {v : HkU d 1 U hU} {c : ℝ}
    (hc : (v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => c) :
    v = c • oneH1 (hU := hU) hb := by
  apply Subtype.ext; apply Subtype.ext
  apply AEEqFun.ext
  have h1 : ⇑(c • (oneH1 (hU := hU) hb).val.val) =ᵐ[μU d U] c • ⇑(oneH1 (hU := hU) hb).val.val :=
    AEEqFun.coeFn_smul c _
  have h2 := oneH1_coeFn (hU := hU) hb
  show ⇑v.val.val =ᵐ[μU d U] ⇑(c • (oneH1 (hU := hU) hb).val.val)
  filter_upwards [hc, h1, h2] with x hx hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul]
  rw [show ((oneH1 (hU := hU) hb).val.val : (Fin d → ℝ) → ℝ) x = (oneH1 (hU := hU) hb) x from rfl,
    hx2, mul_one]
  exact hx

/-- **Poincaré inequality on the kernel of a trace operator.** If `U` is connected with compact
embedding `H¹(U) ↪ L²(U)` and the trace of the constant `1` is nonzero (`|C₁| > 0`), then
`ker T` contains no nonzero constant and there is `C_P ≥ 0` with `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on
`ker T`. -/
theorem exists_poincare_const_of_ker_trace (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) {Γ : Type*} [NormedAddCommGroup Γ] [NormedSpace ℝ Γ]
    (T : HkU d 1 U hU →L[ℝ] Γ) (hT1 : T (oneH1 (hU := hU) hb) ≠ 0) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v ∈ LinearMap.ker (T : HkU d 1 U hU →ₗ[ℝ] Γ),
      ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  have hV0 : ∀ v ∈ LinearMap.ker (T : HkU d 1 U hU →ₗ[ℝ] Γ), ∀ c : ℝ,
      ((v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => c) → c = 0 := by
    intro v hv c hc
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, eq_smul_oneH1_of_ae_eq_const hb hc,
      map_smul, smul_eq_zero] at hv
    exact hv.resolve_right hT1
  obtain ⟨C, hC⟩ := exists_poincare_const_of_closed_subspace hUc hcpt
    (LinearMap.ker (T : HkU d 1 U hU →ₗ[ℝ] Γ)) T.isClosed_ker hV0
  refine ⟨max C 0, le_max_right _ _, fun v hv => ?_⟩
  have h := hC v hv
  have hE : dirichletEnergy v = ∑ i, ‖WkpU.derivtoLp v 1 le_rfl (fun _ => i)‖ ^ 2 := rfl
  rw [hE]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- **Existence and uniqueness for the mixed Dirichlet–Neumann problem.** For `U` bounded,
connected and open with compact embedding `H¹(U) ↪ L²(U)`, a bounded trace operator
`T : H¹(U) →L Γ` onto `C₁` with `T 1 ≠ 0` (`|C₁| > 0`), and `f ∈ L²(U)`, there is exactly one
`u ∈ V = ker T` with `∫_U Du·Dv = ∫_U f v` for all `v ∈ V`. -/
theorem existsUnique_mixedDNWeakSolution (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) {Γ : Type*} [NormedAddCommGroup Γ] [NormedSpace ℝ Γ]
    (T : HkU d 1 U hU →L[ℝ] Γ) (hT1 : T (oneH1 (hU := hU) hb) ≠ 0) (f : Lp ℝ 2 (μU d U)) :
    ∃! u : HkU d 1 U hU,
      IsMixedDNWeakSolution f (LinearMap.ker (T : HkU d 1 U hU →ₗ[ℝ] Γ)) u := by
  obtain ⟨Cp, hCp, hP⟩ := exists_poincare_const_of_ker_trace hb hUc hcpt T hT1
  exact existsUnique_mixedDNWeakSolution_of_poincare _ T.isClosed_ker hCp hP f

/-! ### The natural boundary condition for regular weak solutions (classical model) -/

section Classical

open Set Bornology GeneralizedDivergenceStandalone
open scoped RealInnerProductSpace

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- **The Neumann condition on `C₂` in the weak sense.** Let `Ω` be bounded open with `C¹`
boundary `∂Ω = C₁ ∪ C₂`, `u ∈ C²(Ω̄)` with `−Δu = f` in `Ω`, and `ψ ∈ C¹(Ω̄)` with `ψ = 0` on
`C₁`. If `u` satisfies the weak identity `∫_Ω ∇u·∇ψ = ∫_Ω f ψ`, then `∫_{C₂} ψ ∂_νu dS = 0`. -/
theorem boundary_integral_normalDeriv_eq_zero_of_weak_identity (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν) {C₁ C₂ : Set (EN m)}
    (hbd : frontier Ω = C₁ ∪ C₂) {u ψ f : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hψ : ContDiffOn ℝ 1 ψ O) (hf : ContinuousOn f O)
    (hpde : ∀ x ∈ Ω, -laplacian u x = f x) (hψC₁ : ∀ x ∈ C₁, ψ x = 0)
    (hweak : ∫ x in Ω, ⟪gradient u x, gradient ψ x⟫ = ∫ x in Ω, f x * ψ x) :
    ∫ x in C₂, ψ x * ⟪gradient u x, ν x⟫ ∂μHE[m] = 0 := by
  have hG := green_identity_drift (B := fun _ => (0 : EN m)) (c := fun _ => (0 : ℝ))
    (f := fun x => -f x) hm hΩ hb hC1 hO hΩO hν hu hψ continuousOn_const continuousOn_const
    hf.neg (fun x hx => by simp only [inner_zero_left, zero_mul, add_zero]; linarith [hpde x hx])
  have hint : ∫ x in Ω, (-f x - ⟪(fun _ => (0 : EN m)) x, gradient u x⟫ -
      (fun _ => (0 : ℝ)) x * u x) * ψ x = -∫ x in Ω, f x * ψ x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    simp only [inner_zero_left, sub_zero, zero_mul]
    ring
  rw [hint, hweak, add_neg_cancel] at hG
  have hC₂ : C₂ ⊆ frontier Ω := hbd ▸ subset_union_right
  have hsub : ∫ x in frontier Ω, ψ x * ⟪gradient u x, ν x⟫ ∂μHE[m] =
      ∫ x in C₂, ψ x * ⟪gradient u x, ν x⟫ ∂μHE[m] := by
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
