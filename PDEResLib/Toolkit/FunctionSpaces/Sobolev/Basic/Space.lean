import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Frobenius
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Sobolev spaces `W^{k,p}(Ω; F)`

This file bundles the predicate `PDEResLib.MemWkp` (`Sobolev/Basic/MemWkp.lean`) into Banach spaces.

## Main definitions

* `PDEResLib.Wkp μ Ω p k F`: the subspace `{u | MemWkp μ Ω p k u}` of `Lᵖ(Ω; F)`, a submodule of
  Mathlib's `Lp F p (μ.restrict Ω)`. It carries the `Lᵖ` norm.
* `PDEResLib.WkpSpace μ Ω p k F`: a type synonym (a one-field structure, as `WithLp`) for
  `Wkp μ Ω p k F`, with `toWkpSpace`/`ofWkpSpace`, carrying the **Sobolev norm**.
* `WkpSpace.derivLp j hj u`: the weak `j`-th differential `D^j u` (for `j ≤ k`), measured
  pointwise in the norm of `FrobeniusMultilinear E F j` (the Frobenius norm for Hilbert-valued
  `F`), as an element of `Lᵖ(Ω; FrobeniusMultilinear E F j)`.
* `WkpSpace.toPiLp`: the linear isometry `u ↦ (D^j u)_{j ≤ k}` into
  `PiLp p (fun j : Fin (k + 1) ↦ Lᵖ(Ω; FrobeniusMultilinear E F j))`; it defines the norm
  `‖u‖ = (Σ_{j ≤ k} ‖|D^j u|_F‖_{Lᵖ}ᵖ)^{1/p}` (`max_j ‖|D^j u|_F‖_{L^∞}` for `p = ∞`).
* `WkpSpace.toLpCLM 𝕜`: the inclusion `W^{k,p} → Lᵖ`, `WkpSpace.derivLpCLM 𝕜`: `u ↦ D^j u`, and
  `WkpSpace.inclusion 𝕜`: the inclusion `W^{k',p} → W^{k,p}` for `k ≤ k'`, all `𝕜`-linear
  continuous maps of norm at most `1` (`𝕜 = ℝ`, or `ℂ` for complex-valued functions).
* `WkpSpace.inclusionOfMemWkp`: the inclusion `W^{k,p}(Ω) → W^{j,q}(Ω)` for any orders and
  exponents, as a continuous linear map, given the inclusion of the function spaces (closed graph
  theorem, `PDEResLib.continuousLinearMapOfAEEq`).
* `WkpSpace.restrict`: the restriction `W^{k,p}(Ω; F) → W^{k,p}(Ω'; F)` to an open `Ω' ⊆ Ω`, a
  continuous linear map of norm at most `1` (`WkpSpace.restrictₗ`: as a linear map).
* `WkpSpace.equivOfOrderEq`: for `k = k'`, the isometry `W^{k,p} ≃ W^{k',p}` through the identity
  of `Lᵖ`.

## Main results

* `PDEResLib.tendsto_setIntegral_smul_of_tendsto_Lp`: pairings with continuous compactly supported
  functions are continuous on `Lᵖ(Ω)`, `1 ≤ p`; `PDEResLib.hasWeakFDeriv_zero_of_tendsto`: an `Lᵖ`
  limit of `W^{1,p}` functions whose differentials tend to `0` has zero weak differential.
* `PDEResLib.HasWeakFTaylorSeriesUpTo.exists_of_tendsto_Lp`: `Lᵖ` limits of weak differentials are
  weak differentials, also for a measure `ν` different from `μ`.
* `WkpSpace.instNormedAddCommGroup`, `instNormedSpace`: `W^{k,p}(Ω; F)` is a normed space.
* `WkpSpace.isClosed_range_toPiLp` and `WkpSpace.instCompleteSpace`: `W^{k,p}(Ω; F)` is
  a Banach space: limits in `Lᵖ` of weak differentials are weak differentials of the limit.
* `WkpSpace.instInnerProductSpace`, `WkpSpace.inner_def`: `H^k = W^{k,2}(Ω; F)` is a
  Hilbert space with `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫_F`.
* `WkpSpace.norm_eq_sum`, `norm_eq_iSup`, `norm_derivLp_le`, `norm_toLp_le`: the norm and its
  comparison with the `Lᵖ` norms of `u` and of its differentials; with the operator norms of the
  weak differentials, `WkpSpace.toReal_eLpNorm_le_norm` (`‖D^j u‖_{Lᵖ} ≤ ‖u‖`) and
  `WkpSpace.norm_le_sum_eLpNorm` (`‖w‖ ≤ Σ_j √(n^j) ‖D^j w‖_{Lᵖ}`, `n = dim E`), from
  `PiLp.norm_le_sum_norm` (the `ℓᵖ` norm is at most the `ℓ¹` norm).
* `WkpSpace.derivLp_sub`, `WkpSpace.continuous_derivLp`: `D^j` is linear and continuous.
* Restriction: `WkpSpace.coeFn_restrict`, `WkpSpace.norm_derivLp_restrictₗ_le`,
  `WkpSpace.norm_restrictₗ_le`, `WkpSpace.norm_restrict_le`.

## Implementation notes

* **Scalars.** `Module 𝕜`, `NormedSpace 𝕜` (any normed field `𝕜` acting on `F`, commuting with
  the real scalars) and `InnerProductSpace 𝕜` (`𝕜 = ℝ` or `ℂ`) are single generic instances; the
  real structure is the case `𝕜 = ℝ`. The continuous linear maps `toLpCLM`, `derivLpCLM`,
  `inclusion` take `𝕜` as their first explicit argument; lemmas are stated over `𝕜` (implicit).
  The inner product is also described over `𝕜` by `inner_eq_sum_integral_inner` (Frobenius inner
  product over `𝕜`) and over `ℝ` by `inner_def` (with `frobeniusInner`).
* Membership in `W^{k,p}` (the submodule `Wkp`) only needs a finite-dimensional normed `E` and a
  Banach space `F`. The bundled norm requires an inner product on `E` only: derivatives are
  measured in the norm of `FrobeniusMultilinear E F j`, the `ℓ²` norm of the values on tuples of
  vectors of `stdOrthonormalBasis ℝ E`. So `W^{k,p}(Ω; F)` is a Banach space for every Banach
  space `F`. For an inner-product space `F` this norm is the Frobenius (Hilbert–Schmidt) norm,
  independent of the basis, and `H^k = W^{k,2}` is a Hilbert space. With operator norms, `W^{k,2}`
  would not be a Hilbert space for `k ≥ 2`.
* The norm is induced by the injective linear map `toPiLp` (`NormedAddCommGroup.induced`), so
  `toPiLp` is an isometry by definition and the inner product for `p = 2` is the pulled-back
  inner product of `PiLp 2`.
* The differentials are the chosen ones, `weakIteratedFDeriv μ Ω j u`, which do not depend on `k`
  or `p`; hence `derivLp` commutes with the inclusions `W^{k',p} → W^{k,p}`.
* Completeness and the passage to the limit in the integration-by-parts identity use that `μ`
  is locally finite (e.g. an additive Haar measure) and `1 ≤ p`.
-/

open MeasureTheory TopologicalSpace Filter Topology Distributions
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The subspace `Wkp` of `Lᵖ` -/

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k k' : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ Ω p k F) in
/-- The **Sobolev space** `W^{k,p}(Ω; F)` as a subspace of `Lᵖ(Ω; F)`: the classes of functions
with weak differentials up to order `k` in `Lᵖ(Ω)`. It carries the `Lᵖ` norm; the Sobolev norm is
on `WkpSpace μ Ω p k F`. -/
def Wkp : Submodule ℝ (Lp F p (μ.restrict Ω)) where
  carrier := {u | MemWkp μ Ω p k u}
  add_mem' hu hv := (MemWkp.add hu hv).congr_ae (Lp.coeFn_add _ _).symm
  zero_mem' := memWkp_zero.congr_ae (Lp.coeFn_zero _ _ _).symm
  smul_mem' c _ hu := (hu.const_smul c).congr_ae (Lp.coeFn_smul _ _).symm

/-- An `L^p` function lies in the subspace `Wkp` exactly when it is in `W^{k,p}`. -/
theorem mem_Wkp_iff {u : Lp F p (μ.restrict Ω)} : u ∈ Wkp μ Ω p k F ↔ MemWkp μ Ω p k u :=
  Iff.rfl

/-- `W^{k',p} ⊆ W^{k,p}` for `k ≤ k'`. -/
theorem Wkp_anti (h : k ≤ k') : Wkp μ Ω p k' F ≤ Wkp μ Ω p k F :=
  fun _ hu ↦ MemWkp.of_le hu h

/-- `W^{0,p} = Lᵖ`. -/
theorem Wkp_zero : Wkp μ Ω p 0 F = ⊤ :=
  eq_top_iff.2 fun u _ ↦ memWkp_zero_iff.2 (Lp.memLp u)

/-- `Wkp` is closed under multiplication by scalars of any normed field `𝕜` acting on `F`
(commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued functions. -/
theorem smul_mem_Wkp {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) {u : Lp F p (μ.restrict Ω)} (hu : u ∈ Wkp μ Ω p k F) : c • u ∈ Wkp μ Ω p k F :=
  (MemWkp.const_smul c hu).congr_ae (Lp.coeFn_smul c u).symm

/-- The class in `Lᵖ` of a function in `W^{k,p}` belongs to `Wkp`. -/
theorem MemWkp.toLp_mem {f : E → F} (h : MemWkp μ Ω p k f) :
    h.memLp.toLp f ∈ Wkp μ Ω p k F :=
  h.congr_ae h.memLp.coeFn_toLp.symm

end Subspace

/-! ### A criterion for weak differentials -/

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {Ω : Opens E}

/-- Evaluation at `v` after a linear isometry equivalence `L : G₂ ≃ E →L[ℝ] G₁`, as a continuous
linear map. (Stated for general `G₁`, since elaborating it for spaces of multilinear maps
triggers an expensive unification of the two topologies on `E →L[ℝ] G₁`.) -/
private def evalCLM {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (L : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) (v : E) :
    G₂ →L[ℝ] G₁ :=
  (ContinuousLinearMap.apply ℝ G₁ v).comp (L : G₂ →L[ℝ] E →L[ℝ] G₁)

/-- A weak differential given through a linear isometry equivalence `L`: if `g` and `h` are
locally integrable on `Ω` and `∫_Ω (∂_v φ) • g = -∫_Ω φ • L (h ·) v` for all `v` and `φ`, then
`L ∘ h` is a weak differential of `g`. -/
private theorem hasWeakFDeriv_of_linearIsometryEquiv {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) {g : E → G₁} {h : E → G₂} (hg : LocallyIntegrableOn g Ω μ)
    (hh : LocallyIntegrableOn h Ω μ)
    (H : ∀ (v : E) (φ : 𝓓(Ω, ℝ)),
      ∫ x in Ω, fderiv ℝ φ x v • g x ∂μ = -∫ x in Ω, φ x • L (h x) v ∂μ) :
    HasWeakFDeriv μ Ω g (fun x ↦ L (h x)) :=
  ⟨(L : G₂ →L[ℝ] E →L[ℝ] G₁).locallyIntegrableOn_comp hh, fun v ↦
    ⟨hg, (evalCLM L v).locallyIntegrableOn_comp hh, H v⟩⟩


end Criterion

/-! ### Passing to the limit in `Lᵖ` against test functions -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E}
  {p : ℝ≥0∞} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [Fact (1 ≤ p)]

/-- **Continuity of the pairing with a test function**: if `h i → h₀` in `Lᵖ(Ω)` (`1 ≤ p`), then
`∫_Ω ψ • h i → ∫_Ω ψ • h₀` for every continuous compactly supported `ψ` (by Hölder's inequality
with the conjugate exponent). -/
theorem tendsto_setIntegral_smul_of_tendsto_Lp {ψ : E → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {ι : Type*} {l : Filter ι} {h : ι → Lp G p (μ.restrict Ω)}
    {h₀ : Lp G p (μ.restrict Ω)} (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i ↦ ∫ x in Ω, ψ x • h i x ∂μ) l (𝓝 (∫ x in Ω, ψ x • h₀ x ∂μ)) :=
  tendsto_integral_smul_of_tendsto_Lp (hψ.memLp_of_hasCompactSupport hψc) hh

/-- **Convergence for a smaller exponent**: on a finite measure space, convergence to `0` in `Lᵖ`
implies convergence to `0` in `L^q` for `q ≤ p`. -/
theorem tendsto_eLpNorm_zero_of_exponent_le {α G ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] [NormedAddCommGroup G] {l : Filter ι} {f : ι → α → G}
    (hf : ∀ i, AEStronglyMeasurable (f i) ν) {p q : ℝ≥0∞} (hqp : q ≤ p)
    (hlim : Tendsto (fun i ↦ eLpNorm (f i) p ν) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) q ν) l (𝓝 0) := by
  rcases eq_or_ne (ν Set.univ) 0 with hν | hν
  · simpa [Measure.measure_univ_eq_zero.1 hν] using tendsto_const_nhds
  exact tendsto_zero_of_le_const_mul (ENNReal.rpow_ne_top_of_ne_zero hν (measure_ne_top _ _)) hlim
    (.of_forall fun i ↦ (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (hf i)).trans_eq
      (mul_comm _ _))

/-- Convergence to `0` in `Lᵖ(S)`, `1 ≤ p`, implies convergence to `0` in `L¹(K)` for every
`K ⊆ S` of finite measure. -/
theorem tendsto_setLIntegral_enorm_of_tendsto_eLpNorm {α G ι : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup G] {l : Filter ι} {u : ι → α → G} {K S : Set α}
    (hK : ν K ≠ ∞) (hKS : K ⊆ S) (hu : ∀ i, AEStronglyMeasurable (u i) (ν.restrict S))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : Tendsto (fun i ↦ eLpNorm (u i) p (ν.restrict S)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x‖ₑ ∂ν) l (𝓝 0) := by
  have : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using hK.lt_top⟩
  have hle : ν.restrict K ≤ ν.restrict S := Measure.restrict_mono hKS le_rfl
  exact tendsto_nhds_bot_mono' (tendsto_eLpNorm_zero_of_exponent_le
    (fun i ↦ (hu i).mono_measure hle) hp (tendsto_eLpNorm_mono_measure hle h))
    fun _ ↦ lintegral_eNorm_le_eLpNorm_one

/-- **Closure of weak differentials in `Lᵖ`**, `1 ≤ p`: if `Dgₙ` is a weak differential of `gₙ` on
`Ω`, and `gₙ → f`, `Dgₙ → Df` in `Lᵖ(Ω)`, then `Df` is a weak differential of `f` on `Ω`. -/
theorem hasWeakFDeriv_of_tendsto_eLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : ℕ → E → F} {Dg : ℕ → E → E →L[ℝ] F} {f : E → F} {Df : E → E →L[ℝ] F}
    (hg : ∀ n, HasWeakFDeriv μ Ω (g n) (Dg n)) (hf : MemLp f p (μ.restrict Ω))
    (hDf : MemLp Df p (μ.restrict Ω))
    (hgf : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - f x) p (μ.restrict Ω)) atTop (𝓝 0))
    (hDg : Tendsto (fun n ↦ eLpNorm (fun x ↦ Dg n x - Df x) p (μ.restrict Ω)) atTop (𝓝 0)) :
    HasWeakFDeriv μ Ω f Df := by
  exact hasWeakFDeriv_of_tendsto_lintegral (locallyIntegrableOn_of_memLp_restrict hf Fact.out)
    (locallyIntegrableOn_of_memLp_restrict hDf Fact.out) fun K hKc hKΩ ↦
      ⟨Ω, g, Dg, hKΩ, .of_forall hg,
        tendsto_setLIntegral_enorm_of_tendsto_eLpNorm hKc.measure_lt_top.ne hKΩ
          (fun n ↦ ((hg n).hasWeakLineDeriv 0).locallyIntegrableOn.aestronglyMeasurable.sub
            hf.aestronglyMeasurable) Fact.out hgf,
        tendsto_setLIntegral_enorm_of_tendsto_eLpNorm hKc.measure_lt_top.ne hKΩ
          (fun n ↦ (hg n).1.aestronglyMeasurable.sub hDf.aestronglyMeasurable) Fact.out hDg⟩

/-- **Limits with vanishing differentials**: if `gₙ ∈ W^{1,p}(Ω; F)`, `1 ≤ p`, converge in
`Lᵖ(Ω; F)` to `a` and `‖Dgₙ‖_{Lᵖ(Ω)} → 0`, then `a` has zero weak differential on `Ω`. -/
theorem hasWeakFDeriv_zero_of_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : ℕ → E → F}
    (hg : ∀ n, MemWkp μ Ω p 1 (g n)) {a : Lp F p (μ.restrict Ω)}
    (hga : Tendsto (fun n ↦ (hg n).memLp.toLp (g n)) atTop (𝓝 a))
    (hDg : Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω 1 (g n)) p (μ.restrict Ω)) atTop
      (𝓝 0)) :
    HasWeakFDeriv μ Ω a 0 := by
  refine hasWeakFDeriv_of_tendsto_eLpNorm (fun n ↦ (hg n).hasWeakFDeriv_weakFDeriv le_rfl)
    (Lp.memLp a) (MemLp.zero (ε := E →L[ℝ] F)) ?_ (by simpa [eLpNorm_weakFDeriv] using hDg)
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hga).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(hg n).memLp.coeFn_toLp] with x hx
  simp [hx]

end Limits

section ClosedGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Limits of weak differentials in `Lᵖ(ν)`**: let `P n j` be the weak differentials of `u n` on
`Ω` with respect to `μ`, and let `P n j → G j` in `Lᵖ(ν)` for all `j ≤ k`. Then the `G j` are the
weak differentials of a function `f`. The measure `ν` may differ from `μ`: it suffices that `Lᵖ(ν)`
functions are locally integrable on `Ω` with respect to `μ` (`hloc`), and that the integrals
`∫_Ω ψ • g dμ` against test functions are integrals `∫ χ • g dν` with `χ ∈ L^{p'}(ν)` (`hpair`). -/
theorem HasWeakFTaylorSeriesUpTo.exists_of_tendsto_Lp [Fact (1 ≤ p)] {ν : Measure E}
    {u : ℕ → E → F} {P : ℕ → ∀ j : ℕ, E → E [×j]→L[ℝ] F}
    (hu : ∀ n, HasWeakFTaylorSeriesUpTo μ Ω k (u n) (P n))
    {U : ℕ → ∀ j : Fin (k + 1), Lp (FrobeniusMultilinear E F j) p ν}
    (hU : ∀ n j, U n j =ᵐ[ν] fun x ↦ FrobeniusMultilinear.toFrobenius (P n j x))
    {G : ∀ j : Fin (k + 1), Lp (FrobeniusMultilinear E F j) p ν}
    (hlim : ∀ j, Tendsto (fun n ↦ U n j) atTop (𝓝 (G j)))
    (hloc : ∀ {j : ℕ} {g : E → E [×j]→L[ℝ] F}, MemLp g p ν → LocallyIntegrableOn g Ω μ)
    (hpair : ∀ {j : ℕ} {ψ : E → ℝ}, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∃ χ : E → ℝ, MemLp χ p.conjExponent ν ∧
        ∀ g : E → E [×j]→L[ℝ] F, ∫ x in Ω, ψ x • g x ∂μ = ∫ x, χ x • g x ∂ν) :
    ∃ (f : E → F) (D : ∀ j : ℕ, E → E [×j]→L[ℝ] F), HasWeakFTaylorSeriesUpTo μ Ω k f D ∧
      (∀ j ≤ k, MemLp (D j) p ν) ∧
      ∀ j : Fin (k + 1), ∀ x, FrobeniusMultilinear.toFrobenius (D j x) = G j x := by
  let A : ∀ j : ℕ, FrobeniusMultilinear E F j →L[ℝ] E [×j]→L[ℝ] F := fun j ↦
    (FrobeniusMultilinear.continuousLinearEquiv E F j : _ →L[ℝ] _)
  let D : (j : ℕ) → E → E [×j]→L[ℝ] F := fun j x ↦
    if hj : j < k + 1 then A j (G ⟨j, hj⟩ x) else 0
  have hD_eq : ∀ j (hj : j < k + 1), D j = fun x ↦ A j (G ⟨j, hj⟩ x) :=
    fun j hj ↦ funext fun x ↦ dite_eq_left hj
  have hDp : ∀ j ≤ k, MemLp (D j) p ν := fun j hj ↦ by
    rw [hD_eq j (Nat.lt_succ_of_le hj)]
    exact (A j).comp_memLp (G ⟨j, Nat.lt_succ_of_le hj⟩)
  have hDloc : ∀ j ≤ k, LocallyIntegrableOn (D j) Ω μ := fun j hj ↦ hloc (hDp j hj)
  -- passing to the limit in `∫_Ω ψ • C (D^i u_n)`
  have key : ∀ (j i : ℕ) (hi : i < k + 1)
      (C : FrobeniusMultilinear E F i →L[ℝ] E [×j]→L[ℝ] F) {ψ : E → ℝ}, Continuous ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ω → Tendsto (fun n ↦ ∫ x in Ω, ψ x •
        C (FrobeniusMultilinear.toFrobenius (P n i x)) ∂μ) atTop
        (𝓝 (∫ x in Ω, ψ x • C (G ⟨i, hi⟩ x) ∂μ)) := by
    intro j i hi C ψ hψ hψc hψΩ
    obtain ⟨χ, hχ, he⟩ := hpair (j := j) hψ hψc hψΩ
    have hC : Tendsto (fun n ↦ C.compLp (U n ⟨i, hi⟩)) atTop (𝓝 (C.compLp (G ⟨i, hi⟩))) :=
      ((C.compLpL p ν).continuous.tendsto _).comp (hlim ⟨i, hi⟩)
    rw [he, ← integral_congr_ae ((C.coeFn_compLp (G ⟨i, hi⟩)).mono fun x hx ↦
      congrArg (χ x • ·) hx)]
    refine (tendsto_integral_smul_of_tendsto_Lp hχ hC).congr fun n ↦ ?_
    rw [he]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_compLp (U n ⟨i, hi⟩), hU n ⟨i, hi⟩] with x h1 h2
    rw [h1, h2]
  refine ⟨fun x ↦ continuousMultilinearCurryFin0 ℝ E F (D 0 x), D,
    ⟨fun x ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply _).symm, fun j hj ↦
      hasWeakFDeriv_of_linearIsometryEquiv _ (hDloc j hj.le) (hDloc (j + 1) hj) fun v φ ↦ ?_⟩,
    hDp, fun j x ↦ by rw [hD_eq j j.isLt]; rfl⟩
  have hL := key j j (by omega) (A j) ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const) (φ.hasCompactSupport.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans φ.tsupport_subset)
  have hR := (key j (j + 1) (by omega)
    ((evalCLM (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F) v).comp
      (A (j + 1))) φ.continuous φ.hasCompactSupport φ.tsupport_subset).neg
  rw [hD_eq j (by omega), hD_eq (j + 1) (by omega)]
  refine tendsto_nhds_unique (hL.congr fun n ↦ ?_) hR
  exact ((hu n).hasWeakFDeriv hj).hasWeakLineDeriv v |>.setIntegral_fderiv_smul_eq φ

end ClosedGraph

/-! ### `ℓᵖ` and `ℓ¹` norms -/

/-- The norm of `PiLp p` (`1 ≤ p`) is at most the `ℓ¹` norm. -/
theorem _root_.PiLp.norm_le_sum_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)] (x : PiLp p β) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  have hx : x = ∑ i, PiLp.single p i (x i) := by
    ext j
    simp [Finset.sum_apply]
  simpa [← hx, PiLp.norm_single] using norm_sum_le Finset.univ fun i ↦ PiLp.single p i (x i)

/-- The norm of `PiLp p` (`1 ≤ p`) is monotone in the norms of the components. -/
theorem _root_.PiLp.norm_le_norm_of_forall_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {β γ : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)] [∀ i, SeminormedAddCommGroup (γ i)]
    {f : PiLp p β} {g : PiLp p γ} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : ‖f‖ ≤ ‖g‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact Real.iSup_le (fun i ↦ (h i).trans (PiLp.norm_apply_le g i)) (norm_nonneg _)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h i) hp0.le)
      (by positivity)

/-! ### The bundled Sobolev space -/

/-- The **Sobolev space** `W^{k,p}(Ω; F)` with its Sobolev norm: a type synonym (a one-field
structure, as `WithLp`) for the subspace `Wkp μ Ω p k F` of `Lᵖ(Ω; F)`. Elements are built with
`WkpSpace.toWkpSpace` and unpacked with `WkpSpace.ofWkpSpace`.

The normed structure (for an inner-product space `E`, any Banach space `F`, and `1 ≤ p`) is
`‖u‖ = (Σ_{j ≤ k} ‖|D^j u|_F‖_{Lᵖ}ᵖ)^{1/p}`, with the norm `|·|_F` of
`FrobeniusMultilinear E F j`; for `p = 2` and an inner-product space `F` it is a Hilbert space. -/
structure WkpSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (k : ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] where
  /-- View an element of `Wkp μ Ω p k F` as an element of the Sobolev space. -/
  toWkpSpace ::
  /-- The element of `Wkp μ Ω p k F ⊆ Lᵖ(Ω; F)` underlying an element of the Sobolev space. -/
  ofWkpSpace : Wkp μ Ω p k F

namespace WkpSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ Ω p k F) in
/-- `WkpSpace.ofWkpSpace` and `WkpSpace.toWkpSpace` as an equivalence. -/
@[simps]
protected def equiv : WkpSpace μ Ω p k F ≃ Wkp μ Ω p k F where
  toFun := ofWkpSpace
  invFun := toWkpSpace
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive commutative group structure on `WkpSpace μ Ω p k F`. -/
instance instAddCommGroup : AddCommGroup (WkpSpace μ Ω p k F) :=
  (WkpSpace.equiv μ Ω p k F).addCommGroup

/-- The module structure over any normed field `𝕜` acting on `F` (commuting with the real
scalars), on the underlying classes in `Lᵖ`: for `𝕜 = ℝ` the real vector space structure of the
submodule `Wkp`, for `ℂ`-valued functions the complex one. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    Module 𝕜 (WkpSpace μ Ω p k F) :=
  letI : SMul 𝕜 (WkpSpace μ Ω p k F) :=
    ⟨fun c u ↦ toWkpSpace ⟨c • (u.ofWkpSpace : Lp F p (μ.restrict Ω)),
      smul_mem_Wkp c u.ofWkpSpace.property⟩⟩
  fast_instance% Function.Injective.module 𝕜
    { toFun := fun u : WkpSpace μ Ω p k F ↦ (u.ofWkpSpace : Lp F p (μ.restrict Ω))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun u v h ↦ by exact congrArg toWkpSpace (Subtype.ext h)) fun _ _ ↦ rfl

/-- The successive scalar actions of `R` and `𝕜` are compatible with scalar multiplication on
`WkpSpace μ Ω p k F`. -/
instance instIsScalarTower {R 𝕜 : Type*} [NormedField R] [NormedField 𝕜] [NormedSpace R F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ R F] [SMulCommClass ℝ 𝕜 F] [SMul R 𝕜]
    [IsScalarTower R 𝕜 F] : IsScalarTower R 𝕜 (WkpSpace μ Ω p k F) :=
  ⟨fun c d u ↦ congrArg toWkpSpace (Subtype.ext (smul_assoc c d
    (u.ofWkpSpace : Lp F p (μ.restrict Ω))))⟩

/-- `(toWkpSpace u).ofWkpSpace` equals `u`. -/
@[simp]
theorem ofWkpSpace_toWkpSpace (u : Wkp μ Ω p k F) : (toWkpSpace u).ofWkpSpace = u := rfl

/-- `toWkpSpace u.ofWkpSpace` equals `u`. -/
@[simp]
theorem toWkpSpace_ofWkpSpace (u : WkpSpace μ Ω p k F) : toWkpSpace u.ofWkpSpace = u := rfl

/-- The class in `Lᵖ(Ω; F)` of an element of the Sobolev space. -/
def toLp (u : WkpSpace μ Ω p k F) : Lp F p (μ.restrict Ω) :=
  u.ofWkpSpace

/-- An element of the Sobolev space is applied as a function. -/
instance : CoeFun (WkpSpace μ Ω p k F) (fun _ ↦ E → F) :=
  ⟨fun u ↦ u.toLp⟩

/-- `(u : E → F)` equals `u.toLp`. -/
@[nolint synTaut]
theorem coeFn_def (u : WkpSpace μ Ω p k F) : (u : E → F) = u.toLp := rfl

/-- `(toLp : WkpSpace μ Ω p k F → _)` is injective. -/
theorem toLp_injective : Function.Injective (toLp : WkpSpace μ Ω p k F → _) :=
  fun u v h ↦ by simpa using congrArg toWkpSpace (Subtype.ext h)

/-- If `u.toLp = v.toLp`, then `u` equals `v`. -/
@[ext]
theorem ext {u v : WkpSpace μ Ω p k F} (h : u.toLp = v.toLp) : u = v :=
  toLp_injective h

/-- An element of the Sobolev space is a Sobolev function. -/
theorem memWkp (u : WkpSpace μ Ω p k F) : MemWkp μ Ω p k u :=
  u.ofWkpSpace.property

/-- `(0 : WkpSpace μ Ω p k F).toLp` vanishes. -/
@[simp] theorem toLp_zero : (0 : WkpSpace μ Ω p k F).toLp = 0 := rfl

/-- `(u + v).toLp` equals `u.toLp + v.toLp`. -/
@[simp]
theorem toLp_add (u v : WkpSpace μ Ω p k F) : (u + v).toLp = u.toLp + v.toLp := rfl

/-- `(-u).toLp` equals `-u.toLp`. -/
@[simp] theorem toLp_neg (u : WkpSpace μ Ω p k F) : (-u).toLp = -u.toLp := rfl

/-- `(u - v).toLp` equals `u.toLp - v.toLp`. -/
@[simp]
theorem toLp_sub (u v : WkpSpace μ Ω p k F) : (u - v).toLp = u.toLp - v.toLp := rfl

/-- `toLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
@[simp]
theorem toLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (u : WkpSpace μ Ω p k F) : (c • u).toLp = c • u.toLp := rfl

variable (μ Ω p k F) in
/-- `WkpSpace.toLp` as a linear map. -/
@[simps]
def toLpₗ : WkpSpace μ Ω p k F →ₗ[ℝ] Lp F p (μ.restrict Ω) where
  toFun := toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of the Sobolev space built from a Sobolev function. -/
def ofMemWkp {f : E → F} (h : MemWkp μ Ω p k f) : WkpSpace μ Ω p k F :=
  toWkpSpace ⟨h.memLp.toLp f, h.toLp_mem⟩

/-- If `MemWkp μ Ω p k f`, then `(ofMemWkp h : E → F)` agrees with `f` almost everywhere with
respect to `μ.restrict Ω`. -/
theorem coeFn_ofMemWkp {f : E → F} (h : MemWkp μ Ω p k f) :
    (ofMemWkp h : E → F) =ᵐ[μ.restrict Ω] f :=
  h.memLp.coeFn_toLp

/-- If `f = g + h` a.e., then the element of `W^{k,p}(Ω; F)` built from
`f` is the sum of those built from `g` and `h`. -/
theorem ofMemWkp_eq_add {f g h : E → F} (hf : MemWkp μ Ω p k f) (hg : MemWkp μ Ω p k g)
    (hh : MemWkp μ Ω p k h) (e : f =ᵐ[μ.restrict Ω] g + h) :
    ofMemWkp hf = ofMemWkp hg + ofMemWkp hh :=
  ext (((MemLp.toLp_eq_toLp_iff hf.memLp _).2 e).trans (MemLp.toLp_add hg.memLp hh.memLp))

/-- If `f = c • g` a.e., then the element of `W^{k,p}(Ω; F)` built from
`f` is `c` times the one built from `g`. -/
theorem ofMemWkp_eq_smul {f g : E → F} {c : ℝ} (hf : MemWkp μ Ω p k f)
    (hg : MemWkp μ Ω p k g) (e : f =ᵐ[μ.restrict Ω] c • g) :
    ofMemWkp hf = c • ofMemWkp hg :=
  ext (((MemLp.toLp_eq_toLp_iff hf.memLp _).2 e).trans (MemLp.toLp_const_smul c hg.memLp))

/-- The representative of a sum is a.e. the sum of the representatives. -/
theorem coeFn_add (u v : WkpSpace μ Ω p k F) :
    ((u + v : WkpSpace μ Ω p k F) : E → F) =ᵐ[μ.restrict Ω] ⇑u + ⇑v :=
  Lp.coeFn_add u.toLp v.toLp

/-- The representative of a scalar multiple is a.e. the scalar multiple of the representative. -/
theorem coeFn_smul (c : ℝ) (u : WkpSpace μ Ω p k F) :
    ((c • u : WkpSpace μ Ω p k F) : E → F) =ᵐ[μ.restrict Ω] c • ⇑u :=
  Lp.coeFn_smul c u.toLp

variable (μ Ω p F) in
/-- The inclusion `W^{k',p} → W^{k,p}` for `k ≤ k'`, as a linear map. See
`WkpSpace.inclusion` for the continuous linear map. -/
def inclusionₗ {k' : ℕ} (h : k ≤ k') : WkpSpace μ Ω p k' F →ₗ[ℝ] WkpSpace μ Ω p k F where
  toFun u := toWkpSpace ⟨u.toLp, Wkp_anti h u.ofWkpSpace.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `k ≤ k'`, then `(inclusionₗ μ Ω p F h u).toLp` equals `u.toLp`. -/
@[simp]
theorem toLp_inclusionₗ {k' : ℕ} (h : k ≤ k') (u : WkpSpace μ Ω p k' F) :
    (inclusionₗ μ Ω p F h u).toLp = u.toLp := rfl

end Algebraic

/-! ### The weak differentials as elements of `Lᵖ` -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The weak differentials of `u ∈ W^{k,p}` up to order `k`, with values in
`FrobeniusMultilinear E F j`, are in `Lᵖ(Ω)`. -/
theorem memLp_toFrobenius_weakIteratedFDeriv (u : WkpSpace μ Ω p k F) {j : ℕ} (hj : j ≤ k) :
    MemLp (fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)) p
      (μ.restrict Ω) :=
  ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm :
    (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j).comp_memLp'
      (u.memWkp.memLp_weakIteratedFDeriv hj)

/-- The weak `j`-th differential `D^j u` of `u ∈ W^{k,p}` (`j ≤ k`), measured pointwise in the
norm of `FrobeniusMultilinear E F j`, as an element of `Lᵖ(Ω; FrobeniusMultilinear E F j)`. -/
def derivLp (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k F) :
    Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω) :=
  (u.memLp_toFrobenius_weakIteratedFDeriv hj).toLp _

/-- If `j ≤ k`, then `(derivLp j hj u : E → FrobeniusMultilinear E F j)` agrees with the map `fun
x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)` almost everywhere with
respect to `μ.restrict Ω`. -/
theorem coeFn_derivLp (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k F) :
    (derivLp j hj u : E → FrobeniusMultilinear E F j) =ᵐ[μ.restrict Ω]
      fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x) :=
  MemLp.coeFn_toLp _

/-- The `Lᵖ` (extended) norm of `D^j u`, measured pointwise in the norm of
`FrobeniusMultilinear E F j`. -/
theorem enorm_derivLp (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k F) :
    ‖derivLp j hj u‖ₑ = eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius
      (weakIteratedFDeriv μ Ω j u x)) p (μ.restrict Ω) := by
  simpa [Lp.eNorm_def] using eLpNorm_congr_ae (coeFn_derivLp j hj u)

/-- `‖D^j u‖_{Lᵖ(Ω)}` in the operator norm is at most the same norm with the pointwise norm of
`FrobeniusMultilinear E F j`. -/
theorem eLpNorm_weakIteratedFDeriv_le_enorm_derivLp (u : WkpSpace μ Ω p k F) {j : ℕ}
    (hj : j ≤ k) : eLpNorm (weakIteratedFDeriv μ Ω j u) p (μ.restrict Ω) ≤ ‖derivLp j hj u‖ₑ := by
  rw [enorm_derivLp]
  exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable fun x ↦
    FrobeniusMultilinear.norm_le_norm_toFrobenius _

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- If `g ∈ Lᵖ(ν; FrobeniusMultilinear E F j)` is a.e. the multilinear map `D ∈ Lᵖ(ν)`, then
`‖g‖ ≤ √(n^j) ‖D‖_{Lᵖ(ν)}`, with the operator norm of `D` and `n = dim E`. -/
theorem norm_le_sqrt_finrank_pow_mul_of_ae_eq {α : Type*} {m : MeasurableSpace α} {ν : Measure α}
    {j : ℕ} {D : α → E [×j]→L[ℝ] F} (hD : MemLp D p ν) {g : Lp (FrobeniusMultilinear E F j) p ν}
    (hg : g =ᵐ[ν] fun x ↦ FrobeniusMultilinear.toFrobenius (D x)) :
    ‖g‖ ≤ √((Module.finrank ℝ E : ℝ) ^ j) * (eLpNorm D p ν).toReal := by
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable g) (hg.mono fun x hx ↦ by
      rw [hx]; exact FrobeniusMultilinear.norm_toFrobenius_le _) p)

omit [BorelSpace E] in
/-- The order-`0` weak differential has the `Lᵖ` norm of the function. -/
theorem _root_.PDEResLib.eLpNorm_toFrobenius_weakIteratedFDeriv_zero {ν : Measure E} (f : E → F) :
    eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 0 f x)) p ν =
      eLpNorm f p ν := by
  rw [weakIteratedFDeriv_zero]
  exact eLpNorm_congr_norm_ae_of_iff
    (FrobeniusMultilinear.aestronglyMeasurable_toFrobenius_iff.trans (continuousMultilinearCurryFin0
      ℝ E F).symm.toHomeomorph.isEmbedding.aestronglyMeasurable_comp_iff)
    (Eventually.of_forall fun x ↦
      FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin0_symm _)

/-- `D^0 u` is `u`. -/
theorem norm_derivLp_zero (u : WkpSpace μ Ω p k F) :
    ‖derivLp 0 (Nat.zero_le k) u‖ = ‖u.toLp‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_derivLp 0 _ u)]
  exact congrArg _ (eLpNorm_toFrobenius_weakIteratedFDeriv_zero _)

/-- If `j ≤ k`, then `derivLp j hj` preserves addition. -/
theorem derivLp_add (j : ℕ) (hj : j ≤ k) (u v : WkpSpace μ Ω p k F) :
    derivLp j hj (u + v) = derivLp j hj u + derivLp j hj v := by
  refine (MemLp.toLp_congr _ ((u.memLp_toFrobenius_weakIteratedFDeriv hj).add
    (v.memLp_toFrobenius_weakIteratedFDeriv hj)) ?_).trans (MemLp.toLp_add _ _)
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_add u v),
    u.memWkp.weakIteratedFDeriv_add v.memWkp hj] with x h1 h2
  exact congrArg FrobeniusMultilinear.toFrobenius (h1.trans h2)

/-- `D^j (c • u) = c • D^j u` in `Lᵖ(Ω)`, for scalars of any normed field `𝕜` acting on `F`
(commuting with the real scalars). -/
theorem derivLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (j : ℕ) (hj : j ≤ k) (c : 𝕜) (u : WkpSpace μ Ω p k F) :
    derivLp j hj (c • u) = c • derivLp j hj u := by
  refine (MemLp.toLp_congr _ ((u.memLp_toFrobenius_weakIteratedFDeriv hj).const_smul c) ?_).trans
    (MemLp.toLp_const_smul c _)
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (Lp.coeFn_smul c u.toLp),
    u.memWkp.weakIteratedFDeriv_const_smul c hj] with x h1 h2
  exact congrArg FrobeniusMultilinear.toFrobenius (h1.trans h2)

variable (μ Ω p k F) in
/-- `WkpSpace.derivLp` as a linear map. -/
@[simps]
def derivLpₗ (j : ℕ) (hj : j ≤ k) :
    WkpSpace μ Ω p k F →ₗ[ℝ] Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω) where
  toFun := derivLp j hj
  map_add' := derivLp_add j hj
  map_smul' := derivLp_smul j hj

/-- `D^j (u - v) = D^j u - D^j v` in `Lᵖ(Ω)`. -/
theorem derivLp_sub (j : ℕ) (hj : j ≤ k) (u v : WkpSpace μ Ω p k F) :
    (u - v).derivLp j hj = u.derivLp j hj - v.derivLp j hj :=
  (derivLpₗ μ Ω p k F j hj).map_sub u v

variable (μ Ω p k F) in
/-- The weak differentials `(D^j u)_{j ≤ k}` of `u ∈ W^{k,p}`, measured pointwise in the
norm of `FrobeniusMultilinear`, as a linear map into
`PiLp p (fun j ↦ Lᵖ(Ω; FrobeniusMultilinear E F j))`. It defines the Sobolev norm and is an
isometry (`WkpSpace.toPiLpₗᵢ`). -/
def toPiLp : WkpSpace μ Ω p k F →ₗ[ℝ]
    PiLp p (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)) :=
  (WithLp.linearEquiv p ℝ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun j : Fin (k + 1) ↦ derivLpₗ μ Ω p k F j (Nat.lt_succ_iff.1 j.isLt)

/-- `toPiLp μ Ω p k F u j` equals `derivLp j (Nat.lt_succ_iff.1 j.2) u`. -/
@[simp]
theorem toPiLp_apply (u : WkpSpace μ Ω p k F) (j : Fin (k + 1)) :
    toPiLp μ Ω p k F u j = derivLp j (Nat.lt_succ_iff.1 j.isLt) u := rfl

/-- `toPiLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
theorem toPiLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (u : WkpSpace μ Ω p k F) : toPiLp μ Ω p k F (c • u) = c • toPiLp μ Ω p k F u :=
  WithLp.ofLp_injective p <| funext fun j ↦ by
    exact derivLp_smul j (Nat.lt_succ_iff.1 j.isLt) c u

/-- If `D^j u = 0` in `Lᵖ(Ω)`, then the weak differential `D^j u` vanishes a.e. on `Ω`. -/
theorem ae_weakIteratedFDeriv_eq_zero_of_derivLp_eq_zero {j : ℕ} {hj : j ≤ k}
    {u : WkpSpace μ Ω p k F} (hu : derivLp j hj u = 0) :
    ∀ᵐ x ∂μ.restrict Ω, weakIteratedFDeriv μ Ω j u x = 0 := by
  filter_upwards [coeFn_derivLp j hj u, Lp.coeFn_zero (FrobeniusMultilinear E F j) p
    (μ.restrict Ω)] with x h1 h2
  rw [hu, h2] at h1
  exact (congrArg FrobeniusMultilinear.ofFrobenius h1).symm

/-- `toPiLp` is injective, since its order-`0` component determines `u`. -/
theorem toPiLp_injective : Function.Injective (toPiLp μ Ω p k F) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ext (Lp.ext ?_)
  filter_upwards [ae_weakIteratedFDeriv_eq_zero_of_derivLp_eq_zero (hj := Nat.zero_le k)
    (congrArg (fun G ↦ G ⟨0, Nat.succ_pos k⟩) hu), Lp.coeFn_zero F p (μ.restrict Ω)] with x h1 h2
  rw [toLp_zero, h2]
  simpa [weakIteratedFDeriv_zero_apply, coeFn_def] using DFunLike.congr_fun h1 0

variable [Fact (1 ≤ p)]

/-- The **Sobolev norm** on `W^{k,p}(Ω; F)`, induced by `WkpSpace.toPiLp`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WkpSpace μ Ω p k F) :=
  NormedAddCommGroup.induced _ _ (toPiLp μ Ω p k F) toPiLp_injective

/-- The norm of `u` equals the norm of `toPiLp μ Ω p k F u`. -/
theorem norm_def (u : WkpSpace μ Ω p k F) : ‖u‖ = ‖toPiLp μ Ω p k F u‖ := rfl

/-- The normed space structure over any normed field `𝕜` acting on `F` (commuting with the real
scalars): `toPiLp` commutes with the scalars of `𝕜` (`toPiLp_smul`). For `𝕜 = ℝ` this is the
structure induced by `toPiLp` (`NormedSpace.induced`). -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    NormedSpace 𝕜 (WkpSpace μ Ω p k F) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toPiLp_smul]
    exact norm_smul_le c _

variable (μ Ω p k F) in
/-- `WkpSpace.toPiLp` as a linear isometry. -/
def toPiLpₗᵢ : WkpSpace μ Ω p k F →ₗᵢ[ℝ]
    PiLp p (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)) where
  toLinearMap := toPiLp μ Ω p k F
  norm_map' _ := rfl

/-- The underlying function of `toPiLpₗᵢ μ Ω p k F` equals `toPiLp μ Ω p k F`. -/
@[simp]
theorem coe_toPiLpₗᵢ : ⇑(toPiLpₗᵢ μ Ω p k F) = toPiLp μ Ω p k F := rfl

/-- The Sobolev norm for `p < ∞`: `‖u‖ = (Σ_{j ≤ k} ‖D^j u‖_{Lᵖ}ᵖ)^{1/p}`. -/
theorem norm_eq_sum (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ‖u‖ = (∑ j : Fin (k + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u‖ ^ p.toReal) ^
      (1 / p.toReal) := by
  simp [norm_def, PiLp.norm_eq_sum (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp)]

/-- The squared norm of `W^{k,2}(Ω; F)`: `‖u‖² = Σ_{j ≤ k} ‖D^j u‖²_{L²}`. -/
theorem norm_sq_eq_sum (u : WkpSpace μ Ω 2 k F) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u‖ ^ 2 := by
  simp [norm_def, PiLp.norm_sq_eq_of_L2]

/-- The Sobolev norm for `p = ∞`: `‖u‖ = max_{j ≤ k} ‖D^j u‖_{L^∞}`. -/
theorem norm_eq_iSup (u : WkpSpace μ Ω ∞ k F) :
    ‖u‖ = ⨆ j : Fin (k + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u‖ := rfl

/-- `‖D^j u‖_{Lᵖ} ≤ ‖u‖_{W^{k,p}}`. -/
theorem norm_derivLp_le (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k F) :
    ‖derivLp j hj u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le (toPiLp μ Ω p k F u) ⟨j, Nat.lt_succ_of_le hj⟩

/-- `‖u‖_{Lᵖ} ≤ ‖u‖_{W^{k,p}}`. -/
theorem norm_toLp_le (u : WkpSpace μ Ω p k F) : ‖u.toLp‖ ≤ ‖u‖ :=
  (norm_derivLp_zero u).symm.trans_le (norm_derivLp_le 0 _ u)

/-! ### The inclusion `W^{k',p} → W^{k,p}` -/

section Inclusion

variable {k' : ℕ}

omit [Fact (1 ≤ p)] in
/-- The weak differentials do not depend on the order of the Sobolev space. -/
theorem derivLp_inclusionₗ (h : k ≤ k') (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k' F) :
    derivLp j hj (inclusionₗ μ Ω p F h u) = derivLp j (hj.trans h) u := rfl

/-- The inclusion `W^{k',p} → W^{k,p}` does not increase the norm. -/
theorem norm_inclusionₗ_le (h : k ≤ k') (u : WkpSpace μ Ω p k' F) :
    ‖inclusionₗ μ Ω p F h u‖ ≤ ‖u‖ :=
  norm_toLp_comp_le_of_injective (Fin.castLE_injective (Nat.succ_le_succ h)) (toPiLp μ Ω p k' F u)

end Inclusion

/-! ### Completeness -/

section Complete

variable [IsLocallyFiniteMeasure μ]

/-- **Closedness of the graph of the weak differentials**: the range of `toPiLp` is closed. If
`D^j u_n → G_j` in `Lᵖ` for all `j ≤ k`, then `G_{j+1}` is the weak differential of `G_j`
(pass to the limit in the integration-by-parts identity, using Hölder's inequality against test
functions), so `(G_j)_j` is the family of weak differentials of the limit of `u_n`. -/
theorem isClosed_range_toPiLp : IsClosed (Set.range (toPiLp μ Ω p k F)) := by
  refine IsSeqClosed.isClosed fun w G hw hlim ↦ ?_
  choose u hu using hw
  obtain ⟨f, D, hD, hDp, hDG⟩ := HasWeakFTaylorSeriesUpTo.exists_of_tendsto_Lp (μ := μ)
    (Ω := Ω) (ν := μ.restrict Ω)
    (fun n ↦ (u n).memWkp.hasWeakFTaylorSeriesUpTo) (U := fun n j ↦ toPiLp μ Ω p k F (u n) j)
    (fun n j ↦ coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) (u n)) (G := fun j ↦ G j)
    (fun j ↦ (((PiLp.continuous_apply p _ j).tendsto G).comp hlim).congr
      fun n ↦ by simp only [Function.comp_apply, hu n])
    (fun hg ↦ locallyIntegrableOn_of_memLp_restrict hg Fact.out)
    fun hψ hψc _ ↦ ⟨_, hψ.memLp_of_hasCompactSupport hψc, fun _ ↦ rfl⟩
  have hf : MemWkp μ Ω p k f := memWkp_iff.2 ⟨D, hD, hDp⟩
  refine ⟨ofMemWkp hf, PiLp.ext fun j ↦ Lp.ext ?_⟩
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  filter_upwards [coeFn_derivLp j hj (ofMemWkp hf),
    weakIteratedFDeriv_congr_ae (j := j) (coeFn_ofMemWkp hf),
    hD.weakIteratedFDeriv_ae_eq hj] with x h1 h2 h3
  rw [toPiLp_apply, h1, h2, h3, hDG]

/-- **Completeness**: `W^{k,p}(Ω; F)` is a Banach space for `1 ≤ p` and a locally finite measure
`μ` (e.g. an additive Haar measure). -/
instance instCompleteSpace : CompleteSpace (WkpSpace μ Ω p k F) :=
  (completeSpace_iff_isComplete_range (toPiLpₗᵢ μ Ω p k F).isometry.isUniformInducing).2
    isClosed_range_toPiLp.isComplete

end Complete

end Normed

/-! ### `H^k` is a Hilbert space -/

section InnerProductScalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- `H^k(Ω; F) = W^{k,2}(Ω; F)` is an inner-product space over `𝕜 = ℝ` or `ℂ` (for `F` an
inner-product space over `𝕜` whose scalars commute with the real ones), with the inner product
pulled back from `PiLp 2` by `toPiLp`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫` with the Frobenius
inner product over `𝕜` (`WkpSpace.inner_eq_sum_integral_inner`; `WkpSpace.inner_def` for
`𝕜 = ℝ`). With `WkpSpace.instCompleteSpace`, it is a Hilbert space. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (WkpSpace μ Ω 2 k F) where
  inner u v := inner 𝕜 (toPiLp μ Ω 2 k F u) (toPiLp μ Ω 2 k F v)
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := 𝕜) (toPiLp μ Ω 2 k F u)
  conj_inner_symm u v := inner_conj_symm (𝕜 := 𝕜) (toPiLp μ Ω 2 k F u) (toPiLp μ Ω 2 k F v)
  add_left u v w := by simp only [map_add, inner_add_left]
  smul_left u v c := by simp only [toPiLp_smul, inner_smul_left]

/-- The inner product of `H^k(Ω; F)` (over `𝕜`) is the inner product of the images under
`toPiLp`. -/
theorem inner_eq_inner_toPiLp (u v : WkpSpace μ Ω 2 k F) :
    inner 𝕜 u v = inner 𝕜 (toPiLp μ Ω 2 k F u) (toPiLp μ Ω 2 k F v) := rfl

/-- The inner product of `H^k(Ω; F)` over `𝕜`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫`, with the
Frobenius inner product of `j`-multilinear maps over `𝕜`
(`FrobeniusMultilinear.inner_eq_sum_inner_ofFrobenius`). -/
theorem inner_eq_sum_integral_inner (u v : WkpSpace μ Ω 2 k F) :
    inner 𝕜 u v = ∑ j : Fin (k + 1), ∫ x in Ω,
      inner 𝕜 (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x))
        (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j v x)) ∂μ := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toPiLp_apply, toPiLp_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) u,
    coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) v] with x h1 h2
  rw [h1, h2]

end InnerProductScalar

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The inner product of `H^k(Ω; F)`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫_F`, with the
Frobenius inner product of `j`-multilinear maps. -/
theorem inner_def (u v : WkpSpace μ Ω 2 k F) :
    ⟪u, v⟫ = ∑ j : Fin (k + 1), ∫ x in Ω, frobeniusInner j (weakIteratedFDeriv μ Ω j u x)
      (weakIteratedFDeriv μ Ω j v x) ∂μ :=
  inner_eq_sum_integral_inner u v

end InnerProduct

/-! ### Comparisons, continuity of `D^j`, equality of orders -/

section Aux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k k' : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `D^j u` depends continuously on `u ∈ W^{k,p}`. -/
theorem continuous_derivLp (j : ℕ) (hj : j ≤ k) :
    Continuous (derivLp j hj : WkpSpace μ Ω p k F → _) :=
  ((derivLpₗ μ Ω p k F j hj).mkContinuous 1 fun u ↦ by
    simpa using norm_derivLp_le j hj u).continuous

variable (μ Ω p F) in
/-- For `k = k'`, `W^{k,p}` and `W^{k',p}` are isometric through the identity of `Lᵖ`. -/
def equivOfOrderEq (h : k = k') : WkpSpace μ Ω p k F ≃ₗᵢ[ℝ] WkpSpace μ Ω p k' F where
  toLinearMap := inclusionₗ μ Ω p F h.ge
  invFun := inclusionₗ μ Ω p F h.le
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := le_antisymm (norm_inclusionₗ_le h.ge u)
    (norm_inclusionₗ_le h.le (inclusionₗ μ Ω p F h.ge u))

/-- `WkpSpace.equivOfOrderEq` is the identity on the underlying classes in `Lᵖ`. -/
theorem toLp_equivOfOrderEq (h : k = k') (u : WkpSpace μ Ω p k F) :
    (equivOfOrderEq μ Ω p F h u).toLp = u.toLp := rfl

/-- `‖D^i u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` for `i ≤ k` (operator norms pointwise). -/
theorem eLpNorm_weakIteratedFDeriv_le_enorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} [Fact (1 ≤ p)]
    (u : WkpSpace μ Ω p k F) {i : ℕ} (hi : i ≤ k) :
    eLpNorm (weakIteratedFDeriv μ Ω i u) p (μ.restrict Ω) ≤ ‖u‖ₑ :=
  (u.eLpNorm_weakIteratedFDeriv_le_enorm_derivLp hi).trans
    (eNorm_le_iff_norm_le.2 (norm_derivLp_le i hi u))

/-- `‖u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` in `ℝ≥0∞`. -/
theorem eLpNorm_le_enorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} [Fact (1 ≤ p)]
    (u : WkpSpace μ Ω p k F) : eLpNorm u p (μ.restrict Ω) ≤ ‖u‖ₑ :=
  (Lp.eNorm_def _).symm.trans_le (eNorm_le_iff_norm_le.2 (norm_toLp_le u))

/-- `‖D^i u‖_{Lᵖ(Ω)} ≤ R` for `i ≤ k` if `‖u‖_{W^{k,p}(Ω)} ≤ R` (operator norms pointwise). -/
theorem eLpNorm_weakIteratedFDeriv_le_ofReal {u : WkpSpace μ Ω p k F} {R : ℝ} (hu : ‖u‖ ≤ R)
    {i : ℕ} (hi : i ≤ k) :
    eLpNorm (weakIteratedFDeriv μ Ω i u) p (μ.restrict Ω) ≤ ENNReal.ofReal R :=
  (u.eLpNorm_weakIteratedFDeriv_le_enorm hi).trans
    ((ofReal_norm u).symm.trans_le (ENNReal.ofReal_le_ofReal hu))

/-- `‖D^j u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}}` for the operator norm of the weak differential (`j ≤ k`). -/
theorem toReal_eLpNorm_le_norm (u : WkpSpace μ Ω p k F) {j : ℕ} (hj : j ≤ k) :
    (eLpNorm (weakIteratedFDeriv μ Ω j u) p (μ.restrict Ω)).toReal ≤ ‖u‖ := by
  simpa using ENNReal.toReal_mono eNorm_ne_top (u.eLpNorm_weakIteratedFDeriv_le_enorm hj)

/-- The Sobolev norm is bounded by the `Lᵖ` norms of the operator norms of the weak differentials:
`‖w‖ ≤ Σ_{j ≤ k} √(n^j) ‖D^j w‖_{Lᵖ(Ω)}`, `n = dim E`. -/
theorem norm_le_sum_eLpNorm (w : WkpSpace μ Ω p k F) :
    ‖w‖ ≤ ∑ j : Fin (k + 1), √((Module.finrank ℝ E : ℝ) ^ (j : ℕ)) *
      (eLpNorm (weakIteratedFDeriv μ Ω j w) p (μ.restrict Ω)).toReal :=
  (PiLp.norm_le_sum_norm _).trans (Finset.sum_le_sum fun j _ ↦
    norm_le_sqrt_finrank_pow_mul_of_ae_eq (w.memWkp.memLp_weakIteratedFDeriv
      (Nat.lt_succ_iff.1 j.isLt)) (coeFn_derivLp _ (Nat.lt_succ_iff.1 j.isLt) w))

end Aux

/-! ### Continuous linear maps -/

section ContinuousLinearMaps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

variable (𝕜 μ Ω p k F) in
/-- The inclusion `W^{k,p}(Ω; F) → Lᵖ(Ω; F)` as a continuous linear map of norm at most `1`,
`𝕜`-linear for any nontrivially normed field `𝕜` acting on `F` (`𝕜 = ℝ`, or `ℂ` for
complex-valued functions). -/
def toLpCLM : WkpSpace μ Ω p k F →L[𝕜] Lp F p (μ.restrict Ω) :=
  LinearMap.mkContinuous { toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul } 1
    fun u ↦ by simpa using norm_toLp_le u

/-- `toLpCLM 𝕜 μ Ω p k F u` equals `u.toLp`. -/
@[simp]
theorem toLpCLM_apply (u : WkpSpace μ Ω p k F) : toLpCLM 𝕜 μ Ω p k F u = u.toLp := rfl

/-- The inclusion of `W^{k,p}` into `L^p` has norm at most `1`. -/
theorem norm_toLpCLM_le : ‖toLpCLM 𝕜 μ Ω p k F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable (𝕜 μ Ω p k F) in
/-- The weak `j`-th differential `u ↦ D^j u` (`j ≤ k`) as a continuous linear map
`W^{k,p}(Ω; F) → Lᵖ(Ω; FrobeniusMultilinear E F j)`, of norm at most `1`, `𝕜`-linear for any
nontrivially normed field `𝕜` acting on `F`. -/
def derivLpCLM (j : ℕ) (hj : j ≤ k) :
    WkpSpace μ Ω p k F →L[𝕜] Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := derivLp j hj, map_add' := derivLp_add j hj, map_smul' := derivLp_smul j hj } 1
    fun u ↦ by simpa using norm_derivLp_le j hj u

/-- `derivLpCLM` is `WkpSpace.derivLp`. -/
@[simp]
theorem derivLpCLM_apply (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k F) :
    derivLpCLM 𝕜 μ Ω p k F j hj u = u.derivLp j hj :=
  rfl

/-- The `j`-th weak derivative, as a map from `W^{k,p}` to `L^p`, has norm at most `1`. -/
theorem norm_derivLpCLM_le (j : ℕ) (hj : j ≤ k) : ‖derivLpCLM 𝕜 μ Ω p k F j hj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable (𝕜 μ Ω p F) in
/-- The inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)` for `k ≤ k'`, a continuous linear map of norm
at most `1`, `𝕜`-linear for any nontrivially normed field `𝕜` acting on `F`. -/
def inclusion (h : k ≤ k') : WkpSpace μ Ω p k' F →L[𝕜] WkpSpace μ Ω p k F :=
  LinearMap.mkContinuous
    { toFun := inclusionₗ μ Ω p F h, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun u ↦ (norm_inclusionₗ_le h u).trans_eq (one_mul _).symm

/-- If `k ≤ k'`, then `(inclusion 𝕜 μ Ω p F h u).toLp` equals `u.toLp`. -/
@[simp]
theorem toLp_inclusion (h : k ≤ k') (u : WkpSpace μ Ω p k' F) :
    (inclusion 𝕜 μ Ω p F h u).toLp = u.toLp := rfl

/-- The inclusion of `W^{k',p}` into `W^{k,p}` does not increase the norm. -/
theorem norm_inclusion_apply_le (h : k ≤ k') (u : WkpSpace μ Ω p k' F) :
    ‖inclusion 𝕜 μ Ω p F h u‖ ≤ ‖u‖ :=
  norm_inclusionₗ_le h u

/-- The inclusion of `W^{k',p}` into `W^{k,p}` has operator norm at most `1`. -/
theorem norm_inclusion_le (h : k ≤ k') : ‖inclusion 𝕜 μ Ω p F h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ContinuousLinearMaps

/-! ### Inclusions of function spaces -/

section InclusionOfMemWkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p q : ℝ≥0∞} {j k : ℕ}

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (μ Ω F) in
/-- **The inclusion `W^{k,p}(Ω; F) → W^{j,q}(Ω; F)`** for arbitrary orders and exponents, as a
continuous linear map, given the inclusion `h` of the function spaces (for instance
`MemWkp.memWkp_of_hasConeCondition`). Continuity is the closed graph theorem
(`PDEResLib.continuousLinearMapOfAEEq`). -/
def inclusionOfMemWkp (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q j f) :
    WkpSpace μ Ω p k F →L[ℝ] WkpSpace μ Ω q j F :=
  continuousLinearMapOfAEEq (toLpCLM ℝ μ Ω p k F) (toLpCLM ℝ μ Ω q j F) (fun _ _ e ↦ ext e)
    (fun u ↦ ofMemWkp (h u.memWkp)) fun u ↦ coeFn_ofMemWkp (h u.memWkp)

/-- The inclusion is the identity on the underlying functions. -/
theorem coeFn_inclusionOfMemWkp (h : ∀ ⦃f : E → F⦄, MemWkp μ Ω p k f → MemWkp μ Ω q j f)
    (u : WkpSpace μ Ω p k F) : (inclusionOfMemWkp μ Ω F h u : E → F) =ᵐ[μ.restrict Ω] u :=
  coeFn_ofMemWkp (h u.memWkp)

end InclusionOfMemWkp

/-! ### Restriction to open subsets -/

section RestrictAlgebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (p k F) in
/-- **Restriction** `W^{k,p}(Ω; F) → W^{k,p}(Ω'; F)` to an open subset `Ω' ⊆ Ω`, as a linear map.
See `WkpSpace.restrict` for the continuous linear map. -/
def restrictₗ (hΩ : Ω' ≤ Ω) : WkpSpace μ Ω p k F →ₗ[ℝ] WkpSpace μ Ω' p k F where
  toFun u := toWkpSpace ⟨lpOfLE (Measure.restrict_mono hΩ le_rfl) u.toLp,
    (u.memWkp.mono_set hΩ).congr_ae (coeFn_lpOfLE _ _).symm⟩
  map_add' u v := ext (map_add (lpOfLE _) u.toLp v.toLp)
  map_smul' c u := ext (map_smul (lpOfLE _) c u.toLp)

/-- The restriction of `u` is a.e. equal to `u` on `Ω'`. -/
theorem coeFn_restrictₗ (hΩ : Ω' ≤ Ω) (u : WkpSpace μ Ω p k F) :
    (restrictₗ p k F hΩ u : E → F) =ᵐ[μ.restrict Ω'] u :=
  coeFn_lpOfLE _ _

end RestrictAlgebraic

section RestrictNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Restriction does not increase the norm of the weak differentials. -/
theorem norm_derivLp_restrictₗ_le (hΩ : Ω' ≤ Ω) (j : ℕ) (hj : j ≤ k) (u : WkpSpace μ Ω p k F) :
    ‖derivLp j hj (restrictₗ p k F hΩ u)‖ ≤ ‖derivLp j hj u‖ := by
  rw [← eNorm_le_iff_norm_le, enorm_derivLp, enorm_derivLp]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl))
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_restrictₗ hΩ u),
    u.memWkp.weakIteratedFDeriv_mono_set_ae_eq hΩ hj] with x h1 h2
  rw [h1, h2]

/-- Restriction does not increase the `W^{k,p}` norm. -/
theorem norm_restrictₗ_le (hΩ : Ω' ≤ Ω) (u : WkpSpace μ Ω p k F) :
    ‖restrictₗ p k F hΩ u‖ ≤ ‖u‖ :=
  PiLp.norm_le_norm_of_forall_norm_le (f := toPiLp μ Ω' p k F (restrictₗ p k F hΩ u))
    (g := toPiLp μ Ω p k F u) fun j ↦ norm_derivLp_restrictₗ_le hΩ j (Nat.lt_succ_iff.1 j.isLt) u

variable (p k F) in
/-- **Restriction** `W^{k,p}(Ω; F) → W^{k,p}(Ω'; F)` to an open subset `Ω' ⊆ Ω`, a continuous
linear map of norm at most `1`. -/
def restrict (hΩ : Ω' ≤ Ω) : WkpSpace μ Ω p k F →L[ℝ] WkpSpace μ Ω' p k F :=
  (restrictₗ p k F hΩ).mkContinuous 1 fun u ↦ by simpa using norm_restrictₗ_le hΩ u

/-- The restriction of `u` is a.e. equal to `u` on `Ω'`. -/
theorem coeFn_restrict (hΩ : Ω' ≤ Ω) (u : WkpSpace μ Ω p k F) :
    (restrict p k F hΩ u : E → F) =ᵐ[μ.restrict Ω'] u :=
  coeFn_restrictₗ hΩ u

/-- The restriction `W^{k,p}(Ω) → W^{k,p}(Ω')` has norm at most `1`. -/
theorem norm_restrict_le (hΩ : Ω' ≤ Ω) : ‖restrict (μ := μ) p k F hΩ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end RestrictNormed

end WkpSpace

end PDEResLib
