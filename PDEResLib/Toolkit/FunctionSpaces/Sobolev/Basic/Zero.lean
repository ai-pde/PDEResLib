import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# The Sobolev spaces `W₀^{k,p}(Ω; F)` and `H^{-k}(Ω; F)`

This file defines the closure of the test functions in the Sobolev spaces of
`Sobolev/Basic/Space.lean`: functions in `W^{k,p}(Ω; F)` that are limits of test functions
`φₙ ∈ 𝓓(Ω, F)` (Mathlib's `TestFunction`) in the `W^{k,p}` sense. Throughout, `E` is a
finite-dimensional real normed space with its Borel σ-algebra, `μ` a measure on `E` (an additive
Haar measure wherever test functions have to be Sobolev functions), `Ω : Opens E`, and `F` a real
Banach space (a Hilbert space, and `E` an inner-product space, for the bundled normed spaces).

## Main definitions

* `PDEResLib.MemWkpZero μ Ω p k f`: `f ∈ W₀^{k,p}(Ω; F)`.
* `PDEResLib.WkpZero μ Ω p k F`: the subspace `{u | MemWkpZero μ Ω p k u}` of the bundled Sobolev
  space `WkpSpace μ Ω p k F`, and `PDEResLib.WkpZero μ Ω p k F` the corresponding type.
* `PDEResLib.testFunctionToWkpSpace μ Ω p k F`: test functions as elements of `W^{k,p}(Ω; F)`, as
  a linear map.
* `PDEResLib.HkZero μ Ω k F = W₀^{k,2}(Ω; F)` (`H^k₀`, a Hilbert space) and `H1Zero`;
  `PDEResLib.HkNeg μ Ω k F = H^{-k}(Ω; F)`, the strong dual of `H^k₀(Ω; F)`, and `H1Neg`.
* `PDEResLib.HkZero.riesz`: the Riesz isometry `H^k₀ ≃ H^{-k}` (Mathlib's
  `InnerProductSpace.toDual`); `PDEResLib.HkNeg.ofLp`: the inclusion `L² → H^{-k}`.

## Main results

* `PDEResLib.memWkpZero_testFunction`: test functions are in `W₀^{k,p}(Ω)` (Haar measure);
  `PDEResLib.eLpNorm_fderiv_restrict_eq_of_tsupport_subset`: the `Lʳ` norm over `Ω` of the
  derivative of a function supported in `Ω` is its norm over `E` (for the function itself, use
  Mathlib's `eLpNorm_restrict_eq_of_support_subset`).
* `PDEResLib.eLpNorm_iteratedFDeriv_zero_sub`, `PDEResLib.eLpNorm_iteratedFDeriv_one_sub`: the
  convergence of order `0` and `1` in terms of `φ - f` and `Dφ - Df`.
* `MemWkpZero.memWkp`, `MemWkpZero.of_le` (monotonicity in `k`), `MemWkpZero.congr_ae`, and
  linearity: `memWkpZero_zero`, `MemWkpZero.add`, `.neg`, `.sub`, `.const_smul`,
  `.continuousLinearMap_comp`.
* `PDEResLib.memWkpZero_of_forall_tendsto`: `W₀^{k,p}(Ω; F)` is closed under convergence in
  `Lᵖ(Ω)` of all weak differentials up to order `k` (`1 ≤ p`, no inner product on `E`); the case
  `k = 1`, `PDEResLib.memWkpZero_of_tendsto`, in terms of `f` and `weakFDeriv`.
* `PDEResLib.memWkpZero_iff_frobenius`: the convergence may equivalently be measured in the
  norm of `FrobeniusMultilinear` used by the bundled spaces.
* `WkpSpace.mem_closure_of_tendsto_iteratedFDeriv`: closure of a set of functions approximating `u`
  with all classical differentials, used for the density theorems.
* `WkpSpace.tendsto_iff_eLpNorm`: convergence in `W^{k,p}(Ω; F)` is convergence in `Lᵖ(Ω)` of
  all weak differentials up to order `k`.
* `PDEResLib.WkpZero_eq_topologicalClosure`: `W₀^{k,p}(Ω; F)` is the closure of the test functions
  in `W^{k,p}(Ω; F)` (`1 ≤ p`); `PDEResLib.isClosed_WkpZero`, and `WkpZero.instCompleteSpace`: it
  is a Banach space, a Hilbert space for `p = 2` and Hilbert-valued functions.
* `HkNeg.instInnerProductSpace`: `H^{-k}(Ω; F)` is a Hilbert space, with the inner product
  transported along the Riesz isometry (`HkZero.inner_riesz_riesz`, `HkNeg.inner_riesz`).
* Extension by zero (`1 ≤ p`, Haar measure, `Ω ⊆ Ω'`):
  `MemWkpZero.hasWeakFTaylorSeriesUpTo_indicator` and `MemWkpZero.memWkp_indicator`: the
  extension of `f ∈ W₀^{k,p}(Ω)` by zero is in `W^{k,p}(Ω')` with weak differentials the
  extensions by zero (`Ω' = ⊤`: the whole space);
  `MemWkpZero.indicator`: `W₀^{k,p}(Ω) ⊆ W₀^{k,p}(Ω')` via extension by zero.

## Implementation notes

* **Scalars.** `W₀^{k,p}` is a real submodule; it is closed under the scalars of any `𝕜` acting
  on `F` (`smul_mem_WkpZero`), and `WkpZero.instSMul`, `instModule`, `instNormedSpaceScalar`,
  `instInnerProductSpace` give the `𝕜`-structure. For `𝕜 = ℝ` they are definitionally equal (at
  reducible and instance transparency) to the structures of the real submodule.
* **One normed structure.** `WkpZero.instNormedAddCommGroup` (the submodule's seminorm, made a
  norm by `NormedAddCommGroup.ofSeparation`) is the only normed group; the seminormed group
  found by search (`WkpZero.instSeminormedAddCommGroup`), the normed spaces and the inner
  product are stated over it, and the real normed space (`WkpZero.instNormedSpace`,
  `InnerProductSpace.toNormedSpace`) is `WkpZero.instNormedSpaceScalar` at `𝕜 = ℝ`, with the
  module `WkpZero.instModule`. So the instances found by search are syntactically those inside
  statements over `[NormedAddCommGroup V] [InnerProductSpace ℝ V]` (Lax–Milgram, Gelfand triples,
  `H^k₀ →L[ℝ] H^{-k}`), and no comparison unfolds the norm of `W^{k,p}`.
* `MemWkpZero` compares the classical derivatives of the test functions with the chosen weak
  differentials `weakIteratedFDeriv μ Ω j f`, measured pointwise in the operator norm, so it needs
  no inner products; `memWkpZero_iff_frobenius` relates it to the norm of `FrobeniusMultilinear`
  used by the bundled spaces.
* The shortcut instances `WkpZero.instSeminormedAddCommGroup` and `WkpZero.instNormedSpace` have
  no instance arguments beyond those of `W^{k,p}`: nested searches (norms of operator spaces such
  as `L² →L[ℝ] H^{-k}`) cannot use Mathlib's generic `Submodule.normedSpace`, whose ambient
  `NormedSpace` argument is not solved there.
* Mathlib has no inner product on `StrongDual`; the one on `H^{-k}` is transported along the
  Riesz isometry, so it induces the operator norm.
-/

open MeasureTheory TopologicalSpace Filter Topology Distributions
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEResLib

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `f ∈ W₀^{k,p}(Ω; F)`: `f ∈ W^{k,p}(Ω; F)` and `f` is a limit of test functions in the
`W^{k,p}` sense: there are `φₙ ∈ 𝓓(Ω, F)` with `D^j φₙ → D^j f` in `Lᵖ(Ω)` for every `j ≤ k`.

For `1 ≤ p < ∞` this is the textbook space `W₀^{k,p}(Ω; F)`. For `p = ∞` it is the closure of the
test functions in the `W^{k,∞}` norm (as in the earlier `WkpU0`), which is strictly smaller than
the "zero trace" space: e.g. for `k = 1` its elements are `C¹` functions with `u, ∇u → 0` at
`∂Ω`. -/
def MemWkpZero (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (k : ℕ) (f : E → F) : Prop :=
  MemWkp μ Ω p k f ∧ ∃ φ : ℕ → 𝓓(Ω, F), ∀ j ≤ k,
    Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x)
      p (μ.restrict Ω)) atTop (𝓝 0)

end Def

/-! ### Convergence in `eLpNorm` -/

section Convergence

variable {α G H : Type*} {m : MeasurableSpace α} {ν : Measure α} [NormedAddCommGroup G]
  [NormedAddCommGroup H] {p : ℝ≥0∞} {ι : Type*} {l : Filter ι}

/-- Domination: if `‖b n‖ ≤ C ‖a n‖` a.e. and `‖a n‖_{Lᵖ} → 0`, then `‖b n‖_{Lᵖ} → 0`. -/
theorem tendsto_eLpNorm_zero_of_ae_le_mul {a : ι → α → G}
    {b : ι → α → H} (C : ℝ) (hb : ∀ n, AEStronglyMeasurable (b n) ν)
    (hle : ∀ n, ∀ᵐ x ∂ν, ‖b n x‖ ≤ C * ‖a n x‖)
    (ha : Tendsto (fun n ↦ eLpNorm (a n) p ν) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (b n) p ν) l (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul ha (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun n ↦ eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hb n) (hle n) p

/-- Sums of sequences converging in `eLpNorm` (any `p`, with the constant `LpAddConst p`). -/
theorem tendsto_eLpNorm_add_sub_add {a b : ι → α → G} {a₀ b₀ : α → G}
    (ha : Tendsto (fun n ↦ eLpNorm (fun x ↦ a n x - a₀ x) p ν) l (𝓝 0))
    (hb : Tendsto (fun n ↦ eLpNorm (fun x ↦ b n x - b₀ x) p ν) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (a n x + b n x) - (a₀ x + b₀ x)) p ν) l (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul (ha.add hb) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun n ↦ ?_
  have : (fun x ↦ (a n x + b n x) - (a₀ x + b₀ x)) =
      (fun x ↦ a n x - a₀ x) + fun x ↦ b n x - b₀ x := by
    funext x
    simp only [Pi.add_apply]
    abel
  rw [this]
  exact eLpNorm_add_le' p

end Convergence

section LowOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
  {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The `Lᵖ` norm of `D⁰φ - D⁰f` is that of `φ - f`. -/
theorem eLpNorm_iteratedFDeriv_zero_sub (φ f : E → F) (p : ℝ≥0∞) (ν : Measure E) :
    eLpNorm (fun x ↦ iteratedFDeriv ℝ 0 φ x - weakIteratedFDeriv μ Ω 0 f x) p ν =
      eLpNorm (φ - f) p ν := by
  rw [← eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E F).symm (φ - f)]
  congr 1 with x m
  simp [weakIteratedFDeriv_zero_apply]

/-- The `Lᵖ` norm of `D¹φ - D¹f` is that of `Dφ - Df`, with differentials as linear maps. -/
theorem eLpNorm_iteratedFDeriv_one_sub (φ f : E → F) (p : ℝ≥0∞) (ν : Measure E) :
    eLpNorm (fun x ↦ iteratedFDeriv ℝ 1 φ x - weakIteratedFDeriv μ Ω 1 f x) p ν =
      eLpNorm (fderiv ℝ φ - weakFDeriv μ Ω f) p ν := by
  rw [← eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin1 ℝ E F).symm
    (fderiv ℝ φ - weakFDeriv μ Ω f)]
  congr 1 with x m
  simp [weakIteratedFDeriv_one_eq]

end LowOrder

/-! ### Test functions -/

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k j : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] in
/-- The iterated derivatives of a test function are continuous. -/
theorem continuous_iteratedFDeriv_testFunction (φ : 𝓓(Ω, F)) (j : ℕ) :
    Continuous (iteratedFDeriv ℝ j φ) :=
  φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] in
/-- A test function is `C^j` at every point, for every `j`. -/
theorem contDiffAt_testFunction (φ : 𝓓(Ω, F)) (j : ℕ) (x : E) : ContDiffAt ℝ j φ x :=
  (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The iterated derivatives of a test function are in `Lᵖ` (for a measure finite on compacts). -/
theorem memLp_iteratedFDeriv_testFunction [IsFiniteMeasureOnCompacts μ] (φ : 𝓓(Ω, F))
    (j : ℕ) : MemLp (iteratedFDeriv ℝ j φ) p μ :=
  (continuous_iteratedFDeriv_testFunction φ j).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.iteratedFDeriv j)

omit [CompleteSpace F] in
/-- The iterated derivatives of a test function are a.e. strongly measurable. -/
theorem aestronglyMeasurable_iteratedFDeriv_testFunction (φ : 𝓓(Ω, F)) (j : ℕ)
    (ν : Measure E) : AEStronglyMeasurable (iteratedFDeriv ℝ j φ) ν :=
  (continuous_iteratedFDeriv_testFunction φ j).aestronglyMeasurable

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] in
/-- The iterated derivatives of a test function on `Ω` vanish outside `Ω`. -/
theorem iteratedFDeriv_testFunction_eq_zero (φ : 𝓓(Ω, F)) (j : ℕ) {x : E}
    (hx : x ∉ (Ω : Set E)) : iteratedFDeriv ℝ j φ x = 0 :=
  Function.notMem_support.1 fun h ↦ hx (φ.tsupport_subset (support_iteratedFDeriv_subset j h))

omit [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] in
/-- The `L^r` norm over `Ω` of the derivative of a function supported in `Ω` is its `L^r` norm
over `E`. -/
theorem eLpNorm_fderiv_restrict_eq_of_tsupport_subset [OpensMeasurableSpace E] {φ : E → F}
    (hφ : tsupport φ ⊆ Ω)
    (r : ℝ≥0∞) : eLpNorm (fderiv ℝ φ) r (μ.restrict Ω) =
      eLpNorm (fderiv ℝ φ) r μ := by
  have h : Function.support (fderiv ℝ φ) ⊆ (Ω : Set E) :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ (f := φ)).trans hφ)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    Set.indicator_eq_self.2 h]

variable [μ.IsAddHaarMeasure]

/-- A test function is in `W^{k,p}(Ω)`. -/
theorem memWkp_testFunction (φ : 𝓓(Ω, F)) : MemWkp μ Ω p k φ :=
  memWkp_of_contDiffOn (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
    fun j _ ↦ memLp_iteratedFDeriv_testFunction φ j

/-- The weak derivatives of a test function are its classical derivatives. -/
theorem weakIteratedFDeriv_testFunction_ae_eq (φ : 𝓓(Ω, F)) (j : ℕ) :
    weakIteratedFDeriv μ Ω j φ =ᵐ[μ.restrict Ω] iteratedFDeriv ℝ j φ :=
  weakIteratedFDeriv_ae_eq_iteratedFDeriv
    (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn le_rfl

/-- A test function is in `W₀^{k,p}(Ω)`. -/
theorem memWkpZero_testFunction (φ : 𝓓(Ω, F)) : MemWkpZero μ Ω p k φ := by
  refine ⟨memWkp_testFunction φ, fun _ ↦ φ, fun j _ ↦ ?_⟩
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [← eLpNorm_zero (ε := E [×j]→L[ℝ] F) (p := p) (μ := μ.restrict Ω)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_testFunction_ae_eq (μ := μ) φ j] with x hx
  simp [hx]

end TestFunction

/-! ### Basic properties of `MemWkpZero` -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k j : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f g : E → F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A function in `W₀^{k,p}(Ω)` is in `W^{k,p}(Ω)`. -/
theorem MemWkpZero.memWkp (h : MemWkpZero μ Ω p k f) : MemWkp μ Ω p k f :=
  h.1

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A function in `W₀^{k,p}(Ω)` is in `Lᵖ(Ω)`. -/
theorem MemWkpZero.memLp (h : MemWkpZero μ Ω p k f) : MemLp f p (μ.restrict Ω) :=
  h.1.memLp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `W₀^{k,p}` is decreasing in `k`. -/
theorem MemWkpZero.of_le (h : MemWkpZero μ Ω p k f) (hjk : j ≤ k) : MemWkpZero μ Ω p j f :=
  ⟨h.1.of_le hjk, h.2.imp fun _ hφ i hi ↦ hφ i (hi.trans hjk)⟩

/-- Membership in `W₀^{k,p}(Ω)` only depends on the a.e. class of `f` on `Ω`. -/
theorem MemWkpZero.congr_ae (h : MemWkpZero μ Ω p k f) (hfg : f =ᵐ[μ.restrict Ω] g) :
    MemWkpZero μ Ω p k g := by
  obtain ⟨hf, φ, hφ⟩ := h
  refine ⟨hf.congr_ae hfg, φ, fun j hj ↦ (hφ j hj).congr fun n ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) hfg] with x hx
  rw [hx]

/-- Membership in `W₀^{k,p}(Ω)` only depends on the a.e. class of `f` on `Ω`. -/
theorem memWkpZero_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) :
    MemWkpZero μ Ω p k f ↔ MemWkpZero μ Ω p k g :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- The zero function is in `W₀^{k,p}(Ω)`. -/
theorem memWkpZero_zero : MemWkpZero μ Ω p k (0 : E → F) := by
  refine ⟨memWkp_zero, fun _ ↦ 0, fun j hj ↦ tendsto_const_nhds.congr fun n ↦ ?_⟩
  rw [← eLpNorm_zero (ε := E [×j]→L[ℝ] F) (p := p) (μ := μ.restrict Ω)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(HasWeakFTaylorSeriesUpTo.zero (μ := μ) (Ω := Ω) (k := k)
    (F := F)).weakIteratedFDeriv_ae_eq hj] with x hx
  simp [hx, FunLike.coe_zero]

namespace MemWkpZero

/-- `W₀^{k,p}(Ω)` is closed under negation. -/
theorem neg (h : MemWkpZero μ Ω p k f) : MemWkpZero μ Ω p k (-f) := by
  obtain ⟨hf, φ, hφ⟩ := h
  refine ⟨hf.neg, fun n ↦ -φ n, fun j hj ↦ (hφ j hj).congr fun n ↦ ?_⟩
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf.weakIteratedFDeriv_neg hj] with x hx
  simp only [Pi.neg_apply, hx, FunLike.coe_neg, iteratedFDeriv_neg_apply]
  abel

/-- `W₀^{k,p}(Ω)` is closed under addition. -/
theorem add (hf : MemWkpZero μ Ω p k f) (hg : MemWkpZero μ Ω p k g) :
    MemWkpZero μ Ω p k (f + g) := by
  obtain ⟨hf, φ, hφ⟩ := hf
  obtain ⟨hg, ψ, hψ⟩ := hg
  refine ⟨hf.add hg, fun n ↦ φ n + ψ n, fun j hj ↦ ?_⟩
  refine (tendsto_eLpNorm_add_sub_add (hφ j hj) (hψ j hj)).congr fun n ↦ ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf.weakIteratedFDeriv_add hg hj] with x hx
  rw [hx, FunLike.coe_add, iteratedFDeriv_add_apply (contDiffAt_testFunction (φ n) j x)
    (contDiffAt_testFunction (ψ n) j x), Pi.add_apply]

/-- `W₀^{k,p}(Ω)` is closed under subtraction. -/
theorem sub (hf : MemWkpZero μ Ω p k f) (hg : MemWkpZero μ Ω p k g) :
    MemWkpZero μ Ω p k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Postcomposition of a function in `W₀^{k,p}(Ω)` with a continuous linear map of the
values. -/
theorem continuousLinearMap_comp (A : F →L[ℝ] G) (h : MemWkpZero μ Ω p k f) :
    MemWkpZero μ Ω p k (fun x ↦ A (f x)) := by
  obtain ⟨hf, φ, hφ⟩ := h
  refine ⟨hf.continuousLinearMap_comp A, fun n ↦ TestFunction.postcompCLM A (φ n),
    fun j hj ↦ ?_⟩
  refine tendsto_eLpNorm_zero_of_ae_le_mul ‖A‖
    (fun n ↦ (aestronglyMeasurable_iteratedFDeriv_testFunction _ j _).sub
      ((hf.continuousLinearMap_comp A).memLp_weakIteratedFDeriv hj).aestronglyMeasurable)
    (fun n ↦ ?_) (hφ j hj)
  filter_upwards [hf.weakIteratedFDeriv_continuousLinearMap_comp A hj] with x hx
  rw [hx, TestFunction.postcompCLM_apply, A.iteratedFDeriv_comp_left
    (contDiffAt_testFunction (φ n) j x) le_rfl]
  have e : ∀ X Y : E [×j]→L[ℝ] F, A.compContinuousMultilinearMap X -
      A.compContinuousMultilinearMap Y = A.compContinuousMultilinearMap (X - Y) := fun X Y ↦ by
    ext; simp
  rw [e]
  exact A.norm_compContinuousMultilinearMap_le _

/-- `W₀^{k,p}(Ω)` is closed under multiplication by a constant of any nontrivially normed field
`𝕜` acting on `F` (commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued `f`. -/
theorem const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : MemWkpZero μ Ω p k f) : MemWkpZero μ Ω p k (c • f) :=
  h.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ F)

end MemWkpZero

end Basic

/-! ### Closedness of `W₀^{k,p}` under convergence of the weak differentials -/

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **`W₀^{k,p}(Ω; F)` is closed**: if `g n ∈ W₀^{k,p}(Ω; F)` and all weak differentials of `g n`
up to order `k` converge in `Lᵖ(Ω)` to those of `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p`, then
`f ∈ W₀^{k,p}(Ω; F)`. (A diagonal argument; no inner product on `E` is needed.) -/
theorem memWkpZero_of_forall_tendsto (hp : 1 ≤ p) {g : ℕ → E → F}
    (hg : ∀ n, MemWkpZero μ Ω p k (g n)) (hf : MemWkp μ Ω p k f)
    (h : ∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (fun x ↦ weakIteratedFDeriv μ Ω j (g n) x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0)) :
    MemWkpZero μ Ω p k f := by
  have hε : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  have hchoose : ∀ n, ∃ φ : 𝓓(Ω, F), ∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x -
      weakIteratedFDeriv μ Ω j (g n) x) p (μ.restrict Ω) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨-, ψ, hψ⟩ := hg n
    have hev : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (k + 1), eLpNorm (fun x ↦
        iteratedFDeriv ℝ j (ψ m) x - weakIteratedFDeriv μ Ω j (g n) x) p (μ.restrict Ω) <
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      (eventually_all_finset _).2 fun j hj ↦
        (hψ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).eventually (gt_mem_nhds (hε n))
    obtain ⟨m, hm⟩ := hev.exists
    exact ⟨ψ m, fun j hj ↦ (hm j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).le⟩
  choose φ hφ using hchoose
  refine ⟨hf, φ, fun j hj ↦ ?_⟩
  have hle : ∀ n, eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x) p
      (μ.restrict Ω) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ + eLpNorm (fun x ↦
        weakIteratedFDeriv μ Ω j (g n) x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) := by
    intro n
    refine le_trans (le_of_eq ?_) ((eLpNorm_add_le hp).trans (add_le_add (hφ n j hj) le_rfl))
    congr 1
    ext x
    simp
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have h0 := hlim.add (h j hj)
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) hle

/-- **`W₀^{1,p}(Ω)` is closed in `W^{1,p}(Ω)`**, `1 ≤ p`: if `g n ∈ W₀^{1,p}(Ω)` converge to
`f ∈ W^{1,p}(Ω)` in `Lᵖ(Ω)` with `D (g n) → D f` in `Lᵖ(Ω)`, then `f ∈ W₀^{1,p}(Ω)`. The case
`k = 1` of `memWkpZero_of_forall_tendsto`. -/
theorem memWkpZero_of_tendsto (hp : 1 ≤ p) {g : ℕ → E → F} (hg : ∀ n, MemWkpZero μ Ω p 1 (g n))
    {f : E → F} (hf : MemWkp μ Ω p 1 f)
    (h0 : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - f x) p (μ.restrict Ω)) atTop (𝓝 0))
    (h1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω f x) p
      (μ.restrict Ω)) atTop (𝓝 0)) :
    MemWkpZero μ Ω p 1 f := by
  refine memWkpZero_of_forall_tendsto hp hg hf fun j hj ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · refine h0.congr fun n ↦ eLpNorm_congr_norm_ae
      ((hg n).memWkp.memLp.aestronglyMeasurable.sub hf.memLp.aestronglyMeasurable)
      (((hg n).memWkp.memLp_weakIteratedFDeriv (Nat.zero_le 1)).aestronglyMeasurable.sub
        (hf.memLp_weakIteratedFDeriv (Nat.zero_le 1)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [weakIteratedFDeriv_zero_apply, weakIteratedFDeriv_zero_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Pi.sub_apply]
  · refine h1.congr fun n ↦ eLpNorm_congr_norm_ae
      (((hg n).memWkp.memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub
        (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable)
      (((hg n).memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.sub
        (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [weakIteratedFDeriv_one_eq, weakIteratedFDeriv_one_eq, ← map_sub,
      LinearIsometryEquiv.norm_map, Pi.sub_apply]

end Closed

/-! ### Comparison with the norm of `FrobeniusMultilinear` -/

section Frobenius

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {α : Type*}
  {m : MeasurableSpace α} {ν : Measure α} {p : ℝ≥0∞} {ι : Type*} {l : Filter ι} {j : ℕ}

/-- Convergence in `Lᵖ` of multilinear-map-valued functions does not depend on whether they are
measured pointwise in the operator norm or in the norm of `FrobeniusMultilinear`. -/
theorem tendsto_eLpNorm_toFrobenius_iff
    {a : ι → α → E₂ [×j]→L[ℝ] F₂} (ha : ∀ i, AEStronglyMeasurable (a i) ν) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius (a i x)) p ν) l (𝓝 0) ↔
      Tendsto (fun i ↦ eLpNorm (a i) p ν) l (𝓝 0) :=
  ⟨tendsto_eLpNorm_zero_of_ae_le_mul 1 ha fun i ↦ ae_of_all _ fun x ↦ by
      simpa using FrobeniusMultilinear.norm_le_norm_toFrobenius (a i x),
    tendsto_eLpNorm_zero_of_ae_le_mul _
      (fun i ↦ FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable (ha i))
      fun i ↦ ae_of_all _ fun x ↦
      FrobeniusMultilinear.norm_toFrobenius_le (a i x)⟩

end Frobenius

section FrobeniusZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- `W₀^{k,p}(Ω)` with the convergence measured in the norm of `FrobeniusMultilinear` (for an
inner-product space `E`), as in the norm of the bundled space `WkpSpace`. -/
theorem memWkpZero_iff_frobenius [BorelSpace E] :
    MemWkpZero μ Ω p k f ↔ MemWkp μ Ω p k f ∧ ∃ φ : ℕ → 𝓓(Ω, F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius
        (iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x)) p (μ.restrict Ω))
        atTop (𝓝 0) :=
  and_congr_right fun hf ↦ exists_congr fun φ ↦ forall₂_congr fun j hj ↦
    (tendsto_eLpNorm_toFrobenius_iff (a := fun n x ↦
      iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x) fun n ↦
      ((φ n).contDiff.continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).aestronglyMeasurable.sub
        (hf.memLp_weakIteratedFDeriv hj).aestronglyMeasurable).symm

end FrobeniusZero

/-! ### The bundled space `W₀^{k,p}(Ω; F)` -/

section BundledAlgebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

namespace WkpSpace

omit [FiniteDimensional ℝ E] in
/-- Elements of the Sobolev space with a.e. equal representatives are equal. -/
private theorem ext_ae {u v : WkpSpace μ Ω p k F} (h : (u : E → F) =ᵐ[μ.restrict Ω] v) :
    u = v :=
  ext (Lp.ext h)

end WkpSpace

variable (μ Ω p k F) in
/-- The **Sobolev space** `W₀^{k,p}(Ω; F)`, as a subspace of `W^{k,p}(Ω; F)`: the classes of
functions in `W₀^{k,p}(Ω; F)` (`MemWkpZero`). For a Haar measure and `1 ≤ p`, it is the closure
of the test functions (`WkpZero_eq_topologicalClosure`), and it is complete. -/
def WkpZero : Submodule ℝ (WkpSpace μ Ω p k F) where
  carrier := {u | MemWkpZero μ Ω p k u}
  add_mem' {u v} hu hv := (MemWkpZero.add hu hv).congr_ae (WkpSpace.coeFn_add u v).symm
  zero_mem' := memWkpZero_zero.congr_ae (Lp.coeFn_zero _ _ _).symm
  smul_mem' c u hu := (hu.const_smul c).congr_ae (WkpSpace.coeFn_smul c u).symm

/-- Membership in `WkpZero` is `MemWkpZero` of the representative. -/
theorem mem_WkpZero_iff {u : WkpSpace μ Ω p k F} : u ∈ WkpZero μ Ω p k F ↔ MemWkpZero μ Ω p k u :=
  Iff.rfl

section Scalar

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- `W₀^{k,p}(Ω; F)` is closed under multiplication by scalars of any nontrivially normed field
`𝕜` acting on `F` (commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued functions. -/
theorem smul_mem_WkpZero (c : 𝕜) {u : WkpSpace μ Ω p k F} (hu : u ∈ WkpZero μ Ω p k F) :
    c • u ∈ WkpZero μ Ω p k F :=
  (MemWkpZero.const_smul c hu).congr_ae (Lp.coeFn_smul c u.toLp).symm

/-! The `𝕜`-structure of the submodule `W₀^{k,p}` of `W^{k,p}`. For `𝕜 = ℝ` these instances are
definitionally equal, at reducible and instance transparency, to those of the real submodule
(`Submodule.smul`, `Submodule.module`, `Submodule.normedSpace`, `Submodule.innerProductSpace`).
They are needed as direct instances: Mathlib's `Submodule.smul` asks for `SMul 𝕜 ℝ`, whose
(failing) search for `𝕜 = ℂ` is expensive. -/

/-- Multiplication by scalars of `𝕜` on `W₀^{k,p}(Ω; F)`, that of `W^{k,p}(Ω; F)`. -/
instance WkpZero.instSMul : SMul 𝕜 (WkpZero μ Ω p k F) :=
  ⟨fun c u ↦ ⟨c • (u : WkpSpace μ Ω p k F), smul_mem_WkpZero c u.property⟩⟩

/-- The module structure of `W₀^{k,p}(Ω; F)` over `𝕜`, that of `W^{k,p}(Ω; F)`. -/
instance WkpZero.instModule : Module 𝕜 (WkpZero μ Ω p k F) :=
  Function.Injective.module 𝕜 (WkpZero μ Ω p k F).subtype.toAddMonoidHom
    Subtype.val_injective fun _ _ ↦ rfl

/-- `((c • u : WkpZero μ Ω p k F) : WkpSpace μ Ω p k F)` equals `c • (u : WkpSpace μ Ω p k F)`. -/
@[simp, norm_cast]
theorem WkpZero.coe_smul (c : 𝕜) (u : WkpZero μ Ω p k F) :
    ((c • u : WkpZero μ Ω p k F) : WkpSpace μ Ω p k F) = c • (u : WkpSpace μ Ω p k F) := rfl

/-- The successive scalar actions of `ℝ` and `𝕜` are compatible with scalar multiplication on
`WkpZero μ Ω p k F`. -/
instance WkpZero.instIsScalarTower [SMul ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] :
    IsScalarTower ℝ 𝕜 (WkpZero μ Ω p k F) :=
  ⟨fun c d u ↦ Subtype.ext (smul_assoc c d (u : WkpSpace μ Ω p k F))⟩

end Scalar

variable [μ.IsAddHaarMeasure]

variable (μ Ω p k F) in
/-- Test functions as elements of the Sobolev space `W^{k,p}(Ω; F)`, as a linear map. -/
def testFunctionToWkpSpace : 𝓓(Ω, F) →ₗ[ℝ] WkpSpace μ Ω p k F where
  toFun φ := WkpSpace.ofMemWkp (memWkp_testFunction φ)
  map_add' φ ψ := WkpSpace.ext_ae (by
    filter_upwards [WkpSpace.coeFn_ofMemWkp (memWkp_testFunction (μ := μ) (p := p) (k := k)
      (φ + ψ)), WkpSpace.coeFn_ofMemWkp (memWkp_testFunction (μ := μ) (p := p) (k := k) φ),
      WkpSpace.coeFn_ofMemWkp (memWkp_testFunction (μ := μ) (p := p) (k := k) ψ),
      WkpSpace.coeFn_add (WkpSpace.ofMemWkp (memWkp_testFunction (μ := μ) (p := p)
        (k := k) φ)) (WkpSpace.ofMemWkp (memWkp_testFunction (μ := μ) (p := p) (k := k) ψ))]
      with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, FunLike.coe_add, Pi.add_apply])
  map_smul' c φ := WkpSpace.ext_ae (by
    filter_upwards [WkpSpace.coeFn_ofMemWkp (memWkp_testFunction (μ := μ) (p := p) (k := k)
      (c • φ)), WkpSpace.coeFn_ofMemWkp (memWkp_testFunction (μ := μ) (p := p) (k := k) φ),
      WkpSpace.coeFn_smul c (WkpSpace.ofMemWkp (memWkp_testFunction (μ := μ) (p := p)
        (k := k) φ))] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, FunLike.coe_smul, Pi.smul_apply])

/-- The element of `W^{k,p}(Ω; F)` defined by a test function `φ` is represented by `φ`. -/
theorem coeFn_testFunctionToWkpSpace (φ : 𝓓(Ω, F)) :
    (testFunctionToWkpSpace μ Ω p k F φ : E → F) =ᵐ[μ.restrict Ω] φ :=
  WkpSpace.coeFn_ofMemWkp (memWkp_testFunction φ)

/-- The weak derivatives of the element of `W^{k,p}(Ω; F)` defined by a test function are its
classical derivatives. -/
theorem weakIteratedFDeriv_testFunctionToWkpSpace_ae_eq (φ : 𝓓(Ω, F)) (j : ℕ) :
    weakIteratedFDeriv μ Ω j (testFunctionToWkpSpace μ Ω p k F φ) =ᵐ[μ.restrict Ω]
      iteratedFDeriv ℝ j φ :=
  (weakIteratedFDeriv_congr_ae (coeFn_testFunctionToWkpSpace φ)).trans
    (weakIteratedFDeriv_testFunction_ae_eq φ j)

/-- Test functions lie in `W₀^{k,p}(Ω; F)`. -/
theorem testFunctionToWkpSpace_mem_WkpZero (φ : 𝓓(Ω, F)) :
    testFunctionToWkpSpace μ Ω p k F φ ∈ WkpZero μ Ω p k F :=
  (memWkpZero_testFunction φ).congr_ae (coeFn_testFunctionToWkpSpace φ).symm

end BundledAlgebraic

section BundledTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fact (1 ≤ p)]

/-- **Convergence in `W^{k,p}(Ω; F)`**: `uᵢ → u` iff `D^j uᵢ → D^j u` in `Lᵖ(Ω)` for every
`j ≤ k` (measured pointwise in the operator norm). -/
theorem WkpSpace.tendsto_iff_eLpNorm {ι : Type*} {l : Filter ι}
    {u : ι → WkpSpace μ Ω p k F} {u₀ : WkpSpace μ Ω p k F} :
    Tendsto u l (𝓝 u₀) ↔ ∀ j ≤ k, Tendsto (fun i ↦ eLpNorm (fun x ↦
      weakIteratedFDeriv μ Ω j (u i) x - weakIteratedFDeriv μ Ω j u₀ x) p (μ.restrict Ω))
      l (𝓝 0) := by
  rw [(toPiLpₗᵢ μ Ω p k F).isometry.isUniformInducing.isInducing.tendsto_nhds_iff,
    (PiLp.homeomorph p _).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  have key : ∀ (j : ℕ) (hj : j ≤ k), Tendsto (fun i ↦ derivLp j hj (u i)) l
      (𝓝 (derivLp j hj u₀)) ↔ Tendsto (fun i ↦ eLpNorm (fun x ↦
        weakIteratedFDeriv μ Ω j (u i) x - weakIteratedFDeriv μ Ω j u₀ x) p (μ.restrict Ω))
        l (𝓝 0) := by
    intro j hj
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine Iff.trans ?_ (tendsto_eLpNorm_toFrobenius_iff
      (fun i ↦ ((u i).memWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable.sub
        (u₀.memWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable))
    refine tendsto_congr fun i ↦ eLpNorm_congr_ae ?_
    filter_upwards [coeFn_derivLp j hj (u i), coeFn_derivLp j hj u₀] with x h1 h2
    rw [Pi.sub_apply, h1, h2, FrobeniusMultilinear.toFrobenius_sub]
  exact ⟨fun h j hj ↦ (key j hj).1 (h ⟨j, Nat.lt_succ_of_le hj⟩),
    fun h j ↦ (key j (Nat.lt_succ_iff.1 j.isLt)).2 (h j (Nat.lt_succ_iff.1 j.isLt))⟩

/-- **Density from smooth approximation**: if functions `g n ∈ W^{k,p}(Ω; F)` of class `C^k` on `Ω`
satisfy `D^j (g n) → D^j u` in `Lᵖ(Ω)` for all `j ≤ k`, and `S` contains the elements of
`W^{k,p}(Ω; F)` that they represent, then `u` lies in the closure of `S`. -/
theorem WkpSpace.mem_closure_of_tendsto_iteratedFDeriv [μ.IsAddHaarMeasure]
    {S : Set (WkpSpace μ Ω p k F)}
    {u : WkpSpace μ Ω p k F} {g : ℕ → E → F} (hg : ∀ n, ContDiffOn ℝ k (g n) Ω)
    (hgm : ∀ n, MemWkp μ Ω p k (g n)) (hS : ∀ n, WkpSpace.ofMemWkp (hgm n) ∈ S)
    (hlim : ∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (g n) x -
      weakIteratedFDeriv μ Ω j u x) p (μ.restrict Ω)) atTop (𝓝 0)) : u ∈ closure S := by
  refine mem_closure_of_tendsto (b := atTop) (WkpSpace.tendsto_iff_eLpNorm.2 fun j hj ↦ ?_)
    (Eventually.of_forall hS)
  refine (hlim j hj).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_ofMemWkp (hgm n)),
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (hg n) hj] with x h1 h2
  rw [h1, h2]

/-! The normed structure of `W₀^{k,p}`: one normed group, `WkpZero.instNormedAddCommGroup` (the
norm of `W^{k,p}`, built over the submodule's seminormed group by
`NormedAddCommGroup.ofSeparation`), and every other structure is stated over it: the shortcut
`WkpZero.instSeminormedAddCommGroup` (its seminormed group), `WkpZero.instNormedSpaceScalar` (over
`𝕜`, with the module `WkpZero.instModule`), the shortcut `WkpZero.instNormedSpace`
(`instNormedSpaceScalar` at `𝕜 = ℝ`) and `WkpZero.instInnerProductSpace`. So the structures found
by instance search are those inside the statements of the general theory (stated with
`[NormedAddCommGroup V] [InnerProductSpace ℝ V]`), not only equal to them after unfolding the
norm of `W^{k,p}`. The shortcuts have no instance arguments beyond those of `W^{k,p}`, so nested
searches (e.g. the norm of `L² →L[ℝ] H^{-k}`) find them. -/

/-- The norm of `W₀^{k,p}`, that of `W^{k,p}`: the seminormed group of the submodule is a normed
group (`NormedAddCommGroup.ofSeparation`). -/
instance WkpZero.instNormedAddCommGroup : NormedAddCommGroup (WkpZero μ Ω p k F) :=
  NormedAddCommGroup.ofSeparation fun u hu ↦
    Subtype.ext (norm_eq_zero.1 (hu : ‖(u : WkpSpace μ Ω p k F)‖ = 0))

/-- Shortcut instance: the seminormed group of `W₀^{k,p}`, that of
`WkpZero.instNormedAddCommGroup`. -/
instance WkpZero.instSeminormedAddCommGroup : SeminormedAddCommGroup (WkpZero μ Ω p k F) :=
  NormedAddCommGroup.toSeminormedAddCommGroup

/-- The normed space structure of `W₀^{k,p}(Ω; F)` over any nontrivially normed field `𝕜` acting
on `F`, that of `W^{k,p}(Ω; F)`. -/
instance WkpZero.instNormedSpaceScalar {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] : NormedSpace 𝕜 (WkpZero μ Ω p k F) where
  norm_smul_le c u := norm_smul_le c (u : WkpSpace μ Ω p k F)

/-- Shortcut instance: the real normed-space structure of `W₀^{k,p}`,
`WkpZero.instNormedSpaceScalar` at `𝕜 = ℝ`. -/
instance WkpZero.instNormedSpace : NormedSpace ℝ (WkpZero μ Ω p k F) :=
  WkpZero.instNormedSpaceScalar

variable [μ.IsAddHaarMeasure]

/-- **`W₀^{k,p}(Ω; F)` is the closure of the test functions** in `W^{k,p}(Ω; F)` (`1 ≤ p`). -/
theorem WkpZero_eq_topologicalClosure :
    WkpZero μ Ω p k F =
      (LinearMap.range (testFunctionToWkpSpace μ Ω p k F)).topologicalClosure := by
  refine SetLike.coe_injective ?_
  rw [Submodule.topologicalClosure_coe]
  ext u
  rw [mem_closure_iff_seq_limit, SetLike.mem_coe, mem_WkpZero_iff]
  constructor
  · rintro ⟨-, φ, hφ⟩
    refine ⟨fun n ↦ testFunctionToWkpSpace μ Ω p k F (φ n), fun n ↦ LinearMap.mem_range_self _ _,
      WkpSpace.tendsto_iff_eLpNorm.2 fun j hj ↦ (hφ j hj).congr fun n ↦ ?_⟩
    refine eLpNorm_congr_ae ?_
    filter_upwards [weakIteratedFDeriv_testFunctionToWkpSpace_ae_eq (μ := μ) (p := p) (k := k)
      (φ n) j] with x hx
    rw [hx]
  · rintro ⟨v, hv, hlim⟩
    choose φ hφ using hv
    refine ⟨u.memWkp, φ, fun j hj ↦ (WkpSpace.tendsto_iff_eLpNorm.1 hlim j hj).congr
      fun n ↦ ?_⟩
    refine eLpNorm_congr_ae ?_
    filter_upwards [weakIteratedFDeriv_testFunctionToWkpSpace_ae_eq (μ := μ) (p := p) (k := k)
      (φ n) j] with x hx
    rw [← hφ n, hx]

/-- `W₀^{k,p}(Ω; F)` is closed in `W^{k,p}(Ω; F)` (`1 ≤ p`). -/
theorem isClosed_WkpZero : IsClosed (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)) := by
  rw [WkpZero_eq_topologicalClosure]
  exact Submodule.isClosed_topologicalClosure _

/-- `W₀^{k,p}(Ω; F)` is a Banach space. -/
instance WkpZero.instCompleteSpace : CompleteSpace (WkpZero μ Ω p k F) :=
  isClosed_WkpZero.completeSpace_coe

end BundledTopology

/-! ### The Hilbert space `H^k₀(Ω; F)` and its dual `H^{-k}(Ω; F)` -/

section HilbertScalar

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [InnerProductSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

/-- `H^k₀(Ω; F) = W₀^{k,2}(Ω; F)` is an inner-product space over `𝕜 = ℝ` or `ℂ` (for `F` an
inner-product space over `𝕜`), with the inner product of `H^k(Ω; F)`; with
`WkpZero.instCompleteSpace`, a Hilbert space. For `𝕜 = ℝ` it is definitionally the inner product
of the real submodule (`Submodule.innerProductSpace`). -/
instance WkpZero.instInnerProductSpace : InnerProductSpace 𝕜 (WkpZero μ Ω 2 k F) where
  inner u v := inner 𝕜 ((WkpZero μ Ω 2 k F).subtype u) ((WkpZero μ Ω 2 k F).subtype v)
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := 𝕜) (u : WkpSpace μ Ω 2 k F)
  conj_inner_symm u v := inner_conj_symm (𝕜 := 𝕜) (u : WkpSpace μ Ω 2 k F) v
  add_left u v w := inner_add_left (𝕜 := 𝕜) (u : WkpSpace μ Ω 2 k F) v w
  smul_left u v c := inner_smul_left (𝕜 := 𝕜) (u : WkpSpace μ Ω 2 k F) v c

/-- `inner 𝕜 u v` equals `inner 𝕜 (u : WkpSpace μ Ω 2 k F) (v : WkpSpace μ Ω 2 k F)`. -/
theorem WkpZero.inner_coe (u v : WkpZero μ Ω 2 k F) :
    inner 𝕜 u v = inner 𝕜 (u : WkpSpace μ Ω 2 k F) (v : WkpSpace μ Ω 2 k F) := rfl

/-- The inner product of `H^k₀(Ω; F)` over `𝕜`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫`, with the
Frobenius inner product of `j`-multilinear maps over `𝕜`. -/
theorem HkZero.inner_eq_sum_integral_inner (u v : WkpZero μ Ω 2 k F) :
    inner 𝕜 u v = ∑ j : Fin (k + 1), ∫ x in Ω,
      inner 𝕜 (FrobeniusMultilinear.toFrobenius
        (weakIteratedFDeriv μ Ω j (u : WkpSpace μ Ω 2 k F) x))
        (FrobeniusMultilinear.toFrobenius
          (weakIteratedFDeriv μ Ω j (v : WkpSpace μ Ω 2 k F) x)) ∂μ :=
  WkpSpace.inner_eq_sum_integral_inner (u : WkpSpace μ Ω 2 k F) v

end HilbertScalar

section InclusionScalar

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜 μ Ω k F) in
/-- The inclusion `H^k₀(Ω; F) → L²(Ω; F)`, of norm at most `1`, `𝕜`-linear for any nontrivially
normed field `𝕜` acting on `F` (`𝕜 = ℝ`, or `ℂ` for complex-valued functions). The domain is
spelled `WkpZero μ Ω 2 k F` (`= HkZero μ Ω k F`), since `HkZero` asks for a real inner product
on `F`. -/
def HkZero.toLpCLM : WkpZero μ Ω 2 k F →L[𝕜] Lp F 2 (μ.restrict Ω) :=
  (WkpSpace.toLpCLM 𝕜 μ Ω 2 k F).comp
    ({ toFun := fun u ↦ (u : WkpSpace μ Ω 2 k F)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl
       cont := continuous_subtypeVal } : WkpZero μ Ω 2 k F →L[𝕜] WkpSpace μ Ω 2 k F)

/-- The inclusion `H^k₀ → L²` maps `u` to its class in `L²`. -/
@[simp]
theorem HkZero.toLpCLM_apply (v : WkpZero μ Ω 2 k F) :
    HkZero.toLpCLM 𝕜 μ Ω k F v = (v : WkpSpace μ Ω 2 k F).toLp :=
  rfl

/-- The inclusion `H^k₀ → L²` does not increase the norm. -/
theorem HkZero.norm_toLpCLM_apply_le (v : WkpZero μ Ω 2 k F) :
    ‖HkZero.toLpCLM 𝕜 μ Ω k F v‖ ≤ ‖v‖ :=
  WkpSpace.norm_toLp_le (v : WkpSpace μ Ω 2 k F)

end InclusionScalar

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ Ω k F) in
/-- The **Sobolev space** `H^k₀(Ω; F) = W₀^{k,2}(Ω; F)`, a Hilbert space with the inner product
`⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫_F` of `H^k(Ω; F)`. -/
abbrev HkZero : Type _ :=
  WkpZero μ Ω 2 k F

variable (μ Ω F) in
/-- The **Sobolev space** `H¹₀(Ω; F)`. -/
abbrev H1Zero : Type _ :=
  HkZero μ Ω 1 F

variable (μ Ω k F) in
/-- The **negative Sobolev space** `H^{-k}(Ω; F)`: the (strong) dual of `H^k₀(Ω; F)`, with the
operator norm. It is a Banach space, and a Hilbert space (`HkNeg.instInnerProductSpace`). -/
abbrev HkNeg : Type _ :=
  StrongDual ℝ (HkZero μ Ω k F)

variable (μ Ω F) in
/-- The **negative Sobolev space** `H^{-1}(Ω; F)`. -/
abbrev H1Neg : Type _ :=
  HkNeg μ Ω 1 F

/-- The inner product of `H^k₀(Ω; F)`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω ⟪D^j u, D^j v⟫_F`, with the
Frobenius inner product of `j`-multilinear maps. -/
theorem HkZero.inner_def (u v : HkZero μ Ω k F) :
    ⟪u, v⟫ = ∑ j : Fin (k + 1), ∫ x in Ω, frobeniusInner j
      (weakIteratedFDeriv μ Ω j (u : WkpSpace μ Ω 2 k F) x)
      (weakIteratedFDeriv μ Ω j (v : WkpSpace μ Ω 2 k F) x) ∂μ :=
  WkpSpace.inner_def (u : WkpSpace μ Ω 2 k F) v

/-- The norm of `H^k₀(Ω; F)` is that of `H^k(Ω; F)`. -/
theorem HkZero.norm_def (u : HkZero μ Ω k F) : ‖u‖ = ‖(u : WkpSpace μ Ω 2 k F)‖ :=
  rfl

variable (μ Ω k F) in
/-- The inclusion `L²(Ω; F) → H^{-k}(Ω; F)`, `f ↦ (v ↦ ⟪f, v⟫_{L²})`, of norm at most `1`. -/
def HkNeg.ofLp : Lp F 2 (μ.restrict Ω) →L[ℝ] HkNeg μ Ω k F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (innerSL ℝ f).comp (HkZero.toLpCLM ℝ μ Ω k F)
      map_add' := fun f g ↦ by ext v; simp
      map_smul' := fun c f ↦ by ext v; simp }
    1 fun f ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_comp,
        Function.comp_apply, innerSL_apply_apply]
      exact (norm_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left
        (HkZero.norm_toLpCLM_apply_le v) (norm_nonneg f))

/-- `HkNeg.ofLp f` pairs `v ∈ H^k₀` with `f` in `L²(Ω; F)`. -/
@[simp]
theorem HkNeg.ofLp_apply (f : Lp F 2 (μ.restrict Ω)) (v : HkZero μ Ω k F) :
    HkNeg.ofLp μ Ω k F f v = ⟪f, (v : WkpSpace μ Ω 2 k F).toLp⟫ :=
  rfl

/-- The inclusion `L² → H^{-k}` has norm at most `1`. -/
theorem HkNeg.norm_ofLp_le_one : ‖HkNeg.ofLp μ Ω k F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _


variable [μ.IsAddHaarMeasure]

variable (μ Ω k F) in
/-- The **Riesz isomorphism** `H^k₀(Ω; F) ≃ H^{-k}(Ω; F)`, `u ↦ ⟪u, ·⟫` (Mathlib's
`InnerProductSpace.toDual`). -/
def HkZero.riesz : HkZero μ Ω k F ≃ₗᵢ⋆[ℝ] HkNeg μ Ω k F :=
  InnerProductSpace.toDual ℝ _

/-- The Riesz map sends `u` to `⟪u, ·⟫`. -/
@[simp]
theorem HkZero.riesz_apply (u v : HkZero μ Ω k F) : HkZero.riesz μ Ω k F u v = ⟪u, v⟫ :=
  InnerProductSpace.toDual_apply_apply

/-- The inverse Riesz map represents `ℓ ∈ H^{-k}`: `⟪R⁻¹ ℓ, v⟫ = ℓ v`. -/
theorem HkZero.inner_riesz_symm_apply (ℓ : HkNeg μ Ω k F) (v : HkZero μ Ω k F) :
    ⟪(HkZero.riesz μ Ω k F).symm ℓ, v⟫ = ℓ v :=
  InnerProductSpace.toDual_symm_apply

/-- `H^{-k}(Ω; F)` is a Hilbert space: the inner product is transported from `H^k₀(Ω; F)` along
the Riesz isometry, `⟪ℓ, ℓ'⟫ = ⟪R⁻¹ ℓ, R⁻¹ ℓ'⟫`. It induces the operator norm of the dual (the
Riesz map is an isometry), so no second norm is introduced. (Mathlib has no inner product on
`StrongDual`.) -/
instance HkNeg.instInnerProductSpace : InnerProductSpace ℝ (HkNeg μ Ω k F) where
  inner ℓ ℓ' := ⟪(HkZero.riesz μ Ω k F).symm ℓ, (HkZero.riesz μ Ω k F).symm ℓ'⟫
  norm_sq_eq_re_inner ℓ := by
    rw [← (HkZero.riesz μ Ω k F).symm.norm_map ℓ]
    exact norm_sq_eq_re_inner (𝕜 := ℝ) _
  conj_inner_symm ℓ ℓ' := inner_conj_symm (𝕜 := ℝ) _ _
  add_left ℓ ℓ' ℓ'' := by simp only [map_add, inner_add_left]
  smul_left ℓ ℓ' c := by
    simp only [LinearIsometryEquiv.map_smulₛₗ, inner_smul_left, conj_trivial]

/-- The inner product of `H^{-k}(Ω; F)`, transported along the Riesz isometry. -/
theorem HkNeg.inner_def (ℓ ℓ' : HkNeg μ Ω k F) :
    ⟪ℓ, ℓ'⟫ = ⟪(HkZero.riesz μ Ω k F).symm ℓ, (HkZero.riesz μ Ω k F).symm ℓ'⟫ :=
  rfl

/-- The Riesz map preserves the inner product. -/
@[simp]
theorem HkZero.inner_riesz_riesz (u v : HkZero μ Ω k F) :
    ⟪HkZero.riesz μ Ω k F u, HkZero.riesz μ Ω k F v⟫ = ⟪u, v⟫ := by
  rw [HkNeg.inner_def, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- The pairing of `ℓ ∈ H^{-k}` with `v ∈ H^k₀` is the inner product of `ℓ` with `R v`. -/
theorem HkNeg.inner_riesz (ℓ : HkNeg μ Ω k F) (v : HkZero μ Ω k F) :
    ⟪ℓ, HkZero.riesz μ Ω k F v⟫ = ℓ v := by
  rw [HkNeg.inner_def, LinearIsometryEquiv.symm_apply_apply, HkZero.inner_riesz_symm_apply]

end Hilbert

/-! ### Extension by zero -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The extension by zero of a function in `Lᵖ(Ω)` is in `Lᵖ(Ω')` for `Ω ⊆ Ω'`. -/
theorem memLp_indicator_of_le [OpensMeasurableSpace E] {G : Type*} [NormedAddCommGroup G]
    {g : E → G} (hΩ : Ω ≤ Ω') (hg : MemLp g p (μ.restrict Ω)) :
    MemLp ((Ω : Set E).indicator g) p (μ.restrict Ω') := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict Ω.isOpen.measurableSet, Set.inter_eq_left.2 hΩ]
  exact hg

variable [IsLocallyFiniteMeasure μ] [Fact (1 ≤ p)]

omit [CompleteSpace F] in
/-- **Continuity of the pairing with a test function**: if `aₙ → a` in `Lᵖ(Ω)` (`1 ≤ p`), then
`∫_Ω ψ • aₙ → ∫_Ω ψ • a` for every continuous compactly supported `ψ`. -/
theorem tendsto_setIntegral_smul_of_tendsto_eLpNorm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {a : ℕ → E → G} {a₀ : E → G} (ha : ∀ n, MemLp (a n) p (μ.restrict Ω))
    (ha₀ : MemLp a₀ p (μ.restrict Ω))
    (h : Tendsto (fun n ↦ eLpNorm (fun x ↦ a n x - a₀ x) p (μ.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ω, ψ x • a n x ∂μ) atTop (𝓝 (∫ x in Ω, ψ x • a₀ x ∂μ)) := by
  have e : ∀ {b : E → G} (hb : MemLp b p (μ.restrict Ω)),
      ∫ x in Ω, ψ x • hb.toLp b x ∂μ = ∫ x in Ω, ψ x • b x ∂μ := fun hb ↦
    integral_congr_ae (hb.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have := tendsto_setIntegral_smul_of_tendsto_Lp hψ hψc
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha a₀ ha₀).2 h)
  rw [e ha₀] at this
  exact this.congr fun n ↦ e (ha n)

omit [CompleteSpace F] in
/-- Passing to the limit in the integration by parts, for functions vanishing outside `Ω ⊆ Ω'`:
if `aₙ` has the weak differential `L ∘ bₙ` on `Ω'`, `aₙ` and `bₙ` vanish outside `Ω`, and
`aₙ → a`, `bₙ → b` in `Lᵖ(Ω)`, then the extension of `a` by zero has the weak differential
`L ∘ b'` on `Ω'`, `b'` the extension of `b` by zero. (Stated for general value spaces `G₁`, `G₂`,
since elaborating it for spaces of multilinear maps is expensive.) -/
private theorem hasWeakFDeriv_indicator_of_tendsto {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) (hΩ : Ω ≤ Ω') {a : ℕ → E → G₁} {b : ℕ → E → G₂}
    {a₀ : E → G₁} {b₀ : E → G₂} (hab : ∀ n, HasWeakFDeriv μ Ω' (a n) (fun x ↦ L (b n x)))
    (ha0 : ∀ n, ∀ x ∉ (Ω : Set E), a n x = 0) (hb0 : ∀ n, ∀ x ∉ (Ω : Set E), b n x = 0)
    (ha : ∀ n, MemLp (a n) p (μ.restrict Ω)) (hb : ∀ n, MemLp (b n) p (μ.restrict Ω))
    (ha₀ : MemLp a₀ p (μ.restrict Ω)) (hb₀ : MemLp b₀ p (μ.restrict Ω))
    (hta : Tendsto (fun n ↦ eLpNorm (fun x ↦ a n x - a₀ x) p (μ.restrict Ω)) atTop (𝓝 0))
    (htb : Tendsto (fun n ↦ eLpNorm (fun x ↦ b n x - b₀ x) p (μ.restrict Ω)) atTop (𝓝 0)) :
    HasWeakFDeriv μ Ω' ((Ω : Set E).indicator a₀) (fun x ↦ L ((Ω : Set E).indicator b₀ x)) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hΩ'm : MeasurableSet (Ω' : Set E) := Ω'.isOpen.measurableSet
  have hli := locallyIntegrableOn_of_memLp_restrict (memLp_indicator_of_le hΩ ha₀) Fact.out
  have hli1 := locallyIntegrableOn_of_memLp_restrict (memLp_indicator_of_le hΩ hb₀) Fact.out
  refine ⟨(L : G₂ →L[ℝ] E →L[ℝ] G₁).locallyIntegrableOn_comp hli1, fun v ↦ ?_⟩
  let C : G₂ →L[ℝ] G₁ := (ContinuousLinearMap.apply ℝ G₁ v).comp (L : G₂ →L[ℝ] E →L[ℝ] G₁)
  refine ⟨hli, C.locallyIntegrableOn_comp hli1, fun ψ ↦ ?_⟩
  have hψ' : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hL := tendsto_setIntegral_smul_of_tendsto_eLpNorm hψ'
    (ψ.hasCompactSupport.fderiv_apply ℝ v) ha ha₀ hta
  have hR := (tendsto_setIntegral_smul_of_tendsto_eLpNorm ψ.continuous ψ.hasCompactSupport
    (fun n ↦ C.comp_memLp' (hb n)) (C.comp_memLp' hb₀)
    (tendsto_eLpNorm_zero_of_ae_le_mul ‖C‖
      (fun n ↦ ((C.comp_memLp' (hb n)).sub (C.comp_memLp' hb₀)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun x ↦ by
      simp only [Function.comp_apply, ← map_sub]
      exact C.le_opNorm _) htb)).neg
  have hn : ∀ n, ∫ x in Ω, fderiv ℝ ψ x v • a n x ∂μ =
      -∫ x in Ω, ψ x • (C ∘ b n) x ∂μ := by
    intro n
    have hw := ((hab n).hasWeakLineDeriv v).setIntegral_fderiv_smul_eq ψ
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ'm hΩ
      (fun x hx ↦ by simp [ha0 n x hx.2]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ'm hΩ
      (fun x hx ↦ by simp [hb0 n x hx.2])] at hw
    exact hw
  have key := tendsto_nhds_unique (hL.congr hn) hR
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ'm hΩ
      (fun x hx ↦ by simp [Set.indicator_of_notMem hx.2]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ'm hΩ
      (fun x hx ↦ by simp [Set.indicator_of_notMem hx.2])]
  refine Eq.trans (setIntegral_congr_fun hΩm fun x hx ↦ ?_) (key.trans ?_)
  · simp only [Set.indicator_of_mem hx]
  · congr 1
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    simp only [Set.indicator_of_mem hx, Function.comp_apply]
    rfl

variable [μ.IsAddHaarMeasure]

/-- **Extension by zero**: for `f ∈ W₀^{k,p}(Ω)` (`1 ≤ p`) and `Ω ⊆ Ω'`, the weak differentials
of the extension of `f` by zero on `Ω'` are the extensions by zero of the weak differentials of
`f`. (Pass to the limit in the integration by parts for the approximating test functions.) -/
theorem MemWkpZero.hasWeakFTaylorSeriesUpTo_indicator (h : MemWkpZero μ Ω p k f)
    (hΩ : Ω ≤ Ω') :
    HasWeakFTaylorSeriesUpTo μ Ω' k ((Ω : Set E).indicator f)
      (fun j ↦ (Ω : Set E).indicator (weakIteratedFDeriv μ Ω j f)) := by
  obtain ⟨hf, φ, hφ⟩ := h
  refine ⟨fun x ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hx : x ∈ (Ω : Set E)
    · simp [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]
      exact (map_zero _).symm
  exact hasWeakFDeriv_indicator_of_tendsto
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F) hΩ
    (fun n ↦ (hasWeakFTaylorSeriesUpTo_iteratedFDeriv (μ := μ) (Ω := Ω') (k := k)
      ((φ n).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn).2 j hj)
    (fun n x hx ↦ iteratedFDeriv_testFunction_eq_zero (φ n) j hx)
    (fun n x hx ↦ iteratedFDeriv_testFunction_eq_zero (φ n) (j + 1) hx)
    (fun n ↦ memLp_iteratedFDeriv_testFunction (φ n) j)
    (fun n ↦ memLp_iteratedFDeriv_testFunction (φ n) (j + 1))
    (hf.memLp_weakIteratedFDeriv hj.le) (hf.memLp_weakIteratedFDeriv hj) (hφ j hj.le)
    (hφ (j + 1) hj)


/-- **Extension by zero**: for `f ∈ W₀^{k,p}(Ω)` (`1 ≤ p`) and `Ω ⊆ Ω'`, the extension of `f` by
zero is in `W^{k,p}(Ω')`. For `Ω' = ⊤` this is the extension by zero to the whole space. -/
theorem MemWkpZero.memWkp_indicator (h : MemWkpZero μ Ω p k f) (hΩ : Ω ≤ Ω') :
    MemWkp μ Ω' p k ((Ω : Set E).indicator f) :=
  memWkp_iff.2 ⟨_, h.hasWeakFTaylorSeriesUpTo_indicator hΩ, fun _ hj ↦
    memLp_indicator_of_le hΩ (h.1.memLp_weakIteratedFDeriv hj)⟩

/-- The weak differentials of the extension by zero are the extensions by zero of the weak
differentials, a.e. on `Ω'`. -/
theorem MemWkpZero.weakIteratedFDeriv_indicator_ae_eq (h : MemWkpZero μ Ω p k f) (hΩ : Ω ≤ Ω')
    {j : ℕ} (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω' j ((Ω : Set E).indicator f) =ᵐ[μ.restrict Ω']
      (Ω : Set E).indicator (weakIteratedFDeriv μ Ω j f) :=
  (h.hasWeakFTaylorSeriesUpTo_indicator hΩ).weakIteratedFDeriv_ae_eq hj

/-- **Monotonicity in the domain**: `W₀^{k,p}(Ω) ⊆ W₀^{k,p}(Ω')` for `Ω ⊆ Ω'` (`1 ≤ p`), via
extension by zero. The approximating test functions are those of `f`, viewed in `𝓓(Ω', F)`. -/
theorem MemWkpZero.indicator (h : MemWkpZero μ Ω p k f) (hΩ : Ω ≤ Ω') :
    MemWkpZero μ Ω' p k ((Ω : Set E).indicator f) := by
  obtain ⟨φ, hφ⟩ := h.2
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hres : (μ.restrict Ω').restrict Ω = μ.restrict Ω := by
    rw [Measure.restrict_restrict hΩm, Set.inter_eq_left.2 hΩ]
  have hmono : ∀ n, ((TestFunction.monoCLM ℝ (φ n) : 𝓓(Ω', F)) : E → F) = φ n := fun n ↦ by
    simp [hΩ]
  refine ⟨h.memWkp_indicator hΩ, fun n ↦ TestFunction.monoCLM ℝ (φ n), fun j hj ↦
    (hφ j hj).congr fun n ↦ ?_⟩
  rw [← hres]
  refine (eLpNorm_indicator_eq_eLpNorm_restrict (μ := μ.restrict Ω') (p := p)
    (f := fun x ↦ iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x)
    hΩm.nullMeasurableSet).symm.trans
    (eLpNorm_congr_ae ?_)
  filter_upwards [h.weakIteratedFDeriv_indicator_ae_eq hΩ hj] with x hx
  rw [hx, hmono]
  by_cases hxΩ : x ∈ (Ω : Set E)
  · simp only [Set.indicator_of_mem hxΩ]
  · simp only [Set.indicator_of_notMem hxΩ, iteratedFDeriv_testFunction_eq_zero (φ n) j hxΩ,
      sub_zero]

end Extension

end PDEResLib


