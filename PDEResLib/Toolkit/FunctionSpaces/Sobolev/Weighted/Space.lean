import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Weight

/-!
# Weighted Sobolev spaces `W^{k,p}(Ω, w; F)`

Let `E` be a finite-dimensional real normed space with its Borel σ-algebra, `μ` a measure on `E`,
`Ω : Opens E`, `w` a continuous weight on `Ω` (`Sobolev/Weighted/Weight.lean`) and `F` a real
Banach space. A function `f` is in the **weighted Sobolev space** `W^{k,p}(Ω, w; F)` if it has weak
differentials `D^j f` up to order `k` on `Ω` (with respect to `μ`, `Sobolev/Basic/MemWkp.lean`)
and every `D^j f` lies in `Lᵖ(w μ)`, `w μ = w dx` on `Ω`. This is the standard definition (Kufner);
for continuous positive weights the space of weak differentials is the one of the unweighted
theory, only the integrability is measured with `w`. For `w = 1` it is `W^{k,p}(Ω; F)`
(`memWeightedWkp_one_iff`).

## Main definitions

* `PDEResLib.MemWeightedWkp μ w p k f`: `f ∈ W^{k,p}(Ω, w; F)`.
* `PDEResLib.WeightedWkp μ w p k F`: the subspace `{u | MemWeightedWkp μ w p k u}` of
  `Lᵖ(w μ; F)`.
* `PDEResLib.WeightedWkpSpace μ w p k F`: a type synonym (a one-field structure) for it, with the
  **weighted Sobolev norm** `‖u‖ = (Σ_{j ≤ k} ‖|D^j u|_F‖_{Lᵖ(w μ)}ᵖ)^{1/p}`, the derivatives being
  measured in the norm of `FrobeniusMultilinear E F j` (inner-product space `E`), as for
  `WkpSpace`.
* `WeightedWkpSpace.derivLp j hj u ∈ Lᵖ(w μ; FrobeniusMultilinear E F j)` (`derivLpCLM 𝕜`),
  `WeightedWkpSpace.toLp` (`toLpCLM 𝕜`) and the inclusions
  `WeightedWkpSpace.inclusion 𝕜 : W^{k',p}_w → W^{k,p}_w`, `k ≤ k'`, `𝕜`-linear continuous maps.

## Main results

* `MemWeightedWkp.congr_ae`, `.add`, `.neg`, `.sub`, `.const_smul`, `memWeightedWkp_zero`,
  `MemWeightedWkp.of_le`, `MemWeightedWkp.memLp_weakIteratedFDeriv` and the linearity of the chosen
  weak differentials; `memWeightedWkp_one_iff`.
* `WeightedWkpSpace.toLp_injective`: an element is determined by its class in `Lᵖ(w μ)` (the
  weighted space is a space of functions).
* `WeightedWkpSpace.norm_sq_eq_sum`: `‖u‖² = Σ_{j ≤ k} ‖D^j u‖²_{L²(w μ)}` for `p = 2`, and its
  coordinate form on `ℝⁿ`, `WeightedWkpSpace.norm_sq_eq_sum_euclidean`:
  `‖u‖² = Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫_Ω w |∂_{i 0} ⋯ ∂_{i (j-1)} u|²` (ordered tuples of
  coordinate directions).
* `WeightedWkpSpace.instCompleteSpace`: **completeness** (`1 ≤ p`, `μ` locally finite), and
  `WeightedWkpSpace.instInnerProductSpace`: `H^k_w = W^{k,2}_w` is a Hilbert space with
  `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω w ⟪D^j u, D^j v⟫_F` (`WeightedWkpSpace.inner_def`).
* `WeightedWkpSpace.norm_inclusion_le`: the inclusions have norm at most `1`.

## Implementation notes

* **Scalars.** `Module 𝕜`, `NormedSpace 𝕜` and `InnerProductSpace 𝕜` (`𝕜 = ℝ` or `ℂ`) are single
  generic instances, as for `WkpSpace`; the real structure is the case `𝕜 = ℝ`. The continuous
  linear maps `toLpCLM`, `derivLpCLM`, `inclusion` take `𝕜` as their first explicit argument.
* Completeness uses that `Lᵖ(w μ)`-convergence implies `L¹`-convergence on compact subsets of
  `Ω` (`ContinuousWeight.locallyIntegrableOn_of_memLp`): the weight is bounded below there. This is
  why the weight is bundled with its continuity and positivity (`ContinuousWeight`).
* Elements are classes in `Lᵖ(w μ)`; since `w > 0` on `Ω`, `w μ` and `μ.restrict Ω` have the same
  null sets, so weak differentials of such classes are well defined.
* The construction follows `Sobolev/Basic/Space.lean` with `Lᵖ(Ω)` replaced by `Lᵖ(w μ)`; the
  passage to the limit in the integration-by-parts identity pairs against `ψ / w`
  (`ContinuousWeight.setIntegral_smul_eq_integral_div_smul`).
-/

open MeasureTheory TopologicalSpace Filter Topology Distributions
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The predicate -/

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω} {p : ℝ≥0∞} {k j : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f g : E → F}

/-- **`f ∈ W^{k,p}(Ω, w; F)`**: `f` has weak differentials `D j` up to order `k` on `Ω` with
respect to `μ`, and every `D j` is in `Lᵖ(w μ)`. -/
def MemWeightedWkp (μ : Measure E) (w : ContinuousWeight Ω) (p : ℝ≥0∞) (k : ℕ) (f : E → F) :
    Prop :=
  ∃ D : (j : ℕ) → E → E [×j]→L[ℝ] F, HasWeakFTaylorSeriesUpTo μ Ω k f D ∧
    ∀ j ≤ k, MemLp (D j) p (w.measure μ)

/-- `W^{k',p}_w ⊆ W^{k,p}_w` for `k ≤ k'`. -/
theorem MemWeightedWkp.of_le (h : MemWeightedWkp μ w p k f) (hjk : j ≤ k) :
    MemWeightedWkp μ w p j f :=
  let ⟨D, hD, hp⟩ := h
  ⟨D, hD.of_le hjk, fun i hi ↦ hp i (hi.trans hjk)⟩

/-- The zero function is in `W^{k,p}(Ω, w; F)`. -/
theorem memWeightedWkp_zero : MemWeightedWkp μ w p k (0 : E → F) :=
  ⟨0, .zero, fun i _ ↦ MemLp.zero (ε := E [×i]→L[ℝ] F)⟩

/-- `W^{k,p}(Ω, w)` is closed under negation. -/
theorem MemWeightedWkp.neg (h : MemWeightedWkp μ w p k f) : MemWeightedWkp μ w p k (-f) :=
  let ⟨D, hD, hp⟩ := h
  ⟨-D, hD.neg, fun i hi ↦ (hp i hi).neg⟩

/-- `W^{k,p}(Ω, w)` is closed under multiplication by a constant of any normed field `𝕜` acting
on `F` (commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued `f`. -/
theorem MemWeightedWkp.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : MemWeightedWkp μ w p k f) :
    MemWeightedWkp μ w p k (c • f) :=
  let ⟨D, hD, hp⟩ := h
  ⟨c • D, hD.const_smul c, fun i hi ↦ (hp i hi).const_smul c⟩

/-- `W^{k,p}(Ω, w)` is closed under addition. -/
theorem MemWeightedWkp.add [OpensMeasurableSpace E] (hf : MemWeightedWkp μ w p k f)
    (hg : MemWeightedWkp μ w p k g) : MemWeightedWkp μ w p k (f + g) :=
  let ⟨D₁, hD₁, hp₁⟩ := hf
  let ⟨D₂, hD₂, hp₂⟩ := hg
  ⟨D₁ + D₂, hD₁.add hD₂, fun i hi ↦ MemLp.add (ε := E [×i]→L[ℝ] F) (hp₁ i hi) (hp₂ i hi)⟩

/-- `W^{k,p}(Ω, w)` is closed under subtraction. -/
theorem MemWeightedWkp.sub [OpensMeasurableSpace E] (hf : MemWeightedWkp μ w p k f)
    (hg : MemWeightedWkp μ w p k g) : MemWeightedWkp μ w p k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- Membership in `W^{k,p}(Ω, w)` only depends on the a.e. class of `f` on `Ω`. -/
theorem MemWeightedWkp.congr_ae (h : MemWeightedWkp μ w p k f) (hfg : f =ᵐ[μ.restrict Ω] g) :
    MemWeightedWkp μ w p k g := by
  obtain ⟨D, hD, hp⟩ := h
  have hD' := hD.congr_ae hfg
  exact ⟨_, hD', fun i hi ↦ (hp i hi).ae_eq ((w.ae_measure_iff μ).2
    (hD.ae_eq_of_ae_eq hD' hfg hi))⟩

/-- A function in `W^{k,p}(Ω, w)` has weak differentials up to order `k`. -/
theorem MemWeightedWkp.hasWeakFTaylorSeriesUpTo (h : MemWeightedWkp μ w p k f) :
    HasWeakFTaylorSeriesUpTo μ Ω k f (fun j ↦ weakIteratedFDeriv μ Ω j f) :=
  let ⟨_, hD, _⟩ := h
  hD.weakIteratedFDeriv

/-- The chosen weak differentials of `f ∈ W^{k,p}(Ω, w)` are in `Lᵖ(w μ)`. -/
theorem MemWeightedWkp.memLp_weakIteratedFDeriv (h : MemWeightedWkp μ w p k f) (hj : j ≤ k) :
    MemLp (weakIteratedFDeriv μ Ω j f) p (w.measure μ) :=
  let ⟨_, hD, hp⟩ := h
  (hp j hj).ae_eq ((w.ae_measure_iff μ).2 (hD.weakIteratedFDeriv_ae_eq hj).symm)

/-- A function in `W^{k,p}(Ω, w)` is in `Lᵖ(w μ)`. -/
theorem MemWeightedWkp.memLp (h : MemWeightedWkp μ w p k f) : MemLp f p (w.measure μ) := by
  have := (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F).comp_memLp'
    (h.memLp_weakIteratedFDeriv (Nat.zero_le k))
  simpa [Function.comp_def, weakIteratedFDeriv_zero_apply] using this

/-- `D^j (f + g) = D^j f + D^j g` a.e. on `Ω`. -/
theorem MemWeightedWkp.weakIteratedFDeriv_add (hf : MemWeightedWkp μ w p k f)
    (hg : MemWeightedWkp μ w p k g) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (f + g) =ᵐ[μ.restrict Ω]
      weakIteratedFDeriv μ Ω j f + weakIteratedFDeriv μ Ω j g :=
  (hf.hasWeakFTaylorSeriesUpTo.add hg.hasWeakFTaylorSeriesUpTo).weakIteratedFDeriv_ae_eq hj

/-- `D^j (c • f) = c • D^j f` a.e. on `Ω`, for a constant `c` of any normed field `𝕜` acting on
`F` (commuting with the real scalars). -/
theorem MemWeightedWkp.weakIteratedFDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : MemWeightedWkp μ w p k f)
    (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (c • f) =ᵐ[μ.restrict Ω] c • weakIteratedFDeriv μ Ω j f :=
  (h.hasWeakFTaylorSeriesUpTo.const_smul c).weakIteratedFDeriv_ae_eq hj

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **The trivial weight**: `W^{k,p}(Ω, 1; F) = W^{k,p}(Ω; F)`. -/
theorem memWeightedWkp_one_iff : MemWeightedWkp μ (ContinuousWeight.one Ω) p k f ↔
    MemWkp μ Ω p k f := by
  rw [MemWeightedWkp, ContinuousWeight.measure_one, memWkp_iff]

end Predicate

/-! ### The subspace of `Lᵖ(w μ)` -/

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} (w : ContinuousWeight Ω)
  {p : ℝ≥0∞} {k k' : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ p k F) in
/-- The **weighted Sobolev space** `W^{k,p}(Ω, w; F)` as a subspace of `Lᵖ(w μ; F)`. -/
def WeightedWkp : Submodule ℝ (Lp F p (w.measure μ)) where
  carrier := {u | MemWeightedWkp μ w p k u}
  add_mem' hu hv := (MemWeightedWkp.add hu hv).congr_ae
    ((w.ae_measure_iff μ).1 (Lp.coeFn_add _ _).symm)
  zero_mem' := memWeightedWkp_zero.congr_ae ((w.ae_measure_iff μ).1 (Lp.coeFn_zero _ _ _).symm)
  smul_mem' c _ hu := (hu.const_smul c).congr_ae ((w.ae_measure_iff μ).1 (Lp.coeFn_smul _ _).symm)

/-- `WeightedWkp` is closed under multiplication by scalars of any normed field `𝕜` acting on `F`
(commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued functions. -/
theorem smul_mem_WeightedWkp {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) {u : Lp F p (w.measure μ)} (hu : u ∈ WeightedWkp μ w p k F) :
    c • u ∈ WeightedWkp μ w p k F :=
  (MemWeightedWkp.const_smul c hu).congr_ae ((w.ae_measure_iff μ).1 (Lp.coeFn_smul _ _).symm)

/-- Membership in `WeightedWkp`. -/
theorem mem_WeightedWkp_iff {u : Lp F p (w.measure μ)} :
    u ∈ WeightedWkp μ w p k F ↔ MemWeightedWkp μ w p k u :=
  Iff.rfl

/-- `W^{k',p}_w ⊆ W^{k,p}_w` for `k ≤ k'`. -/
theorem WeightedWkp_anti (h : k ≤ k') : WeightedWkp μ w p k' F ≤ WeightedWkp μ w p k F :=
  fun _ hu ↦ MemWeightedWkp.of_le hu h

end Subspace

/-! ### The bundled weighted Sobolev space -/

/-- The **weighted Sobolev space** `W^{k,p}(Ω, w; F)` with its weighted Sobolev norm: a type
synonym (a one-field structure) for the subspace `WeightedWkp μ w p k F` of `Lᵖ(w μ; F)`. -/
structure WeightedWkpSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) {Ω : Opens E}
    (w : ContinuousWeight Ω) (p : ℝ≥0∞) (k : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] where
  /-- View an element of `WeightedWkp μ w p k F` as an element of the weighted Sobolev space. -/
  toWeightedWkpSpace ::
  /-- The element of `WeightedWkp μ w p k F ⊆ Lᵖ(w μ; F)` underlying an element of the space. -/
  ofWeightedWkpSpace : WeightedWkp μ w p k F

namespace WeightedWkpSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω}
  {p : ℝ≥0∞} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ w p k F) in
/-- `ofWeightedWkpSpace` and `toWeightedWkpSpace` as an equivalence. -/
@[simps]
protected def equiv : WeightedWkpSpace μ w p k F ≃ WeightedWkp μ w p k F where
  toFun := ofWeightedWkpSpace
  invFun := toWeightedWkpSpace
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive group structure, transported from `WeightedWkp`. -/
instance instAddCommGroup : AddCommGroup (WeightedWkpSpace μ w p k F) :=
  (WeightedWkpSpace.equiv μ w p k F).addCommGroup

/-- The module structure over any normed field `𝕜` acting on `F` (commuting with the real
scalars), on the underlying classes in `Lᵖ(w μ)`: for `𝕜 = ℝ` the real vector space structure of
the submodule `WeightedWkp`, for `ℂ`-valued functions the complex one. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    Module 𝕜 (WeightedWkpSpace μ w p k F) :=
  letI : SMul 𝕜 (WeightedWkpSpace μ w p k F) :=
    ⟨fun c u ↦ toWeightedWkpSpace ⟨c • (u.ofWeightedWkpSpace : Lp F p (w.measure μ)),
      smul_mem_WeightedWkp w c u.ofWeightedWkpSpace.property⟩⟩
  fast_instance% Function.Injective.module 𝕜
    { toFun := fun u : WeightedWkpSpace μ w p k F ↦ (u.ofWeightedWkpSpace : Lp F p (w.measure μ))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun u v h ↦ by cases u; cases v; exact congrArg toWeightedWkpSpace (Subtype.ext h))
    fun _ _ ↦ rfl

/-- The successive scalar actions of `R` and `𝕜` are compatible with scalar multiplication on
`WeightedWkpSpace μ w p k F`. -/
instance instIsScalarTower {R 𝕜 : Type*} [NormedField R] [NormedField 𝕜] [NormedSpace R F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ R F] [SMulCommClass ℝ 𝕜 F] [SMul R 𝕜]
    [IsScalarTower R 𝕜 F] : IsScalarTower R 𝕜 (WeightedWkpSpace μ w p k F) :=
  ⟨fun c d u ↦ congrArg toWeightedWkpSpace (Subtype.ext (smul_assoc c d
    (u.ofWeightedWkpSpace : Lp F p (w.measure μ))))⟩

/-- The class in `Lᵖ(w μ; F)` of an element of the weighted Sobolev space. -/
def toLp (u : WeightedWkpSpace μ w p k F) : Lp F p (w.measure μ) :=
  u.ofWeightedWkpSpace

/-- An element of the weighted Sobolev space as a function (its `Lᵖ(w μ)` representative). -/
instance : CoeFun (WeightedWkpSpace μ w p k F) (fun _ ↦ E → F) :=
  ⟨fun u ↦ u.toLp⟩

/-- The function of an element is that of its class in `Lᵖ(w μ)`. -/
theorem coeFn_def (u : WeightedWkpSpace μ w p k F) : (u : E → F) = u.toLp := rfl

/-- **The weighted Sobolev space is a space of functions**: an element is determined by its
class in `Lᵖ(w μ)`. -/
theorem toLp_injective : Function.Injective (toLp : WeightedWkpSpace μ w p k F → _) :=
  fun u v h ↦ by
    cases u; cases v
    exact congrArg toWeightedWkpSpace (Subtype.ext h)

/-- Extensionality through the class in `Lᵖ(w μ)`. -/
@[ext]
theorem ext {u v : WeightedWkpSpace μ w p k F} (h : u.toLp = v.toLp) : u = v :=
  toLp_injective h

/-- An element of the weighted Sobolev space is a weighted Sobolev function. -/
theorem memWeightedWkp (u : WeightedWkpSpace μ w p k F) : MemWeightedWkp μ w p k u :=
  u.ofWeightedWkpSpace.property

/-- `toLp` maps `0` to `0`. -/
@[simp] theorem toLp_zero : (0 : WeightedWkpSpace μ w p k F).toLp = 0 := rfl

/-- `toLp` is additive. -/
@[simp]
theorem toLp_add (u v : WeightedWkpSpace μ w p k F) : (u + v).toLp = u.toLp + v.toLp := rfl

/-- `toLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
@[simp]
theorem toLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (u : WeightedWkpSpace μ w p k F) : (c • u).toLp = c • u.toLp := rfl

variable (μ w p k F) in
/-- `WeightedWkpSpace.toLp` as a linear map. -/
@[simps]
def toLpₗ : WeightedWkpSpace μ w p k F →ₗ[ℝ] Lp F p (w.measure μ) where
  toFun := toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of the weighted Sobolev space built from a weighted Sobolev function. -/
def ofMemWeightedWkp {f : E → F} (h : MemWeightedWkp μ w p k f) : WeightedWkpSpace μ w p k F :=
  toWeightedWkpSpace ⟨h.memLp.toLp f,
    h.congr_ae ((w.ae_measure_iff μ).1 h.memLp.coeFn_toLp.symm)⟩

/-- `ofMemWeightedWkp h` is represented by `f`. -/
theorem coeFn_ofMemWeightedWkp {f : E → F} (h : MemWeightedWkp μ w p k f) :
    (ofMemWeightedWkp h : E → F) =ᵐ[w.measure μ] f :=
  h.memLp.coeFn_toLp

variable (μ w p F) in
/-- The inclusion `W^{k',p}_w → W^{k,p}_w` for `k ≤ k'`, as a linear map. -/
def inclusionₗ {k' : ℕ} (h : k ≤ k') :
    WeightedWkpSpace μ w p k' F →ₗ[ℝ] WeightedWkpSpace μ w p k F where
  toFun u := toWeightedWkpSpace ⟨u.toLp, WeightedWkp_anti w h u.ofWeightedWkpSpace.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion does not change the class in `Lᵖ(w μ)`. -/
@[simp]
theorem toLp_inclusionₗ {k' : ℕ} (h : k ≤ k') (u : WeightedWkpSpace μ w p k' F) :
    (inclusionₗ μ w p F h u).toLp = u.toLp := rfl

end Algebraic

/-! ### The weak differentials as elements of `Lᵖ(w μ)` -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω}
  {p : ℝ≥0∞} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The weak differentials up to order `k`, with values in `FrobeniusMultilinear E F j`, are in
`Lᵖ(w μ)`. -/
theorem memLp_toFrobenius_weakIteratedFDeriv (u : WeightedWkpSpace μ w p k F) {j : ℕ}
    (hj : j ≤ k) :
    MemLp (fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)) p
      (w.measure μ) :=
  ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm :
    (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j).comp_memLp'
      (u.memWeightedWkp.memLp_weakIteratedFDeriv hj)

/-- The weak `j`-th differential `D^j u` (`j ≤ k`), measured pointwise in the norm of
`FrobeniusMultilinear E F j`, as an element of `Lᵖ(w μ; FrobeniusMultilinear E F j)`. -/
def derivLp (j : ℕ) (hj : j ≤ k) (u : WeightedWkpSpace μ w p k F) :
    Lp (FrobeniusMultilinear E F j) p (w.measure μ) :=
  (u.memLp_toFrobenius_weakIteratedFDeriv hj).toLp _

/-- `derivLp j hj u` is represented by `D^j u`. -/
theorem coeFn_derivLp (j : ℕ) (hj : j ≤ k) (u : WeightedWkpSpace μ w p k F) :
    (derivLp j hj u : E → FrobeniusMultilinear E F j) =ᵐ[w.measure μ]
      fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x) :=
  MemLp.coeFn_toLp _

/-- `D^0 u` is `u`. -/
theorem norm_derivLp_zero (u : WeightedWkpSpace μ w p k F) :
    ‖derivLp 0 (Nat.zero_le k) u‖ = ‖u.toLp‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_derivLp 0 _ u)]
  congr 1
  refine eLpNorm_congr_norm_ae
    (u.memLp_toFrobenius_weakIteratedFDeriv (Nat.zero_le k)).aestronglyMeasurable
    (Lp.aestronglyMeasurable u.toLp) (Eventually.of_forall fun x ↦ ?_)
  rw [weakIteratedFDeriv_zero_apply,
    FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin0_symm]

/-- `D^j (u + v) = D^j u + D^j v` in `Lᵖ(w μ)`. -/
theorem derivLp_add (j : ℕ) (hj : j ≤ k) (u v : WeightedWkpSpace μ w p k F) :
    derivLp j hj (u + v) = derivLp j hj u + derivLp j hj v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_derivLp j hj (u + v), coeFn_derivLp j hj u, coeFn_derivLp j hj v,
    Lp.coeFn_add (derivLp j hj u) (derivLp j hj v),
    (w.ae_measure_iff μ).2 (weakIteratedFDeriv_congr_ae (j := j)
      ((w.ae_measure_iff μ).1 (Lp.coeFn_add u.toLp v.toLp))),
    (w.ae_measure_iff μ).2 (u.memWeightedWkp.weakIteratedFDeriv_add v.memWeightedWkp hj)]
    with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h1, h2, h3, coeFn_def, toLp_add, h5, h6]
  rfl

/-- `D^j (c • u) = c • D^j u` in `Lᵖ(w μ)`, for scalars of any normed field `𝕜` acting on `F`
(commuting with the real scalars). -/
theorem derivLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (j : ℕ) (hj : j ≤ k) (c : 𝕜) (u : WeightedWkpSpace μ w p k F) :
    derivLp j hj (c • u) = c • derivLp j hj u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_derivLp j hj (c • u), coeFn_derivLp j hj u,
    Lp.coeFn_smul c (derivLp j hj u),
    (w.ae_measure_iff μ).2 (weakIteratedFDeriv_congr_ae (j := j)
      ((w.ae_measure_iff μ).1 (Lp.coeFn_smul c u.toLp))),
    (w.ae_measure_iff μ).2 (u.memWeightedWkp.weakIteratedFDeriv_const_smul c hj)]
    with x h1 h2 h3 h4 h5
  rw [h3, Pi.smul_apply, h1, h2, coeFn_def, toLp_smul, h4, h5]
  rfl

variable (μ w p k F) in
/-- `WeightedWkpSpace.derivLp` as a linear map. -/
@[simps]
def derivLpₗ (j : ℕ) (hj : j ≤ k) :
    WeightedWkpSpace μ w p k F →ₗ[ℝ] Lp (FrobeniusMultilinear E F j) p (w.measure μ) where
  toFun := derivLp j hj
  map_add' := derivLp_add j hj
  map_smul' := derivLp_smul j hj

variable (μ w p k F) in
/-- The weak differentials `(D^j u)_{j ≤ k}`, as a linear map into
`PiLp p (fun j ↦ Lᵖ(w μ; FrobeniusMultilinear E F j))`. It defines the weighted Sobolev norm. -/
def toPiLp : WeightedWkpSpace μ w p k F →ₗ[ℝ]
    PiLp p (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) p (w.measure μ)) :=
  (WithLp.linearEquiv p ℝ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun j : Fin (k + 1) ↦ derivLpₗ μ w p k F j (Nat.lt_succ_iff.1 j.isLt)

/-- The components of `toPiLp`. -/
@[simp]
theorem toPiLp_apply (u : WeightedWkpSpace μ w p k F) (j : Fin (k + 1)) :
    toPiLp μ w p k F u j = derivLp j (Nat.lt_succ_iff.1 j.isLt) u := rfl

/-- `toPiLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
theorem toPiLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (u : WeightedWkpSpace μ w p k F) :
    toPiLp μ w p k F (c • u) = c • toPiLp μ w p k F u :=
  WithLp.ofLp_injective p <| funext fun j ↦ by
    rw [WithLp.ofLp_smul, Pi.smul_apply]
    exact derivLp_smul j (Nat.lt_succ_iff.1 j.isLt) c u

/-- `toPiLp` is injective, since its order-`0` component determines `u`. -/
theorem toPiLp_injective : Function.Injective (toPiLp μ w p k F) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have h0 : derivLp 0 (Nat.zero_le k) u = 0 := congrArg (fun G ↦ G ⟨0, Nat.succ_pos k⟩) hu
  refine ext ?_
  rw [toLp_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_derivLp 0 (Nat.zero_le k) u, Lp.coeFn_zero (FrobeniusMultilinear E F 0) p
    (w.measure μ), Lp.coeFn_zero F p (w.measure μ)] with x h1 h2 h3
  rw [h3, Pi.zero_apply]
  rw [h0, h2, weakIteratedFDeriv_zero_apply] at h1
  have := congrArg norm h1
  rw [FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin0_symm] at this
  simpa [coeFn_def] using this.symm

variable [Fact (1 ≤ p)]

/-- The **weighted Sobolev norm**, induced by `WeightedWkpSpace.toPiLp`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedWkpSpace μ w p k F) :=
  NormedAddCommGroup.induced _ _ (toPiLp μ w p k F) toPiLp_injective

/-- The weighted Sobolev norm is the norm of `toPiLp`. -/
theorem norm_def (u : WeightedWkpSpace μ w p k F) : ‖u‖ = ‖toPiLp μ w p k F u‖ := rfl

/-- The normed space structure over any normed field `𝕜` acting on `F` (commuting with the real
scalars): `toPiLp` commutes with the scalars of `𝕜` (`toPiLp_smul`). For `𝕜 = ℝ` this is the
structure induced by `toPiLp` (`NormedSpace.induced`). -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    NormedSpace 𝕜 (WeightedWkpSpace μ w p k F) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toPiLp_smul]
    exact norm_smul_le c _

variable (μ w p k F) in
/-- `WeightedWkpSpace.toPiLp` as a linear isometry. -/
def toPiLpₗᵢ : WeightedWkpSpace μ w p k F →ₗᵢ[ℝ]
    PiLp p (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) p (w.measure μ)) where
  toLinearMap := toPiLp μ w p k F
  norm_map' _ := rfl

/-- The weighted Sobolev norm for `p < ∞`: `‖u‖ = (Σ_{j ≤ k} ‖D^j u‖_{Lᵖ(w μ)}ᵖ)^{1/p}`. -/
theorem norm_eq_sum (hp : p ≠ ∞) (u : WeightedWkpSpace μ w p k F) :
    ‖u‖ = (∑ j : Fin (k + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u‖ ^ p.toReal) ^
      (1 / p.toReal) := by
  rw [norm_def, PiLp.norm_eq_sum (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp)]
  rfl

/-- The squared norm of `W^{k,2}_w`: `‖u‖² = Σ_{j ≤ k} ‖D^j u‖²_{L²(w μ)}`. -/
theorem norm_sq_eq_sum (u : WeightedWkpSpace μ w 2 k F) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u‖ ^ 2 := by
  rw [norm_def, PiLp.norm_sq_eq_of_L2]
  rfl

/-- `‖D^j u‖_{Lᵖ(w μ)} ≤ ‖u‖`. -/
theorem norm_derivLp_le (j : ℕ) (hj : j ≤ k) (u : WeightedWkpSpace μ w p k F) :
    ‖derivLp j hj u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le (toPiLp μ w p k F u) ⟨j, Nat.lt_succ_of_le hj⟩

/-- `‖u‖_{Lᵖ(w μ)} ≤ ‖u‖`. -/
theorem norm_toLp_le (u : WeightedWkpSpace μ w p k F) : ‖u.toLp‖ ≤ ‖u‖ :=
  (norm_derivLp_zero u).symm.trans_le (norm_derivLp_le 0 _ u)

/-- `D^j u` depends continuously on `u`. -/
theorem continuous_derivLp (j : ℕ) (hj : j ≤ k) :
    Continuous (derivLp j hj : WeightedWkpSpace μ w p k F → _) :=
  ((derivLpₗ μ w p k F j hj).mkContinuous 1 fun u ↦ by
    simpa using norm_derivLp_le j hj u).continuous

/-! ### The inclusion `W^{k',p}_w → W^{k,p}_w` -/

section Inclusion

variable {k' : ℕ}

omit [Fact (1 ≤ p)] in
/-- The weak differentials do not depend on the order of the space. -/
theorem derivLp_inclusionₗ (h : k ≤ k') (j : ℕ) (hj : j ≤ k)
    (u : WeightedWkpSpace μ w p k' F) :
    derivLp j hj (inclusionₗ μ w p F h u) = derivLp j (hj.trans h) u := rfl

/-- The inclusion `W^{k',p}_w → W^{k,p}_w` does not increase the norm. -/
theorem norm_inclusionₗ_le (h : k ≤ k') (u : WeightedWkpSpace μ w p k' F) :
    ‖inclusionₗ μ w p F h u‖ ≤ ‖u‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [norm_def, norm_def, PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_le fun j ↦ le_ciSup_of_le (Set.finite_range _).bddAbove
      ⟨j, by have := j.isLt; omega⟩ le_rfl
  · rw [norm_eq_sum hp, norm_eq_sum hp]
    have hp0 : 0 ≤ 1 / p.toReal := by positivity
    refine Real.rpow_le_rpow (by positivity) ?_ hp0
    let a : ℕ → ℝ := fun j ↦ if hj : j ≤ k' then ‖derivLp j hj u‖ ^ p.toReal else 0
    calc ∑ j : Fin (k + 1),
          ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) (inclusionₗ μ w p F h u)‖ ^ p.toReal
        = ∑ j : Fin (k + 1), a j := Finset.sum_congr rfl fun j _ ↦ by
          simp only [a, dite_eq_left ((Nat.lt_succ_iff.1 j.isLt).trans h)]
          rfl
      _ = ∑ j ∈ Finset.range (k + 1), a j := Fin.sum_univ_eq_sum_range a (k + 1)
      _ ≤ ∑ j ∈ Finset.range (k' + 1), a j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ ↦ by simp only [a]; split_ifs <;> positivity
      _ = ∑ j : Fin (k' + 1), a j := (Fin.sum_univ_eq_sum_range a (k' + 1)).symm
      _ = ∑ j : Fin (k' + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u‖ ^ p.toReal :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [a, dite_eq_left (Nat.lt_succ_iff.1 j.isLt)]

end Inclusion

/-! ### Completeness -/

section Complete

variable [IsLocallyFiniteMeasure μ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
/-- Evaluation at `v` after a linear isometry equivalence, as a continuous linear map. -/
private def evalCLM {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (L : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) (v : E) :
    G₂ →L[ℝ] G₁ :=
  (ContinuousLinearMap.apply ℝ G₁ v).comp (L : G₂ →L[ℝ] E →L[ℝ] G₁)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
/-- A weak differential given through a linear isometry equivalence `L`. -/
private theorem hasWeakFDeriv_of_linearIsometryEquiv {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₂ ≃ₗᵢ[ℝ] (E →L[ℝ] G₁)) {g : E → G₁} {h : E → G₂} (hg : LocallyIntegrableOn g Ω μ)
    (hh : LocallyIntegrableOn h Ω μ)
    (H : ∀ (v : E) (φ : 𝓓(Ω, ℝ)),
      ∫ x in Ω, fderiv ℝ φ x v • g x ∂μ = -∫ x in Ω, φ x • L (h x) v ∂μ) :
    HasWeakFDeriv μ Ω g (fun x ↦ L (h x)) :=
  ⟨(L : G₂ →L[ℝ] E →L[ℝ] G₁).locallyIntegrableOn_comp hh, fun v ↦
    ⟨hg, (evalCLM L v).locallyIntegrableOn_comp hh, H v⟩⟩

/-- **Closedness of the graph of the weak differentials**: if `D^j u_n → G_j` in `Lᵖ(w μ)` for
all `j ≤ k`, then `(G_j)_j` is the family of weak differentials of the limit (pass to the limit in
the integration-by-parts identity, pairing against `ψ / w`). -/
theorem isClosed_range_toPiLp : IsClosed (Set.range (toPiLp μ w p k F)) := by
  refine IsSeqClosed.isClosed fun v G hv hlim ↦ ?_
  choose u hu using hv
  have hlimj : ∀ (j : ℕ) (hj : j < k + 1),
      Tendsto (fun n ↦ derivLp j (Nat.lt_succ_iff.1 hj) (u n)) atTop (𝓝 (G ⟨j, hj⟩)) :=
    fun j hj ↦ (((PiLp.continuous_apply p _ ⟨j, hj⟩).tendsto G).comp hlim).congr
      fun n ↦ by simp only [Function.comp_apply, ← hu n]; rfl
  let A : ∀ j : ℕ, FrobeniusMultilinear E F j →L[ℝ] E [×j]→L[ℝ] F := fun j ↦
    (FrobeniusMultilinear.continuousLinearEquiv E F j : _ →L[ℝ] _)
  let D : (j : ℕ) → E → E [×j]→L[ℝ] F := fun j x ↦
    if hj : j < k + 1 then A j (G ⟨j, hj⟩ x) else 0
  let f : E → F := fun x ↦ continuousMultilinearCurryFin0 ℝ E F (D 0 x)
  have hD_eq : ∀ j (hj : j < k + 1), D j = fun x ↦ A j (G ⟨j, hj⟩ x) :=
    fun j hj ↦ funext fun x ↦ dite_eq_left hj
  have hDp : ∀ j ≤ k, MemLp (D j) p (w.measure μ) := fun j hj ↦ by
    rw [hD_eq j (Nat.lt_succ_of_le hj)]
    exact (A j).comp_memLp (G ⟨j, Nat.lt_succ_of_le hj⟩)
  have hDloc : ∀ j ≤ k, LocallyIntegrableOn (D j) Ω μ :=
    fun j hj ↦ w.locallyIntegrableOn_of_memLp μ (hDp j hj) Fact.out
  -- passing to the limit in `∫_Ω ψ • C (D^i u_n) = ∫ (ψ / w) • C (D^i u_n) d(w μ)`
  have key : ∀ (j i : ℕ) (hi : i < k + 1)
      (C : FrobeniusMultilinear E F i →L[ℝ] E [×j]→L[ℝ] F) {ψ : E → ℝ}, Continuous ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ω → Tendsto (fun n ↦ ∫ x in Ω, ψ x •
        C (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω i (u n) x)) ∂μ) atTop
        (𝓝 (∫ x in Ω, ψ x • C (G ⟨i, hi⟩ x) ∂μ)) := by
    intro j i hi C ψ hψ hψc hψΩ
    have hC : Tendsto (fun n ↦ C.compLp (derivLp i (Nat.lt_succ_iff.1 hi) (u n))) atTop
        (𝓝 (C.compLp (G ⟨i, hi⟩))) :=
      ((C.compLpL p (w.measure μ)).continuous.tendsto _).comp (hlimj i hi)
    have hq := w.memLp_div_of_hasCompactSupport μ hψ hψc hψΩ p.conjExponent
    have e : ∫ x in Ω, ψ x • C (G ⟨i, hi⟩ x) ∂μ =
        ∫ x, (ψ x / w x) • C.compLp (G ⟨i, hi⟩) x ∂w.measure μ := by
      rw [w.setIntegral_smul_eq_integral_div_smul]
      exact integral_congr_ae ((C.coeFn_compLp (G ⟨i, hi⟩)).mono fun x hx ↦ by simp only [hx])
    rw [e]
    refine (tendsto_integral_smul_of_tendsto_Lp hq hC).congr fun n ↦ ?_
    rw [w.setIntegral_smul_eq_integral_div_smul]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_compLp (derivLp i (Nat.lt_succ_iff.1 hi) (u n)),
      coeFn_derivLp i (Nat.lt_succ_iff.1 hi) (u n)] with x h1 h2
    rw [h1, h2]
  have hD : HasWeakFTaylorSeriesUpTo μ Ω k f D := by
    refine ⟨fun x ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply _).symm,
      fun j hj ↦ hasWeakFDeriv_of_linearIsometryEquiv _ (hDloc j hj.le) (hDloc (j + 1) hj)
        fun v φ ↦ ?_⟩
    have hL := key j j (by omega) (A j) ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const) (φ.hasCompactSupport.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans φ.tsupport_subset)
    have hR := (key j (j + 1) (by omega)
      ((evalCLM (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F) v).comp
        (A (j + 1))) φ.continuous φ.hasCompactSupport φ.tsupport_subset).neg
    rw [hD_eq j (by omega), hD_eq (j + 1) (by omega)]
    refine tendsto_nhds_unique (hL.congr fun n ↦ ?_) hR
    exact ((u n).memWeightedWkp.hasWeakFTaylorSeriesUpTo.hasWeakFDeriv hj).hasWeakLineDeriv v
      |>.setIntegral_fderiv_smul_eq φ
  have hf : MemWeightedWkp μ w p k f := ⟨D, hD, hDp⟩
  refine ⟨ofMemWeightedWkp hf, PiLp.ext fun j ↦ Lp.ext ?_⟩
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  filter_upwards [coeFn_derivLp j hj (ofMemWeightedWkp hf),
    (w.ae_measure_iff μ).2 (weakIteratedFDeriv_congr_ae (j := j)
      ((w.ae_measure_iff μ).1 (coeFn_ofMemWeightedWkp hf))),
    (w.ae_measure_iff μ).2 (hD.weakIteratedFDeriv_ae_eq hj)] with x h1 h2 h3
  rw [toPiLp_apply, h1, h2, h3, hD_eq j j.isLt]
  rfl

/-- **Completeness**: `W^{k,p}(Ω, w; F)` is a Banach space for `1 ≤ p` and a locally finite
measure `μ`. -/
instance instCompleteSpace : CompleteSpace (WeightedWkpSpace μ w p k F) :=
  (completeSpace_iff_isComplete_range (toPiLpₗᵢ μ w p k F).isometry.isUniformInducing).2
    isClosed_range_toPiLp.isComplete

end Complete

end Normed

/-! ### Continuous linear maps -/

section ContinuousLinearMaps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

variable (𝕜 μ w p k F) in
/-- The inclusion `W^{k,p}(Ω, w; F) → Lᵖ(w μ; F)`, of norm at most `1`, `𝕜`-linear for any
nontrivially normed field `𝕜` acting on `F` (`𝕜 = ℝ`, or `ℂ` for complex-valued functions). -/
def toLpCLM : WeightedWkpSpace μ w p k F →L[𝕜] Lp F p (w.measure μ) :=
  LinearMap.mkContinuous { toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul } 1
    fun u ↦ by simpa using norm_toLp_le u

/-- `toLpCLM` is `toLp`. -/
@[simp]
theorem toLpCLM_apply (u : WeightedWkpSpace μ w p k F) : toLpCLM 𝕜 μ w p k F u = u.toLp := rfl

/-- The inclusion of the weighted Sobolev space into the weighted `L^p` space has norm at most `1`.
-/
theorem norm_toLpCLM_le : ‖toLpCLM 𝕜 μ w p k F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable (𝕜 μ w p k F) in
/-- The weak differential `u ↦ D^j u ∈ Lᵖ(w μ; FrobeniusMultilinear E F j)` (`j ≤ k`) as a
continuous linear map of norm at most `1`, `𝕜`-linear for any nontrivially normed field `𝕜`
acting on `F`. -/
def derivLpCLM (j : ℕ) (hj : j ≤ k) :
    WeightedWkpSpace μ w p k F →L[𝕜] Lp (FrobeniusMultilinear E F j) p (w.measure μ) :=
  LinearMap.mkContinuous
    { toFun := derivLp j hj, map_add' := derivLp_add j hj, map_smul' := derivLp_smul j hj } 1
    fun u ↦ by simpa using norm_derivLp_le j hj u

/-- If `j ≤ k`, then `derivLpCLM 𝕜 μ w p k F j hj u` equals `derivLp j hj u`. -/
@[simp]
theorem derivLpCLM_apply (j : ℕ) (hj : j ≤ k) (u : WeightedWkpSpace μ w p k F) :
    derivLpCLM 𝕜 μ w p k F j hj u = derivLp j hj u := rfl

/-- The `j`-th weak derivative on the weighted Sobolev space has norm at most `1`. -/
theorem norm_derivLpCLM_le (j : ℕ) (hj : j ≤ k) : ‖derivLpCLM 𝕜 μ w p k F j hj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable (𝕜 μ w p F) in
/-- The inclusion `W^{k',p}(Ω, w; F) → W^{k,p}(Ω, w; F)` for `k ≤ k'`, of norm at most `1`,
`𝕜`-linear for any nontrivially normed field `𝕜` acting on `F`. -/
def inclusion (h : k ≤ k') : WeightedWkpSpace μ w p k' F →L[𝕜] WeightedWkpSpace μ w p k F :=
  LinearMap.mkContinuous
    { toFun := inclusionₗ μ w p F h, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun u ↦ (norm_inclusionₗ_le h u).trans_eq (one_mul _).symm

/-- The inclusion does not change the class in `Lᵖ(w μ)`. -/
@[simp]
theorem toLp_inclusion (h : k ≤ k') (u : WeightedWkpSpace μ w p k' F) :
    (inclusion 𝕜 μ w p F h u).toLp = u.toLp := rfl

/-- The inclusion `W^{k',p}_w → W^{k,p}_w` has norm at most `1`. -/
theorem norm_inclusion_le (h : k ≤ k') : ‖inclusion 𝕜 μ w p F h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ContinuousLinearMaps

/-! ### `H^k_w` is a Hilbert space -/

section InnerProductScalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω}
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- `H^k_w = W^{k,2}(Ω, w; F)` is an inner-product space over `𝕜 = ℝ` or `ℂ` (for `F` an
inner-product space over `𝕜` whose scalars commute with the real ones), with the inner product
pulled back from `PiLp 2` by `toPiLp`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω w ⟪D^j u, D^j v⟫` with the Frobenius
inner product over `𝕜` (`WeightedWkpSpace.inner_eq_sum_integral_mul_inner`;
`WeightedWkpSpace.inner_def` for `𝕜 = ℝ`). With `WeightedWkpSpace.instCompleteSpace`, it is a
Hilbert space. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (WeightedWkpSpace μ w 2 k F) where
  inner u v := inner 𝕜 (toPiLp μ w 2 k F u) (toPiLp μ w 2 k F v)
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := 𝕜) (toPiLp μ w 2 k F u)
  conj_inner_symm u v := inner_conj_symm (𝕜 := 𝕜) (toPiLp μ w 2 k F u) (toPiLp μ w 2 k F v)
  add_left u v z := by simp only [map_add, inner_add_left]
  smul_left u v c := by simp only [toPiLp_smul, inner_smul_left]

/-- The inner product of `H^k_w` (over `𝕜`) is the inner product of the images under `toPiLp`. -/
theorem inner_eq_inner_toPiLp (u v : WeightedWkpSpace μ w 2 k F) :
    inner 𝕜 u v = inner 𝕜 (toPiLp μ w 2 k F u) (toPiLp μ w 2 k F v) := rfl

/-- The inner product of `H^k_w` over `𝕜`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω w ⟪D^j u, D^j v⟫`, with the
Frobenius inner product of `j`-multilinear maps over `𝕜`
(`FrobeniusMultilinear.inner_eq_sum_inner_ofFrobenius`). -/
theorem inner_eq_sum_integral_mul_inner (u v : WeightedWkpSpace μ w 2 k F) :
    inner 𝕜 u v = ∑ j : Fin (k + 1), ∫ x in Ω, (w x : 𝕜) *
      inner 𝕜 (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x))
        (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j v x)) ∂μ := by
  rw [inner_eq_inner_toPiLp, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toPiLp_apply, toPiLp_apply, L2.inner_def, w.integral_measure]
  refine integral_congr_ae ((w.ae_measure_iff μ).1 ?_)
  filter_upwards [coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) u,
    coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) v] with x h1 h2
  rw [h1, h2, RCLike.real_smul_eq_coe_mul]

end InnerProductScalar

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω}
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The inner product of `H^k_w`: `⟪u, v⟫ = Σ_{j ≤ k} ∫_Ω w ⟪D^j u, D^j v⟫_F`, with the Frobenius
inner product of `j`-multilinear maps. -/
theorem inner_def (u v : WeightedWkpSpace μ w 2 k F) :
    ⟪u, v⟫ = ∑ j : Fin (k + 1), ∫ x in Ω, w x * frobeniusInner j (weakIteratedFDeriv μ Ω j u x)
      (weakIteratedFDeriv μ Ω j v x) ∂μ := by
  change ⟪toPiLp μ w 2 k F u, toPiLp μ w 2 k F v⟫ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toPiLp_apply, toPiLp_apply, L2.inner_def, w.integral_measure]
  refine integral_congr_ae ((w.ae_measure_iff μ).1 ?_)
  filter_upwards [(w.ae_measure_iff μ).2 (ae_restrict_mem Ω.isOpen.measurableSet),
    coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) u, coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) v]
    with x _ h1 h2
  rw [h1, h2, smul_eq_mul]
  rfl

/-- **The norm in coordinates on `ℝⁿ`**: for `E = EuclideanSpace ℝ (Fin n)`,
`‖u‖² = Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫_Ω w ‖∂_{i 0} ⋯ ∂_{i (j-1)} u‖²`, the iterated weak partial
derivatives being taken along ordered tuples `i` of coordinate directions. -/
theorem norm_sq_eq_sum_euclidean {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : ContinuousWeight Ω}
    (u : WeightedWkpSpace μ w 2 k F) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ∑ i : Fin j → Fin n, ∫ x in Ω, w x *
      ‖weakIteratedFDeriv μ Ω j u x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hpt : ∀ x, frobeniusInner j (weakIteratedFDeriv μ Ω j u x) (weakIteratedFDeriv μ Ω j u x)
      = ∑ i : Fin j → Fin n,
        ‖weakIteratedFDeriv μ Ω j u x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2 := by
    intro x
    have h := FrobeniusMultilinear.norm_sq_eq_sum b
      (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x))
    rw [← real_inner_self_eq_norm_sq, FrobeniusMultilinear.inner_eq_frobeniusInnerWith b] at h
    simp only [b, EuclideanSpace.basisFun_apply] at h
    rw [frobeniusInner, frobeniusInnerWith_eq (stdOrthonormalBasis ℝ _) b]
    exact h
  -- integrability of each term
  have hint : ∀ i : Fin j → Fin n, Integrable (fun x ↦ w x *
      ‖weakIteratedFDeriv μ Ω j u x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2)
      (μ.restrict Ω) := by
    intro i
    have hm := memLp_apply_const (u.memWeightedWkp.memLp_weakIteratedFDeriv hj)
      (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))
    exact (w.integrable_measure_iff μ).1 hm.norm.integrable_sq
  simp only [hpt, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ ↦ hint i

end InnerProduct

end WeightedWkpSpace

end PDEResLib
