import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Separable
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous

/-!
# The fractional Sobolev spaces `W^{s,p}(Ω; F)`

This file bundles the predicate `PDEResLib.MemWsp` (`Sobolev/Fractional/Defs.lean`) into
Banach spaces, following the pattern of `Wkp`/`WkpSpace` (`Sobolev/Basic/Space.lean`). Here
`s = k + σ` with `k = ⌊s⌋₊` and `σ = Int.fract s`.

## Main definitions

* `PDEResLib.Wsp μ Ω p s F`: the subspace `{u | MemWsp μ Ω p s u}` of `Lᵖ(Ω; F)`, a submodule of
  Mathlib's `Lp F p (μ.restrict Ω)`. It carries the `Lᵖ` norm.
* `PDEResLib.WspSpace μ Ω p s F`: a type synonym (a one-field structure, as `WkpSpace`) for
  `Wsp μ Ω p s F`, with `toWspSpace`/`ofWspSpace`, carrying the **fractional Sobolev norm**.
* `WspSpace.toWkpSpace`: the underlying element of `W^{k,p}(Ω; F)`;
  `WspSpace.fracDiffQuotLp`: the difference quotient of order `σ` of `D^k u` (measured pointwise in
  the Frobenius norm) as an element of `Lᵖ(Ω × Ω)`, or `0` for integer `s`.
* `WspSpace.instSecondCountableTopology`: the space is separable for `p < ∞`.
* `WspSpace.toProdLp`: the injective linear map `u ↦ (u, fracDiffQuotLp u)` into
  `WithLp p (W^{k,p}(Ω; F) × Lᵖ(Ω × Ω))`. It defines the norm
  `‖u‖ = (‖u‖_{W^{k,p}}ᵖ + [D^k u]_{W^{σ,p}}ᵖ)^{1/p}` (`max` for `p = ∞`).
* `WspSpace.toLpCLM 𝕜`, `WspSpace.toWkpSpaceCLM 𝕜`, `WspSpace.toWkpSpaceOfLE`: the inclusions
  into `Lᵖ`, `W^{k,p}` and `W^{j,p}` (`j ≤ s`), of norm at most `1` (the first two `𝕜`-linear).
* `WspSpace.equivWkpSpace`, `WspSpace.natCastEquivWkpSpace`: for integer `s`, `W^{s,p}` is
  isometric to `W^{⌊s⌋₊,p}` through the identity of `Lᵖ`.

## Main results

* `WspSpace.instNormedAddCommGroup`, `instNormedSpace`: `W^{s,p}(Ω; F)` is a normed space
  (`1 ≤ p`); `WspSpace.norm_eq_add`, `norm_sq_eq_add`, `norm_eq_max`, `enorm_rpow_eq_add`,
  `norm_of_fract_eq_zero`: the norm; `WspSpace.enorm_fracDiffQuotLp`: the second component is the
  homogeneous seminorm `homogeneousWspENorm`; `norm_toWkpSpace_le`, `norm_toLp_le`,
  `homogeneousWspENorm_le_enorm`, `norm_le_add`: comparisons.
* `WspSpace.isClosed_range_toProdLp` (through the closedness of the graph of the difference
  quotient, `fracDiffQuot_ae_eq_of_tendsto`), `WspSpace.instCompleteSpace`: `W^{s,p}(Ω; F)` is a
  Banach space, for `1 ≤ p` and a locally finite measure `μ` (e.g. an additive Haar measure).
* `WspSpace.instInnerProductSpace`, `WspSpace.inner_def`, `WspSpace.inner_fracDiffQuotLp`:
  `H^s = W^{s,2}(Ω; F)` is a Hilbert space for a Hilbert space `F`.
* `WkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp`: the homogeneous seminorm of
  `v ∈ W^{⌊s⌋₊,p}` is the Gagliardo seminorm of `D^{⌊s⌋₊} v`.

Restriction to open subsets is in `Sobolev/Fractional/Restrict.lean`; lower semicontinuity
and limits are in `Sobolev/Fractional/Limits.lean`.

## Implementation notes

* **Scalars.** `Module 𝕜`, `NormedSpace 𝕜` and `InnerProductSpace 𝕜` (`𝕜 = ℝ` or `ℂ`) are single
  generic instances, as for `WkpSpace`; the real structure is the case `𝕜 = ℝ`. The continuous
  linear maps `toLpCLM`, `toWkpSpaceCLM` take `𝕜` as their first explicit argument.
* Membership (the submodule `Wsp`) only needs a finite-dimensional normed `E` and a Banach space
  `F`; the bundled norm requires an inner product on `E`, as for `WkpSpace`, since `D^k u` is
  measured pointwise in the norm of `FrobeniusMultilinear E F k`.
* The norm is induced by the injective linear map `toProdLp` (`NormedAddCommGroup.induced`), so
  `toProdLp` is an isometry by definition, and for `p = 2` the inner product is the pulled-back
  inner product of `WithLp 2 (_ × _)`: `⟪u, v⟫ = ⟪u, v⟫_{H^k} + ∫∫ ⟪Q u, Q v⟫`.
* For integer `s` the second component is `0`, so the norm is the `W^{k,p}` norm.
-/

open MeasureTheory TopologicalSpace Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The subspace `Wsp` of `Lᵖ` -/

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

variable (μ Ω p s F) in
/-- The **fractional Sobolev space** `W^{s,p}(Ω; F)` as a subspace of `Lᵖ(Ω; F)`: the classes of
functions `f` with `MemWsp μ Ω p s f`. It carries the `Lᵖ` norm; the Sobolev norm is on
`WspSpace μ Ω p s F`. -/
def Wsp : Submodule ℝ (Lp F p (μ.restrict Ω)) where
  carrier := {u | MemWsp μ Ω p s u}
  add_mem' hu hv := (MemWsp.add hu hv).congr_ae (Lp.coeFn_add _ _).symm
  zero_mem' := memWsp_zero.congr_ae (Lp.coeFn_zero _ _ _).symm
  smul_mem' c _ hu := (hu.const_smul c).congr_ae (Lp.coeFn_smul _ _).symm

/-- `Wsp` is closed under multiplication by scalars of any normed field `𝕜` acting on `F`
(commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued functions. -/
theorem smul_mem_Wsp {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) {u : Lp F p (μ.restrict Ω)} (hu : u ∈ Wsp μ Ω p s F) : c • u ∈ Wsp μ Ω p s F :=
  (MemWsp.const_smul c hu).congr_ae (Lp.coeFn_smul c u).symm

/-- Membership in `Wsp` is `MemWsp` of the representative. -/
theorem mem_Wsp_iff {u : Lp F p (μ.restrict Ω)} : u ∈ Wsp μ Ω p s F ↔ MemWsp μ Ω p s u :=
  Iff.rfl

/-- `W^{s,p} ⊆ W^{⌊s⌋₊,p}`. -/
theorem Wsp_le_Wkp : Wsp μ Ω p s F ≤ Wkp μ Ω p ⌊s⌋₊ F :=
  fun _ hu ↦ MemWsp.memWkp hu

/-- For integer `s`, `W^{s,p} = W^{⌊s⌋₊,p}`. -/
theorem Wsp_of_fract_eq_zero (hs : Int.fract s = 0) : Wsp μ Ω p s F = Wkp μ Ω p ⌊s⌋₊ F :=
  SetLike.ext fun _ ↦ memWsp_iff_of_fract_eq_zero hs

/-- **Integer order**: `W^{k,p}` in the sense of `Wsp` is `Wkp`. -/
@[simp]
theorem Wsp_natCast (k : ℕ) : Wsp μ Ω p k F = Wkp μ Ω p k F :=
  SetLike.ext fun _ ↦ memWsp_natCast

/-- The class in `Lᵖ` of a function in `W^{s,p}` belongs to `Wsp`. -/
theorem MemWsp.toLp_mem (h : MemWsp μ Ω p s f) : h.memLp.toLp f ∈ Wsp μ Ω p s F :=
  h.congr_ae h.memLp.coeFn_toLp.symm

end Subspace

/-! ### The bundled space -/

/-- The **fractional Sobolev space** `W^{s,p}(Ω; F)` with its Sobolev norm: a type synonym (a
one-field structure, as `WkpSpace`) for the subspace `Wsp μ Ω p s F` of `Lᵖ(Ω; F)`. Elements are
built with `WspSpace.toWspSpace` and unpacked with `WspSpace.ofWspSpace`.

The normed structure (for an inner-product space `E`, any Banach space `F`, and `1 ≤ p`) is
`‖u‖ = (‖u‖_{W^{k,p}}ᵖ + [D^k u]_{W^{σ,p}}ᵖ)^{1/p}`, `s = k + σ`, with `D^k u` measured pointwise
in the norm of `FrobeniusMultilinear E F k`; for `p = 2` and an inner-product space `F` it is a
Hilbert space. -/
structure WspSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (s : ℝ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] where
  /-- View an element of `Wsp μ Ω p s F` as an element of the Sobolev space. -/
  toWspSpace ::
  /-- The element of `Wsp μ Ω p s F ⊆ Lᵖ(Ω; F)` underlying an element of the Sobolev space. -/
  ofWspSpace : Wsp μ Ω p s F

namespace WspSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ Ω p s F) in
/-- `WspSpace.ofWspSpace` and `WspSpace.toWspSpace` as an equivalence. -/
@[simps]
protected def equiv : WspSpace μ Ω p s F ≃ Wsp μ Ω p s F where
  toFun := ofWspSpace
  invFun := toWspSpace
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive group structure, transported from `Wsp`. -/
instance instAddCommGroup : AddCommGroup (WspSpace μ Ω p s F) :=
  (WspSpace.equiv μ Ω p s F).addCommGroup

/-- The module structure over any normed field `𝕜` acting on `F` (commuting with the real
scalars), on the underlying classes in `Lᵖ`: for `𝕜 = ℝ` the real vector space structure of the
submodule `Wsp`, for `ℂ`-valued functions the complex one. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    Module 𝕜 (WspSpace μ Ω p s F) :=
  letI : SMul 𝕜 (WspSpace μ Ω p s F) :=
    ⟨fun c u ↦ toWspSpace ⟨c • (u.ofWspSpace : Lp F p (μ.restrict Ω)),
      smul_mem_Wsp c u.ofWspSpace.property⟩⟩
  fast_instance% Function.Injective.module 𝕜
    { toFun := fun u : WspSpace μ Ω p s F ↦ (u.ofWspSpace : Lp F p (μ.restrict Ω))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun u v h ↦ by exact congrArg toWspSpace (Subtype.ext h)) fun _ _ ↦ rfl

/-- The successive scalar actions of `R` and `𝕜` are compatible with scalar multiplication on
`WspSpace μ Ω p s F`. -/
instance instIsScalarTower {R 𝕜 : Type*} [NormedField R] [NormedField 𝕜] [NormedSpace R F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ R F] [SMulCommClass ℝ 𝕜 F] [SMul R 𝕜]
    [IsScalarTower R 𝕜 F] : IsScalarTower R 𝕜 (WspSpace μ Ω p s F) :=
  ⟨fun c d u ↦ congrArg toWspSpace (Subtype.ext (smul_assoc c d
    (u.ofWspSpace : Lp F p (μ.restrict Ω))))⟩

/-- `ofWspSpace` is a left inverse of `toWspSpace`. -/
@[simp]
theorem ofWspSpace_toWspSpace (u : Wsp μ Ω p s F) : (toWspSpace u).ofWspSpace = u := rfl

/-- `toWspSpace` is a left inverse of `ofWspSpace`. -/
@[simp]
theorem toWspSpace_ofWspSpace (u : WspSpace μ Ω p s F) : toWspSpace u.ofWspSpace = u := rfl

/-- The class in `Lᵖ(Ω; F)` of an element of the Sobolev space. -/
def toLp (u : WspSpace μ Ω p s F) : Lp F p (μ.restrict Ω) :=
  u.ofWspSpace

/-- An element of `W^{s,p}(Ω; F)` is coerced to (a representative of) its class in `Lᵖ`. -/
instance : CoeFun (WspSpace μ Ω p s F) (fun _ ↦ E → F) :=
  ⟨fun u ↦ u.toLp⟩

/-- The coercion to functions is the coercion of the class in `Lᵖ`. -/
@[nolint synTaut]
theorem coeFn_def (u : WspSpace μ Ω p s F) : (u : E → F) = u.toLp := rfl

/-- An element of the Sobolev space is determined by its class in `Lᵖ`. -/
theorem toLp_injective : Function.Injective (toLp : WspSpace μ Ω p s F → _) :=
  fun u v h ↦ by simpa using congrArg toWspSpace (Subtype.ext h)

/-- Extensionality through the class in `Lᵖ`. -/
@[ext]
theorem ext {u v : WspSpace μ Ω p s F} (h : u.toLp = v.toLp) : u = v :=
  toLp_injective h

/-- An element of the Sobolev space is a fractional Sobolev function. -/
theorem memWsp (u : WspSpace μ Ω p s F) : MemWsp μ Ω p s u :=
  u.ofWspSpace.property

/-- `toLp 0 = 0`. -/
@[simp] theorem toLp_zero : (0 : WspSpace μ Ω p s F).toLp = 0 := rfl

/-- `toLp` is additive. -/
@[simp]
theorem toLp_add (u v : WspSpace μ Ω p s F) : (u + v).toLp = u.toLp + v.toLp := rfl

/-- `toLp` commutes with negation. -/
@[simp] theorem toLp_neg (u : WspSpace μ Ω p s F) : (-u).toLp = -u.toLp := rfl

/-- `toLp` commutes with subtraction. -/
@[simp]
theorem toLp_sub (u v : WspSpace μ Ω p s F) : (u - v).toLp = u.toLp - v.toLp := rfl

/-- `toLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
@[simp]
theorem toLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (u : WspSpace μ Ω p s F) : (c • u).toLp = c • u.toLp := rfl

variable (μ Ω p s F) in
/-- `WspSpace.toLp` as a linear map. -/
@[simps]
def toLpₗ : WspSpace μ Ω p s F →ₗ[ℝ] Lp F p (μ.restrict Ω) where
  toFun := toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of the Sobolev space built from a fractional Sobolev function. -/
def ofMemWsp {f : E → F} (h : MemWsp μ Ω p s f) : WspSpace μ Ω p s F :=
  toWspSpace ⟨h.memLp.toLp f, h.toLp_mem⟩

/-- `ofMemWsp h` is a.e. equal to the function it is built from. -/
theorem coeFn_ofMemWsp {f : E → F} (h : MemWsp μ Ω p s f) :
    (ofMemWsp h : E → F) =ᵐ[μ.restrict Ω] f :=
  h.memLp.coeFn_toLp

/-- If `f = g + h` a.e., then the element of `W^{s,p}(Ω; F)` built from
`f` is the sum of those built from `g` and `h`. -/
theorem ofMemWsp_eq_add {f g h : E → F} (hf : MemWsp μ Ω p s f) (hg : MemWsp μ Ω p s g)
    (hh : MemWsp μ Ω p s h) (e : f =ᵐ[μ.restrict Ω] g + h) :
    ofMemWsp hf = ofMemWsp hg + ofMemWsp hh :=
  ext (((MemLp.toLp_eq_toLp_iff hf.memLp _).2 e).trans (MemLp.toLp_add hg.memLp hh.memLp))

/-- If `f = c • g` a.e., then the element of `W^{s,p}(Ω; F)` built from
`f` is `c` times the one built from `g`. -/
theorem ofMemWsp_eq_smul {f g : E → F} {c : ℝ} (hf : MemWsp μ Ω p s f)
    (hg : MemWsp μ Ω p s g) (e : f =ᵐ[μ.restrict Ω] c • g) :
    ofMemWsp hf = c • ofMemWsp hg :=
  ext (((MemLp.toLp_eq_toLp_iff hf.memLp _).2 e).trans (MemLp.toLp_const_smul c hg.memLp))

/-- The underlying element of `W^{⌊s⌋₊,p}(Ω; F)`. -/
def toWkpSpace (u : WspSpace μ Ω p s F) : WkpSpace μ Ω p ⌊s⌋₊ F :=
  WkpSpace.toWkpSpace ⟨u.toLp, u.memWsp.memWkp⟩

/-- `toWkpSpace` is the identity on the underlying classes in `Lᵖ`. -/
@[simp]
theorem toLp_toWkpSpace (u : WspSpace μ Ω p s F) : u.toWkpSpace.toLp = u.toLp := rfl

/-- An element of `W^{s,p}` is determined by its image in `W^{⌊s⌋₊,p}`. -/
theorem toWkpSpace_injective : Function.Injective (toWkpSpace : WspSpace μ Ω p s F → _) :=
  fun _ _ h ↦ ext (congrArg WkpSpace.toLp h)

/-- An element of the Sobolev space built from an element of `W^{⌊s⌋₊,p}` in `W^{s,p}`. -/
def ofWkpSpace (v : WkpSpace μ Ω p ⌊s⌋₊ F) (hv : MemWsp μ Ω p s v) : WspSpace μ Ω p s F :=
  toWspSpace ⟨v.toLp, hv⟩

/-- `ofWkpSpace` is the identity on the underlying classes in `Lᵖ`. -/
@[simp]
theorem toLp_ofWkpSpace (v : WkpSpace μ Ω p ⌊s⌋₊ F) (hv : MemWsp μ Ω p s v) :
    (ofWkpSpace v hv).toLp = v.toLp := rfl

/-- `toWkpSpace` is a left inverse of `ofWkpSpace`. -/
@[simp]
theorem toWkpSpace_ofWkpSpace (v : WkpSpace μ Ω p ⌊s⌋₊ F) (hv : MemWsp μ Ω p s v) :
    (ofWkpSpace v hv).toWkpSpace = v := rfl

/-- `ofWkpSpace` is a left inverse of `toWkpSpace`. -/
@[simp]
theorem ofWkpSpace_toWkpSpace (u : WspSpace μ Ω p s F) :
    ofWkpSpace u.toWkpSpace u.memWsp = u := rfl

variable (μ Ω p s F) in
/-- `WspSpace.toWkpSpace` as a linear map. -/
@[simps]
def toWkpSpaceₗ : WspSpace μ Ω p s F →ₗ[ℝ] WkpSpace μ Ω p ⌊s⌋₊ F where
  toFun := toWkpSpace
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `toWkpSpace` is additive. -/
@[simp]
theorem toWkpSpace_add (u v : WspSpace μ Ω p s F) :
    (u + v).toWkpSpace = u.toWkpSpace + v.toWkpSpace := rfl

/-- `toWkpSpace` commutes with scalars of any normed field `𝕜` acting on `F`. -/
@[simp]
theorem toWkpSpace_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (u : WspSpace μ Ω p s F) : (c • u).toWkpSpace = c • u.toWkpSpace := rfl

/-- `toWkpSpace` commutes with negation. -/
@[simp]
theorem toWkpSpace_neg (u : WspSpace μ Ω p s F) : (-u).toWkpSpace = -u.toWkpSpace := rfl

/-- `toWkpSpace` commutes with subtraction. -/
@[simp]
theorem toWkpSpace_sub (u v : WspSpace μ Ω p s F) :
    (u - v).toWkpSpace = u.toWkpSpace - v.toWkpSpace := rfl

/-- `toWkpSpace 0 = 0`. -/
@[simp] theorem toWkpSpace_zero : (0 : WspSpace μ Ω p s F).toWkpSpace = 0 := rfl

end Algebraic

end WspSpace

/-! ### The homogeneous seminorm on `WkpSpace` -/

namespace WkpSpace

section Aux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k k' : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- For `v ∈ W^{⌊s⌋₊,p}(Ω; F)` and noninteger `s`, the homogeneous seminorm of order `s` is the
Gagliardo seminorm of `D^k v ∈ Lᵖ(Ω; FrobeniusMultilinear E F k)`, `k = ⌊s⌋₊`. -/
theorem homogeneousWspENorm_eq_fracDiffENorm_derivLp {s : ℝ} (v : WkpSpace μ Ω p ⌊s⌋₊ F)
    (hs : Int.fract s ≠ 0) :
    homogeneousWspENorm μ Ω p s v =
      fracDiffENorm μ Ω p (Int.fract s) (v.derivLp ⌊s⌋₊ le_rfl) := by
  rw [homogeneousWspENorm_of_fract_ne_zero hs ⟨_, v.memWkp.hasWeakFTaylorSeriesUpTo⟩]
  exact fracDiffENorm_congr_ae (coeFn_derivLp _ _ v).symm

end Aux

end WkpSpace

/-! ### The norm -/

namespace WspSpace

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞}
  {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open FrobeniusMultilinear

variable [Fact (1 ≤ p)]

/-- For noninteger `s`, the difference quotient of order `σ = Int.fract s` of `D^k u` is in
`Lᵖ(Ω × Ω)`. -/
theorem memLp_fracDiffQuot_derivLp (u : WspSpace μ Ω p s F) (hs : Int.fract s ≠ 0) :
    MemLp (fracDiffQuot p (Int.fract s) (u.toWkpSpace.derivLp ⌊s⌋₊ le_rfl)) p
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  refine memLp_fracDiffQuot (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' ?_
  rw [← u.toWkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp hs]
  exact u.memWsp.homogeneousWspENorm_lt_top

/-- The **difference quotient** of order `σ = Int.fract s` of the top-order differential `D^k u`
(`k = ⌊s⌋₊`, measured pointwise in the norm of `FrobeniusMultilinear E F k`), as an element of
`Lᵖ(Ω × Ω)`: its norm is the Gagliardo seminorm `[D^k u]_{W^{σ,p}(Ω)}`. It is `0` for integer
`s`. -/
def fracDiffQuotLp (u : WspSpace μ Ω p s F) :
    Lp (FrobeniusMultilinear E F ⌊s⌋₊) p ((μ.restrict Ω).prod (μ.restrict Ω)) :=
  if hs : Int.fract s = 0 then 0 else (memLp_fracDiffQuot_derivLp u hs).toLp _

/-- For integer `s`, `fracDiffQuotLp u = 0`. -/
theorem fracDiffQuotLp_of_fract_eq_zero (hs : Int.fract s = 0) (u : WspSpace μ Ω p s F) :
    u.fracDiffQuotLp = 0 :=
  dite_eq_left hs

/-- For noninteger `s`, `fracDiffQuotLp u` is a.e. the difference quotient of
`D^k u ∈ Lᵖ(Ω; FrobeniusMultilinear E F k)`. -/
theorem coeFn_fracDiffQuotLp (hs : Int.fract s ≠ 0) (u : WspSpace μ Ω p s F) :
    (u.fracDiffQuotLp : E × E → FrobeniusMultilinear E F ⌊s⌋₊) =ᵐ[(μ.restrict Ω).prod
      (μ.restrict Ω)] fracDiffQuot p (Int.fract s) (u.toWkpSpace.derivLp ⌊s⌋₊ le_rfl) := by
  simpa [fracDiffQuotLp, dite_eq_right hs] using MemLp.coeFn_toLp _

/-- For noninteger `s`, `fracDiffQuotLp u` is a.e. the difference quotient of the weak
differential `x ↦ D^k u x`, measured in `FrobeniusMultilinear E F k`. -/
theorem coeFn_fracDiffQuotLp' (hs : Int.fract s ≠ 0) (u : WspSpace μ Ω p s F) :
    (u.fracDiffQuotLp : E × E → FrobeniusMultilinear E F ⌊s⌋₊) =ᵐ[(μ.restrict Ω).prod
      (μ.restrict Ω)] fracDiffQuot p (Int.fract s)
        (fun x ↦ toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ u x)) :=
  (coeFn_fracDiffQuotLp hs u).trans (fracDiffQuot_congr_ae (WkpSpace.coeFn_derivLp _ _ _))

/-- For noninteger `s`, the norm of `fracDiffQuotLp u` is the homogeneous seminorm of order `s`,
the Gagliardo seminorm `[D^k u]_{W^{σ,p}(Ω)}`. -/
theorem enorm_fracDiffQuotLp (hs : Int.fract s ≠ 0) (u : WspSpace μ Ω p s F) :
    ‖u.fracDiffQuotLp‖ₑ = homogeneousWspENorm μ Ω p s u := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_fracDiffQuotLp hs u)]
  exact (u.toWkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp hs).symm

/-- `fracDiffQuotLp` is additive. -/
theorem fracDiffQuotLp_add (u v : WspSpace μ Ω p s F) :
    (u + v).fracDiffQuotLp = u.fracDiffQuotLp + v.fracDiffQuotLp := by
  by_cases hs : Int.fract s = 0
  · simp only [fracDiffQuotLp_of_fract_eq_zero hs, add_zero]
  refine Lp.ext ?_
  have h := fracDiffQuot_congr_ae (p := p) (s := Int.fract s) (ν := μ.restrict Ω)
    (Lp.coeFn_add (u.toWkpSpace.derivLp ⌊s⌋₊ le_rfl) (v.toWkpSpace.derivLp ⌊s⌋₊ le_rfl))
  filter_upwards [coeFn_fracDiffQuotLp hs (u + v), coeFn_fracDiffQuotLp hs u,
    coeFn_fracDiffQuotLp hs v, Lp.coeFn_add u.fracDiffQuotLp v.fracDiffQuotLp, h]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₄, Pi.add_apply, h₁, h₂, h₃, toWkpSpace_add, WkpSpace.derivLp_add, h₅, fracDiffQuot_add,
    Pi.add_apply]

/-- `fracDiffQuotLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
theorem fracDiffQuotLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (u : WspSpace μ Ω p s F) :
    (c • u).fracDiffQuotLp = c • u.fracDiffQuotLp := by
  by_cases hs : Int.fract s = 0
  · simp only [fracDiffQuotLp_of_fract_eq_zero hs, smul_zero]
  refine Lp.ext ?_
  have h := fracDiffQuot_congr_ae (p := p) (s := Int.fract s) (ν := μ.restrict Ω)
    (Lp.coeFn_smul c (u.toWkpSpace.derivLp ⌊s⌋₊ le_rfl))
  filter_upwards [coeFn_fracDiffQuotLp hs (c • u), coeFn_fracDiffQuotLp hs u,
    Lp.coeFn_smul c u.fracDiffQuotLp, h] with z h₁ h₂ h₃ h₄
  rw [h₃, Pi.smul_apply, h₁, h₂, toWkpSpace_smul, WkpSpace.derivLp_smul, h₄,
    fracDiffQuot_const_smul, Pi.smul_apply]

/-- `fracDiffQuotLp 0 = 0`. -/
@[simp]
theorem fracDiffQuotLp_zero : (0 : WspSpace μ Ω p s F).fracDiffQuotLp = 0 := by
  simpa using fracDiffQuotLp_smul (0 : ℝ) (0 : WspSpace μ Ω p s F)

/-- `fracDiffQuotLp` commutes with negation. -/
theorem fracDiffQuotLp_neg (u : WspSpace μ Ω p s F) :
    (-u).fracDiffQuotLp = -u.fracDiffQuotLp := by
  simpa using fracDiffQuotLp_smul (-1 : ℝ) u

/-- `fracDiffQuotLp` commutes with subtraction. -/
theorem fracDiffQuotLp_sub (u v : WspSpace μ Ω p s F) :
    (u - v).fracDiffQuotLp = u.fracDiffQuotLp - v.fracDiffQuotLp := by
  rw [sub_eq_add_neg, fracDiffQuotLp_add, fracDiffQuotLp_neg, sub_eq_add_neg]

variable (μ Ω p s F) in
/-- `WspSpace.fracDiffQuotLp` as a linear map. -/
@[simps]
def fracDiffQuotLpₗ : WspSpace μ Ω p s F →ₗ[ℝ]
    Lp (FrobeniusMultilinear E F ⌊s⌋₊) p ((μ.restrict Ω).prod (μ.restrict Ω)) where
  toFun := fracDiffQuotLp
  map_add' := fracDiffQuotLp_add
  map_smul' := fracDiffQuotLp_smul

variable (μ Ω p s F) in
/-- The pair `(u, fracDiffQuotLp u)` in `WithLp p (W^{k,p}(Ω; F) × Lᵖ(Ω × Ω))`, `k = ⌊s⌋₊`. It
defines the Sobolev norm and is an isometry (`WspSpace.toProdLpₗᵢ`). -/
def toProdLp : WspSpace μ Ω p s F →ₗ[ℝ] WithLp p (WkpSpace μ Ω p ⌊s⌋₊ F ×
    Lp (FrobeniusMultilinear E F ⌊s⌋₊) p ((μ.restrict Ω).prod (μ.restrict Ω))) :=
  (WithLp.linearEquiv p ℝ _).symm.toLinearMap ∘ₗ
    (toWkpSpaceₗ μ Ω p s F).prod (fracDiffQuotLpₗ μ Ω p s F)

/-- `toProdLp u = (u, fracDiffQuotLp u)`. -/
@[simp]
theorem toProdLp_apply (u : WspSpace μ Ω p s F) :
    toProdLp μ Ω p s F u = WithLp.toLp p (u.toWkpSpace, u.fracDiffQuotLp) := rfl

/-- The first component of `toProdLp u` is `u ∈ W^{⌊s⌋₊,p}`. -/
@[simp]
theorem toProdLp_fst (u : WspSpace μ Ω p s F) : (toProdLp μ Ω p s F u).fst = u.toWkpSpace :=
  rfl

/-- The second component of `toProdLp u` is `fracDiffQuotLp u`. -/
@[simp]
theorem toProdLp_snd (u : WspSpace μ Ω p s F) :
    (toProdLp μ Ω p s F u).snd = u.fracDiffQuotLp := rfl

/-- `toProdLp` commutes with scalars of any normed field `𝕜` acting on `F`. -/
theorem toProdLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (u : WspSpace μ Ω p s F) : toProdLp μ Ω p s F (c • u) = c • toProdLp μ Ω p s F u := by
  rw [toProdLp_apply, toProdLp_apply, toWkpSpace_smul, fracDiffQuotLp_smul]
  rfl

/-- `toProdLp` is injective, since its first component determines `u`. -/
theorem toProdLp_injective : Function.Injective (toProdLp μ Ω p s F) :=
  fun _ _ h ↦ toWkpSpace_injective (congrArg WithLp.fst h)

/-- The **fractional Sobolev norm** on `W^{s,p}(Ω; F)`, induced by `WspSpace.toProdLp`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WspSpace μ Ω p s F) :=
  NormedAddCommGroup.induced _ _ (toProdLp μ Ω p s F) toProdLp_injective

/-- The Sobolev norm is the norm of `toProdLp u` in `WithLp p (_ × _)`. -/
theorem norm_def (u : WspSpace μ Ω p s F) : ‖u‖ = ‖toProdLp μ Ω p s F u‖ := rfl

/-- `W^{s,p}(Ω; F)` is a normed space (`1 ≤ p`) over any normed field `𝕜` acting on `F`
(commuting with the real scalars): `toProdLp` commutes with the scalars of `𝕜`
(`toProdLp_smul`). For `𝕜 = ℝ` this is the structure induced by `toProdLp`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    NormedSpace 𝕜 (WspSpace μ Ω p s F) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toProdLp_smul]
    exact norm_smul_le c _

variable (μ Ω p s F) in
/-- `WspSpace.toProdLp` as a linear isometry. -/
def toProdLpₗᵢ : WspSpace μ Ω p s F →ₗᵢ[ℝ] WithLp p (WkpSpace μ Ω p ⌊s⌋₊ F ×
    Lp (FrobeniusMultilinear E F ⌊s⌋₊) p ((μ.restrict Ω).prod (μ.restrict Ω))) where
  toLinearMap := toProdLp μ Ω p s F
  norm_map' _ := rfl

/-- The linear isometry `toProdLpₗᵢ` is `toProdLp`. -/
@[simp]
theorem coe_toProdLpₗᵢ : ⇑(toProdLpₗᵢ μ Ω p s F) = toProdLp μ Ω p s F := rfl

/-- The Sobolev norm for `p < ∞`: `‖u‖ = (‖u‖_{W^{k,p}}ᵖ + [D^k u]_{W^{σ,p}}ᵖ)^{1/p}`. -/
theorem norm_eq_add (hp : p ≠ ∞) (u : WspSpace μ Ω p s F) :
    ‖u‖ = (‖u.toWkpSpace‖ ^ p.toReal + ‖u.fracDiffQuotLp‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [norm_def, WithLp.prod_norm_eq_add
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp)]
  rfl

/-- The squared norm of `W^{s,2}(Ω; F)`: `‖u‖² = ‖u‖²_{H^k} + [D^k u]²_{W^{σ,2}}`. -/
theorem norm_sq_eq_add (u : WspSpace μ Ω 2 s F) :
    ‖u‖ ^ 2 = ‖u.toWkpSpace‖ ^ 2 + ‖u.fracDiffQuotLp‖ ^ 2 := by
  simp [norm_def, WithLp.prod_norm_sq_eq_of_L2]

/-- The Sobolev norm for `p = ∞`: `‖u‖ = max ‖u‖_{W^{k,∞}} [D^k u]_{W^{σ,∞}}`. -/
theorem norm_eq_max (u : WspSpace μ Ω ∞ s F) :
    ‖u‖ = max ‖u.toWkpSpace‖ ‖u.fracDiffQuotLp‖ := rfl

/-- For integer `s`, the Sobolev norm is the `W^{⌊s⌋₊,p}` norm. -/
theorem norm_of_fract_eq_zero (hs : Int.fract s = 0) (u : WspSpace μ Ω p s F) :
    ‖u‖ = ‖u.toWkpSpace‖ := by
  rw [norm_def, toProdLp_apply, fracDiffQuotLp_of_fract_eq_zero hs, WithLp.norm_toLp_fst]

/-- The Sobolev norm for `p < ∞` and noninteger `s`, through the homogeneous seminorm:
`‖u‖ₑᵖ = ‖u‖ₑᵖ_{W^{k,p}} + homogeneousWspENorm μ Ω p s uᵖ`. -/
theorem enorm_rpow_eq_add (hp : p ≠ ∞) (hs : Int.fract s ≠ 0) (u : WspSpace μ Ω p s F) :
    ‖u‖ₑ ^ p.toReal = ‖u.toWkpSpace‖ₑ ^ p.toReal + homogeneousWspENorm μ Ω p s u ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← enorm_fracDiffQuotLp hs, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_eq_add hp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

/-- `‖u‖_{W^{k,p}} ≤ ‖u‖_{W^{s,p}}`, `k = ⌊s⌋₊`. -/
theorem norm_toWkpSpace_le (u : WspSpace μ Ω p s F) : ‖u.toWkpSpace‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le (x := toProdLp μ Ω p s F u)

/-- `[D^k u]_{W^{σ,p}} ≤ ‖u‖_{W^{s,p}}`. -/
theorem norm_fracDiffQuotLp_le (u : WspSpace μ Ω p s F) : ‖u.fracDiffQuotLp‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le (x := toProdLp μ Ω p s F u)

/-- `‖u‖_{Lᵖ} ≤ ‖u‖_{W^{s,p}}`. -/
theorem norm_toLp_le (u : WspSpace μ Ω p s F) : ‖u.toLp‖ ≤ ‖u‖ :=
  (WkpSpace.norm_toLp_le u.toWkpSpace).trans (norm_toWkpSpace_le u)

/-- **Comparison with the homogeneous seminorm**: `homogeneousWspENorm μ Ω p s u ≤ ‖u‖ₑ` for
noninteger `s`. -/
theorem homogeneousWspENorm_le_enorm (hs : Int.fract s ≠ 0) (u : WspSpace μ Ω p s F) :
    homogeneousWspENorm μ Ω p s u ≤ ‖u‖ₑ := by
  rw [← enorm_fracDiffQuotLp hs]
  exact eNorm_le_iff_norm_le.2 (norm_fracDiffQuotLp_le u)

/-- `‖u‖_{W^{s,p}} ≤ ‖u‖_{W^{k,p}} + [D^k u]_{W^{σ,p}}` (the norm of the old sum form). -/
theorem norm_le_add (u : WspSpace μ Ω p s F) :
    ‖u‖ ≤ ‖u.toWkpSpace‖ + ‖u.fracDiffQuotLp‖ := by
  calc ‖WithLp.toLp p (u.toWkpSpace, u.fracDiffQuotLp)‖
      = ‖WithLp.toLp p (u.toWkpSpace, 0) + WithLp.toLp p (0, u.fracDiffQuotLp)‖ := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    _ ≤ _ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

end Normed

end WspSpace

/-! ### Continuous linear maps -/

namespace WspSpace

section ContinuousLinearMaps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

variable (𝕜 μ Ω p s F) in
/-- The inclusion `W^{s,p}(Ω; F) → Lᵖ(Ω; F)` as a continuous linear map of norm at most `1`,
`𝕜`-linear for any nontrivially normed field `𝕜` acting on `F` (`𝕜 = ℝ`, or `ℂ` for
complex-valued functions). -/
def toLpCLM : WspSpace μ Ω p s F →L[𝕜] Lp F p (μ.restrict Ω) :=
  LinearMap.mkContinuous { toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul } 1
    fun u ↦ by simpa using norm_toLp_le u

/-- `toLpCLM u = u.toLp`. -/
@[simp]
theorem toLpCLM_apply (u : WspSpace μ Ω p s F) : toLpCLM 𝕜 μ Ω p s F u = u.toLp := rfl

/-- The inclusion `W^{s,p} → Lᵖ` has norm at most `1`. -/
theorem norm_toLpCLM_le : ‖toLpCLM 𝕜 μ Ω p s F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable (𝕜 μ Ω p s F) in
/-- The inclusion `W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` as a continuous linear map of norm at most
`1`, `𝕜`-linear for any nontrivially normed field `𝕜` acting on `F`. -/
def toWkpSpaceCLM : WspSpace μ Ω p s F →L[𝕜] WkpSpace μ Ω p ⌊s⌋₊ F :=
  LinearMap.mkContinuous
    { toFun := toWkpSpace, map_add' := toWkpSpace_add, map_smul' := toWkpSpace_smul } 1
    fun u ↦ by simpa using norm_toWkpSpace_le u

/-- `toWkpSpaceCLM u = u.toWkpSpace`. -/
@[simp]
theorem toWkpSpaceCLM_apply (u : WspSpace μ Ω p s F) :
    toWkpSpaceCLM 𝕜 μ Ω p s F u = u.toWkpSpace := rfl

/-- The inclusion `W^{s,p} → W^{⌊s⌋₊,p}` has norm at most `1`. -/
theorem norm_toWkpSpaceCLM_le : ‖toWkpSpaceCLM 𝕜 μ Ω p s F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ContinuousLinearMaps

end WspSpace

namespace WspSpace

section Maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fact (1 ≤ p)]

variable (μ Ω p F) in
/-- The inclusion `W^{s,p}(Ω; F) → W^{k,p}(Ω; F)` for an integer `k ≤ s` (e.g.
`H^{2+ε} → H²`), a continuous linear map of norm at most `1`. -/
def toWkpSpaceOfLE {k : ℕ} (hk : (k : ℝ) ≤ s) : WspSpace μ Ω p s F →L[ℝ] WkpSpace μ Ω p k F :=
  (WkpSpace.inclusion ℝ μ Ω p F (Nat.le_floor hk)).comp (toWkpSpaceCLM ℝ μ Ω p s F)

/-- `toWkpSpaceOfLE` is the identity on the underlying classes in `Lᵖ`. -/
@[simp]
theorem toLp_toWkpSpaceOfLE {k : ℕ} (hk : (k : ℝ) ≤ s) (u : WspSpace μ Ω p s F) :
    (toWkpSpaceOfLE μ Ω p F hk u).toLp = u.toLp := rfl

/-- The inclusion `W^{s,p} → W^{k,p}`, `k ≤ s`, has norm at most `1`. -/
theorem norm_toWkpSpaceOfLE_le {k : ℕ} (hk : (k : ℝ) ≤ s) :
    ‖toWkpSpaceOfLE μ Ω p F hk‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (WkpSpace.norm_inclusion_le _)).trans
    norm_toWkpSpaceCLM_le)

variable (μ Ω p F) in
/-- **Integer order**: for `Int.fract s = 0`, `W^{s,p}(Ω; F)` is isometric to
`W^{⌊s⌋₊,p}(Ω; F)` through the identity of `Lᵖ`. -/
def equivWkpSpace (hs : Int.fract s = 0) : WspSpace μ Ω p s F ≃ₗᵢ[ℝ] WkpSpace μ Ω p ⌊s⌋₊ F where
  toLinearMap := toWkpSpaceₗ μ Ω p s F
  invFun v := ofWkpSpace v ((memWsp_iff_of_fract_eq_zero hs).2 v.memWkp)
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := (norm_of_fract_eq_zero hs u).symm

/-- `equivWkpSpace` is `toWkpSpace`. -/
@[simp]
theorem equivWkpSpace_apply (hs : Int.fract s = 0) (u : WspSpace μ Ω p s F) :
    equivWkpSpace μ Ω p F hs u = u.toWkpSpace := rfl

variable (μ Ω p F) in
/-- **Integer order**: `W^{k,p}(Ω; F)` in the sense of `WspSpace` is isometric to `WkpSpace`,
through the identity of `Lᵖ`. -/
def natCastEquivWkpSpace (k : ℕ) : WspSpace μ Ω p k F ≃ₗᵢ[ℝ] WkpSpace μ Ω p k F :=
  (equivWkpSpace μ Ω p F (Int.fract_natCast k)).trans
    (WkpSpace.equivOfOrderEq μ Ω p F (Nat.floor_natCast k))

/-- `natCastEquivWkpSpace` is the identity on the underlying classes in `Lᵖ`. -/
theorem toLp_natCastEquivWkpSpace (k : ℕ) (u : WspSpace μ Ω p k F) :
    (natCastEquivWkpSpace μ Ω p F k u).toLp = u.toLp := rfl

/-- The inverse of `natCastEquivWkpSpace` is the identity on the underlying classes in
`Lᵖ`. -/
theorem toLp_natCastEquivWkpSpace_symm (k : ℕ) (u : WkpSpace μ Ω p k F) :
    ((natCastEquivWkpSpace μ Ω p F k).symm u).toLp = u.toLp := rfl

end Maps

end WspSpace

/-! ### Completeness -/

namespace WspSpace

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Closedness of the range of `toProdLp`**: if `uₙ → v` in `W^{k,p}` and the difference
quotients of `D^k uₙ` converge in `Lᵖ(Ω × Ω)` to `Q`, then `Q` is the difference quotient of
`D^k v` (`fracDiffQuot_ae_eq_of_tendsto`), so `v ∈ W^{s,p}` and `(v, Q) = toProdLp v`. -/
theorem isClosed_range_toProdLp : IsClosed (Set.range (toProdLp μ Ω p s F)) := by
  refine IsSeqClosed.isClosed fun w G hw hlim ↦ ?_
  choose u hu using hw
  have h₁ : Tendsto (fun n ↦ (u n).toWkpSpace) atTop (𝓝 G.fst) :=
    (((WithLp.continuous_fst p _ _).tendsto G).comp hlim).congr fun n ↦ by
      simp only [Function.comp_apply, ← hu n, toProdLp_fst]
  have h₂ : Tendsto (fun n ↦ (u n).fracDiffQuotLp) atTop (𝓝 G.snd) :=
    (((WithLp.continuous_snd p _ _).tendsto G).comp hlim).congr fun n ↦ by
      simp only [Function.comp_apply, ← hu n, toProdLp_snd]
  by_cases hs : Int.fract s = 0
  · have h0 : G.snd = 0 := tendsto_nhds_unique h₂ (by
      simp only [fracDiffQuotLp_of_fract_eq_zero hs]
      exact tendsto_const_nhds)
    refine ⟨ofWkpSpace G.fst ((memWsp_iff_of_fract_eq_zero hs).2 G.fst.memWkp), ?_⟩
    rw [toProdLp_apply, fracDiffQuotLp_of_fract_eq_zero hs, toWkpSpace_ofWkpSpace, ← h0]
    rfl
  have hd := ((WkpSpace.continuous_derivLp ⌊s⌋₊ le_rfl).tendsto G.fst).comp h₁
  have hae := fracDiffQuot_ae_eq_of_tendsto hd h₂ fun n ↦ (coeFn_fracDiffQuotLp hs (u n)).symm
  have hmem : MemWsp μ Ω p s G.fst := by
    refine memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top.2 ⟨G.fst.memWkp, ?_⟩
    rw [G.fst.homogeneousWspENorm_eq_fracDiffENorm_derivLp hs, fracDiffENorm,
      eLpNorm_congr_ae hae]
    exact Lp.eLpNorm_lt_top _
  have hQ : (ofWkpSpace G.fst hmem).fracDiffQuotLp = G.snd :=
    Lp.ext ((coeFn_fracDiffQuotLp hs _).trans hae)
  refine ⟨ofWkpSpace G.fst hmem, ?_⟩
  rw [toProdLp_apply, toWkpSpace_ofWkpSpace, hQ]
  rfl

/-- **Completeness**: `W^{s,p}(Ω; F)` is a Banach space for `1 ≤ p` and a locally finite measure
`μ` (e.g. an additive Haar measure). -/
instance instCompleteSpace [IsLocallyFiniteMeasure μ] : CompleteSpace (WspSpace μ Ω p s F) :=
  (completeSpace_iff_isComplete_range (toProdLpₗᵢ μ Ω p s F).isometry.isUniformInducing).2
    isClosed_range_toProdLp.isComplete

end Complete

/-! ### `H^s` is a Hilbert space -/

section InnerProductScalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- `H^s(Ω; F) = W^{s,2}(Ω; F)` is an inner-product space over `𝕜 = ℝ` or `ℂ` (for `F` an
inner-product space over `𝕜` whose scalars commute with the real ones), with the inner product
pulled back from `WithLp 2 (_ × _)` by `toProdLp`: `⟪u, v⟫ = ⟪u, v⟫_{H^k} + ⟪Q u, Q v⟫_{L²(Ω × Ω)}`,
`Q u` the difference quotient of `D^k u`
(`WspSpace.inner_eq_inner_toWkpSpace_add_inner_fracDiffQuotLp`; `WspSpace.inner_def` for
`𝕜 = ℝ`). With `WspSpace.instCompleteSpace`, it is a Hilbert space. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (WspSpace μ Ω 2 s F) where
  inner u v := inner 𝕜 (toProdLp μ Ω 2 s F u) (toProdLp μ Ω 2 s F v)
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := 𝕜) (toProdLp μ Ω 2 s F u)
  conj_inner_symm u v :=
    inner_conj_symm (𝕜 := 𝕜) (toProdLp μ Ω 2 s F u) (toProdLp μ Ω 2 s F v)
  add_left u v w := by simp only [map_add, inner_add_left]
  smul_left u v c := by simp only [toProdLp_smul, inner_smul_left]

/-- The inner product of `H^s` (over `𝕜`) is the inner product of the images under `toProdLp`. -/
theorem inner_eq_inner_toProdLp (u v : WspSpace μ Ω 2 s F) :
    inner 𝕜 u v = inner 𝕜 (toProdLp μ Ω 2 s F u) (toProdLp μ Ω 2 s F v) := rfl

/-- The inner product of `H^s(Ω; F)` over `𝕜`: the `H^k` inner product plus the `L²(Ω × Ω)` inner
product of the difference quotients of `D^k u` and `D^k v`. -/
theorem inner_eq_inner_toWkpSpace_add_inner_fracDiffQuotLp (u v : WspSpace μ Ω 2 s F) :
    inner 𝕜 u v = inner 𝕜 u.toWkpSpace v.toWkpSpace +
      inner 𝕜 u.fracDiffQuotLp v.fracDiffQuotLp :=
  WithLp.prod_inner_apply _ _

end InnerProductScalar

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

open FrobeniusMultilinear

/-- The inner product of `H^s(Ω; F)`: the `H^k` inner product plus the `L²(Ω × Ω)` inner product
of the difference quotients of `D^k u` and `D^k v`. -/
theorem inner_def (u v : WspSpace μ Ω 2 s F) :
    ⟪u, v⟫ = ⟪u.toWkpSpace, v.toWkpSpace⟫ + ⟪u.fracDiffQuotLp, v.fracDiffQuotLp⟫ :=
  WithLp.prod_inner_apply _ _

/-- For noninteger `s`, the second term of the inner product of `H^s(Ω; F)`:
`∫∫_{Ω × Ω} ⟪D^k u x - D^k u y, D^k v x - D^k v y⟫_F / ‖x - y‖^{n + 2σ}`, written with the
difference quotients. -/
theorem inner_fracDiffQuotLp (hs : Int.fract s ≠ 0) (u v : WspSpace μ Ω 2 s F) :
    ⟪u.fracDiffQuotLp, v.fracDiffQuotLp⟫ = ∫ z, ⟪fracDiffQuot 2 (Int.fract s)
      (fun x ↦ toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ u x)) z, fracDiffQuot 2 (Int.fract s)
      (fun x ↦ toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ v x)) z⟫
      ∂(μ.restrict Ω).prod (μ.restrict Ω) := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fracDiffQuotLp' hs u, coeFn_fracDiffQuotLp' hs v] with z h₁ h₂
  rw [h₁, h₂]

end InnerProduct

end WspSpace

/-- **`W^{s,p}(Ω; F)` is second-countable**, hence separable, for every open `Ω`, an s-finite
measure `μ`, `1 ≤ p < ∞` and a separable Banach space `F`. -/
instance WspSpace.instSecondCountableTopology {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [SFinite μ] {Ω : Opens E} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SeparableSpace F] : SecondCountableTopology (WspSpace μ Ω p s F) := by
  simpa using (WspSpace.toProdLpₗᵢ μ Ω p s F).isometry.isEmbedding.secondCountableTopology

end PDEResLib
