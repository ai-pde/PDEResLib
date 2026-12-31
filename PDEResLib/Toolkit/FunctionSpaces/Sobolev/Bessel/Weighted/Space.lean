import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# The polynomially weighted Sobolev spaces `H^m_ℓ`

For real `m, ℓ` and the weight `⟨v⟩ = (1 + ‖v‖²)^{1/2}`, the weighted Sobolev (Bessel potential)
space is

  `H^m_ℓ = {f ∈ 𝓢'(E, F) : ⟨v⟩^ℓ f ∈ H^m}`,  `‖f‖_{H^m_ℓ} = ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²}`,

where `⟨D⟩^m` is Mathlib's Bessel potential `TemperedDistribution.besselPotential` and
`⟨v⟩^ℓ f` is Mathlib's multiplication `TemperedDistribution.smulLeftCLM F (bracketWeight ℓ) f` of
tempered distributions by the temperate-growth function `bracketWeight ℓ v = (1 + ‖v‖²)^{ℓ/2}`.
This file defines `H^{m,p}_ℓ` for every `1 ≤ p ≤ ∞` on top of Mathlib's predicate `MemSobolev`; it
is the canonical weighted space (there is no second definition with the other order of
`⟨v⟩^ℓ` and `⟨D⟩^m`). The equivalence of the two orders,
`‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≈ ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²}`, is proved in
`Sobolev/Bessel/Weighted/OrderEquivalence.lean`.

## Main definitions

* `PDEResLib.bracketWeight ℓ : E → ℂ`: the weight `⟨v⟩^ℓ = (1 + ‖v‖²)^{ℓ/2}`.
* `PDEResLib.MemWeightedSobolev m ℓ p f`: `⟨v⟩^ℓ f ∈ H^{m,p}` (`MemSobolev m p`).
* `PDEResLib.WeightedBesselPotentialSpace E F m ℓ p`: the space `H^{m,p}_ℓ(E; F)` as a type
  synonym (a one-field structure, as `BesselPotentialSpace`), with the norm
  `‖u‖ = ‖⟨D⟩^m (⟨v⟩^ℓ u)‖_{Lᵖ}`.
* `WeightedBesselPotentialSpace.toBessel u : H^{m,p}`: the element `⟨v⟩^ℓ u`;
  `WeightedBesselPotentialSpace.toBesselₗᵢ : H^{m,p}_ℓ ≃ₗᵢ[ℂ] H^{m,p}` (inverse `⟨v⟩^{-ℓ}`).
* `WeightedBesselPotentialSpace.ofSchwartz`: Schwartz functions as elements of `H^{m,p}_ℓ`.
* `WeightedBesselPotentialSpace.dualPairing u v` for `u ∈ H^m_ℓ`, `v ∈ H^{-m}_{-ℓ}`
  (`p = 2`): `⟪⟨D⟩^m (⟨v⟩^ℓ u), ⟨D⟩^{-m} (⟨v⟩^{-ℓ} v)⟫_{L²}`.

## Main results

* Banach space (`instCompleteSpace`), Hilbert space for `p = 2` and a complex Hilbert space `F`
  (`instInnerProductSpace`); `continuous_toDistribution`: `H^{m,p}_ℓ → 𝓢'` is continuous.
* `ℓ = 0`: `memWeightedSobolev_zero_iff` and `toDistribution_toBessel_of_zero`
  (`H^{m,p}_0 = H^{m,p}` isometrically); `m = ℓ = 0`: `lpₗᵢ : H^{0,p}_0 ≃ₗᵢ[ℂ] Lᵖ` with
  `toDistribution_eq_lpₗᵢ` (the element is the `Lᵖ` function).
* Monotonicity in `m` (`p = 2`): `MemWeightedSobolev.mono` and the inclusion
  `WeightedBesselPotentialSpace.inclusion` with `‖inclusion‖ ≤ 1`. Monotonicity in `ℓ` uses the
  order equivalence and is in `Sobolev/Bessel/Weighted/OrderEquivalence.lean`.
* `memWeightedSobolev_smulLeftCLM_bracketWeight_iff`: `⟨v⟩^a f ∈ H^{m,p}_ℓ ↔ f ∈ H^{m,p}_{ℓ+a}`.
* Schwartz functions belong (`SchwartzMap.memWeightedSobolev`) and are dense for `p ≠ ∞`
  (`WeightedBesselPotentialSpace.denseRange_ofSchwartz`).
* The duality pairing (`p = 2`): `norm_dualPairing_le`,
  `|⟨u, v⟩| ≤ ‖u‖_{H^m_ℓ} ‖v‖_{H^{-m}_{-ℓ}}`; sesquilinearity (`dualPairing_add_left`, ...); and
  `dualPairing_ofSchwartz`: on Schwartz functions the pairing is `∫ ⟪f(x), g(x)⟫ dx`.

## Implementation notes

* The weight multiplication is Mathlib's `TemperedDistribution.smulLeftCLM`; on Schwartz functions
  it is `SchwartzMap.smulLeftCLM` (`smulLeftCLM_coe_schwartz`).
* The norm is induced by the linear equivalence `toBesselₗ : H^{m,p}_ℓ ≃ₗ[ℂ] H^{m,p}`,
  `u ↦ ⟨v⟩^ℓ u` (inverse `⟨v⟩^{-ℓ}`), so completeness and the Hilbert structure are those of
  `PDEResLib.BesselPotentialSpace`.
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

/-! ### The weight `⟨v⟩^ℓ` -/

section Weight

variable {E : Type*} [NormedAddCommGroup E]

/-- The weight `⟨v⟩^ℓ = (1 + ‖v‖²)^{ℓ/2}`, as a complex-valued function. -/
def bracketWeight (ℓ : ℝ) (v : E) : ℂ := (((1 + ‖v‖ ^ 2) ^ (ℓ / 2) : ℝ) : ℂ)

/-- `(bracketWeight ℓ : E → ℂ)` is given pointwise by `fun v ↦ (((1 + ‖v‖ ^ 2) ^ (ℓ / 2) : ℝ) :
ℂ)`. -/
theorem bracketWeight_def (ℓ : ℝ) :
    (bracketWeight ℓ : E → ℂ) = fun v ↦ (((1 + ‖v‖ ^ 2) ^ (ℓ / 2) : ℝ) : ℂ) :=
  rfl

/-- `bracketWeight ℓ v` equals `((bracket v ^ ℓ : ℝ) : ℂ)`. -/
theorem bracketWeight_eq (ℓ : ℝ) (v : E) : bracketWeight ℓ v = ((bracket v ^ ℓ : ℝ) : ℂ) := by
  rw [bracketWeight, bracket_rpow_eq]

/-- The norm of `bracketWeight ℓ v` equals `bracket v ^ ℓ`. -/
theorem norm_bracketWeight (ℓ : ℝ) (v : E) : ‖bracketWeight ℓ v‖ = bracket v ^ ℓ := by
  rw [bracketWeight_eq, Complex.norm_real, Real.norm_of_nonneg (bracket_rpow_pos v ℓ).le]

/-- `(bracketWeight ℓ : E → ℂ) * bracketWeight ℓ'` equals `bracketWeight (ℓ + ℓ')`. -/
theorem bracketWeight_mul_bracketWeight (ℓ ℓ' : ℝ) :
    (bracketWeight ℓ : E → ℂ) * bracketWeight ℓ' = bracketWeight (ℓ + ℓ') := by
  funext v
  simp only [Pi.mul_apply, bracketWeight_eq, ← Complex.ofReal_mul,
    ← Real.rpow_add (bracket_pos v)]

/-- `(bracketWeight 0 : E → ℂ)` is given pointwise by `fun _ ↦ 1`. -/
@[simp]
theorem bracketWeight_zero : (bracketWeight 0 : E → ℂ) = fun _ ↦ 1 := by
  funext v
  simp [bracketWeight]

/-- The complexified bracket weight has temperate growth. -/
theorem hasTemperateGrowth_bracketWeight [InnerProductSpace ℝ E] (ℓ : ℝ) :
    (bracketWeight ℓ : E → ℂ).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp Complex.ofRealCLM.hasTemperateGrowth
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (ℓ / 2))

end Weight

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `⟨v⟩^{ℓ'} (⟨v⟩^ℓ f) = ⟨v⟩^{ℓ + ℓ'} f` for tempered distributions. -/
@[simp]
theorem smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight (ℓ ℓ' : ℝ) (f : 𝓢'(E, F)) :
    smulLeftCLM F (bracketWeight ℓ') (smulLeftCLM F (bracketWeight ℓ) f) =
      smulLeftCLM F (bracketWeight (ℓ + ℓ')) f := by
  rw [smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_bracketWeight ℓ)
    (hasTemperateGrowth_bracketWeight ℓ'), bracketWeight_mul_bracketWeight]

omit [InnerProductSpace ℝ E] in
/-- `smulLeftCLM F (bracketWeight 0) f` equals `f`. -/
@[simp]
theorem smulLeftCLM_bracketWeight_zero [NormedSpace ℝ E] (f : 𝓢'(E, F)) :
    smulLeftCLM F (bracketWeight 0) f = f := by
  rw [bracketWeight_zero, smulLeftCLM_const, one_smul]

/-- `⟨v⟩^{-ℓ} ⟨v⟩^ℓ f = f`. -/
theorem smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight (ℓ : ℝ) (f : 𝓢'(E, F)) :
    smulLeftCLM F (bracketWeight (-ℓ)) (smulLeftCLM F (bracketWeight ℓ) f) = f := by
  rw [smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight, add_neg_cancel,
    smulLeftCLM_bracketWeight_zero]

/-- `⟨v⟩^ℓ ⟨v⟩^{-ℓ} f = f`. -/
theorem smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg (ℓ : ℝ) (f : 𝓢'(E, F)) :
    smulLeftCLM F (bracketWeight ℓ) (smulLeftCLM F (bracketWeight (-ℓ)) f) = f := by
  rw [smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight, neg_add_cancel,
    smulLeftCLM_bracketWeight_zero]

/-- On Schwartz functions, multiplication by a function of temperate growth (for instance the
weight `⟨v⟩^ℓ`) is the Schwartz-space multiplication. -/
theorem smulLeftCLM_coe_schwartz [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : g.HasTemperateGrowth) (f : 𝓢(E, F)) :
    smulLeftCLM F g (f : 𝓢'(E, F)) = ((SchwartzMap.smulLeftCLM F g f : 𝓢(E, F)) : 𝓢'(E, F)) := by
  ext u
  rw [smulLeftCLM_apply_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  congr 1 with x
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hg, smul_smul,
    smul_eq_mul, mul_comm]

end Distribution

/-! ### The predicate `MemWeightedSobolev` -/

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F] {m ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A tempered distribution `f` lies in the **weighted Sobolev space** `H^{m,p}_ℓ` if
`⟨v⟩^ℓ f ∈ H^{m,p}`, i.e. `⟨D⟩^m (⟨v⟩^ℓ f) ∈ Lᵖ` (Mathlib's `MemSobolev`), where
`⟨v⟩^ℓ = (1 + ‖v‖²)^{ℓ/2}` (`PDEResLib.bracketWeight`). -/
def MemWeightedSobolev (m ℓ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : 𝓢'(E, F)) : Prop :=
  MemSobolev m p (smulLeftCLM F (bracketWeight ℓ) f)

/-- `MemWeightedSobolev m ℓ p f` if and only if `MemSobolev m p (smulLeftCLM F (bracketWeight ℓ)
f)`. -/
theorem memWeightedSobolev_iff {f : 𝓢'(E, F)} :
    MemWeightedSobolev m ℓ p f ↔ MemSobolev m p (smulLeftCLM F (bracketWeight ℓ) f) :=
  Iff.rfl

/-- `H^{m,p}_0 = H^{m,p}`. -/
@[simp]
theorem memWeightedSobolev_zero_iff {f : 𝓢'(E, F)} :
    MemWeightedSobolev m 0 p f ↔ MemSobolev m p f := by
  rw [memWeightedSobolev_iff, smulLeftCLM_bracketWeight_zero]

/-- `⟨v⟩^a f ∈ H^{m,p}_ℓ ↔ f ∈ H^{m,p}_{ℓ + a}`. -/
theorem memWeightedSobolev_smulLeftCLM_bracketWeight_iff {a : ℝ} {f : 𝓢'(E, F)} :
    MemWeightedSobolev m ℓ p (smulLeftCLM F (bracketWeight a) f) ↔
      MemWeightedSobolev m (ℓ + a) p f := by
  rw [memWeightedSobolev_iff, smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight, add_comm,
    memWeightedSobolev_iff]

/-- Weighted Sobolev membership is closed under addition at fixed indices. -/
theorem MemWeightedSobolev.add {f g : 𝓢'(E, F)} (hf : MemWeightedSobolev m ℓ p f)
    (hg : MemWeightedSobolev m ℓ p g) : MemWeightedSobolev m ℓ p (f + g) := by
  rw [memWeightedSobolev_iff, map_add]
  exact MemSobolev.add hf hg

/-- The weighted Sobolev spaces are closed under negation. -/
theorem MemWeightedSobolev.neg {f : 𝓢'(E, F)} (hf : MemWeightedSobolev m ℓ p f) :
    MemWeightedSobolev m ℓ p (-f) := by
  rw [memWeightedSobolev_iff, map_neg]
  exact MemSobolev.neg hf

/-- The weighted Sobolev spaces are closed under subtraction. -/
theorem MemWeightedSobolev.sub {f g : 𝓢'(E, F)} (hf : MemWeightedSobolev m ℓ p f)
    (hg : MemWeightedSobolev m ℓ p g) : MemWeightedSobolev m ℓ p (f - g) := by
  rw [memWeightedSobolev_iff, map_sub]
  exact MemSobolev.sub hf hg

/-- Weighted Sobolev membership is closed under scalar multiplication at fixed indices. -/
theorem MemWeightedSobolev.smul (c : ℂ) {f : 𝓢'(E, F)} (hf : MemWeightedSobolev m ℓ p f) :
    MemWeightedSobolev m ℓ p (c • f) := by
  rw [memWeightedSobolev_iff, map_smul]
  exact MemSobolev.smul c hf

variable (E F m ℓ p) in
/-- The zero tempered distribution belongs to every weighted Sobolev space. -/
@[simp]
theorem memWeightedSobolev_zero : MemWeightedSobolev m ℓ p (0 : 𝓢'(E, F)) := by
  rw [memWeightedSobolev_iff, map_zero]
  exact memSobolev_fun_zero E F m p

/-- **Schwartz functions lie in every `H^{m,p}_ℓ`.** -/
theorem _root_.SchwartzMap.memWeightedSobolev (f : 𝓢(E, F)) :
    MemWeightedSobolev m ℓ p (f : 𝓢'(E, F)) := by
  rw [memWeightedSobolev_iff, smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _)]
  exact SchwartzMap.memSobolev _

end Predicate

section PredicateHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m ℓ : ℝ}

/-- **Monotonicity in the order**: `H^{m'}_ℓ ⊂ H^m_ℓ` for `m ≤ m'`. -/
theorem MemWeightedSobolev.mono {m' : ℝ} (h : m ≤ m') {f : 𝓢'(E, F)}
    (hf : MemWeightedSobolev m' ℓ 2 f) : MemWeightedSobolev m ℓ 2 f :=
  MemSobolev.mono h hf

end PredicateHilbert

/-! ### The space `H^{m,p}_ℓ` -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable (E F) in
/-- The weighted Sobolev space `H^{m,p}_ℓ` as a subspace of `𝓢'(E, F)`. -/
def weightedSobolevSubmodule (m ℓ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ 𝓢'(E, F) where
  carrier := {u | MemWeightedSobolev m ℓ p u}
  add_mem' := MemWeightedSobolev.add
  zero_mem' := memWeightedSobolev_zero E F m ℓ p
  smul_mem' c _ h := h.smul c

/-- A tempered distribution lies in `weightedSobolevSubmodule` exactly when it satisfies
`MemWeightedSobolev`. -/
theorem mem_weightedSobolevSubmodule_iff {m ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)} :
    u ∈ weightedSobolevSubmodule E F m ℓ p ↔ MemWeightedSobolev m ℓ p u :=
  Iff.rfl

/-- The **polynomially weighted Sobolev space**
`H^{m,p}_ℓ(E; F) = {f ∈ 𝓢' : ⟨v⟩^ℓ f ∈ H^{m,p}}` with the norm `‖f‖ = ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{Lᵖ}`:
a type synonym (a one-field structure) for `weightedSobolevSubmodule E F m ℓ p`. It is a Banach
space, and a Hilbert space for `p = 2` and a complex Hilbert space `F`. -/
structure WeightedBesselPotentialSpace (E F : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (m ℓ : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] where
  /-- View an element of `weightedSobolevSubmodule E F m ℓ p` as an element of `H^{m,p}_ℓ`. -/
  toWeightedBesselPotentialSpace ::
  /-- The element of `weightedSobolevSubmodule E F m ℓ p` underlying an element of `H^{m,p}_ℓ`. -/
  ofWeightedBesselPotentialSpace : weightedSobolevSubmodule E F m ℓ p

namespace WeightedBesselPotentialSpace

variable {m ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Algebraic

variable (E F m ℓ p) in
/-- `ofWeightedBesselPotentialSpace` and `toWeightedBesselPotentialSpace` as an equivalence. -/
@[simps]
protected def equiv :
    WeightedBesselPotentialSpace E F m ℓ p ≃ weightedSobolevSubmodule E F m ℓ p where
  toFun := ofWeightedBesselPotentialSpace
  invFun := toWeightedBesselPotentialSpace
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive commutative group structure on `WeightedBesselPotentialSpace E F m ℓ p`. -/
instance instAddCommGroup : AddCommGroup (WeightedBesselPotentialSpace E F m ℓ p) :=
  (WeightedBesselPotentialSpace.equiv E F m ℓ p).addCommGroup

/-- The module structure over `ℂ` on `WeightedBesselPotentialSpace E F m ℓ p`. -/
instance instModule : Module ℂ (WeightedBesselPotentialSpace E F m ℓ p) :=
  fast_instance%
    ({ WeightedBesselPotentialSpace.equiv E F m ℓ p with
      map_add' := fun _ _ ↦ rfl } : _ ≃+ _).module ℂ

/-- The tempered distribution underlying an element of `H^{m,p}_ℓ`. -/
def toDistribution (u : WeightedBesselPotentialSpace E F m ℓ p) : 𝓢'(E, F) :=
  u.ofWeightedBesselPotentialSpace

/-- `(toDistribution : WeightedBesselPotentialSpace E F m ℓ p → 𝓢'(E, F))` is injective. -/
theorem toDistribution_injective :
    Function.Injective
      (toDistribution : WeightedBesselPotentialSpace E F m ℓ p → 𝓢'(E, F)) := fun u v h ↦ by
  cases u; cases v
  exact congrArg toWeightedBesselPotentialSpace (Subtype.ext h)

/-- If `u.toDistribution = v.toDistribution`, then `u` equals `v`. -/
@[ext]
theorem ext {u v : WeightedBesselPotentialSpace E F m ℓ p}
    (h : u.toDistribution = v.toDistribution) : u = v :=
  toDistribution_injective h

/-- The underlying distribution of a weighted Sobolev vector satisfies the corresponding weighted
Sobolev membership condition. -/
theorem memWeightedSobolev (u : WeightedBesselPotentialSpace E F m ℓ p) :
    MemWeightedSobolev m ℓ p u.toDistribution :=
  u.ofWeightedBesselPotentialSpace.property

/-- The element of `H^{m,p}_ℓ` defined by a tempered distribution in `H^{m,p}_ℓ`. -/
def ofMemWeightedSobolev {u : 𝓢'(E, F)} (h : MemWeightedSobolev m ℓ p u) :
    WeightedBesselPotentialSpace E F m ℓ p :=
  toWeightedBesselPotentialSpace ⟨u, h⟩

/-- If `MemWeightedSobolev m ℓ p u`, then `(ofMemWeightedSobolev h).toDistribution` equals `u`. -/
@[simp]
theorem toDistribution_ofMemWeightedSobolev {u : 𝓢'(E, F)} (h : MemWeightedSobolev m ℓ p u) :
    (ofMemWeightedSobolev h).toDistribution = u :=
  rfl

/-- `(0 : WeightedBesselPotentialSpace E F m ℓ p).toDistribution` vanishes. -/
@[simp]
theorem toDistribution_zero :
    (0 : WeightedBesselPotentialSpace E F m ℓ p).toDistribution = 0 := rfl

/-- `(u + v).toDistribution` equals `u.toDistribution + v.toDistribution`. -/
@[simp]
theorem toDistribution_add (u v : WeightedBesselPotentialSpace E F m ℓ p) :
    (u + v).toDistribution = u.toDistribution + v.toDistribution := rfl

/-- `(c • u).toDistribution` equals `c • u.toDistribution`. -/
@[simp]
theorem toDistribution_smul (c : ℂ) (u : WeightedBesselPotentialSpace E F m ℓ p) :
    (c • u).toDistribution = c • u.toDistribution := rfl

/-- `(-u).toDistribution` equals `-u.toDistribution`. -/
@[simp]
theorem toDistribution_neg (u : WeightedBesselPotentialSpace E F m ℓ p) :
    (-u).toDistribution = -u.toDistribution := rfl

/-- `(u - v).toDistribution` equals `u.toDistribution - v.toDistribution`. -/
@[simp]
theorem toDistribution_sub (u v : WeightedBesselPotentialSpace E F m ℓ p) :
    (u - v).toDistribution = u.toDistribution - v.toDistribution := rfl

/-- Schwartz functions as elements of `H^{m,p}_ℓ`. -/
def ofSchwartz (f : 𝓢(E, F)) : WeightedBesselPotentialSpace E F m ℓ p :=
  ofMemWeightedSobolev (f.memWeightedSobolev (m := m) (ℓ := ℓ) (p := p))

/-- `(ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ p).toDistribution` equals `(f : 𝓢'(E,
F))`. -/
@[simp]
theorem toDistribution_ofSchwartz (f : 𝓢(E, F)) :
    (ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ p).toDistribution = (f : 𝓢'(E, F)) :=
  rfl

end Algebraic

/-! ### The isomorphism `u ↦ ⟨v⟩^ℓ u` with `H^{m,p}` -/

section ToBessel

/-- The element `⟨v⟩^ℓ u` of `H^{m,p}` for `u ∈ H^{m,p}_ℓ`. -/
def toBessel (u : WeightedBesselPotentialSpace E F m ℓ p) : BesselPotentialSpace E F m p :=
  BesselPotentialSpace.ofMemSobolev u.memWeightedSobolev

/-- `(toBessel u).toDistribution` equals `smulLeftCLM F (bracketWeight ℓ) u.toDistribution`. -/
@[simp]
theorem toDistribution_toBessel (u : WeightedBesselPotentialSpace E F m ℓ p) :
    (toBessel u).toDistribution = smulLeftCLM F (bracketWeight ℓ) u.toDistribution :=
  rfl

/-- The element `⟨v⟩^{-ℓ} g` of `H^{m,p}_ℓ` for `g ∈ H^{m,p}`: the inverse of `toBessel`. -/
def ofBessel (g : BesselPotentialSpace E F m p) : WeightedBesselPotentialSpace E F m ℓ p :=
  ofMemWeightedSobolev (u := smulLeftCLM F (bracketWeight (-ℓ)) g.toDistribution) <| by
    rw [memWeightedSobolev_iff, smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg]
    exact g.memSobolev

/-- `(ofBessel g : WeightedBesselPotentialSpace E F m ℓ p).toDistribution` equals `smulLeftCLM F
(bracketWeight (-ℓ)) g.toDistribution`. -/
@[simp]
theorem toDistribution_ofBessel (g : BesselPotentialSpace E F m p) :
    (ofBessel g : WeightedBesselPotentialSpace E F m ℓ p).toDistribution =
      smulLeftCLM F (bracketWeight (-ℓ)) g.toDistribution :=
  rfl

/-- `toBessel (ofBessel g : WeightedBesselPotentialSpace E F m ℓ p)` equals `g`. -/
@[simp]
theorem toBessel_ofBessel (g : BesselPotentialSpace E F m p) :
    toBessel (ofBessel g : WeightedBesselPotentialSpace E F m ℓ p) = g := by
  ext1
  rw [toDistribution_toBessel, toDistribution_ofBessel,
    smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight_neg]

/-- `ofBessel (toBessel u)` equals `u`. -/
@[simp]
theorem ofBessel_toBessel (u : WeightedBesselPotentialSpace E F m ℓ p) :
    ofBessel (toBessel u) = u := by
  ext1
  rw [toDistribution_ofBessel, toDistribution_toBessel,
    smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight]

variable (E F m ℓ p) in
/-- `u ↦ ⟨v⟩^ℓ u` as a linear equivalence `H^{m,p}_ℓ ≃ H^{m,p}`. -/
def toBesselₗ : WeightedBesselPotentialSpace E F m ℓ p ≃ₗ[ℂ] BesselPotentialSpace E F m p where
  toFun := toBessel
  invFun := ofBessel
  map_add' u v := by ext1; simp
  map_smul' c u := by ext1; simp
  left_inv := ofBessel_toBessel
  right_inv := toBessel_ofBessel

/-- `toBesselₗ E F m ℓ p u` equals `toBessel u`. -/
@[simp]
theorem toBesselₗ_apply (u : WeightedBesselPotentialSpace E F m ℓ p) :
    toBesselₗ E F m ℓ p u = toBessel u :=
  rfl

end ToBessel

/-! ### The norm -/

section Normed

/-- The **norm** of `H^{m,p}_ℓ`: `‖u‖ = ‖⟨v⟩^ℓ u‖_{H^{m,p}} = ‖⟨D⟩^m (⟨v⟩^ℓ u)‖_{Lᵖ}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedBesselPotentialSpace E F m ℓ p) :=
  NormedAddCommGroup.induced _ _ (toBesselₗ E F m ℓ p).toLinearMap
    (toBesselₗ E F m ℓ p).injective

/-- The normed vector space structure over `ℂ` on `WeightedBesselPotentialSpace E F m ℓ p`. -/
instance instNormedSpace : NormedSpace ℂ (WeightedBesselPotentialSpace E F m ℓ p) :=
  NormedSpace.induced ℂ _ _ (toBesselₗ E F m ℓ p).toLinearMap

/-- The norm of `u` equals the norm of `toBessel u`. -/
theorem norm_def (u : WeightedBesselPotentialSpace E F m ℓ p) : ‖u‖ = ‖toBessel u‖ := rfl

/-- The extended norm of `u` equals the extended norm of `toBessel u`. -/
theorem enorm_def (u : WeightedBesselPotentialSpace E F m ℓ p) : ‖u‖ₑ = ‖toBessel u‖ₑ := rfl

/-- `‖u‖_{H^{m,p}_ℓ} = ‖⟨D⟩^m (⟨v⟩^ℓ u)‖_{Lᵖ}`. -/
theorem norm_eq_norm_besselLp (u : WeightedBesselPotentialSpace E F m ℓ p) :
    ‖u‖ = ‖BesselPotentialSpace.besselLp (toBessel u)‖ := rfl

variable (E F m ℓ p) in
/-- **`H^{m,p}_ℓ ≃ H^{m,p}`**: `u ↦ ⟨v⟩^ℓ u` is a linear isometric equivalence, with inverse
`g ↦ ⟨v⟩^{-ℓ} g`. -/
def toBesselₗᵢ : WeightedBesselPotentialSpace E F m ℓ p ≃ₗᵢ[ℂ] BesselPotentialSpace E F m p where
  toLinearEquiv := toBesselₗ E F m ℓ p
  norm_map' _ := rfl

/-- `toBesselₗᵢ E F m ℓ p u` equals `toBessel u`. -/
@[simp]
theorem toBesselₗᵢ_apply (u : WeightedBesselPotentialSpace E F m ℓ p) :
    toBesselₗᵢ E F m ℓ p u = toBessel u :=
  rfl

/-- `(toBesselₗᵢ E F m ℓ p).symm g` equals `ofBessel g`. -/
@[simp]
theorem toBesselₗᵢ_symm_apply (g : BesselPotentialSpace E F m p) :
    (toBesselₗᵢ E F m ℓ p).symm g = ofBessel g :=
  rfl

/-- **Completeness**: `H^{m,p}_ℓ` is a Banach space. -/
instance instCompleteSpace : CompleteSpace (WeightedBesselPotentialSpace E F m ℓ p) :=
  (completeSpace_congr (e := (toBesselₗᵢ E F m ℓ p).toLinearEquiv.toEquiv)
    (toBesselₗᵢ E F m ℓ p).isometry.isUniformEmbedding).2 inferInstance

/-- The underlying tempered distribution depends continuously on `u ∈ H^{m,p}_ℓ`. -/
theorem continuous_toDistribution :
    Continuous (toDistribution : WeightedBesselPotentialSpace E F m ℓ p → 𝓢'(E, F)) := by
  have h : (toDistribution : WeightedBesselPotentialSpace E F m ℓ p → 𝓢'(E, F)) =
      smulLeftCLM F (bracketWeight (-ℓ)) ∘ BesselPotentialSpace.toDistribution ∘
        toBesselₗᵢ E F m ℓ p := by
    funext u
    simp
  rw [h]
  exact (smulLeftCLM F (bracketWeight (-ℓ))).continuous.comp
    (BesselPotentialSpace.continuous_toDistribution.comp (toBesselₗᵢ E F m ℓ p).continuous)

end Normed

/-! ### Schwartz functions; `ℓ = 0` -/

section Schwartz

/-- `⟨v⟩^ℓ f` for a Schwartz function `f` is the Schwartz function `⟨v⟩^ℓ f`. -/
theorem toBessel_ofSchwartz (f : 𝓢(E, F)) :
    toBessel (ofSchwartz f : WeightedBesselPotentialSpace E F m ℓ p) =
      BesselPotentialSpace.ofSchwartz (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) := by
  ext1
  rw [toDistribution_toBessel, toDistribution_ofSchwartz,
    smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _),
    BesselPotentialSpace.toDistribution_ofSchwartz]

/-- `(ofBessel (BesselPotentialSpace.ofSchwartz g) : WeightedBesselPotentialSpace E F m ℓ p)`
equals `ofSchwartz (SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) g)`. -/
theorem ofBessel_ofSchwartz (g : 𝓢(E, F)) :
    (ofBessel (BesselPotentialSpace.ofSchwartz g) : WeightedBesselPotentialSpace E F m ℓ p) =
      ofSchwartz (SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) g) := by
  ext1
  rw [toDistribution_ofBessel, BesselPotentialSpace.toDistribution_ofSchwartz,
    smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _), toDistribution_ofSchwartz]

/-- **Density of Schwartz functions in `H^{m,p}_ℓ`** for `1 ≤ p < ∞`. -/
theorem denseRange_ofSchwartz (hp : p ≠ ⊤) :
    DenseRange (ofSchwartz : 𝓢(E, F) → WeightedBesselPotentialSpace E F m ℓ p) := by
  have h := (toBesselₗᵢ E F m ℓ p).symm.surjective.denseRange.comp
    (BesselPotentialSpace.denseRange_ofSchwartz (E := E) (F := F) (s := m) hp)
    (toBesselₗᵢ E F m ℓ p).symm.continuous
  refine h.mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, (ofBessel_ofSchwartz g).symm⟩

/-- For `ℓ = 0`, `⟨v⟩^0 u = u`: `H^{m,p}_0 = H^{m,p}` isometrically. -/
@[simp]
theorem toDistribution_toBessel_of_zero (u : WeightedBesselPotentialSpace E F m 0 p) :
    (toBessel u).toDistribution = u.toDistribution := by
  rw [toDistribution_toBessel, smulLeftCLM_bracketWeight_zero]

/-- **`H^{0,p}_0 = Lᵖ`**: an element `u` of `H^{0,p}_0` is the `Lᵖ` function
`besselLp (toBessel u)`, whose `Lᵖ` norm is `‖u‖`. -/
theorem toDistribution_eq_besselLp_of_zero (u : WeightedBesselPotentialSpace E F 0 0 p) :
    u.toDistribution = (BesselPotentialSpace.besselLp (toBessel u) : 𝓢'(E, F)) := by
  rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero, toDistribution_toBessel_of_zero]

variable (E F p) in
/-- **`H^{0,p}_0 ≃ Lᵖ`** isometrically (`u ↦ u`, see `toDistribution_eq_besselLp_of_zero`). -/
def lpₗᵢ : WeightedBesselPotentialSpace E F 0 0 p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) :=
  (toBesselₗᵢ E F 0 0 p).trans (BesselPotentialSpace.besselLpₗᵢ E F 0 p)

/-- For `m = ℓ = 0` the underlying distribution is that of the corresponding `L^p` function. -/
theorem toDistribution_eq_lpₗᵢ (u : WeightedBesselPotentialSpace E F 0 0 p) :
    u.toDistribution = (lpₗᵢ E F p u : 𝓢'(E, F)) :=
  toDistribution_eq_besselLp_of_zero u

end Schwartz

/-! ### `H^m_ℓ` is a Hilbert space -/

section InnerProduct

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-- For a complex Hilbert space `F'`, `H^m_ℓ(E; F')` is a Hilbert space with
`⟪u, v⟫ = ⟪⟨v⟩^ℓ u, ⟨v⟩^ℓ v⟫_{H^m}`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (WeightedBesselPotentialSpace E F' m ℓ 2) where
  inner u v := inner ℂ (toBessel u) (toBessel v)
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℂ) (toBessel u)
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℂ) (toBessel u) (toBessel v)
  add_left u v w := by
    simp only [← toBesselₗ_apply, map_add, inner_add_left]
  smul_left u v c := by
    simp only [← toBesselₗ_apply, map_smul, inner_smul_left]

/-- `inner ℂ u v` equals `inner ℂ (toBessel u) (toBessel v)`. -/
theorem inner_def (u v : WeightedBesselPotentialSpace E F' m ℓ 2) :
    inner ℂ u v = inner ℂ (toBessel u) (toBessel v) :=
  rfl

/-! ### Monotonicity in the order `m` -/

variable (F') in
/-- The inclusion `H^{m'}_ℓ ⊂ H^m_ℓ` for `m ≤ m'`, the identity on tempered distributions. -/
def inclusion {m' : ℝ} (h : m ≤ m') :
    WeightedBesselPotentialSpace E F' m' ℓ 2 →L[ℂ] WeightedBesselPotentialSpace E F' m ℓ 2 :=
  (toBesselₗᵢ E F' m ℓ 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    BesselPotentialSpace.inclusion F' h ∘L
      (toBesselₗᵢ E F' m' ℓ 2).toLinearIsometry.toContinuousLinearMap

/-- If `m ≤ m'`, then `(inclusion F' h u).toDistribution` equals `u.toDistribution`. -/
@[simp]
theorem toDistribution_inclusion {m' : ℝ} (h : m ≤ m')
    (u : WeightedBesselPotentialSpace E F' m' ℓ 2) :
    (inclusion F' h u).toDistribution = u.toDistribution := by
  simp [inclusion, BesselPotentialSpace.toDistribution_inclusion]

/-- `‖u‖_{H^m_ℓ} ≤ ‖u‖_{H^{m'}_ℓ}` for `m ≤ m'`. -/
theorem norm_inclusion_apply_le {m' : ℝ} (h : m ≤ m')
    (u : WeightedBesselPotentialSpace E F' m' ℓ 2) : ‖inclusion F' h u‖ ≤ ‖u‖ := by
  simp only [inclusion, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  exact (BesselPotentialSpace.norm_inclusion_apply_le h _).trans_eq
    ((toBesselₗᵢ E F' m' ℓ 2).norm_map u)

/-- The inclusion for a smaller order `m` has norm at most `1`. -/
theorem norm_inclusion_le {m' : ℝ} (h : m ≤ m') : ‖inclusion F' (E := E) (ℓ := ℓ) h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact norm_inclusion_apply_le h u

/-! ### The duality pairing `H^m_ℓ × H^{-m}_{-ℓ} → ℂ` -/

/-- The **duality pairing** of `u ∈ H^m_ℓ` and `v ∈ H^{-m}_{-ℓ}`:
`⟪⟨D⟩^m (⟨v⟩^ℓ u), ⟨D⟩^{-m} (⟨v⟩^{-ℓ} v)⟫_{L²}` (conjugate-linear in `u`); on Schwartz functions
it is `∫ ⟪u(x), v(x)⟫ dx` (`dualPairing_ofSchwartz`). -/
def dualPairing (u : WeightedBesselPotentialSpace E F' m ℓ 2)
    (v : WeightedBesselPotentialSpace E F' (-m) (-ℓ) 2) : ℂ :=
  inner ℂ (BesselPotentialSpace.besselLp (toBessel u))
    (BesselPotentialSpace.besselLp (toBessel v))

/-- **The duality pairing is bounded**: `|⟨u, v⟩| ≤ ‖u‖_{H^m_ℓ} ‖v‖_{H^{-m}_{-ℓ}}`. -/
theorem norm_dualPairing_le (u : WeightedBesselPotentialSpace E F' m ℓ 2)
    (v : WeightedBesselPotentialSpace E F' (-m) (-ℓ) 2) : ‖dualPairing u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_inner_le_norm _ _

/-- The dual pairing is additive in the first argument. -/
theorem dualPairing_add_left (u u' : WeightedBesselPotentialSpace E F' m ℓ 2)
    (v : WeightedBesselPotentialSpace E F' (-m) (-ℓ) 2) :
    dualPairing (u + u') v = dualPairing u v + dualPairing u' v := by
  simp only [dualPairing, ← toBesselₗ_apply, map_add, BesselPotentialSpace.besselLp_add,
    inner_add_left]

/-- The dual pairing is additive in the second argument. -/
theorem dualPairing_add_right (u : WeightedBesselPotentialSpace E F' m ℓ 2)
    (v v' : WeightedBesselPotentialSpace E F' (-m) (-ℓ) 2) :
    dualPairing u (v + v') = dualPairing u v + dualPairing u v' := by
  simp only [dualPairing, ← toBesselₗ_apply, map_add, BesselPotentialSpace.besselLp_add,
    inner_add_right]

/-- The dual pairing is conjugate-homogeneous in the first argument. -/
theorem dualPairing_smul_left (c : ℂ) (u : WeightedBesselPotentialSpace E F' m ℓ 2)
    (v : WeightedBesselPotentialSpace E F' (-m) (-ℓ) 2) :
    dualPairing (c • u) v = (starRingEnd ℂ) c * dualPairing u v := by
  simp only [dualPairing, ← toBesselₗ_apply, map_smul, BesselPotentialSpace.besselLp_smul,
    inner_smul_left]

/-- The dual pairing is homogeneous in the second argument. -/
theorem dualPairing_smul_right (c : ℂ) (u : WeightedBesselPotentialSpace E F' m ℓ 2)
    (v : WeightedBesselPotentialSpace E F' (-m) (-ℓ) 2) :
    dualPairing u (c • v) = c * dualPairing u v := by
  simp only [dualPairing, ← toBesselₗ_apply, map_smul, BesselPotentialSpace.besselLp_smul,
    inner_smul_right]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F'] in
/-- `inner ℂ (bracketWeight a v • A) (bracketWeight (-a) v • B)` equals `inner ℂ A B`. -/
theorem _root_.PDEResLib.inner_bracketWeight_smul_bracketWeight_neg_smul (a : ℝ) (v : E)
    (A B : F') :
    inner ℂ (bracketWeight a v • A) (bracketWeight (-a) v • B) = inner ℂ A B := by
  rw [inner_smul_left, inner_smul_right, bracketWeight_eq, bracketWeight_eq, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos v), add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_mul]

omit [CompleteSpace F'] [InnerProductSpace ℂ F'] in
/-- `𝓕 (SchwartzMap.fourierMultiplierCLM F' (bracketWeight a) f) ξ` equals `bracketWeight a ξ • 𝓕
f ξ`. -/
theorem _root_.PDEResLib.fourier_fourierMultiplierCLM_bracketWeight [NormedSpace ℂ F']
    [CompleteSpace F'] (a : ℝ)
    (f : 𝓢(E, F')) (ξ : E) :
    𝓕 (SchwartzMap.fourierMultiplierCLM F' (bracketWeight a) f) ξ = bracketWeight a ξ • 𝓕 f ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight a)]

/-- On Schwartz functions the duality pairing is the `L²` pairing `∫ ⟪f(x), g(x)⟫ dx`. -/
theorem dualPairing_ofSchwartz (f g : 𝓢(E, F')) :
    dualPairing (ofSchwartz f : WeightedBesselPotentialSpace E F' m ℓ 2) (ofSchwartz g) =
      ∫ x, inner ℂ (f x) (g x) := by
  rw [dualPairing, toBessel_ofSchwartz, toBessel_ofSchwartz,
    BesselPotentialSpace.besselLp_ofSchwartz, BesselPotentialSpace.besselLp_ofSchwartz,
    ← SchwartzMap.inner_fourier_toL2_eq, SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
  have h1 : ∀ ξ, inner ℂ (𝓕 (SchwartzMap.fourierMultiplierCLM F' (bracketWeight m)
      (SchwartzMap.smulLeftCLM F' (bracketWeight ℓ) f)) ξ)
      (𝓕 (SchwartzMap.fourierMultiplierCLM F' (bracketWeight (-m))
        (SchwartzMap.smulLeftCLM F' (bracketWeight (-ℓ)) g)) ξ) =
      inner ℂ (𝓕 (SchwartzMap.smulLeftCLM F' (bracketWeight ℓ) f) ξ)
        (𝓕 (SchwartzMap.smulLeftCLM F' (bracketWeight (-ℓ)) g) ξ) := fun ξ ↦ by
    rw [fourier_fourierMultiplierCLM_bracketWeight, fourier_fourierMultiplierCLM_bracketWeight,
      inner_bracketWeight_smul_bracketWeight_neg_smul]
  have e : ∀ s : ℝ, (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) = bracketWeight s :=
    fun s ↦ rfl
  simp only [e]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    SchwartzMap.integral_inner_fourier_fourier]
  congr 1 with x
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight ℓ),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight (-ℓ)),
    inner_bracketWeight_smul_bracketWeight_neg_smul]

end InnerProduct

end WeightedBesselPotentialSpace

end PDEResLib
