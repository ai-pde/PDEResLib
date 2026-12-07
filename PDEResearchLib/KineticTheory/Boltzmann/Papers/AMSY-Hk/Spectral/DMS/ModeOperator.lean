import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Multiplication

/-!
# The Fourier modes of `L(µ) - v · ∇ₓ`

On the `n`-th Fourier mode in `x ∈ 𝕋ᵈ` (`n ∈ ℤᵈ`, the mode `e^{2πi n·x}`), the operator
`L(µ) - v · ∇ₓ` of AMSY §4.1 acts as `Lₙ = L(µ) - 2πi (v · n)` on the Gaussian velocity space.
This file defines the transport part and the mode operator.

* The transport `-2πi (v · n)` is the generator of the multiplication group
  `e^{-2πi t (v · n)}` (`C0Semigroup.ofMultiplier`), i.e. the maximal multiplication operator.
* `Lₙ` is realized weakly, through the form of `L(µ)`: `f ∈ D(Lₙ)` when `f` is in the form domain
  `D(T)` of `-L(µ) = T†T` and there is `h` with
  `⟪φ, h⟫ = -⟪T φ, T f⟫ - ⟪Aₙ φ, f⟫` for all test functions `φ ∈ D(T) ∩ D(Aₙ)`, where
  `Aₙ = -2πi (v · n)`; then `Lₙ f = h`. This is the maximal realization: it contains
  `L(µ) + Aₙ` on `D(L(µ)) ∩ D(Aₙ)` (`modeOperator_eq_add`), and for `n = 0` it is `L(µ)`.

AMSY treat `L(µ) - v · ∇ₓ` on a dense subset (Prop. 4.3 and its footnote); the weak realization
is what the uniqueness argument there needs (audit issue I5). Generation is in `ModeGeneration`.

## Main definitions

* `waveVector n`, `transportSymbol n v = -2πi ⟪n, v⟫`, `transportOp n` (the maximal
  multiplication operator);
* `modeTestSpace K n = D(T) ∩ D(Aₙ)`;
* `modeOperator K n`: the weak realization of `L(µ) - 2πi (v · n)`.

## Main results

* `inner_modeOperator`: `⟪φ, Lₙ f⟫ = -⟪T φ, T f⟫ - ⟪Aₙ φ, f⟫` on test functions;
* `mem_modeOperator_domain_of`, `modeOperator_apply_of`: the converse;
* `modeOperator_eq_add`: `Lₙ` extends `L(µ) + Aₙ` on `D(L(µ)) ∩ D(Aₙ)`;
* `schwartzCore_le_modeTestSpace`, `transportOp_toLp`: Schwartz functions are test functions.
-/

open MeasureTheory Filter Set PDEResLib LinearPMap Complex
open scoped ENNReal NNReal SchwartzMap InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-! ### The transport operator -/

/-- The wave vector `n ∈ ℤᵈ` as a velocity, `(n₁, …, n_d)`. -/
def waveVector (n : Fin d → ℤ) : Vel d := WithLp.toLp 2 fun j => (n j : ℝ)

/-- `⟪waveVector n, v⟫` expands as the sum `∑ j, (n j : ℝ) * v j`. -/
theorem inner_waveVector (n : Fin d → ℤ) (v : Vel d) :
    ⟪waveVector n, v⟫ = ∑ j, (n j : ℝ) * v j := by
  simp [waveVector, PiLp.inner_apply, mul_comm]

/-- The symbol `-2πi ⟪n, v⟫` of the transport on the `n`-th mode. -/
def transportSymbol (n : Fin d → ℤ) (v : Vel d) : ℂ :=
  ((-(2 * Real.pi * ⟪waveVector n, v⟫) : ℝ) : ℂ) * I

/-- The symbol as a real-linear map of the velocity. -/
def transportSymbolCLM (n : Fin d → ℤ) : Vel d →L[ℝ] ℂ :=
  (-(2 * Real.pi) : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ I).comp
    (innerSL ℝ (waveVector n)))

/-- `transportSymbolCLM n v` equals `transportSymbol n v`. -/
theorem transportSymbolCLM_apply (n : Fin d → ℤ) (v : Vel d) :
    transportSymbolCLM n v = transportSymbol n v := by
  simp [transportSymbolCLM, transportSymbol, Complex.real_smul]
  ring

/-- `transportSymbol n` is continuous. -/
theorem continuous_transportSymbol (n : Fin d → ℤ) : Continuous (transportSymbol n) := by
  have : transportSymbol n = transportSymbolCLM n :=
    funext fun v => (transportSymbolCLM_apply n v).symm
  rw [this]; exact (transportSymbolCLM n).continuous

/-- `(transportSymbol n v).re` vanishes. -/
theorem re_transportSymbol (n : Fin d → ℤ) (v : Vel d) : (transportSymbol n v).re = 0 := by
  simp [transportSymbol]

/-- `(starRingEnd ℂ) (transportSymbol n v)` equals `-transportSymbol n v`. -/
theorem conj_transportSymbol (n : Fin d → ℤ) (v : Vel d) :
    (starRingEnd ℂ) (transportSymbol n v) = -transportSymbol n v := by
  rw [transportSymbol, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The norm of `transportSymbol n v` is bounded above by `2 * Real.pi * ‖waveVector n‖ * ‖v‖`. -/
theorem norm_transportSymbol_le (n : Fin d → ℤ) (v : Vel d) :
    ‖transportSymbol n v‖ ≤ 2 * Real.pi * ‖waveVector n‖ * ‖v‖ := by
  rw [transportSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, mul_assoc]
  have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (waveVector n) v)
    Real.two_pi_pos.le
  linarith

/-- The transport group `e^{-2πi t ⟪n, v⟫}` on `L²(ℝᵈ; ℂ)`, a unitary multiplication group. -/
def transportGroup (n : Fin d → ℤ) : C0Semigroup ℂ (GaussianVelocitySpace d) :=
  C0Semigroup.ofMultiplier (μ := volume) (transportSymbol n)
    (continuous_transportSymbol n).aestronglyMeasurable (ω := 0)
    fun v => by rw [RCLike.re_to_complex, re_transportSymbol]

/-- The transport `Aₙ f = -2πi ⟪n, v⟫ f` on its maximal domain `{f | ⟪n, v⟫ f ∈ L²}`, as the
generator of the transport group. -/
def transportOp (n : Fin d → ℤ) :
    GaussianVelocitySpace d →ₗ.[ℂ] GaussianVelocitySpace d :=
  (transportGroup n).generator

/-- `f` belongs to `(transportOp n).domain` if and only if the map `fun v => transportSymbol n v *
f v` belongs to $L^2$. -/
theorem mem_transportOp_domain_iff {n : Fin d → ℤ} {f : GaussianVelocitySpace d} :
    f ∈ (transportOp n).domain ↔ MemLp (fun v => transportSymbol n v * f v) 2 :=
  C0Semigroup.ofMultiplier_mem_domain_iff _ _ _ f

/-- `(transportOp n f : Vel d → ℂ)` agrees with the map `fun v => transportSymbol n v * (f :
GaussianVelocitySpace d) v` almost everywhere with respect to `volume`. -/
theorem coeFn_transportOp (n : Fin d → ℤ) (f : (transportOp n).domain) :
    (transportOp n f : Vel d → ℂ) =ᵐ[volume]
      fun v => transportSymbol n v * (f : GaussianVelocitySpace d) v :=
  C0Semigroup.ofMultiplier_generator_ae _ _ _ f

/-- `Aₙ` is skew-symmetric: `⟪Aₙ φ, g⟫ = -⟪φ, Aₙ g⟫`. -/
theorem inner_transportOp_left (n : Fin d → ℤ) (φ g : (transportOp n).domain) :
    ⟪transportOp n φ, (g : GaussianVelocitySpace d)⟫_ℂ =
      -⟪(φ : GaussianVelocitySpace d), transportOp n g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_transportOp n φ, coeFn_transportOp n g] with v h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_transportSymbol]
  ring

/-- `re ⟪Aₙ φ, φ⟫ = 0`. -/
theorem re_inner_transportOp_self (n : Fin d → ℤ) (φ : (transportOp n).domain) :
    RCLike.re ⟪transportOp n φ, (φ : GaussianVelocitySpace d)⟫_ℂ = 0 := by
  have h := inner_transportOp_left n φ φ
  rw [← inner_conj_symm (φ : GaussianVelocitySpace d)] at h
  have h' := congrArg RCLike.re h
  rw [_root_.map_neg, RCLike.conj_re] at h'
  linarith

/-! ### Schwartz functions -/

/-- `transportSymbol n` has temperate growth. -/
theorem hasTemperateGrowth_transportSymbol (n : Fin d → ℤ) :
    Function.HasTemperateGrowth (transportSymbol n) := by
  have : transportSymbol n = transportSymbolCLM n :=
    funext fun v => (transportSymbolCLM_apply n v).symm
  rw [this]; exact (transportSymbolCLM n).hasTemperateGrowth

/-- The transport on Schwartz functions. -/
def transportSchwartz (n : Fin d → ℤ) : 𝓢(Vel d, ℂ) →L[ℂ] 𝓢(Vel d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (transportSymbol n)

/-- `transportSchwartz n φ v` equals `transportSymbol n v * φ v`. -/
theorem transportSchwartz_apply (n : Fin d → ℤ) (φ : 𝓢(Vel d, ℂ)) (v : Vel d) :
    transportSchwartz n φ v = transportSymbol n v * φ v := by
  rw [transportSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_transportSymbol n), smul_eq_mul]

/-- `φ.toLp 2 (volume : Measure (Vel d))` belongs to `(transportOp n).domain`. -/
theorem toLp_mem_transportOp_domain (n : Fin d → ℤ) (φ : 𝓢(Vel d, ℂ)) :
    φ.toLp 2 (volume : Measure (Vel d)) ∈ (transportOp n).domain := by
  rw [mem_transportOp_domain_iff]
  refine ((transportSchwartz n φ).memLp 2 volume).ae_eq ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with v hv
  rw [hv, transportSchwartz_apply]

/-- On Schwartz functions, `Aₙ` is the Schwartz transport. -/
theorem transportOp_toLp (n : Fin d → ℤ) (φ : 𝓢(Vel d, ℂ)) :
    transportOp n ⟨φ.toLp 2 volume, toLp_mem_transportOp_domain n φ⟩ =
      (transportSchwartz n φ).toLp 2 volume := by
  refine Lp.ext ?_
  filter_upwards [coeFn_transportOp n ⟨_, toLp_mem_transportOp_domain n φ⟩,
    φ.coeFn_toLp 2 volume, (transportSchwartz n φ).coeFn_toLp 2 volume] with v h1 h2 h3
  rw [h1, h3, transportSchwartz_apply]
  change _ * (φ.toLp 2 volume : Vel d → ℂ) v = _
  rw [h2]

/-! ### The mode operator -/

variable (K : CollisionKernel d) (n : Fin d → ℤ)

/-- The test space `D(T) ∩ D(Aₙ)` of the weak mode operator. -/
def modeTestSpace : Submodule ℂ (GaussianVelocitySpace d) :=
  (coreCollisionDifferenceOp K).domain ⊓ (transportOp n).domain

/-- The pair space `L²(µ_B) × L²(ℝᵈ)` of the weak formulation. -/
abbrev ModePairSpace := WithLp 2 (Lp ℂ 2 K.collisionMeasure × GaussianVelocitySpace d)

/-- The test operator `φ ↦ (T φ, Aₙ φ)` on `D(T) ∩ D(Aₙ)`. -/
def modeTestOp : GaussianVelocitySpace d →ₗ.[ℂ] ModePairSpace K where
  domain := modeTestSpace K n
  toFun := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    (((coreCollisionDifferenceOp K).toFun ∘ₗ Submodule.inclusion inf_le_left).prod
      ((transportOp n).toFun ∘ₗ Submodule.inclusion inf_le_right))

/-- The graph map `f ↦ (T f, f)` on the form domain. -/
def modeGraphOp : GaussianVelocitySpace d →ₗ.[ℂ] ModePairSpace K where
  domain := (coreCollisionDifferenceOp K).domain
  toFun := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    ((coreCollisionDifferenceOp K).toFun.prod (Submodule.subtype _))

/-- The domain `{f ∈ D(T) | (T f, f) ∈ D((T, Aₙ)†)}` of the mode operator. -/
def modeOperatorDomain : Submodule ℂ (GaussianVelocitySpace d) :=
  ((modeTestOp K n)†.domain.comap (modeGraphOp K).toFun).map (modeGraphOp K).domain.subtype

/-- `(modeGraphOp K).domRestrict (modeOperatorDomain K n) x` belongs to `(modeTestOp K
n)†.domain`. -/
private theorem modeGraphOp_mem_adjoint_domain
    (x : ((modeGraphOp K).domRestrict (modeOperatorDomain K n)).domain) :
    (modeGraphOp K).domRestrict (modeOperatorDomain K n) x ∈ (modeTestOp K n)†.domain := by
  obtain ⟨y, hy, hyx⟩ := (Submodule.mem_inf.1 x.2).1
  have : ((modeGraphOp K).domRestrict (modeOperatorDomain K n) x) = (modeGraphOp K) y := by
    change (modeGraphOp K) ⟨x, (Submodule.mem_inf.1 x.2).2⟩ = _
    congr 1
    exact Subtype.ext hyx.symm
  rw [this]
  exact hy

/-- **The mode operator** `Lₙ = L(µ) - 2πi (v · n)` in the weak (maximal) realization:
`Lₙ f = -(T, Aₙ)† (T f, f)`, i.e. `⟪φ, Lₙ f⟫ = -⟪T φ, T f⟫ - ⟪Aₙ φ, f⟫` for test functions. -/
def modeOperator : GaussianVelocitySpace d →ₗ.[ℂ] GaussianVelocitySpace d :=
  -((modeTestOp K n)†.comp ((modeGraphOp K).domRestrict (modeOperatorDomain K n))
    (modeGraphOp_mem_adjoint_domain K n))

variable {K n}

/-- `(modeOperator K n).domain` equals `modeOperatorDomain K n`. -/
theorem modeOperator_domain :
    (modeOperator K n).domain = modeOperatorDomain K n := by
  change ((modeGraphOp K).domRestrict (modeOperatorDomain K n)).domain = _
  change modeOperatorDomain K n ⊓ (coreCollisionDifferenceOp K).domain = _
  refine inf_eq_left.2 fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

/-- `(modeOperator K n).domain` is bounded above by `(coreCollisionDifferenceOp K).domain`. -/
theorem modeOperator_domain_le :
    (modeOperator K n).domain ≤ (coreCollisionDifferenceOp K).domain := by
  rw [modeOperator_domain]
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- `modeGraphOp K f` equals `WithLp.toLp 2 (coreCollisionDifferenceOp K f, (f :
GaussianVelocitySpace d))`. -/
theorem modeGraphOp_apply (f : (coreCollisionDifferenceOp K).domain) :
    modeGraphOp K f =
      WithLp.toLp 2 (coreCollisionDifferenceOp K f, (f : GaussianVelocitySpace d)) :=
  rfl

/-- `⟪modeTestOp K n φ, y⟫_ℂ` equals `⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1
φ.2).1⟩, y.fst⟫_ℂ + ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, y.snd⟫_ℂ`. -/
theorem inner_modeTestOp (φ : modeTestSpace K n) (y : ModePairSpace K) :
    ⟪modeTestOp K n φ, y⟫_ℂ =
      ⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩, y.fst⟫_ℂ +
        ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, y.snd⟫_ℂ :=
  WithLp.prod_inner_apply _ _

/-- `f` belongs to `(modeOperator K n).domain` if and only if there exists `hf : f ∈
(coreCollisionDifferenceOp K).domain` such that `modeGraphOp K ⟨f, hf⟩` belongs to `(modeTestOp K
n)†.domain`. -/
theorem mem_modeOperator_domain_iff {f : GaussianVelocitySpace d} :
    f ∈ (modeOperator K n).domain ↔ ∃ hf : f ∈ (coreCollisionDifferenceOp K).domain,
      modeGraphOp K ⟨f, hf⟩ ∈ (modeTestOp K n)†.domain := by
  rw [modeOperator_domain]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨f, hf⟩, h, rfl⟩

/-- The domain of `Lₙ` lies in the form domain; the form-domain element of `f ∈ D(Lₙ)`. -/
def modeOperatorFormElem (f : (modeOperator K n).domain) : (coreCollisionDifferenceOp K).domain :=
  ⟨f, modeOperator_domain_le f.2⟩

/-- `modeOperator K n f` equals `-(modeTestOp K n)† ⟨modeGraphOp K (modeOperatorFormElem f),
(mem_modeOperator_domain_iff.1 f.2).2⟩`. -/
theorem modeOperator_apply (f : (modeOperator K n).domain) :
    modeOperator K n f = -(modeTestOp K n)† ⟨modeGraphOp K (modeOperatorFormElem f),
      (mem_modeOperator_domain_iff.1 f.2).2⟩ :=
  LinearPMap.neg_apply _ f

variable (K n) in
/-- Assume `NonCutoff.HasAngularTailBound K s C`, `2 ≤ d`, `s < 1`, `0 ≤ γ + 2 * s`, and `∀ r > 0,
K.kin r = r ^ γ`. Then `((modeTestOp K n).domain : Set (GaussianVelocitySpace d))` is dense. -/
theorem dense_modeTestSpace {s γ : ℝ} {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    Dense ((modeTestOp K n).domain : Set (GaussianVelocitySpace d)) := by
  refine dense_schwartzCore.mono fun g hg => ?_
  obtain ⟨φ, rfl⟩ := mem_schwartzCore.1 hg
  exact ⟨schwartzCore_le_coreCollisionDifferenceOp_domain h hd hs hγ hk hg,
    toLp_mem_transportOp_domain n φ⟩

variable (n) in
/-- Schwartz functions are test functions. -/
theorem schwartzCore_le_modeTestSpace {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) : schwartzCore d ≤ modeTestSpace K n := by
  intro g hg
  obtain ⟨φ, rfl⟩ := mem_schwartzCore.1 hg
  exact ⟨schwartzCore_le_coreCollisionDifferenceOp_domain h hd hs hγ hk hg,
    toLp_mem_transportOp_domain n φ⟩

/-- **The weak identity** `⟪φ, Lₙ f⟫ = -⟪T φ, T f⟫ - ⟪Aₙ φ, f⟫` for test functions `φ`. -/
theorem inner_modeOperator {s γ : ℝ} {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (f : (modeOperator K n).domain) (φ : modeTestSpace K n) :
    ⟪(φ : GaussianVelocitySpace d), modeOperator K n f⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
          coreCollisionDifferenceOp K (modeOperatorFormElem f)⟫_ℂ -
        ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (f : GaussianVelocitySpace d)⟫_ℂ := by
  have hD := dense_modeTestSpace K n h hd hs hγ hk
  set y : (modeTestOp K n)†.domain :=
    ⟨modeGraphOp K (modeOperatorFormElem f), (mem_modeOperator_domain_iff.1 f.2).2⟩
  have key : ⟪(modeTestOp K n)† y, (φ : GaussianVelocitySpace d)⟫_ℂ =
      ⟪(y : ModePairSpace K), modeTestOp K n φ⟫_ℂ :=
    adjoint_isFormalAdjoint (T := modeTestOp K n) hD y φ
  have key' : ⟪(φ : GaussianVelocitySpace d), (modeTestOp K n)† y⟫_ℂ =
      ⟪modeTestOp K n φ, (y : ModePairSpace K)⟫_ℂ := by
    rw [← inner_conj_symm, key, inner_conj_symm]
  rw [modeOperator_apply, inner_neg_right]
  change -⟪(φ : GaussianVelocitySpace d), (modeTestOp K n)† y⟫_ℂ = _
  rw [key', inner_modeTestOp]
  change -(⟪_, coreCollisionDifferenceOp K (modeOperatorFormElem f)⟫_ℂ +
    ⟪_, (f : GaussianVelocitySpace d)⟫_ℂ) = _
  ring

/-- **Converse of the weak identity**: if `f` is in the form domain and `h` satisfies the weak
identity for all test functions, then `f ∈ D(Lₙ)` and `Lₙ f = h`. -/
theorem mem_modeOperator_domain_of {s γ : ℝ} {C : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (f : (coreCollisionDifferenceOp K).domain)
    (g : GaussianVelocitySpace d)
    (hg : ∀ φ : modeTestSpace K n, ⟪(φ : GaussianVelocitySpace d), g⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
          coreCollisionDifferenceOp K f⟫_ℂ -
        ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (f : GaussianVelocitySpace d)⟫_ℂ) :
    ∃ hf : (f : GaussianVelocitySpace d) ∈ (modeOperator K n).domain,
      modeOperator K n ⟨f, hf⟩ = g := by
  have hD := dense_modeTestSpace K n hK hd hs hγ hk
  have hadj : ∀ φ : modeTestSpace K n,
      ⟪-g, (φ : GaussianVelocitySpace d)⟫_ℂ = ⟪modeGraphOp K f, modeTestOp K n φ⟫_ℂ := by
    intro φ
    have h1 := inner_modeTestOp φ (modeGraphOp K f)
    have h2 : ⟪modeGraphOp K f, modeTestOp K n φ⟫_ℂ =
        (starRingEnd ℂ) ⟪modeTestOp K n φ, modeGraphOp K f⟫_ℂ := (inner_conj_symm _ _).symm
    rw [h2, h1, inner_neg_left, ← inner_conj_symm, hg φ]
    change _ = (starRingEnd ℂ) (⟪_, coreCollisionDifferenceOp K f⟫_ℂ +
      ⟪_, (f : GaussianVelocitySpace d)⟫_ℂ)
    rw [_root_.map_add, _root_.map_sub, _root_.map_neg]
    ring
  have hmem : modeGraphOp K f ∈ (modeTestOp K n)†.domain :=
    mem_adjoint_domain_of_exists (T := modeTestOp K n) _ ⟨-g, hadj⟩
  have hdom : (f : GaussianVelocitySpace d) ∈ (modeOperator K n).domain :=
    mem_modeOperator_domain_iff.2 ⟨f.2, hmem⟩
  refine ⟨hdom, ?_⟩
  rw [modeOperator_apply]
  have := adjoint_apply_eq (T := modeTestOp K n) hD ⟨modeGraphOp K f, hmem⟩ hadj
  change -((modeTestOp K n)† ⟨modeGraphOp K f, _⟩) = g
  rw [this, neg_neg]

/-- `Lₙ` extends `L(µ) + Aₙ` on `D(L(µ)) ∩ D(Aₙ)`. -/
theorem modeOperator_eq_add {s γ : ℝ} {C : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (f : (linearizedOperator K).domain)
    (hf : (f : GaussianVelocitySpace d) ∈ (transportOp n).domain) :
    ∃ hf' : (f : GaussianVelocitySpace d) ∈ (modeOperator K n).domain,
      modeOperator K n ⟨f, hf'⟩ = linearizedOperator K f + transportOp n ⟨f, hf⟩ := by
  refine mem_modeOperator_domain_of hK hd hs hγ hk ⟨f, linearizedOperator_domain_le K f.2⟩ _
    fun φ => ?_
  have h1 : ⟪(φ : GaussianVelocitySpace d), linearizedOperator K f⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
        coreCollisionDifferenceOp K ⟨f, linearizedOperator_domain_le K f.2⟩⟫_ℂ := by
    rw [← inner_conj_symm,
      inner_linearizedOperator hK hd hs hγ hk f ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
      _root_.map_neg, inner_conj_symm]
  have h2 := inner_transportOp_left n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩ ⟨f, hf⟩
  rw [inner_add_right, h1]
  change _ + ⟪(φ : GaussianVelocitySpace d), transportOp n ⟨f, hf⟩⟫_ℂ = _
  rw [h2]
  ring

end KineticTheory.Boltzmann.AMSY
