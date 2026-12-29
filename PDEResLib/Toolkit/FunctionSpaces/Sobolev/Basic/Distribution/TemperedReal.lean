import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Tempered
import Mathlib.Analysis.Distribution.Sobolev

/-!
# Real tempered distributions

A complex tempered distribution `u ∈ 𝓢'(E, ℂ)` is **real** (`TemperedDistribution.IsReal u`) if
`u (conj φ) = conj (u φ)` for every Schwartz function `φ`, where `conj φ` is the pointwise
conjugate. This is the one notion of realness for complex distributions on `E` in
`Sobolev/Core`: the realness of elements of `H^s` (`BesselPotentialSpace.IsReal`,
`Sobolev/Bessel/Real.lean`) is defined through it, and the version on an open set
`Ω` (`Sobolev/Basic/Distribution/Real.lean`) has the same form.

## Main definitions

* `SchwartzMap.conjCLM : 𝓢(D, ℂ) →SL[starRingEnd ℂ] 𝓢(D, ℂ)`: pointwise complex conjugation of
  Schwartz functions, a continuous conjugate-linear map.
* `TemperedDistribution.IsReal u`: `u (conj φ) = conj (u φ)` for all `φ ∈ 𝓢(E, ℂ)`.

## Main results

* Closure: `isReal_zero`, `IsReal.add`, `IsReal.real_smul`, `IsReal.neg`, `IsReal.sub`,
  `isReal_sum`, `isClosed_setOf_isReal` (closed in `𝓢'`), `IsReal.fourierMultiplierCLM`
  (Hermitian symmetric symbols `g (−ξ) = conj (g ξ)`), `IsReal.besselPotential`,
  `IsReal.lineDerivOp`.
* Function side: `isReal_iff_of_apply_eq_integral` (`u = T_f` for a locally integrable `f`: `u` is
  real iff `f` is real-valued a.e.), `isReal_lp_iff` (`f ∈ Lᵖ`) and
  `isReal_toTemperedDistribution_iff` (`f` of temperate growth: real-valued everywhere).
* Fourier side: `isReal_iff_of_fourier_apply_eq_integral` (`𝓕u` given by a locally integrable
  `g`: `u` is real iff `g (−ξ) = conj (g ξ)` a.e.).
-/

open MeasureTheory TemperedDistribution FourierTransform Filter
open scoped SchwartzMap ComplexConjugate LineDeriv

noncomputable section

namespace PDEResLib

/-! ### Conjugation of Schwartz functions -/

section Schwartz

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Pointwise complex conjugation `φ ↦ conj ∘ φ` of Schwartz functions, a continuous
conjugate-linear map. -/
def _root_.SchwartzMap.conjCLM : 𝓢(D, ℂ) →SL[starRingEnd ℂ] 𝓢(D, ℂ) :=
  SchwartzMap.mkCLM (fun φ x ↦ conj (φ x)) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun φ ↦ Complex.conjCLE.contDiff.comp (φ.smooth ⊤)) fun n ↦
      ⟨{n}, 1, zero_le_one, fun φ x ↦ by
        rw [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply, one_mul]
        have h : (fun x ↦ conj (φ x)) = Complex.conjLIE ∘ φ := rfl
        rw [h, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
        exact SchwartzMap.le_seminorm ℂ _ _ φ x⟩

/-- `SchwartzMap.conjCLM φ x` equals the complex conjugate of `φ x`. -/
@[simp]
theorem _root_.SchwartzMap.conjCLM_apply (φ : 𝓢(D, ℂ)) (x : D) :
    SchwartzMap.conjCLM φ x = conj (φ x) :=
  rfl

/-- `SchwartzMap.conjCLM` is an involution. -/
@[simp]
theorem _root_.SchwartzMap.conjCLM_conjCLM (φ : 𝓢(D, ℂ)) :
    SchwartzMap.conjCLM (SchwartzMap.conjCLM φ) = φ := by
  ext x
  simp

/-- `(SchwartzMap.conjCLM : 𝓢(D, ℂ) → 𝓢(D, ℂ))` is surjective. -/
theorem _root_.SchwartzMap.conjCLM_surjective :
    Function.Surjective (SchwartzMap.conjCLM : 𝓢(D, ℂ) → 𝓢(D, ℂ)) :=
  fun φ ↦ ⟨_, SchwartzMap.conjCLM_conjCLM φ⟩

/-- `∂_{m} (SchwartzMap.conjCLM φ)` equals `SchwartzMap.conjCLM (∂_{m} φ)`. -/
theorem _root_.SchwartzMap.lineDerivOp_conjCLM (m : D) (φ : 𝓢(D, ℂ)) :
    ∂_{m} (SchwartzMap.conjCLM φ) = SchwartzMap.conjCLM (∂_{m} φ) := by
  ext x
  have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.conjCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun L ↦ L m) h

end Schwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `𝓕⁻ (conj φ) = conj (𝓕 φ)`. -/
theorem _root_.SchwartzMap.fourierInv_conjCLM (φ : 𝓢(E, ℂ)) :
    𝓕⁻ (SchwartzMap.conjCLM φ) = SchwartzMap.conjCLM (𝓕 φ) := by
  ext ξ
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.conjCLM_apply, SchwartzMap.fourier_coe,
    Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
  congr 1
  ext v
  simp [Circle.smul_def]

/-- `𝓕 (conj φ) = conj (𝓕⁻ φ)`. -/
theorem _root_.SchwartzMap.fourier_conjCLM (φ : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.conjCLM φ) = SchwartzMap.conjCLM (𝓕⁻ φ) := by
  have h : 𝓕 (𝓕⁻ φ) = φ := fourier_fourierInv_eq φ
  conv_lhs => rw [← h, ← SchwartzMap.fourierInv_conjCLM]
  exact fourier_fourierInv_eq _

/-- Conjugation intertwines Fourier multipliers with Hermitian symmetric symbols:
`𝓕 (g • 𝓕⁻ (conj φ)) = conj (𝓕 (g • 𝓕⁻ φ))` when `g (−ξ) = conj (g ξ)`. -/
private theorem fourier_smulLeftCLM_fourierInv_conjCLM {g : E → ℂ}
    (hsym : ∀ ξ, g (-ξ) = conj (g ξ)) (φ : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ (SchwartzMap.conjCLM φ))) =
      SchwartzMap.conjCLM (𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ φ))) := by
  by_cases hg : g.HasTemperateGrowth
  · rw [← SchwartzMap.fourierInv_conjCLM]
    ext ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
    refine congrArg (fun f : E → ℂ ↦ 𝓕 f ξ) (funext fun x ↦ ?_)
    simp [hg, SchwartzMap.fourier_conjCLM, SchwartzMap.fourierInv_apply_eq, hsym]
  · simp [SchwartzMap.smulLeftCLM, hg]

/-! ### Real tempered distributions -/

section Def

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A tempered distribution `u ∈ 𝓢'(D, ℂ)` is **real** if `u (conj φ) = conj (u φ)` for every
Schwartz function `φ`. -/
def _root_.TemperedDistribution.IsReal (u : 𝓢'(D, ℂ)) : Prop :=
  ∀ φ : 𝓢(D, ℂ), u (SchwartzMap.conjCLM φ) = conj (u φ)

/-- The zero tempered distribution is real. -/
theorem _root_.TemperedDistribution.isReal_zero : (0 : 𝓢'(D, ℂ)).IsReal :=
  fun φ ↦ by simp

variable {u v : 𝓢'(D, ℂ)}

/-- The sum of two real tempered distributions is real. -/
theorem _root_.TemperedDistribution.IsReal.add (hu : u.IsReal) (hv : v.IsReal) :
    (u + v).IsReal :=
  fun φ ↦ by simp [hu φ, hv φ]

/-- Multiplication by a real scalar preserves reality of a tempered distribution. -/
theorem _root_.TemperedDistribution.IsReal.real_smul (c : ℝ) (hu : u.IsReal) :
    ((c : ℂ) • u).IsReal :=
  fun φ ↦ by simp [hu φ]

/-- The negative of a real tempered distribution is real. -/
theorem _root_.TemperedDistribution.IsReal.neg (hu : u.IsReal) : (-u).IsReal :=
  fun φ ↦ by simp [hu φ]

/-- The difference of two real tempered distributions is real. -/
theorem _root_.TemperedDistribution.IsReal.sub (hu : u.IsReal) (hv : v.IsReal) :
    (u - v).IsReal :=
  fun φ ↦ by simp [hu φ, hv φ]

/-- A finite sum of real tempered distributions is real. -/
theorem _root_.TemperedDistribution.isReal_sum {ι : Type*} (S : Finset ι) {u : ι → 𝓢'(D, ℂ)}
    (hu : ∀ i ∈ S, (u i).IsReal) : (∑ i ∈ S, u i).IsReal :=
  by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isReal_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Real tempered distributions form a closed set (for the topology of pointwise convergence). -/
theorem _root_.TemperedDistribution.isClosed_setOf_isReal :
    IsClosed {u : 𝓢'(D, ℂ) | u.IsReal} := by
  simp only [TemperedDistribution.IsReal, Set.ofPred_forall]
  exact isClosed_iInter fun φ ↦ isClosed_eq (continuous_eval_const _)
    (Complex.continuous_conj.comp (continuous_eval_const _))

/-- Derivatives of real distributions are real. -/
theorem _root_.TemperedDistribution.IsReal.lineDerivOp (m : D) (hu : u.IsReal) :
    (∂_{m} u).IsReal :=
  fun φ ↦ by
    rw [lineDerivOp_apply_apply, lineDerivOp_apply_apply, SchwartzMap.lineDerivOp_conjCLM,
      ← map_neg, hu]

end Def

variable {u : 𝓢'(E, ℂ)}

/-- A Fourier multiplier with Hermitian symmetric symbol (`g (−ξ) = conj (g ξ)`: a real operator)
maps real distributions to real distributions. -/
theorem _root_.TemperedDistribution.IsReal.fourierMultiplierCLM {g : E → ℂ}
    (hsym : ∀ ξ, g (-ξ) = conj (g ξ)) (hu : u.IsReal) :
    (fourierMultiplierCLM ℂ g u).IsReal :=
  fun φ ↦ by
    rw [fourierMultiplierCLM_apply_apply, fourierMultiplierCLM_apply_apply,
      fourier_smulLeftCLM_fourierInv_conjCLM hsym, hu]

/-- Bessel potentials of real distributions are real. -/
theorem _root_.TemperedDistribution.IsReal.besselPotential (r : ℝ) (hu : u.IsReal) :
    (besselPotential E ℂ r u).IsReal :=
  hu.fourierMultiplierCLM fun ξ ↦ by simp

/-! ### Function side -/

/-- `∫ ψ • g = ∫ ψ • h` for every `ψ` in the range of a surjective map iff `g = h` a.e. -/
private theorem forall_integral_eq_iff {g h : E → ℂ} (hg : LocallyIntegrable g volume)
    (hh : LocallyIntegrable h volume) {T : 𝓢(E, ℂ) → 𝓢(E, ℂ)} (hT : Function.Surjective T) :
    (∀ φ, ∫ x, T φ x • g x = ∫ x, T φ x • h x) ↔ g =ᵐ[volume] h := by
  refine ⟨fun H ↦ ae_eq_of_integral_schwartz_smul_eq hg hh fun ψ ↦ ?_, fun H φ ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := hT ψ
    exact H φ
  · exact integral_congr_ae (H.mono fun x hx ↦ by simp only [hx])

/-- **Realness, function side**: a tempered distribution given by a locally integrable function
`f` (`u φ = ∫ φ • f`) is real iff `f` is real-valued almost everywhere. -/
theorem _root_.TemperedDistribution.isReal_iff_of_apply_eq_integral {f : E → ℂ}
    (hf : LocallyIntegrable f volume) (hu : ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x • f x) :
    u.IsReal ↔ ∀ᵐ x, (f x).im = 0 := by
  have hcf : LocallyIntegrable (fun x ↦ conj (f x)) volume :=
    fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrableAtFilter_comp (hf x)
  have e : ∀ φ : 𝓢(E, ℂ), conj (u φ) = ∫ x, SchwartzMap.conjCLM φ x • conj (f x) := fun φ ↦ by
    rw [hu, ← integral_conj]
    simp
  have key := forall_integral_eq_iff hf hcf SchwartzMap.conjCLM_surjective
  simp only [← e, ← hu] at key
  refine key.trans ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · exact Complex.conj_eq_iff_im.1 hx.symm
  · exact (Complex.conj_eq_iff_im.2 hx).symm

/-- **Realness, function side, `Lᵖ`**: `f ∈ Lᵖ` is real as a tempered distribution iff it is
real-valued almost everywhere. -/
theorem _root_.TemperedDistribution.isReal_lp_iff {p : ENNReal} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure E)) :
    (f : 𝓢'(E, ℂ)).IsReal ↔ ∀ᵐ x, ((f : E → ℂ) x).im = 0 :=
  isReal_iff_of_apply_eq_integral ((Lp.memLp f).locallyIntegrable Fact.out)
    fun φ ↦ Lp.toTemperedDistribution_apply f φ

/-- **Realness, function side, temperate growth**: a function `f` of temperate growth is real as a
tempered distribution iff it is real-valued. -/
theorem _root_.TemperedDistribution.isReal_toTemperedDistribution_iff {f : E → ℂ}
    (hf : f.HasTemperateGrowth) :
    (hf.toTemperedDistribution volume).IsReal ↔ ∀ x, (f x).im = 0 := by
  rw [isReal_iff_of_apply_eq_integral hf.1.continuous.locallyIntegrable
    (fun φ ↦ Function.HasTemperateGrowth.toTemperedDistribution_apply volume hf φ)]
  have hc : Continuous fun x ↦ (f x).im := Complex.continuous_im.comp hf.1.continuous
  exact ⟨fun h ↦ congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 h),
    fun h ↦ ae_of_all _ h⟩

/-! ### Fourier side -/

/-- **Realness, Fourier side**: a tempered distribution whose Fourier transform is given by a
locally integrable function `g` (`𝓕u φ = ∫ φ • g`) is real iff `g` is Hermitian symmetric,
`g (−ξ) = conj (g ξ)` for a.e. `ξ`. -/
theorem _root_.TemperedDistribution.isReal_iff_of_fourier_apply_eq_integral {g : E → ℂ}
    (hg : LocallyIntegrable g volume) (hu : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    u.IsReal ↔ ∀ᵐ ξ, g (-ξ) = conj (g ξ) := by
  have happ : ∀ φ : 𝓢(E, ℂ), u φ = ∫ ξ, (𝓕⁻ φ) ξ • g ξ := fun φ ↦ by
    rw [← hu, ← fourierInv_apply, fourierInv_fourier_eq]
  set G : E → ℂ := fun ξ ↦ conj (g (-ξ))
  have hgn : LocallyIntegrable (fun ξ ↦ g (-ξ)) volume := by
    rw [locallyIntegrable_iff] at hg ⊢
    intro K hK
    have h := ((Measure.measurePreserving_neg (volume : Measure E)).integrableOn_comp_preimage
      (Homeomorph.neg E).measurableEmbedding).2 (hg _ hK.neg)
    open scoped Pointwise in
    have hs : (fun x : E ↦ -x) ⁻¹' (-K) = K := by ext x; simp
    rwa [hs] at h
  have hG : LocallyIntegrable G volume :=
    fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrableAtFilter_comp (hgn x)
  have e1 : ∀ φ : 𝓢(E, ℂ), u (SchwartzMap.conjCLM φ) =
      ∫ ξ, SchwartzMap.conjCLM (𝓕 φ) ξ • g ξ := fun φ ↦ by
    rw [happ, SchwartzMap.fourierInv_conjCLM]
  have e2 : ∀ φ : 𝓢(E, ℂ), conj (u φ) = ∫ ξ, SchwartzMap.conjCLM (𝓕 φ) ξ • G ξ := fun φ ↦ by
    rw [happ, ← integral_conj, ← integral_neg_eq_self]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ ↦ by simp [G, SchwartzMap.fourierInv_apply_eq]
  have hT : Function.Surjective fun φ : 𝓢(E, ℂ) ↦ SchwartzMap.conjCLM (𝓕 φ) := fun ψ ↦
    ⟨𝓕⁻ (SchwartzMap.conjCLM ψ), by simp⟩
  have key := forall_integral_eq_iff hg hG hT
  simp only [← e1, ← e2] at key
  refine key.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae h
    filter_upwards [h'] with ξ hξ
    simp [G, hξ]
  · have h' := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae h
    filter_upwards [h'] with ξ hξ
    simp [G, ← hξ]

end PDEResLib
