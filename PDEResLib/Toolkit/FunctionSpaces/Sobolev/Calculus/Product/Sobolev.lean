import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import PDEResLib.Toolkit.MeasureTheory.Lp.BilinearConvergence

/-!
# The product rule for two Sobolev functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
and `F` a real Banach space. For `u : E → ℝ` with weak differential `Du` and `v : E → F` with weak
differential `Dv` on `Ω`, this file proves the product rule

`D (u • v) = u • Dv + Du ⊗ v`  (`Du ⊗ v = (Du).smulRight v : w ↦ Du w • v`)

under Hölder conditions on compact subsets of `Ω`, and its consequences in the Sobolev classes
(Evans §5.2.3, Theorem 1): `W^{1,p} · W^{1,q} ⊆ W^{1,1}` for conjugate
exponents, `W^{1,p} · W^{1,q} ⊆ W^{1,r}` when the products lie in `Lʳ`, and
`W^{1,∞} · W^{1,q} ⊆ W^{1,q}`. The smooth-multiplier case (`u ∈ C¹(Ω)`) is
`HasWeakFDeriv.smul_of_contDiffOn` (`Sobolev/Calculus/Leibniz/ProductRule.lean`).

## Main results

* `PDEResLib.HasWeakFDeriv.smul`: **the product rule** for weak differentials: if `u, Du` are in
  `Lᵖ(K)` and `v, Dv` in `L^q(K)` for every compact `K ⊆ Ω`, `1/p + 1/q = 1`, then
  `u • Dv + Du ⊗ v` is a weak differential of `u • v` on `Ω`. No condition on `p` beyond
  `1 ≤ p ≤ ∞`, and `F` is any Banach space.
* `PDEResLib.hasWeakFDeriv_of_forall_dual`: weak differentials can be tested with continuous linear
  functionals on the values.
* `PDEResLib.MemWkp.smul`: `u ∈ W^{1,p}(Ω)`, `v ∈ W^{1,q}(Ω; F)` with `1/p + 1/q = 1` give
  `u • v ∈ W^{1,1}(Ω; F)`, and `PDEResLib.MemWkp.weakFDeriv_smul`: `D (u • v) = u • Dv + Du ⊗ v`
  a.e. on `Ω`.
* `PDEResLib.MemWkp.smul_of_memLp`: `u • v ∈ W^{1,r}(Ω; F)` as soon as `u • v` and
  `u • Dv + Du ⊗ v` lie in `Lʳ(Ω)`; `PDEResLib.MemWkp.smul_of_holderTriple`: the Hölder form, with
  `u ∈ Lᵃ(Ω)`, `v ∈ Lᵇ(Ω)`, `1/a + 1/q = 1/r = 1/p + 1/b`.
* `PDEResLib.MemWkp.smul_of_memWkp_top`: **multipliers in `W^{1,∞}`**: `u ∈ W^{1,∞}(Ω)` and
  `v ∈ W^{1,q}(Ω; F)`, `1 ≤ q ≤ ∞`, give `u • v ∈ W^{1,q}(Ω; F)`.
* `PDEResLib.holderTriple_ofReal`: a Hölder triple from the real identity
  `1/a + 1/b = 1/c`.

## Implementation notes

* For `p < ∞` the factor `u` is approximated near a compact `K ⊆ Ω` by smooth functions `uₙ` with
  `uₙ → u`, `Duₙ → Du` in `Lᵖ(K)` (`PDEResLib.HasWeakFDeriv.exists_seq_contDiffOn_tendsto`); the
  product rule with the `C¹` multiplier `uₙ` holds near `K`. By Hölder's inequality the products
  converge in `L¹(K)`, and the closure criterion `PDEResLib.hasWeakFDeriv_of_tendsto_eLpNorm_one`
  (`Sobolev/Basic/WeakDeriv.lean`) concludes.
* For `p = ∞` (so `q = 1`) the factor `v` cannot be mollified as a multiplier when `F` is
  infinite-dimensional. The identity is tested with every continuous linear functional `ℓ` on `F`:
  `ℓ ∘ v` is real-valued, so the roles of the two factors can be exchanged, and the Hahn–Banach
  theorem (`SeparatingDual`) recovers the vector identity.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- A **Hölder triple** from the real identity `1/a + 1/b = 1/c` with `a, b, c > 0`. -/
theorem holderTriple_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (inv_nonneg.2 ha.le)
      (inv_nonneg.2 hb.le), h]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-! ### Testing weak differentials with functionals -/

omit [FiniteDimensional ℝ E] in
/-- **Weak differentials can be tested with functionals**: if `f` and `Df` are locally integrable
on `Ω` and `ℓ ∘ Df` is a weak differential of `ℓ ∘ f` for every continuous linear functional `ℓ`
on `F`, then `Df` is a weak differential of `f`. -/
theorem hasWeakFDeriv_of_forall_dual {f : E → F} {Df : E → E →L[ℝ] F}
    (hf : LocallyIntegrableOn f Ω μ) (hDf : LocallyIntegrableOn Df Ω μ)
    (h : ∀ ℓ : StrongDual ℝ F, HasWeakFDeriv μ Ω (fun x ↦ ℓ (f x)) (fun x ↦ ℓ.comp (Df x))) :
    HasWeakFDeriv μ Ω f Df := by
  refine ⟨hDf, fun w ↦ ?_⟩
  have hDfw : LocallyIntegrableOn (fun x ↦ Df x w) Ω μ :=
    (ContinuousLinearMap.apply ℝ F w).locallyIntegrableOn_comp hDf
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨hf, hDfw, fun φ ↦ ?_⟩
  rw [(SeparatingDual.eq_iff_forall_dual_eq (R := ℝ))]
  intro ℓ
  have h1 := integrable_fderiv_testFunction_smul φ w hf
  have h2 := TestFunction.integrable_smul φ hDfw
  have hℓ := ((hasWeakLineDeriv_iff_integral.1 ((h ℓ).hasWeakLineDeriv w)).2.2 φ)
  rw [map_neg, ← ℓ.integral_comp_comm h1, ← ℓ.integral_comp_comm h2]
  simpa only [map_smul, ContinuousLinearMap.comp_apply] using hℓ

/-! ### Local integrability of products -/

section Products

variable {u : E → ℝ} {v : E → F} {p q : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- Hölder's inequality for a product of real functions, as a lower integral. -/
theorem lintegral_enorm_mul_le_eLpNorm_mul {α : Type*} {m : MeasurableSpace α} {ν : Measure α}
    [p.HolderConjugate q] {a b : α → ℝ} (ha : AEStronglyMeasurable a ν)
    (hb : AEStronglyMeasurable b ν) :
    ∫⁻ x, ‖a x * b x‖ₑ ∂ν ≤ eLpNorm a p ν * eLpNorm b q ν :=
  calc ∫⁻ x, ‖a x * b x‖ₑ ∂ν = eLpNorm (a • b) 1 ν := by
        rw [eLpNorm_one_eq_lintegral_eNorm (ha.smul hb)]
        rfl
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) ha hb

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- Hölder's inequality for `c ⊗ f` (`c` operator-valued). -/
theorem memLp_smulRight {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {r : ℝ≥0∞}
    [p.HolderTriple q r] {c : α → E →L[ℝ] ℝ} {f : α → F} (hc : MemLp c p ν)
    (hf : MemLp f q ν) : MemLp (fun x ↦ (c x).smulRight (f x)) r ν := by
  refine (hc.norm.smul hf.norm).of_le
    ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂ hc.aestronglyMeasurable
    hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  simp [ContinuousLinearMap.norm_smulRight_apply, norm_mul]

omit [BorelSpace E] in
/-- Local integrability of `u • v` and `u • Dv + Du ⊗ v` from Hölder conditions on compact
subsets. -/
theorem locallyIntegrableOn_smul_of_forall_isCompact
    [p.HolderConjugate q] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : E → ℝ} {g : E → G}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → MemLp u p (μ.restrict K))
    (hg : ∀ K, IsCompact K → K ⊆ Ω → MemLp g q (μ.restrict K)) :
    LocallyIntegrableOn (fun x ↦ u x • g x) Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  exact memLp_one_iff_integrable.1 ((hu K hK hKΩ).smul (r := 1) (hg K hK hKΩ))

omit [BorelSpace E] [CompleteSpace F] in
/-- Local integrability of `Du ⊗ v` from Hölder conditions on compact subsets. -/
theorem locallyIntegrableOn_smulRight_of_forall_isCompact
    [p.HolderConjugate q] {c : E → E →L[ℝ] ℝ}
    (hc : ∀ K, IsCompact K → K ⊆ Ω → MemLp c p (μ.restrict K))
    (hv : ∀ K, IsCompact K → K ⊆ Ω → MemLp v q (μ.restrict K)) :
    LocallyIntegrableOn (fun x ↦ (c x).smulRight (v x)) Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  exact memLp_one_iff_integrable.1 (memLp_smulRight (r := 1) (hc K hK hKΩ) (hv K hK hKΩ))

end Products

/-! ### The product rule -/

section ProductRule

variable [μ.IsAddHaarMeasure] {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {v : E → F}
  {Dv : E → E →L[ℝ] F} {p q : ℝ≥0∞}

/-- The product rule when the scalar factor has a finite exponent: the scalar factor is
mollified. -/
private theorem hasWeakFDeriv_smul_of_ne_top [p.HolderConjugate q] (hp : p ≠ ⊤)
    (hu : HasWeakFDeriv μ Ω u Du) (hv : HasWeakFDeriv μ Ω v Dv)
    (huK : ∀ K, IsCompact K → K ⊆ Ω → MemLp u p (μ.restrict K))
    (hDuK : ∀ K, IsCompact K → K ⊆ Ω → MemLp Du p (μ.restrict K))
    (hvK : ∀ K, IsCompact K → K ⊆ Ω → MemLp v q (μ.restrict K))
    (hDvK : ∀ K, IsCompact K → K ⊆ Ω → MemLp Dv q (μ.restrict K)) :
    HasWeakFDeriv μ Ω (fun x ↦ u x • v x) (fun x ↦ u x • Dv x + (Du x).smulRight (v x)) := by
  refine hasWeakFDeriv_of_tendsto_eLpNorm_one
    (locallyIntegrableOn_smul_of_forall_isCompact huK hvK)
    ((locallyIntegrableOn_smul_of_forall_isCompact huK hDvK).add
      (locallyIntegrableOn_smulRight_of_forall_isCompact hDuK hvK)) fun K hK hKΩ ↦ ?_
  obtain ⟨W, w, hKW, hWΩ, hw, hwu, hDw⟩ := hu.exists_seq_contDiffOn_tendsto
    (ENNReal.HolderConjugate.one_le p q) hp huK hDuK hK hKΩ
  have hwm (n : ℕ) : AEStronglyMeasurable (w n) (μ.restrict K) :=
    ((hw n).continuousOn.mono hKW).aestronglyMeasurable hK.measurableSet
  have hDwm (n : ℕ) : AEStronglyMeasurable (fderiv ℝ (w n)) (μ.restrict K) :=
    (((hw n).continuousOn_fderiv_of_isOpen W.isOpen (by simp)).mono hKW).aestronglyMeasurable
      hK.measurableSet
  have h2 := ((ContinuousLinearMap.lsmul ℝ ℝ).tendsto_eLpNorm_bilin_sub_left (r := 1)
    (hDvK K hK hKΩ) (huK K hK hKΩ).aestronglyMeasurable hwm hwu).add
    ((StrongDual.smulRightL ℝ E F).tendsto_eLpNorm_bilin_sub_left (r := 1)
      (hvK K hK hKΩ) (hDuK K hK hKΩ).aestronglyMeasurable hDwm hDw)
  rw [add_zero] at h2
  refine ⟨W, fun n x ↦ w n x • v x, fun n x ↦ w n x • Dv x + (fderiv ℝ (w n) x).smulRight (v x),
    hKW, .of_forall fun n ↦ (hv.mono hWΩ).smul_of_contDiffOn ((hw n).of_le (by simp)),
    (ContinuousLinearMap.lsmul ℝ ℝ).tendsto_eLpNorm_bilin_sub_left (r := 1)
      (hvK K hK hKΩ) (huK K hK hKΩ).aestronglyMeasurable hwm hwu,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ le_of_eq_of_le (congrArg (eLpNorm · 1 _) ?_) (eLpNorm_add_le le_rfl)⟩
  exact funext fun x ↦ add_sub_add_comm _ _ _ _

/-- **The product rule for weak differentials**: let `u : E → ℝ` and `v : E → F` have weak
differentials `Du`, `Dv` on `Ω`, with `u, Du ∈ Lᵖ(K)` and `v, Dv ∈ L^q(K)` for every compact
`K ⊆ Ω`, where `1/p + 1/q = 1`. Then `u • Dv + Du ⊗ v` is a weak differential of `u • v` on
`Ω`. -/
theorem HasWeakFDeriv.smul [p.HolderConjugate q] (hu : HasWeakFDeriv μ Ω u Du)
    (hv : HasWeakFDeriv μ Ω v Dv)
    (huK : ∀ K, IsCompact K → K ⊆ Ω → MemLp u p (μ.restrict K))
    (hDuK : ∀ K, IsCompact K → K ⊆ Ω → MemLp Du p (μ.restrict K))
    (hvK : ∀ K, IsCompact K → K ⊆ Ω → MemLp v q (μ.restrict K))
    (hDvK : ∀ K, IsCompact K → K ⊆ Ω → MemLp Dv q (μ.restrict K)) :
    HasWeakFDeriv μ Ω (fun x ↦ u x • v x) (fun x ↦ u x • Dv x + (Du x).smulRight (v x)) := by
  rcases ne_or_eq p ⊤ with hp | hp
  · exact hasWeakFDeriv_smul_of_ne_top hp hu hv huK hDuK hvK hDvK
  -- `p = ∞`, `q = 1`: exchange the factors after testing with functionals
  have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).1 hp
  subst hp hq
  refine hasWeakFDeriv_of_forall_dual (locallyIntegrableOn_smul_of_forall_isCompact huK hvK)
    ((locallyIntegrableOn_smul_of_forall_isCompact huK hDvK).add
      (locallyIntegrableOn_smulRight_of_forall_isCompact hDuK hvK)) fun ℓ ↦ ?_
  have hℓv : HasWeakFDeriv μ Ω (fun x ↦ ℓ (v x)) (fun x ↦ ℓ.comp (Dv x)) :=
    hv.continuousLinearMap_comp ℓ
  have h := hasWeakFDeriv_smul_of_ne_top (p := 1) (q := ⊤) ENNReal.one_ne_top hℓv hu
    (fun K hK hKΩ ↦ ℓ.comp_memLp' (hvK K hK hKΩ))
    (fun K hK hKΩ ↦ (ContinuousLinearMap.compL ℝ E F ℝ ℓ).comp_memLp' (hDvK K hK hKΩ))
    huK hDuK
  refine h.congr_ae (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · simp only [map_smul, smul_eq_mul, mul_comm]
  · ext y
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
      smul_eq_mul]
    ring

end ProductRule

/-! ### Sobolev functions -/

section MemWkp

variable [μ.IsAddHaarMeasure] {u : E → ℝ} {v : E → F} {p q r : ℝ≥0∞}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [CompleteSpace F] in
/-- `Lᵖ(Ω)` gives `Lᵖ(K)` for every `K ⊆ Ω`. -/
private theorem memLp_restrict_of_subset {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hg : MemLp g p (μ.restrict Ω)) : ∀ K, IsCompact K → K ⊆ Ω → MemLp g p (μ.restrict K) :=
  fun _ _ hKΩ ↦ hg.mono_measure (Measure.restrict_mono hKΩ le_rfl)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [CompleteSpace F] in
/-- `Lᵖ(Ω)` gives `L^s(K)` for `s ≤ p` and every compact `K ⊆ Ω` (a set of finite measure). -/
private theorem memLp_restrict_of_le [IsFiniteMeasureOnCompacts μ]
    {G : Type*} [NormedAddCommGroup G] {g : E → G} (hg : MemLp g p (μ.restrict Ω)) {s : ℝ≥0∞}
    (hsp : s ≤ p) : ∀ K, IsCompact K → K ⊆ Ω → MemLp g s (μ.restrict K) := fun K hK hKΩ ↦ by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (memLp_restrict_of_subset hg K hK hKΩ).mono_exponent hsp

/-- **The product rule in `W^{1,p} · W^{1,q}`**: for `u ∈ W^{1,p}(Ω)` and `v ∈ W^{1,q}(Ω; F)` with
`1/p + 1/q = 1`, `u • Dv + Du ⊗ v` is a weak differential of `u • v` on `Ω`. -/
theorem MemWkp.hasWeakFDeriv_smul [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    HasWeakFDeriv μ Ω (fun x ↦ u x • v x)
      (fun x ↦ u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x)) :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).smul (hv.hasWeakFDeriv_weakFDeriv le_rfl)
    (memLp_restrict_of_subset hu.memLp) (memLp_restrict_of_subset (hu.memLp_weakFDeriv le_rfl))
    (memLp_restrict_of_subset hv.memLp) (memLp_restrict_of_subset (hv.memLp_weakFDeriv le_rfl))

/-- **The weak differential of a product**: `D (u • v) = u • Dv + Du ⊗ v` a.e. on `Ω` for
`u ∈ W^{1,p}(Ω)`, `v ∈ W^{1,q}(Ω; F)`, `1/p + 1/q = 1`. -/
theorem MemWkp.weakFDeriv_smul [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    weakFDeriv μ Ω (fun x ↦ u x • v x) =ᵐ[μ.restrict Ω]
      fun x ↦ u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x) :=
  (hu.hasWeakFDeriv_smul hv).weakFDeriv_ae_eq

/-- **`W^{1,p} · W^{1,q} ⊆ W^{1,r}`**: for `u ∈ W^{1,p}(Ω)`, `v ∈ W^{1,q}(Ω; F)` with
`1/p + 1/q = 1`, the product `u • v` lies in `W^{1,r}(Ω; F)` as soon as `u • v` and
`u • Dv + Du ⊗ v` lie in `Lʳ(Ω)`. -/
theorem MemWkp.smul_of_memLp [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkp μ Ω q 1 v) (huv : MemLp (fun x ↦ u x • v x) r (μ.restrict Ω))
    (hD : MemLp (fun x ↦ u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x)) r
      (μ.restrict Ω)) :
    MemWkp μ Ω r 1 (fun x ↦ u x • v x) :=
  memWkp_one_iff.2 ⟨huv, _, hu.hasWeakFDeriv_smul hv, hD⟩

/-- **`W^{1,p} · W^{1,q} ⊆ W^{1,1}`** for conjugate exponents `1/p + 1/q = 1`. -/
theorem MemWkp.smul [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω q 1 v) :
    MemWkp μ Ω 1 1 (fun x ↦ u x • v x) :=
  hu.smul_of_memLp hv (hu.memLp.smul hv.memLp)
    (((hu.memLp.smul (hv.memLp_weakFDeriv le_rfl))).add
      (memLp_smulRight (hu.memLp_weakFDeriv le_rfl) hv.memLp))

/-- **`W^{1,p} · W^{1,q} ⊆ W^{1,r}`, Hölder form**: for `u ∈ W^{1,p}(Ω) ∩ Lᵃ(Ω)` and
`v ∈ W^{1,q}(Ω; F) ∩ Lᵇ(Ω)` with `1/p + 1/q = 1` and `1/a + 1/q = 1/r = 1/p + 1/b`, the product
`u • v` lies in `W^{1,r}(Ω; F)`. -/
theorem MemWkp.smul_of_holderTriple {a b : ℝ≥0∞} [p.HolderConjugate q] [a.HolderTriple q r]
    [p.HolderTriple b r] (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω q 1 v)
    (hua : MemLp u a (μ.restrict Ω)) (hvb : MemLp v b (μ.restrict Ω)) :
    MemWkp μ Ω r 1 (fun x ↦ u x • v x) :=
  hu.smul_of_memLp hv (hua.smul hv.memLp)
    ((hua.smul (hv.memLp_weakFDeriv le_rfl)).add
      (memLp_smulRight (hu.memLp_weakFDeriv le_rfl) hvb))

/-- **Multipliers in `W^{1,∞}`**: for `u ∈ W^{1,∞}(Ω)` and `v ∈ W^{1,q}(Ω; F)`, `1 ≤ q ≤ ∞`,
the product `u • v` lies in `W^{1,q}(Ω; F)`, with weak differential `u • Dv + Du ⊗ v`. -/
theorem MemWkp.hasWeakFDeriv_smul_of_memWkp_top (hq : 1 ≤ q) (hu : MemWkp μ Ω ⊤ 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    HasWeakFDeriv μ Ω (fun x ↦ u x • v x)
      (fun x ↦ u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x)) :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).smul (p := ⊤) (q := 1)
    (hv.hasWeakFDeriv_weakFDeriv le_rfl) (memLp_restrict_of_subset hu.memLp)
    (memLp_restrict_of_subset (hu.memLp_weakFDeriv le_rfl)) (memLp_restrict_of_le hv.memLp hq)
    (memLp_restrict_of_le (hv.memLp_weakFDeriv le_rfl) hq)

/-- **Multipliers in `W^{1,∞}`**: `u ∈ W^{1,∞}(Ω)` and `v ∈ W^{1,q}(Ω; F)`, `1 ≤ q ≤ ∞`, give
`u • v ∈ W^{1,q}(Ω; F)`. -/
theorem MemWkp.smul_of_memWkp_top (hq : 1 ≤ q) (hu : MemWkp μ Ω ⊤ 1 u)
    (hv : MemWkp μ Ω q 1 v) : MemWkp μ Ω q 1 (fun x ↦ u x • v x) :=
  memWkp_one_iff.2 ⟨hu.memLp.smul hv.memLp, _, hu.hasWeakFDeriv_smul_of_memWkp_top hq hv,
    (hu.memLp.smul (hv.memLp_weakFDeriv le_rfl)).add
      (memLp_smulRight (p := ⊤) (hu.memLp_weakFDeriv le_rfl) hv.memLp)⟩

/-- **The weak differential of a product with a `W^{1,∞}` multiplier**:
`D (u • v) = u • Dv + Du ⊗ v` a.e. on `Ω` for `u ∈ W^{1,∞}(Ω)`, `v ∈ W^{1,q}(Ω; F)`,
`1 ≤ q ≤ ∞`. -/
theorem MemWkp.weakFDeriv_smul_of_memWkp_top (hq : 1 ≤ q) (hu : MemWkp μ Ω ⊤ 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    weakFDeriv μ Ω (fun x ↦ u x • v x) =ᵐ[μ.restrict Ω]
      fun x ↦ u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x) :=
  (hu.hasWeakFDeriv_smul_of_memWkp_top hq hv).weakFDeriv_ae_eq

end MemWkp

end PDEResLib
