import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import Mathlib.Analysis.LocallyConvex.SeparatingDual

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

* For `p < ∞` the factor `u` is mollified on a relatively compact neighbourhood of a compact
  `K ⊆ Ω`: `uₙ = ρₙ ⋆ u` is smooth near `K`, the product rule with the `C¹` multiplier `uₙ` holds
  there, and `uₙ → u`, `Duₙ → Du` in `Lᵖ(K)`. By Hölder's inequality the products converge in
  `L¹(K)`, and the closure criterion `PDEResLib.hasWeakFDeriv_of_tendsto_lintegral`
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
    (h : ∀ ℓ : StrongDual ℝ F, HasWeakFDeriv μ Ω (fun x => ℓ (f x)) (fun x => ℓ.comp (Df x))) :
    HasWeakFDeriv μ Ω f Df := by
  refine ⟨hDf, fun w => ?_⟩
  have hDfw : LocallyIntegrableOn (fun x => Df x w) Ω μ :=
    (ContinuousLinearMap.apply ℝ F w).locallyIntegrableOn_comp hDf
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨hf, hDfw, fun φ => ?_⟩
  rw [(SeparatingDual.eq_iff_forall_dual_eq (R := ℝ))]
  intro ℓ
  have h1 := integrable_fderiv_testFunction_smul φ w hf
  have h2 := integrable_testFunction_smul φ hDfw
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
        rw [eLpNorm_one_eq_lintegral_enorm (ha.smul hb)]
        rfl
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) ha hb

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- Hölder's inequality for `c ⊗ f` (`c` operator-valued). -/
theorem memLp_smulRight {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {r : ℝ≥0∞}
    [p.HolderTriple q r] {c : α → E →L[ℝ] ℝ} {f : α → F} (hc : MemLp c p ν)
    (hf : MemLp f q ν) : MemLp (fun x => (c x).smulRight (f x)) r ν := by
  refine (hc.norm.smul hf.norm).of_le
    ((ContinuousLinearMap.smulRightL ℝ E F).aestronglyMeasurable_comp₂ hc.aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simp [ContinuousLinearMap.norm_smulRight_apply, norm_mul]

omit [BorelSpace E] in
/-- Local integrability of `u • v` and `u • Dv + Du ⊗ v` from Hölder conditions on compact
subsets. -/
theorem locallyIntegrableOn_smul_of_forall_isCompact [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts μ] [p.HolderConjugate q] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : E → ℝ} {g : E → G}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → MemLp u p (μ.restrict K))
    (hg : ∀ K, IsCompact K → K ⊆ Ω → MemLp g q (μ.restrict K)) :
    LocallyIntegrableOn (fun x => u x • g x) Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  exact memLp_one_iff_integrable.1 ((hu K hK hKΩ).smul (r := 1) (hg K hK hKΩ))

omit [BorelSpace E] [CompleteSpace F] in
/-- Local integrability of `Du ⊗ v` from Hölder conditions on compact subsets. -/
theorem locallyIntegrableOn_smulRight_of_forall_isCompact [OpensMeasurableSpace E]
    [p.HolderConjugate q] {c : E → E →L[ℝ] ℝ}
    (hc : ∀ K, IsCompact K → K ⊆ Ω → MemLp c p (μ.restrict K))
    (hv : ∀ K, IsCompact K → K ⊆ Ω → MemLp v q (μ.restrict K)) :
    LocallyIntegrableOn (fun x => (c x).smulRight (v x)) Ω μ := by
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
    HasWeakFDeriv μ Ω (fun x => u x • v x) (fun x => u x • Dv x + (Du x).smulRight (v x)) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  refine hasWeakFDeriv_of_tendsto_lintegral
    (locallyIntegrableOn_smul_of_forall_isCompact huK hvK)
    ((locallyIntegrableOn_smul_of_forall_isCompact huK hDvK).add
      (locallyIntegrableOn_smulRight_of_forall_isCompact hDuK hvK)) fun K hK hKΩ => ?_
  have hKm : MeasurableSet K := hK.measurableSet
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  set Ω' : Opens E := ⟨V, hVo⟩
  have hΩ' : Ω' ≤ Ω := subset_closure.trans hVΩ
  have huV : MemLp u p (μ.restrict Ω') :=
    (huK _ hVc hVΩ).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hDuV : MemLp Du p (μ.restrict Ω') :=
    (hDuK _ hVc hVΩ).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hu' := hu.mono hΩ'
  -- the mollifiers, of radii small enough that `K ⊆ Ω'_ε`
  have hmoll : Tendsto (fun n : ℕ => (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually
    (hK.eventually_subset_shrinkOpens (Ω := Ω') hKV))
  set ψ : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hψ : Tendsto (fun n => (ψ n).rOut) atTop (𝓝 0) :=
    hmoll.comp (tendsto_add_atTop_nat N)
  have hKψ : ∀ n, K ⊆ shrinkOpens Ω' (ψ n).rOut := fun n => hN _ (Nat.le_add_left N n)
  set W : Opens E := shrinkOpens Ω' (ψ 0).rOut
  have hWψ : ∀ n, W ≤ shrinkOpens Ω' (ψ n).rOut := fun n => shrinkOpens_anti (by
    simp only [ψ, bumpOfRadius_rOut Nat.one_div_pos_of_nat]
    gcongr
    simp)
  have hWΩ : W ≤ Ω := (shrinkOpens_le (ψ 0).rOut_pos.le).trans hΩ'
  set w : ℕ → E → ℝ := fun n => (ψ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  set Dw : ℕ → E → E →L[ℝ] ℝ := fun n => (ψ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Du
  have hw : ∀ n, ContDiffOn ℝ ∞ (w n) (shrinkOpens Ω' (ψ n).rOut) := fun n =>
    contDiffOn_normed_convolution _ hu'.locallyIntegrableOn
  have hwd : ∀ n, ∀ x ∈ K, fderiv ℝ (w n) x = Dw n x := fun n x hx =>
    hu'.fderiv_normed_convolution _ (hKψ n hx)
  refine ⟨W, fun n => fun x => w n x • v x,
    fun n => fun x => w n x • Dv x + (fderiv ℝ (w n) x).smulRight (v x), hKψ 0,
    Eventually.of_forall fun n => (hv.mono hWΩ).smul_of_contDiffOn
      (((hw n).of_le (by simp)).mono (hWψ n)), ?_, ?_⟩
  · -- the functions: Hölder's inequality on `K`
    have hconv : Tendsto (fun n => eLpNorm (w n - u) p (μ.restrict K)) atTop (𝓝 0) :=
      tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') hK hKV hψ hp1 hp huV
    have hlim := ENNReal.Tendsto.mul_const (b := eLpNorm (fun x => ‖v x‖) q (μ.restrict K)) hconv
      (Or.inr (hvK K hK hKΩ).norm.eLpNorm_ne_top)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun n => ?_
    have hwK : AEStronglyMeasurable (w n) (μ.restrict K) :=
      ((hw n).continuousOn.mono (hKψ n)).aestronglyMeasurable hKm
    calc ∫⁻ x in K, ‖w n x • v x - u x • v x‖ₑ ∂μ
        = ∫⁻ x in K, ‖(w n - u) x * ‖v x‖‖ₑ ∂μ := lintegral_congr fun x => by
          rw [← sub_smul, ← ofReal_norm, ← ofReal_norm, norm_smul, norm_mul, norm_norm,
            Pi.sub_apply]
      _ ≤ eLpNorm (w n - u) p (μ.restrict K) * eLpNorm (fun x => ‖v x‖) q (μ.restrict K) :=
          lintegral_enorm_mul_le_eLpNorm_mul (p := p) (q := q) (hwK.sub (huK K hK hKΩ).aestronglyMeasurable)
            (hvK K hK hKΩ).aestronglyMeasurable.norm
  · -- the differentials
    have hconv : Tendsto (fun n => eLpNorm (w n - u) p (μ.restrict K)) atTop (𝓝 0) :=
      tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') hK hKV hψ hp1 hp huV
    have hconvD : Tendsto (fun n => eLpNorm (Dw n - Du) p (μ.restrict K)) atTop (𝓝 0) :=
      tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') hK hKV hψ hp1 hp hDuV
    have hlim := (ENNReal.Tendsto.mul_const (b := eLpNorm (fun x => ‖Dv x‖) q (μ.restrict K))
      hconv (Or.inr (hDvK K hK hKΩ).norm.eLpNorm_ne_top)).add
      (ENNReal.Tendsto.mul_const (b := eLpNorm (fun x => ‖v x‖) q (μ.restrict K))
      hconvD (Or.inr (hvK K hK hKΩ).norm.eLpNorm_ne_top))
    rw [zero_mul, zero_mul, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun n => ?_
    have hwK : AEStronglyMeasurable (w n) (μ.restrict K) :=
      ((hw n).continuousOn.mono (hKψ n)).aestronglyMeasurable hKm
    have hDwK : AEStronglyMeasurable (Dw n) (μ.restrict K) := by
      refine (((hw n).continuousOn_fderiv_of_isOpen (shrinkOpens _ _).isOpen (by simp)).mono
        (hKψ n)).aestronglyMeasurable hKm |>.congr ?_
      exact (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => hwd n x hx)
    calc ∫⁻ x in K, ‖(w n x • Dv x + (fderiv ℝ (w n) x).smulRight (v x)) -
          (u x • Dv x + (Du x).smulRight (v x))‖ₑ ∂μ
        ≤ ∫⁻ x in K, (‖(w n - u) x * ‖Dv x‖‖ₑ + ‖‖(Dw n - Du) x‖ * ‖v x‖‖ₑ) ∂μ := by
          refine setLIntegral_mono' hKm fun x hx => ?_
          rw [hwd n x hx]
          have heq : (w n x • Dv x + (Dw n x).smulRight (v x)) -
              (u x • Dv x + (Du x).smulRight (v x)) =
              (w n x - u x) • Dv x + (Dw n x - Du x).smulRight (v x) := by
            ext y
            simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              sub_smul]
            abel
          have h1 : ‖(w n x - u x) • Dv x + (Dw n x - Du x).smulRight (v x)‖ ≤
              ‖(w n - u) x * ‖Dv x‖‖ + ‖‖(Dw n - Du) x‖ * ‖v x‖‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_mul, norm_mul,
              norm_norm, norm_norm, norm_norm, Pi.sub_apply, Pi.sub_apply]
          rw [heq, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ x in K, ‖(w n - u) x * ‖Dv x‖‖ₑ ∂μ + ∫⁻ x in K, ‖‖(Dw n - Du) x‖ * ‖v x‖‖ₑ ∂μ :=
          lintegral_add_left' ((hwK.sub (huK K hK hKΩ).aestronglyMeasurable).aemeasurable.mul
            (hDvK K hK hKΩ).aestronglyMeasurable.norm.aemeasurable).enorm _
      _ ≤ _ := by
          refine add_le_add (lintegral_enorm_mul_le_eLpNorm_mul (p := p) (q := q)
            (hwK.sub (huK K hK hKΩ).aestronglyMeasurable)
            (hDvK K hK hKΩ).aestronglyMeasurable.norm) ?_
          refine (lintegral_enorm_mul_le_eLpNorm_mul (p := p) (q := q)
            (hDwK.sub (hDuK K hK hKΩ).aestronglyMeasurable).norm
            (hvK K hK hKΩ).aestronglyMeasurable.norm).trans_eq ?_
          rw [eLpNorm_norm _ (hDwK.sub (hDuK K hK hKΩ).aestronglyMeasurable)]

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
    HasWeakFDeriv μ Ω (fun x => u x • v x) (fun x => u x • Dv x + (Du x).smulRight (v x)) := by
  rcases ne_or_eq p ⊤ with hp | hp
  · exact hasWeakFDeriv_smul_of_ne_top hp hu hv huK hDuK hvK hDvK
  -- `p = ∞`, `q = 1`: exchange the factors after testing with functionals
  have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).1 hp
  subst hp hq
  refine hasWeakFDeriv_of_forall_dual (locallyIntegrableOn_smul_of_forall_isCompact huK hvK)
    ((locallyIntegrableOn_smul_of_forall_isCompact huK hDvK).add
      (locallyIntegrableOn_smulRight_of_forall_isCompact hDuK hvK)) fun ℓ => ?_
  have hℓv : HasWeakFDeriv μ Ω (fun x => ℓ (v x)) (fun x => ℓ.comp (Dv x)) :=
    hv.continuousLinearMap_comp ℓ
  have h := hasWeakFDeriv_smul_of_ne_top (p := 1) (q := ⊤) ENNReal.one_ne_top hℓv hu
    (fun K hK hKΩ => ℓ.comp_memLp' (hvK K hK hKΩ))
    (fun K hK hKΩ => (ContinuousLinearMap.compL ℝ E F ℝ ℓ).comp_memLp' (hDvK K hK hKΩ))
    huK hDuK
  refine h.congr_ae (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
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
  fun _ _ hKΩ => hg.mono_measure (Measure.restrict_mono hKΩ le_rfl)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [CompleteSpace F] in
/-- `Lᵖ(Ω)` gives `L^s(K)` for `s ≤ p` and every compact `K ⊆ Ω` (a set of finite measure). -/
private theorem memLp_restrict_of_le [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]
    {G : Type*} [NormedAddCommGroup G] {g : E → G} (hg : MemLp g p (μ.restrict Ω)) {s : ℝ≥0∞}
    (hsp : s ≤ p) : ∀ K, IsCompact K → K ⊆ Ω → MemLp g s (μ.restrict K) := fun K hK hKΩ => by
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (memLp_restrict_of_subset hg K hK hKΩ).mono_exponent hsp

/-- **The product rule in `W^{1,p} · W^{1,q}`**: for `u ∈ W^{1,p}(Ω)` and `v ∈ W^{1,q}(Ω; F)` with
`1/p + 1/q = 1`, `u • Dv + Du ⊗ v` is a weak differential of `u • v` on `Ω`. -/
theorem MemWkp.hasWeakFDeriv_smul [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    HasWeakFDeriv μ Ω (fun x => u x • v x)
      (fun x => u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x)) :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).smul (hv.hasWeakFDeriv_weakFDeriv le_rfl)
    (memLp_restrict_of_subset hu.memLp) (memLp_restrict_of_subset (hu.memLp_weakFDeriv le_rfl))
    (memLp_restrict_of_subset hv.memLp) (memLp_restrict_of_subset (hv.memLp_weakFDeriv le_rfl))

/-- **The weak differential of a product**: `D (u • v) = u • Dv + Du ⊗ v` a.e. on `Ω` for
`u ∈ W^{1,p}(Ω)`, `v ∈ W^{1,q}(Ω; F)`, `1/p + 1/q = 1`. -/
theorem MemWkp.weakFDeriv_smul [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    weakFDeriv μ Ω (fun x => u x • v x) =ᵐ[μ.restrict Ω]
      fun x => u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x) :=
  (hu.hasWeakFDeriv_smul hv).weakFDeriv_ae_eq

/-- **`W^{1,p} · W^{1,q} ⊆ W^{1,r}`**: for `u ∈ W^{1,p}(Ω)`, `v ∈ W^{1,q}(Ω; F)` with
`1/p + 1/q = 1`, the product `u • v` lies in `W^{1,r}(Ω; F)` as soon as `u • v` and
`u • Dv + Du ⊗ v` lie in `Lʳ(Ω)`. -/
theorem MemWkp.smul_of_memLp [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkp μ Ω q 1 v) (huv : MemLp (fun x => u x • v x) r (μ.restrict Ω))
    (hD : MemLp (fun x => u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x)) r
      (μ.restrict Ω)) :
    MemWkp μ Ω r 1 (fun x => u x • v x) :=
  memWkp_one_iff.2 ⟨huv, _, hu.hasWeakFDeriv_smul hv, hD⟩

/-- **`W^{1,p} · W^{1,q} ⊆ W^{1,1}`** for conjugate exponents `1/p + 1/q = 1`. -/
theorem MemWkp.smul [p.HolderConjugate q] (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω q 1 v) :
    MemWkp μ Ω 1 1 (fun x => u x • v x) :=
  hu.smul_of_memLp hv (hu.memLp.smul hv.memLp)
    (((hu.memLp.smul (hv.memLp_weakFDeriv le_rfl))).add
      (memLp_smulRight (hu.memLp_weakFDeriv le_rfl) hv.memLp))

/-- **`W^{1,p} · W^{1,q} ⊆ W^{1,r}`, Hölder form**: for `u ∈ W^{1,p}(Ω) ∩ Lᵃ(Ω)` and
`v ∈ W^{1,q}(Ω; F) ∩ Lᵇ(Ω)` with `1/p + 1/q = 1` and `1/a + 1/q = 1/r = 1/p + 1/b`, the product
`u • v` lies in `W^{1,r}(Ω; F)`. -/
theorem MemWkp.smul_of_holderTriple {a b : ℝ≥0∞} [p.HolderConjugate q] [a.HolderTriple q r]
    [p.HolderTriple b r] (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω q 1 v)
    (hua : MemLp u a (μ.restrict Ω)) (hvb : MemLp v b (μ.restrict Ω)) :
    MemWkp μ Ω r 1 (fun x => u x • v x) :=
  hu.smul_of_memLp hv (hua.smul hv.memLp)
    ((hua.smul (hv.memLp_weakFDeriv le_rfl)).add
      (memLp_smulRight (hu.memLp_weakFDeriv le_rfl) hvb))

/-- **Multipliers in `W^{1,∞}`**: for `u ∈ W^{1,∞}(Ω)` and `v ∈ W^{1,q}(Ω; F)`, `1 ≤ q ≤ ∞`,
the product `u • v` lies in `W^{1,q}(Ω; F)`, with weak differential `u • Dv + Du ⊗ v`. -/
theorem MemWkp.hasWeakFDeriv_smul_of_memWkp_top (hq : 1 ≤ q) (hu : MemWkp μ Ω ⊤ 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    HasWeakFDeriv μ Ω (fun x => u x • v x)
      (fun x => u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x)) :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).smul (p := ⊤) (q := 1)
    (hv.hasWeakFDeriv_weakFDeriv le_rfl) (memLp_restrict_of_subset hu.memLp)
    (memLp_restrict_of_subset (hu.memLp_weakFDeriv le_rfl)) (memLp_restrict_of_le hv.memLp hq)
    (memLp_restrict_of_le (hv.memLp_weakFDeriv le_rfl) hq)

/-- **Multipliers in `W^{1,∞}`**: `u ∈ W^{1,∞}(Ω)` and `v ∈ W^{1,q}(Ω; F)`, `1 ≤ q ≤ ∞`, give
`u • v ∈ W^{1,q}(Ω; F)`. -/
theorem MemWkp.smul_of_memWkp_top (hq : 1 ≤ q) (hu : MemWkp μ Ω ⊤ 1 u)
    (hv : MemWkp μ Ω q 1 v) : MemWkp μ Ω q 1 (fun x => u x • v x) :=
  memWkp_one_iff.2 ⟨hv.memLp.smul hu.memLp, _, hu.hasWeakFDeriv_smul_of_memWkp_top hq hv,
    ((hv.memLp_weakFDeriv le_rfl).smul hu.memLp).add
      (memLp_smulRight (p := ⊤) (hu.memLp_weakFDeriv le_rfl) hv.memLp)⟩

/-- **The weak differential of a product with a `W^{1,∞}` multiplier**:
`D (u • v) = u • Dv + Du ⊗ v` a.e. on `Ω` for `u ∈ W^{1,∞}(Ω)`, `v ∈ W^{1,q}(Ω; F)`,
`1 ≤ q ≤ ∞`. -/
theorem MemWkp.weakFDeriv_smul_of_memWkp_top (hq : 1 ≤ q) (hu : MemWkp μ Ω ⊤ 1 u)
    (hv : MemWkp μ Ω q 1 v) :
    weakFDeriv μ Ω (fun x => u x • v x) =ᵐ[μ.restrict Ω]
      fun x => u x • weakFDeriv μ Ω v x + (weakFDeriv μ Ω u x).smulRight (v x) :=
  (hu.hasWeakFDeriv_smul_of_memWkp_top hq hv).weakFDeriv_ae_eq

end MemWkp

end PDEResLib
