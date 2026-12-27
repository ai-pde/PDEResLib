import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# The product rule for weak derivatives and `C¹` multipliers

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
and `F` a real Banach space. `Sobolev/Basic/WeakDeriv.lean` proves the product rule
`∂_v (ψ • f) = ψ • ∂_v f + (∂_v ψ) • f` for a multiplier `ψ` smooth on `Ω`, where `φ ψ` is again a
test function. This file only asks `ψ ∈ C¹(Ω)`, and allows vector-valued multipliers through a
continuous bilinear map. It is the first-order step of the Leibniz rule
(`Sobolev/Calculus/Leibniz/Leibniz.lean`) for multipliers of finite smoothness.

## Main results

* `PDEResLib.HasWeakLineDeriv.smul_of_contDiffOn`, `PDEResLib.HasWeakFDeriv.smul_of_contDiffOn`:
  for `ψ ∈ C¹(Ω)` and a weak derivative `g` of `f` along `v`, `ψ • g + (∂_v ψ) • f` is a weak
  derivative of `ψ • f` along `v`; the same for weak differentials.
* `PDEResLib.HasWeakLineDeriv.bilin_of_contDiffOn`, `PDEResLib.HasWeakFDeriv.bilin_of_contDiffOn`:
  for a continuous bilinear map `Φ : G →L[ℝ] F →L[ℝ] H`, `G` finite-dimensional, and
  `c ∈ C¹(Ω; G)`, `∂_v Φ(c, f) = Φ(c, ∂_v f) + Φ(∂_v c, f)` weakly.

## Implementation notes

* For `ψ ∈ C¹(Ω)` the product `φ ψ` of a test function with `ψ` is not a test function, so the
  identity is proved for the mollifications `ρ_ε ⋆ f` (smooth near `tsupport φ`, with
  `∂_v (ρ_ε ⋆ f) = ρ_ε ⋆ ∂_v f`), where it is classical integration by parts, and passed to the
  limit `ε → 0` in `L¹(tsupport φ)`.
* The bilinear version is reduced to the scalar one by expanding `c` in a basis of `G`; the
  statement is basis-free.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f g : E → F} {v : E} {ψ : E → ℝ}

/-! ### Passing to the limit in `L¹` of a compact set -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [CompleteSpace F] in
/-- The pairings `∫ a • b • u n` converge if `u n → u₀` in `L¹(K)`, for `a` bounded and vanishing
off `K` and `b` bounded on `K` (a case of `tendsto_integral_smul_of_tendsto_lintegral`). -/
private theorem tendsto_integral_smul_smul {K : Set E} {a b : E → ℝ}
    (haK : ∀ x ∉ K, a x = 0) {A B : ℝ} (ha : ∀ x, ‖a x‖ ≤ A) (hb : ∀ x ∈ K, ‖b x‖ ≤ B)
    {u : ℕ → E → F} {u₀ : E → F} (hu : ∀ n, Integrable (fun x => a x • b x • u n x) μ)
    (hu₀ : AEStronglyMeasurable (fun x => a x • b x • u₀ x) μ)
    (h : Tendsto (fun n => eLpNorm (u n - u₀) 1 (μ.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x • b x • u n x ∂μ) atTop (𝓝 (∫ x, a x • b x • u₀ x ∂μ)) := by
  simp only [smul_smul] at hu hu₀ ⊢
  refine tendsto_integral_smul_of_tendsto_lintegral (K := K) (B := A * max B 0)
    (fun x hx => by rw [haK x hx, zero_mul]) (fun x => ?_) hu₀ (Eventually.of_forall hu) ?_
  · by_cases hx : x ∈ K
    · rw [norm_mul]
      exact mul_le_mul (ha x) ((hb x hx).trans (le_max_left _ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (ha x))
    · rw [haK x hx, zero_mul, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (ha x)) (le_max_right _ _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => lintegral_eNorm_le_eLpNorm_one (f := u n - u₀))

/-! ### The scalar product rule -/

variable [μ.IsAddHaarMeasure]

/-- The integration-by-parts identity of the product rule with a `C¹` multiplier, tested against
one test function. -/
private theorem integral_fderiv_smul_smul_eq (hψ : ContDiffOn ℝ 1 ψ Ω)
    (h : HasWeakLineDeriv μ Ω f v g) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, fderiv ℝ φ x v • ψ x • f x ∂μ =
      -(∫ x, φ x • ψ x • g x ∂μ + ∫ x, φ x • fderiv ℝ ψ x v • f x ∂μ) := by
  set K := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  have hKΩ : K ⊆ Ω := φ.tsupport_subset
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  set Ω' : Opens E := ⟨V, hVo⟩
  have hΩ' : Ω' ≤ Ω := subset_closure.trans hVΩ
  have h' := h.mono hΩ'
  have hfV : MemLp f 1 (μ.restrict V) := memLp_one_iff_integrable.2
    ((h.1.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure)
  have hgV : MemLp g 1 (μ.restrict V) := memLp_one_iff_integrable.2
    ((h.2.1.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure)
  -- the mollifiers, of radii small enough that `K ⊆ Ω'_ε`
  have hmoll : Tendsto (fun n : ℕ => (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually
    (hK.eventually_subset_shrinkOpens (Ω := Ω') hKV))
  set ρ : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    hmoll.comp (tendsto_add_atTop_nat N)
  set U : ℕ → Opens E := fun n => shrinkOpens Ω' (ρ n).rOut
  have hKU : ∀ n, K ⊆ U n := fun n => hN _ (Nat.le_add_left N n)
  have hUΩ : ∀ n, (U n : Set E) ⊆ Ω := fun n => (shrinkOpens_le (ρ n).rOut_pos.le).trans hΩ'
  set w : ℕ → E → F := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  set wg : ℕ → E → F := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hw : ∀ n, ContDiffOn ℝ ∞ (w n) (U n) := fun n => contDiffOn_normed_convolution _ h'.1
  have hwg : ∀ n, ContDiffOn ℝ ∞ (wg n) (U n) := fun n => contDiffOn_normed_convolution _ h'.2.1
  have hwd : ∀ n, ∀ x ∈ U n, fderiv ℝ (w n) x v = wg n x := fun n x hx => by
    rw [fderiv_normed_convolution_apply _ h'.1 hx]
    exact h'.convolution_fderiv_apply_eq (ρ n).contDiff_normed
      (support_normed_subset_closedBall _) hx
  have hconv_f : Tendsto (fun n => eLpNorm (w n - f) 1 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') hK hKV hρ le_rfl
      ENNReal.one_ne_top hfV
  have hconv_g : Tendsto (fun n => eLpNorm (wg n - g) 1 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') hK hKV hρ le_rfl
      ENNReal.one_ne_top hgV
  -- continuity of `ψ` and `∂_v ψ` on `Ω`
  have hψc : ContinuousOn ψ Ω := hψ.continuousOn
  have hdψ : ContinuousOn (fun x => fderiv ℝ ψ x v) Ω :=
    (hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  -- the test function on the smaller open sets
  set φn : (n : ℕ) → 𝓓(U n, ℝ) := fun n => ⟨φ, φ.contDiff, φ.hasCompactSupport, hKU n⟩
  have hφn : ∀ n, (φn n : E → ℝ) = φ := fun n => rfl
  -- the classical identity for the mollified functions
  have hclass : ∀ n, ∫ x, fderiv ℝ φ x v • ψ x • w n x ∂μ =
      -(∫ x, φ x • ψ x • wg n x ∂μ + ∫ x, φ x • fderiv ℝ ψ x v • w n x ∂μ) := by
    intro n
    have hψw : ContDiffOn ℝ 1 (fun x => ψ x • w n x) (U n) :=
      (hψ.mono (hUΩ n)).smul ((hw n).of_le (by simp))
    have hc := integral_fderiv_testFunction_smul_eq_neg (μ := μ) hψw (φn n) v
    rw [setIntegral_fderiv_testFunction_smul_eq_integral,
      setIntegral_testFunction_smul_eq_integral, hφn] at hc
    have hpt : ∀ x, φ x • fderiv ℝ (fun y => ψ y • w n y) x v =
        φ x • ψ x • wg n x + φ x • fderiv ℝ ψ x v • w n x := by
      intro x
      by_cases hx : x ∈ K
      · have hxU : (U n : Set E) ∈ 𝓝 x := (U n).isOpen.mem_nhds (hKU n hx)
        rw [fderiv_fun_smul ((hψ.differentiableOn one_ne_zero).differentiableAt
          (Ω.isOpen.mem_nhds (hKΩ hx))) (((hw n).differentiableOn (by simp)).differentiableAt hxU)]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, smul_add, hwd n x (hKU n hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hi1 : Integrable (fun x => φ x • ψ x • wg n x) μ :=
      integrable_testFunction_smul (φn n) (((hψc.mono (hUΩ n)).smul
        (hwg n).continuousOn).locallyIntegrableOn (U n).isOpen.measurableSet)
    have hi2 : Integrable (fun x => φ x • fderiv ℝ ψ x v • w n x) μ :=
      integrable_testFunction_smul (φn n) (((hdψ.mono (hUΩ n)).smul
        (hw n).continuousOn).locallyIntegrableOn (U n).isOpen.measurableSet)
    rw [hc, ← integral_add hi1 hi2]
    simp only [hpt]
  -- bounds
  obtain ⟨A₀, hA₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨A₁, hA₁⟩ := ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const).bounded_above_of_compact_support (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hψc.mono hKΩ)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hdψ.mono hKΩ)
  have hφK : ∀ x ∉ K, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hφ'K : ∀ x ∉ K, fderiv ℝ φ x v = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h)),
      zero_apply]
  -- the three limits
  have hlhs : Tendsto (fun n => ∫ x, fderiv ℝ φ x v • ψ x • w n x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x v • ψ x • f x ∂μ)) :=
    tendsto_integral_smul_smul hφ'K hA₁ hB₀ (fun n =>
      integrable_fderiv_testFunction_smul (φn n) v (f := fun x => ψ x • w n x)
        (((hψc.mono (hUΩ n)).smul (hw n).continuousOn).locallyIntegrableOn
          (U n).isOpen.measurableSet))
      (integrable_fderiv_testFunction_smul φ v (h.1.continuousOn_smul hs hψc)).1 hconv_f
  have hr1 : Tendsto (fun n => ∫ x, φ x • ψ x • wg n x ∂μ) atTop
      (𝓝 (∫ x, φ x • ψ x • g x ∂μ)) :=
    tendsto_integral_smul_smul hφK hA₀ hB₀ (fun n =>
      integrable_testFunction_smul (φn n) (((hψc.mono (hUΩ n)).smul
        (hwg n).continuousOn).locallyIntegrableOn (U n).isOpen.measurableSet))
      (integrable_testFunction_smul φ (h.2.1.continuousOn_smul hs hψc)).1 hconv_g
  have hr2 : Tendsto (fun n => ∫ x, φ x • fderiv ℝ ψ x v • w n x ∂μ) atTop
      (𝓝 (∫ x, φ x • fderiv ℝ ψ x v • f x ∂μ)) :=
    tendsto_integral_smul_smul hφK hA₀ hB₁ (fun n =>
      integrable_testFunction_smul (φn n) (((hdψ.mono (hUΩ n)).smul
        (hw n).continuousOn).locallyIntegrableOn (U n).isOpen.measurableSet))
      (integrable_testFunction_smul φ (h.1.continuousOn_smul hs hdψ)).1 hconv_f
  have hlhs' := hlhs
  simp only [hclass] at hlhs'
  exact tendsto_nhds_unique hlhs' (hr1.add hr2).neg

/-- **Product rule with a `C¹` multiplier**: if `g` is a weak derivative of `f` along `v` on `Ω`
and `ψ ∈ C¹(Ω)`, then `ψ • g + (∂_v ψ) • f` is a weak derivative of `ψ • f` along `v`. -/
theorem HasWeakLineDeriv.smul_of_contDiffOn (hψ : ContDiffOn ℝ 1 ψ Ω)
    (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x => ψ x • f x) v (fun x => ψ x • g x + fderiv ℝ ψ x v • f x) := by
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  have hψc : ContinuousOn ψ Ω := hψ.continuousOn
  have hdψ : ContinuousOn (fun x => fderiv ℝ ψ x v) Ω :=
    (hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  refine ⟨h.1.continuousOn_smul hs hψc,
    (h.2.1.continuousOn_smul hs hψc).add (h.1.continuousOn_smul hs hdψ), fun φ => ?_⟩
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  simp only [smul_add]
  rw [integral_add (integrable_testFunction_smul φ (h.2.1.continuousOn_smul hs hψc))
    (integrable_testFunction_smul φ (h.1.continuousOn_smul hs hdψ))]
  exact integral_fderiv_smul_smul_eq hψ h φ

/-- **Product rule with a `C¹` multiplier** for weak differentials:
`D (ψ • f) = ψ • Df + Dψ ⊗ f` weakly on `Ω` for `ψ ∈ C¹(Ω)`. -/
theorem HasWeakFDeriv.smul_of_contDiffOn {Df : E → E →L[ℝ] F} (hψ : ContDiffOn ℝ 1 ψ Ω)
    (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x => ψ x • f x)
      (fun x => ψ x • Df x + (fderiv ℝ ψ x).smulRight (f x)) := by
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  refine ⟨LocallyIntegrableOn.add (ε'' := E →L[ℝ] F) (h.1.continuousOn_smul hs hψ.continuousOn)
    (locallyIntegrableOn_bilin_of_continuousOn (ContinuousLinearMap.smulRightL ℝ E F) Ω.isOpen
      (hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl) h.locallyIntegrableOn),
    fun v => ?_⟩
  simpa using (h.2 v).smul_of_contDiffOn hψ

/-! ### Vector-valued multipliers -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- **Product rule for a bilinear map**: if `g` is a weak derivative of `f` along `v` on `Ω`,
`c ∈ C¹(Ω; G)` with `G` finite-dimensional and `Φ` is continuous bilinear, then
`Φ(c, g) + Φ(∂_v c, f)` is a weak derivative of `Φ(c, f)` along `v`. -/
theorem HasWeakLineDeriv.bilin_of_contDiffOn (Φ : G →L[ℝ] F →L[ℝ] H) {c : E → G}
    (hc : ContDiffOn ℝ 1 c Ω) (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x => Φ (c x) (f x)) v
      (fun x => Φ (c x) (g x) + Φ (fderiv ℝ c x v) (f x)) := by
  classical
  set b := Module.finBasis ℝ G
  set L : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) := b.equivFunL
  set ℓ : Fin (Module.finrank ℝ G) → G →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ G) => ℝ) i).comp
      (L : G →L[ℝ] (Fin (Module.finrank ℝ G) → ℝ))
  set a : Fin (Module.finrank ℝ G) → E → ℝ := fun i x => ℓ i (c x)
  have hℓ : ∀ i y, ℓ i y = L y i := fun i y => rfl
  have ha : ∀ i, ContDiffOn ℝ 1 (a i) Ω := fun i => (ℓ i).contDiff.comp_contDiffOn hc
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ G))),
      HasWeakLineDeriv μ Ω (fun x => a i x • Φ (b i) (f x)) v
        (fun x => a i x • Φ (b i) (g x) + fderiv ℝ (a i) x v • Φ (b i) (f x)) := fun i _ =>
    (h.continuousLinearMap_comp (Φ (b i))).smul_of_contDiffOn (ha i)
  have hsum := hasWeakLineDeriv_finset_sum Finset.univ hi
  have hrepr : ∀ y : G, ∑ i, L y i • b i = y := fun y => b.sum_equivFun y
  refine hsum.congr_ae (ae_of_all _ fun x => ?_)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => ?_)
  · simp only [a, hℓ]
    conv_rhs => rw [← hrepr (c x)]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]
  · have hcd : DifferentiableAt ℝ c x :=
      (hc.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hda : ∀ i, fderiv ℝ (a i) x v = L (fderiv ℝ c x v) i := fun i => by
      have : a i = ℓ i ∘ c := rfl
      rw [this, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hcd,
        ContinuousLinearMap.fderiv]
      rfl
    simp only [hda]
    simp only [Finset.sum_add_distrib, a, hℓ]
    conv_rhs => rw [← hrepr (c x), ← hrepr (fderiv ℝ c x v)]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]

/-- **Product rule for a bilinear map** for weak differentials:
`D Φ(c, f) = Φ(c, Df) + Φ(Dc, f)` weakly on `Ω`, for `c ∈ C¹(Ω; G)` with `G` finite-dimensional. -/
theorem HasWeakFDeriv.bilin_of_contDiffOn (Φ : G →L[ℝ] F →L[ℝ] H) {c : E → G}
    {Df : E → E →L[ℝ] F} (hc : ContDiffOn ℝ 1 c Ω) (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x => Φ (c x) (f x))
      (fun x => (Φ (c x)).comp (Df x) + (Φ.flip (f x)).comp (fderiv ℝ c x)) := by
  refine ⟨LocallyIntegrableOn.add (ε'' := E →L[ℝ] H)
    (locallyIntegrableOn_bilin_of_continuousOn ((ContinuousLinearMap.compL ℝ E F H).comp Φ)
      Ω.isOpen hc.continuousOn h.locallyIntegrableOn_deriv)
    (locallyIntegrableOn_bilin_of_continuousOn
      ((ContinuousLinearMap.compL ℝ E G H).comp Φ.flip).flip Ω.isOpen
      (hc.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl) h.locallyIntegrableOn), fun v => ?_⟩
  simpa using (h.2 v).bilin_of_contDiffOn Φ hc

end PDEResLib
