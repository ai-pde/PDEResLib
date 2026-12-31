import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Interior
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Dilation.Convex
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# Approximation up to the boundary on star-shaped domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. Let `Ω ⊆ E` be a bounded open set which is strictly star-shaped with
respect to a point `c`: `c + t • (x - c) ∈ Ω` for `x ∈ closure Ω` and `0 < t < 1` (for instance a
bounded convex open set, such as a ball). Then every `f ∈ W^{k,p}(Ω; F)` is the limit in
`W^{k,p}(Ω)` of restrictions to `Ω` of test functions on `E`, so `C^∞(Ω̄)` is dense in
`W^{k,p}(Ω)`. No regularity of `∂Ω` is used: the proof contracts `f` towards `c` and then
approximates in the interior.

## Main results

* `HasWeakFTaylorSeriesUpTo.comp_homeomorph_of_map_eq`: the weak differentials of `f ∘ T` for an
  affine homeomorphism `T` with linear part `A`: `D^j (f ∘ T) x = (D^j f (T x)) ∘ A`.
* `PDEResLib.tendsto_eLpNorm_comp_homothety_sub`: **continuity of dilations in `Lᵖ`** on a bounded
  open set star-shaped with respect to `c`: `G (c + t • (· - c)) → G` in `Lᵖ(Ω)` as `t → 1⁻`.
* `MemWkp.exists_testFunction_eLpNorm_sub_le_of_starShaped`,
  `MemWkp.exists_testFunction_tendsto_of_starShaped`: **approximation up to the boundary**:
  for `f ∈ W^{k,p}(Ω)` there are test functions `φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f` in `Lᵖ(Ω)`
  for all `j ≤ k`.
* `MemWkp.exists_testFunction_tendsto_of_convex`: the same for bounded convex open sets.
* `WkpSpace.dense_setOf_testFunction_of_starShaped`: bundled form, the restrictions of test
  functions on `E` are dense in `W^{k,p}(Ω; F)`.

## Implementation notes

* For `t < 1` near `1`, `f_t = f (c + t • (· - c))` lies in `W^{k,p}` of the open set
  `c + t⁻¹ (Ω - c) ⊇ closure Ω`, with `D^j f_t = t^j (D^j f) (c + t • (· - c))`. Interior
  approximation (`MemWkp.exists_testFunction_tendsto_of_subset`, with `K = closure Ω`) gives test
  functions close to `f_t` in `W^{k,p}(Ω)`, and `f_t → f` in `W^{k,p}(Ω)` by the continuity of
  dilations in `Lᵖ`.
* The continuity of dilations is reduced to smooth functions by mollification, for which the
  dilation estimate `eLpNorm_sub_comp_homothety_le_of_contDiffOn`
  (`Sobolev/Calculus/Approximation/Dilation/Convex.lean`) applies.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function Module
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-! ### Families of weak differentials under affine maps -/

section Affine

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {μ' : Measure E'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Weak differentials under an affine change of variables**: let `T` be a homeomorphism with
constant derivative `A` and smooth inverse, pushing `μ` forward to `c • μ'`. If `D` is a family of
weak differentials of `f` up to order `k` on `Ω'`, then `x ↦ (D j (T x)).compContinuousLinearMap
(fun _ ↦ A)` is a family of weak differentials of `f ∘ T` on `T⁻¹(Ω')`. -/
theorem HasWeakFTaylorSeriesUpTo.comp_homeomorph_of_map_eq (T : E ≃ₜ E') {c : ℝ≥0}
    (hμ : μ.map T = c • μ') {A : E →L[ℝ] E'} (hA : ∀ x, HasFDerivAt T A x)
    (hT : ContDiff ℝ ∞ T.symm) {Ω' : Opens E'} {k : ℕ} {f : E' → F}
    {D : (j : ℕ) → E' → E' [×j]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ' Ω' k f D) :
    HasWeakFTaylorSeriesUpTo μ (Opens.comap ⟨T, T.continuous⟩ Ω') k (f ∘ T)
      (fun j x ↦ (D j (T x)).compContinuousLinearMap fun _ ↦ A) := by
  obtain ⟨h0, hd⟩ := h
  refine ⟨fun x ↦ ?_, fun j hj ↦ ?_⟩
  · ext m
    simp [h0]
  · have := ((hd j hj).comp_homeomorph_of_map_eq T hμ hA hT).continuousLinearMap_comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ A)
    convert this using 1
    · ext x m
      rfl
    · ext x v m
      simp only [continuousMultilinearCurryLeftEquiv_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      congr 1
      ext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

end Affine

/-! ### Homotheties -/

section Homothety

/-- The homothety `x ↦ c + t • (x - c)`, `t ≠ 0`, as a homeomorphism. -/
private def homothetyHomeomorph (c : E) {t : ℝ} (ht : t ≠ 0) : E ≃ₜ E :=
  ((Homeomorph.addRight (-c)).trans (Homeomorph.smulOfNeZero t ht)).trans
    (Homeomorph.addRight c)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `t ≠ 0`, then `homothetyHomeomorph c ht x` equals `c + t • (x - c)`. -/
private theorem homothetyHomeomorph_apply (c : E) {t : ℝ} (ht : t ≠ 0) (x : E) :
    homothetyHomeomorph c ht x = c + t • (x - c) := by
  simp [homothetyHomeomorph, sub_eq_add_neg, add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `t ≠ 0`, then `(homothetyHomeomorph c ht).symm y` equals `c + t⁻¹ • (y - c)`. -/
private theorem homothetyHomeomorph_symm_apply (c : E) {t : ℝ} (ht : t ≠ 0) (y : E) :
    (homothetyHomeomorph c ht).symm y = c + t⁻¹ • (y - c) := by
  rw [Homeomorph.symm_apply_eq, homothetyHomeomorph_apply]
  simp [smul_smul, ht]

/-- If `t ≠ 0`, then `μ.map (homothetyHomeomorph c ht)` equals `(Real.toNNReal |t ^ finrank ℝ
E|⁻¹) • μ`. -/
private theorem map_homothetyHomeomorph [μ.IsAddHaarMeasure] (c : E) {t : ℝ} (ht : t ≠ 0) :
    μ.map (homothetyHomeomorph c ht) = (Real.toNNReal |t ^ finrank ℝ E|⁻¹) • μ := by
  ext S hS
  rw [Measure.map_apply (homothetyHomeomorph c ht).measurable hS, smul_apply,
    show ⇑(homothetyHomeomorph c ht) = fun x ↦ c + t • (x - c) from
      funext (homothetyHomeomorph_apply c ht), measure_preimage_homothety c ht hS]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `t ≠ 0`, then the Fréchet derivative of `homothetyHomeomorph c ht` at `x` is `t •
ContinuousLinearMap.id ℝ E`. -/
private theorem hasFDerivAt_homothetyHomeomorph (c : E) {t : ℝ} (ht : t ≠ 0) (x : E) :
    HasFDerivAt (homothetyHomeomorph c ht) (t • ContinuousLinearMap.id ℝ E) x := by
  rw [show ⇑(homothetyHomeomorph c ht) = fun x ↦ c + t • (x - c) from
    funext (homothetyHomeomorph_apply c ht)]
  exact (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `t ≠ 0`, then `(homothetyHomeomorph c ht).symm` is smooth. -/
private theorem contDiff_homothetyHomeomorph_symm (c : E) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (homothetyHomeomorph c ht).symm := by
  rw [show ⇑(homothetyHomeomorph c ht).symm = fun y ↦ c + t⁻¹ • (y - c) from
    funext (homothetyHomeomorph_symm_apply c ht)]
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `B.compContinuousLinearMap fun _ ↦ t • ContinuousLinearMap.id ℝ E` equals `t ^ j • B`. -/
private theorem compContinuousLinearMap_smul_id {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {j : ℕ} (B : E [×j]→L[ℝ] F) (t : ℝ) :
    (B.compContinuousLinearMap fun _ ↦ t • ContinuousLinearMap.id ℝ E) = t ^ j • B := by
  ext m
  simp [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const]

end Homothety

/-! ### Continuity of dilations in `Lᵖ` -/

section Continuity

variable [μ.IsAddHaarMeasure] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H] {p : ℝ≥0∞}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- **Continuity of dilations in `Lᵖ`**: let `Ω` be a bounded open set, star-shaped with respect
to `c` (`c + t • (x - c) ∈ Ω` for `x ∈ Ω`, `0 < t ≤ 1`). For `G ∈ Lᵖ(Ω)`, `1 ≤ p < ∞`,
`G (c + t • (· - c)) → G` in `Lᵖ(Ω)` as `t → 1⁻`. -/
theorem tendsto_eLpNorm_comp_homothety_sub {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (c : E) (hstar : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) 1, c + t • (x - c) ∈ Ω)
    {G : E → H} (hG : MemLp G p (μ.restrict Ω)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ G (c + t • (x - c)) - G x) p (μ.restrict Ω))
      (𝓝[<] 1) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨R, hR⟩ := hb.subset_closedBall c
  have hR' : ∀ x ∈ Ω, ‖x - c‖ ≤ R := fun x hx ↦ by
    simpa [dist_eq_norm] using hR hx
  set d := finrank ℝ E
  set M : ℝ≥0∞ := ENNReal.ofReal (2 ^ d) ^ (1 / p.toReal)
  have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  -- the factor of the change of variables for `1 / 2 ≤ a ≤ 1`
  have hfac : ∀ a : ℝ, 1 / 2 ≤ a → ENNReal.ofReal (a ^ d)⁻¹ ^ (1 / p.toReal) ≤ M := by
    intro a ha
    have hpos : 0 < a := by linarith
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [inv_le_comm₀ hpos two_pos]
    linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ ↦ le_top
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  set η := ε / 3 / (M + 1)
  have hη : 0 < η := ENNReal.div_pos hε3.ne' (by simp [hMt])
  have hηM : (M + 1) * η ≤ ε / 3 := by
    rw [mul_comm]
    exact ENNReal.div_mul_cancel (by simp) (by simp [hMt]) |>.le
  -- a smooth approximation of the extension of `G` by zero
  set G' := Ω.indicator G
  have hG' : MemLp G' p μ := (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 hG
  have hmoll : Tendsto (fun n : ℕ ↦ (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_normed_convolution_sub (μ := μ)
    hmoll hp hp' hG') η hη).exists
  set b := bumpOfRadius E (1 / ((n : ℝ) + 1))
  set ψ := b.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G'
  have hψ : ContDiff ℝ ∞ ψ :=
    (b.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _ b.contDiff_normed
      (hG'.locallyIntegrable hp)
  have hKc : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hDψ : eLpNorm (fderiv ℝ ψ) p (μ.restrict Ω) ≠ ⊤ :=
    ((memLp_restrict_of_continuousOn hKc (hψ.continuous_fderiv (by simp)).continuousOn)
      |>.mono_measure (Measure.restrict_mono subset_closure le_rfl)).eLpNorm_ne_top
  -- the dilation estimate for `ψ` tends to `0`
  have hmid : Tendsto (fun a : ℝ ↦ ENNReal.ofReal (R * (1 - a)) * M *
      eLpNorm (fderiv ℝ ψ) p (μ.restrict Ω)) (𝓝[<] 1) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ ↦ ENNReal.ofReal (R * (1 - a))) (𝓝[<] 1) (𝓝 0) := by
      have h : Tendsto (fun a : ℝ ↦ R * (1 - a)) (𝓝[<] 1) (𝓝 (R * (1 - 1))) :=
        ((Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
      simpa using ENNReal.tendsto_ofReal h
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const h0 (Or.inr hMt))
      (Or.inr hDψ)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hmid (ε / 3) hε3,
    Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with a ha hai
  have ha0 : 0 < a := by linarith [hai.1]
  have hTΩ : ∀ x ∈ Ω, c + a • (x - c) ∈ Ω := fun x hx ↦ hstar x hx a ⟨ha0, hai.2.le⟩
  have hM : ENNReal.ofReal |a ^ d|⁻¹ ^ (1 / p.toReal) ≤ M := by
    rw [abs_of_pos (pow_pos ha0 d)]
    exact hfac a hai.1.le
  -- the three terms
  have hT : Continuous fun x : E ↦ c + a • (x - c) :=
    continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
  have hm1 : AEStronglyMeasurable (fun x ↦ (G' - ψ) (c + a • (x - c))) (μ.restrict Ω) :=
    AEStronglyMeasurable.comp_homothety hΩm
      ((hG'.aestronglyMeasurable.sub hψ.continuous.aestronglyMeasurable).restrict) c ha0.ne' hTΩ
  have hm2 : AEStronglyMeasurable (fun x ↦ ψ (c + a • (x - c)) - ψ x) (μ.restrict Ω) :=
    ((hψ.continuous.comp hT).sub hψ.continuous).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun x ↦ ψ x - G' x) (μ.restrict Ω) :=
    (hψ.continuous.aestronglyMeasurable.sub hG'.aestronglyMeasurable).restrict
  have heq : (fun x ↦ G (c + a • (x - c)) - G x) =ᵐ[μ.restrict Ω]
      (fun x ↦ (G' - ψ) (c + a • (x - c))) + (fun x ↦ ψ (c + a • (x - c)) - ψ x) +
        fun x ↦ ψ x - G' x := by
    refine ae_restrict_of_forall_mem hΩm fun x hx ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, G', indicator_of_mem hx, indicator_of_mem (hTΩ x hx)]
    abel
  have h1 : eLpNorm (fun x ↦ (G' - ψ) (c + a • (x - c))) p (μ.restrict Ω) ≤ M * η := by
    refine (eLpNorm_comp_homothety_le c ha0.ne' hp0 hp' hΩm hΩm hTΩ (g := G' - ψ)
      (hG'.aestronglyMeasurable.sub hψ.continuous.aestronglyMeasurable).restrict).trans ?_
    refine mul_le_mul' hM (((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_))
    rw [eLpNorm_sub_comm]
    exact hn
  have h2 : eLpNorm (fun x ↦ ψ (c + a • (x - c)) - ψ x) p (μ.restrict Ω) ≤ ε / 3 := by
    have := eLpNorm_sub_comp_homothety_le_of_contDiffOn (μ := μ) hΩ c ha0 hai.2.le
      (fun x hx t ht ↦ hstar x hx t ⟨ha0.trans_le ht.1, ht.2⟩) hR'
      (hψ.contDiffOn.of_le (by exact_mod_cast le_top)) hp hp'
    refine le_trans (le_of_eq ?_) (this.trans ((mul_le_mul' (mul_le_mul' le_rfl
      (hfac a hai.1.le)) le_rfl).trans ha))
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp
  have h3 : eLpNorm (fun x ↦ ψ x - G' x) p (μ.restrict Ω) ≤ η :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn
  calc eLpNorm (fun x ↦ G (c + a • (x - c)) - G x) p (μ.restrict Ω)
      = eLpNorm ((fun x ↦ (G' - ψ) (c + a • (x - c))) +
          (fun x ↦ ψ (c + a • (x - c)) - ψ x) + fun x ↦ ψ x - G' x) p (μ.restrict Ω) :=
        eLpNorm_congr_ae heq
    _ ≤ M * η + ε / 3 + η :=
        (eLpNorm_add_le hp).trans (add_le_add
          ((eLpNorm_add_le hp).trans (add_le_add h1 h2)) h3)
    _ = (M + 1) * η + ε / 3 := by ring
    _ ≤ ε / 3 + ε / 3 := add_le_add hηM le_rfl
    _ ≤ ε := by
        calc ε / 3 + ε / 3 ≤ ε / 3 + ε / 3 + ε / 3 := le_self_add
          _ = ε := ENNReal.add_thirds ε

end Continuity

/-! ### Approximation up to the boundary -/

section Approximation

variable [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}

/-- The dilations `t^j D(c + t(x - c))` converge to `D` in `L^p` as `t ↑ 1` on a bounded star-shaped
set. -/
private theorem tendsto_eLpNorm_smul_comp_homothety_sub {S : Set E} {D : E → F}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (c : E)
    (hstar' : ∀ x ∈ S, ∀ t ∈ Ioc (0 : ℝ) 1, c + t • (x - c) ∈ S)
    (hD : MemLp D p (μ.restrict S)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (j : ℕ) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ t ^ j • D (c + t • (x - c)) - D x) p (μ.restrict S))
      (𝓝[<] 1) (𝓝 0) := by
  have h1 := tendsto_eLpNorm_comp_homothety_sub hS hb c hstar' hD hp hp'
  have hpow : Tendsto (fun t : ℝ ↦ ENNReal.ofReal |t ^ j - 1|) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ |t ^ j - 1|) (𝓝[<] 1) (𝓝 |(1 : ℝ) ^ j - 1|) :=
      ((Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.tendsto_ofReal h
  have h2 := ENNReal.Tendsto.mul hpow (Or.inr (by rw [zero_add]; exact hD.eLpNorm_ne_top))
    (h1.add_const
    (eLpNorm D p (μ.restrict S))) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h2.add h1) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hTΩ : ∀ x ∈ S, c + t • (x - c) ∈ S := fun x hx ↦
    hstar' x hx t ⟨ht.1, ht.2.le⟩
  have hDT : AEStronglyMeasurable (fun x ↦ D (c + t • (x - c))) (μ.restrict S) :=
    AEStronglyMeasurable.comp_homothety hS.measurableSet hD.aestronglyMeasurable c ht.1.ne' hTΩ
  have hsplit : (fun x ↦ t ^ j • D (c + t • (x - c)) - D x) =
      (fun x ↦ (t ^ j - 1) • D (c + t • (x - c))) + fun x ↦ D (c + t • (x - c)) - D x := by
    funext x
    simp only [Pi.add_apply, sub_smul, one_smul]
    abel
  have hm1 : AEStronglyMeasurable (fun x ↦ (t ^ j - 1) • D (c + t • (x - c)))
      (μ.restrict S) := hDT.const_smul (t ^ j - 1)
  rw [hsplit]
  have hsum := eLpNorm_add_le
    (f := fun x ↦ (t ^ j - 1) • D (c + t • (x - c)))
    (g := fun x ↦ D (c + t • (x - c)) - D x) (μ := μ.restrict S) hp
  refine hsum.trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm1 (Eventually.of_forall fun x ↦ ?_) p).trans
    (mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_sub_add hp))
  rw [norm_smul, Real.norm_eq_abs]

/-- **Approximation up to the boundary on star-shaped domains**, quantitative form: let `Ω` be
a bounded open set, strictly star-shaped with respect to `c` (`c + t • (x - c) ∈ Ω` for
`x ∈ closure Ω`, `0 < t < 1`). For `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, and `ε ≠ 0` there is a test
function `φ ∈ 𝓓(E, F)` with `‖D^j φ - D^j f‖_{Lᵖ(Ω)} ≤ ε` for all `j ≤ k`. -/
theorem MemWkp.exists_testFunction_eLpNorm_sub_le_of_starShaped (hf : MemWkp μ Ω p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hb : Bornology.IsBounded (Ω : Set E)) (c : E)
    (hstar : ∀ x ∈ closure (Ω : Set E), ∀ t ∈ Ioo (0 : ℝ) 1, c + t • (x - c) ∈ Ω)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε
  have hstar' : ∀ x ∈ (Ω : Set E), ∀ t ∈ Ioc (0 : ℝ) 1, c + t • (x - c) ∈ Ω := by
    intro x hx t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using hx
    · exact hstar x (subset_closure hx) t ⟨ht.1, ht1⟩
  have hKc : IsCompact (closure (Ω : Set E)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hconv (j : ℕ) (hj : j ≤ k) :=
    tendsto_eLpNorm_smul_comp_homothety_sub (μ := μ) Ω.isOpen hb c hstar'
      (hf.memLp_weakIteratedFDeriv hj) hp hp' j
  -- choose the dilation ratio
  obtain ⟨t, ht, htj⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
    ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
      ENNReal.tendsto_nhds_zero.1 (hconv j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
        (ε / 2) hε2)).exists
  have ht0 : t ≠ 0 := ht.1.ne'
  set T := homothetyHomeomorph c ht0
  have hTx : ∀ x, T x = c + t • (x - c) := homothetyHomeomorph_apply c ht0
  set Ωt := Opens.comap ⟨T, T.continuous⟩ Ω
  have hcl : closure (Ω : Set E) ⊆ Ωt := fun x hx ↦ by
    change T x ∈ (Ω : Set E)
    rw [hTx]
    exact hstar x hx t ht
  have hΩΩt : Ω ≤ Ωt := fun x hx ↦ hcl (subset_closure hx)
  have hμT := map_homothetyHomeomorph (μ := μ) c ht0
  have hfam := hf.hasWeakFTaylorSeriesUpTo.comp_homeomorph_of_map_eq T hμT
    (hasFDerivAt_homothetyHomeomorph c ht0) (contDiff_homothetyHomeomorph_symm c ht0)
  have hft : MemWkp μ Ωt p k (f ∘ T) := hf.comp_homeomorph_of_map_eq T hμT
    (hasFDerivAt_homothetyHomeomorph c ht0) (contDiff_homothetyHomeomorph_symm c ht0)
  -- interior approximation of the dilation
  obtain ⟨φ, hφ⟩ := hft.exists_testFunction_tendsto_of_subset hp hp' hKc subset_closure hcl
  obtain ⟨n, hn⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hφ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      (ε / 2) hε2).exists
  refine ⟨φ n, fun j hj ↦ ?_⟩
  have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  have hW : weakIteratedFDeriv μ Ω j (f ∘ T) =ᵐ[μ.restrict Ω]
      fun x ↦ t ^ j • weakIteratedFDeriv μ Ω j f (c + t • (x - c)) := by
    filter_upwards [(hfam.mono_set hΩΩt).weakIteratedFDeriv_ae_eq hj] with x hx
    rw [hx, compContinuousLinearMap_smul_id, hTx]
  let A (x : E) := iteratedFDeriv ℝ j (φ n) x
  let D (x : E) := weakIteratedFDeriv μ Ω j f x
  let Dt (x : E) := weakIteratedFDeriv μ Ω j (f ∘ T) x
  have hae : Dt - D =ᵐ[μ.restrict Ω] fun x ↦ t ^ j • D (c + t • (x - c)) - D x :=
    hW.mono fun x hx ↦ congrArg (fun u ↦ u - D x) hx
  change eLpNorm (A - D) p (μ.restrict Ω) ≤ ε
  calc eLpNorm (A - D) p (μ.restrict Ω)
      = eLpNorm ((A - Dt) + (Dt - D)) p (μ.restrict Ω) := by rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (A - Dt) p (μ.restrict Ω) + eLpNorm (Dt - D) p (μ.restrict Ω) :=
        eLpNorm_add_le (f := A - Dt) (g := Dt - D) (μ := μ.restrict Ω) hp
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (hn j hj') ((eLpNorm_congr_ae hae).trans_le (htj j hj'))
    _ = ε := ENNReal.add_halves ε

/-- **Approximation up to the boundary on star-shaped domains**: let `Ω` be a bounded open set,
strictly star-shaped with respect to `c` (`c + t • (x - c) ∈ Ω` for `x ∈ closure Ω`,
`0 < t < 1`). For `f ∈ W^{k,p}(Ω; F)` and `1 ≤ p < ∞` there are test functions `φ n ∈ 𝓓(E, F)`
whose derivatives of every order `j ≤ k` converge in `Lᵖ(Ω)` to the weak derivatives of `f`:
`C^∞(Ω̄)` is dense in `W^{k,p}(Ω)`. -/
theorem MemWkp.exists_testFunction_tendsto_of_starShaped (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hb : Bornology.IsBounded (Ω : Set E)) (c : E)
    (hstar : ∀ x ∈ closure (Ω : Set E), ∀ t ∈ Ioo (0 : ℝ) 1, c + t • (x - c) ∈ Ω) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  choose φ hφ using fun n : ℕ ↦ hf.exists_testFunction_eLpNorm_sub_le_of_starShaped hp hp' hb c
    hstar (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ))).ne'
  refine ⟨φ, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) fun n ↦ hφ n j hj⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Approximation up to the boundary on convex domains**: for a bounded convex open set `Ω`,
`f ∈ W^{k,p}(Ω; F)` and `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E, F)` with
`D^j φ n → D^j f` in `Lᵖ(Ω)` for all `j ≤ k`. -/
theorem MemWkp.exists_testFunction_tendsto_of_convex (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hb : Bornology.IsBounded (Ω : Set E)) (hΩc : Convex ℝ (Ω : Set E)) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩ | ⟨c, hc⟩
  · refine ⟨fun _ ↦ 0, fun j _ ↦ ?_⟩
    simp [hΩ]
  refine hf.exists_testFunction_tendsto_of_starShaped hp hp' hb c fun x hx t ht ↦ ?_
  have hc' : c ∈ interior (Ω : Set E) := by rwa [Ω.isOpen.interior_eq]
  have := hΩc.add_smul_sub_mem_interior' hx hc' (t := 1 - t) ⟨by linarith [ht.2], by
    linarith [ht.1]⟩
  rw [Ω.isOpen.interior_eq] at this
  have e : c + t • (x - c) = x + (1 - t) • (c - x) := by module
  rw [e]
  exact this

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [Fact (1 ≤ p)]

/-- **Approximation up to the boundary**, bundled form: for a bounded open set `Ω`, strictly
star-shaped with respect to `c`, and `1 ≤ p < ∞`, the elements of `W^{k,p}(Ω; F)` that are
restrictions of test functions on `E` are dense in `W^{k,p}(Ω; F)`. -/
theorem WkpSpace.dense_setOf_testFunction_of_starShaped (hp : p ≠ ⊤)
    (hb : Bornology.IsBounded (Ω : Set E)) (c : E)
    (hstar : ∀ x ∈ closure (Ω : Set E), ∀ t ∈ Ioo (0 : ℝ) 1, c + t • (x - c) ∈ Ω) :
    Dense {u : WkpSpace μ Ω p k F | ∃ φ : 𝓓((⊤ : Opens E), F),
      (u : E → F) =ᵐ[μ.restrict Ω] φ} := by
  intro u
  obtain ⟨φ, hlim⟩ := u.memWkp.exists_testFunction_tendsto_of_starShaped Fact.out hp hb c hstar
  have hφ : ∀ n, MemWkp μ Ω p k (φ n) := fun n ↦
    memWkp_of_contDiffOn ((φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
      fun j _ ↦ (memLp_iteratedFDeriv_testFunction (μ := μ) (φ n) j).restrict _
  refine mem_closure_of_tendsto (f := fun n ↦ WkpSpace.ofMemWkp (hφ n)) (b := atTop) ?_
    (Eventually.of_forall fun n ↦ ⟨φ n, coeFn_ofMemWkp _⟩)
  rw [WkpSpace.tendsto_iff_eLpNorm]
  intro j hj
  refine (hlim j hj).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_ofMemWkp (hφ n)),
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω)
      ((φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top) : ContDiffOn ℝ k (φ n) Ω) hj]
    with x h1 h2
  rw [h1, h2]

end Bundled

end Approximation

end PDEResLib
