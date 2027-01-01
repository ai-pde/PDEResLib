import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Interior
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Dilation.Continuity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing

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

* `PDEResLib.tendsto_eLpNorm_comp_homothety_sub`: **continuity of dilations in `Lᵖ`** on an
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
* The continuity of dilations on a star-shaped set is the one on the whole space
  (`PDEResLib.tendsto_eLpNorm_comp_smul_sub`) for the extension by zero.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function Module
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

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

variable [μ.IsAddHaarMeasure] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {p : ℝ≥0∞}

/-- **Continuity of dilations in `Lᵖ`**: let `Ω` be an open set, star-shaped with respect to `c`
(`c + t • (x - c) ∈ Ω` for `x ∈ Ω`, `0 < t ≤ 1`). For `G ∈ Lᵖ(Ω)`, `1 ≤ p < ∞`,
`G (c + t • (· - c)) → G` in `Lᵖ(Ω)` as `t → 1⁻`. -/
theorem tendsto_eLpNorm_comp_homothety_sub {Ω : Set E} (hΩ : IsOpen Ω) (c : E)
    (hstar : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) 1, c + t • (x - c) ∈ Ω)
    {G : E → H} (hG : MemLp G p (μ.restrict Ω)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ G (c + t • (x - c)) - G x) p (μ.restrict Ω))
      (𝓝[<] 1) (𝓝 0) := by
  -- extend by zero and translate the centre to the origin
  have hT := measurePreserving_add_right μ c
  have hG' : MemLp (fun y ↦ Ω.indicator G (y + c)) p μ :=
    ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).2 hG).comp_measurePreserving
      hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_eLpNorm_comp_smul_sub hp hp' hG').mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hm : AEStronglyMeasurable
      (fun x ↦ Ω.indicator G (c + t • (x - c)) - Ω.indicator G x) μ := by
    have h := (hG'.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ ht.1.ne')).sub hG'.aestronglyMeasurable
    refine (h.comp_measurePreserving (measurePreserving_sub_right μ c)).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp [add_comm]
  calc eLpNorm (fun x ↦ G (c + t • (x - c)) - G x) p (μ.restrict Ω)
      = eLpNorm (fun x ↦ Ω.indicator G (c + t • (x - c)) - Ω.indicator G x) p (μ.restrict Ω) :=
        eLpNorm_congr_ae (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ↦ by
          simp only [indicator_of_mem hx, indicator_of_mem (hstar x hx t ⟨ht.1, ht.2.le⟩)])
    _ ≤ eLpNorm (fun x ↦ Ω.indicator G (c + t • (x - c)) - Ω.indicator G x) p μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (fun y ↦ Ω.indicator G (t • y + c) - Ω.indicator G (y + c)) p μ := by
        rw [← eLpNorm_comp_measurePreserving hm hT]
        simp [Function.comp_def, add_comm]

end Continuity

/-! ### Approximation up to the boundary -/

section Approximation

variable [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}

omit [CompleteSpace F] in
/-- The dilations `t^j D(c + t(x - c))` converge to `D` in `L^p` as `t ↑ 1` on a star-shaped
open set. -/
private theorem tendsto_eLpNorm_smul_comp_homothety_sub {S : Set E} {D : E → F}
    (hS : IsOpen S) (c : E)
    (hstar' : ∀ x ∈ S, ∀ t ∈ Ioc (0 : ℝ) 1, c + t • (x - c) ∈ S)
    (hD : MemLp D p (μ.restrict S)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (j : ℕ) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ t ^ j • D (c + t • (x - c)) - D x) p (μ.restrict S))
      (𝓝[<] 1) (𝓝 0) := by
  have h1 := tendsto_eLpNorm_comp_homothety_sub hS c hstar' hD hp hp'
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
    tendsto_eLpNorm_smul_comp_homothety_sub (μ := μ) Ω.isOpen c hstar'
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
  have hφ : ∀ n, ContDiffOn ℝ k (φ n) Ω := fun n ↦
    (φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top)
  exact mem_closure_of_tendsto_iteratedFDeriv hφ (fun n ↦ memWkp_of_contDiffOn (hφ n) fun j _ ↦
    (memLp_iteratedFDeriv_testFunction (μ := μ) (φ n) j).restrict _)
    (fun n ↦ ⟨φ n, coeFn_ofMemWkp _⟩) hlim

end Bundled

end Approximation

end PDEResLib
