import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Interior
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Dilation.Continuity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates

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
  have hpow : Tendsto (fun t : ℝ ↦ t ^ j) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow j).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have h1 := ENNReal.Tendsto.mul hpow.eNorm (Or.inr ENNReal.zero_ne_top)
    (tendsto_eLpNorm_comp_homothety_sub hS c hstar' hD hp hp') (Or.inr eNorm_ne_top)
  have h2 := ENNReal.Tendsto.mul_const (hpow.sub_const 1).eNorm
    (Or.inr (hD.eLpNorm_ne_top (μ := μ.restrict S)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [sub_self, eNorm_zero, zero_mul, mul_zero, add_zero] using h1.add h2)
    (fun _ ↦ zero_le) fun t ↦ ?_
  rw [← eLpNorm_const_smul, ← eLpNorm_const_smul]
  refine (eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_le (eLpNorm_add_le hp)
  change _ = t ^ j • (D (c + t • (x - c)) - D x) + (t ^ j - 1) • D x
  module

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
  have hε2 := ENNReal.half_pos hε
  have hstar' : ∀ x ∈ (Ω : Set E), ∀ t ∈ Ioc (0 : ℝ) 1, c + t • (x - c) ∈ Ω := by
    intro x hx t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using hx
    · exact hstar x (subset_closure hx) t ⟨ht.1, ht1⟩
  -- choose the dilation ratio
  obtain ⟨t, ht, htj⟩ := ((show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsLT one_pos).and ((eventually_all_finite (finite_Iic k)).2 fun j hj ↦
      ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_smul_comp_homothety_sub (μ := μ) Ω.isOpen c
        hstar' (hf.memLp_weakIteratedFDeriv hj) hp hp' j) _ hε2)).exists
  have ht0 : t ≠ 0 := ht.1.ne'
  set T := homothetyHomeomorph c ht0
  have hTx : ∀ x, T x = c + t • (x - c) := homothetyHomeomorph_apply c ht0
  have hcl : closure (Ω : Set E) ⊆ Opens.comap ⟨T, T.continuous⟩ Ω := fun x hx ↦
    show T x ∈ (Ω : Set E) from hTx x ▸ hstar x hx t ht
  have hfam := hf.hasWeakFTaylorSeriesUpTo.comp_homeomorph_of_map_eq T
    (map_homothetyHomeomorph (μ := μ) c ht0) (hasFDerivAt_homothetyHomeomorph c ht0)
      (contDiff_homothetyHomeomorph_symm c ht0)
  -- interior approximation of the dilation
  obtain ⟨φ, hφ⟩ := (hf.comp_homeomorph_of_map_eq T (map_homothetyHomeomorph (μ := μ) c ht0)
    (hasFDerivAt_homothetyHomeomorph c ht0) (contDiff_homothetyHomeomorph_symm c ht0))
      |>.exists_testFunction_tendsto_of_subset hp hp' hb.isCompact_closure subset_closure hcl
  obtain ⟨n, hn⟩ := ((eventually_all_finite (finite_Iic k)).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hφ j hj) _ hε2).exists
  refine ⟨φ n, fun j hj ↦ (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _
    (weakIteratedFDeriv μ Ω j (f ∘ T)) _).trans ((add_le_add (hn j hj)
      ((eLpNorm_congr_ae ?_).trans_le (htj j hj))).trans_eq (ENNReal.add_halves ε))⟩
  filter_upwards [(hfam.mono_set (subset_closure.trans hcl)).weakIteratedFDeriv_ae_eq hj] with x hx
  rw [hx, compContinuousLinearMap_smul_id, hTx]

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
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_seq_tendsto_zero_of_forall_exists_le (s := Iic k) fun _ hε ↦
    hf.exists_testFunction_eLpNorm_sub_le_of_starShaped hp hp' hb c hstar hε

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
