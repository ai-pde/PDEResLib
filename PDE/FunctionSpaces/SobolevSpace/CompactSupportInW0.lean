import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp
import PDE.FunctionSpaces.SobolevSpace.SmoothCutoffProduct

/-!
# Compactly supported Sobolev functions lie in `W₀^{1,p}(U)`

If `v ∈ W^{1,p}(U)` (`1 ≤ p < ∞`) vanishes a.e. outside a compact set `K ⊆ U`, then
`v ∈ W₀^{1,p}(U)` (`Sobolev.mem_WkpU0_of_ae_zero_outside_compact`): mollifying `v` with the
standard bumps `η_n` of radius `r_n < dist(K, ∂U)/2` produces test functions
`η_n ⋆ v ∈ C_c^∞(U)` (`Sobolev.mollify_mem_Cc_inftyU_of_compact`), whose derivatives are
`η_n ⋆ ∂ᵢv` (`Sobolev.fderiv_mollify_eq_mollify_weakDeriv_of_compact`, using that `∂ᵢv` also
vanishes a.e. outside `K`, `Sobolev.weakDeriv_ae_zero_outside`), and which converge to `v` in
`W^{1,p}(U)` by the `Lᵖ(U)` convergence of mollifications.

As an application, `ζ u ∈ W₀^{1,p}(U)` for `ζ ∈ C_c^∞(U)`, `u ∈ W^{1,p}(U)`
(`Sobolev.smoothMulElem_mem_WkpU0`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {p : ℝ≥0∞}

/-! ## Mollification of a class vanishing outside a compact set -/

/-- If `f` vanishes a.e. outside `K`, then `mollify φ U f` vanishes off the `rOut`-thickening of
`K`. -/
theorem mollify_eq_zero_of_ae_zero_outside_compact (hU : IsOpen U)
    (φ : ContDiffBump (0 : Fin d → ℝ)) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {K : Set (Fin d → ℝ)}
    (hf : ∀ᵐ t ∂(μU d U), t ∉ K → f t = 0) {x : Fin d → ℝ}
    (hx : x ∉ thickening φ.rOut K) :
    mollify φ U f x = 0 := by
  rw [mollify_eq_integral_muU φ hU]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with t ht
  by_cases htK : t ∈ K
  · have h0 : φ.normed volume (x - t) = 0 := by
      have hns : x - t ∉ Function.support (φ.normed volume) := by
        rw [φ.support_normed_eq, mem_ball, dist_zero_right]
        intro hlt
        exact hx (mem_thickening_iff.mpr ⟨t, htK, by rwa [dist_eq_norm]⟩)
      exact Function.notMem_support.mp hns
    rw [h0, smul_zero]; rfl
  · rw [ht htK, zero_smul]; rfl

theorem tsupport_mollify_subset_cthickening (hU : IsOpen U) (φ : ContDiffBump (0 : Fin d → ℝ))
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {K : Set (Fin d → ℝ)}
    (hf : ∀ᵐ t ∂(μU d U), t ∉ K → f t = 0) :
    tsupport (mollify φ U f) ⊆ cthickening φ.rOut K := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  by_contra hxK
  exact hx (mollify_eq_zero_of_ae_zero_outside_compact hU φ hf
    (fun h => hxK (thickening_subset_cthickening _ _ h)))

/-- The mollification of an `Lᵖ(U)` class vanishing a.e. outside a compact `K` is a test function
on `U` as soon as the `rOut`-neighbourhood of `K` lies in `U`. -/
theorem mollify_mem_Cc_inftyU_of_compact [Fact (1 ≤ p)] (hU : IsOpen U)
    (φ : ContDiffBump (0 : Fin d → ℝ)) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hfp : MemLp f p (μU d U)) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hf : ∀ᵐ t ∂(μU d U), t ∉ K → f t = 0) (hKU : cthickening φ.rOut K ⊆ U) :
    mollify φ U f ∈ Cc_inftyU d U :=
  ⟨HasCompactSupport.intro hK.cthickening fun _x hx =>
      mollify_eq_zero_of_ae_zero_outside_compact hU φ hf
        (fun h => hx (thickening_subset_cthickening _ _ h)),
    (tsupport_mollify_subset_cthickening hU φ hf).trans hKU,
    mollify_contDiff φ hU hfp (n := ⊤)⟩

/-! ## The weak derivative also vanishes outside `K` -/

/-- If `v ∈ W^{1,p}(U)` vanishes a.e. outside a closed set `K`, so do its weak derivatives. -/
theorem weakDeriv_ae_zero_outside {hU : IsOpen U} (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)}
    (hK : IsClosed K) (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0) (i : Fin d) :
    ∀ᵐ x ∂(μU d U), x ∉ K →
      (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x = 0 := by
  set g : (Fin d → ℝ) → ℝ := ⇑(WkpU.weakDeriv v 1 le_rfl (fun _ => i)) with hg
  have hV : IsOpen (U \ K) := hU.sdiff hK
  have hloc : LocallyIntegrableOn g (U \ K) volume :=
    (LplocLocallyIntegU d 1 le_rfl U hU (WkpU.weakDerivClass v 1 le_rfl (fun _ => i)).prop).mono_set
      sdiff_subset
  have hweak := (isWeakMultiDerivU_fin_one_iff i v.val _).mp
    (WeakmultiderivU_spec U v.val (fun _ : Fin 1 => i) (WkpU.hasWeakDeriv v 1 le_rfl _))
  have hzero : ∀ᵐ x ∂volume, x ∈ U \ K → g x = 0 := by
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro ψ hψ hψc hψs
    have hψU : ψ ∈ Cc_inftyU d U := ⟨hψc, hψs.trans sdiff_subset, hψ⟩
    rw [← integral_muU_eq_volume_of_Cc hU hψU]
    have h1 := hweak ψ hψU
    have h2 : ∫ x in U, (v : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single i 1) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with x hx
      by_cases hxK : x ∈ K
      · have hns : x ∉ tsupport ψ := fun h => (hψs h).2 hxK
        rw [fderiv_of_notMem_tsupport ℝ hns, ContinuousLinearMap.zero_apply, mul_zero]; rfl
      · rw [hx hxK, zero_mul]; rfl
    rw [h2] at h1
    have h3 : ∫ x in U, (WeakmultiderivU U v.val (fun _ : Fin 1 => i)
        (WkpU.hasWeakDeriv v 1 le_rfl _) : (Fin d → ℝ) → ℝ) x * ψ x = 0 := by
      have := h1.symm
      rwa [neg_eq_zero] at this
    rw [← h3]
    congr 1; funext x; rw [smul_eq_mul, mul_comm]
    rfl
  unfold μU
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hzero] with x hx hxU hxK
  exact hx ⟨hxU, hxK⟩

/-- For `x` at distance `> rOut` from `K` both `∂ᵢ(η ⋆ v)(x)` and `(η ⋆ ∂ᵢv)(x)` vanish; for the
other `x` the closed `rOut`-ball lies in `U`. Hence `∂ᵢ(η ⋆ v) = η ⋆ ∂ᵢv` everywhere. -/
theorem fderiv_mollify_eq_mollify_weakDeriv_of_compact [Fact (1 ≤ p)] {hU : IsOpen U}
    (φ : ContDiffBump (0 : Fin d → ℝ)) (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0)
    (hKU : cthickening (φ.rOut + φ.rOut) K ⊆ U) (i : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (mollify φ U v.val.val) x (Pi.single i 1)
      = mollify φ U (WkpU.weakDeriv v 1 le_rfl (fun _ => i)) x := by
  by_cases hx : x ∈ cthickening φ.rOut K
  · have hsub : closedBall x φ.rOut ⊆ U :=
      (closedBall_subset_cthickening hx φ.rOut).trans
        ((cthickening_cthickening_subset φ.rOut_pos.le φ.rOut_pos.le K).trans hKU)
    exact fderiv_mollify_eq_mollify_weakDeriv φ v i x hsub
  · have hopen : IsOpen (cthickening φ.rOut K)ᶜ := isClosed_cthickening.isOpen_compl
    have hev : mollify φ U v.val.val =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact mollify_eq_zero_of_ae_zero_outside_compact hU φ hv
        (fun h => hy (thickening_subset_cthickening _ _ h))
    rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    rw [mollify_eq_zero_of_ae_zero_outside_compact hU φ (weakDeriv_ae_zero_outside v hK.isClosed hv i)
      (fun h => hx (thickening_subset_cthickening _ _ h))]

/-! ## Main theorem -/

/-- **Compactly supported `W^{1,p}` functions lie in `W₀^{1,p}(U)`** (`1 ≤ p < ∞`): if
`v ∈ W^{1,p}(U)` vanishes a.e. outside a compact `K ⊆ U`, then `v ∈ W₀^{1,p}(U)`. -/
theorem mem_WkpU0_of_ae_zero_outside_compact [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {hU : IsOpen U}
    (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0) :
    v ∈ WkpU0 d 1 p U hU := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (half_pos hδ)
  -- the bumps `η_{n + n₀}` have radius `< δ/2`
  set φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n => Mollifier.stdBumpSeq (n + n₀) with hφ
  have hr : ∀ n, (φ n).rOut ≤ δ / 2 := by
    intro n
    rw [hφ]; dsimp only
    rw [Mollifier.stdBumpSeq_rOut]
    refine le_trans ?_ hn₀.le
    have : ((n₀ : ℝ) + 1) ≤ ((n + n₀ : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) this
  have hKn : ∀ n, cthickening ((φ n).rOut + (φ n).rOut) K ⊆ U := fun n =>
    (cthickening_mono (by linarith [hr n]) K).trans hδK
  have hKn' : ∀ n, cthickening (φ n).rOut K ⊆ U := fun n =>
    (cthickening_mono (by linarith [hr n, (φ n).rOut_pos]) K).trans hδK
  -- the approximating test-function elements
  have hmem : ∀ n, mollify (φ n) U v.val.val ∈ Cc_inftyU d U := fun n =>
    mollify_mem_Cc_inftyU_of_compact hU (φ n) (WkpU.memLp v) hK hv (hKn' n)
  set w : ℕ → WkpU d 1 p U hU := fun n => testElem p (hmem n) with hw
  have hwbase : ∀ n, w n ∈ WkpU0.baseSet d 1 p U hU := fun n => testElem_mem_baseSet _
  -- convergence `w n → v` in `W^{1,p}(U)`
  have hconv : Tendsto (fun n => ‖w n - v‖) atTop (𝓝 0) := by
    refine WkpU.tendsto_norm_zero_of_components ?_ ?_
    · have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt (WkpU.memLp v)).comp
        (tendsto_add_atTop_nat n₀)
      refine h.congr fun n => ?_
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.coeFn_sub' (w n) v, testElem_coe p (hmem n)] with x hx1 hx2
      have hx2' : (w n) x = mollify (φ n) U v.val.val x := hx2
      rw [hx1, hx2']
    · intro i
      have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt
        (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => i))).comp (tendsto_add_atTop_nat n₀)
      refine h.congr fun n => ?_
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.weakDeriv_sub (w n) v 1 le_rfl (fun _ => i),
        weakDeriv_testElem_ae p (hmem n) i] with x hx1 hx2
      have hx2' : (WkpU.weakDeriv (w n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
          = fderiv ℝ (mollify (φ n) U v.val.val) x (Pi.single i 1) := hx2
      rw [hx1, hx2', fderiv_mollify_eq_mollify_weakDeriv_of_compact (φ n) v hK hv (hKn n) i x]
  have hlim : Tendsto w atTop (𝓝 v) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hwbase)

/-! ## Application: cutoff products -/

/-- The product `ζ u ∈ W^{1,p}(U)` of a test function `ζ ∈ C_c^∞(U)` with `u ∈ W^{1,p}(U)`. -/
noncomputable def smoothMulElem {hU : IsOpen U} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩

theorem smoothMulElem_coe {hU : IsOpen U} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : WkpU d 1 p U hU) :
    ⇑(smoothMulElem hζ u) =ᵐ[μU d U] fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  smoothMulClass_coe hζ u.val

/-- **Leibniz formula** for `ζ u`: `∂ᵢ(ζu) = ζ ∂ᵢu + (∂ᵢζ) u` a.e. -/
theorem weakDeriv_smoothMulElem_ae {hU : IsOpen U} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (smoothMulElem hζ u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x :=
  weakDeriv_smoothMulClass_ae hζ u i

/-- **`ζ u ∈ W₀^{1,p}(U)`** for `ζ ∈ C_c^∞(U)` and `u ∈ W^{1,p}(U)`, `1 ≤ p < ∞`. -/
theorem smoothMulElem_mem_WkpU0 [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {hU : IsOpen U}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    smoothMulElem hζ u ∈ WkpU0 d 1 p U hU := by
  refine mem_WkpU0_of_ae_zero_outside_compact hpt (smoothMulElem hζ u) hζ.1 hζ.2.1 ?_
  filter_upwards [smoothMulElem_coe hζ u] with x hx hxK
  rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

end Sobolev
