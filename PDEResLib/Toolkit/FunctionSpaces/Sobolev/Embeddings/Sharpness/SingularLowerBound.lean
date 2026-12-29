import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Sharpness.RadialPower
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.CriticalOne
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Local
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoHigher

/-!
# Sobolev functions cannot dominate strong point singularities

Let `E` be a real inner-product space of dimension `n ≥ 1` with an additive Haar measure `μ`,
`Ω ⊆ E` open and `y ∈ Ω`. If `w` dominates `c ‖x - y‖^{-a}` (`c > 0`) a.e. on `Ω`, then:

* `w ∈ L^q(Ω)` forces `a q < n` (`PDEResLib.mul_lt_of_memLp_of_ae_le`);
* `w` has no representative continuous at `y` if `a > 0`
  (`PDEResLib.not_ae_le_of_continuousAt`);
* `w ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, forces `a < n/p - 1` (`PDEResLib.MemWkp.lt_of_ae_le`), for any
  open `Ω` (only a ball around `y` is used). This is sharp: `‖x - y‖^{-a} ∈ W^{1,p}` near `y` for
  `a < n/p - 1`.

The second-difference inequality `‖y + h‖^b + ‖y - h‖^b - 2‖y‖^b ≥ (2^b - 2)‖h‖^b` (`0 < b ≤ 1`),
used with these bounds in exercises, is `SecondDifference.norm_secondDiff_ge`
(`Toolkit/Calculus/Differentiation/SecondDifferenceRpow.lean`), valid in any real normed space.

## Implementation notes

* `MemWkp.lt_of_ae_le` restricts `w` to a ball `B(y, r) ⊆ Ω` (which has the cone condition) and
  uses the Sobolev embeddings: `p < n` through `L^{p*}` (`a p* < n ⟺ a < n/p - 1`); `p = n ≥ 2` by
  lowering the exponent on the ball; `p > n` through the local Morrey embedding (continuous
  representatives); `p = n = 1` by transporting `w` to an interval of `ℝ` along a linear
  isomorphism `ℝ ≃ E`, where `W^{1,1}` functions are continuous.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **A function in `L^q(Ω)` dominating `c ‖x - y‖^{-a}` near `y ∈ Ω`**: `a q < n`,
`n = dim E ≥ 1`. -/
theorem mul_lt_of_memLp_of_ae_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : 0 < finrank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Ω) {q : ℝ} (hq : 0 < q) {a c : ℝ} (hc : 0 < c) {w : E → ℝ}
    (hw : MemLp w (ENNReal.ofReal q) (μ.restrict Ω))
    (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    a * q < finrank ℝ E := by
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hmeas : Measurable fun z : E ↦ c * ‖z - y‖ ^ (-a) :=
    ((continuous_id.sub continuous_const).norm.measurable.pow_const _).const_mul c
  have hnn : ∀ z : E, 0 ≤ c * ‖z - y‖ ^ (-a) := fun z ↦
    mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hv : MemLp (fun z ↦ c * ‖z - y‖ ^ (-a)) (ENNReal.ofReal q) (μ.restrict Ω) := by
    refine hw.of_le hmeas.aestronglyMeasurable (hle.mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
    exact hz.trans (le_abs_self _)
  have hint : Integrable (fun z ↦ ‖c * ‖z - y‖ ^ (-a)‖ ^ q) (μ.restrict Ω) := by
    have := hv.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    rwa [hqr] at this
  have hfun : ∀ z : E, ‖c * ‖z - y‖ ^ (-a)‖ ^ q = c ^ q * ‖z - y‖ ^ (-a * q) := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn z),
      Real.mul_rpow hc.le (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hint2 : IntegrableOn (fun z ↦ ‖z - y‖ ^ (-a * q)) Ω μ := by
    have h := (hint.congr (Eventually.of_forall hfun)).const_mul (c ^ q)⁻¹
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only
    field_simp
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ y hy
  have hint3 : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-a * q)) (ball 0 r) μ := by
    have h := (hint2.mono_set hrΩ)
    rw [← (measurePreserving_sub_right μ y).integrableOn_comp_preimage
      (measurableEmbedding_subRight y)]
    refine h.mono_set fun z hz ↦ ?_
    simpa [mem_preimage, mem_ball, dist_eq_norm] using hz
  have := (integrableOn_ball_norm_rpow_iff μ hn hr (-a * q)).1 hint3
  linarith

omit [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- **No representative continuous at the singularity**: if `w` dominates `c ‖x - y‖^{-a}`
(`a > 0`, `c > 0`) a.e. on the open set `Ω ∋ y`, then no `g` continuous at `y` agrees with `w`
a.e. on `Ω`. -/
theorem not_ae_le_of_continuousAt [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Ω) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {g w : E → ℝ} (hg : ContinuousAt g y)
    (hgw : g =ᵐ[μ.restrict Ω] w) (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    False := by
  set M : ℝ := |g y| + 1
  have hM0 : 0 < M := by positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  set r₀ : ℝ := (M / c) ^ (-(1 / a))
  have hMc : 0 < M / c := div_pos hM0 hc
  have hr₀pos : 0 < r₀ := Real.rpow_pos_of_pos hMc _
  have hbig : ∀ t : ℝ, 0 < t → t < r₀ → M < c * t ^ (-a) := fun t ht htr ↦ by
    have h1 : r₀ ^ (-a) < t ^ (-a) := Real.rpow_lt_rpow_of_neg ht htr (by linarith)
    have h2 : r₀ ^ (-a) = M / c := by
      rw [← Real.rpow_mul hMc.le, show -(1 / a) * -a = 1 by field_simp, Real.rpow_one]
    rw [h2, div_lt_iff₀ hc, mul_comm] at h1
    exact h1
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩ y hy
  set r : ℝ := min r₀ (min δ ρ)
  have hrpos : 0 < r := lt_min hr₀pos (lt_min hδ hρ)
  set S : Set E := ball y r \ {y}
  have hSmeas : MeasurableSet S := measurableSet_ball.diff (measurableSet_singleton y)
  have hSΩ : S ⊆ Ω := fun z hz ↦ hρΩ (ball_subset_ball ((min_le_right _ _).trans
    (min_le_right _ _)) hz.1)
  have hSpos : 0 < μ S := by
    rw [measure_sdiff_null (measure_singleton y)]
    exact measure_ball_pos μ y hrpos
  have hae : ∀ᵐ z ∂μ.restrict S, g z = w z ∧ c * ‖z - y‖ ^ (-a) ≤ w z :=
    ae_restrict_of_ae_restrict_of_subset hSΩ (hgw.and hle)
  have hzero : μ S = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' hSmeas).1 hae] with z hz hzS
    obtain ⟨h1, h2⟩ := hz hzS
    have hzy : z ≠ y := fun h ↦ hzS.2 (by rw [h]; exact mem_singleton y)
    have hpos : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
    have hzr : ‖z - y‖ < r := by simpa [dist_eq_norm] using hzS.1
    have hbig' := hbig _ hpos (lt_of_lt_of_le hzr (min_le_left _ _))
    have hdist : dist z y < δ := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hzr ((min_le_right _ _).trans (min_le_left _ _))
    have hgz := hδg hdist
    rw [Real.dist_eq] at hgz
    have hlt : g z < M := by
      have := (abs_lt.1 hgz).2
      linarith [le_abs_self (g y)]
    linarith
  exact hSpos.ne' hzero

/-- The case `1 ≤ q < n` of `MemWkp.lt_of_ae_le`, through the Sobolev embedding on a ball. -/
private theorem lt_of_memWkp_of_lt {Ω : Opens E} {y : E} (hy : y ∈ Ω) {q : ℝ} (hq : 1 ≤ q)
    (hqn : q < finrank ℝ E) {a c : ℝ} (hc : 0 < c) {w : E → ℝ}
    (hw : MemWkp μ Ω (ENNReal.ofReal q) 1 w)
    (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    a < finrank ℝ E / q - 1 := by
  have hn : 0 < finrank ℝ E := by
    have : (0 : ℝ) < finrank ℝ E := by linarith
    exact_mod_cast this
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen y (by exact hy)
  set B : Opens E := ⟨ball y r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := hrΩ
  have hwB : MemWkp μ B (ENNReal.ofReal q) 1 w := hw.mono_set hBΩ
  have hleB : ∀ᵐ z ∂μ.restrict (ball y r), c * ‖z - y‖ ^ (-a) ≤ w z :=
    ae_restrict_of_ae_restrict_of_subset hrΩ hle
  have hcone : HasConeCondition (B : Set E) := hasConeCondition_ball y hr
  set n : ℝ := (finrank ℝ E : ℝ)
  have hq0 : 0 < q := by linarith
  have hnq : 0 < n - q := by linarith
  -- `w ∈ L^{q*}(B)`, `q* = nq/(n - q)`
  have hL : MemLp w (ENNReal.ofReal (n * q / (n - q))) (μ.restrict (ball y r)) := by
    rcases hq.eq_or_lt with rfl | hq1
    · have hn2 : 2 ≤ finrank ℝ E := by
        have : (1 : ℝ) < finrank ℝ E := hqn
        exact_mod_cast this
      have hw1 : MemWkp μ B 1 1 w := by simpa using hwB
      have h := MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition (μ := μ) (hΩ := hcone)
        (hn := hn2) (hf := hw1)
      have hqn1 : (1 : ℝ≥0) < (finrank ℝ E : ℝ≥0) := by
        have : (1 : ℝ) < finrank ℝ E := hqn
        exact_mod_cast this
      rw [← ENNReal.ofReal_coe_nnreal, coe_sobolevConjugate hqn1.le] at h
      convert h using 2
      · simp [n]
    · have hqq : (q.toNNReal : ℝ) = q := Real.coe_toNNReal _ hq0.le
      have hw' : MemWkp μ B (q.toNNReal : ℝ≥0∞) 1 w := hwB
      have hq1' : 1 < q.toNNReal := by rw [← NNReal.coe_lt_coe, hqq]; exact_mod_cast hq1
      have hqn' : (q.toNNReal : ℝ) < finrank ℝ E := by rwa [hqq]
      have h := MemWkp.memLp_sobolevConjugate_of_hasConeCondition (μ := μ) (hΩ := hcone)
        (hp := hq1') (hpn := hqn') (hf := hw')
      rw [← ENNReal.ofReal_coe_nnreal, coe_sobolevConjugate (by
        rw [← NNReal.coe_le_coe, hqq]; exact_mod_cast hqn.le), hqq] at h
      exact h
  have h := mul_lt_of_memLp_of_ae_le (μ := μ) hn isOpen_ball (mem_ball_self hr)
    (by positivity : 0 < n * q / (n - q)) hc hL hleB
  rw [mul_div_assoc', div_lt_iff₀ hnq] at h
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hq0]
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The case `p = n = 1`: in dimension one, `W^{1,1}` functions are continuous. -/
private theorem false_of_memWkp_one_of_finrank_eq_one [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 1) {Ω : Opens E}
    {y : E} (hy : y ∈ Ω) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {w : E → ℝ}
    (hw : MemWkp μ Ω 1 1 w) (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) : False := by
  -- a linear isomorphism `L : ℝ ≃ E`
  set L : ℝ ≃L[ℝ] E := (LinearEquiv.ofFinrankEq ℝ E (by simp [hn])).toContinuousLinearEquiv
  set U : Opens ℝ := ⟨L ⁻¹' Ω, Ω.isOpen.preimage L.continuous⟩
  have hmaps : MapsTo L U Ω := fun t ht ↦ ht
  -- the domination of `L`
  have : (volume.map (L : ℝ → E)).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  have hdom : ((volume : Measure ℝ).restrict U).map L ≤
      ((Measure.addHaarScalarFactor (volume.map (L : ℝ → E)) μ : ℝ≥0) : ℝ≥0∞) • μ := by
    calc ((volume : Measure ℝ).restrict U).map L ≤ (volume : Measure ℝ).map L :=
          Measure.map_mono Measure.restrict_le_self L.continuous.measurable
      _ = _ := by
          rw [← ENNReal.smul_def]
          exact Measure.isAddLeftInvariant_eq_smul _ μ
  have hL1 : ∀ x : ℝ, ‖iteratedFDeriv ℝ 1 (L : ℝ → E) x‖ ≤ ‖(L : ℝ →L[ℝ] E)‖ := fun x ↦ by
    rw [norm_iteratedFDeriv_one, L.fderiv]
  have hu : MemWkp volume U 1 1 (w ∘ L) := hw.comp_contDiffOn
    (L : ℝ →L[ℝ] E).contDiff.contDiffOn hmaps ENNReal.coe_ne_top hdom
    (M := ‖(L : ℝ →L[ℝ] E)‖) fun m hm1 hm x _ ↦ by
      obtain rfl : m = 1 := le_antisymm hm hm1
      exact hL1 x
  -- the lower bound in the coordinate `t`
  set t₀ : ℝ := L.symm y
  have ht₀ : t₀ ∈ U := by change L t₀ ∈ Ω; simpa [t₀] using hy
  have hLm : AEMeasurable (L : ℝ → E) ((volume : Measure ℝ).restrict U) :=
    L.continuous.measurable.aemeasurable
  have hac := absolutelyContinuous_map_of_map_le (map_restrict_le_smul_restrict_of_mapsTo
    U.isOpen.measurableSet Ω.isOpen.measurableSet hLm hmaps hdom)
  have hle' : ∀ᵐ t ∂(volume : Measure ℝ).restrict U, c * ‖L t - y‖ ^ (-a) ≤ w (L t) :=
    ae_of_ae_map hLm (hac.ae_le hle)
  set K := ‖(L : ℝ →L[ℝ] E)‖
  have hK : 0 < K := norm_pos_iff.2 fun h ↦ by
    have := congrArg (fun A : ℝ →L[ℝ] E ↦ A 1) h
    simp at this
  have hle'' : ∀ᵐ t ∂(volume : Measure ℝ).restrict U,
      c * K ^ (-a) * ‖t - t₀‖ ^ (-a) ≤ (w ∘ L) t := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [hle', ae_restrict_of_ae hne] with t ht htt
    have hpos : 0 < ‖t - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 htt)
    have hLt : ‖L t - y‖ ≤ K * ‖t - t₀‖ := by
      have : L t - y = L (t - t₀) := by simp [t₀, map_sub]
      rw [this]
      exact (L : ℝ →L[ℝ] E).le_opNorm _
    have hLpos : 0 < ‖L t - y‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro h
      exact htt (by simp [t₀, ← h])
    calc c * K ^ (-a) * ‖t - t₀‖ ^ (-a) = c * (K * ‖t - t₀‖) ^ (-a) := by
          rw [Real.mul_rpow hK.le (norm_nonneg _), mul_assoc]
      _ ≤ c * ‖L t - y‖ ^ (-a) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hLpos hLt (by linarith)) hc.le
      _ ≤ (w ∘ L) t := ht
  -- continuity on an interval around `t₀`
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen t₀ ht₀
  set I : Opens ℝ := ⟨ball t₀ r, isOpen_ball⟩
  obtain ⟨g, hg, hgw, -⟩ := (hu.mono_set (show I ≤ U from hrU)).exists_continuousOn_ae_eq_integral
    (convex_ball t₀ r).isPreconnected le_rfl
  exact not_ae_le_of_continuousAt (μ := volume) isOpen_ball (mem_ball_self hr) ha
    (by positivity : 0 < c * K ^ (-a))
    (hg.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))) hgw
    (ae_restrict_of_ae_restrict_of_subset hrU hle'')

/-- **Sobolev functions cannot dominate strong point singularities**: if `w ∈ W^{1,p}(Ω)`,
`1 ≤ p < ∞`, `Ω` open, dominates `c ‖x - y‖^{-a}` a.e. on `Ω` for some `y ∈ Ω`, `a > 0`, `c > 0`,
then `a < n/p - 1`, `n = dim E ≥ 1`. -/
theorem MemWkp.lt_of_ae_le (hn : 0 < finrank ℝ E) {Ω : Opens E} {y : E} (hy : y ∈ Ω) {p : ℝ}
    (hp : 1 ≤ p) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {w : E → ℝ}
    (hw : MemWkp μ Ω (ENNReal.ofReal p) 1 w)
    (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    a < finrank ℝ E / p - 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set n : ℝ := (finrank ℝ E : ℝ)
  rcases lt_trichotomy p n with hpn | hpn | hpn
  · exact lt_of_memWkp_of_lt hy hp hpn hc hw hle
  · exfalso
    by_cases hn1 : finrank ℝ E = 1
    · have hp1 : p = 1 := by rw [hpn]; simp [n, hn1]
      rw [hp1, ENNReal.ofReal_one] at hw
      exact false_of_memWkp_one_of_finrank_eq_one hn1 hy ha hc hw hle
    · have hn2 : (2 : ℝ) ≤ n := by
        have : 2 ≤ finrank ℝ E := by omega
        simp only [n]; exact_mod_cast this
      set q : ℝ := Max.max 1 (n / (a + 1))
      have hq1 : 1 ≤ q := le_max_left _ _
      have hqn : q < n :=
        max_lt (by linarith) (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
      obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen y (by exact hy)
      set B : Opens E := ⟨ball y r, isOpen_ball⟩
      have hwq : MemWkp μ B (ENNReal.ofReal q) 1 w :=
        (hw.mono_set (show B ≤ Ω from hrΩ)).mono_exponent
          (ENNReal.ofReal_le_ofReal (by rw [hpn]; exact hqn.le)) measure_ball_lt_top.ne
      have h := lt_of_memWkp_of_lt (show y ∈ B from mem_ball_self hr) hq1 hqn hc hwq
        (ae_restrict_of_ae_restrict_of_subset hrΩ hle)
      have hdq : n / q ≤ a + 1 := by
        have h1 : n / (a + 1) ≤ q := le_max_right _ _
        rw [div_le_iff₀ (by linarith)] at h1
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
  · exfalso
    have hnp : (finrank ℝ E : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hpn
    obtain ⟨g, hg, hgw⟩ := hw.exists_continuousOn_ae_eq (ENNReal.one_le_ofReal.2 hp) hnp
    exact not_ae_le_of_continuousAt Ω.isOpen hy ha hc
      (hg.continuousAt (Ω.isOpen.mem_nhds hy)) hgw hle

end PDEResLib
