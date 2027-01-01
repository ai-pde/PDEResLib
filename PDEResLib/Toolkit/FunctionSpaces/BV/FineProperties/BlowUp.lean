import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.EssentialBoundary
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.JumpPart
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.MonotoneDirection
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.Rescaling
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Compactness

/-!
# De Giorgi's blow-up theorem

Let `n = dim E ≥ 2`, let `A` be a set of finite perimeter and let `x` be a point of its reduced
boundary with inner normal `ν`. The rescaled sets `(A - x) / r` converge in `L¹` on the unit ball to
the half-space `⟪z, ν⟫ > 0` as `r → 0` (De Giorgi; Ambrosio–Fusco–Pallara, Theorem 3.59;
Evans–Gariepy, Section 5.7, Theorem 5.13). In other words, `x` is an approximate jump point of `1_A`
with one-sided limits `1`, `0` and normal `ν`. In particular the gradient of `1_A` is equal to its
jump part.

## Main results

* `PDEResLib.HasInnerNormal.hasProfile`: **the blow-up theorem**.
* `PDEResLib.reducedBoundary_subset_jumpSet`, `PDEResLib.measure_reducedBoundary`.
* `PDEResLib.jumpVariation_indicator`: `|D1_A|` is equal to its jump part.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace symmDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A : Set E} {x ν : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A set which is monotone in the direction `ν` and has points of both kinds near the origin is the
half-space `⟪z, ν⟫ > 0`, up to a null set. -/
theorem mem_iff_inner_pos_of_monotone {H N : Set E} (hν : ‖ν‖ = 1) (hN : μ N = 0)
    (hmono : ∀ z ∈ ball (0 : E) 2 \ N, ∀ z' ∈ ball (0 : E) 2 \ N, ⟪z, ν⟫ ≤ ⟪z', ν⟫ → z ∈ H →
      z' ∈ H)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, μ (H ∩ closedBall 0 s) ≠ 0)
    (h2 : ∀ s ∈ Ioc (0 : ℝ) 1, μ (closedBall 0 s \ H) ≠ 0) {z : E} (hz : z ∈ ball (0 : E) 2 \ N)
    (hz0 : ⟪z, ν⟫ ≠ 0) : z ∈ H ↔ 0 < ⟪z, ν⟫ := by
  have hle {y : E} {s : ℝ} (hy : y ∈ closedBall (0 : E) s) : |⟪y, ν⟫| ≤ s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hν, mul_one]
    exact mem_closedBall_zero_iff.1 hy
  have hsub {s : ℝ} (hs : s ≤ 1) : closedBall (0 : E) s ⊆ ball 0 2 :=
    closedBall_subset_ball (by linarith)
  have hex {S : Set E} (hS : μ S ≠ 0) : ∃ y ∈ S, y ∉ N := by
    by_contra! hcon
    exact hS (measure_mono_null hcon hN)
  constructor
  · intro hzH
    by_contra hneg
    have hs : min |⟪z, ν⟫| 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (abs_pos.2 hz0) one_pos, min_le_right _ _⟩
    obtain ⟨y, hy, hyN⟩ := hex (h2 _ hs)
    refine hy.2 (hmono z hz y ⟨hsub hs.2 hy.1, hyN⟩ ?_ hzH)
    have h3 := (abs_le.1 ((hle hy.1).trans (min_le_left _ _))).1
    rwa [abs_of_nonpos (not_lt.1 hneg), neg_neg] at h3
  · intro hpos
    have hs : min |⟪z, ν⟫| 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (abs_pos.2 hz0) one_pos, min_le_right _ _⟩
    obtain ⟨y, hy, hyN⟩ := hex (h1 _ hs)
    refine hmono y ⟨hsub hs.2 hy.2, hyN⟩ z hz ?_ hy.1
    have h3 := (abs_le.1 ((hle hy.2).trans (min_le_left _ _))).2
    rwa [abs_of_pos hpos] at h3

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- Convergence of the integrals against a derivative of a test function. -/
theorem tendsto_setIntegral_fderiv_mul_indicator [IsFiniteMeasureOnCompacts μ] [NormedSpace ℝ E]
    {V : Opens E} {S : ℕ → Set E} {H : Set E}
    (hS : ∀ k, MeasurableSet (S k)) (hH : MeasurableSet H)
    (h : ∀ K ⊆ (V : Set E), IsCompact K → Tendsto (fun k ↦ μ.restrict K (S k ∆ H)) atTop (𝓝 0))
    (φ : 𝓓(V, ℝ)) (w : E) :
    Tendsto (fun k ↦ ∫ z in V, fderiv ℝ φ z w * (S k).indicator (fun _ ↦ (1 : ℝ)) z ∂μ) atTop
      (𝓝 (∫ z in V, fderiv ℝ φ z w * H.indicator (fun _ ↦ (1 : ℝ)) z ∂μ)) := by
  rcases φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous with h0 | _
  · simp [h0]
  have hi {T : Set E} (hT : MeasurableSet T) :
      LocallyIntegrableOn (T.indicator fun _ ↦ (1 : ℝ)) V μ :=
    ((locallyIntegrable_const 1).indicator hT).locallyIntegrableOn _
  have e (z : E) : (TestFunction.lineDerivCLM ℝ w φ : 𝓓(V, ℝ)) z = fderiv ℝ φ z w := by
    simpa using (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
  have h1 := tendsto_integral_inner_testFunction (fun k ↦ hi (hS k)) (hi hH) (fun K hK hKc ↦ by
    simpa only [eLpNorm_indicator_one_sub (hS _).nullMeasurableSet hH.nullMeasurableSet]
      using h K hK hKc) (TestFunction.lineDerivCLM ℝ w φ)
  simp only [e] at h1
  exact h1

/-- The mean oscillation of `1_A` around the step function in `B_r(x)`, in terms of the rescaled
set. -/
theorem setLAverage_indicator_sub_stepProfile (hA : MeasurableSet A) (x ν : E) {r : ℝ}
    (hr : 0 < r) :
    ⨍⁻ y in closedBall x r, ‖A.indicator (fun _ ↦ (1 : ℝ)) y -
      stepProfile ν (1 : ℝ) 0 (y - x)‖ₑ ∂μ =
      μ.restrict (closedBall 0 1) (((fun z ↦ x + r • z) ⁻¹' A) ∆ {z | 0 < ⟪z, ν⟫}) /
        μ (closedBall 0 1) := by
  have hQo : IsOpen {z : E | 0 < ⟪z, ν⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  set D : Set E := A ∆ ((fun y ↦ y - x) ⁻¹' {z | 0 < ⟪z, ν⟫})
  have hDm : MeasurableSet D :=
    hA.symmDiff (hQo.measurableSet.preimage (measurable_id.sub_const x))
  have e1 (y : E) : ‖A.indicator (fun _ ↦ (1 : ℝ)) y - stepProfile ν (1 : ℝ) 0 (y - x)‖ₑ =
      D.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    by_cases h1 : y ∈ A <;> by_cases h2 : 0 < ⟪y - x, ν⟫ <;>
      simp [D, stepProfile, Set.mem_symmDiff, h1, h2]
  have e2 : (fun z ↦ x + r • z) ⁻¹' (D ∩ closedBall x r) =
      (((fun z ↦ x + r • z) ⁻¹' A) ∆ {z | 0 < ⟪z, ν⟫}) ∩ closedBall 0 1 := by
    ext z
    simp [D, Set.mem_symmDiff, norm_smul, abs_of_pos hr, hr, real_inner_smul_left]
  have h3 := measure_preimage_add_smul (μ := μ) x hr (D ∩ closedBall x r)
  rw [e2] at h3
  have hrn : 0 < r ^ finrank ℝ E := by positivity
  simp only [e1]
  rw [setLAverage_eq, lintegral_indicator_const hDm, one_mul, Measure.restrict_apply hDm,
    Measure.restrict_apply' measurableSet_closedBall, h3, Measure.addHaar_closedBall' μ x hr.le,
    ENNReal.ofReal_inv_of_pos hrn, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv
      (.inl (ENNReal.ofReal_pos.2 hrn).ne') (.inl ENNReal.ofReal_ne_top), ← mul_assoc,
    mul_comm (μ _) (ENNReal.ofReal _)⁻¹]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The volumes of a convergent sequence of sets in a ball are bounded from below in the limit. -/
private theorem measure_ne_zero_of_tendsto {S : ℕ → Set E} {T : Set E} {s c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun k ↦ μ.restrict (closedBall 0 s) (S k ∆ T)) atTop (𝓝 0))
    (hS : ∀ᶠ k in atTop, c ≤ μ.real (S k ∩ closedBall 0 s)) : μ (T ∩ closedBall 0 s) ≠ 0 := by
  intro h0
  have h1 : ENNReal.ofReal c ≤ 0 := by
    refine ge_of_tendsto h ?_
    filter_upwards [hS] with k hk
    refine (ENNReal.ofReal_le_of_le_toReal hk).trans ?_
    rw [Measure.restrict_apply' measurableSet_closedBall]
    refine (measure_mono (t := (S k ∆ T ∩ closedBall 0 s) ∪ (T ∩ closedBall 0 s))
      fun z hz ↦ ?_).trans ((measure_union_le _ _).trans_eq (by rw [h0, add_zero]))
    by_cases hT : z ∈ T
    · exact .inr ⟨hT, hz.2⟩
    · exact .inl ⟨.inl ⟨hz.1, hT⟩, hz.2⟩
  exact (ENNReal.ofReal_pos.2 hc).ne' (le_antisymm h1 zero_le)

/-- Rescaling of a lower density bound: if `c (r s) ^ n ≤ μ(T ∩ B_{rs}(x))`, then the set
`r⁻¹ (T - x)` has volume at least `c s ^ n` in `B_s(0)`. -/
private theorem le_measure_preimage_add_smul_inter {T : Set E} {c r s : ℝ} (hr : 0 < r)
    (h : c * (r * s) ^ finrank ℝ E ≤ μ.real (T ∩ closedBall x (r * s))) :
    c * s ^ finrank ℝ E ≤ μ.real (((fun z ↦ x + r • z) ⁻¹' T) ∩ closedBall 0 s) := by
  have e : ((fun z ↦ x + r • z) ⁻¹' T) ∩ closedBall 0 s =
      (fun z ↦ x + r • z) ⁻¹' (T ∩ closedBall x (r * s)) := by
    ext z
    simp [norm_smul, abs_of_pos hr, hr]
  rw [e, measureReal_def, measure_preimage_add_smul x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact (by ring : _ = c * (r * s) ^ finrank ℝ E).trans_le h

/-- An `L¹_loc` limit `H` of rescalings `r⁻¹ (A - x)`, `r → 0`, is monotone in the direction of the
inner normal. -/
private theorem exists_monotone_of_tendsto_rescale (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (h : HasInnerNormal μ Ω A x ν) (hA : MeasurableSet A) {r : ℕ → ℝ} {K₀ : ℝ}
    (hr : ∀ k, 0 < r k ∧ ball x (2 * r k) ⊆ Ω ∧ (r k ^ finrank ℝ E)⁻¹ * r k *
      (perimeterMeasure μ Ω A).real (closedBall x (2 * r k)) ≤ K₀)
    (hr0 : Tendsto (fun k ↦ 2 * r k) atTop (𝓝[>] 0)) {H : Set E} (hH : MeasurableSet H)
    (hconv : ∀ K ⊆ ball (0 : E) 2, IsCompact K →
      Tendsto (fun k ↦ μ.restrict K (((fun z ↦ x + r k • z) ⁻¹' A) ∆ H)) atTop (𝓝 0)) :
    ∃ N : Set E, μ N = 0 ∧ ∀ z ∈ ball (0 : E) 2 \ N, ∀ z' ∈ ball (0 : E) 2 \ N,
      ⟪z, ν⟫ ≤ ⟪z', ν⟫ → z ∈ H → z' ∈ H := by
  obtain ⟨Z, hZ, hmono⟩ := exists_ae_monotone_inner (μ := μ) (Ω := ⟨ball 0 2, isOpen_ball⟩)
    (ν := ν) (u := H.indicator fun _ ↦ (1 : ℝ)) (convex_ball 0 2)
    ((integrableOn_const measure_ball_lt_top.ne).indicator hH) fun w hw φ hφ ↦ by
      obtain ⟨M, hM⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      have hM' (z : E) : φ z ≤ M := (le_abs_self _).trans (hM z)
      have hM0 : 0 ≤ M := (hφ 0).trans (hM' 0)
      have hlim := tendsto_setIntegral_fderiv_mul_indicator (V := ⟨ball 0 2, isOpen_ball⟩)
        (fun k ↦ hA.preimage (by fun_prop)) hH hconv φ w
      have h0 : Tendsto (fun ε ↦ M * ‖w‖ * ε * K₀) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun ε ↦ M * ‖w‖ * ε * K₀).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto h0 ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine le_of_tendsto hlim ?_
      filter_upwards [hr0.eventually (h.eventually_setIntegral_norm_sub_le hu hε)] with k hk
      obtain ⟨h1, h2, h3⟩ := hr k
      refine (setIntegral_fderiv_mul_preimage_le hu h1 h2 hw φ hφ hM').trans ?_
      have h4 : 0 ≤ (r k ^ finrank ℝ E)⁻¹ * r k := by positivity
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by positivity)) h4).trans ?_
      exact (by ring : _ = M * ‖w‖ * ε * _).trans_le (mul_le_mul_of_nonneg_left h3 (by positivity))
  refine ⟨Z, hZ, fun z hz z' hz' hle hzH ↦ ?_⟩
  by_contra hcon
  have h1 := hmono z hz z' hz' hle
  rw [indicator_of_mem hzH, indicator_of_notMem hcon] at h1
  linarith

/-- The blow-up theorem for a Borel set. -/
private theorem hasProfile_of_measurableSet (hn : 2 ≤ finrank ℝ E) (hA : MeasurableSet A)
    (hx : x ∈ Ω) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) (h : HasInnerNormal μ Ω A x ν) :
    HasProfile μ (A.indicator fun _ ↦ (1 : ℝ)) x (stepProfile ν 1 0) := by
  obtain ⟨c, hc0, hc⟩ := exists_density_estimates μ hn
  have hdens := hc Ω A hA.nullMeasurableSet hu x ⟨hx, ν, h⟩
  set n := finrank ℝ E
  set K₀ : ℝ := 2 * (n * 2 ^ (n - 1) * μ.real (ball (0 : E) 1))
  have hscale {a : ℝ} (ha : 0 < a) : Tendsto (fun r : ℝ ↦ a * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun r : ℝ ↦ a * r).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ha hr⟩
  obtain ⟨ρ₀, hρ₀, hb⟩ := nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ball x (2 * r) ⊆ Ω ∧
      (r ^ n)⁻¹ * r * (perimeterMeasure μ Ω A).real (closedBall x (2 * r)) ≤ K₀ := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hρ₀),
      (hscale two_pos).eventually (h.eventually_perimeterMeasure_le hx hu)] with r hr hr'
    exact ⟨hr.1, (ball_subset_ball (by linarith [hr.2])).trans hb,
      inv_pow_mul_mul_le_of_le (by omega) hr.1 hr'⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hev)
  replace hN (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  have hSm (k : ℕ) : MeasurableSet ((fun z ↦ x + ns (k + N) • z) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  obtain ⟨H, ψ, hψ, hH, hconv, -⟩ := exists_subseq_tendsto_measure_symmDiff
    (Ω := ⟨ball 0 2, isOpen_ball⟩) (μ := μ) (fun k ↦ (hSm k).nullMeasurableSet) fun V _ hV ↦
      ⟨ENNReal.ofReal K₀, ENNReal.ofReal_ne_top, fun k ↦
        (perimeter_mono (subset_closure.trans hV)).trans ((perimeter_preimage_add_smul_le hu
          (hN k).1 (hN k).2.1).trans (ENNReal.ofReal_le_ofReal (hN k).2.2))⟩
  have hρ : Tendsto (fun k ↦ ns (ψ k + N)) atTop (𝓝[>] 0) :=
    hns.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)
  refine ⟨fun k ↦ ψ k + N, ?_⟩
  obtain ⟨Z, hZ, hmono⟩ := exists_monotone_of_tendsto_rescale hu h hA
    (fun k ↦ hN (ψ k)) ((hscale two_pos).comp hρ) hH hconv
  -- the density estimates pass to the limit
  have hsub {s : ℝ} (hs : s ≤ 1) : closedBall (0 : E) s ⊆ ball 0 2 :=
    closedBall_subset_ball (by linarith)
  have hvol (T : Set E) {s : ℝ} (hs : 0 < s) (hT : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c * r ^ n ≤ μ.real (T ∩ closedBall x r)) : ∀ᶠ k in atTop, c * s ^ n ≤
        μ.real (((fun z ↦ x + ns (ψ k + N) • z) ⁻¹' T) ∩ closedBall 0 s) := by
    filter_upwards [((hscale hs).comp hρ).eventually hT] with k hk
    exact le_measure_preimage_add_smul_inter (hN (ψ k)).1 (by rwa [mul_comm _ s])
  have hpos1 : ∀ s ∈ Ioc (0 : ℝ) 1, μ (H ∩ closedBall 0 s) ≠ 0 := fun s hs ↦
    measure_ne_zero_of_tendsto (mul_pos hc0 (pow_pos hs.1 n))
      (hconv _ (hsub hs.2) (isCompact_closedBall _ _))
      (hvol A hs.1 (hdens.mono fun r hr ↦ hr.1))
  have hpos2 : ∀ s ∈ Ioc (0 : ℝ) 1, μ (closedBall 0 s \ H) ≠ 0 := fun s hs ↦ by
    rw [sdiff_eq, inter_comm]
    refine measure_ne_zero_of_tendsto (mul_pos hc0 (pow_pos hs.1 n)) ?_
      (hvol Aᶜ hs.1 (hdens.mono fun r hr ↦ by rw [inter_comm, ← sdiff_eq]; exact hr.2.1))
    simpa only [preimage_compl, compl_symmDiff_compl] using
      hconv _ (hsub hs.2) (isCompact_closedBall _ _)
  -- the limit is the half-space
  have hplane : μ {z : E | ⟪z, ν⟫ = 0} = 0 := by
    have h1 : {z : E | ⟪z, ν⟫ = 0} = ((ℝ ∙ ν)ᗮ : Submodule ℝ E) := by
      ext z
      simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [h1]
    refine Measure.addHaar_submodule μ _ fun htop ↦ one_ne_zero (h.1.symm.trans ?_)
    simpa [Submodule.mem_orthogonal_singleton_iff_inner_left] using
      (htop ▸ Submodule.mem_top : ν ∈ (ℝ ∙ ν)ᗮ)
  have hHQ : H =ᵐ[μ.restrict (closedBall 0 1)] {z | 0 < ⟪z, ν⟫} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hplane),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZ)] with z hz1 hz2 hz3
    exact mem_iff_inner_pos_of_monotone h.1 hZ hmono hpos1 hpos2 ⟨hsub le_rfl hz1, hz3⟩ hz2
  -- conclusion
  have h1 := ENNReal.Tendsto.div_const (hconv _ (hsub le_rfl) (isCompact_closedBall _ _))
    (.inr (measure_closedBall_pos μ (0 : E) one_pos).ne')
  rw [ENNReal.zero_div] at h1
  refine h1.congr fun k ↦ ?_
  rw [setLAverage_indicator_sub_stepProfile hA x ν (hN (ψ k)).1]
  exact congrArg (· / _) (measure_congr (Filter.EventuallyEqSet.symmDiff .rfl hHQ))

/-- **De Giorgi's blow-up theorem**: at a point `x` of the reduced boundary of `A` with inner normal
`ν`, the function `1_A` has the blow-up profile equal to `1` on the half-space `⟪z, ν⟫ > 0` and to
`0` on its complement. -/
theorem HasInnerNormal.hasProfile (hn : 2 ≤ finrank ℝ E) (hA : NullMeasurableSet A (μ.restrict Ω))
    (hx : x ∈ Ω) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) (h : HasInnerNormal μ Ω A x ν) :
    HasProfile μ (A.indicator fun _ ↦ (1 : ℝ)) x (stepProfile ν 1 0) := by
  obtain ⟨A', hA', hAA'⟩ := hA
  have e : (A.indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ.restrict Ω] A'.indicator fun _ ↦ (1 : ℝ) :=
    indicator_ae_eq_of_ae_eq_set hAA'
  have h' : HasInnerNormal μ Ω A' x ν := by
    rw [HasInnerNormal, perimeterMeasure, ← variationMeasure_congr_ae e, ← gradDensity_congr_ae e]
    exact h
  have h1 := hasProfile_of_measurableSet hn hA' hx (hu.congr_ae e) h'
  exact ((h1.congr_of_eventuallyEq (indicator_eventuallyEq hx).symm).congr_ae
    ((ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).1 e.symm)).congr_of_eventuallyEq
      (indicator_eventuallyEq hx)

/-- The points of the reduced boundary are approximate jump points of `1_A`, with one-sided limits
`1`, `0` and normal the inner normal. -/
theorem HasInnerNormal.hasApproxJump (hn : 2 ≤ finrank ℝ E)
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hx : x ∈ Ω)
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) (h : HasInnerNormal μ Ω A x ν) :
    HasApproxJump μ (A.indicator fun _ ↦ (1 : ℝ)) x 1 0 ν :=
  ⟨h.1, one_ne_zero, h.hasProfile hn hA hx hu⟩

/-- The reduced boundary is contained in the jump set of `1_A`. -/
theorem reducedBoundary_subset_jumpSet (hn : 2 ≤ finrank ℝ E)
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    reducedBoundary μ Ω A ⊆ jumpSet μ (A.indicator fun _ ↦ (1 : ℝ)) ∩ Ω :=
  fun _ ⟨hx, _, h⟩ ↦ ⟨⟨1, 0, _, h.hasApproxJump hn hA hx hu⟩, hx⟩

/-- The jump set of an integrable function is a null set. -/
theorem measure_jumpSet_inter {F : Type*} [NormedAddCommGroup F] {u : E → F}
    (hu : IntegrableOn u Ω μ) : μ (jumpSet μ u ∩ Ω) = 0 := by
  have hi : Integrable ((Ω : Set E).indicator u) μ :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hu
  refine measure_mono_null (fun x hx ↦ ?_) (measure_approxDiscontinuitySet hi.locallyIntegrable)
  exact (mem_approxDiscontinuitySet_congr (indicator_eventuallyEq hx.2)).2
    (jumpSet_inter_subset hu.1 hx).1

/-- The reduced boundary is a null set. -/
theorem measure_reducedBoundary (hn : 2 ≤ finrank ℝ E) (hA : NullMeasurableSet A (μ.restrict Ω))
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) : μ (reducedBoundary μ Ω A) = 0 :=
  measure_mono_null (reducedBoundary_subset_jumpSet hn hA hu)
    (measure_jumpSet_inter (memLp_one_iff_integrable.1 hu.1))

/-- **The gradient of the indicator function of a set of finite perimeter is a pure jump part**:
`|D1_A| = |Dʲ1_A|`. In particular the absolutely continuous part and the Cantor part vanish. -/
theorem jumpVariation_indicator (hn : 2 ≤ finrank ℝ E) (hA : NullMeasurableSet A (μ.restrict Ω))
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    jumpVariation μ Ω (A.indicator fun _ ↦ (1 : ℝ)) = perimeterMeasure μ Ω A := by
  have hm := measurableSet_jumpSet_inter hu.1.aestronglyMeasurable
  have h0 : perimeterMeasure μ Ω A (jumpSet μ (A.indicator fun _ ↦ (1 : ℝ)) ∩ Ω)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (reducedBoundary_subset_jumpSet hn hA hu))
      (perimeterMeasure_compl_reducedBoundary hu)
  have h1 : perimeterMeasure μ Ω A ⟂ₘ μ :=
    ⟨_, hm.compl, h0, by
      rw [compl_compl]
      exact measure_jumpSet_inter (memLp_one_iff_integrable.1 hu.1)⟩
  have h2 : singularVariation μ Ω (A.indicator fun _ ↦ (1 : ℝ)) = perimeterMeasure μ Ω A :=
    (Measure.singularPart_eq_self).2 h1
  rw [jumpVariation, h2]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)

end PDEResLib
