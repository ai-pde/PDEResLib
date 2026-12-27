import PDEResLib.ConvexIntegration.Transport.SpaceTime

/-!
# Continuity in time with values in `L^p(𝕋^ι)`

A smooth periodic space-time function `F : ℝ → 𝕋^ι → E` defines a map `t ↦ F t` into every
`L^p(𝕋^ι)`, and this map is continuous: by uniform continuity of `F` on `[t₀ - 1, t₀ + 1] × [0,1]^ι`,

  `‖F t − F t₀‖_{L^p} ≤ sup_x |F t x − F t₀ x| → 0` as `t → t₀`.

Main declarations:

* `ConvexIntegration.ContinuousLp f p s`: `t ↦ f t` is continuous on `s ⊆ ℝ` with values in
  `L^p(𝕋^ι)`, i.e. `‖f t − f t₀‖_{L^p} → 0` as `t → t₀` in `s`, for every `t₀ ∈ s`
  (this is how the membership `ρ ∈ C([0,1]; L^p(𝕋^d))` of Theorem 1.2 of Modena–Székelyhidi is
  expressed);
* `IsSmoothPeriodic.memLp`, `IsSmoothPeriodic.tendsto_eLpNorm_sub`,
  `IsSmoothPeriodic.continuousLp`: smooth periodic functions are continuous in time in every `L^p`;
* `IsSmoothPeriodic.toLp`, `IsSmoothPeriodic.continuous_toLp`: the same map into Mathlib's
  `Lp E p (vol ι)`, and its continuity.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E]

/-- `t ↦ f t` is continuous on `s` with values in `L^p(𝕋^ι)`. -/
def ContinuousLp (f : ℝ → (ι → ℝ) → E) (p : ℝ≥0∞) (s : Set ℝ) : Prop :=
  ∀ t₀ ∈ s, Tendsto (fun t => PDEResLib.eLpNormWithoutMeasurability (fun x => f t x - f t₀ x) p (vol ι))
    (𝓝[s] t₀) (𝓝 0)

/-- Continuity with values in spatial $L^p$ persists on a smaller time set. -/
theorem ContinuousLp.mono {f : ℝ → (ι → ℝ) → E} {p : ℝ≥0∞} {s s' : Set ℝ}
    (h : ContinuousLp f p s) (hs : s' ⊆ s) : ContinuousLp f p s' :=
  fun t₀ ht₀ => (h t₀ (hs ht₀)).mono_left (nhdsWithin_mono _ hs)

/-- Two functions agreeing on `s` are simultaneously continuous into `L^p` on `s`. -/
theorem ContinuousLp.congr {f g : ℝ → (ι → ℝ) → E} {p : ℝ≥0∞} {s : Set ℝ}
    (h : ContinuousLp f p s) (hfg : ∀ t ∈ s, f t = g t) : ContinuousLp g p s := by
  intro t₀ ht₀
  refine (h t₀ ht₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hfg t ht, hfg t₀ ht₀]

namespace IsSmoothPeriodic

variable [NormedSpace ℝ E] {F : ℝ → (ι → ℝ) → E} (hF : IsSmoothPeriodic F)
include hF

/-- The time slices of a smooth periodic function lie in every `L^p(𝕋^ι)`. -/
theorem memLp (t : ℝ) (p : ℝ≥0∞) : MemLp (F t) p (vol ι) :=
  (hF.periodic t).memLp (hF.continuous_slice t) p

/-- Uniform continuity in time: `‖F t − F t₀‖_{L^p} ≤ ε` for `t` close to `t₀`. -/
theorem exists_forall_eLpNorm_sub_le (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (p : ℝ≥0∞) :
    ∃ δ > 0, ∀ t, |t - t₀| < δ →
      eLpNorm (fun x => F t x - F t₀ x) p (vol ι) ≤ ENNReal.ofReal ε := by
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ι → ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous hF.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun t ht => ?_⟩
  have ht1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  have htδ : |t - t₀| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have hper : IsPeriodic fun x => F t x - F t₀ x := (hF.periodic t).sub (hF.periodic t₀)
  have hm : AEStronglyMeasurable (fun x => F t x - F t₀ x) (vol ι) :=
    ((hF.continuous_slice t).sub (hF.continuous_slice t₀)).aestronglyMeasurable
  rw [← PDEResLib.eLpNormWithoutMeasurability_eq hm]
  refine eLpNorm_le_of_forall_mem_cube_le hper fun x hx => ?_
  have hx' : x ∈ Icc (0 : ι → ℝ) 1 := cube_subset_Icc hx
  have htm : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
    rw [abs_lt] at ht1; constructor <;> linarith [ht1.1, ht1.2]
  have hd : dist ((t, x) : ℝ × (ι → ℝ)) (t₀, x) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact htδ
  have := h (t, x) ⟨htm, hx'⟩ (t₀, x) ⟨⟨by linarith, by linarith⟩, hx'⟩ hd
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm] at this
  exact this.le

/-- `‖F t − F t₀‖_{L^p} → 0` as `t → t₀`. -/
theorem tendsto_eLpNorm_sub (t₀ : ℝ) (p : ℝ≥0∞) :
    Tendsto (fun t => eLpNorm (fun x => F t x - F t₀ x) p (vol ι)) (𝓝 t₀) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos ?_ (by simp), ?_⟩
    · simp [hε.ne']
    · rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _
  obtain ⟨δ, hδ, h⟩ := hF.exists_forall_eLpNorm_sub_le t₀ hr0 p
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  exact (h t (by simpa [Real.dist_eq] using ht)).trans hrε

/-- A smooth periodic function is continuous in time with values in every `L^p`. -/
theorem continuousLp (p : ℝ≥0∞) (s : Set ℝ) : ContinuousLp F p s :=
  fun t₀ _ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((hF.tendsto_eLpNorm_sub t₀ p).mono_left nhdsWithin_le_nhds)
    (fun _ => bot_le) (fun _ => PDEResLib.eLpNormWithoutMeasurability_le)

section toLp

variable (p : ℝ≥0∞)

/-- `t ↦ F t` as a map into `Lp E p (vol ι)`. -/
noncomputable def toLp (t : ℝ) : Lp E p (vol ι) := (hF.memLp t p).toLp (F t)

/-- `hF.toLp p t` agrees with `F t` almost everywhere with respect to `vol ι`. -/
theorem coeFn_toLp (t : ℝ) : hF.toLp p t =ᵐ[vol ι] F t :=
  MemLp.coeFn_toLp _

/-- If `G` is smooth and periodic, then `edist (hF.toLp p t) (hG.toLp p t')` equals the $L^{p}$
seminorm of `fun x => F t x - G t' x` for `vol ι`. -/
theorem edist_toLp_toLp {G : ℝ → (ι → ℝ) → E} (hG : IsSmoothPeriodic G) (t t' : ℝ) :
    edist (hF.toLp p t) (hG.toLp p t') = eLpNorm (fun x => F t x - G t' x) p (vol ι) :=
  Lp.edist_toLp_toLp _ _ _ _

/-- `edist (hF.toLp p t) (hF.toLp p t₀)` equals the $L^{p}$ seminorm of `fun x => F t x - F t₀ x`
for `vol ι`. -/
theorem edist_toLp (t t₀ : ℝ) :
    edist (hF.toLp p t) (hF.toLp p t₀) = eLpNorm (fun x => F t x - F t₀ x) p (vol ι) :=
  Lp.edist_toLp_toLp _ _ _ _

/-- The norm of `hF.toLp p t` equals `(eLpNorm (F t) p (vol ι)).toReal`. -/
theorem norm_toLp (t : ℝ) : ‖hF.toLp p t‖ = (eLpNorm (F t) p (vol ι)).toReal :=
  Lp.norm_toLp _ _

/-- `‖F t − g‖_{L^p}` for an `L^p` element `g`, as a distance in `Lp`. -/
theorem eLpNorm_sub_coe (g : Lp E p (vol ι)) (t : ℝ) :
    eLpNorm (fun x => F t x - g x) p (vol ι) = edist (hF.toLp p t) g := by
  rw [Lp.edist_def]
  exact (eLpNorm_congr_ae ((hF.coeFn_toLp p t).sub (ae_eq_refl _))).symm

/-- The $L^{p}$ seminorm of `fun x => g x - F t x` for `vol ι` equals `edist g (hF.toLp p t)`. -/
theorem eLpNorm_coe_sub (g : Lp E p (vol ι)) (t : ℝ) :
    eLpNorm (fun x => g x - F t x) p (vol ι) = edist g (hF.toLp p t) := by
  rw [Lp.edist_def]
  exact (eLpNorm_congr_ae ((ae_eq_refl _).sub (hF.coeFn_toLp p t))).symm

/-- `toLp` only depends on the values of `F`. -/
theorem toLp_congr {G : ℝ → (ι → ℝ) → E} (hG : IsSmoothPeriodic G) {t t' : ℝ} (h : F t = G t') :
    hF.toLp p t = hG.toLp p t' := by
  unfold IsSmoothPeriodic.toLp
  rw [MemLp.toLp_eq_toLp_iff, h]

variable [Fact (1 ≤ p)]

/-- If `G` is smooth and periodic, then the norm of `hF.toLp p t - hG.toLp p t'` equals `(eLpNorm
(fun x => F t x - G t' x) p (vol ι)).toReal`. -/
theorem norm_toLp_sub {G : ℝ → (ι → ℝ) → E} (hG : IsSmoothPeriodic G) (t t' : ℝ) :
    ‖hF.toLp p t - hG.toLp p t'‖ = (eLpNorm (fun x => F t x - G t' x) p (vol ι)).toReal := by
  rw [← dist_eq_norm, dist_edist, hF.edist_toLp_toLp p hG]

/-- `hF.toLp p` is continuous. -/
theorem continuous_toLp : Continuous (hF.toLp p) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  simp_rw [hF.edist_toLp]
  exact hF.tendsto_eLpNorm_sub t₀ p

end toLp

end IsSmoothPeriodic

end ConvexIntegration
