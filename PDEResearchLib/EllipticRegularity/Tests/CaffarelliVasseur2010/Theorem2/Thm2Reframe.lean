import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2FrameLimit

/-!
# Theorem 2, helpers: the energy inequalities in a Lipschitz moving frame

`LocalEnergyDrift.reframe`: if `θ` satisfies the localized truncated energy inequalities with drift
`v` on `(a, b] × box R`, then `Θ(s, y) = θ(t₀ + r s, X(s) + r y)` satisfies them on
`(a', b'] × box R'` with the drift `v(t₀ + r s, X(s) + r y) − m(s)/r`, for the Lipschitz frame
`X(s) = X₀ + ∫_{a'}^s m`, `m` bounded measurable, supported in `[a', b']`, provided the frame stays
inside: `|X(s)ᵢ| + r (R' + 1) ≤ R`.

The frame is approximated by the smooth frames `Yₙ = X₀ + ∫_{a'−1}^s (ρₙ ∗ m)` (`mollify`), the
exact inequality `frame_shiftedIneq` is used for each `Yₙ`, and `driftIneqAt_of_shiftedIneq`
passes to the limit.
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal Convolution

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Mollification -/

/-- The mollification `ρₙ ∗ m`, `ρₙ` the standard mollifier of radius `1/(n+1)`
(`PDEResLib.bumpOfRadius`). -/
def mollify (m : ℝ → E) (n : ℕ) : ℝ → E :=
  (PDEResLib.bumpOfRadius ℝ (1 / ((n : ℝ) + 1))).normed (volume : Measure ℝ)
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] m

/-- A bounded measurable function supported in `[a', b']` is integrable. -/
theorem integrable_of_bounded_support {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) : Integrable m := by
  have : m = (Icc a' b').indicator m := by
    funext s
    by_cases hs : s ∈ Icc a' b'
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, hm0 s hs]
  rw [this]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable (ae_of_all _ hmK)

theorem contDiff_mollify {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (n : ℕ) : ContDiff ℝ 2 (mollify m n) := by
  have h := HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ((PDEResLib.bumpOfRadius ℝ (1 / ((n : ℝ) + 1))).hasCompactSupport_normed (μ := volume))
    ((PDEResLib.bumpOfRadius ℝ (1 / ((n : ℝ) + 1))).contDiff_normed (n := 2) (μ := volume))
    (integrable_of_bounded_support hm hmK hm0).locallyIntegrable
  rw [mollify]
  exact_mod_cast h

theorem continuous_mollify {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (n : ℕ) : Continuous (mollify m n) :=
  (contDiff_mollify hm hmK hm0 n).continuous

theorem norm_mollify_le {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K) (n : ℕ)
    (s : ℝ) : ‖mollify m n s‖ ≤ 3 * K := by
  have h := ContDiffBump.dist_normed_convolution_le
    (φ := PDEResLib.bumpOfRadius ℝ (1 / ((n : ℝ) + 1))) (μ := volume) (x₀ := s)
    (ε := 2 * K) hm.aestronglyMeasurable fun x _ => by
      rw [dist_eq_norm]
      linarith [norm_sub_le (m x) (m s), hmK x, hmK s]
  rw [dist_eq_norm] at h
  calc ‖mollify m n s‖ = ‖(mollify m n s - m s) + m s‖ := by rw [sub_add_cancel]
    _ ≤ ‖mollify m n s - m s‖ + ‖m s‖ := norm_add_le _ _
    _ ≤ 2 * K + K := add_le_add h (hmK s)
    _ = 3 * K := by ring

theorem mollify_eq_zero {m : ℝ → E} {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (n : ℕ)
    {s : ℝ} (hs : s ∉ Icc (a' - 1) (b' + 1)) : mollify m n s = 0 := by
  have h0 : m s = 0 := hm0 s fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [mollify, ContDiffBump.normed_convolution_eq_right, h0]
  intro x hx
  rw [h0]
  refine hm0 x fun h => hs ?_
  rw [Metric.mem_ball, PDEResLib.bumpOfRadius_rOut (by positivity), Real.dist_eq] at hx
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have := abs_lt.1 (hx.trans_le this)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem tendsto_mollify {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) :
    ∀ᵐ s, Tendsto (fun n => mollify m n s) atTop (𝓝 (m s)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun n : ℕ => PDEResLib.bumpOfRadius ℝ (1 / ((n : ℝ) + 1))) (K := 2)
    ?_ (Eventually.of_forall fun n => ?_)
    (integrable_of_bounded_support hm hmK hm0).locallyIntegrable
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n =>
      (PDEResLib.bumpOfRadius_rOut (by positivity)).symm
  · exact (PDEResLib.bumpOfRadius_rOut_eq_two_mul_rIn _).le

/-- `∫ ‖ρₙ ∗ m − m‖ → 0`. -/
theorem tendsto_integral_norm_mollify_sub {m : ℝ → E} (hm : Measurable m) {K : ℝ}
    (hmK : ∀ s, ‖m s‖ ≤ K) {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) :
    Tendsto (fun n => ∫ σ, ‖mollify m n σ - m σ‖) atTop (𝓝 0) := by
  have hbd : ∀ n, ∀ᵐ σ, ‖‖mollify m n σ - m σ‖‖ ≤
      (Icc (a' - 1) (b' + 1)).indicator (fun _ => 4 * K) σ := fun n => ae_of_all _ fun σ => by
    rw [Real.norm_eq_abs, abs_norm]
    by_cases hσ : σ ∈ Icc (a' - 1) (b' + 1)
    · rw [indicator_of_mem hσ]
      calc ‖mollify m n σ - m σ‖ ≤ ‖mollify m n σ‖ + ‖m σ‖ := norm_sub_le _ _
        _ ≤ 3 * K + K := add_le_add (norm_mollify_le hm hmK n σ) (hmK σ)
        _ = 4 * K := by ring
    · rw [indicator_of_notMem hσ, mollify_eq_zero hm0 n hσ,
        hm0 σ fun h => hσ ⟨by linarith [h.1], by linarith [h.2]⟩]
      simp
  have hconv : ∀ᵐ σ, Tendsto (fun n => ‖mollify m n σ - m σ‖) atTop (𝓝 ((fun _ => (0 : ℝ)) σ)) := by
    filter_upwards [tendsto_mollify hm hmK hm0] with σ hσ
    simpa using (tendsto_sub_nhds_zero_iff.2 hσ).norm
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n σ => ‖mollify m n σ - m σ‖) (f := fun _ => (0 : ℝ))
    ((Icc (a' - 1) (b' + 1)).indicator fun _ => 4 * K)
    (fun n => ((continuous_mollify hm hmK hm0 n).measurable.sub hm).norm.aestronglyMeasurable)
    ((integrableOn_const (μ := volume) (by simp)).integrable_indicator measurableSet_Icc) hbd hconv
  simpa using h

theorem integrable_mollify {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (n : ℕ) : Integrable (mollify m n) :=
  integrable_of_bounded_support (continuous_mollify hm hmK hm0 n).measurable
    (norm_mollify_le hm hmK n) (a' := a' - 1) (b' := b' + 1) (fun s hs => mollify_eq_zero hm0 n hs)

/-! ### Primitives -/

/-- The primitive `X₀ + ∫_c^s f`. -/
def primitive (X₀ : E) (c : ℝ) (f : ℝ → E) (s : ℝ) : E := X₀ + ∫ σ in c..s, f σ

theorem hasDerivAt_primitive {f : ℝ → E} (hf : Continuous f) (X₀ : E) (c s : ℝ) :
    HasDerivAt (primitive X₀ c f) (f s) s := by
  have := intervalIntegral.integral_hasDerivAt_right (f := f) (a := c) (b := s)
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact (this.const_add X₀)

theorem deriv_primitive {f : ℝ → E} (hf : Continuous f) (X₀ : E) (c : ℝ) :
    deriv (primitive X₀ c f) = f :=
  funext fun s => (hasDerivAt_primitive hf X₀ c s).deriv

theorem contDiff_primitive {f : ℝ → E} (hf : ContDiff ℝ 2 f) (X₀ : E) (c : ℝ) :
    ContDiff ℝ 2 (primitive X₀ c f) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_primitive hf.continuous X₀ c s).differentiableAt, by simp, ?_⟩
  rw [deriv_primitive hf.continuous]
  exact hf.of_le (by norm_num)

theorem continuous_primitive {f : ℝ → E} (hf : Integrable f) (X₀ : E) (c : ℝ) :
    Continuous (primitive X₀ c f) :=
  continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) c)

/-- `‖∫_c^s f‖ ≤ ∫ ‖f‖`. -/
theorem norm_intervalIntegral_le {f : ℝ → E} (hf : Integrable f) (c s : ℝ) :
    ‖∫ σ in c..s, f σ‖ ≤ ∫ σ, ‖f σ‖ := by
  have key : ∀ a b, a ≤ b → ‖∫ σ in a..b, f σ‖ ≤ ∫ σ, ‖f σ‖ := fun a b hab =>
    (intervalIntegral.norm_integral_le_integral_norm hab).trans (by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _))
  rcases le_total c s with h | h
  · exact key c s h
  · rw [intervalIntegral.integral_symm, norm_neg]; exact key s c h

/-- The integral of `m` over an interval on which it vanishes a.e. -/
theorem intervalIntegral_eq_zero_of_eq_zero {m : ℝ → E} {a' b' : ℝ}
    (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) {c s : ℝ} (h : ∀ x ∈ uIoc c s, x ≠ a' → x ∉ Icc a' b') :
    ∫ σ in c..s, m σ = 0 := by
  rw [← intervalIntegral.integral_zero (a := c) (b := s) (μ := volume)]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ a' := by
    rw [ae_iff]
    simpa using (Real.volume_singleton (a := a'))
  filter_upwards [hne] with x hx hxI
  exact hm0 x (h x hxI hx)

/-- The Lipschitz frame is constant before `a'` and after `b'`. -/
theorem primitive_eq_of_le {m : ℝ → E} {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0)
    (X₀ : E) {s : ℝ} (hs : s ≤ a') : primitive X₀ a' m s = X₀ := by
  simp only [primitive]
  rw [intervalIntegral_eq_zero_of_eq_zero hm0, add_zero]
  intro x hx hxa
  rw [uIoc_of_ge hs] at hx
  exact fun h => hxa (le_antisymm hx.2 h.1)

theorem primitive_eq_of_ge {m : ℝ → E} (hm : Integrable m) {a' b' : ℝ}
    (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (X₀ : E) {s : ℝ} (hs : b' ≤ s) :
    primitive X₀ a' m s = primitive X₀ a' m b' := by
  simp only [primitive]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b') hm.intervalIntegrable
    hm.intervalIntegrable, intervalIntegral_eq_zero_of_eq_zero hm0 (c := b') (s := s), add_zero]
  intro x hx _
  rw [uIoc_of_le hs] at hx
  exact fun h => absurd hx.1 (not_lt.2 h.2)

/-- `Yₙ − X = ∫_{a'−1}^s (ρₙ ∗ m − m)`. -/
theorem primitive_mollify_sub {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {a' b' : ℝ} (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (X₀ : E) (n : ℕ) (s : ℝ) :
    primitive X₀ (a' - 1) (mollify m n) s - primitive X₀ a' m s =
      ∫ σ in (a' - 1)..s, (mollify m n σ - m σ) := by
  have hmi := integrable_of_bounded_support hm hmK hm0
  have h1 : ∫ σ in a'..s, m σ = ∫ σ in (a' - 1)..s, m σ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := a' - 1) (b := a') (c := s)
      hmi.intervalIntegrable hmi.intervalIntegrable,
      intervalIntegral_eq_zero_of_eq_zero hm0 (c := a' - 1) (s := a'), zero_add]
    intro x hx hxa
    rw [uIoc_of_le (by linarith)] at hx
    exact fun h => hxa (le_antisymm hx.2 h.1)
  simp only [primitive]
  rw [h1, intervalIntegral.integral_sub ((continuous_mollify hm hmK hm0 n).intervalIntegrable _ _)
    hmi.intervalIntegrable]
  abel

/-! ### A.e. statements under affine maps of `ℝᴺ` -/

theorem ae_comp_affine {r : ℝ} (hr : r ≠ 0) (c : E) {p : E → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ y, p (c + r • y) := by
  have hq : Measure.QuasiMeasurePreserving (fun y : E => c + r • y) volume volume := by
    refine (measurePreserving_add_left volume c).quasiMeasurePreserving.comp ⟨by fun_prop, ?_⟩
    rw [Measure.map_addHaar_smul volume hr]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae h

/-! ### The main lemma -/

set_option maxHeartbeats 4000000 in
/-- **The energy inequalities in a Lipschitz moving frame.** -/
theorem localEnergyDrift_reframe {θ : ℝ → E → ℝ} {v : ℝ → E → E} {a b R : ℝ}
    (h : LocalEnergyDrift θ v a b R) (hθm : Measurable (Function.uncurry θ)) {M : ℝ}
    (hθb : ∀ t, ∀ᵐ x, |θ t x| ≤ M) (hvm : Measurable (Function.uncurry v)) {C₁ : ℝ}
    (hv : ∀ t, ∫⁻ x in BMO.cube 0 R, ‖v t x‖ₑ ≤ ENNReal.ofReal C₁) {t₀ r a' b' R' : ℝ}
    (hr : 0 < r) (hab : a' ≤ b') (ha : a ≤ t₀ + r * a') (hb : t₀ + r * b' ≤ b)
    (hR : r * (R' + 1) ≤ R) {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    (hm0 : ∀ s, s ∉ Icc a' b' → m s = 0) (X₀ : E)
    (hbox : ∀ s ∈ Icc a' b', ∀ i, |primitive X₀ a' m s i| + r * (R' + 1) ≤ R) :
    LocalEnergyDrift (reframe t₀ r (primitive X₀ a' m) θ)
      (reframeDrift t₀ r (primitive X₀ a' m) m v) a' b' R' := by
  have hmi := integrable_of_bounded_support hm hmK hm0
  have hK : 0 ≤ K := (norm_nonneg _).trans (hmK 0)
  set X := primitive X₀ a' m with hXdef
  have hXc : Continuous X := continuous_primitive hmi X₀ a'
  -- the box condition for all times
  have hbox' : ∀ s, ∀ i, |X s i| + r * (R' + 1) ≤ R := fun s i => by
    rcases le_or_gt s a' with hs | hs
    · have e : X s = X a' := by
        rw [hXdef, primitive_eq_of_le hm0 X₀ hs, primitive_eq_of_le hm0 X₀ le_rfl]
      rw [e]; exact hbox a' ⟨le_rfl, hab⟩ i
    rcases le_or_gt s b' with hs' | hs'
    · exact hbox s ⟨hs.le, hs'⟩ i
    · have e : X s = X b' := by rw [hXdef, primitive_eq_of_ge hmi hm0 X₀ hs'.le]
      rw [e]; exact hbox b' ⟨hab, le_rfl⟩ i
  have hRR : r * R' ≤ R := by nlinarith
  have hcube : ∀ s, ∀ y ∈ BMO.cube (0 : E) (R' + 1), X s + r • y ∈ BMO.cube 0 R := fun s y hy => by
    rw [mem_cube_zero_iff] at hy ⊢
    intro i
    have := hbox' s i
    have hyi := hy i
    calc |(X s + r • y) i| = |X s i + r * y i| := by simp
      _ ≤ |X s i| + |r * y i| := abs_add_le _ _
      _ = |X s i| + r * |y i| := by rw [abs_mul, abs_of_pos hr]
      _ < |X s i| + r * (R' + 1) := by nlinarith
      _ ≤ R := this
  -- the mollified frames
  set g : ℕ → ℝ → E := fun n => mollify m n with hg
  set Y : ℕ → ℝ → E := fun n => primitive X₀ (a' - 1) (g n) with hY
  set ε : ℕ → ℝ := fun n => ∫ σ, ‖g n σ - m σ‖ with hε
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_integral_norm_mollify_sub hm hmK hm0
  have hYX : ∀ n s, ‖Y n s - X s‖ ≤ ε n := fun n s => by
    rw [hY, hXdef, primitive_mollify_sub hm hmK hm0 X₀ n s]
    exact norm_intervalIntegral_le ((integrable_mollify hm hmK hm0 n).sub hmi) _ _
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n ≥ n₀, ε n ≤ r :=
    eventually_atTop.1 (hεt.eventually (eventually_le_nhds hr))
  have hgc : ∀ n, Continuous (g n) := continuous_mollify hm hmK hm0
  have hgC : ∀ n, ContDiff ℝ 2 (g n) := contDiff_mollify hm hmK hm0
  have hYC : ∀ n, ContDiff ℝ 2 (Y n) := fun n => contDiff_primitive (hgC n) X₀ _
  have hYd : ∀ n, deriv (Y n) = g n := fun n => deriv_primitive (hgc n) X₀ _
  have hYc : ∀ n, Continuous (Y n) := fun n =>
    continuous_primitive (integrable_mollify hm hmK hm0 n) X₀ _
  have hYbox : ∀ n ≥ n₀, ∀ s, ∀ i, |Y n s i| + r * R' ≤ R := fun n hn s i => by
    have h1 := hbox' s i
    have h2 : |(Y n s - X s) i| ≤ ε n := (PiLp.norm_apply_le _ i).trans (hYX n s)
    rw [PiLp.sub_apply] at h2
    have h3 := hn₀ n hn
    have h4 : |Y n s i| ≤ |X s i| + |Y n s i - X s i| := by
      calc |Y n s i| = |X s i + (Y n s i - X s i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith
  rw [localEnergyDrift_iff]
  intro k η hη hηbox
  have hineq : ∀ n, ∀ᵐ s₁ ∂(volume.restrict (Ioo a' b')), ∀ s₂, s₁ < s₂ → s₂ ≤ b' →
      ShiftedIneq (reframe t₀ r X θ) (fun s y => v (t₀ + r * s) (X s + r • y)) η
        (fun s => r⁻¹ • (Y (n + n₀) s - X s)) (g (n + n₀)) r k s₁ s₂ := fun n => by
    have := frame_shiftedIneq h hr ha hb hRR X (hYC (n + n₀)) (hYbox (n + n₀) (by omega)) k hη hηbox
    rwa [hYd] at this
  have hV₀ : ∀ s, ∫⁻ y in BMO.cube 0 (R' + 1), ‖v (t₀ + r * s) (X s + r • y)‖ₑ ≤
      ENNReal.ofReal ((r ^ N)⁻¹ * C₁) := fun s => by
    set f : E → ℝ≥0∞ := fun x => ‖v (t₀ + r * s) x‖ₑ with hf
    have hrN : (0 : ℝ) < r ^ N := by positivity
    calc ∫⁻ y in BMO.cube 0 (R' + 1), f (X s + r • y)
        ≤ ∫⁻ y, (BMO.cube 0 R).indicator f (X s + r • y) := by
          rw [← lintegral_indicator (BMO.measurableSet_cube _ _)]
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ BMO.cube (0 : E) (R' + 1)
          · rw [indicator_of_mem hy, indicator_of_mem (hcube s y hy)]
          · rw [indicator_of_notMem hy]; exact zero_le'
      _ = (ENNReal.ofReal (r ^ N))⁻¹ * ∫⁻ x, (BMO.cube 0 R).indicator f x := by
          rw [lintegral_E_affine hr (X s) ((BMO.cube 0 R).indicator f), ← mul_assoc,
            ENNReal.inv_mul_cancel (by simp [hrN]) ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (r ^ N))⁻¹ * ENNReal.ofReal C₁ := by
          rw [lintegral_indicator (BMO.measurableSet_cube _ _)]; gcongr; exact hv _
      _ = ENNReal.ofReal ((r ^ N)⁻¹ * C₁) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hrN]
  have hK3 : ∀ s, ‖m s‖ ≤ 3 * K := fun s => (hmK s).trans (by linarith)
  have hd1 : ∀ n s, ‖r⁻¹ • (Y (n + n₀) s - X s)‖ ≤ 1 := fun n s => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    calc r⁻¹ * ‖Y (n + n₀) s - X s‖ ≤ r⁻¹ * r := by
          gcongr; exact (hYX _ s).trans (hn₀ _ (by omega))
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hd0 : ∀ s, Tendsto (fun n => r⁻¹ • (Y (n + n₀) s - X s)) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm (a := fun n => r⁻¹ * ε (n + n₀)) (fun n => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
      gcongr; exact hYX _ s
    · simpa using (hεt.comp (tendsto_add_atTop_nat n₀)).const_mul r⁻¹
  have hV₀m : Measurable (Function.uncurry fun s y => v (t₀ + r * s) (X s + r • y)) :=
    hvm.comp ((measurable_const.add (measurable_fst.const_mul r)).prodMk
      ((hXc.measurable.comp measurable_fst).add (measurable_snd.const_smul r)))
  have key := driftIneqAt_of_shiftedIneq (Θ := reframe t₀ r X θ)
    (V₀ := fun s y => v (t₀ + r * s) (X s + r • y)) (m := m) (g := fun n => g (n + n₀))
    (d := fun n s => r⁻¹ • (Y (n + n₀) s - X s)) (r := r) (a' := a') (b' := b') (k := k) (η := η)
    (R' := R') (C₂ := (r ^ N)⁻¹ * C₁) (K := 3 * K) (M := M)
    (measurable_reframe hXc.measurable hθm)
    (fun s => ae_comp_affine hr.ne' (X s) (hθb (t₀ + r * s))) hV₀m hV₀ hm hK3
    (fun n => (hgc _).measurable) (fun n s => norm_mollify_le hm hmK _ s)
    ((tendsto_mollify hm hmK hm0).mono fun s hs => (tendsto_add_atTop_iff_nat n₀).2 hs)
    (fun n => ((hYc (n + n₀)).sub hXc).const_smul r⁻¹) hd1 hd0 hr hη hηbox hineq
  exact key

end CaffarelliVasseur2010
