import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscSobolev
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscTrace
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscLemma6

/-!
# Lemma 8: the ingredients

The data of Lemma 8 (`L8Data`): `θ` (measurable, `L²` in space, inequality (9) on `Q₄`), `a > 0`,
`c`, with `U = aθ* + c ≤ 2` on `Q*₄`; `u = aθ + c`, `U = affExt a c θ`.

* `cutG r r'` — the cutoff `Πᵢ b(xᵢ) · b(z)`, `b = bump1 r r'`: `1` on `[−r, r]^{N+1}`, supported in
  `[−r', r']^{N+1}`;
* `L8Data.u_le`, `L8Data.U_le` — `u ≤ 2` a.e. on `B₄`, `U ≤ 2` on `B*₄` (every `t ∈ (−4, 0]`);
* `L8Data.energy_step` — (9) at a level `K ≥ −1` with all right-hand terms bounded:
  `∫∫|∇(η(U−K)₊)|² + ∫η²(u(t₂)−K)₊² ≤ ∫η²(u(t₁)−K)₊² + 9 Φ₊ L² V (t₂ − t₁)`;
* `L8Data.dg_step` — **De Giorgi on the box `Ω`** (`dg_box` applied to `ψ(U)`, `ψ(s) = s + φ(−s)`,
  which has the level sets of `U` and `|∇ψ(U)| ≤ 1_{U>−1}|∇U|`);
* `L8Data.clean_bound` — **bulk to boundary** (`trace_le_bulk`): `∫_{B₃} u₊² ≤ (1 + 1/λ)(4|B| + |C|) + λ G`;
* `exists_region` — **boundary to bulk** (box barrier): `∫_{B₁} u₊² ≤ η₀ ⇒ U ≤ 1/2` on a fixed box `R`;
* `L8Data.prop_step` — **propagation in time** from a time `τ` where (9) holds.
-/

open MeasureTheory Filter Topology PDEResLib Real
open scoped ENNReal

open PDEResLib.Laplace (halfSpacePoissonConst isOpen_lt_snd poissonExtension
  poissonExtension_const_mul upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### The cutoff `cutG` -/

/-- `cutG r r' (x, z) = cubeCut r r' x · bump1 r r' z`. -/
def cutG (N : ℕ) (r r' : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) : ℝ :=
  cubeCut r r' (WithLp.ofLp p).1 * bump1 r r' (WithLp.ofLp p).2

theorem cutG_nonneg (r r' : ℝ) (p : P) : 0 ≤ cutG N r r' p :=
  mul_nonneg (cubeCut_nonneg _ _ _) (bump1_nonneg _ _ _)

theorem cutG_le_one (r r' : ℝ) (p : P) : cutG N r r' p ≤ 1 :=
  mul_le_one₀ (cubeCut_le_one _ _ _) (bump1_nonneg _ _ _) (bump1_le_one _ _ _)

theorem abs_cutG_le_one (r r' : ℝ) (p : P) : |cutG N r r' p| ≤ 1 := by
  rw [abs_of_nonneg (cutG_nonneg _ _ _)]; exact cutG_le_one _ _ _

theorem cutG_eq_one {r r' : ℝ} (hrr : r < r') {p : P} (hx : ∀ i, |(WithLp.ofLp p).1 i| ≤ r)
    (hz : |(WithLp.ofLp p).2| ≤ r) : cutG N r r' p = 1 := by
  rw [cutG, cubeCut_eq_one hrr hx, bump1_of_abs_le hrr hz, mul_one]

theorem cutG_pt_zero {r r' : ℝ} (hr : 0 ≤ r) (hrr : r < r') (x : E) :
    cutG N r r' (pt x 0) = cubeCut r r' x := by
  simp [cutG, pt, bump1_of_abs_le hrr (by simpa using hr : |(0 : ℝ)| ≤ r)]

theorem mem_of_cutG_ne_zero {r r' : ℝ} (hrr : r < r') {p : P} (h : cutG N r r' p ≠ 0) :
    (∀ i, |(WithLp.ofLp p).1 i| ≤ r') ∧ |(WithLp.ofLp p).2| ≤ r' := by
  refine ⟨fun i => le_of_not_gt fun hi => h ?_, le_of_not_gt fun hz => h ?_⟩
  · rw [cutG, cubeCut_eq_zero hrr hi.le, zero_mul]
  · rw [cutG, bump1_of_le_abs hrr hz.le, mul_zero]

theorem contDiff_cutG {r r' : ℝ} (hr : 0 < r) (hrr : r < r') : ContDiff ℝ 2 (cutG N r r') :=
  ((contDiff_cubeCut hr hrr).comp (fstL (N := N)).contDiff).mul
    ((contDiff_bump1 hr hrr).comp (sndL (N := N)).contDiff)

/-- The closed box `[−r', r']^{N+1}` is compact. -/
theorem isCompact_closedCube (r' : ℝ) :
    IsCompact {p : P | (∀ i, |(WithLp.ofLp p).1 i| ≤ r') ∧ |(WithLp.ofLp p).2| ≤ r'} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc2 : Continuous fun p : P => |(WithLp.ofLp p).2| := by fun_prop
    refine IsClosed.inter ?_ (isClosed_le hc2 continuous_const)
    have : {p : P | ∀ i, |(WithLp.ofLp p).1 i| ≤ r'} = ⋂ i, {p : P | |(WithLp.ofLp p).1 i| ≤ r'} := by
      ext; simp
    show IsClosed {p : P | ∀ i, |(WithLp.ofLp p).1 i| ≤ r'}
    rw [this]
    exact isClosed_iInter fun i => isClosed_le
      (by fun_prop : Continuous fun p : P => |(WithLp.ofLp p).1 i|) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(N * r' ^ 2 + r' ^ 2), fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖(WithLp.ofLp p).1‖ ^ 2 ≤ N * r' ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖(WithLp.ofLp p).1 i‖ ^ 2 ≤ ∑ _i : Fin N, r' ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, ← sq_abs r']
            exact pow_le_pow_left₀ (abs_nonneg _) ((hp.1 i).trans (le_abs_self r')) 2
        _ = N * r' ^ 2 := by simp
    have h2 : ‖(WithLp.ofLp p).2‖ ^ 2 ≤ r' ^ 2 := by
      rw [Real.norm_eq_abs, ← sq_abs r']
      exact pow_le_pow_left₀ (abs_nonneg _) (hp.2.trans (le_abs_self r')) 2
    rw [← Real.sqrt_sq (norm_nonneg p), WithLp.prod_norm_sq_eq_of_L2]
    exact Real.sqrt_le_sqrt (add_le_add h1 h2)

theorem tsupport_cutG_subset {r r' : ℝ} (hrr : r < r') :
    tsupport (cutG N r r') ⊆
      {p : P | (∀ i, |(WithLp.ofLp p).1 i| ≤ r') ∧ |(WithLp.ofLp p).2| ≤ r'} :=
  closure_minimal (fun p hp => mem_of_cutG_ne_zero hrr hp) (isCompact_closedCube r').isClosed

theorem isBoxCutoff_cutG {r r' R : ℝ} (hr : 0 < r) (hrr : r < r') (hR : r' < R) :
    IsBoxCutoff R (cutG N r r') := by
  refine ⟨contDiff_cutG hr hrr, (isCompact_closedCube r').of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cutG_subset hrr), fun p hp => ?_⟩
  obtain ⟨hx, hz⟩ := tsupport_cutG_subset hrr hp
  exact ⟨mem_cube_zero_iff.2 fun i => (hx i).trans_lt hR, hz.trans_lt hR⟩

/-- A box cutoff has a bounded gradient. -/
theorem exists_fderiv_bound {R : ℝ} {η : P → ℝ} (hη : IsBoxCutoff R η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p, ‖fderiv ℝ η p‖ ≤ L := by
  obtain ⟨C, hC⟩ := (hη.1.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (hη.2.1.fderiv (𝕜 := ℝ))
  exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩

/-- `cutG r r' = 1` near every point of the open cube `(−r, r)^{N+1}`. -/
theorem eventually_cutG_eq_one {r r' : ℝ} (hrr : r < r') {p : P}
    (hx : ∀ i, |(WithLp.ofLp p).1 i| < r) (hz : |(WithLp.ofLp p).2| < r) :
    ∀ᶠ q in 𝓝 p, cutG N r r' q = 1 := by
  have ho : IsOpen {q : P | (∀ i, |(WithLp.ofLp q).1 i| < r) ∧ |(WithLp.ofLp q).2| < r} := by
    refine IsOpen.inter ?_ (isOpen_lt (by fun_prop : Continuous fun q : P => |(WithLp.ofLp q).2|)
      continuous_const)
    have : {q : P | ∀ i, |(WithLp.ofLp q).1 i| < r} = ⋂ i, {q : P | |(WithLp.ofLp q).1 i| < r} := by
      ext; simp
    show IsOpen {q : P | ∀ i, |(WithLp.ofLp q).1 i| < r}
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (by fun_prop : Continuous fun q : P => |(WithLp.ofLp q).1 i|) continuous_const
  filter_upwards [ho.mem_nhds ⟨hx, hz⟩] with q hq
  exact cutG_eq_one hrr (fun i => (hq.1 i).le) hq.2.le

/-- Where `η = 1` near `p`: `|∇(η (F − K)₊)|²(p) = 1_{F>K} |∇F(p)|²`. -/
theorem truncGradSq_of_eventually_one {η F : P → ℝ} {K : ℝ} {p : P} (h : ∀ᶠ q in 𝓝 p, η q = 1) :
    truncGradSq η F K p = gradPart F K p := by
  have h1 : η p = 1 := h.self_of_nhds
  have h2 : fderiv ℝ η p = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (h : η =ᶠ[𝓝 p] fun _ => (1 : ℝ))]; simp
  unfold truncGradSq gradPart
  rw [h2, h1, smul_zero, zero_add]
  split_ifs <;> simp

/-! ### The data of Lemma 8 -/

/-- The hypotheses of Lemma 8 (except the measure conditions) for `u = aθ + c`. -/
structure L8Data (N : ℕ) (Φ : ℝ) where
  a : ℝ
  c : ℝ
  θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ
  ha : 0 < a
  hθm : Measurable (Function.uncurry θ)
  hL2 : ∀ t, MemLp (θ t) 2
  hE : LocalEnergy Φ θ (-4) 0 4
  hle : ∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2

variable {Φ : ℝ}

namespace L8Data

variable (D : L8Data N Φ)

/-- `u = aθ + c`. -/
abbrev u : ℝ → E → ℝ := aff D.a D.c D.θ

/-- `U = aθ* + c`. -/
abbrev U : ℝ → P → ℝ := affExt D.a D.c D.θ

theorem measurable_θt (t : ℝ) : Measurable (D.θ t) :=
  D.hθm.comp (measurable_const.prodMk measurable_id)

theorem measurable_Ut (t : ℝ) : Measurable (D.U t) :=
  ((measurable_poissonExt_of_measurable (D.measurable_θt t)).const_mul _).add_const _

theorem measurable_U : Measurable (Function.uncurry D.U) := measurable_affExt D.hθm

theorem measurable_u : Measurable (Function.uncurry D.u) := measurable_aff D.hθm

theorem energy : LocalEnergyExt Φ D.u D.U (-4) 0 4 := D.hE.affine D.ha

theorem contDiffOn_U (t : ℝ) : ContDiffOn ℝ 1 (D.U t) (upperHalfSpace E) :=
  contDiffOn_affine_poissonExt (D.hL2 t) D.a D.c

/-- `U ≤ 2` on `B*₄` at every `t ∈ (−4, 0]`. -/
theorem U_le {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) {p : P} (hp : p ∈ openBox N 4 4) :
    D.U t p ≤ 2 :=
  D.hle (t, p) ⟨ht, ⟨hp.1, by rw [abs_of_pos hp.2.1]; exact hp.2.2⟩, hp.2.1⟩

/-- `u ≤ 2` a.e. on `B₄` at every `t ∈ (−4, 0]`. -/
theorem u_le {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) :
    ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) 4)), D.u t x ≤ 2 := by
  have h := ae_le_of_poissonExt_le (D.hL2 t) (BMO.measurableSet_cube (0 : E) 4) (h := 4)
    (M := (2 - D.c) / D.a) (by norm_num) fun x hx z hz0 hz4 => by
      rw [le_div_iff₀ D.ha]
      have := D.U_le ht (p := pt x z) ⟨hx, hz0, hz4⟩
      change D.a * poissonExtension (D.θ t) (pt x z) + D.c ≤ 2 at this
      linarith
  filter_upwards [h] with x hx
  have : D.a * D.θ t x ≤ 2 - D.c := by rwa [le_div_iff₀ D.ha, mul_comm] at hx
  simp only [aff]; linarith

theorem u_le' {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) :
    ∀ᵐ x, x ∈ BMO.cube (0 : E) 4 → D.u t x ≤ 2 :=
  (ae_restrict_iff' (BMO.measurableSet_cube 0 4)).1 (D.u_le ht)

end L8Data

/-! ### The energy inequality with bounded right-hand side -/

/-- `|B₄| + |B*₄|`. -/
def Vtot (N : ℕ) : ℝ :=
  (volume (BMO.cube (0 : EuclideanSpace ℝ (Fin N)) 4)).toReal + (volume (openBox N 4 4)).toReal

theorem volume_openBox (ρ h : ℝ) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) :
    volume (openBox N ρ h) = ENNReal.ofReal ((2 * ρ) ^ N * h) := by
  have := lintegral_openBox (N := N) (f := fun _ => (1 : ℝ≥0∞)) measurable_const ρ h
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    one_mul, Real.volume_Ioo, sub_zero] at this
  rw [this, BMO.volume_cube _ hρ, ← ENNReal.ofReal_mul hh, mul_comm]

theorem volume_cube_ne_top' (ρ : ℝ) : volume (BMO.cube (0 : E) ρ) ≠ ⊤ :=
  BMO.volume_cube_ne_top 0 ρ

theorem volume_openBox_ne_top (ρ h : ℝ) : volume (openBox N ρ h) ≠ ⊤ :=
  (isBounded_openBox ρ h).measure_lt_top.ne

theorem Vtot_nonneg : 0 ≤ Vtot N := by unfold Vtot; positivity

namespace L8Data

variable (D : L8Data N Φ)

/-- The boundary term of (9) is at most `9 |B₄|` (`u ≤ 2`, `K ≥ −1`). -/
theorem bot_bound {η : P → ℝ} (hη : IsBoxCutoff 4 η) (hη1 : ∀ p, |η p| ≤ 1) {K : ℝ} (hK : -1 ≤ K)
    {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) :
    ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (D.u t x - K) 0 ^ 2) ≤
      ENNReal.ofReal (9 * (volume (BMO.cube (0 : E) 4)).toReal) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (volume_cube_ne_top' 4),
    ← lintegral_indicator_const (BMO.measurableSet_cube 0 4)]
  refine lintegral_mono_ae ?_
  filter_upwards [D.u_le' ht] with x hx
  by_cases hxc : x ∈ BMO.cube (0 : E) 4
  · rw [Set.indicator_of_mem hxc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu := hx hxc
    have h1 : η (pt x 0) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hη1 _)
    have h2 : max (D.u t x - K) 0 ^ 2 ≤ 9 := by
      have h3 : max (D.u t x - K) 0 ≤ 3 := max_le (by linarith) (by norm_num)
      nlinarith [le_max_right (D.u t x - K) 0]
    nlinarith [sq_nonneg (η (pt x 0)), sq_nonneg (max (D.u t x - K) 0)]
  · rw [Set.indicator_of_notMem hxc]
    have : η (pt x 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => hxc (hη.2.2 h).1
    simp [this]

/-- (9) from `t₁` with the right-hand side bounded (the conclusion of `energy_step`). -/
def EnergyFrom (η : P → ℝ) (K L t₁ : ℝ) : Prop :=
  ∀ t₂ : ℝ, t₁ < t₂ → t₂ ≤ 0 →
    (∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (D.U t) K p)) +
      ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (D.u t₂ x - K) 0 ^ 2) ≤
    (∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (D.u t₁ x - K) 0 ^ 2)) +
      ENNReal.ofReal (max Φ 0 * (9 * L ^ 2 * Vtot N) * (t₂ - t₁))

/-- **(9) with bounded right-hand side**, at a level `K ≥ −1`: the gradient terms are bounded
using `u, U ≤ 2` and `‖∇η‖ ≤ L`. -/
theorem energy_step {η : P → ℝ} (hη : IsBoxCutoff 4 η) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ p, ‖fderiv ℝ η p‖ ≤ L) {K : ℝ} (hK : -1 ≤ K) :
    ∀ᵐ t₁ ∂(volume.restrict (Set.Ioo (-4 : ℝ) 0)), D.EnergyFrom η K L t₁ := by
  filter_upwards [D.energy K η hη, ae_restrict_mem measurableSet_Ioo] with t₁ h ht₁ t₂ h12 h2
  refine (h t₂ h12 h2).trans (add_le_add le_rfl ?_)
  have hJ : Set.Ioc t₁ t₂ ⊆ Set.Ioc (-4 : ℝ) 0 := Set.Ioc_subset_Ioc ht₁.1.le h2
  set Vc := (volume (BMO.cube (0 : E) 4)).toReal
  set Vb := (volume (openBox N 4 4)).toReal
  have h9 : ∀ s : ℝ, s ≤ 2 → max (s - K) 0 ^ 2 ≤ 9 := fun s hs => by
    have h3 : max (s - K) 0 ≤ 3 := max_le (by linarith) (by norm_num)
    nlinarith [le_max_right (s - K) 0]
  have hL2 : ∀ p, ‖fderiv ℝ η p‖ ^ 2 ≤ L ^ 2 := fun p => pow_le_pow_left₀ (norm_nonneg _) (hL p) 2
  -- the boundary gradient term
  have hbc : ∀ t ∈ Set.Ioc t₁ t₂, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 *
      max (D.u t x - K) 0 ^ 2) ≤ ENNReal.ofReal (9 * L ^ 2 * Vc) := by
    intro t ht
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (volume_cube_ne_top' 4),
      ← lintegral_indicator_const (BMO.measurableSet_cube 0 4)]
    refine lintegral_mono_ae ?_
    filter_upwards [D.u_le' (hJ ht)] with x hx
    by_cases hxc : x ∈ BMO.cube (0 : E) 4
    · rw [Set.indicator_of_mem hxc]
      refine ENNReal.ofReal_le_ofReal ?_
      have := h9 _ (hx hxc)
      nlinarith [hL2 (pt x 0), sq_nonneg ‖fderiv ℝ η (pt x 0)‖, sq_nonneg (max (D.u t x - K) 0)]
    · rw [Set.indicator_of_notMem hxc]
      have : fderiv ℝ η (pt x 0) = 0 := fderiv_of_notMem_tsupport ℝ fun h => hxc (hη.2.2 h).1
      simp [this]
  -- the bulk cutoff term
  have hcut : ∀ t ∈ Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E, ENNReal.ofReal
      (cutoffGradSq η (D.U t) K p) ≤ ENNReal.ofReal (9 * L ^ 2 * Vb) := by
    intro t ht
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (volume_openBox_ne_top 4 4),
      ← lintegral_indicator_const (isOpen_openBox 4 4).measurableSet]
    refine (setLIntegral_mono' (isOpen_lt_snd 0).measurableSet fun p hp => ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hz : 0 < (WithLp.ofLp p).2 := hp
    by_cases hpb : p ∈ box (N := N) 4
    · have hpo : p ∈ openBox N 4 4 := ⟨hpb.1, hz, by have := hpb.2; rwa [abs_of_pos hz] at this⟩
      rw [Set.indicator_of_mem hpo]
      refine ENNReal.ofReal_le_ofReal ?_
      have := h9 _ (D.U_le (hJ ht) hpo)
      unfold cutoffGradSq
      nlinarith [hL2 p, sq_nonneg ‖fderiv ℝ η p‖, sq_nonneg (max (D.U t p - K) 0)]
    · have : fderiv ℝ η p = 0 := fderiv_of_notMem_tsupport ℝ fun h => hpb (hη.2.2 h)
      simp [cutoffGradSq, this]
  have hvol : volume (Set.Ioc t₁ t₂) = ENNReal.ofReal (t₂ - t₁) := Real.volume_Ioc
  have e1 := setLIntegral_mono' (μ := volume) measurableSet_Ioc hbc
  have e2 := setLIntegral_mono' (μ := volume) measurableSet_Ioc hcut
  rw [setLIntegral_const, hvol] at e1 e2
  have hΦ : ENNReal.ofReal Φ ≤ ENNReal.ofReal (max Φ 0) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hd : 0 ≤ t₂ - t₁ := by linarith
  calc ENNReal.ofReal Φ * ((∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 *
          max (D.u t x - K) 0 ^ 2)) + ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (cutoffGradSq η (D.U t) K p))
      ≤ ENNReal.ofReal (max Φ 0) * (ENNReal.ofReal (9 * L ^ 2 * Vc) * ENNReal.ofReal (t₂ - t₁) +
          ENNReal.ofReal (9 * L ^ 2 * Vb) * ENNReal.ofReal (t₂ - t₁)) := by gcongr
    _ = ENNReal.ofReal (max Φ 0 * (9 * L ^ 2 * Vtot N) * (t₂ - t₁)) := by
        have hVc : 0 ≤ Vc := ENNReal.toReal_nonneg
        have hVb : 0 ≤ Vb := ENNReal.toReal_nonneg
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
        congr 1; simp only [Vtot, Vc, Vb]; ring

end L8Data

/-! ### The De Giorgi box `Ω` -/

/-- The radius `r = 4 − 1/(2(N+1))` of `Ω = (−r, r)ᴺ × (0, r)`; `|Ω| ≥ (7/8)|B*₄|`. -/
def rΩ (N : ℕ) : ℝ := 4 - 1 / (2 * ((N : ℝ) + 1))

/-- The outer radius of the energy cutoff. -/
def rE (N : ℕ) : ℝ := (rΩ N + 4) / 2

theorem rΩ_ge : 7 / 2 ≤ rΩ N := by
  unfold rΩ
  have : 1 / (2 * ((N : ℝ) + 1)) ≤ 1 / 2 := by
    gcongr; linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith

theorem rΩ_lt : rΩ N < 4 := by
  unfold rΩ
  have : 0 < 1 / (2 * ((N : ℝ) + 1)) := by positivity
  linarith

theorem rΩ_lt_rE : rΩ N < rE N := by unfold rE; linarith [rΩ_lt (N := N)]

theorem rE_lt : rE N < 4 := by unfold rE; linarith [rΩ_lt (N := N)]

/-- The energy cutoff `η_E = 1` on `[−r, r]^{N+1}`. -/
def ηE (N : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ := cutG N (rΩ N) (rE N)

theorem isBoxCutoff_ηE : IsBoxCutoff 4 (ηE N) :=
  isBoxCutoff_cutG (by linarith [rΩ_ge (N := N)]) rΩ_lt_rE rE_lt

/-- The box `Ω`. -/
abbrev Ωb (N : ℕ) : Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)) := openBox N (rΩ N) (rΩ N)

theorem Ωb_subset : Ωb N ⊆ openBox N 4 4 := fun p hp =>
  ⟨BMO.cube_mono 0 rΩ_lt.le hp.1, hp.2.1, hp.2.2.trans rΩ_lt⟩

theorem eventually_ηE_eq_one {p : P} (hp : p ∈ Ωb N) : ∀ᶠ q in 𝓝 p, ηE N q = 1 :=
  eventually_cutG_eq_one rΩ_lt_rE (fun i => mem_cube_zero_iff.1 hp.1 i)
    (by rw [abs_of_pos hp.2.1]; exact hp.2.2)

/-- `truncGradSq η_E U (−1) = 1_{U>−1} |∇U|²` on `Ω`. -/
theorem truncGradSq_ηE {F : P → ℝ} {p : P} (hp : p ∈ Ωb N) :
    truncGradSq (ηE N) F (-1) p = gradPart F (-1) p :=
  truncGradSq_of_eventually_one (eventually_ηE_eq_one hp)

theorem gradPart_mono {F : P → ℝ} {k k' : ℝ} (hk : k' ≤ k) (p : P) :
    gradPart F k p ≤ gradPart F k' p := by
  unfold gradPart
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | exact absurd (hk.trans_lt h1) h2

namespace L8Data

variable (D : L8Data N Φ)

/-- The energy slice `G(t) = ∫_{z>0} |∇(η_E (U(t) + 1)₊)|²`. -/
def Gs (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq (ηE N) (D.U t) (-1) p)

/-- `A(t) = {U ≤ 0} ∩ Ω`, `B(t) = {U ≥ 1} ∩ Ω`, `C(t) = {0 < U < 1} ∩ Ω`. -/
def sA (t : ℝ) : Set P := {p | p ∈ Ωb N ∧ D.U t p ≤ 0}
def sB (t : ℝ) : Set P := {p | p ∈ Ωb N ∧ 1 ≤ D.U t p}
def sC (t : ℝ) : Set P := {p | p ∈ Ωb N ∧ 0 < D.U t p ∧ D.U t p < 1}

theorem measurableSet_sB (t : ℝ) : MeasurableSet (D.sB t) :=
  (isOpen_openBox _ _).measurableSet.inter (measurableSet_le measurable_const (D.measurable_Ut t))

theorem measurableSet_sC (t : ℝ) : MeasurableSet (D.sC t) :=
  (isOpen_openBox _ _).measurableSet.inter ((measurableSet_lt measurable_const (D.measurable_Ut t)).inter
    (measurableSet_lt (D.measurable_Ut t) measurable_const))

theorem volume_sB_le (t : ℝ) : volume (D.sB t) ≤ volume (openBox N 4 4) :=
  measure_mono fun p hp => Ωb_subset hp.1

end L8Data

/-! ### `ψ(s) = s + φ(−s)`: a bounded `C¹` function with the level sets of `s` -/

/-- `ψ(s) = s + softPos(−s)`: `= s` for `s ≥ 0`, in `[−1, 0]` for `s ≤ 0`, `ψ' = 0` for `s ≤ −1`. -/
def psiL (s : ℝ) : ℝ := s + softPos (-s)

theorem psiL_of_nonneg {s : ℝ} (hs : 0 ≤ s) : psiL s = s := by
  rw [psiL, softPos_of_nonpos (neg_nonpos.2 hs), add_zero]

theorem psiL_nonpos {s : ℝ} (hs : s ≤ 0) : psiL s ≤ 0 := by
  have := softPos_le (-s); rw [max_eq_left (neg_nonneg.2 hs)] at this
  rw [psiL]; linarith

theorem neg_one_le_psiL (s : ℝ) : -1 ≤ psiL s := by
  have := sub_one_le_softPos (-s); rw [psiL]; linarith

theorem psiL_le_iff (s : ℝ) : psiL s ≤ 0 ↔ s ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun hs => ?_, psiL_nonpos⟩
  rw [psiL_of_nonneg hs.le] at h; linarith

theorem one_le_psiL_iff (s : ℝ) : 1 ≤ psiL s ↔ 1 ≤ s := by
  constructor
  · intro h; by_contra hs; push Not at hs
    rcases le_or_gt s 0 with h0 | h0
    · linarith [psiL_nonpos h0]
    · rw [psiL_of_nonneg h0.le] at h; linarith
  · intro h; rw [psiL_of_nonneg (by linarith)]; exact h

theorem psiL_mem_Ioo_iff (s : ℝ) : (0 < psiL s ∧ psiL s < 1) ↔ (0 < s ∧ s < 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hs : 0 < s := lt_of_not_ge fun h => absurd (psiL_nonpos h) (not_le.2 h1)
    rw [psiL_of_nonneg hs.le] at h2; exact ⟨hs, h2⟩
  · rintro ⟨h1, h2⟩; rw [psiL_of_nonneg h1.le]; exact ⟨h1, h2⟩

theorem hasDerivAt_psiL (s : ℝ) :
    HasDerivAt psiL (1 - Real.smoothTransition (-s)) s := by
  have := (hasDerivAt_id s).add ((hasDerivAt_softPos (-s)).comp s (hasDerivAt_neg s))
  exact this.congr_deriv (by simp; ring)

theorem contDiff_psiL : ContDiff ℝ 1 psiL :=
  contDiff_id.add (contDiff_softPos.comp contDiff_neg)

theorem abs_deriv_psiL_le (s : ℝ) : |1 - Real.smoothTransition (-s)| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (-s)
  have h1 := Real.smoothTransition.le_one (-s)
  rw [abs_le]; constructor <;> linarith

theorem deriv_psiL_of_le {s : ℝ} (hs : s ≤ -1) : 1 - Real.smoothTransition (-s) = 0 := by
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

namespace L8Data

variable (D : L8Data N Φ)

/-- `|∇ψ(U)|² ≤ 1_{U>−1} |∇U|²` on the half-space. -/
theorem norm_fderiv_psiL_sq_le {t : ℝ} {p : P} (hp : p ∈ upperHalfSpace E) :
    ‖fderiv ℝ (fun q => psiL (D.U t q)) p‖ ^ 2 ≤ gradPart (D.U t) (-1) p := by
  have hd : DifferentiableAt ℝ (D.U t) p :=
    ((D.contDiffOn_U t).differentiableOn one_ne_zero p hp).differentiableAt
      ((isOpen_lt_snd 0).mem_nhds hp)
  have hcomp := (hasDerivAt_psiL (D.U t p)).comp_hasFDerivAt p hd.hasFDerivAt
  rw [show (fun q => psiL (D.U t q)) = psiL ∘ D.U t from rfl, hcomp.fderiv, norm_smul,
    Real.norm_eq_abs, mul_pow]
  unfold gradPart
  split_ifs with h
  · have := abs_deriv_psiL_le (D.U t p)
    calc |1 - Real.smoothTransition (-D.U t p)| ^ 2 * ‖fderiv ℝ (D.U t) p‖ ^ 2
        ≤ 1 ^ 2 * ‖fderiv ℝ (D.U t) p‖ ^ 2 := by gcongr
      _ = _ := by ring
  · push Not at h
    rw [deriv_psiL_of_le h]; simp

end L8Data

/-- **The De Giorgi step on `Ω`**: if `G(t) ≤ K` then `|A(t)| |B(t)| ≤ C_D K^{1/2} |C(t)|^{1/2}`. -/
theorem dg_step (hN : 2 ≤ N) : ∃ CD : ℝ, 0 < CD ∧ ∀ (D : L8Data N Φ) (t : ℝ),
    t ∈ Set.Ioc (-4 : ℝ) 0 → ∀ K : ℝ, D.Gs t ≤ ENNReal.ofReal K →
    volume (D.sA t) * volume (D.sB t) ≤
      ENNReal.ofReal CD * ENNReal.ofReal K ^ (1 / 2 : ℝ) * volume (D.sC t) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hdg⟩ := dg_box (N := N) (by omega)
  have hr : 0 < rΩ N := by linarith [rΩ_ge (N := N)]
  refine ⟨C * (2 * rΩ N) ^ (N + 2), by positivity, fun D t ht K hK => ?_⟩
  set ω : P → ℝ := fun q => psiL (D.U t q)
  have hωm : Measurable ω := contDiff_psiL.continuous.measurable.comp (D.measurable_Ut t)
  have hωc : ContDiffOn ℝ 1 ω (Ωb N) :=
    contDiff_psiL.comp_contDiffOn ((D.contDiffOn_U t).mono (openBox_subset_upperHalfSpace _ _))
  have hωb : ∀ p ∈ Ωb N, |ω p| ≤ 2 := fun p hp => by
    have h2 := D.U_le ht (Ωb_subset hp)
    refine abs_le.2 ⟨by linarith [neg_one_le_psiL (D.U t p)], ?_⟩
    rcases le_or_gt (D.U t p) 0 with h0 | h0
    · linarith [psiL_nonpos h0]
    · show psiL (D.U t p) ≤ 2; rw [psiL_of_nonneg h0.le]; exact h2
  have hgrad : ∫⁻ p in Ωb N, ENNReal.ofReal (‖fderiv ℝ ω p‖ ^ 2) ≤ D.Gs t := by
    calc ∫⁻ p in Ωb N, ENNReal.ofReal (‖fderiv ℝ ω p‖ ^ 2)
        ≤ ∫⁻ p in Ωb N, ENNReal.ofReal (truncGradSq (ηE N) (D.U t) (-1) p) := by
          refine setLIntegral_mono' (isOpen_openBox _ _).measurableSet fun p hp => ?_
          rw [truncGradSq_ηE hp]
          exact ENNReal.ofReal_le_ofReal
            (D.norm_fderiv_psiL_sq_le (openBox_subset_upperHalfSpace _ _ hp))
      _ ≤ D.Gs t := lintegral_mono_set (openBox_subset_upperHalfSpace _ _)
  have h := hdg (rΩ N) (rΩ N) ω hωm hωc 2 hωb ((hgrad.trans hK).trans_lt ENNReal.ofReal_lt_top)
  have eA : {p | p ∈ openBox N (rΩ N) (rΩ N) ∧ ω p ≤ 0} = D.sA t := by
    ext p; simp only [Set.mem_setOf_eq, ω, psiL_le_iff]; rfl
  have eB : {p | p ∈ openBox N (rΩ N) (rΩ N) ∧ 1 ≤ ω p} = D.sB t := by
    ext p; simp only [Set.mem_setOf_eq, ω, one_le_psiL_iff]; rfl
  have eC : {p | p ∈ openBox N (rΩ N) (rΩ N) ∧ 0 < ω p ∧ ω p < 1} = D.sC t := by
    ext p; simp only [Set.mem_setOf_eq, ω, psiL_mem_Ioo_iff]; rfl
  rw [eA, eB, eC, max_self] at h
  refine h.trans ?_
  gcongr
  exact hgrad.trans hK

/-! ### Bulk to boundary: the trace step -/

namespace L8Data

variable (D : L8Data N Φ)

/-- **Bulk to boundary**: `∫_{B₃} u₊(t)² ≤ (1 + 1/λ)(4|B(t)| + |C(t)|) + λ G(t)`. -/
theorem clean_bound {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ x in BMO.cube (0 : E) 3, ENNReal.ofReal (max (D.u t x) 0 ^ 2) ≤
      ENNReal.ofReal (1 + 1 / lam) * (4 * volume (D.sB t) + volume (D.sC t)) +
        ENNReal.ofReal lam * D.Gs t := by
  have h := trace_le_bulk (D.hL2 t) (D.measurable_θt t) D.a D.c 0 (ρ := 3) (h := 1) one_pos hlam
  have hsub : openBox N 3 1 ⊆ Ωb N := fun p hp =>
    ⟨BMO.cube_mono 0 (by linarith [rΩ_ge (N := N)]) hp.1, hp.2.1,
      hp.2.2.trans (by linarith [rΩ_ge (N := N)])⟩
  have e : ∀ x, max (D.u t x) 0 = max (D.a * D.θ t x + D.c - 0) 0 := fun x => by
    simp only [aff, sub_zero]
  simp_rw [e]
  refine h.trans ?_
  rw [div_one]
  gcongr
  · -- `∫_{B₃×(0,1)} U₊² ≤ 4|B| + |C|`
    have hpt : ∀ p ∈ openBox N 3 1,
        ENNReal.ofReal (max (D.a * poissonExtension (D.θ t) p + D.c - 0) 0 ^ 2)
        ≤ (D.sB t).indicator (fun _ => 4) p + (D.sC t).indicator (fun _ => 1) p := by
      intro p hp
      have hpΩ := hsub hp
      have h2 : D.U t p ≤ 2 := D.U_le ht (Ωb_subset hpΩ)
      change ENNReal.ofReal (max (D.U t p - 0) 0 ^ 2) ≤ _
      rw [sub_zero]
      rcases le_or_gt 1 (D.U t p) with h1 | h1
      · rw [Set.indicator_of_mem (show p ∈ D.sB t from ⟨hpΩ, h1⟩)]
        refine le_trans ?_ le_self_add
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [max_eq_left (by linarith)]; nlinarith
      · rcases le_or_gt (D.U t p) 0 with h0 | h0
        · rw [max_eq_right h0]; simp
        · rw [Set.indicator_of_mem (show p ∈ D.sC t from ⟨hpΩ, h0, h1⟩)]
          refine le_trans ?_ le_add_self
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [max_eq_left h0.le]; nlinarith
    calc ∫⁻ p in openBox N 3 1,
          ENNReal.ofReal (max (D.a * poissonExtension (D.θ t) p + D.c - 0) 0 ^ 2)
        ≤ ∫⁻ p in openBox N 3 1, ((D.sB t).indicator (fun _ => 4) p +
            (D.sC t).indicator (fun _ => 1) p) :=
          setLIntegral_mono' (isOpen_openBox 3 1).measurableSet hpt
      _ ≤ ∫⁻ p, ((D.sB t).indicator (fun _ => 4) p + (D.sC t).indicator (fun _ => 1) p) :=
          setLIntegral_le_lintegral _ _
      _ = 4 * volume (D.sB t) + volume (D.sC t) := by
          rw [lintegral_add_left ((measurable_const.indicator (D.measurableSet_sB t))),
            lintegral_indicator_const (D.measurableSet_sB t),
            lintegral_indicator_const (D.measurableSet_sC t), one_mul]
  · -- `∫_{B₃×(0,1)} 1_{U>0}|∇U|² ≤ G`
    calc ∫⁻ p in openBox N 3 1,
          ENNReal.ofReal (gradPart (fun q => D.a * poissonExtension (D.θ t) q + D.c) 0 p)
        ≤ ∫⁻ p in openBox N 3 1, ENNReal.ofReal (truncGradSq (ηE N) (D.U t) (-1) p) := by
          refine setLIntegral_mono' (isOpen_openBox 3 1).measurableSet fun p hp => ?_
          rw [truncGradSq_ηE (hsub hp)]
          exact ENNReal.ofReal_le_ofReal (gradPart_mono (by norm_num) p)
      _ ≤ D.Gs t := lintegral_mono_set (openBox_subset_upperHalfSpace _ _)

/-! ### Boundary to bulk: the barrier step -/

/-- **Comparison on `(−1,1)ᴺ × (0,1)`**: `U ≤ g* + 2 − 2β` with `g = 1_{B₁} u₊` and `β` the box
barrier (as in Step 4 of Lemma 6). -/
theorem U_le_barrier (hN0 : 0 < N) {t : ℝ} (ht : t ∈ Set.Ioc (-4 : ℝ) 0) :
    ∀ p ∈ openBox N 1 1, D.U t p ≤
      poissonExtension (fun x => (BMO.cube (0 : E) 1).indicator (fun _ => (1 : ℝ)) x *
        max (D.a * D.θ t x + D.c - 0) 0) p + (2 - 2 * boxBarrier N 1 1 p) := by
  intro p hp
  have hθt := D.measurable_θt t
  have hθ' : MemLp (fun x => D.a * D.θ t x) 2 := (D.hL2 t).const_mul D.a
  set Q := BMO.cube (0 : E) 1
  have hQm : MeasurableSet Q := BMO.measurableSet_cube 0 _
  set g : E → ℝ := fun x => Q.indicator (fun _ => (1 : ℝ)) x * max (D.a * D.θ t x + D.c - 0) 0
  have hg : MemLp g 2 :=
    memLp_cutoff_mul_max (D.hL2 t) hθt (measurable_const.indicator hQm)
      (fun x => by by_cases hx : x ∈ Q <;> simp [hx]) hQm (BMO.volume_cube_ne_top 0 _)
      (fun x hx => by by_contra h; simp [h] at hx) D.a D.c 0
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (by by_cases hx : x ∈ Q <;> simp [hx]) (le_max_right _ _)
  set V : P → ℝ := (fun _ => 2 - D.c) + (-2 : ℝ) • boxBarrier N 1 1
  have hV : ∀ p, V p = 2 - D.c - 2 * boxBarrier N 1 1 p := fun p => by
    simp [V]; ring
  have hVh : ∀ p, InnerProductSpace.HarmonicAt V p := fun p =>
    (InnerProductSpace.harmonicAt_const _).add (harmonicAt_boxBarrier _ _ p).const_smul
  have hU2 : ∀ q : P, (∀ i, |(WithLp.ofLp q).1 i| ≤ 1) → 0 < (WithLp.ofLp q).2 →
      (WithLp.ofLp q).2 ≤ 1 → poissonExtension (fun x => D.a * D.θ t x) q ≤ 2 - D.c := by
    intro q hqx hqz hqz'
    rw [poissonExtension_const_mul]
    have := D.U_le ht (p := q) ⟨mem_cube_zero_iff.2 fun i => (hqx i).trans_lt (by norm_num), hqz,
      by linarith⟩
    change D.a * poissonExtension (D.θ t) q + D.c ≤ 2 at this
    linarith
  have key := poissonExt_le_add_of_box hθ' hg hg0 (ρ := 1) (δ := 1) (M := 2 - D.c)
    (κ := -D.c) (V := V) hVh ?_ ?_ ?_ ?_ ?_ p hp
  · rw [hV, poissonExtension_const_mul] at key
    change D.a * poissonExtension (D.θ t) p + D.c ≤ _
    linarith
  · intro q hq hz
    have hqK := closure_openBox_subset _ _ (frontier_subset_closure hq)
    have hqU : q ∉ openBox N 1 1 := by
      rw [(isOpen_openBox _ _).frontier_eq] at hq; exact hq.2
    have hβ0 : boxBarrier N 1 1 q = 0 := by
      by_cases hqx : (WithLp.ofLp q).1 ∈ BMO.cube (0 : E) 1
      · have hzh : (WithLp.ofLp q).2 = 1 := by
          by_contra hne
          exact hqU ⟨hqx, hz, lt_of_le_of_ne hqK.2.2 hne⟩
        exact boxBarrier_eq_zero_of_top hzh
      · rw [mem_cube_zero_iff] at hqx; push Not at hqx
        obtain ⟨i, hi⟩ := hqx
        exact boxBarrier_eq_zero_of_abs_eq (by norm_num) (le_antisymm (hqK.1 i) hi)
    rw [hV, hβ0, mul_zero, sub_zero]
    exact hU2 q hqK.1 hz hqK.2.2
  · intro q hq
    exact hU2 q (fun i => (mem_cube_zero_iff.1 hq.1 i).le) hq.2.1 hq.2.2.le
  · intro x hx ⟨i, hi⟩
    rw [hV, boxBarrier_eq_zero_of_abs_eq (p := pt x 0) (by norm_num) hi, mul_zero, sub_zero]
  · intro x hx
    rw [hV]
    have := (boxBarrier_mem_Icc hN0 (a := 1) (h := 1) (p := pt x 0) (by norm_num)
      (by norm_num) (fun i => (mem_cube_zero_iff.1 hx i).le) (by show (0 : ℝ) ≤ 0; exact le_rfl)
      (by show (0 : ℝ) ≤ 1; norm_num)).2
    linarith
  · filter_upwards [ae_restrict_mem hQm] with x hxQ
    show D.a * D.θ t x ≤ Q.indicator (fun _ => (1 : ℝ)) x * max (D.a * D.θ t x + D.c - 0) 0 + -D.c
    rw [Set.indicator_of_mem (show x ∈ Q from hxQ), one_mul, sub_zero]
    linarith [le_max_left (D.a * D.θ t x + D.c) 0]

end L8Data

/-- A size `s ∈ (0, 1/2)` with `boxBarrier ≥ 7/8` on `[−s, s]ᴺ × [0, s]`. -/
theorem exists_small_barrier (hN0 : 0 < N) :
    ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧ 7 / 8 ≤ boxBarrierLow N 1 1 s s := by
  have hκ := bzRate_pos hN0 (a := 1) one_pos
  have hD : sinh (bzRate N 1 * 1) ≠ 0 := (Real.sinh_pos_iff.2 (by linarith)).ne'
  have hc : Continuous fun s : ℝ => boxBarrierLow N 1 1 s s := by
    unfold boxBarrierLow; fun_prop
  have h0 : boxBarrierLow N 1 1 0 0 = 1 := by
    simp [boxBarrierLow, hD, hκ.ne']
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 7 / 8 < boxBarrierLow N 1 1 s s ∧ s < 1 / 2 := by
    refine (nhdsWithin_le_nhds ?_)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), 7 / 8 < boxBarrierLow N 1 1 s s :=
      (hc.tendsto 0).eventually (lt_mem_nhds (by rw [h0]; norm_num))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 / 2 := Iio_mem_nhds (by norm_num)
    exact h1.and h2
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨s, hs, h2, h1.le⟩

/-- **Boundary to bulk**: a fixed box `R = [−s, s]ᴺ × [s/2, s]` and `η₀ > 0` such that
`∫_{B₁} u₊(t)² ≤ η₀` forces `U(t) ≤ 1/2` on `R`. -/
theorem exists_region (hN0 : 0 < N) : ∃ s η₀ : ℝ, 0 < s ∧ s < 1 / 2 ∧ 0 < η₀ ∧
    ∀ (D : L8Data N Φ) (t : ℝ), t ∈ Set.Ioc (-4 : ℝ) 0 →
      ∫⁻ x in BMO.cube (0 : E) 1, ENNReal.ofReal (max (D.u t x) 0 ^ 2) ≤ ENNReal.ofReal η₀ →
      ∀ p : P, (∀ i, |(WithLp.ofLp p).1 i| ≤ s) → s / 2 ≤ (WithLp.ofLp p).2 →
        (WithLp.ofLp p).2 ≤ s → D.U t p ≤ 1 / 2 := by
  obtain ⟨s, hs0, hs1, hβ⟩ := exists_small_barrier hN0
  have hk : 0 ≤ halfSpacePoissonConst N := by
    have := kernelConst_div_nonneg (N := N) one_pos; simpa using this
  set η₀ : ℝ := (s / 2) ^ N / (16 * (halfSpacePoissonConst N + 1))
  refine ⟨s, η₀, hs0, hs1, by positivity, fun D t ht hint p hx hz1 hz2 => ?_⟩
  have hz0 : 0 < (WithLp.ofLp p).2 := lt_of_lt_of_le (by positivity) hz1
  have hp : p ∈ openBox N 1 1 :=
    ⟨mem_cube_zero_iff.2 fun i => (hx i).trans_lt (by linarith), hz0, by linarith⟩
  have key := D.U_le_barrier hN0 ht p hp
  -- the barrier
  have hb := boxBarrier_ge hN0 (a := 1) (h := 1) (a' := s) (h' := s) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hx hz2
  -- the Poisson integral of `g`
  set Q := BMO.cube (0 : E) 1
  have hQm : MeasurableSet Q := BMO.measurableSet_cube 0 _
  set g : E → ℝ := fun x => Q.indicator (fun _ => (1 : ℝ)) x * max (D.a * D.θ t x + D.c - 0) 0
  have hg : MemLp g 2 :=
    memLp_cutoff_mul_max (D.hL2 t) (D.measurable_θt t) (measurable_const.indicator hQm)
      (fun x => by by_cases hx : x ∈ Q <;> simp [hx]) hQm (BMO.volume_cube_ne_top 0 _)
      (fun x hx => by by_contra h; simp [h] at hx) D.a D.c 0
  have hgB : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal η₀ := by
    refine le_trans (le_of_eq ?_) hint
    rw [← lintegral_indicator hQm]
    refine lintegral_congr fun x => ?_
    by_cases hxQ : x ∈ Q
    · simp [g, hxQ, aff]
    · simp [g, hxQ]
  have hgs := abs_poissonExt_le_sqrt hg (by positivity) hgB hz0 (WithLp.ofLp p).1
  rw [show pt (WithLp.ofLp p).1 (WithLp.ofLp p).2 = p from rfl] at hgs
  have hmono : halfSpacePoissonConst N / (WithLp.ofLp p).2 ^ N ≤ halfSpacePoissonConst N / (s /
      2) ^ N :=
    div_le_div_of_nonneg_left hk (by positivity) (pow_le_pow_left₀ (by positivity) hz1 N)
  have hsmall : √(halfSpacePoissonConst N / (s / 2) ^ N) * √η₀ ≤ 1 / 4 := by
    rw [← Real.sqrt_mul (div_nonneg hk (by positivity)),
      show (1 / 4 : ℝ) = √(1 / 16) by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    simp only [η₀]
    have hx : 0 < (s / 2) ^ N := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hx, hk]
  have hgp : poissonExtension g p ≤ 1 / 4 := by
    calc poissonExtension g p ≤ |poissonExtension g p| := le_abs_self _
      _ ≤ √(halfSpacePoissonConst N / (WithLp.ofLp p).2 ^ N) * √η₀ := hgs
      _ ≤ √(halfSpacePoissonConst N / (s / 2) ^ N) * √η₀ := by gcongr
      _ ≤ 1 / 4 := hsmall
  have : D.U t p ≤ poissonExtension g p + (2 - 2 * boxBarrier N 1 1 p) := key
  linarith

/-! ### Propagation in time -/

/-- The propagation cutoff `η_P = 1` on `[−1, 1]^{N+1}`, supported in `[−2, 2]^{N+1}`. -/
def ηP (N : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ := cutG N 1 2

theorem isBoxCutoff_ηP : IsBoxCutoff 4 (ηP N) :=
  isBoxCutoff_cutG one_pos (by norm_num) (by norm_num)

namespace L8Data

variable (D : L8Data N Φ)

/-- **Propagation**: if (9) holds from `τ` and `∫_{B₃} u₊(τ)² ≤ η₀/2`, then
`∫_{B₁} u₊(s)² ≤ η₀` for `τ < s ≤ 0` with `9 Φ₊ L² V (s − τ) ≤ η₀/2`. -/
theorem prop_step {L : ℝ} {τ : ℝ} (hval : D.EnergyFrom (ηP N) 0 L τ) {η₀ : ℝ}
    (hclean : ∫⁻ x in BMO.cube (0 : E) 3, ENNReal.ofReal (max (D.u τ x) 0 ^ 2) ≤
      ENNReal.ofReal (η₀ / 2))
    (hη₀ : 0 ≤ η₀) {s : ℝ} (hs : τ < s) (hs0 : s ≤ 0)
    (hδ : max Φ 0 * (9 * L ^ 2 * Vtot N) * (s - τ) ≤ η₀ / 2) :
    ∫⁻ x in BMO.cube (0 : E) 1, ENNReal.ofReal (max (D.u s x) 0 ^ 2) ≤ ENNReal.ofReal η₀ := by
  have h := hval s hs hs0
  have h1 : ∫⁻ x in BMO.cube (0 : E) 1, ENNReal.ofReal (max (D.u s x) 0 ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (ηP N (pt x 0) ^ 2 * max (D.u s x - 0) 0 ^ 2) := by
    rw [← lintegral_indicator (BMO.measurableSet_cube 0 1)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ BMO.cube (0 : E) 1
    · rw [Set.indicator_of_mem hx, ηP, cutG_pt_zero zero_le_one (by norm_num),
        cubeCut_eq_one (by norm_num) fun i => (mem_cube_zero_iff.1 hx i).le]
      simp
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have h2 : ∫⁻ x, ENNReal.ofReal (ηP N (pt x 0) ^ 2 * max (D.u τ x - 0) 0 ^ 2) ≤
      ∫⁻ x in BMO.cube (0 : E) 3, ENNReal.ofReal (max (D.u τ x) 0 ^ 2) := by
    have := lintegral_cutoff_sq_le (η := fun x : E => ηP N (pt x 0)) (BMO.measurableSet_cube 0 3)
      (fun x => abs_cutG_le_one _ _ _) (fun x hx => mem_cube_zero_iff.2 fun i =>
        ((mem_of_cutG_ne_zero (by norm_num) hx).1 i).trans_lt (by norm_num))
      (fun x => max (D.u τ x - 0) 0)
    simpa only [sub_zero] using this
  calc ∫⁻ x in BMO.cube (0 : E) 1, ENNReal.ofReal (max (D.u s x) 0 ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (ηP N (pt x 0) ^ 2 * max (D.u s x - 0) 0 ^ 2) := h1
    _ ≤ (∫⁻ x, ENNReal.ofReal (ηP N (pt x 0) ^ 2 * max (D.u τ x - 0) 0 ^ 2)) +
        ENNReal.ofReal (max Φ 0 * (9 * L ^ 2 * Vtot N) * (s - τ)) := le_add_self.trans h
    _ ≤ ENNReal.ofReal (η₀ / 2) + ENNReal.ofReal (η₀ / 2) := by
        gcongr
        exact h2.trans hclean
    _ = ENNReal.ofReal η₀ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

end L8Data

end CaffarelliVasseur2010
