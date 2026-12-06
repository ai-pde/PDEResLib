import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscLemma6Setup

/-!
# Lemma 6: the De Giorgi iteration (§4 of the paper)

For an affine image `u = aθ + c`, `U = aθ* + c` of an `L²` solution `θ` of (9), with `U ≤ 2` on
`Q*₄` and `∫∫_{Q*₄} U₊² + ∫∫_{Q₄} u₊² ≤ ε₀`, we prove `u ≤ 2 − λ` a.e. on `(−1, 0] × B₂`.

The iteration (paper's Steps 3–7, cubes `B_{2+2^{−k}}` instead of `B_{1+2^{−k}}`): levels
`C_k = 2 − λ(1 + 2^{−k})`, cutoffs `η_k = 1` on `B_{ρ_{k+1}}`, `ρ_k = 2 + 2^{−k}`, supported in
`[−σ_k, σ_k]ᴺ`, `σ_k = 2 + 3·2^{−k−2}`, times a fixed cutoff in `z`; heights `δ^{k+1}`; time
intervals `I_k = [−1 − 2^{−k}, 0]`; bounds `b_k = μ^{N max(k, K₀)}` (`μ = M^{−1/N}`).
The induction hypothesis `P k` consists of

* (11a) `∫ (η_k (u(t) − C_k)₊)² ≤ b_k` for `t ∈ I_k` (`P11a`),
* (11b) `∫_{I_k} ∫_{z>0} |∇(η_k (U − C_k)₊)|² ≤ b_k` (`P11b`),
* (12) `U ≤ C_k` on `I_k × [−σ_k, σ_k]ᴺ × [δ^{k+1}, 2]` (`P12`),

and the propagation step also gives (14) `(U − C_{k+1})₊ ≤ (η_k (u − C_k)₊)*` on
`I_k × [−σ_{k+1}, σ_{k+1}]ᴺ × (0, 2]` (`P14`).

In `OscLemma6Setup.lean`:

* `energy_avg` — Step 4/6: (9) averaged over `t₁ ∈ (α, β)`;
* `lintegral_trace_rpow_le` — Step 7: `∫_I ∫ |η_k(u − C_k)₊|^{2+2/N}` bounded by the energy
  (`eLpNorm_trunc_sq_le` and the interpolation `lintegral_rpow_le_interp`);
* `init_step`, `support_init` — Step 4;
* `propagation` — Step 5 (`poissonExt_le_add_of_box` with `sideBarrier`s);

In this file:

* `recurrence` — Steps 6–7;
* `exists_params` — Lemma 7 (the numerics);
* `lemma6_main` — the conclusion.
-/

open MeasureTheory Filter Topology PDEResLib Real
open scoped ENNReal

open PDEResLib.Laplace (halfSpacePoissonConst isOpen_lt_snd poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Steps 6–7: the recurrence -/

/-- The closed support cube `[−σ_k, σ_k]ᴺ` of `η_k`. -/
def sCube (N : ℕ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ i, |x i| ≤ srad k}

theorem measurableSet_sCube (k : ℕ) : MeasurableSet (sCube N k) := by
  have : sCube N k = ⋂ i, {x : E | |x i| ≤ srad k} := by ext; simp [sCube]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem ηB_pt_zero_eq_one_of_mem_sCube (k : ℕ) {x : E} (hx : x ∈ sCube N (k + 1)) :
    ηB N k (pt x 0) = 1 :=
  ηB_pt_zero_eq_one k fun i => (hx i).trans (srad_lt_rad (k + 1)).le

/-- The `L^{2+2/N}` mass of the trace `g_j` on `I_j`. -/
def Yq (N : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ j) 0, ∫⁻ x, ‖gk N u lam j t x‖ₑ ^ (2 + 2 / (N : ℝ))

/-- **Chebyshev at consecutive levels**: `∫_{T'} ∫_{[−σ_{j+1},σ_{j+1}]ᴺ} (u − C_{j+1})₊² ≤
(2^{j+1}/λ) Y_j` for `T' ⊆ (−1 − 2^{−j}, 0]`. -/
theorem cheb_bound (hN : 2 ≤ N) {u : ℝ → E → ℝ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (j : ℕ) {T' : Set ℝ} (hT' : T' ⊆ Set.Ioc (-1 - (1 / 2 : ℝ) ^ j) 0) :
    ∫⁻ t in T', ∫⁻ x in sCube N (j + 1), ENNReal.ofReal (max (u t x - lvC lam (j + 1)) 0 ^ 2) ≤
      ENNReal.ofReal (2 ^ (j + 1) / lam) * Yq N u lam j := by
  set δk : ℝ := lam * (1 / 2 : ℝ) ^ (j + 1)
  have hδk0 : 0 < δk := by positivity
  have hδk1 : δk ≤ 1 := by
    have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := j + 1)
    calc δk ≤ 1 / 2 * 1 := mul_le_mul hlam1 this (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hinv : δk⁻¹ = 2 ^ (j + 1) / lam := by
    simp only [δk]; rw [mul_inv, one_div, inv_pow, inv_inv]; ring
  have hpt : ∀ t x, x ∈ sCube N (j + 1) →
      ENNReal.ofReal (max (u t x - lvC lam (j + 1)) 0 ^ 2) ≤
        ENNReal.ofReal δk⁻¹ * ‖gk N u lam j t x‖ₑ ^ (2 + 2 / (N : ℝ)) := by
    intro t x hx
    have h := ofReal_max_sq_le_rpow hN hδk0 hδk1 (u t x - lvC lam (j + 1))
    rw [show u t x - lvC lam (j + 1) + δk = u t x - lvC lam j by rw [lvC_succ]; ring] at h
    refine h.trans (le_of_eq ?_)
    rw [gk, ηB_pt_zero_eq_one_of_mem_sCube j hx, one_mul]
  calc ∫⁻ t in T', ∫⁻ x in sCube N (j + 1), ENNReal.ofReal (max (u t x - lvC lam (j + 1)) 0 ^ 2)
      ≤ ∫⁻ t in T', ∫⁻ x in sCube N (j + 1),
          ENNReal.ofReal δk⁻¹ * ‖gk N u lam j t x‖ₑ ^ (2 + 2 / (N : ℝ)) :=
        lintegral_mono fun t => setLIntegral_mono' (measurableSet_sCube _) fun x hx => hpt t x hx
    _ ≤ ∫⁻ t in T', ENNReal.ofReal δk⁻¹ * ∫⁻ x, ‖gk N u lam j t x‖ₑ ^ (2 + 2 / (N : ℝ)) := by
        refine lintegral_mono fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal δk⁻¹ * ∫⁻ t in T', ∫⁻ x, ‖gk N u lam j t x‖ₑ ^ (2 + 2 / (N : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ (j + 1) / lam) * Yq N u lam j := by
        rw [hinv]; gcongr; exact lintegral_mono_set hT'

/-- The boundary term `∫ η_{j+1}² (u − C_{j+1})₊²` is dominated by the cube integral. -/
theorem bottom_le_sCube (j : ℕ) (u : ℝ → E → ℝ) (lam : ℝ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (ηB N (j + 1) (pt x 0) ^ 2 * max (u t x - lvC lam (j + 1)) 0 ^ 2) ≤
      ∫⁻ x in sCube N (j + 1), ENNReal.ofReal (max (u t x - lvC lam (j + 1)) 0 ^ 2) :=
  lintegral_cutoff_sq_le (measurableSet_sCube _)
    (fun x => by rw [abs_of_nonneg (ηB_nonneg _ _)]; exact ηB_le_one _ _)
    (fun x hx i => (mem_of_ηB_ne_zero (j + 1) hx).1 i) _

/-- The boundary gradient term is dominated by `L² ×` the cube integral. -/
theorem bc_le_sCube (j : ℕ) (u : ℝ → E → ℝ) (lam : ℝ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (ηB N (j + 1)) (pt x 0)‖ ^ 2 *
        max (u t x - lvC lam (j + 1)) 0 ^ 2) ≤
      ENNReal.ofReal (gradBd N (j + 1) ^ 2) *
        ∫⁻ x in sCube N (j + 1), ENNReal.ofReal (max (u t x - lvC lam (j + 1)) 0 ^ 2) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_sCube _)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ sCube N (j + 1)
  · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_ηB_le _ _) 2) (sq_nonneg _))
  · have : fderiv ℝ (ηB N (j + 1)) (pt x 0) = 0 := by
      refine fderiv_of_notMem_tsupport ℝ fun h => hx ?_
      exact fun i => (tsupport_boxCut_subset (rad_succ_lt_srad _) h).1 i
    simp [this]

/-- Nonnegative reals: `a ≤ b ⇒ ‖a‖ₑ ≤ ‖b‖ₑ`. -/
theorem enorm_le_enorm_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ₑ ≤ ‖y‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_nonneg hx,
    abs_of_nonneg (hx.trans hxy)]
  exact ENNReal.ofReal_le_ofReal hxy

/-- **Bulk bound via (14)**: on `I_j`, `∫_{z>0} 1_{[−σ_{j+1},σ_{j+1}]ᴺ × (0,2]} (U − C_{j+1})₊^r ≤
3 ∫ g_j^r` for `r ≥ 1`. -/
theorem bulk_le_trace {a c : ℝ} {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ)) {lam : ℝ}
    (j : ℕ) (h14 : P14 N (aff a c θ) (affExt a c θ) lam j) {r : ℝ} (hr : 1 ≤ r) {t : ℝ}
    (ht : t ∈ Ik j) :
    ∫⁻ p in upperHalfSpace E, (sCube N (j + 1) ×ˢ Set.Ioc (0 : ℝ) 2).indicator
        (fun q : E × ℝ => ‖max (affExt a c θ t (WithLp.toLp 2 q) - lvC lam (j + 1)) 0‖ₑ ^ r)
        (WithLp.ofLp p) ≤
      ENNReal.ofReal 3 * ∫⁻ x, ‖gk N (aff a c θ) lam j t x‖ₑ ^ r := by
  have hθt : Measurable (θ t) := hθm.comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable (gk N (aff a c θ) lam j t) := by
    have hηm : Measurable fun x : E => ηB N j (pt x 0) :=
      (contDiff_boxCut (rad_pos _) (rad_succ_lt_srad j)).continuous.measurable.comp
        (by unfold pt; fun_prop)
    exact hηm.mul ((((hθt.const_mul a).add_const c).sub_const _).max measurable_const)
  refine le_trans (lintegral_mono fun p => ?_) (lintegral_poissonExt_rpow_le hgm hr (h := 3)
    (by norm_num))
  by_cases hp : WithLp.ofLp p ∈ sCube N (j + 1) ×ˢ Set.Ioc (0 : ℝ) 2
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {p : P | (WithLp.ofLp p).2 < 3}
      from by show (WithLp.ofLp p).2 < 3; linarith [hp.2.2])]
    have := h14 t ht p hp.1 hp.2.1 hp.2.2
    rw [show (WithLp.toLp 2 (WithLp.ofLp p) : P) = p from rfl]
    exact ENNReal.rpow_le_rpow (enorm_le_enorm_of_nonneg (le_max_right _ _) this) (by linarith)
  · rw [Set.indicator_of_notMem hp]; exact bot_le

/-- The cutoff term at level `j + 1` is dominated by the bulk integrand on the support of
`η_{j+1}`. -/
theorem cutoff_le_bulk {U : ℝ → P → ℝ} (j : ℕ) (lam : ℝ) (t : ℝ) :
    ∫⁻ p in upperHalfSpace E, ENNReal.ofReal
        (cutoffGradSq (ηB N (j + 1)) (U t) (lvC lam (j + 1)) p) ≤
      ENNReal.ofReal (gradBd N (j + 1) ^ 2) * ∫⁻ p in upperHalfSpace E,
        (sCube N (j + 1) ×ˢ Set.Ioc (0 : ℝ) 2).indicator
          (fun q : E × ℝ => ‖max (U t (WithLp.toLp 2 q) - lvC lam (j + 1)) 0‖ₑ ^ (2 : ℝ))
          (WithLp.ofLp p) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_mem (isOpen_lt_snd 0).measurableSet).mono fun p hp => ?_)
  have hz : 0 < (WithLp.ofLp p).2 := hp
  by_cases hps : WithLp.ofLp p ∈ sCube N (j + 1) ×ˢ Set.Ioc (0 : ℝ) 2
  · rw [Set.indicator_of_mem hps, enorm_rpow_two_eq, ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [show (WithLp.toLp 2 (WithLp.ofLp p) : P) = p from rfl]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold cutoffGradSq
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_ηB_le _ _) 2)
      (sq_nonneg _)
  · have : fderiv ℝ (ηB N (j + 1)) p = 0 := by
      refine fderiv_of_notMem_tsupport ℝ fun h => hps ?_
      have h' := tsupport_boxCut_subset (rad_succ_lt_srad _) h
      exact ⟨h'.1, hz, by linarith [abs_le.1 h'.2]⟩
    simp [cutoffGradSq, this]

/-- `|I_j| ≤ 2`. -/
theorem volume_Ioc_le (j : ℕ) : volume (Set.Ioc (-1 - (1 / 2 : ℝ) ^ j) 0) ≤ ENNReal.ofReal 2 := by
  rw [Real.volume_Ioc]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := j)]

/-- **The cutoff integral**: `∫_{I_{j+1}} cut_{j+1} ≤ 6 L_{j+1}² μ^{N max(j,K₀)}` from (14) and
(11a) at `j`. -/
theorem cutint_bound {a c : ℝ} {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    {lam μ : ℝ} (hμ0 : 0 ≤ μ) {K₀ : ℕ} (j : ℕ) (h11a : P11a N (aff a c θ) lam μ K₀ j)
    (h14 : P14 N (aff a c θ) (affExt a c θ) lam j) :
    ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (ηB N (j + 1)) (affExt a c θ t) (lvC lam (j + 1)) p) ≤
      ENNReal.ofReal (6 * gradBd N (j + 1) ^ 2) * ENNReal.ofReal (μ ^ (N * max j K₀)) := by
  have hsub : Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0 ⊆ Ik j :=
    (Ioc_subset_Ik (j + 1)).trans (Ik_antitone (Nat.le_succ j))
  calc ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (ηB N (j + 1)) (affExt a c θ t) (lvC lam (j + 1)) p)
      ≤ ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ENNReal.ofReal (gradBd N (j + 1) ^ 2) *
          (ENNReal.ofReal 3 * ∫⁻ x, ‖gk N (aff a c θ) lam j t x‖ₑ ^ (2 : ℝ)) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
        refine (cutoff_le_bulk j lam t).trans ?_
        gcongr
        exact bulk_le_trace hθm j h14 (r := 2) (by norm_num) (hsub ht)
    _ ≤ ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ENNReal.ofReal (gradBd N (j + 1) ^ 2) *
          (ENNReal.ofReal 3 * ENNReal.ofReal (μ ^ (N * max j K₀))) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
        gcongr
        refine le_trans (le_of_eq ?_) (h11a t (hsub ht))
        refine lintegral_congr fun x => ?_
        rw [enorm_rpow_two_eq, gk, mul_pow]
    _ = ENNReal.ofReal (gradBd N (j + 1) ^ 2) *
        (ENNReal.ofReal 3 * ENNReal.ofReal (μ ^ (N * max j K₀))) *
          volume (Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (gradBd N (j + 1) ^ 2) *
        (ENNReal.ofReal 3 * ENNReal.ofReal (μ ^ (N * max j K₀))) *
          ENNReal.ofReal 2 := by gcongr; exact volume_Ioc_le _
    _ = ENNReal.ofReal (6 * gradBd N (j + 1) ^ 2) * ENNReal.ofReal (μ ^ (N * max j K₀)) := by
        have h0 := one_le_gradBd (N := N) (j + 1)
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem pow_max_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {m m' : ℕ} (h : m ≤ m') (n : ℕ) :
    μ ^ (n * m') ≤ μ ^ (n * m) :=
  pow_le_pow_of_le_one hμ0 hμ1 (Nat.mul_le_mul_left n h)

/-- **Step 7, the `L^{2+2/N}` mass**: `Y_{j+1} ≤ CT (1 + 6 L_{j+1}²) μ^{(N+1) max(j, K₀)}`. -/
theorem Yq_bound (hN : 2 ≤ N) {CT : ℝ} (hCT0 : 0 ≤ CT)
    (hCT : ∀ θ₀ : E → ℝ, MemLp θ₀ 2 volume → ∀ η : P → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∀ k : ℝ, eLpNorm (fun x => η (pt x 0) * max (θ₀ x - k) 0) (traceExp N) volume ^ 2 ≤
        ENNReal.ofReal CT *
          ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
            ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p)))
    {a c : ℝ} (ha : 0 < a) {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hL2 : ∀ t, MemLp (θ t) 2) {lam μ : ℝ} {K₀ : ℕ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ)
    (h11a' : P11a N (aff a c θ) lam μ K₀ (j + 1)) (h11b' : P11b N (affExt a c θ) lam μ K₀ (j + 1))
    (h11a : P11a N (aff a c θ) lam μ K₀ j) (h14 : P14 N (aff a c θ) (affExt a c θ) lam j) :
    Yq N (aff a c θ) lam (j + 1) ≤
      ENNReal.ofReal (CT * (1 + 6 * gradBd N (j + 1) ^ 2)) *
        ENNReal.ofReal (μ ^ ((N + 1) * max j K₀)) := by
  have hN0 : 0 < N := by omega
  have hηc := isBoxCutoff_ηB (N := N) (j + 1)
  have hB : ∀ t ∈ Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ∫⁻ x, ENNReal.ofReal
      ((ηB N (j + 1) (pt x 0) * max (aff a c θ t x - lvC lam (j + 1)) 0) ^ 2) ≤
      ENNReal.ofReal (μ ^ (N * max (j + 1) K₀)) := fun t ht => by
    refine le_trans (le_of_eq ?_) (h11a' t (Ioc_subset_Ik _ ht))
    exact lintegral_congr fun x => by rw [mul_pow]
  have h := lintegral_trace_rpow_le hN hCT ha hθm hL2 (hηc.1.of_le (by norm_num)) hηc.2.1
    (lvC lam (j + 1)) measurableSet_Ioc ENNReal.ofReal_ne_top hB
  refine h.trans ?_
  have hc := cutint_bound hθm hμ0 j h11a h14
  have hm1 : μ ^ (N * max (j + 1) K₀) ≤ μ ^ (N * max j K₀) :=
    pow_max_le hμ0 hμ1 (max_le_max (Nat.le_succ j) le_rfl) N
  have hroot : (ENNReal.ofReal (μ ^ (N * max (j + 1) K₀))) ^ (1 / (N : ℝ)) ≤
      ENNReal.ofReal (μ ^ max j K₀) := by
    calc (ENNReal.ofReal (μ ^ (N * max (j + 1) K₀))) ^ (1 / (N : ℝ))
        ≤ (ENNReal.ofReal (μ ^ (N * max j K₀))) ^ (1 / (N : ℝ)) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hm1) (by positivity)
      _ = ENNReal.ofReal (μ ^ max j K₀) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [mul_comm, pow_mul, one_div, Real.pow_rpow_inv_natCast (by positivity) hN0.ne']
  calc (ENNReal.ofReal (μ ^ (N * max (j + 1) K₀))) ^ (1 / (N : ℝ)) * ENNReal.ofReal CT *
        ((∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (truncGradSq (ηB N (j + 1)) (affExt a c θ t) (lvC lam (j + 1)) p)) +
          ∫⁻ t in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 1)) 0, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq (ηB N (j + 1)) (affExt a c θ t) (lvC lam (j + 1)) p))
      ≤ ENNReal.ofReal (μ ^ max j K₀) * ENNReal.ofReal CT *
        (ENNReal.ofReal (μ ^ (N * max j K₀)) +
          ENNReal.ofReal (6 * gradBd N (j + 1) ^ 2) * ENNReal.ofReal (μ ^ (N * max j K₀))) := by
        gcongr
        exact h11b'.trans (ENNReal.ofReal_le_ofReal hm1)
    _ = ENNReal.ofReal (CT * (1 + 6 * gradBd N (j + 1) ^ 2)) *
        ENNReal.ofReal (μ ^ ((N + 1) * max j K₀)) := by
        have h0 := one_le_gradBd (N := N) (j + 1)
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
        congr 1
        rw [show (N + 1) * max j K₀ = max j K₀ + N * max j K₀ by ring, pow_add]
        ring

/-- The constant `Ξ_k` of the recurrence `X_k ≤ Ξ_k μ^{(N+1)(k−3)}`. -/
def xiC (N : ℕ) (lam Φ CT : ℝ) (k : ℕ) : ℝ :=
  2 ^ k / lam * (2 ^ (k + 1) + 8 * max Φ 0 * gradBd N k ^ 2) * (CT * (1 + 6 * gradBd N k ^ 2))

/-- **Steps 6–7**: from (11a), (11b) at `j, j+1, j+2` and (14) at `j, j+1`, the quantities of
(11a), (11b) at `j + 3` are bounded by `Ξ_{j+3} μ^{(N+1) max(j, K₀)}`. -/
theorem recurrence (hN : 2 ≤ N) {CT : ℝ} (hCT0 : 0 ≤ CT)
    (hCT : ∀ θ₀ : E → ℝ, MemLp θ₀ 2 volume → ∀ η : P → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∀ k : ℝ, eLpNorm (fun x => η (pt x 0) * max (θ₀ x - k) 0) (traceExp N) volume ^ 2 ≤
        ENNReal.ofReal CT *
          ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
            ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p)))
    {Φ a c : ℝ} (ha : 0 < a) {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hL2 : ∀ t, MemLp (θ t) 2) (hE : LocalEnergyExt Φ (aff a c θ) (affExt a c θ) (-4) 0 4)
    {lam μ : ℝ} {K₀ : ℕ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ)
    (h11a0 : P11a N (aff a c θ) lam μ K₀ j)
    (h11a1 : P11a N (aff a c θ) lam μ K₀ (j + 1)) (h11b1 : P11b N (affExt a c θ) lam μ K₀ (j + 1))
    (h11a2 : P11a N (aff a c θ) lam μ K₀ (j + 2)) (h11b2 : P11b N (affExt a c θ) lam μ K₀ (j + 2))
    (h14_0 : P14 N (aff a c θ) (affExt a c θ) lam j)
    (h14_1 : P14 N (aff a c θ) (affExt a c θ) lam (j + 1)) :
    ∀ t ∈ Ik (j + 3),
      (∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 3)) 0, ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (truncGradSq (ηB N (j + 3)) (affExt a c θ s) (lvC lam (j + 3)) p)) +
        ∫⁻ x, ENNReal.ofReal (ηB N (j + 3) (pt x 0) ^ 2 * max (aff a c θ t x -
          lvC lam (j + 3)) 0 ^ 2) ≤
      ENNReal.ofReal (xiC N lam Φ CT (j + 3)) * ENNReal.ofReal (μ ^ ((N + 1) * max j K₀)) := by
  intro t ht
  set k := j + 3 with hk
  set β := ENNReal.ofReal (μ ^ ((N + 1) * max j K₀))
  set L := gradBd N k
  have hL0 := one_le_gradBd (N := N) k
  -- the two `Y` bounds
  have hLmono : ∀ j', j' ≤ k → CT * (1 + 6 * gradBd N j' ^ 2) ≤ CT * (1 + 6 * L ^ 2) := by
    intro j' hj'
    have h1 := gradBd_mono (N := N) hj'
    have h2 := one_le_gradBd (N := N) j'
    exact mul_le_mul_of_nonneg_left (by nlinarith) hCT0
  have hY2 : Yq N (aff a c θ) lam (j + 2) ≤ ENNReal.ofReal (CT * (1 + 6 * L ^ 2)) * β := by
    refine (Yq_bound hN hCT0 hCT ha hθm hL2 hμ0 hμ1 (j + 1) h11a2 h11b2 h11a1 h14_1).trans ?_
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hLmono _ (by omega)))
      (ENNReal.ofReal_le_ofReal (pow_max_le hμ0 hμ1 (max_le_max (Nat.le_succ j) le_rfl) _))
      bot_le bot_le
  have hY1 : Yq N (aff a c θ) lam (j + 1) ≤ ENNReal.ofReal (CT * (1 + 6 * L ^ 2)) * β := by
    refine (Yq_bound hN hCT0 hCT ha hθm hL2 hμ0 hμ1 j h11a1 h11b1 h11a0 h14_0).trans ?_
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hLmono _ (by omega))) le_rfl bot_le bot_le
  -- the averaged energy inequality on `J = (−1 − 2^{−j−2}, −1 − 2^{−j−3})`
  have hαβ : (-1 - (1 / 2 : ℝ) ^ (j + 2)) < -1 - (1 / 2 : ℝ) ^ (j + 3) := by
    have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (show j + 2 < j + 3 by omega)
    linarith
  have hp2 : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp3 : 0 < (1 / 2 : ℝ) ^ (j + 3) := by positivity
  have hav := energy_avg hE (isBoxCutoff_ηB k) (lvC lam k) (α := -1 - (1 / 2 : ℝ) ^ (j + 2))
    (β := -1 - (1 / 2 : ℝ) ^ (j + 3)) (by linarith) hαβ (by linarith) t ht
  have hdiff : (-1 - (1 / 2 : ℝ) ^ (j + 3) - (-1 - (1 / 2 : ℝ) ^ (j + 2))) =
      (1 / 2 : ℝ) ^ (j + 3) := by
    rw [pow_succ]; ring
  rw [hdiff] at hav
  refine hav.trans ?_
  have hJ : Set.Ioo (-1 - (1 / 2 : ℝ) ^ (j + 2)) (-1 - (1 / 2 : ℝ) ^ (j + 3)) ⊆
      Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0 :=
    Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (by linarith))
  have hcheb := cheb_bound hN (u := aff a c θ) hlam0 hlam1 (j + 2)
    (T' := Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0) le_rfl
  -- (i) the averaged boundary term
  have hA : ∫⁻ t₁ in Set.Ioo (-1 - (1 / 2 : ℝ) ^ (j + 2)) (-1 - (1 / 2 : ℝ) ^ (j + 3)), ∫⁻ x,
      ENNReal.ofReal (ηB N k (pt x 0) ^ 2 * max (aff a c θ t₁ x - lvC lam k) 0 ^ 2) ≤
      ENNReal.ofReal (2 ^ k / lam) * Yq N (aff a c θ) lam (j + 2) := by
    refine le_trans (lintegral_mono fun t₁ => bottom_le_sCube (j + 2) _ _ _) ?_
    exact (lintegral_mono_set hJ).trans hcheb
  -- (ii) the boundary gradient term
  have hbc : ∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0, ∫⁻ x,
      ENNReal.ofReal (‖fderiv ℝ (ηB N k) (pt x 0)‖ ^ 2 * max (aff a c θ s x - lvC lam k) 0 ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (2 ^ k / lam) * Yq N (aff a c θ) lam (j + 2)) := by
    refine le_trans (lintegral_mono fun s => bc_le_sCube (j + 2) _ _ _) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  -- (iii) the bulk cutoff term
  have hcut : ∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0, ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq (ηB N k) (affExt a c θ s) (lvC lam k) p) ≤
      ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (2 ^ k / lam) *
        (ENNReal.ofReal 3 * Yq N (aff a c θ) lam (j + 1))) := by
    set δk : ℝ := lam * (1 / 2 : ℝ) ^ k
    have hδk0 : 0 < δk := by positivity
    have hδk1 : δk ≤ 1 := by
      have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
      calc δk ≤ 1 / 2 * 1 := mul_le_mul hlam1 this (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    have hinv : δk⁻¹ = 2 ^ k / lam := by
      simp only [δk]; rw [mul_inv, one_div, inv_pow, inv_inv]; ring
    have hsub : Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0 ⊆ Ik (j + 1) :=
      (Ioc_subset_Ik (j + 2)).trans (Ik_antitone (Nat.le_succ (j + 1)))
    -- pointwise Chebyshev inside the indicator
    have hpt : ∀ (s : ℝ) (q : E × ℝ),
        (sCube N k ×ˢ Set.Ioc (0 : ℝ) 2).indicator
          (fun q : E × ℝ => ‖max (affExt a c θ s (WithLp.toLp 2 q) - lvC lam k) 0‖ₑ ^ (2 : ℝ)) q ≤
        ENNReal.ofReal δk⁻¹ * (sCube N (j + 2) ×ˢ Set.Ioc (0 : ℝ) 2).indicator
          (fun q : E × ℝ => ‖max (affExt a c θ s (WithLp.toLp 2 q) - lvC lam (j + 2)) 0‖ₑ ^
            (2 + 2 / (N : ℝ))) q := by
      intro s q
      by_cases hq : q ∈ sCube N k ×ˢ Set.Ioc (0 : ℝ) 2
      · have hq' : q ∈ sCube N (j + 2) ×ˢ Set.Ioc (0 : ℝ) 2 :=
          ⟨fun i => (hq.1 i).trans (srad_antitone (by omega)), hq.2⟩
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq', enorm_rpow_two_eq]
        have h := ofReal_max_sq_le_rpow hN hδk0 hδk1 (affExt a c θ s (WithLp.toLp 2 q) - lvC lam k)
        rwa [show affExt a c θ s (WithLp.toLp 2 q) - lvC lam k + δk =
          affExt a c θ s (WithLp.toLp 2 q) - lvC lam (j + 2) by
            rw [show k = (j + 2) + 1 from rfl, lvC_succ]; ring] at h
      · rw [Set.indicator_of_notMem hq]; exact bot_le
    calc ∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0, ∫⁻ p in upperHalfSpace E,
          ENNReal.ofReal (cutoffGradSq (ηB N k) (affExt a c θ s) (lvC lam k) p)
        ≤ ∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0, ENNReal.ofReal (L ^ 2) *
            (ENNReal.ofReal δk⁻¹ * (ENNReal.ofReal 3 *
              ∫⁻ x, ‖gk N (aff a c θ) lam (j + 1) s x‖ₑ ^ (2 + 2 / (N : ℝ)))) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
          refine (cutoff_le_bulk (j + 2) lam s).trans ?_
          gcongr
          calc _ ≤ ∫⁻ p in upperHalfSpace E, ENNReal.ofReal δk⁻¹ *
                (sCube N (j + 2) ×ˢ Set.Ioc (0 : ℝ) 2).indicator
                  (fun q : E × ℝ => ‖max (affExt a c θ s (WithLp.toLp 2 q) - lvC lam (j + 2)) 0‖ₑ ^
                    (2 + 2 / (N : ℝ))) (WithLp.ofLp p) := lintegral_mono fun p => hpt s _
            _ = ENNReal.ofReal δk⁻¹ * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal δk⁻¹ * (ENNReal.ofReal 3 *
                ∫⁻ x, ‖gk N (aff a c θ) lam (j + 1) s x‖ₑ ^ (2 + 2 / (N : ℝ))) := by
                gcongr
                exact bulk_le_trace hθm (j + 1) h14_1 (by
                  have : (2 : ℝ) / N ≥ 0 := by positivity
                  linarith) (hsub hs)
      _ ≤ ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal δk⁻¹ * (ENNReal.ofReal 3 *
            Yq N (aff a c θ) lam (j + 1))) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          refine lintegral_mono_set (Set.Ioc_subset_Ioc_left ?_)
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (show j + 1 ≤ j + 2 by omega)
          linarith
      _ = _ := by rw [hinv]
  -- assembly
  have hΦ : ENNReal.ofReal Φ ≤ ENNReal.ofReal (max Φ 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  set C₁ := ENNReal.ofReal (CT * (1 + 6 * L ^ 2))
  have hinv2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 3))⁻¹ = ENNReal.ofReal (2 ^ k) := by
    congr 1; rw [one_div, inv_pow, inv_inv]
  rw [hinv2]
  calc ENNReal.ofReal (2 ^ k) * (2 * ∫⁻ t₁ in Set.Ioo (-1 - (1 / 2 : ℝ) ^ (j + 2))
          (-1 - (1 / 2 : ℝ) ^ (j + 3)), ∫⁻ x,
          ENNReal.ofReal (ηB N k (pt x 0) ^ 2 * max (aff a c θ t₁ x - lvC lam k) 0 ^ 2)) +
        2 * (ENNReal.ofReal Φ * ((∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0, ∫⁻ x,
            ENNReal.ofReal (‖fderiv ℝ (ηB N k) (pt x 0)‖ ^ 2 *
              max (aff a c θ s x - lvC lam k) 0 ^ 2)) +
          ∫⁻ s in Set.Ioc (-1 - (1 / 2 : ℝ) ^ (j + 2)) 0, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq (ηB N k) (affExt a c θ s) (lvC lam k) p)))
      ≤ ENNReal.ofReal (2 ^ k) * (2 * (ENNReal.ofReal (2 ^ k / lam) * (C₁ * β))) +
        2 * (ENNReal.ofReal (max Φ 0) * (ENNReal.ofReal (L ^ 2) *
          (ENNReal.ofReal (2 ^ k / lam) * (C₁ * β)) +
          ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (2 ^ k / lam) * (ENNReal.ofReal 3 *
            (C₁ * β))))) := by
        gcongr
        · exact hA.trans (by gcongr)
        · exact hbc.trans (by gcongr)
        · exact hcut.trans (by gcongr)
    _ = ENNReal.ofReal (xiC N lam Φ CT k) * β := by
        simp only [C₁, β, xiC]
        rw [← ENNReal.ofReal_ofNat 2]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
        congr 1
        ring

/-! ### Lemma 7: the numerics -/

/-- **The height ratio `δ`** (first inequality of Lemma 7): with `δ = 1/(2r)`,
`r = max(2, 8A/π)`, `A = 16√2 N/λ`, the lateral barrier is `≤ λ 2^{−k−2}` at distance
`2^{−k−3}` from the faces of a box of height `δ^{k+1}`. -/
theorem exists_delta (hN0 : 0 < N) {lam : ℝ} (hlam0 : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ k : ℕ,
      4 * √2 * N * exp (-(π / (2 * δ ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 3))) ≤
        lam * (1 / 2 : ℝ) ^ (k + 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  set A : ℝ := 16 * √2 * N / lam
  have hA : 0 < A := by positivity
  set r : ℝ := max 2 (8 * A / π)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hrA : 8 * A / π ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  refine ⟨1 / (2 * r), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  intro k
  have hexp : π / (2 * (1 / (2 * r)) ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 3) = π * r ^ (k + 1) / 8 := by
    rw [one_div, inv_pow, one_div, inv_pow, mul_pow]
    field_simp
    ring
  rw [hexp]
  have hAr : A ≤ π * r / 8 := by
    rw [div_le_iff₀ (by positivity)] at hrA; linarith
  have hrk : (2 : ℝ) ^ k ≤ r ^ k := pow_le_pow_left₀ (by norm_num) hr2 k
  have h1 : A * 2 ^ k ≤ exp (π * r ^ (k + 1) / 8) := by
    have e : π * r ^ (k + 1) / 8 = π * r / 8 * r ^ k := by rw [pow_succ]; ring
    have h := Real.add_one_le_exp (π * r ^ (k + 1) / 8)
    have : A * 2 ^ k ≤ π * r / 8 * r ^ k := mul_le_mul hAr hrk (by positivity) (by positivity)
    linarith
  have h2 : exp (-(π * r ^ (k + 1) / 8)) ≤ 1 / (A * 2 ^ k) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  calc 4 * √2 * N * exp (-(π * r ^ (k + 1) / 8)) ≤ 4 * √2 * N * (1 / (A * 2 ^ k)) := by
        gcongr
    _ = lam * (1 / 2 : ℝ) ^ (k + 2) := by
        rw [div_pow, one_pow]
        simp only [A]
        field_simp
        ring

/-- `D^{k+2} w^{max(k,K₀)} ≤ D^{K₀+2} w` for `D ≥ 1`, `0 ≤ w`, `D w ≤ 1`, `K₀ ≥ 1`. -/
theorem pow_mul_pow_max_le {D w : ℝ} (hD : 1 ≤ D) (hw : 0 ≤ w) (hDw : D * w ≤ 1) {K₀ : ℕ}
    (hK₀ : 1 ≤ K₀) (k : ℕ) : D ^ (k + 2) * w ^ max k K₀ ≤ D ^ (K₀ + 2) * w := by
  have hw1 : w ≤ 1 := by nlinarith
  have hD0 : 0 ≤ D := by linarith
  have h4 : w ^ K₀ ≤ w := by simpa using pow_le_pow_of_le_one hw hw1 hK₀
  rcases le_or_gt k K₀ with hk | hk
  · rw [max_eq_right hk]
    have : D ^ (k + 2) ≤ D ^ (K₀ + 2) := pow_le_pow_right₀ hD (by omega)
    exact mul_le_mul this h4 (by positivity) (by positivity)
  · rw [max_eq_left hk.le]
    have e1 : D ^ (k + 2) * w ^ k = D ^ 2 * (D * w) ^ k := by rw [mul_pow, pow_add]; ring
    have e2 : D ^ (K₀ + 2) * w ^ K₀ = D ^ 2 * (D * w) ^ K₀ := by rw [mul_pow, pow_add]; ring
    have h3 : (D * w) ^ k ≤ (D * w) ^ K₀ := pow_le_pow_of_le_one (by positivity) hDw hk.le
    calc D ^ (k + 2) * w ^ k = D ^ 2 * (D * w) ^ k := e1
      _ ≤ D ^ 2 * (D * w) ^ K₀ := by gcongr
      _ = D ^ (K₀ + 2) * w ^ K₀ := e2.symm
      _ ≤ D ^ (K₀ + 2) * w := by gcongr

/-- **The bound `μ`** (second inequality of Lemma 7): `√(c_N δ^{−(k+2)N}) √(μ^{N max(k,K₀)}) ≤
λ 2^{−k−2}` for all `k`, with `μ ≤ 1/C²` additionally. -/
theorem exists_mu (hN0 : 0 < N) {δ lam cN C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam0 : 0 < lam)
    (hcN : 0 ≤ cN) (hC : 1 ≤ C) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ ≤ 1 / C ^ 2 ∧ ∀ k : ℕ,
      √(cN / (δ ^ (k + 2)) ^ N) * √(μ ^ (N * max k K₀)) ≤ lam * (1 / 2 : ℝ) ^ (k + 2) := by
  set D : ℝ := 4 / δ ^ N
  have hD : 1 ≤ D := by
    have : δ ^ N ≤ 1 := pow_le_one₀ hδ0.le hδ1
    rw [le_div_iff₀ (by positivity)]; linarith
  set w₀ : ℝ := min (1 / D) (lam ^ 2 / (D ^ (K₀ + 2) * cN + 1))
  have hw₀ : 0 < w₀ := lt_min (by positivity) (by positivity)
  set μ : ℝ := min (1 / C ^ 2) w₀
  have hμ0 : 0 < μ := lt_min (by positivity) hw₀
  have hμw : μ ≤ w₀ := min_le_right _ _
  have hμ1 : μ ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  refine ⟨μ, hμ0, hμ1, min_le_left _ _, fun k => ?_⟩
  have hμN : μ ^ N ≤ w₀ := (pow_le_of_le_one hμ0.le hμ1 hN0.ne').trans hμw
  have hw₁ : w₀ ≤ 1 / D := min_le_left _ _
  have hw₂ : w₀ ≤ lam ^ 2 / (D ^ (K₀ + 2) * cN + 1) := min_le_right _ _
  -- square the inequality
  have hpos : 0 ≤ cN / (δ ^ (k + 2)) ^ N * μ ^ (N * max k K₀) := by positivity
  rw [← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (by positivity : 0 ≤ lam * (1 / 2 : ℝ) ^ (k + 2))]
  refine Real.sqrt_le_sqrt ?_
  have e1 : cN / (δ ^ (k + 2)) ^ N = cN / 4 ^ (k + 2) * D ^ (k + 2) := by
    simp only [D]; rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (k + 2) N, pow_mul]
    field_simp
  have e2 : μ ^ (N * max k K₀) = (μ ^ N) ^ max k K₀ := by rw [pow_mul]
  rw [e1, e2]
  have hkey : D ^ (k + 2) * (μ ^ N) ^ max k K₀ ≤ D ^ (K₀ + 2) * μ ^ N := by
    refine pow_mul_pow_max_le hD (by positivity) ?_ hK₀ k
    calc D * μ ^ N ≤ D * (1 / D) := by gcongr; exact hμN.trans hw₁
      _ = 1 := by field_simp
  have hfin : cN * (D ^ (K₀ + 2) * μ ^ N) ≤ lam ^ 2 := by
    calc cN * (D ^ (K₀ + 2) * μ ^ N) ≤ cN * (D ^ (K₀ + 2) * (lam ^ 2 /
        (D ^ (K₀ + 2) * cN + 1))) := by
          gcongr; exact hμN.trans hw₂
      _ ≤ lam ^ 2 := by
          rw [← mul_assoc, mul_comm cN, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg lam]
  calc cN / 4 ^ (k + 2) * D ^ (k + 2) * (μ ^ N) ^ max k K₀
      = (1 / 4 ^ (k + 2)) * (cN * (D ^ (k + 2) * (μ ^ N) ^ max k K₀)) := by ring
    _ ≤ (1 / 4 ^ (k + 2)) * (cN * (D ^ (K₀ + 2) * μ ^ N)) := by gcongr
    _ ≤ (1 / 4 ^ (k + 2)) * lam ^ 2 := by gcongr
    _ = (lam * (1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, div_pow, one_pow, ← pow_mul,
          show (2 : ℝ) ^ ((k + 2) * 2) = 4 ^ (k + 2) by rw [mul_comm, pow_mul]; norm_num]
        ring

/-- The constant `A = (N+1)² stBound²` and the bound `Ξ_k ≤ D 32^k`. -/
def xiD (N : ℕ) (lam Φ CT : ℝ) : ℝ :=
  (2 + 128 * max Φ 0 * ((N + 1) ^ 2 * stBound ^ 2)) *
    (CT * (1 + 96 * ((N + 1) ^ 2 * stBound ^ 2))) /
    lam

theorem xiC_le_xiD {lam Φ CT : ℝ} (hlam0 : 0 < lam) (hCT0 : 0 ≤ CT) (k : ℕ) :
    xiC N lam Φ CT k ≤ xiD N lam Φ CT * 32 ^ k := by
  set A : ℝ := (N + 1) ^ 2 * stBound ^ 2
  have hA : 0 ≤ A := by positivity
  have hL : gradBd N k ^ 2 = 16 * A * 4 ^ k := by
    have h2 : ((2 : ℝ) ^ (k + 2)) ^ 2 = 16 * 4 ^ k := by
      rw [← pow_mul, show (k + 2) * 2 = 2 * k + 4 by ring, pow_add, pow_mul]; norm_num; ring
    simp only [gradBd, A]; rw [mul_pow, mul_pow, h2]; ring
  have hΦ : 0 ≤ max Φ 0 := le_max_right _ _
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 * 4 ^ k := by
    rw [pow_succ]; have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) k
    linarith
  unfold xiC xiD
  rw [hL]
  have h32 : (32 : ℝ) ^ k = 2 ^ k * 4 ^ k * 4 ^ k := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [h32]
  have e1 : (2 : ℝ) ^ (k + 1) + 8 * max Φ 0 * (16 * A * 4 ^ k) ≤
      (2 + 128 * max Φ 0 * A) * 4 ^ k := by
    nlinarith [mul_nonneg hΦ hA]
  have e2 : CT * (1 + 6 * (16 * A * 4 ^ k)) ≤ CT * (1 + 96 * A) * 4 ^ k := by
    have : 1 + 6 * (16 * A * 4 ^ k) ≤ (1 + 96 * A) * 4 ^ k := by nlinarith
    calc CT * (1 + 6 * (16 * A * 4 ^ k)) ≤ CT * ((1 + 96 * A) * 4 ^ k) :=
          mul_le_mul_of_nonneg_left this hCT0
      _ = CT * (1 + 96 * A) * 4 ^ k := by ring
  have hpos1 : 0 ≤ (2 : ℝ) ^ k / lam := by positivity
  calc 2 ^ k / lam * (2 ^ (k + 1) + 8 * max Φ 0 * (16 * A * 4 ^ k)) *
      (CT * (1 + 6 * (16 * A * 4 ^ k)))
      ≤ 2 ^ k / lam * ((2 + 128 * max Φ 0 * A) * 4 ^ k) * (CT * (1 + 96 * A) * 4 ^ k) := by
        gcongr
    _ = (2 + 128 * max Φ 0 * A) * (CT * (1 + 96 * A)) / lam * (2 ^ k * 4 ^ k * 4 ^ k) := by ring

/-- **The recurrence numerics** (third inequality of Lemma 7): with `C = 32 max(D, 1)`,
`μ ≤ 1/C²` and `K₀ = 6N + 6`, `Ξ_{j+3} μ^{(N+1) max(j,K₀)} ≤ μ^{N max(j+3, K₀)}` for
`j + 3 ≥ K₀`. -/
theorem rec_numerics {lam Φ CT μ : ℝ} (hlam0 : 0 < lam) (hCT0 : 0 ≤ CT) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμC : μ ≤ 1 / (32 * max (xiD N lam Φ CT) 1) ^ 2) {K₀ : ℕ} (hK₀ : K₀ = 6 * N + 6) (j : ℕ)
    (hj : K₀ ≤ j + 3) :
    xiC N lam Φ CT (j + 3) * μ ^ ((N + 1) * max j K₀) ≤ μ ^ (N * max (j + 3) K₀) := by
  set C : ℝ := 32 * max (xiD N lam Φ CT) 1
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ max (xiD N lam Φ CT) 1 := le_max_right _ _
    simp only [C]; linarith
  have hxi : xiC N lam Φ CT (j + 3) ≤ C ^ (j + 3) := by
    refine (xiC_le_xiD hlam0 hCT0 (j + 3)).trans ?_
    have h1 : xiD N lam Φ CT ≤ max (xiD N lam Φ CT) 1 := le_max_left _ _
    have h2 : max (xiD N lam Φ CT) 1 ≤ max (xiD N lam Φ CT) 1 ^ (j + 3) :=
      le_self_pow₀ (le_max_right _ _) (by omega)
    calc xiD N lam Φ CT * 32 ^ (j + 3) ≤ max (xiD N lam Φ CT) 1 ^ (j + 3) * 32 ^ (j + 3) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = C ^ (j + 3) := by rw [← mul_pow]; ring
  have hmax3 : max (j + 3) K₀ = j + 3 := max_eq_left hj
  have hj' : 6 * N + 3 ≤ j := by omega
  rw [hmax3]
  have hμj : μ ^ ((N + 1) * max j K₀) ≤ μ ^ ((N + 1) * j) :=
    pow_le_pow_of_le_one hμ0.le hμ1 (Nat.mul_le_mul_left _ (le_max_left _ _))
  have hsplit : (N + 1) * j = N * (j + 3) + (j - 3 * N) := by
    have : 3 * N ≤ j := by omega
    zify [this]; ring
  calc xiC N lam Φ CT (j + 3) * μ ^ ((N + 1) * max j K₀)
      ≤ C ^ (j + 3) * μ ^ ((N + 1) * j) := mul_le_mul hxi hμj (by positivity) (by positivity)
    _ = (C ^ (j + 3) * μ ^ (j - 3 * N)) * μ ^ (N * (j + 3)) := by rw [hsplit, pow_add]; ring
    _ ≤ 1 * μ ^ (N * (j + 3)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc C ^ (j + 3) * μ ^ (j - 3 * N) ≤ C ^ (j + 3) * (1 / C ^ 2) ^ (j - 3 * N) := by
              gcongr
          _ = C ^ (j + 3) / C ^ (2 * (j - 3 * N)) := by
              rw [one_div, inv_pow, ← pow_mul, div_eq_mul_inv]
          _ ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact pow_le_pow_right₀ hC1 (by omega)
    _ = μ ^ (N * (j + 3)) := one_mul _

/-! ### The main induction -/

/-- The full induction hypothesis `P k`. -/
def Pk (N : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (U : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ) (lam δ μ : ℝ) (K₀ k : ℕ) : Prop :=
  P11a N u lam μ K₀ k ∧ P11b N U lam μ K₀ k ∧ P12 N U lam δ k

/-- **Lemma 6, the induction**: under the numerical conditions (N1)–(N3), (E1)–(E2),
`P k` holds for every `k`. -/
theorem lemma6_induction (hN : 2 ≤ N) {CT : ℝ} (hCT0 : 0 ≤ CT)
    (hCT : ∀ θ₀ : E → ℝ, MemLp θ₀ 2 volume → ∀ η : P → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∀ k : ℝ, eLpNorm (fun x => η (pt x 0) * max (θ₀ x - k) 0) (traceExp N) volume ^ 2 ≤
        ENNReal.ofReal CT *
          ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
            ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p)))
    {Φ a c : ℝ} (ha : 0 < a) {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hL2 : ∀ t, MemLp (θ t) 2) (hE : LocalEnergyExt Φ (aff a c θ) (affExt a c θ) (-4) 0 4)
    (hle : ∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2)
    {lam δ μ ε₀ : ℝ} {K₀ : ℕ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hlam : 2 * lam = boxBarrierLow N (7 / 2) (7 / 2) 3 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hK₀ : 3 ≤ K₀) (hε₀ : 0 ≤ ε₀)
    (hN1 : ∀ k : ℕ, 4 * √2 * N * exp (-(π / (2 * δ ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 3))) ≤
      lam * (1 / 2 : ℝ) ^ (k + 2))
    (hN2 : ∀ k : ℕ, √(halfSpacePoissonConst N / (δ ^ (k + 2)) ^ N) * √(μ ^ (N * max k K₀)) ≤
      lam * (1 / 2 : ℝ) ^ (k + 2))
    (hN3 : ∀ j : ℕ, K₀ ≤ j + 3 →
      xiC N lam Φ CT (j + 3) * μ ^ ((N + 1) * max j K₀) ≤ μ ^ (N * max (j + 3) K₀))
    (hE1 : (1 + 4 * max Φ 0 * gradBd N K₀ ^ 2) * ε₀ ≤ μ ^ (N * K₀))
    (hE2 : √(halfSpacePoissonConst N / δ ^ N) *
        √((1 + 4 * max Φ 0 * ((4 * N + 1) * stBound) ^ 2) * ε₀) ≤
      2 * lam)
    (hsmall : (∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (a * ext θ q + c) 0 ^ 2)) +
      (∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (a * θ q.1 q.2 + c) 0 ^ 2)) ≤
        ENNReal.ofReal ε₀) :
    ∀ k, Pk N (aff a c θ) (affExt a c θ) lam δ μ K₀ k := by
  have hN0 : 0 < N := by omega
  have hu : Measurable (Function.uncurry (aff a c θ)) := measurable_aff hθm
  have hU : Measurable (Function.uncurry (affExt a c θ)) := measurable_affExt hθm
  have hsmall' : (∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (affExt a c θ q.1 q.2) 0 ^ 2)) +
      (∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (aff a c θ q.1 q.2) 0 ^ 2)) ≤
        ENNReal.ofReal ε₀ := hsmall
  -- the initial bounds (11a), (11b) for `k ≤ K₀`
  have hinit : ∀ k, k ≤ K₀ → P11a N (aff a c θ) lam μ K₀ k ∧ P11b N (affExt a c θ) lam μ K₀ k := by
    intro k hk
    have hlvC0 := lvC_nonneg hlam0.le (by linarith) k
    have hb := init_bound hu hU hE (isBoxCutoff_ηB k) (norm_fderiv_ηB_le k)
      (fun p => by rw [abs_of_nonneg (ηB_nonneg k p)]; exact ηB_le_one k p) hlvC0 hε₀ hsmall'
    have hbound : ENNReal.ofReal ((1 + 4 * max Φ 0 * gradBd N k ^ 2) * ε₀) ≤
        ENNReal.ofReal (μ ^ (N * max k K₀)) := by
      rw [max_eq_right hk]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hE1)
      have h1 := gradBd_mono (N := N) hk
      have h2 := one_le_gradBd (N := N) k
      have h3 : 0 ≤ max Φ 0 := le_max_right _ _
      have h4 : max Φ 0 * gradBd N k ^ 2 ≤ max Φ 0 * gradBd N K₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) h3
      exact mul_le_mul_of_nonneg_right (by linarith) hε₀
    have hsub : Ik k ⊆ Set.Icc (-2 : ℝ) 0 := fun t ht => by
      simp only [Ik, Set.mem_Icc] at ht
      have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
      exact ⟨by linarith [ht.1], ht.2⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · exact (le_add_self.trans (hb t (hsub ht))).trans hbound
    · have ht0 : (0 : ℝ) ∈ Ik k := ⟨by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k], le_rfl⟩
      refine le_trans ?_ ((le_self_add.trans (hb 0 (hsub ht0))).trans hbound)
      refine lintegral_mono_set (Set.Ioc_subset_Ioc_left ?_)
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := k)]
  -- (12) at `k = 0`
  have h12_0 : P12 N (affExt a c θ) lam δ 0 := by
    set L' : ℝ := (4 * N + 1) * stBound
    set B : ℝ := (1 + 4 * max Φ 0 * L' ^ 2) * ε₀
    have hB : 0 ≤ B := by have := stBound_nonneg; positivity
    have hb := init_bound hu hU hE (isBoxCutoff_η₇) (norm_fderiv_η₇_le) (fun p => by
      show |boxCut (7 / 2) (15 / 4) p| ≤ 1
      rw [abs_of_nonneg (boxCut_nonneg _ _ p)]; exact boxCut_le_one _ _ p) le_rfl hε₀ hsmall'
    have hbot : ∀ t ∈ Set.Icc (-2 : ℝ) 0, ∫⁻ x in BMO.cube (0 : E) (7 / 2),
        ENNReal.ofReal (max (aff a c θ t x) 0 ^ 2) ≤ ENNReal.ofReal B := by
      intro t ht
      refine le_trans ?_ (le_add_self.trans (hb t ht))
      rw [← lintegral_indicator (BMO.measurableSet_cube 0 _)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ BMO.cube (0 : E) (7 / 2)
      · rw [Set.indicator_of_mem hx, η₇_pt_zero_eq_one hx, one_pow, one_mul, sub_zero]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hs := support_init hN0 ha hθm hL2 hle hlam hB hbot hδ0 hE2
    intro t ht p hx hz1 hz2
    rw [lvC_zero]
    have ht' : t ∈ Set.Icc (-2 : ℝ) 0 := by
      simp only [Ik, Set.mem_Icc, pow_zero] at ht; exact ⟨by linarith [ht.1], ht.2⟩
    exact hs t ht' p (fun i => (hx i).trans (srad_le_three 0)) (by simpa using hz1) hz2
  -- the strong induction
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨(hinit 0 (by omega)).1, (hinit 0 (by omega)).2, h12_0⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hP := ih k' (by omega)
    have hprop := propagation hN0 ha hθm hL2 hle hlam0 hlam1 hδ0 hδ1 hμ0.le hN1 hN2 k' hP.1 hP.2.2
    refine ⟨?_, ?_, hprop.1⟩ <;> rcases le_or_gt (k' + 1) K₀ with hk | hk
    · exact (hinit _ hk).1
    · -- the recurrence, `k' + 1 = j + 3`
      obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
      have hP0 := ih j (by omega)
      have hP1 := ih (j + 1) (by omega)
      have hP2 := ih (j + 2) (by omega)
      have h14_0 := (propagation hN0 ha hθm hL2 hle hlam0 hlam1 hδ0 hδ1 hμ0.le hN1 hN2 j hP0.1
        hP0.2.2).2
      have h14_1 := (propagation hN0 ha hθm hL2 hle hlam0 hlam1 hδ0 hδ1 hμ0.le hN1 hN2 (j + 1)
        hP1.1 hP1.2.2).2
      have hrec := recurrence hN hCT0 hCT ha hθm hL2 hE hlam0 hlam1 hμ0.le hμ1 j hP0.1 hP1.1 hP1.2.1
        hP2.1 hP2.2.1 h14_0 h14_1
      intro t ht
      refine (le_add_self.trans (hrec t ht)).trans ?_
      rw [← ENNReal.ofReal_mul (by
        unfold xiC; have := one_le_gradBd (N := N) (j + 3); positivity)]
      exact ENNReal.ofReal_le_ofReal (hN3 j (by omega))
    · exact (hinit _ hk).2
    · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
      have hP0 := ih j (by omega)
      have hP1 := ih (j + 1) (by omega)
      have hP2 := ih (j + 2) (by omega)
      have h14_0 := (propagation hN0 ha hθm hL2 hle hlam0 hlam1 hδ0 hδ1 hμ0.le hN1 hN2 j hP0.1
        hP0.2.2).2
      have h14_1 := (propagation hN0 ha hθm hL2 hle hlam0 hlam1 hδ0 hδ1 hμ0.le hN1 hN2 (j + 1)
        hP1.1 hP1.2.2).2
      have hrec := recurrence hN hCT0 hCT ha hθm hL2 hE hlam0 hlam1 hμ0.le hμ1 j hP0.1 hP1.1 hP1.2.1
        hP2.1 hP2.2.1 h14_0 h14_1
      have ht0 : (0 : ℝ) ∈ Ik (j + 3) :=
        ⟨by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 3)], le_rfl⟩
      refine (le_self_add.trans (hrec 0 ht0)).trans ?_
      rw [← ENNReal.ofReal_mul (by
        unfold xiC; have := one_le_gradBd (N := N) (j + 3); positivity)]
      exact ENNReal.ofReal_le_ofReal (hN3 j (by omega))

/-- **Lemma 6, conclusion**: from `P k` for all `k`, `u ≤ 2 − λ` a.e. on `B₂` for every
`t ∈ (−1, 0]`. -/
theorem lemma6_conclusion (hN0 : 0 < N) {a c : ℝ} {θ : ℝ → E → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {lam δ μ : ℝ} {K₀ : ℕ} (hlam0 : 0 ≤ lam) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hP : ∀ k, Pk N (aff a c θ) (affExt a c θ) lam δ μ K₀ k) :
    ∀ t ∈ Set.Ioc (-1 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) 2)),
      a * θ t x + c ≤ 2 - lam := by
  intro t ht
  have hθt : Measurable (θ t) := hθm.comp (measurable_const.prodMk measurable_id)
  have hIk : ∀ k, ∫⁻ x in BMO.cube (0 : E) 2, ENNReal.ofReal (max (a * θ t x + c - (2 - lam)) 0 ^ 2)
      ≤ ENNReal.ofReal (μ ^ k) := by
    intro k
    have htk : t ∈ Ik k := by
      simp only [Ik, Set.mem_Icc]
      exact ⟨by linarith [ht.1, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k], ht.2⟩
    have h := (hP k).1 t htk
    have hkN : k ≤ N * max k K₀ :=
      (le_max_left k K₀).trans (Nat.le_mul_of_pos_left _ hN0)
    refine le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hμ0 hμ1.le hkN)))
    rw [← lintegral_indicator (BMO.measurableSet_cube 0 2)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ BMO.cube (0 : E) 2
    · rw [Set.indicator_of_mem hx, ηB_pt_zero_eq_one k (fun i =>
        (mem_cube_zero_iff.1 hx i).le.trans (two_le_rad _)), one_pow, one_mul]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
      exact max_le_max (by simp only [aff]; linarith [lvC_le hlam0 k]) le_rfl
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hI0 : ∫⁻ x in BMO.cube (0 : E) 2, ENNReal.ofReal (max (a * θ t x + c - (2 - lam)) 0 ^ 2)
      = 0 := by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (μ ^ k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1)
      simpa using this
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hIk) bot_le
  have hm : AEMeasurable (fun x => ENNReal.ofReal (max (a * θ t x + c - (2 - lam)) 0 ^ 2))
      (volume.restrict (BMO.cube (0 : E) 2)) :=
    ((((hθt.const_mul a).add_const c).sub_const _).max measurable_const).pow_const 2
      |>.ennreal_ofReal.aemeasurable
  have := (lintegral_eq_zero_iff' hm).1 hI0
  filter_upwards [this] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
  by_contra h
  push Not at h
  have : 0 < max (a * θ t x + c - (2 - lam)) 0 ^ 2 := by
    rw [max_eq_left (by linarith)]; positivity
  linarith

/-! ### Lemma 6 -/

/-- **Lemma 6 for affine images** (the statement of `lemma6Core`): the choice of the constants
`λ = boxBarrierLow/2`, `δ` (`exists_delta`), `K₀ = 6N + 6`, `μ` (`exists_mu`) and `ε₀`, then
`lemma6_induction` and `lemma6_conclusion`. -/
theorem lemma6_main (hN : 2 ≤ N) (Φ : ℝ) :
    ∃ ε₀ lam : ℝ, 0 < ε₀ ∧ 0 < lam ∧ ∀ a c : ℝ, 0 < a → ∀ θ : ℝ → E → ℝ,
      Measurable (Function.uncurry θ) → (∀ t, MemLp (θ t) 2) → LocalEnergy Φ θ (-4) 0 4 →
      (∀ q ∈ cylStar (N := N) 4, a * ext θ q + c ≤ 2) →
      (∫⁻ q in cylStar (N := N) 4, ENNReal.ofReal (max (a * ext θ q + c) 0 ^ 2)) +
          (∫⁻ q in cyl (N := N) 4, ENNReal.ofReal (max (a * θ q.1 q.2 + c) 0 ^ 2)) ≤
        ENNReal.ofReal ε₀ →
      ∀ t ∈ Set.Ioc (-1 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) 2)),
        a * θ t x + c ≤ 2 - lam := by
  have hN0 : 0 < N := by omega
  obtain ⟨CT, hCT0, hCT⟩ := eLpNorm_trunc_sq_le hN
  set low := boxBarrierLow N (7 / 2) (7 / 2) 3 2 with hlow_def
  have hlow : 0 < low :=
    boxBarrierLow_pos hN0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlow1 : low ≤ 1 := by
    have h1 := boxBarrier_ge hN0 (a := 7 / 2) (h := 7 / 2) (a' := 3) (h' := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (p := pt 0 0) (fun i => by norm_num [pt])
      (by show (0 : ℝ) ≤ 2; norm_num)
    have h2 := (boxBarrier_mem_Icc hN0 (a := 7 / 2) (h := 7 / 2) (by norm_num) (by norm_num)
      (p := pt 0 0) (fun i => by norm_num [pt]) (by show (0 : ℝ) ≤ 0; exact le_rfl)
      (by show (0 : ℝ) ≤ 7 / 2; norm_num)).2
    exact h1.trans h2
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = low / 2 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam_def]; positivity
  have hlam1 : lam ≤ 1 / 2 := by rw [hlam_def]; linarith
  have hlam : 2 * lam = low := by rw [hlam_def]; ring
  obtain ⟨δ, hδ0, hδ4, hN1⟩ := exists_delta hN0 hlam0
  have hδ1 : δ ≤ 1 := by linarith
  set K₀ := 6 * N + 6 with hK₀
  have hK₀3 : 3 ≤ K₀ := by omega
  set C := 32 * max (xiD N lam Φ CT) 1 with hC_def
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ max (xiD N lam Φ CT) 1 := le_max_right _ _
    rw [hC_def]; linarith
  have hk : 0 ≤ halfSpacePoissonConst N := by
    have := kernelConst_div_nonneg (N := N) one_pos; simpa using this
  obtain ⟨μ, hμ0, hμ1, hμC, hN2⟩ := exists_mu hN0 hδ0 hδ1 hlam0 hk hC1 (K₀ := K₀) (by omega)
  have hN3 : ∀ j : ℕ, K₀ ≤ j + 3 →
      xiC N lam Φ CT (j + 3) * μ ^ ((N + 1) * max j K₀) ≤ μ ^ (N * max (j + 3) K₀) :=
    fun j hj => rec_numerics hlam0 hCT0.le hμ0 hμ1 hμC hK₀ j hj
  have hC32 : (32 : ℝ) ≤ C := by
    have : (1 : ℝ) ≤ max (xiD N lam Φ CT) 1 := le_max_right _ _
    rw [hC_def]; linarith
  have hμ1' : μ < 1 := by
    refine lt_of_le_of_lt hμC ?_
    rw [div_lt_one (by positivity)]; nlinarith
  set Φ' := max Φ 0 with hΦ'_def
  have hΦ' : 0 ≤ Φ' := le_max_right _ _
  set L' : ℝ := (4 * N + 1) * stBound with hL'_def
  have hL' : 0 ≤ L' := by have := stBound_nonneg; positivity
  have hLK := one_le_gradBd (N := N) K₀
  set ε₁ := μ ^ (N * K₀) / (1 + 4 * Φ' * gradBd N K₀ ^ 2) with hε₁_def
  set ε₂ :=
    4 * lam ^ 2 * δ ^ N / ((halfSpacePoissonConst N + 1) * (1 + 4 * Φ' * L' ^ 2)) with hε₂_def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  refine ⟨min ε₁ ε₂, lam, lt_min hε₁ hε₂, hlam0, fun a c ha θ hθm hL2 hE hle hsmall => ?_⟩
  have hE' : LocalEnergyExt Φ (aff a c θ) (affExt a c θ) (-4) 0 4 := hE.affine ha
  have hE1 : (1 + 4 * Φ' * gradBd N K₀ ^ 2) * min ε₁ ε₂ ≤ μ ^ (N * K₀) := by
    calc (1 + 4 * Φ' * gradBd N K₀ ^ 2) * min ε₁ ε₂
        ≤ (1 + 4 * Φ' * gradBd N K₀ ^ 2) * ε₁ := by gcongr; exact min_le_left _ _
      _ = μ ^ (N * K₀) := by
          rw [hε₁_def, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hE2 :
      √(halfSpacePoissonConst N / δ ^ N) * √((1 + 4 * Φ' * L' ^ 2) * min ε₁ ε₂) ≤ 2 * lam := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * lam)]
    refine Real.sqrt_le_sqrt ?_
    have hm : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    calc halfSpacePoissonConst N / δ ^ N * ((1 + 4 * Φ' * L' ^ 2) * min ε₁ ε₂)
        ≤ halfSpacePoissonConst N / δ ^ N * ((1 + 4 * Φ' * L' ^ 2) * ε₂) := by gcongr
      _ = 4 * lam ^ 2 * (halfSpacePoissonConst N / (halfSpacePoissonConst N + 1)) := by
          rw [hε₂_def]; field_simp
      _ ≤ (2 * lam) ^ 2 := by
          have : halfSpacePoissonConst N / (halfSpacePoissonConst N + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith [sq_nonneg lam]
  have hP := lemma6_induction hN hCT0.le hCT ha hθm hL2 hE' hle hlam0 hlam1 hlam hδ0 hδ1 hμ0 hμ1
      hK₀3
    (le_min hε₁.le hε₂.le) hN1 hN2 hN3 hE1 hE2 hsmall
  exact lemma6_conclusion hN0 hθm hlam0.le hμ0.le hμ1' hP

end CaffarelliVasseur2010
