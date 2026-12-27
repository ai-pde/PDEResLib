import PDEResLib.ConvexIntegration.Scheme.LimitWeak
import PDEResLib.ConvexIntegration.Scheme.LimitContinuity

/-!
# Limits in `C([0,1]; L^r)` of sequences with summable increments

A sequence `F_q` of smooth periodic space-time functions whose increments
`‖F_{q+1}(t) − F_q(t)‖_{L^r}` are bounded on `[0,1]` by a summable sequence `b_q` (and which is
constant in `q` at the times of a set `Z`) converges uniformly on `[0,1]` in `L^r(𝕋^{n+1})`
(`LpSummableSeq`). The limit function `f` equals `F_0` on `Z`, lies in `C([0,1]; L^r)`, satisfies
`‖f(t) − F_0(t)‖_{L^r} ≤ B` when the partial sums of `b` are `≤ B`, and fulfils the hypotheses of
the weak-limit passage of `Transport/Limit.lean`. Used for the density and the field of schemes
with exact preservation (Modena–Sattig 2020).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal Classical

namespace ConvexIntegration

/-- A sequence of smooth periodic space-time functions on `𝕋^{n+1}` with summable increments in
`L^r` on `[0,1]`, constant in `q` at the times of `Z`. -/
structure LpSummableSeq (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ≥0∞) where
  /-- The sequence of time-dependent spatial fields whose increments are summable. -/
  F : ℕ → ℝ → (Fin (n + 1) → ℝ) → E
  /-- For every `q`, `F q` is smooth and periodic. -/
  smooth : ∀ q, IsSmoothPeriodic (F q)
  /-- the bound on the increments -/
  b : ℕ → ℝ
  /-- `b` is summable. -/
  summable : Summable b
  /-- For every `q`, for every `t ∈ Icc (0 : ℝ) 1`, `(eLpNorm (fun x => F (q + 1) t x - F q t x) r
  (vol (Fin (n + 1)))).toReal` is bounded above by `b q`. -/
  le : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (fun x => F (q + 1) t x - F q t x) r (vol (Fin (n + 1)))).toReal ≤ b q
  /-- the times where the sequence is constant -/
  Z : Set ℝ
  /-- For every `t ∈ Icc (0 : ℝ) 1`, if `t` belongs to `Z`, then for every `q`, `F q t` equals `F
  0 t`. -/
  const : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Z → ∀ q, F q t = F 0 t

namespace LpSummableSeq

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r : ℝ≥0∞} [Fact (1 ≤ r)] (S : LpSummableSeq n E r)

/-- `F_q(t)` as an element of `L^r(𝕋^{n+1})`. -/
noncomputable def FL (q : ℕ) (t : ℝ) : Lp E r (vol (Fin (n + 1))) := (S.smooth q).toLp r t

omit [CompleteSpace E] in
/-- The increments of the represented paths are locally summable on the closed unit time interval.
-/
theorem locallySummable : LocallySummableIncrements S.FL (fun _ => Icc (0 : ℝ) 1) S.b where
  mono := monotone_const
  summable := S.summable
  dist_le q t ht := by
    rw [dist_eq_norm, FL, FL, (S.smooth (q + 1)).norm_toLp_sub r (S.smooth q)]
    exact S.le q t ht

/-- The limit in `L^r` (meaningful on `[0, 1]`). -/
noncomputable def lim : ℝ → Lp E r (vol (Fin (n + 1))) := limit S.FL

/-- If `t ∈ Icc (0 : ℝ) 1`, then the map `fun q => S.FL q t` converges to `S.lim t` at infinity.
-/
theorem tendsto_lim {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q => S.FL q t) atTop (𝓝 (S.lim t)) :=
  S.locallySummable.tendsto_limit (q := 0) ht

/-- `S.FL` converges uniformly to `S.lim` on `Icc 0 1` along `atTop`. -/
theorem tendstoUniformlyOn_FL : TendstoUniformlyOn S.FL S.lim atTop (Icc 0 1) :=
  S.locallySummable.tendstoUniformlyOn 0

/-- `S.lim` is continuous on `Icc 0 1`. -/
theorem continuousOn_lim : ContinuousOn S.lim (Icc 0 1) :=
  S.tendstoUniformlyOn_FL.continuousOn
    (Eventually.of_forall fun q => ((S.smooth q).continuous_toLp r).continuousOn).frequently

/-- `‖lim(t) − F_0(t)‖_{L^r} ≤ B` from a bound `B` on the partial sums of `b`. -/
theorem norm_lim_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {B : ℝ}
    (hB : ∀ N, ∑ q ∈ Finset.range N, S.b q ≤ B) : ‖S.lim t - S.FL 0 t‖ ≤ B := by
  rw [← dist_eq_norm, dist_comm]
  refine S.locallySummable.dist_limit_le_of_forall_sum_le (q := 0) ht fun N => ?_
  calc ∑ q ∈ Finset.range N, dist (S.FL q t) (S.FL (q + 1) t)
      ≤ ∑ q ∈ Finset.range N, S.b q :=
        Finset.sum_le_sum fun q _ => by
          rw [dist_comm]; exact S.locallySummable.dist_le q t ht
    _ ≤ B := hB N

/-- On `Z` the limit is `F_0(t)`. -/
theorem lim_eq_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hZ : t ∈ S.Z) : S.lim t = S.FL 0 t := by
  refine tendsto_nhds_unique (S.tendsto_lim ht) ?_
  have : (fun q => S.FL q t) = fun _ => S.FL 0 t := funext fun q =>
    (S.smooth q).toLp_congr r (S.smooth 0) (S.const t ht hZ q)
  rw [this]
  exact tendsto_const_nhds

/-! ### The concrete limit function -/

/-- `f(t) = F_0(t)` on `Z`, `f(t) = lim(t)` otherwise. -/
noncomputable def f (t : ℝ) (x : Fin (n + 1) → ℝ) : E :=
  if t ∈ S.Z then S.F 0 t x else S.lim t x

omit [CompleteSpace E] in
/-- If `t ∈ S.Z`, then `S.f t` equals `S.F 0 t`. -/
theorem f_eq_of_mem {t : ℝ} (hZ : t ∈ S.Z) : S.f t = S.F 0 t := by
  funext x; simp [f, hZ]

omit [CompleteSpace E] in
/-- If `t` lies outside `S.Z`, then `S.f t` equals the underlying function of `S.lim t`. -/
theorem f_eq_of_notMem {t : ℝ} (hZ : t ∉ S.Z) : S.f t = ⇑(S.lim t) := by
  funext x; simp [f, hZ]

/-- `f(t)` and `lim(t)` agree a.e. on `[0, 1]`. -/
theorem f_ae_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : S.f t =ᵐ[vol (Fin (n + 1))] ⇑(S.lim t) := by
  by_cases hZ : t ∈ S.Z
  · rw [S.f_eq_of_mem hZ, S.lim_eq_of_mem ht hZ, FL]
    exact ((S.smooth 0).coeFn_toLp r t).symm
  · rw [S.f_eq_of_notMem hZ]

/-- If `t ∈ Icc (0 : ℝ) 1`, then `S.f t` belongs to $L^{r}$ with respect to `vol (Fin (n + 1))`.
-/
theorem memLp_f {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (S.f t) r (vol (Fin (n + 1))) :=
  (Lp.memLp _).ae_eq (S.f_ae_eq ht).symm

/-- If `t ∈ Icc (0 : ℝ) 1` and `t₀ ∈ Icc (0 : ℝ) 1`, then the $L^{r}$ seminorm of `fun x => S.f t
x - S.f t₀ x` for `vol (Fin (n + 1))` equals `edist (S.lim t) (S.lim t₀)`. -/
theorem eLpNorm_f_sub_f {t t₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun x => S.f t x - S.f t₀ x) r (vol (Fin (n + 1))) = edist (S.lim t) (S.lim t₀) := by
  rw [← eLpNorm_coe_sub_coe]
  exact eLpNorm_congr_ae ((S.f_ae_eq ht).sub (S.f_ae_eq ht₀))

/-- `f ∈ C([0,1]; L^r(𝕋^{n+1}))`. -/
theorem continuousLp_f : ContinuousLp S.f r (Icc 0 1) := by
  intro t₀ ht₀
  have h1 : Tendsto (fun t => edist (S.lim t) (S.lim t₀)) (𝓝[Icc 0 1] t₀) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (S.continuousOn_lim t₀ ht₀)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hm : AEStronglyMeasurable (fun x => S.f t x - S.f t₀ x) (vol (Fin (n + 1))) :=
    ((Lp.aestronglyMeasurable (S.lim t)).congr (S.f_ae_eq ht).symm).sub
      ((Lp.aestronglyMeasurable (S.lim t₀)).congr (S.f_ae_eq ht₀).symm)
  rw [PDEResLib.eLpNormWithoutMeasurability_eq hm, S.eLpNorm_f_sub_f ht ht₀]

/-- `‖f(t) − F_0(t)‖_{L^r} ≤ B` from a bound `B` on the partial sums of `b`. -/
theorem eLpNorm_f_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {B : ℝ}
    (hB : ∀ N, ∑ q ∈ Finset.range N, S.b q ≤ B) :
    eLpNorm (fun x => S.f t x - S.F 0 t x) r (vol (Fin (n + 1))) ≤ ENNReal.ofReal B := by
  have e : eLpNorm (fun x => S.f t x - S.F 0 t x) r (vol (Fin (n + 1)))
      = eLpNorm (fun x => S.lim t x - S.F 0 t x) r (vol (Fin (n + 1))) :=
    eLpNorm_congr_ae ((S.f_ae_eq ht).sub (ae_eq_refl _))
  rw [e, (S.smooth 0).eLpNorm_coe_sub r _ t, edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (S.norm_lim_sub_le ht hB)

/-- `‖F_q(t) − f(t)‖_{L^r} → 0` for every `t ∈ [0, 1]`. -/
theorem tendsto_eLpNorm_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q => eLpNorm (fun x => S.F q t x - S.f t x) r (vol (Fin (n + 1)))) atTop
      (𝓝 0) := by
  refine (tendsto_iff_edist_tendsto_0.1 (S.tendsto_lim ht)).congr fun q => ?_
  rw [FL, ← (S.smooth q).eLpNorm_sub_coe r (S.lim t) t]
  exact eLpNorm_congr_ae ((ae_eq_refl _).sub (S.f_ae_eq ht).symm)

/-! ### Hypotheses for the passage to the limit -/

/-- `F_q → f` in `L^r`, uniformly in time on compact subintervals of `(0,1)` (indeed on
`[0,1]`). -/
theorem tendstoLocUnifLp_f : TendstoLocUnifLp S.F S.f r := by
  intro a b ha hb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  have hU : TendstoUniformlyOn S.FL S.lim atTop (Icc a b) := S.tendstoUniformlyOn_FL.mono hsub
  refine (tendsto_iSup_edist_of_tendstoUniformlyOn hU).congr fun q => ?_
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  rw [FL, ← (S.smooth q).eLpNorm_sub_coe r (S.lim t) t]
  have hm : AEStronglyMeasurable (fun x => S.F q t x - S.lim t x) (vol (Fin (n + 1))) :=
    ((S.smooth q).continuous_slice t).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (S.lim t))
  exact (PDEResLib.eLpNormWithoutMeasurability_eq hm).symm.trans
    (PDEResLib.eLpNormWithoutMeasurability_congr_ae
      ((ae_eq_refl (S.F q t)).sub (S.f_ae_eq (hsub ht)).symm))

/-- `f` is bounded in `L^r` on compact subintervals of `(0,1)`. -/
theorem locBddLp_f : LocBddLp S.f r := by
  intro a b ha hb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (S.continuousOn_lim.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [PDEResLib.eLpNormWithoutMeasurability_congr_ae (S.f_ae_eq (hsub ht)),
    PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable (S.lim t)), ← Lp.norm_def]
  exact (hC t ht).trans (le_max_left _ _)

end LpSummableSeq

end ConvexIntegration
