import PDEResearchLib.ConvexIntegration.Library.Scheme.LpScheme
import PDEResearchLib.ConvexIntegration.Library.Transport.W1p
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies

/-!
# The limit functions of the `L^p` scheme

Given the data of one run of the convex-integration iteration on `𝕋^{n+1}` — exponents
`p, p', p̃`, a constant `M` with `HasStepLp (Fin (n+1)) p p' p̃ M` (Proposition 3.1), a parameter
`η > 0` and an initial classical solution `s₀ = (ρ₀, u₀, R₀)` of the continuity-defect equation —
packaged in `LpIterationData`, this file defines the sequence `sq q = (ρ_q, u_q, R_q)` of the
abstract scheme `lpScheme` (`Scheme/Iteration.lean`) and the limits

* `limρ t ∈ L^p`, `limu t ∈ L^{p'}` (for `t ∈ (0,1)`), `limw t ∈ L^{p̃} × (L^{p̃})^{n+1}` (all `t`),

together with the concrete functions

* `ρ t x = limρ t x` for `t ∈ (0,1)` and `= ρ₀ t x` otherwise,
* `u t x = limu t x` for `t ∈ (0,1)` and `= u₀ t x` otherwise,
* `Du t x i = ((limw t).2 i) x`, the weak gradient of `u`,

and their basic properties: the sequence is constant in time outside `(0,1)`, convergence
statements, continuity of the limits, and the estimates (30)–(31) of the paper in this concrete
setting. The analytic consequences (weak solution, continuity in `L^p`, `W^{1,p̃}` regularity) are
proved in `Scheme/LimitWeak.lean`, `Scheme/LimitContinuity.lean` and `Scheme/LimitSobolev.lean`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration

/-- The data of one run of the iteration on `𝕋^{n+1}`. -/
structure LpIterationData (n : ℕ) (p p' pt : ℝ≥0∞) where
  /-- the constant of Proposition 3.1 -/
  M : ℝ
  M_pos : 0 < M
  hp : p ≠ ∞
  hp' : p' ≠ ∞
  /-- Proposition 3.1 -/
  step : HasStepLp (Fin (n + 1)) p p' pt M
  /-- the parameter `η` of the iteration -/
  η : ℝ
  η_pos : 0 < η
  /-- the initial state -/
  s₀ : ClassicalDefect (Fin (n + 1))

namespace LpIterationData

variable {n : ℕ} {p p' pt : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ pt)]
  (D : LpIterationData n p p' pt)

/-- The abstract scheme. -/
noncomputable def sch :
    Scheme (ClassicalDefect (Fin (n + 1))) (Lp ℝ p (vol (Fin (n + 1))))
      (Lp (Fin (n + 1) → ℝ) p' (vol (Fin (n + 1)))) (W1pSpace (Fin (n + 1)) pt) :=
  lpScheme p p' pt D.M_pos D.hp D.hp'

theorem hasStep : D.sch.HasStep := hasStep_of_hasStepLp D.M_pos D.hp D.hp' D.step

/-- The iteration `s_q = (ρ_q, u_q, R_q)`. -/
noncomputable def sq (q : ℕ) : ClassicalDefect (Fin (n + 1)) := Scheme.seq D.hasStep D.η_pos D.s₀ q

@[simp] theorem sq_zero : D.sq 0 = D.s₀ := rfl

theorem step_spec (q : ℕ) :
    D.sch.StepEstimates D.η (dyad (q + 2)) (dyad (q + 1)) (D.sq q) (D.sq (q + 1)) :=
  Scheme.seq_succ_spec D.hasStep D.η_pos D.s₀ q

@[simp] theorem sch_ρ (s : ClassicalDefect (Fin (n + 1))) (t : ℝ) :
    D.sch.ρ s t = s.ρ_smooth.toLp p t := rfl
@[simp] theorem sch_u (s : ClassicalDefect (Fin (n + 1))) (t : ℝ) :
    D.sch.u s t = s.u_smooth.toLp p' t := rfl
@[simp] theorem sch_w (s : ClassicalDefect (Fin (n + 1))) (t : ℝ) : D.sch.w s t = s.w pt t := rfl
@[simp] theorem sch_defect (s : ClassicalDefect (Fin (n + 1))) (t : ℝ) :
    D.sch.defect s t = (eLpNorm (s.R t) 1 (vol (Fin (n + 1)))).toReal := rfl
@[simp] theorem sch_M : D.sch.M = D.M := rfl
@[simp] theorem sch_a : D.sch.a = p.toReal⁻¹ := rfl
@[simp] theorem sch_b : D.sch.b = p'.toReal⁻¹ := rfl

omit [Fact (1 ≤ pt)] in
theorem w_fst (s : ClassicalDefect (Fin (n + 1))) (t : ℝ) : (s.w pt t).1 = s.u_smooth.toLp pt t :=
  rfl
omit [Fact (1 ≤ pt)] in
theorem w_snd (s : ClassicalDefect (Fin (n + 1))) (t : ℝ) (i : Fin (n + 1)) :
    (s.w pt t).2 i = (s.pd_u_smooth i).toLp pt t :=
  rfl

/-! ### Outside `(0,1)` the iteration is constant in time -/

theorem not_mem_Iσ_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (q : ℕ) :
    t ∉ Iσ (dyad (q + 1) / 2) := by
  rw [Iσ_dyad_half]
  exact fun h => ht (J_subset_Ioo _ h)

theorem ρ_sq_eq_off {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (q : ℕ) :
    D.sch.ρ (D.sq q) t = D.sch.ρ D.s₀ t := by
  induction q with
  | zero => rfl
  | succ q ih => rw [(D.step_spec q).ρ_eq t (not_mem_Iσ_of_not_mem_Ioo ht q), ih]

theorem u_sq_eq_off {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (q : ℕ) :
    D.sch.u (D.sq q) t = D.sch.u D.s₀ t := by
  induction q with
  | zero => rfl
  | succ q ih => rw [(D.step_spec q).u_eq t (not_mem_Iσ_of_not_mem_Ioo ht q), ih]

theorem w_sq_eq_off {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (q : ℕ) :
    D.sch.w (D.sq q) t = D.sch.w D.s₀ t := by
  induction q with
  | zero => rfl
  | succ q ih => rw [(D.step_spec q).w_eq t (not_mem_Iσ_of_not_mem_Ioo ht q), ih]

/-! ### The limits -/

/-- `ρ_∞ = lim ρ_q` in `L^p` (meaningful on `(0,1)`). -/
noncomputable def limρ : ℝ → Lp ℝ p (vol (Fin (n + 1))) := Scheme.limitρ D.hasStep D.η_pos D.s₀

/-- `u_∞ = lim u_q` in `L^{p'}` (meaningful on `(0,1)`). -/
noncomputable def limu : ℝ → Lp (Fin (n + 1) → ℝ) p' (vol (Fin (n + 1))) :=
  Scheme.limitu D.hasStep D.η_pos D.s₀

/-- `(u_∞, ∇u_∞) = lim (u_q, ∇u_q)` in `L^{p̃} × (L^{p̃})^{n+1}` (everywhere). -/
noncomputable def limw : ℝ → W1pSpace (Fin (n + 1)) pt := Scheme.limitw D.hasStep D.η_pos D.s₀

theorem tendsto_limρ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun q => (D.sq q).ρ_smooth.toLp p t) atTop (𝓝 (D.limρ t)) :=
  Scheme.tendsto_limitρ D.hasStep D.η_pos D.s₀ ht

theorem tendsto_limu {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun q => (D.sq q).u_smooth.toLp p' t) atTop (𝓝 (D.limu t)) :=
  Scheme.tendsto_limitu D.hasStep D.η_pos D.s₀ ht

theorem tendsto_limw (t : ℝ) : Tendsto (fun q => (D.sq q).w pt t) atTop (𝓝 (D.limw t)) :=
  Scheme.tendsto_limitw D.hasStep D.η_pos D.s₀ t

theorem tendstoLocallyUniformlyOn_ρ :
    TendstoLocallyUniformlyOn (fun q t => (D.sq q).ρ_smooth.toLp p t) D.limρ atTop
      (Ioo 0 1) :=
  Scheme.tendstoLocallyUniformlyOn_ρ D.hasStep D.η_pos D.s₀

theorem tendstoLocallyUniformlyOn_u :
    TendstoLocallyUniformlyOn (fun q t => (D.sq q).u_smooth.toLp p' t) D.limu atTop
      (Ioo 0 1) :=
  Scheme.tendstoLocallyUniformlyOn_u D.hasStep D.η_pos D.s₀

theorem tendstoUniformly_w :
    TendstoUniformly (fun q t => (D.sq q).w pt t) D.limw atTop :=
  Scheme.tendstoUniformly_w D.hasStep D.η_pos D.s₀

theorem continuous_w (s : ClassicalDefect (Fin (n + 1))) : Continuous (s.w pt) :=
  (s.u_smooth.continuous_toLp pt).prodMk
    (continuous_pi fun i => (s.pd_u_smooth i).continuous_toLp pt)

theorem continuousOn_limρ : ContinuousOn D.limρ (Ioo 0 1) :=
  Scheme.continuousOn_limitρ D.hasStep D.η_pos D.s₀ fun q =>
    ((D.sq q).ρ_smooth.continuous_toLp p).continuousOn

theorem continuousOn_limu : ContinuousOn D.limu (Ioo 0 1) :=
  Scheme.continuousOn_limitu D.hasStep D.η_pos D.s₀ fun q =>
    ((D.sq q).u_smooth.continuous_toLp p').continuousOn

theorem continuous_limw : Continuous D.limw :=
  Scheme.continuous_limitw D.hasStep D.η_pos D.s₀ fun q => continuous_w (D.sq q)

/-- Outside `(0,1)` the `W^{1,p̃}` limit is the initial field. -/
theorem limw_eq_off {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : D.limw t = D.s₀.w pt t := by
  refine tendsto_nhds_unique (D.tendsto_limw t) ?_
  have : (fun q => (D.sq q).w pt t) = fun _ => D.s₀.w pt t := funext fun q => D.w_sq_eq_off ht q
  rw [this]
  exact tendsto_const_nhds

/-! ### The defect -/

theorem defect_sq_le (q : ℕ) {t : ℝ} (ht : t ∈ J q) :
    (eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1)))).toReal ≤ dyad (q + 1) :=
  Scheme.defect_seq_le D.hasStep D.η_pos D.s₀ q ht

/-! ### The estimates (30)–(31) -/

/-- (30) for the density: on `(0,1)`,
`‖ρ_∞(t) − ρ₀(t)‖_{L^p} ≤ M η ((1 − 2^{-1/p})⁻¹ + 2 (‖R₀(t)‖_{L¹} + 1)^{1/p})`. -/
theorem norm_limρ_sub_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖D.limρ t - D.s₀.ρ_smooth.toLp p t‖
      ≤ D.M * D.η * ((1 - ratio p.toReal⁻¹)⁻¹
          + 2 * ((eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal + 1) ^ p.toReal⁻¹) :=
  Scheme.norm_limitρ_sub_le D.hasStep D.η_pos D.s₀ ht

/-- (31) for the density: where `R₀(t) = 0`,
`‖ρ_∞(t) − ρ₀(t)‖_{L^p} ≤ M η (1 + (1 − 2^{-1/p})⁻¹) min(t, 1−t)^{1/p}`. -/
theorem norm_limρ_sub_le_of_R_eq_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hR : D.s₀.R t = 0) :
    ‖D.limρ t - D.s₀.ρ_smooth.toLp p t‖
      ≤ D.M * D.η * (1 + (1 - ratio p.toReal⁻¹)⁻¹) * min t (1 - t) ^ p.toReal⁻¹ :=
  Scheme.norm_limitρ_sub_le_of_defect_eq_zero D.hasStep D.η_pos D.s₀ ht (by
    show (eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal = 0
    rw [hR]; simp)

theorem norm_limu_sub_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖D.limu t - D.s₀.u_smooth.toLp p' t‖
      ≤ D.M * D.η⁻¹ * ((1 - ratio p'.toReal⁻¹)⁻¹
          + 2 * ((eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal + 1) ^ p'.toReal⁻¹) :=
  Scheme.norm_limitu_sub_le D.hasStep D.η_pos D.s₀ ht

theorem norm_limu_sub_le_of_R_eq_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hR : D.s₀.R t = 0) :
    ‖D.limu t - D.s₀.u_smooth.toLp p' t‖
      ≤ D.M * D.η⁻¹ * (1 + (1 - ratio p'.toReal⁻¹)⁻¹) * min t (1 - t) ^ p'.toReal⁻¹ :=
  Scheme.norm_limitu_sub_le_of_defect_eq_zero D.hasStep D.η_pos D.s₀ ht (by
    show (eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal = 0
    rw [hR]; simp)

/-! ### The concrete limit functions -/

/-- `ρ(t) = ρ_∞(t)` on `(0,1)`, `= ρ₀(t)` otherwise. -/
noncomputable def ρ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then D.limρ t x else D.s₀.ρ t x

/-- `u(t) = u_∞(t)` on `(0,1)`, `= u₀(t)` otherwise. -/
noncomputable def u (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then D.limu t x else D.s₀.u t x

/-- The weak gradient `Du t x i = (∂ᵢ u_∞)(t, x)`, as the second component of the `W^{1,p̃}`
limit. -/
noncomputable def Du (t : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  ((D.limw t).2 i) x

theorem ρ_eq_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : D.ρ t = ⇑(D.limρ t) := by
  funext x; simp [ρ, ht]

theorem ρ_eq_of_notMem {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : D.ρ t = D.s₀.ρ t := by
  funext x; simp [ρ, ht]

theorem u_eq_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : D.u t = ⇑(D.limu t) := by
  funext x; simp [u, ht]

theorem u_eq_of_notMem {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : D.u t = D.s₀.u t := by
  funext x; simp [u, ht]

theorem Du_eq (t : ℝ) (i : Fin (n + 1)) : (fun x => D.Du t x i) = ⇑((D.limw t).2 i) := rfl

@[simp] theorem ρ_zero : D.ρ 0 = D.s₀.ρ 0 := D.ρ_eq_of_notMem (by simp)
@[simp] theorem ρ_one : D.ρ 1 = D.s₀.ρ 1 := D.ρ_eq_of_notMem (by simp)
@[simp] theorem u_zero : D.u 0 = D.s₀.u 0 := D.u_eq_of_notMem (by simp)
@[simp] theorem u_one : D.u 1 = D.s₀.u 1 := D.u_eq_of_notMem (by simp)

theorem memLp_ρ (t : ℝ) : MemLp (D.ρ t) p (vol (Fin (n + 1))) := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [D.ρ_eq_of_mem ht]; exact Lp.memLp _
  · rw [D.ρ_eq_of_notMem ht]; exact D.s₀.ρ_smooth.memLp t p

theorem memLp_u (t : ℝ) : MemLp (D.u t) p' (vol (Fin (n + 1))) := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [D.u_eq_of_mem ht]; exact Lp.memLp _
  · rw [D.u_eq_of_notMem ht]; exact D.s₀.u_smooth.memLp t p'

theorem memLp_Du (t : ℝ) (i : Fin (n + 1)) :
    MemLp (fun x => D.Du t x i) pt (vol (Fin (n + 1))) := by
  rw [Du_eq]; exact Lp.memLp _

/-- `‖ρ_q(t) − ρ(t)‖_{L^p}` as a distance in `L^p`, for `t ∈ (0,1)`. -/
theorem eLpNorm_ρ_sq_sub_ρ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (q : ℕ) :
    eLpNorm (fun x => (D.sq q).ρ t x - D.ρ t x) p (vol (Fin (n + 1)))
      = edist ((D.sq q).ρ_smooth.toLp p t) (D.limρ t) := by
  rw [D.ρ_eq_of_mem ht]
  exact (D.sq q).ρ_smooth.eLpNorm_sub_coe p _ t

theorem eLpNorm_u_sq_sub_u {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (q : ℕ) :
    eLpNorm (fun x => (D.sq q).u t x - D.u t x) p' (vol (Fin (n + 1)))
      = edist ((D.sq q).u_smooth.toLp p' t) (D.limu t) := by
  rw [D.u_eq_of_mem ht]
  exact (D.sq q).u_smooth.eLpNorm_sub_coe p' _ t

/-- `‖ρ(t) − ρ₀(t)‖_{L^p}` as a distance in `L^p`, for `t ∈ (0,1)`. -/
theorem eLpNorm_ρ_sub_ρ₀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun x => D.ρ t x - D.s₀.ρ t x) p (vol (Fin (n + 1)))
      = ENNReal.ofReal ‖D.limρ t - D.s₀.ρ_smooth.toLp p t‖ := by
  rw [D.ρ_eq_of_mem ht, D.s₀.ρ_smooth.eLpNorm_coe_sub p _ t, edist_dist, dist_eq_norm]

theorem eLpNorm_u_sub_u₀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun x => D.u t x - D.s₀.u t x) p' (vol (Fin (n + 1)))
      = ENNReal.ofReal ‖D.limu t - D.s₀.u_smooth.toLp p' t‖ := by
  rw [D.u_eq_of_mem ht, D.s₀.u_smooth.eLpNorm_coe_sub p' _ t, edist_dist, dist_eq_norm]

end LpIterationData

end ConvexIntegration
