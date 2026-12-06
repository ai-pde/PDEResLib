import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscScaling
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Cutoff functions for the De Giorgi iteration of Lemma 6

The paper's cutoffs `η_k(x)` (`1` on `B_{1+2^{−k−1}}`, supported in `B_{1+2^{−k}}`,
`|∇η_k| ≤ C 2ᵏ`) times a fixed cutoff `ψ(z)` in `z`. Everything is built from the one-dimensional
bump

  `bump1 r r' s = smoothTransition((r' − |s|)/(r' − r))`,

which is `1` for `|s| ≤ r`, `0` for `|s| ≥ r'`, smooth, with `|bump1'| ≤ stBound/(r' − r)`
(`stBound = sup |smoothTransition'|`):

* `cubeCut r r' x = Πᵢ bump1 r r' (xᵢ)` — a cube cutoff on `ℝᴺ`: `1` on `[−r, r]ᴺ`, `0` outside
  `(−r', r')ᴺ`, `‖∇ cubeCut‖ ≤ N stBound/(r' − r)` (`norm_fderiv_cubeCut_le`);
* `boxCut r r' (x, z) = cubeCut r r' x · bump1 1 2 z` — a box cutoff on `ℝᴺ × ℝ`, equal to
  `cubeCut r r' x` on `0 ≤ z ≤ 1`, with compact support in `[−r', r']ᴺ × [−2, 2]`; it is an
  `IsBoxCutoff R` for `r' < R`, `2 < R` (`isBoxCutoff_boxCut`), with
  `‖∇ boxCut‖ ≤ N stBound/(r' − r) + stBound` (`norm_fderiv_boxCut_le`).
-/

open MeasureTheory Filter Topology Real

noncomputable section

namespace CaffarelliVasseur2010

/-! ### The derivative of `smoothTransition` is bounded -/

/-- `stBound = sup_{[0,1]} |smoothTransition'|`. -/
def stBound : ℝ := sSup ((fun y => |deriv Real.smoothTransition y|) '' Set.Icc 0 1)

theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem stBound_nonneg : 0 ≤ stBound := by
  refine le_csSup_of_le ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (abs_nonneg _)
  exact isCompact_Icc.bddAbove_image continuous_deriv_smoothTransition.abs.continuousOn

/-- `|smoothTransition'| ≤ stBound` everywhere (the derivative vanishes outside `[0, 1]`). -/
theorem abs_deriv_smoothTransition_le (y : ℝ) : |deriv Real.smoothTransition y| ≤ stBound := by
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · exact le_csSup (isCompact_Icc.bddAbove_image
      continuous_deriv_smoothTransition.abs.continuousOn) ⟨y, hy, rfl⟩
  · have : deriv Real.smoothTransition y = 0 := by
      rcases not_and_or.1 hy with h | h
      · push Not at h
        have he : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [he.deriv_eq, deriv_const]
      · push Not at h
        have he : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [he.deriv_eq, deriv_const]
    rw [this, abs_zero]; exact stBound_nonneg

/-! ### The one-dimensional bump -/

/-- `bump1 r r' s = smoothTransition((r' − |s|)/(r' − r))`. -/
def bump1 (r r' s : ℝ) : ℝ := Real.smoothTransition ((r' - |s|) / (r' - r))

theorem bump1_nonneg (r r' s : ℝ) : 0 ≤ bump1 r r' s := Real.smoothTransition.nonneg _

theorem bump1_le_one (r r' s : ℝ) : bump1 r r' s ≤ 1 := Real.smoothTransition.le_one _

theorem bump1_of_abs_le {r r' s : ℝ} (hrr : r < r') (hs : |s| ≤ r) : bump1 r r' s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem bump1_of_le_abs {r r' s : ℝ} (hrr : r < r') (hs : r' ≤ |s|) : bump1 r r' s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The derivative of the bump: `0` for `|s| < r`, the chain rule for `s ≠ 0`. -/
theorem hasDerivAt_bump1 {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (s : ℝ) :
    HasDerivAt (bump1 r r') (if |s| < r then 0 else
      deriv Real.smoothTransition ((r' - |s|) / (r' - r)) * (-(SignType.sign s : ℝ) / (r' - r))) s := by
  split_ifs with hs
  · have he : bump1 r r' =ᶠ[𝓝 s] fun _ => 1 := by
      have : IsOpen {t : ℝ | |t| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [this.mem_nhds hs] with t ht
      exact bump1_of_abs_le hrr (le_of_lt ht)
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq he
  · have hs0 : s ≠ 0 := by
      intro h; apply hs; rw [h, abs_zero]; exact hr
    have h1 : HasDerivAt (fun t : ℝ => (r' - |t|) / (r' - r)) (-(SignType.sign s : ℝ) / (r' - r)) s :=
      ((hasDerivAt_abs hs0).const_sub r').div_const _
    have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((r' - |s|) / (r' - r)) |>.hasDerivAt
    exact h2.comp s h1

/-- `|bump1'| ≤ stBound/(r' − r)`. -/
theorem abs_deriv_bump1_le {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (s : ℝ) :
    |deriv (bump1 r r') s| ≤ stBound / (r' - r) := by
  rw [(hasDerivAt_bump1 hr hrr s).deriv]
  split_ifs
  · rw [abs_zero]; exact div_nonneg stBound_nonneg (by linarith)
  · rw [abs_mul, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < r' - r)]
    have : |(SignType.sign s : ℝ)| ≤ 1 := by
      rcases SignType.sign s with _ | _ | _ <;> simp
    calc |deriv Real.smoothTransition ((r' - |s|) / (r' - r))| * (|(SignType.sign s : ℝ)| / (r' - r))
        ≤ stBound * (1 / (r' - r)) :=
          mul_le_mul (abs_deriv_smoothTransition_le _)
            (div_le_div_of_nonneg_right this (by linarith)) (by positivity) stBound_nonneg
      _ = stBound / (r' - r) := by ring

theorem contDiff_bump1 {r r' : ℝ} (hr : 0 < r) (hrr : r < r') : ContDiff ℝ 2 (bump1 r r') := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : |s| < r
  · have he : bump1 r r' =ᶠ[𝓝 s] fun _ => 1 := by
      have : IsOpen {t : ℝ | |t| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [this.mem_nhds hs] with t ht
      exact bump1_of_abs_le hrr (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hs0 : s ≠ 0 := by
      intro h; apply hs; rw [h, abs_zero]; exact hr
    exact (Real.smoothTransition.contDiff (n := 2)).contDiffAt.comp s
      ((contDiffAt_const.sub (contDiffAt_abs (n := 2) hs0)).div_const _)

/-! ### The cube cutoff on `ℝᴺ` -/

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- `cubeCut r r' x = Πᵢ bump1 r r' (xᵢ)`. -/
def cubeCut (r r' : ℝ) (x : E) : ℝ := ∏ i, bump1 r r' (x i)

theorem cubeCut_nonneg (r r' : ℝ) (x : E) : 0 ≤ cubeCut r r' x :=
  Finset.prod_nonneg fun i _ => bump1_nonneg _ _ _

theorem cubeCut_le_one (r r' : ℝ) (x : E) : cubeCut r r' x ≤ 1 :=
  Finset.prod_le_one (fun i _ => bump1_nonneg _ _ _) fun i _ => bump1_le_one _ _ _

theorem cubeCut_eq_one {r r' : ℝ} (hrr : r < r') {x : E} (hx : ∀ i, |x i| ≤ r) :
    cubeCut r r' x = 1 :=
  Finset.prod_eq_one fun i _ => bump1_of_abs_le hrr (hx i)

theorem cubeCut_eq_zero {r r' : ℝ} (hrr : r < r') {x : E} {i : Fin N} (hi : r' ≤ |x i|) :
    cubeCut r r' x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (bump1_of_le_abs hrr hi)

/-- The support of `cubeCut r r'` lies in the closed cube `[−r', r']ᴺ`. -/
theorem abs_le_of_cubeCut_ne_zero {r r' : ℝ} (hrr : r < r') {x : E} (hx : cubeCut r r' x ≠ 0)
    (i : Fin N) : |x i| ≤ r' :=
  le_of_not_gt fun h => hx (cubeCut_eq_zero hrr h.le)

theorem contDiff_cubeCut {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    ContDiff ℝ 2 (cubeCut (N := N) r r') :=
  contDiff_prod fun i _ => (contDiff_bump1 hr hrr).comp (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff

theorem norm_proj_apply_le (i : Fin N) (v : E) : ‖(EuclideanSpace.proj i : E →L[ℝ] ℝ) v‖ ≤ ‖v‖ := by
  show ‖v i‖ ≤ ‖v‖
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem hasFDerivAt_cubeCut {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (x : E) :
    HasFDerivAt (cubeCut r r') (∑ i, (∏ j ∈ Finset.univ.erase i, bump1 r r' (x j)) •
      (deriv (bump1 r r') (x i) • (EuclideanSpace.proj i : E →L[ℝ] ℝ))) x := by
  classical
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasFDerivAt (fun y : E => bump1 r r' (y i))
      (deriv (bump1 r r') (x i) • (EuclideanSpace.proj i : E →L[ℝ] ℝ)) x := fun i _ => by
    have := (hasDerivAt_bump1 hr hrr (x i)).hasFDerivAt.comp x
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
    refine this.congr_fderiv ?_
    rw [(hasDerivAt_bump1 hr hrr (x i)).deriv]
    refine ContinuousLinearMap.ext fun v => ?_
    split_ifs <;> simp [mul_comm]
  exact HasFDerivAt.finsetProd h

/-- `‖∇ cubeCut‖ ≤ N stBound/(r' − r)`. -/
theorem norm_fderiv_cubeCut_le {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (x : E) :
    ‖fderiv ℝ (cubeCut r r') x‖ ≤ N * stBound / (r' - r) := by
  rw [(hasFDerivAt_cubeCut hr hrr x).fderiv]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin N, ‖(∏ j ∈ Finset.univ.erase i, bump1 r r' (x j)) •
      (deriv (bump1 r r') (x i) • (EuclideanSpace.proj i : E →L[ℝ] ℝ))‖ ≤ stBound / (r' - r) := by
    intro i
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |∏ j ∈ Finset.univ.erase i, bump1 r r' (x j)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => bump1_nonneg _ _ _)]
      exact Finset.prod_le_one (fun j _ => bump1_nonneg _ _ _) fun j _ => bump1_le_one _ _ _
    have h2 : ‖(EuclideanSpace.proj i : E →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact norm_proj_apply_le i v
    have h3 := abs_deriv_bump1_le hr hrr (x i)
    have h4 : 0 ≤ stBound / (r' - r) := div_nonneg stBound_nonneg (by linarith)
    calc |∏ j ∈ Finset.univ.erase i, bump1 r r' (x j)| *
          (|deriv (bump1 r r') (x i)| * ‖(EuclideanSpace.proj i : E →L[ℝ] ℝ)‖)
        ≤ 1 * (stBound / (r' - r) * 1) := by gcongr
      _ = stBound / (r' - r) := by ring
  calc ∑ i, ‖(∏ j ∈ Finset.univ.erase i, bump1 r r' (x j)) •
        (deriv (bump1 r r') (x i) • (EuclideanSpace.proj i : E →L[ℝ] ℝ))‖
      ≤ ∑ _i : Fin N, stBound / (r' - r) := Finset.sum_le_sum fun i _ => hterm i
    _ = N * stBound / (r' - r) := by simp [Finset.sum_const, mul_div_assoc]

/-! ### The box cutoff on `ℝᴺ × ℝ` -/

/-- The first and second coordinates of `ℝᴺ × ℝ` as continuous linear maps. -/
def fstL : P →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ : P →L[ℝ] E × ℝ)

def sndL : P →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ : P →L[ℝ] E × ℝ)

@[simp] theorem fstL_apply (p : P) : fstL p = (WithLp.ofLp p).1 := rfl
@[simp] theorem sndL_apply (p : P) : sndL p = (WithLp.ofLp p).2 := rfl

theorem norm_fstL_le : ‖(fstL : P →L[ℝ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, fstL_apply, ← Real.sqrt_sq (norm_nonneg p), WithLp.prod_norm_sq_eq_of_L2,
      ← Real.sqrt_sq (norm_nonneg (WithLp.ofLp p).1)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem norm_sndL_le : ‖(sndL : P →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, sndL_apply, ← Real.sqrt_sq (norm_nonneg p), WithLp.prod_norm_sq_eq_of_L2,
      ← Real.sqrt_sq (norm_nonneg (WithLp.ofLp p).2)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- `boxCut r r' (x, z) = cubeCut r r' x · bump1 1 2 z`. -/
def boxCut (r r' : ℝ) (p : P) : ℝ := cubeCut r r' (WithLp.ofLp p).1 * bump1 1 2 (WithLp.ofLp p).2

theorem boxCut_nonneg (r r' : ℝ) (p : P) : 0 ≤ boxCut r r' p :=
  mul_nonneg (cubeCut_nonneg _ _ _) (bump1_nonneg _ _ _)

theorem boxCut_le_one (r r' : ℝ) (p : P) : boxCut r r' p ≤ 1 :=
  mul_le_one₀ (cubeCut_le_one _ _ _) (bump1_nonneg _ _ _) (bump1_le_one _ _ _)

/-- On the bottom `z = 0` the box cutoff is the cube cutoff. -/
theorem boxCut_pt_zero (r r' : ℝ) (x : E) : boxCut r r' (pt x 0) = cubeCut r r' x := by
  simp [boxCut, pt, bump1_of_abs_le (by norm_num : (1 : ℝ) < 2) (by simp : |(0 : ℝ)| ≤ 1)]

theorem boxCut_eq_one {r r' : ℝ} (hrr : r < r') {p : P} (hx : ∀ i, |(WithLp.ofLp p).1 i| ≤ r)
    (hz : |(WithLp.ofLp p).2| ≤ 1) : boxCut r r' p = 1 := by
  rw [boxCut, cubeCut_eq_one hrr hx, bump1_of_abs_le (by norm_num) hz, mul_one]

/-- The support of `boxCut r r'` lies in `[−r', r']ᴺ × [−2, 2]`. -/
theorem boxCut_eq_zero_of_abs {r r' : ℝ} (hrr : r < r') {p : P}
    (h : (∃ i, r' ≤ |(WithLp.ofLp p).1 i|) ∨ 2 ≤ |(WithLp.ofLp p).2|) : boxCut r r' p = 0 := by
  rcases h with ⟨i, hi⟩ | hz
  · rw [boxCut, cubeCut_eq_zero hrr hi, zero_mul]
  · rw [boxCut, bump1_of_le_abs (by norm_num) hz, mul_zero]

theorem mem_of_boxCut_ne_zero {r r' : ℝ} (hrr : r < r') {p : P} (h : boxCut r r' p ≠ 0) :
    (∀ i, |(WithLp.ofLp p).1 i| ≤ r') ∧ |(WithLp.ofLp p).2| ≤ 2 := by
  refine ⟨fun i => le_of_not_gt fun hi => h (boxCut_eq_zero_of_abs hrr (Or.inl ⟨i, hi.le⟩)),
    le_of_not_gt fun hz => h (boxCut_eq_zero_of_abs hrr (Or.inr hz.le))⟩

theorem contDiff_boxCut {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    ContDiff ℝ 2 (boxCut (N := N) r r') :=
  ((contDiff_cubeCut hr hrr).comp (fstL (N := N)).contDiff).mul
    ((contDiff_bump1 (by norm_num) (by norm_num)).comp (sndL (N := N)).contDiff)

/-- The closed set `[−r', r']ᴺ × [−2, 2]` is compact. -/
theorem isCompact_closedBox (r' : ℝ) :
    IsCompact {p : P | (∀ i, |(WithLp.ofLp p).1 i| ≤ r') ∧ |(WithLp.ofLp p).2| ≤ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc2 : Continuous fun p : P => |(WithLp.ofLp p).2| := by fun_prop
    refine IsClosed.inter ?_ (isClosed_le hc2 continuous_const)
    have : {p : P | ∀ i, |(WithLp.ofLp p).1 i| ≤ r'} = ⋂ i, {p : P | |(WithLp.ofLp p).1 i| ≤ r'} := by
      ext; simp
    show IsClosed {p : P | ∀ i, |(WithLp.ofLp p).1 i| ≤ r'}
    rw [this]
    exact isClosed_iInter fun i => isClosed_le
      (by fun_prop : Continuous fun p : P => |(WithLp.ofLp p).1 i|) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(N * r' ^ 2 + 4), fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖(WithLp.ofLp p).1‖ ^ 2 ≤ N * r' ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖(WithLp.ofLp p).1 i‖ ^ 2 ≤ ∑ _i : Fin N, r' ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, ← sq_abs r']
            exact pow_le_pow_left₀ (abs_nonneg _) ((hp.1 i).trans (le_abs_self r')) 2
        _ = N * r' ^ 2 := by simp
    have h2 : ‖(WithLp.ofLp p).2‖ ^ 2 ≤ 4 := by
      rw [Real.norm_eq_abs]; nlinarith [hp.2, abs_nonneg (WithLp.ofLp p).2]
    rw [← Real.sqrt_sq (norm_nonneg p), WithLp.prod_norm_sq_eq_of_L2]
    exact Real.sqrt_le_sqrt (add_le_add h1 h2)

theorem hasCompactSupport_boxCut {r r' : ℝ} (hrr : r < r') :
    HasCompactSupport (boxCut (N := N) r r') :=
  (isCompact_closedBox r').of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun p hp => mem_of_boxCut_ne_zero hrr hp)
      (isCompact_closedBox r').isClosed)

theorem tsupport_boxCut_subset {r r' : ℝ} (hrr : r < r') :
    tsupport (boxCut (N := N) r r') ⊆ {p : P | (∀ i, |(WithLp.ofLp p).1 i| ≤ r') ∧ |(WithLp.ofLp p).2| ≤ 2} :=
  closure_minimal (fun p hp => mem_of_boxCut_ne_zero hrr hp) (isCompact_closedBox r').isClosed

/-- `boxCut r r'` is a box cutoff of `box R` for `r' < R`, `2 < R`. -/
theorem isBoxCutoff_boxCut {r r' R : ℝ} (hr : 0 < r) (hrr : r < r') (hR : r' < R) (h2 : 2 < R) :
    IsBoxCutoff R (boxCut (N := N) r r') := by
  refine ⟨contDiff_boxCut hr hrr, hasCompactSupport_boxCut hrr, fun p hp => ?_⟩
  obtain ⟨hx, hz⟩ := tsupport_boxCut_subset hrr hp
  exact ⟨mem_cube_zero_iff.2 fun i => (hx i).trans_lt hR, hz.trans_lt h2⟩

theorem hasFDerivAt_boxCut {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (p : P) :
    HasFDerivAt (boxCut r r')
      (bump1 1 2 (WithLp.ofLp p).2 • (fderiv ℝ (cubeCut r r') (WithLp.ofLp p).1).comp fstL +
        cubeCut r r' (WithLp.ofLp p).1 • (deriv (bump1 1 2) (WithLp.ofLp p).2 • sndL)) p := by
  have h1 : HasFDerivAt (fun q : P => cubeCut r r' (WithLp.ofLp q).1)
      ((fderiv ℝ (cubeCut r r') (WithLp.ofLp p).1).comp fstL) p :=
    ((contDiff_cubeCut hr hrr).differentiable (by norm_num) _).hasFDerivAt.comp p
      (fstL (N := N)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : P => bump1 1 2 (WithLp.ofLp q).2)
      (deriv (bump1 1 2) (WithLp.ofLp p).2 • sndL) p := by
    have hd := hasDerivAt_bump1 (r := 1) (r' := 2) (by norm_num) (by norm_num) (WithLp.ofLp p).2
    have := hd.hasFDerivAt.comp p (sndL (N := N)).hasFDerivAt
    refine this.congr_fderiv ?_
    rw [hd.deriv]
    refine ContinuousLinearMap.ext fun v => ?_
    split_ifs <;> simp [mul_comm]
  exact (h1.mul h2).congr_fderiv (add_comm _ _)

/-- `‖∇ boxCut r r'‖ ≤ N stBound/(r' − r) + stBound`. -/
theorem norm_fderiv_boxCut_le {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (p : P) :
    ‖fderiv ℝ (boxCut r r') p‖ ≤ N * stBound / (r' - r) + stBound := by
  rw [(hasFDerivAt_boxCut hr hrr p).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bump1_nonneg _ _ _)]
    calc bump1 1 2 (WithLp.ofLp p).2 * ‖(fderiv ℝ (cubeCut r r') (WithLp.ofLp p).1).comp fstL‖
        ≤ 1 * (‖fderiv ℝ (cubeCut r r') (WithLp.ofLp p).1‖ * ‖(fstL : P →L[ℝ] E)‖) :=
          mul_le_mul (bump1_le_one _ _ _) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            zero_le_one
      _ ≤ 1 * (N * stBound / (r' - r) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (norm_fderiv_cubeCut_le hr hrr _) norm_fstL_le
            (norm_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg N) stBound_nonneg)
              (by linarith))) zero_le_one
      _ = N * stBound / (r' - r) := by ring
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (cubeCut_nonneg _ _ _)]
    have h := abs_deriv_bump1_le (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (WithLp.ofLp p).2
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
    calc cubeCut r r' (WithLp.ofLp p).1 * (|deriv (bump1 1 2) (WithLp.ofLp p).2| * ‖(sndL : P →L[ℝ] ℝ)‖)
        ≤ 1 * (stBound * 1) :=
          mul_le_mul (cubeCut_le_one _ _ _) (mul_le_mul h norm_sndL_le (norm_nonneg _)
            stBound_nonneg) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
      _ = stBound := by ring

end CaffarelliVasseur2010
