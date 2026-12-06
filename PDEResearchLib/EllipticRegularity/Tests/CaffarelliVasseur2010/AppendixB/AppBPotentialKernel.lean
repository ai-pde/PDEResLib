import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDefs

/-!
# Appendix B: the kernel `∇ₓP` (helpers for `AppBPotential`)

Facts on `gradP` used by the potential estimates:

* oddness in `x`, homogeneity of degree `−(N+1)` in `(t, x)`;
* moments `∫ |∇ₓP_τ(z)| |z|^β dz = c_β τ^{β−1}` (`0 ≤ β < 2`) and `∫ ∇ₓP_τ = 0`;
* the space-time kernel `Y ↦ gradP Y.1 Y.2` is smooth off `0`, so by homogeneity and compactness
  its first and second differences obey `|Δ_u K(Y)| ≤ C |u| |Y|^{−N−2}` and
  `|Δ²_u K(Y)| ≤ C |u|² |Y|^{−N−3}` for `|u| ≤ |Y|/10`;
* the far integral `∫ |(σ, z)|^{−γ} dz = c_γ σ^{N−γ}` (`γ > N`, max norm on `ℝ × ℝᴺ`).
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The constant `−(N+1) c_N` in front of `gradP`. -/
def gradPConst (N : ℕ) : ℝ := -((N : ℝ) + 1) * lapConst N

/-- The exponent `−(N+3)/2` in `gradP`. -/
def gradPExp (N : ℕ) : ℝ := -((N : ℝ) + 3) / 2

theorem gradP_eq (t : ℝ) (x : E) :
    gradP t x = (gradPConst N * t * (‖x‖ ^ 2 + t ^ 2) ^ gradPExp N) • x := rfl

/-- `∇ₓP_t` is odd in `x`. -/
theorem gradP_neg (t : ℝ) (x : E) : gradP t (-x) = -gradP t x := by
  simp [gradP_eq]

/-- `∇ₓP` is homogeneous of degree `−(N+1)`. -/
theorem gradP_smul {l : ℝ} (hl : 0 < l) (t : ℝ) (x : E) :
    gradP (l * t) (l • x) = l ^ (-((N : ℝ) + 1)) • gradP t x := by
  have hq : ‖l • x‖ ^ 2 + (l * t) ^ 2 = l ^ 2 * (‖x‖ ^ 2 + t ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]; ring
  have hp : (l ^ 2 * (‖x‖ ^ 2 + t ^ 2)) ^ gradPExp N
      = l ^ (2 * gradPExp N) * (‖x‖ ^ 2 + t ^ 2) ^ gradPExp N := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hl.le]
    norm_cast
  have hexp : l * l ^ (2 * gradPExp N) * l = l ^ (-((N : ℝ) + 1)) := by
    rw [mul_comm, ← mul_assoc, ← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hl]
    congr 1; simp [gradPExp]; ring
  rw [gradP_eq, gradP_eq, hq, hp, smul_smul, smul_smul, ← hexp]
  congr 1; ring

/-- Norm of `∇ₓP_t` for `t ≥ 0`. -/
theorem norm_gradP {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖gradP t x‖ = |gradPConst N| * t * (‖x‖ ^ 2 + t ^ 2) ^ gradPExp N * ‖x‖ := by
  rw [gradP_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]

/-- `gradP` is jointly measurable. -/
theorem measurable_gradP : Measurable fun q : ℝ × E => gradP q.1 q.2 := by
  unfold gradP; fun_prop

/-- `∇ₓP_t` is continuous for `t ≠ 0`. -/
theorem continuous_gradP {t : ℝ} (ht : t ≠ 0) : Continuous (gradP (N := N) t) := by
  show Continuous fun x : E => (gradPConst N * t * (‖x‖ ^ 2 + t ^ 2) ^ gradPExp N) • x
  have h : Continuous fun x : E => (‖x‖ ^ 2 + t ^ 2) ^ gradPExp N :=
    (by fun_prop : Continuous fun x : E => ‖x‖ ^ 2 + t ^ 2).rpow_const
      fun x => Or.inl (by have := pow_pos (abs_pos.2 ht) 2; rw [sq_abs] at this; positivity)
  fun_prop

/-! ### Moments of `∇ₓP_τ` -/

/-- The moment constant `∫ |∇ₓP_1(w)| |w|^β dw`. -/
def momConst (N : ℕ) (β : ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin N), ‖gradP 1 w‖ * ‖w‖ ^ β

/-- `|w|^β ≤ (1 + |w|²)^{β/2}` for `β ≥ 0`. -/
theorem norm_rpow_le_one_add_sq {β : ℝ} (hβ : 0 ≤ β) (w : E) :
    ‖w‖ ^ β ≤ (1 + ‖w‖ ^ 2) ^ (β / 2) := by
  calc ‖w‖ ^ β = (‖w‖ ^ 2) ^ (β / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

/-- The unit-time moment integrand is integrable for `0 ≤ β < 2`. -/
theorem integrable_mom_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) :
    Integrable fun w : E => ‖gradP 1 w‖ * ‖w‖ ^ β := by
  have hr : ((Module.finrank ℝ E : ℕ) : ℝ) < (N : ℝ) + 2 - β := by
    rw [finrank_euclideanSpace_fin]; linarith
  refine ((integrable_rpow_neg_one_add_norm_sq (μ := volume) hr).const_mul
    |gradPConst N|).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((continuous_gradP one_ne_zero).norm.mul
      (continuous_norm.rpow_const fun _ => Or.inr hβ0)).aestronglyMeasurable
  have h1 := norm_rpow_le_one_add_sq zero_le_one w
  have h2 := norm_rpow_le_one_add_sq hβ0 w
  rw [Real.rpow_one] at h1
  have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), norm_gradP zero_le_one, one_pow, add_comm (‖w‖ ^ 2),
    mul_one]
  calc |gradPConst N| * (1 + ‖w‖ ^ 2) ^ gradPExp N * ‖w‖ * ‖w‖ ^ β
      ≤ |gradPConst N| * (1 + ‖w‖ ^ 2) ^ gradPExp N * (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ)
          * (1 + ‖w‖ ^ 2) ^ (β / 2) := by gcongr
    _ = |gradPConst N| * (1 + ‖w‖ ^ 2) ^ (-((N : ℝ) + 2 - β) / 2) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add hpos, ← Real.rpow_add hpos, gradPExp]
        congr 2; ring

/-- Scaling of the moment integrand: `|∇ₓP_τ(z)| |z|^β = τ^{β−1−N} |∇ₓP_1(z/τ)| |z/τ|^β`. -/
theorem mom_scale {τ : ℝ} (hτ : 0 < τ) (β : ℝ) (z : E) :
    ‖gradP τ z‖ * ‖z‖ ^ β = τ ^ (β - 1 - N) * (‖gradP 1 (τ⁻¹ • z)‖ * ‖τ⁻¹ • z‖ ^ β) := by
  have hz : z = τ • (τ⁻¹ • z) := by rw [smul_inv_smul₀ hτ.ne']
  have hK : gradP τ z = τ ^ (-((N : ℝ) + 1)) • gradP 1 (τ⁻¹ • z) := by
    rw [← gradP_smul hτ, mul_one, ← hz]
  have hn : ‖z‖ = τ * ‖τ⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le), ← mul_assoc, mul_inv_cancel₀ hτ.ne',
      one_mul]
  rw [hK, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _), hn,
    Real.mul_rpow hτ.le (norm_nonneg _)]
  have : τ ^ (β - 1 - N) = τ ^ (-((N : ℝ) + 1)) * τ ^ β := by
    rw [← Real.rpow_add hτ]; ring_nf
  rw [this]; ring

/-- The moment integrand `|∇ₓP_τ(z)| |z|^β` is integrable (`τ > 0`, `0 ≤ β < 2`). -/
theorem integrable_mom {τ : ℝ} (hτ : 0 < τ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) :
    Integrable fun z : E => ‖gradP τ z‖ * ‖z‖ ^ β := by
  simp_rw [mom_scale hτ]
  exact ((integrable_mom_one hβ0 hβ2).comp_smul (inv_ne_zero hτ.ne')).const_mul _

/-- `∫ |∇ₓP_τ(z)| |z|^β dz = c_β τ^{β−1}`. -/
theorem integral_mom {τ : ℝ} (hτ : 0 < τ) (β : ℝ) :
    ∫ z : E, ‖gradP τ z‖ * ‖z‖ ^ β = momConst N β * τ ^ (β - 1) := by
  simp_rw [mom_scale hτ]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun w : E => ‖gradP 1 w‖ * ‖w‖ ^ β) hτ.le,
    finrank_euclideanSpace_fin, smul_eq_mul, momConst, ← mul_assoc, mul_comm _ (∫ _, _),
    ← Real.rpow_natCast, ← Real.rpow_add hτ]
  ring_nf

theorem momConst_nonneg (β : ℝ) : 0 ≤ momConst N β :=
  integral_nonneg fun _ => by positivity

/-- `∇ₓP_τ` is integrable for `τ > 0`. -/
theorem integrable_gradP {τ : ℝ} (hτ : 0 < τ) : Integrable (gradP (N := N) τ) := by
  refine (integrable_mom hτ le_rfl two_pos).mono' (continuous_gradP hτ.ne').aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp

/-- `∫ ∇ₓP_τ = 0` (oddness). -/
theorem integral_gradP (τ : ℝ) : ∫ z : E, gradP τ z = 0 := by
  have h := integral_neg_eq_self (gradP (N := N) τ) volume
  simp only [gradP_neg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ z : E, gradP τ z = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### The space-time kernel and its differences -/

/-- The space-time kernel `K(t, x) = ∇ₓP_t(x)` (the formula, not extended by `0`). -/
def gradPK (Y : ℝ × EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := gradP Y.1 Y.2

/-- `K` is homogeneous of degree `−(N+1)`. -/
theorem gradPK_smul {l : ℝ} (hl : 0 < l) (Y : ℝ × E) :
    gradPK (l • Y) = l ^ (-((N : ℝ) + 1)) • gradPK Y :=
  gradP_smul hl Y.1 Y.2

/-- `K` is `C²` away from the origin. -/
theorem contDiffAt_gradPK {Y : ℝ × E} (hY : Y ≠ 0) : ContDiffAt ℝ 2 (gradPK (N := N)) Y := by
  have hq : ‖Y.2‖ ^ 2 + Y.1 ^ 2 ≠ 0 := by
    intro h
    have h1 : Y.1 = 0 := by nlinarith [sq_nonneg ‖Y.2‖, sq_nonneg Y.1]
    have h2 : ‖Y.2‖ = 0 := by nlinarith [sq_nonneg ‖Y.2‖, sq_nonneg Y.1]
    exact hY (Prod.ext h1 (norm_eq_zero.1 h2))
  have hs : ContDiffAt ℝ 2 (fun Z : ℝ × E => ‖Z.2‖ ^ 2 + Z.1 ^ 2) Y :=
    (((contDiff_norm_sq ℝ).comp contDiff_snd).add (contDiff_fst.pow 2)).contDiffAt
  exact ((contDiffAt_const.mul contDiffAt_fst).mul (hs.rpow_const_of_ne hq)).smul contDiffAt_snd

theorem ne_zero_of_half_le {Y : ℝ × E} (h : 1 / 2 ≤ ‖Y‖) : Y ≠ 0 := by
  rintro rfl; norm_num at h

theorem isCompact_annulus : IsCompact {Y : ℝ × E | 1 / 2 ≤ ‖Y‖ ∧ ‖Y‖ ≤ 2} := by
  have : {Y : ℝ × E | 1 / 2 ≤ ‖Y‖ ∧ ‖Y‖ ≤ 2} = closedBall 0 2 ∩ {Y | 1 / 2 ≤ ‖Y‖} := by
    ext Y; simp [and_comm]
  rw [this]
  exact (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm)

/-- `DK` is bounded on the annulus `1/2 ≤ |Y| ≤ 2`. -/
theorem exists_bound_fderiv_gradPK :
    ∃ C, ∀ Y : ℝ × E, 1 / 2 ≤ ‖Y‖ → ‖Y‖ ≤ 2 → ‖fderiv ℝ (gradPK (N := N)) Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_annulus (N := N)).exists_bound_of_continuousOn
    (f := fderiv ℝ (gradPK (N := N))) fun Y hY =>
      ((contDiffAt_gradPK (ne_zero_of_half_le hY.1)).fderiv_right
        (m := 1) le_rfl).continuousAt.continuousWithinAt
  exact ⟨C, fun Y h1 h2 => hC Y ⟨h1, h2⟩⟩

/-- `D²K` is bounded on the annulus `1/2 ≤ |Y| ≤ 2`. -/
theorem exists_bound_fderiv2_gradPK :
    ∃ C, ∀ Y : ℝ × E, 1 / 2 ≤ ‖Y‖ → ‖Y‖ ≤ 2 →
      ‖fderiv ℝ (fderiv ℝ (gradPK (N := N))) Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_annulus (N := N)).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (gradPK (N := N)))) fun Y hY =>
      (((contDiffAt_gradPK (ne_zero_of_half_le hY.1)).fderiv_right
        (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  exact ⟨C, fun Y h1 h2 => hC Y ⟨h1, h2⟩⟩

/-- Points of `closedBall Y r` with `|Y| = 1`, `r ≤ 1/2` lie in the annulus. -/
theorem mem_annulus_of_mem_closedBall {Y Z : ℝ × E} (hY : ‖Y‖ = 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (hZ : Z ∈ closedBall Y r) : 1 / 2 ≤ ‖Z‖ ∧ ‖Z‖ ≤ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hZ
  have h1 := norm_sub_norm_le Y Z
  have h2 := norm_sub_norm_le Z Y
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- First difference of `K` at unit scale. -/
theorem norm_gradPK_sub_le_unit {C : ℝ}
    (hC : ∀ Y : ℝ × E, 1 / 2 ≤ ‖Y‖ → ‖Y‖ ≤ 2 → ‖fderiv ℝ (gradPK (N := N)) Y‖ ≤ C)
    {Y u : ℝ × E} (hY : ‖Y‖ = 1) (hu : ‖u‖ ≤ 1 / 10) :
    ‖gradPK (Y + u) - gradPK Y‖ ≤ C * ‖u‖ := by
  have hmem := fun Z (hZ : Z ∈ closedBall Y (1 / 10)) =>
    mem_annulus_of_mem_closedBall hY (by norm_num) hZ
  have := (convex_closedBall Y (1 / 10)).norm_image_sub_le_of_norm_fderiv_le
    (f := gradPK (N := N))
    (fun Z hZ => (contDiffAt_gradPK (ne_zero_of_half_le (hmem Z hZ).1)).differentiableAt
      (by norm_num))
    (fun Z hZ => hC Z (hmem Z hZ).1 (hmem Z hZ).2) (mem_closedBall_self (by norm_num))
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hu)
  rwa [add_sub_cancel_left] at this

/-- Second difference of `K` at unit scale. -/
theorem norm_gradPK_sub2_le_unit {C : ℝ}
    (hC : ∀ Y : ℝ × E, 1 / 2 ≤ ‖Y‖ → ‖Y‖ ≤ 2 →
      ‖fderiv ℝ (fderiv ℝ (gradPK (N := N))) Y‖ ≤ C)
    {Y u : ℝ × E} (hY : ‖Y‖ = 1) (hu : ‖u‖ ≤ 1 / 10) :
    ‖gradPK (Y + u) + gradPK (Y - u) - (2 : ℝ) • gradPK Y‖ ≤ C * ‖u‖ ^ 2 := by
  have hmem := fun Z (hZ : Z ∈ closedBall Y (1 / 5)) =>
    mem_annulus_of_mem_closedBall hY (by norm_num) hZ
  have hK := fun Z (hZ : Z ∈ closedBall Y (1 / 5)) =>
    contDiffAt_gradPK (N := N) (ne_zero_of_half_le (hmem Z hZ).1)
  -- Lipschitz bound for `DK` on `closedBall Y (1/5)`
  have hlip : ∀ Z ∈ closedBall Y (1 / 5), ∀ Z' ∈ closedBall Y (1 / 5),
      ‖fderiv ℝ (gradPK (N := N)) Z - fderiv ℝ gradPK Z'‖ ≤ C * ‖Z - Z'‖ := fun Z hZ Z' hZ' =>
    (convex_closedBall Y (1 / 5)).norm_image_sub_le_of_norm_fderiv_le
      (fun W hW => ((hK W hW).fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num))
      (fun W hW => hC W (hmem W hW).1 (hmem W hW).2) hZ' hZ
  have hball : ∀ Z ∈ closedBall Y ‖u‖, Z ∈ closedBall Y (1 / 5) ∧ Z - u ∈ closedBall Y (1 / 5) := by
    intro Z hZ
    rw [mem_closedBall, dist_eq_norm] at hZ ⊢
    refine ⟨by linarith, ?_⟩
    rw [mem_closedBall, dist_eq_norm, sub_right_comm]
    calc ‖Z - Y - u‖ ≤ ‖Z - Y‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ 1 / 5 := by linarith
  -- MVT for `Φ Z = K Z − K (Z − u)` on `closedBall Y |u|`
  have hderiv : ∀ Z ∈ closedBall Y ‖u‖, HasFDerivWithinAt
      (fun Z => gradPK (N := N) Z - gradPK (Z - u))
      (fderiv ℝ gradPK Z - fderiv ℝ gradPK (Z - u)) (closedBall Y ‖u‖) Z := by
    intro Z hZ
    have h1 := ((hK Z (hball Z hZ).1).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((hK (Z - u) (hball Z hZ).2).differentiableAt (by norm_num)).hasFDerivAt.comp Z
      ((hasFDerivAt_id Z).sub_const u)
    have h3 : HasFDerivAt (fun Z => gradPK (N := N) Z - gradPK (Z - u))
        (fderiv ℝ gradPK Z - (fderiv ℝ gradPK (Z - u)).comp (ContinuousLinearMap.id ℝ _)) Z :=
      h1.sub h2
    rw [ContinuousLinearMap.comp_id] at h3
    exact h3.hasFDerivWithinAt
  have hbd : ∀ Z ∈ closedBall Y ‖u‖,
      ‖fderiv ℝ (gradPK (N := N)) Z - fderiv ℝ gradPK (Z - u)‖ ≤ C * ‖u‖ := by
    intro Z hZ
    simpa using hlip Z (hball Z hZ).1 (Z - u) (hball Z hZ).2
  have := (convex_closedBall Y ‖u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd
    (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  rw [add_sub_cancel_left, add_sub_cancel_right] at this
  calc _ = ‖gradPK (Y + u) - gradPK Y - (gradPK Y - gradPK (Y - u))‖ := by
        congr 1; rw [two_smul]; abel
    _ ≤ C * ‖u‖ * ‖u‖ := this
    _ = C * ‖u‖ ^ 2 := by ring

/-- Rescaling to the unit sphere: `K(Y + u) = |Y|^{−(N+1)} K(Y/|Y| + u/|Y|)`. -/
theorem gradPK_rescale {Y : ℝ × E} (hl : 0 < ‖Y‖) (u : ℝ × E) :
    gradPK (Y + u) = ‖Y‖ ^ (-((N : ℝ) + 1)) • gradPK (‖Y‖⁻¹ • Y + ‖Y‖⁻¹ • u) := by
  rw [← gradPK_smul hl, smul_add, smul_inv_smul₀ hl.ne', smul_inv_smul₀ hl.ne']

theorem norm_inv_smul_self {Y : ℝ × E} (hl : 0 < ‖Y‖) : ‖‖Y‖⁻¹ • Y‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne']

theorem norm_inv_smul_le {Y u : ℝ × E} (hl : 0 < ‖Y‖) (h : 10 * ‖u‖ ≤ ‖Y‖) :
    ‖‖Y‖⁻¹ • u‖ ≤ 1 / 10 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), inv_mul_le_iff₀ hl]; linarith

/-- **First difference of `K`**: `|K(Y+u) − K(Y)| ≤ C |u| |Y|^{−N−2}` for `10|u| ≤ |Y|`. -/
theorem exists_gradPK_diff1 : ∃ C, 0 ≤ C ∧ ∀ Y u : ℝ × E, 10 * ‖u‖ ≤ ‖Y‖ →
    ‖gradPK (Y + u) - gradPK Y‖ ≤ C * ‖u‖ * ‖Y‖ ^ (-((N : ℝ) + 2)) := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv_gradPK (N := N)
  refine ⟨max C 0, le_max_right _ _, fun Y u h => ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg Y) with h0 | hl
  · have : u = 0 := norm_eq_zero.1 (by linarith [norm_nonneg u])
    simp [this]
  have key := norm_gradPK_sub_le_unit hC (norm_inv_smul_self hl) (norm_inv_smul_le hl h)
  have e2 := gradPK_rescale hl 0
  simp only [add_zero, smul_zero] at e2
  rw [gradPK_rescale hl u, e2, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hl.le _)]
  have hexp : ‖Y‖ ^ (-((N : ℝ) + 2)) = ‖Y‖ ^ (-((N : ℝ) + 1)) * ‖Y‖⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hl]; ring_nf
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le)] at key
  calc _ ≤ ‖Y‖ ^ (-((N : ℝ) + 1)) * (C * (‖Y‖⁻¹ * ‖u‖)) := by gcongr
    _ ≤ ‖Y‖ ^ (-((N : ℝ) + 1)) * (max C 0 * (‖Y‖⁻¹ * ‖u‖)) := by
        gcongr; exact le_max_left _ _
    _ = _ := by rw [hexp]; ring

/-- **Second difference of `K`**: `|K(Y+u) + K(Y−u) − 2K(Y)| ≤ C |u|² |Y|^{−N−3}` for
`10|u| ≤ |Y|`. -/
theorem exists_gradPK_diff2 : ∃ C, 0 ≤ C ∧ ∀ Y u : ℝ × E, 10 * ‖u‖ ≤ ‖Y‖ →
    ‖gradPK (Y + u) + gradPK (Y - u) - (2 : ℝ) • gradPK Y‖
      ≤ C * ‖u‖ ^ 2 * ‖Y‖ ^ (-((N : ℝ) + 3)) := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv2_gradPK (N := N)
  refine ⟨max C 0, le_max_right _ _, fun Y u h => ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg Y) with h0 | hl
  · have : u = 0 := norm_eq_zero.1 (by linarith [norm_nonneg u])
    simp [this, two_smul]
  have key := norm_gradPK_sub2_le_unit hC (norm_inv_smul_self hl) (norm_inv_smul_le hl h)
  have e2 := gradPK_rescale hl 0
  simp only [add_zero, smul_zero] at e2
  have e3 := gradPK_rescale hl (-u)
  rw [smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at e3
  rw [gradPK_rescale hl u, e2, e3, smul_comm (2 : ℝ), ← smul_add, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hl.le _)]
  have hexp : ‖Y‖ ^ (-((N : ℝ) + 3)) = ‖Y‖ ^ (-((N : ℝ) + 1)) * ‖Y‖⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add hl]
    push_cast; ring_nf
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le)] at key
  calc _ ≤ ‖Y‖ ^ (-((N : ℝ) + 1)) * (C * (‖Y‖⁻¹ * ‖u‖) ^ 2) := by gcongr
    _ ≤ ‖Y‖ ^ (-((N : ℝ) + 1)) * (max C 0 * (‖Y‖⁻¹ * ‖u‖) ^ 2) := by
        gcongr; exact le_max_left _ _
    _ = _ := by rw [hexp]; ring

/-! ### The far integral `∫ |(σ, z)|^{−γ} dz` -/

/-- The far constant `∫ |(1, w)|^{−γ} dw` (max norm). -/
def farConst (N : ℕ) (γ : ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin N), ‖((1 : ℝ), w)‖ ^ (-γ)

theorem farConst_nonneg (γ : ℝ) : 0 ≤ farConst N γ :=
  integral_nonneg fun _ => by positivity

/-- `w ↦ |(1, w)|^{−γ}` is integrable for `γ > N`. -/
theorem integrable_far_one {γ : ℝ} (hγ : (N : ℝ) < γ) :
    Integrable fun w : E => ‖((1 : ℝ), w)‖ ^ (-γ) := by
  have hr : ((Module.finrank ℝ E : ℕ) : ℝ) < γ := by rwa [finrank_euclideanSpace_fin]
  refine ((integrable_one_add_norm (μ := volume) hr).const_mul ((2 : ℝ) ^ γ)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun w => ?_)
  have hmax : (1 + ‖w‖) / 2 ≤ ‖((1 : ℝ), w)‖ := by
    rw [Prod.norm_def, norm_one]
    linarith [le_max_left 1 ‖w‖, le_max_right 1 ‖w‖]
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖((1 : ℝ), w)‖ ^ (-γ) ≤ ((1 + ‖w‖) / 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hmax (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
    _ = 2 ^ γ * (1 + ‖w‖) ^ (-γ) := by
        rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two]
        field_simp

/-- Scaling: `|(σ, z)|^{−γ} = σ^{−γ} |(1, z/σ)|^{−γ}`. -/
theorem far_scale {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (z : E) :
    ‖(σ, z)‖ ^ (-γ) = σ ^ (-γ) * ‖((1 : ℝ), σ⁻¹ • z)‖ ^ (-γ) := by
  have : (σ, z) = σ • ((1 : ℝ), σ⁻¹ • z) := by
    ext <;> simp [smul_inv_smul₀ hσ.ne']
  rw [this, norm_smul, Real.norm_of_nonneg hσ.le, Real.mul_rpow hσ.le (norm_nonneg _)]

/-- `x₁ ↦ |(σ, x₀ − x₁)|^{−γ}` is integrable (`σ > 0`, `γ > N`). -/
theorem integrable_far {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : (N : ℝ) < γ) (x₀ : E) :
    Integrable fun x₁ : E => ‖(σ, x₀ - x₁)‖ ^ (-γ) := by
  have : Integrable fun z : E => ‖(σ, z)‖ ^ (-γ) := by
    simp_rw [far_scale hσ]
    exact ((integrable_far_one hγ).comp_smul (inv_ne_zero hσ.ne')).const_mul _
  exact this.comp_sub_left x₀

/-- `∫ |(σ, x₀ − x₁)|^{−γ} dx₁ = c_γ σ^{N−γ}`. -/
theorem integral_far {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (x₀ : E) :
    ∫ x₁ : E, ‖(σ, x₀ - x₁)‖ ^ (-γ) = farConst N γ * σ ^ ((N : ℝ) - γ) := by
  rw [integral_sub_left_eq_self (fun z : E => ‖(σ, z)‖ ^ (-γ)) volume x₀]
  simp_rw [far_scale hσ]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun w : E => ‖((1 : ℝ), w)‖ ^ (-γ)) hσ.le, finrank_euclideanSpace_fin, smul_eq_mul, farConst,
    ← mul_assoc, mul_comm _ (∫ _, _), ← Real.rpow_natCast, ← Real.rpow_add hσ]
  ring_nf

end CaffarelliVasseur2010
