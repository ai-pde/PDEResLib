import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Prop5Truncation
import PDEResearchLib.Toolkit.FunctionSpaces.BMO.JohnNirenberg

/-!
# Proposition 5, steps (a) and (c): the drift term at a fixed time

* `lintegral_cube_rpow_le` — **John–Nirenberg** on `B₂`: `‖v‖_{L^{2N}(B₂)} ≤ K (‖v‖_{BMO(B₂)} + |v_{B₂}|)`.
* `two_mul_le_add_sq` — Young's inequality `2xy ≤ x²/c + c y²` in `ℝ≥0∞`.
* `lintegral_drift_le` — the drift term at a fixed time: with `f = (θ − k)₊`,

    `2 ∫ |η ∇ₓη · v| f² ≤ ∫_{z>0} |∇(η(θ* − k)₊)|² + ∫_{z>0} |∇η|²(θ* − k)₊² + C ‖v‖²_{L^{2N}(B₂)} ∫ |∇η|² f²`

  (Hölder with `(N−1)/2N + 1/2 + 1/2N = 1`, the trace inequality for truncations, Young).
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal

open PDEResLib.Laplace (poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### John–Nirenberg on `B₂` -/

/-- **John–Nirenberg** on `B₂`: `(∫_{B₂} |f|^{2N})^{1/2N} ≤ K (‖f‖_{BMO(B₂)} + |f_{B₂}|)`. -/
theorem lintegral_cube_rpow_le (hN : 1 ≤ N) : ∃ K : ℝ, 0 < K ∧ ∀ f : E → E,
    BMO.MemBMOOn (BMO.cube 0 2) f →
      (∫⁻ x in BMO.cube 0 2, ‖f x‖ₑ ^ (2 * N : ℝ)) ^ (1 / (2 * N : ℝ)) ≤
        ENNReal.ofReal K * (BMO.seminormOn (BMO.cube 0 2) f + ‖⨍ x in BMO.cube 0 2, f x‖ₑ) := by
  set p : ℝ := 2 * N
  have hp1 : 1 ≤ p := by simp only [p]; norm_cast; omega
  have hp : 0 < p := by linarith
  obtain ⟨C, hC, hJN⟩ := BMO.laverage_rpow_le (F := E) N hp
  set Q := BMO.cube (0 : E) 2
  have hQ0 : volume Q ≠ 0 := (BMO.volume_cube_pos 0 two_pos).ne'
  have hQt : volume Q ≠ ⊤ := BMO.volume_cube_ne_top 0 2
  set μQ := volume Q ^ (1 / p)
  have hμ0 : μQ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQt).ne'
  have hμt : μQ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hQt
  refine ⟨μQ.toReal * (C + 1), mul_pos (ENNReal.toReal_pos hμ0 hμt) (by linarith),
    fun f hf => ?_⟩
  set m := ⨍ x in Q, f x
  have hfm : AEMeasurable (fun x => ‖f x - m‖ₑ) (volume.restrict Q) :=
    ((hf.integrableOn 0 2 two_pos subset_rfl).aestronglyMeasurable.sub
      aestronglyMeasurable_const).enorm
  have hsplit : ∀ g : E → ℝ≥0∞, ∫⁻ x in Q, g x = volume Q * ⨍⁻ x in Q, g x ∂volume := fun g => by
    rw [setLAverage_eq, ENNReal.mul_div_cancel hQ0 hQt]
  set g₁ : E → ℝ≥0∞ := fun x => ‖f x - m‖ₑ
  set g₂ : E → ℝ≥0∞ := fun _ => ‖m‖ₑ
  have hC1 : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  have hC2 : 1 ≤ ENNReal.ofReal (C + 1) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  calc (∫⁻ x in Q, ‖f x‖ₑ ^ p) ^ (1 / p)
      ≤ (∫⁻ x in Q, (g₁ + g₂) x ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp.le)
          (by positivity)
        simpa using enorm_add_le (f x - m) m
    _ ≤ (∫⁻ x in Q, ‖f x - m‖ₑ ^ p) ^ (1 / p) + (∫⁻ _ in Q, ‖m‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le hfm aemeasurable_const hp1
    _ = μQ * (⨍⁻ x in Q, ‖f x - m‖ₑ ^ p ∂volume) ^ (1 / p) + μQ * ‖m‖ₑ := by
        rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), setLIntegral_const,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one, mul_comm (‖m‖ₑ)]
    _ ≤ μQ * (ENNReal.ofReal C * BMO.seminormOn Q f) + μQ * ‖m‖ₑ := by
        gcongr; exact hJN f 0 2 two_pos hf
    _ = μQ * ENNReal.ofReal C * BMO.seminormOn Q f + μQ * 1 * ‖m‖ₑ := by ring
    _ ≤ μQ * ENNReal.ofReal (C + 1) * BMO.seminormOn Q f + μQ * ENNReal.ofReal (C + 1) * ‖m‖ₑ := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hμt]; ring

/-! ### Young's inequality -/

/-- **Young**: `2xy ≤ c⁻¹ x² + c y²` in `ℝ≥0∞`, `c > 0`. -/
theorem two_mul_le_add_sq {c : ℝ} (hc : 0 < c) (x y : ℝ≥0∞) :
    2 * x * y ≤ ENNReal.ofReal c⁻¹ * x ^ 2 + ENNReal.ofReal c * y ^ 2 := by
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hc'' : ENNReal.ofReal c⁻¹ ≠ 0 := by simpa using hc
  rcases eq_or_ne x ⊤ with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simp [ENNReal.mul_top hc'']
  rcases eq_or_ne y ⊤ with rfl | hy
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · simp [ENNReal.mul_top hc']
  lift x to NNReal using hx
  lift y to NNReal using hy
  have key : 2 * (x : ℝ) * y ≤ c⁻¹ * (x : ℝ) ^ 2 + c * (y : ℝ) ^ 2 := by
    have h : c⁻¹ * (x : ℝ) ^ 2 + c * (y : ℝ) ^ 2 - 2 * x * y = c⁻¹ * ((x : ℝ) - c * y) ^ 2 := by
      field_simp; ring
    nlinarith [mul_nonneg (inv_nonneg.2 hc.le) (sq_nonneg ((x : ℝ) - c * y))]
  have := ENNReal.ofReal_le_ofReal key
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity)] at this
  simpa using this

/-! ### Measurability -/

/-! ### The drift term at a fixed time -/

/-- `‖(u, 0)‖ = ‖u‖`. -/
theorem norm_pt_zero (u : E) : ‖pt u 0‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [pt, Real.sqrt_sq (norm_nonneg u)]

/-- Pointwise bound of the drift integrand: `|η ∇η·w f²| ≤ |η f| · |∇η| f · 1_{B₂} |w|`. -/
theorem enorm_drift_le {η : P → ℝ} (hη : tsupport η ⊆ box 2) (w : E → E) (x : E) {f : ℝ}
    (hf : 0 ≤ f) :
    ‖η (pt x 0) * fderiv ℝ η (pt x 0) (pt (w x) 0) * f ^ 2‖ₑ ≤
      ‖η (pt x 0) * f‖ₑ * (‖‖fderiv ℝ η (pt x 0)‖ * f‖ₑ *
        (BMO.cube 0 2).indicator (fun y => ‖w y‖ₑ) x) := by
  by_cases hx : x ∈ BMO.cube 0 2
  · rw [indicator_of_mem hx, ← ofReal_norm (w x)]
    simp only [Real.enorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hL := (fderiv ℝ η (pt x 0)).le_opNorm (pt (w x) 0)
    rw [norm_pt_zero] at hL
    have hL' : |fderiv ℝ η (pt x 0) (pt (w x) 0)| ≤ ‖fderiv ℝ η (pt x 0)‖ * ‖w x‖ := hL
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg f), abs_of_nonneg hf,
      abs_of_nonneg (norm_nonneg _)]
    calc |η (pt x 0)| * |fderiv ℝ η (pt x 0) (pt (w x) 0)| * f ^ 2
        ≤ |η (pt x 0)| * (‖fderiv ℝ η (pt x 0)‖ * ‖w x‖) * f ^ 2 := by gcongr
      _ = _ := by ring
  · have : η (pt x 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hη h).1
    simp [this]

/-- **The drift term at a fixed time** (Hölder + trace + John–Nirenberg + Young). For
`θ₀ ∈ L²`, a box cutoff `η` and `w ∈ BMO(B₂)` with `‖w‖_{BMO(B₂)} + |w_{B₂}| ≤ A`:
`2 ∫ |η ∇η·w (θ₀ − k)₊²| ≤ ∫_{z>0} |∇(η(θ₀* − k)₊)|² + ∫_{z>0} |∇η|²(θ₀* − k)₊²
  + C_T (K A)² ∫ |∇η(·,0)|² (θ₀ − k)₊²`. -/
theorem lintegral_drift_le (hN : 2 ≤ N) : ∃ CT K : ℝ, 0 < CT ∧ 0 < K ∧
    ∀ (θ₀ : E → ℝ) (w : E → E) (η : P → ℝ) (k : ℝ) (A : ℝ≥0∞), Measurable θ₀ →
      MemLp θ₀ 2 volume → Measurable w → IsBoxCutoff 2 η → BMO.MemBMOOn (BMO.cube 0 2) w →
      BMO.seminormOn (BMO.cube 0 2) w + ‖⨍ x in BMO.cube 0 2, w x‖ₑ ≤ A →
      2 * ∫⁻ x, ‖η (pt x 0) * fderiv ℝ η (pt x 0) (pt (w x) 0) * max (θ₀ x - k) 0 ^ 2‖ₑ ≤
        ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
          ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p)) +
        ENNReal.ofReal CT * (ENNReal.ofReal K * A) ^ 2 *
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ₀ x - k) 0 ^ 2) := by
  obtain ⟨CT, hCT, hT⟩ := eLpNorm_trunc_sq_le hN
  obtain ⟨K, hK, hJN⟩ := lintegral_cube_rpow_le (N := N) (by omega)
  refine ⟨CT, K, hCT, hK, fun θ₀ w η k A hθm hθ hwm hη hbmo hA => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set q : ℝ := 2 * N / (N - 1)
  set q' : ℝ := 2 * N / (N + 1)
  set r : ℝ := 2 * N
  have hq1 : 1 < q := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hq'0 : 0 < q' := by positivity
  have hq'2 : q' < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h1 : 1 / (1 : ℝ) = 1 / q + 1 / q' := by
    simp only [q, q', one_div_div]; field_simp; ring
  have h2 : 1 / q' = 1 / (2 : ℝ) + 1 / r := by
    simp only [q', r, one_div_div]; field_simp
  have hpt : Measurable fun x : E => pt x 0 := by unfold pt; fun_prop
  set f : E → ℝ := fun x => max (θ₀ x - k) 0
  set a : E → ℝ≥0∞ := fun x => ‖η (pt x 0) * f x‖ₑ
  set b : E → ℝ≥0∞ := fun x => ‖‖fderiv ℝ η (pt x 0)‖ * f x‖ₑ
  set c : E → ℝ≥0∞ := (BMO.cube 0 2).indicator fun y => ‖w y‖ₑ
  have hf : Measurable f := (hθm.sub_const k).max measurable_const
  have ha : AEMeasurable a volume :=
    ((hη.1.continuous.measurable.comp hpt).mul hf).enorm.aemeasurable
  have hb : AEMeasurable b volume :=
    (((measurable_fderiv ℝ η).comp hpt).norm.mul hf).enorm.aemeasurable
  have hc : AEMeasurable c volume :=
    (hwm.enorm.indicator (BMO.measurableSet_cube 0 2)).aemeasurable
  -- Hölder twice
  have hH1 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr one_pos hq1 h1 volume ha (hb.mul hc)
  have hH2 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hq'0 hq'2 h2 volume hb hc
  simp only [ENNReal.rpow_one, div_one, Pi.mul_apply] at hH1
  -- identify the three factors
  have hX : (∫⁻ x, a x ^ q) ^ (1 / q) = eLpNorm (fun x => η (pt x 0) * f x) (traceExp N) volume := by
    have hq0 : traceExp N ≠ 0 := by simp [traceExp]; positivity
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top, traceExp,
      ENNReal.toReal_ofReal (by positivity)]
  have hJ : (∫⁻ x, c x ^ r) ^ (1 / r) ≤ ENNReal.ofReal K * A := by
    have : ∫⁻ x, c x ^ r = ∫⁻ x in BMO.cube 0 2, ‖w x‖ₑ ^ r := by
      rw [← lintegral_indicator (BMO.measurableSet_cube 0 2)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ BMO.cube 0 2
      · simp [c, hx]
      · simp [c, hx, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < r)]
    rw [this]
    exact (hJN w hbmo).trans (by gcongr)
  have hβ : ((∫⁻ x, b x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ₀ x - k) 0 ^ 2) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    refine lintegral_congr fun x => ?_
    simp only [b, f, enorm_mul, enorm_norm, mul_pow]
    rw [Real.enorm_of_nonneg (le_max_right _ _)]
    simp
  have hXsq := hT θ₀ hθ η (hη.1.of_le (by norm_num)) hη.2.1 k
  set X := eLpNorm (fun x => η (pt x 0) * f x) (traceExp N) volume
  set β := (∫⁻ x, b x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  set S := (∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
    ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p)
  set M := ENNReal.ofReal K * A
  calc 2 * ∫⁻ x, ‖η (pt x 0) * fderiv ℝ η (pt x 0) (pt (w x) 0) * max (θ₀ x - k) 0 ^ 2‖ₑ
      ≤ 2 * ∫⁻ x, a x * (b x * c x) := by
        gcongr with x
        exact enorm_drift_le hη.2.2 w x (le_max_right _ _)
    _ ≤ 2 * X * (β * M) := by
        rw [mul_assoc]
        gcongr
        rw [← hX]
        refine hH1.trans ?_
        gcongr
        exact hH2.trans (by gcongr)
    _ ≤ ENNReal.ofReal CT⁻¹ * X ^ 2 + ENNReal.ofReal CT * (β * M) ^ 2 := two_mul_le_add_sq hCT _ _
    _ ≤ ENNReal.ofReal CT⁻¹ * (ENNReal.ofReal CT * S) + ENNReal.ofReal CT * (M ^ 2 * β ^ 2) := by
        rw [mul_pow, mul_comm (β ^ 2)]
        gcongr
    _ = S + ENNReal.ofReal CT * M ^ 2 * ∫⁻ x,
          ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ₀ x - k) 0 ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hCT.ne',
          ENNReal.ofReal_one, one_mul, ← hβ, mul_assoc]

end CaffarelliVasseur2010
