import PDEResearchLib.KineticTheory.Boltzmann.Basic
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.AxialDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.LongitudinalGaussian

/-!
# The discarded region in the first Carleman energy

Equations (2.5) and (2.6) of AMUXY JFA (2012) use the same bound
with different exponents for the power and the Japanese bracket.
The collision increment has length `t` and the transverse integral is
restricted to `‖y‖ ≤ t`.
-/

open MeasureTheory Set Metric PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- The positive integral over the plane region removed by forward angular support.
The Gaussian width is arbitrary. The radial Jacobian is included in the length weight. -/
def discardedPlaneEnergy (α β s ρ : ℝ) (g : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : V))ᗮ in
    {y | ‖y‖ ≤ t}, ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β *
      t ^ (-1 - 2 * s) * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
        (g (v + t • (e : V)) - g v) ^ 2)) ∂sphereMeasure 3

/-- The discarded-plane integral for a cone with radius `L t` at collision length `t`. -/
def discardedPlaneEnergyAtRadius (α β s ρ L : ℝ) (g : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : V))ᗮ in
    {y | ‖y‖ ≤ L * t}, ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β *
      t ^ (-1 - 2 * s) * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
        (g (v + t • (e : V)) - g v) ^ 2)) ∂sphereMeasure 3

/-- At a fixed radius the weighted plane integral of the shifted difference is bounded by the
directional difference integral with Gaussian normal weight. -/
private theorem lintegral_plane_rpow_shift_le_atRadius {α β s ρ k t L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hk : 0 ≤ k) (ht₀ : 0 < t) (v : V) (e : S) (g : V → ℝ) {P : ℝ≥0∞}
    (hplane : (∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal (‖y‖ ^ (α - k) *
      bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) ≤
      P * ENNReal.ofReal (transverseBracketSq v e ^ ((α + β - k) / 2)) *
        ENNReal.ofReal (Real.exp (-(ρ * ⟪v, (e : V)⟫ ^ 2)))) :
    (∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ L₀ * t},
      ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
        Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) * (g (v + t • (e : V)) - g v) ^ 2)) ≤
      (P * ENNReal.ofReal (L₀ ^ k)) * (ENNReal.ofReal (t ^ (k - 1 - 2 * s)) *
        (ENNReal.ofReal (transverseBracketSq v e ^ ((α + β - k) / 2)) *
          ENNReal.ofReal (Real.exp (-(ρ * ⟪v, (e : V)⟫ ^ 2))) *
          ENNReal.ofReal ((g (v + t • (e : V)) - g v) ^ 2))) := by
  let w (t : ℝ) := ENNReal.ofReal (L₀ ^ k * t ^ (k - 1 - 2 * s))
  let L := (ℝ ∙ (e : V))ᗮ
  have he := norm_eq_of_mem_sphere e
  have he₀ : (e : V) ≠ 0 := by intro h; simp [h] at he
  have hd : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  have hdim := (ℝ ∙ (e : V)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he₀, hd] at hdim
  letI : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    change 1 + Module.finrank ℝ L = 3 at hdim
    omega)
  let M (y : L) := ENNReal.ofReal (‖y‖ ^ (α - k) * bracket y ^ β *
    Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
  let U := ENNReal.ofReal ((g (v + t • (e : V)) - g v) ^ 2)
  have hM : Measurable M :=
    (((by fun_prop : Measurable fun y : L => ‖y‖ ^ (α - k)).mul
      (continuous_bracket_rpow β).measurable).mul (by fun_prop)).ennreal_ofReal
  have hS : MeasurableSet {y : L | ‖y‖ ≤ L₀ * t} :=
    measurableSet_le measurable_norm measurable_const
  have hpt (y : L) (hy : ‖y‖ ≤ L₀ * t) (hy₀ : y ≠ 0) :
      ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
        Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) * (g (v + t • (e : V)) - g v) ^ 2) ≤
        M y * (w t * U) := by
    have hpos := norm_pos_iff.mpr hy₀
    have hpow : ‖y‖ ^ α * t ^ (-1 - 2 * s) ≤ ‖y‖ ^ (α - k) * (L₀ ^ k * t ^ (k - 1 - 2 * s)) := by
      calc
        _ = ‖y‖ ^ (α - k) * (‖y‖ ^ k * t ^ (-1 - 2 * s)) := by
          rw [← mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
        _ ≤ ‖y‖ ^ (α - k) * ((L₀ * t) ^ k * t ^ (-1 - 2 * s)) := by
          gcongr
        _ = _ := by
          rw [Real.mul_rpow hL₀ ht₀.le, mul_assoc (L₀ ^ k), ← Real.rpow_add ht₀,
            show k + (-1 - 2 * s) = k - 1 - 2 * s by ring]
    dsimp only [M, w, U]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hL₀ _) (Real.rpow_nonneg ht₀.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _)
        (bracket_rpow_nonneg _ _)) (Real.exp_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (‖y‖ ^ α * t ^ (-1 - 2 * s)) *
          (bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
            (g (v + t • (e : V)) - g v) ^ 2) := by ring
      _ ≤ (‖y‖ ^ (α - k) * (L₀ ^ k * t ^ (k - 1 - 2 * s))) *
          (bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
            (g (v + t • (e : V)) - g v) ^ 2) := by
        exact mul_le_mul_of_nonneg_right hpow
          (mul_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (Real.exp_nonneg _)) (sq_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ y : L in {y | ‖y‖ ≤ L₀ * t}, M y * (w t * U) := by
      apply setLIntegral_mono_ae' hS
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : L))] with y hy hyt
      exact hpt y hyt hy
    _ ≤ ∫⁻ y : L, M y * (w t * U) := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [lintegral_mul_const _ hM]
      exact (mul_le_mul_left hplane (w t * U)).trans_eq (by
        dsimp only [w, U]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hL₀ _)]
        ac_rfl)

/-- The weighted plane integral of the shifted difference is controlled by the corresponding
directional Gaussian integral. -/
private theorem lintegral_plane_rpow_shift_le {α β s ρ k t : ℝ}
    (hk : 0 ≤ k) (ht₀ : 0 < t) (v : V) (e : S) (g : V → ℝ) {P : ℝ≥0∞}
    (hplane : (∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal (‖y‖ ^ (α - k) *
      bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))) ≤
      P * ENNReal.ofReal (transverseBracketSq v e ^ ((α + β - k) / 2)) *
        ENNReal.ofReal (Real.exp (-(ρ * ⟪v, (e : V)⟫ ^ 2)))) :
    (∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ t},
      ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
        Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) * (g (v + t • (e : V)) - g v) ^ 2)) ≤
      P * (ENNReal.ofReal (t ^ (k - 1 - 2 * s)) *
        (ENNReal.ofReal (transverseBracketSq v e ^ ((α + β - k) / 2)) *
          ENNReal.ofReal (Real.exp (-(ρ * ⟪v, (e : V)⟫ ^ 2))) *
          ENNReal.ofReal ((g (v + t • (e : V)) - g v) ^ 2))) := by
  simpa only [one_mul, Real.one_rpow, ENNReal.ofReal_one, mul_one] using
    lintegral_plane_rpow_shift_le_atRadius (L₀ := 1) zero_le_one hk ht₀ v e g hplane

set_option maxHeartbeats 500000 in
/-- The part discarded from the plane integral at a fixed radius is bounded by a weighted velocity
square integral of exponent $α+β-k-1$. -/
private theorem lintegral_discardedPlane_le_on_atRadius
    {α β s ρ k q L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hk : 0 ≤ k) (hα : -2 < α - k) (hp : -2 < α + β - k)
    (hq : 1 < q) (hρ : 0 < ρ) {I : Set ℝ} (hI : MeasurableSet I)
    (hIpos : I ⊆ Ioi 0) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hT : ∀ a : ℝ, (∫⁻ t in I, ENNReal.ofReal (t ^ (k - 1 - 2 * s) *
      (Real.exp (-(ρ * (a - t) ^ 2)) + Real.exp (-(ρ * a ^ 2))))) ≤
        A * ENNReal.ofReal (bracket a ^ (-q))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      ∃ J : V × S → ℝ≥0∞, Measurable J ∧
      (∀ (v : V) (e : S),
        (∫⁻ t in I, ∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ L₀ * t},
          ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
            Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
              (g (v + t • (e : V)) - g v) ^ 2)) ≤ J (v, e)) ∧
      (∫⁻ v : V, ∫⁻ e : S, J (v, e) ∂sphereMeasure 3) ≤
        C * (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - k - 1) * g v ^ 2)) := by
  let w (t : ℝ) := ENNReal.ofReal (t ^ (k - 1 - 2 * s))
  let ν := ((volume : Measure ℝ).restrict I).withDensity w
  have hw : Measurable w := by unfold w; fun_prop
  have hν (a : ℝ) : (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(ρ * (a - t) ^ 2))) +
      ENNReal.ofReal (Real.exp (-(ρ * a ^ 2))) ∂ν) ≤
        A * ENNReal.ofReal (bracket a ^ (-q)) := by
    let f (t : ℝ) := ENNReal.ofReal (Real.exp (-(ρ * (a - t) ^ 2))) +
      ENNReal.ofReal (Real.exp (-(ρ * a ^ 2)))
    have hf : Measurable f := by unfold f; fun_prop
    change (∫⁻ t : ℝ, f t ∂ν) ≤ _
    rw [show (∫⁻ t : ℝ, f t ∂ν) = ∫⁻ t in I, w t * f t from
      lintegral_withDensity_eq_lintegral_mul _ hw hf]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hI (fun t ht => ?_))) (hT a)
    have ht₀ : 0 < t := hIpos ht
    simp only [w, f, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _)]
  have hd : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  obtain ⟨P₀, hP₀, hplane⟩ := exists_lintegral_orthogonalPlane_gaussian_le hd (α - k) β hα hρ
  let P := P₀ * ENNReal.ofReal (L₀ ^ k)
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top hP₀ ENNReal.ofReal_ne_top
  obtain ⟨D, hD, hdiff⟩ := lintegral_axial_gaussian_difference_le hd hp hq ν hν
  refine ⟨P * (D * A), ENNReal.mul_ne_top hP (ENNReal.mul_ne_top hD hA), fun g hg => ?_⟩
  have hp' : α - k + β = α + β - k := by ring
  simp only [hp'] at hplane
  let p := α + β - k
  let F (v : V) (e : S) (t : ℝ) :=
    ENNReal.ofReal (transverseBracketSq v e ^ (p / 2)) *
      ENNReal.ofReal (Real.exp (-(ρ * ⟪v, (e : V)⟫ ^ 2))) *
      ENNReal.ofReal ((g (v + t • (e : V)) - g v) ^ 2)
  have hF : Measurable fun x : (V × S) × ℝ => F x.1.1 x.1.2 x.2 := by
    unfold F transverseBracketSq
    fun_prop
  have hdom (v : V) (e : S) (t : ℝ) (ht : t ∈ I) :
      (∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ L₀ * t},
        ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
          Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) * (g (v + t • (e : V)) - g v) ^ 2)) ≤
        P * (w t * F v e t) := by
    exact lintegral_plane_rpow_shift_le_atRadius (α := α) (β := β) (s := s)
      (ρ := ρ) (P := P₀) hL₀ hk (hIpos ht) v e g (hplane v e (norm_eq_of_mem_sphere e))
  have hslice (v : V) (e : S) : Measurable (F v e) := by
    unfold F
    have hsub : Measurable fun t : ℝ => (g (v + t • (e : V)) - g v) ^ 2 :=
      ((hg.comp (by fun_prop : Measurable fun t : ℝ => v + t • (e : V))).sub
        measurable_const).pow_const 2
    exact measurable_const.mul hsub.ennreal_ofReal
  have hint (f : ℝ → ℝ≥0∞) (hf : Measurable f) : (∫⁻ t in I, P * (w t * f t)) =
      P * ∫⁻ t : ℝ, f t ∂ν := by
    have hm : Measurable fun t => w t * f t := hw.mul hf
    let μ : Measure ℝ := (volume : Measure ℝ).restrict I
    have hdens := lintegral_withDensity_eq_lintegral_mul μ
      (f := w) hw (g := f) hf
    have hmul := lintegral_const_mul (μ := μ) P hm
    exact hmul.trans (congrArg (P * ·) hdens.symm)
  have ht₁ : Measurable fun ve : V × S => ∫⁻ t : ℝ, F ve.1 ve.2 t ∂ν :=
    hF.lintegral_prod_right'
  refine ⟨fun ve => P * ∫⁻ t : ℝ, F ve.1 ve.2 t ∂ν, measurable_const.mul ht₁, ?_, ?_⟩
  · intro v e
    exact (setLIntegral_mono' hI (hdom v e)).trans_eq (hint (F v e) (hslice v e))
  · let T (ve : V × S) := ∫⁻ t : ℝ, F ve.1 ve.2 t ∂ν
    let μ := (volume : Measure V).prod (sphereMeasure 3)
    have hPT : Measurable fun ve : V × S => P * T ve := measurable_const.mul ht₁
    change (∫⁻ v : V, ∫⁻ e : S, P * T (v, e) ∂sphereMeasure 3) ≤ _
    rw [← lintegral_prod _ hPT.aemeasurable, lintegral_const_mul (μ := μ) P ht₁,
      lintegral_prod _ ht₁.aemeasurable]
    exact (mul_le_mul_right (hdiff g hg) P).trans_eq (mul_assoc P (D * A) _).symm

set_option maxHeartbeats 500000 in
/-- Integrating the discarded plane contribution gives a bound by the weighted velocity square
integral of exponent $α+β-k-1$. -/
private theorem lintegral_discardedPlane_le_on
    {α β s ρ k q : ℝ} (hk : 0 ≤ k) (hα : -2 < α - k) (hp : -2 < α + β - k)
    (hq : 1 < q) (hρ : 0 < ρ) {I : Set ℝ} (hI : MeasurableSet I)
    (hIpos : I ⊆ Ioi 0) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hT : ∀ a : ℝ, (∫⁻ t in I, ENNReal.ofReal (t ^ (k - 1 - 2 * s) *
      (Real.exp (-(ρ * (a - t) ^ 2)) + Real.exp (-(ρ * a ^ 2))))) ≤
        A * ENNReal.ofReal (bracket a ^ (-q))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      ∃ J : V × S → ℝ≥0∞, Measurable J ∧
      (∀ (v : V) (e : S),
        (∫⁻ t in I, ∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ t},
          ENNReal.ofReal (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
            Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
              (g (v + t • (e : V)) - g v) ^ 2)) ≤ J (v, e)) ∧
      (∫⁻ v : V, ∫⁻ e : S, J (v, e) ∂sphereMeasure 3) ≤
        C * (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - k - 1) * g v ^ 2)) := by
  simpa only [one_mul] using lintegral_discardedPlane_le_on_atRadius
    (L₀ := 1) zero_le_one hk hα hp hq hρ hI hIpos hA hT

/-- A common bound for AMUXY JFA (2012), equations (2.5) and (2.6).
The original kinetic power uses `(α, β) = (1 + 2s + γ, 0)`.
The regularized power uses `(α, β) = (1 + 2s, γ)`.
The radius multiplier allows angular localization to a neighborhood of zero. -/
theorem discardedPlaneEnergyAtRadius_envelope {α β s ρ L₀ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hL₀ : 0 ≤ L₀) (hα : 2 * s - 2 < α) (hβ : 2 * s - 2 < α + β) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      ∃ J : V × S → ℝ≥0∞, Measurable J ∧
        (∀ (v : V) (e : S), (∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ L₀ * t}, ENNReal.ofReal
            (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
              Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) *
                (g (v + t • (e : V)) - g v) ^ 2)) ≤ J (v, e)) ∧
        (∫⁻ v : V, ∫⁻ e : S, J (v, e) ∂sphereMeasure 3) ≤
          C * (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - 1) * g v ^ 2)) := by
  let δ := min (2 * s) (min (α - 2 * s + 2) (α + β - 2 * s + 2)) / 2
  have hδ : 0 < δ := half_pos (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  have hδ₁ : δ < 2 * s := by
    have h := min_le_left (2 * s) (min (α - 2 * s + 2) (α + β - 2 * s + 2))
    dsimp only [δ] at *
    linarith
  have hδ₂ : δ < α - 2 * s + 2 := by
    have h := (min_le_right (2 * s) _).trans
      (min_le_left (α - 2 * s + 2) (α + β - 2 * s + 2))
    dsimp only [δ] at *
    linarith
  have hδ₃ : δ < α + β - 2 * s + 2 := by
    have h := (min_le_right (2 * s) _).trans
      (min_le_right (α - 2 * s + 2) (α + β - 2 * s + 2))
    dsimp only [δ] at *
    linarith
  obtain ⟨A, hA, hT⟩ := exists_lintegral_Ioo_rpow_mul_exp_sub_sq_le hδ hρ 2
  obtain ⟨B, hB, hW⟩ := exists_lintegral_Ioi_rpow_mul_exp_sub_sq_le
    (q := 1 + 2 * s - δ) (by linarith) hρ
  obtain ⟨C, hC, hc₀⟩ := lintegral_discardedPlane_le_on_atRadius (α := α) (β := β) (s := s)
    (k := 2 * s + δ) (q := 2) hL₀ (by positivity) (by linarith)
    (by linarith) (by norm_num) hρ measurableSet_Ioo Ioo_subset_Ioi_self hA
    (by simpa only [show 2 * s + δ - 1 - 2 * s = δ - 1 by ring] using hT)
  obtain ⟨D, hD, hd₀⟩ := lintegral_discardedPlane_le_on_atRadius (α := α) (β := β) (s := s)
    (k := δ) (q := 1 + 2 * s - δ) hL₀ hδ.le (by linarith)
    (by linarith) (by linarith) hρ measurableSet_Ioi
    (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num)) hB
    (by simpa only [show δ - 1 - 2 * s = -(1 + 2 * s - δ) by ring] using hW)
  refine ⟨C + D, ENNReal.add_ne_top.mpr ⟨hC, hD⟩, fun g hg => ?_⟩
  obtain ⟨J, hJ, hJpt, hc⟩ := hc₀ g hg
  obtain ⟨H, hH, hHpt, hd⟩ := hd₀ g hg
  let F (v : V) (e : S) (t : ℝ) :=
    ∫⁻ y : (ℝ ∙ (e : V))ᗮ in {y | ‖y‖ ≤ L₀ * t}, ENNReal.ofReal
      (‖y‖ ^ α * bracket y ^ β * t ^ (-1 - 2 * s) *
        Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)) * (g (v + t • (e : V)) - g v) ^ 2)
  have hsplit (v : V) (e : S) : (∫⁻ t in Ioi (0 : ℝ), F v e t) =
      (∫⁻ t in Ioo (0 : ℝ) 1, F v e t) + ∫⁻ t in Ioi (1 : ℝ), F v e t := by
    have hs : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ioi 1 ∪ {1} := by
      ext t
      simp only [mem_Ioi, mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ht
        rcases lt_trichotomy t 1 with h | h | h
        · exact Or.inl (Or.inl ⟨ht, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | rfl)
        · exact h.1
        · exact zero_lt_one.trans h
        · exact zero_lt_one
    have h₁ : Disjoint (Ioo (0 : ℝ) 1) (Ioi 1) := by
      rw [Set.disjoint_left]
      exact fun _ h h' => lt_asymm h.2 h'
    have h₂ : Disjoint (Ioo (0 : ℝ) 1 ∪ Ioi 1) {1} := by
      rw [Set.disjoint_left]
      intro t ht ht'
      rcases mem_singleton_iff.mp ht' with rfl
      simp at ht
    rw [hs, lintegral_union (measurableSet_singleton _) h₂,
      lintegral_union measurableSet_Ioi h₁]
    simp only [lintegral_singleton, measure_singleton, mul_zero, add_zero]
  have hw (k : ℝ) (hk : 0 ≤ k) :
      (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - k - 1) * g v ^ 2)) ≤
        ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - 1) * g v ^ 2) := by
    apply lintegral_mono
    intro v
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith)) (sq_nonneg _))
  refine ⟨fun ve => J ve + H ve, hJ.add hH, ?_, ?_⟩
  · intro v e
    exact (le_of_eq (hsplit v e)).trans (add_le_add (hJpt v e) (hHpt v e))
  · have hm : Measurable fun ve : V × S => J ve + H ve := hJ.add hH
    rw [← lintegral_prod _ hm.aemeasurable, lintegral_add_left hJ,
      lintegral_prod _ hJ.aemeasurable, lintegral_prod _ hH.aemeasurable, add_mul]
    exact add_le_add (hc.trans (mul_le_mul_right (hw _ (by positivity)) C))
      (hd.trans (mul_le_mul_right (hw _ hδ.le) D))

/-- A common bound for AMUXY JFA (2012), equations (2.5) and (2.6).
The original kinetic power uses `(α, β) = (1 + 2s + γ, 0)`.
The regularized power uses `(α, β) = (1 + 2s, γ)`.
The radius multiplier allows angular localization to a neighborhood of zero. -/
theorem discardedPlaneEnergyAtRadius_le {α β s ρ L₀ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hL₀ : 0 ≤ L₀) (hα : 2 * s - 2 < α) (hβ : 2 * s - 2 < α + β) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      discardedPlaneEnergyAtRadius α β s ρ L₀ g ≤
        C * (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - 1) * g v ^ 2)) := by
  obtain ⟨C, hC, h⟩ := discardedPlaneEnergyAtRadius_envelope hs hρ hL₀ hα hβ
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨J, _, hJ, hb⟩ := h g hg
  exact (lintegral_mono fun v => lintegral_mono (hJ v)).trans hb

/-- A common bound for AMUXY JFA (2012), equations (2.5) and (2.6).
The original kinetic power uses `(α, β) = (1 + 2s + γ, 0)`.
The regularized power uses `(α, β) = (1 + 2s, γ)`.
Only measurability of the input is needed for the extended integral inequality. -/
theorem discardedPlaneEnergy_le {α β s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hα : 2 * s - 2 < α) (hβ : 2 * s - 2 < α + β) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      discardedPlaneEnergy α β s ρ g ≤
        C * (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (α + β - 1) * g v ^ 2)) := by
  simpa only [discardedPlaneEnergy, discardedPlaneEnergyAtRadius, one_mul] using
    discardedPlaneEnergyAtRadius_le (L₀ := 1) hs hρ zero_le_one hα hβ

/-- The two discarded-region estimates for the original and regularized
kinetic powers, with one constant independent of the input. -/
theorem discardedPlaneEnergy_power_and_regularized_le {s γ ρ : ℝ}
    (hs : 0 < s) (hγ : -3 < γ) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      let W := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
      discardedPlaneEnergy (1 + 2 * s + γ) 0 s ρ g ≤ C * W ∧
      discardedPlaneEnergy (1 + 2 * s) γ s ρ g ≤ C * W := by
  obtain ⟨A, hA, h₁⟩ := discardedPlaneEnergy_le (α := 1 + 2 * s + γ) (β := 0)
    hs hρ (by linarith) (by linarith)
  obtain ⟨B, hB, h₂⟩ := discardedPlaneEnergy_le (α := 1 + 2 * s) (β := γ)
    hs hρ (by linarith) (by linarith)
  have h₀ : 1 + 2 * s + γ + 0 - 1 = γ + 2 * s := by ring
  have h₀' : 1 + 2 * s + γ - 1 = γ + 2 * s := by ring
  simp only [h₀] at h₁
  simp only [h₀'] at h₂
  exact ⟨max A B, (max_lt hA.lt_top hB.lt_top).ne, fun g hg =>
    ⟨(h₁ g hg).trans (mul_le_mul_left (le_max_left _ _) _),
      (h₂ g hg).trans (mul_le_mul_left (le_max_right _ _) _)⟩⟩

end KineticTheory.Boltzmann
