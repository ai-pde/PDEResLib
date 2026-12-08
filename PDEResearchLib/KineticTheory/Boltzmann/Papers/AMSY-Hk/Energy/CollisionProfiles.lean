import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # Spatial integrability of the diagonal velocity errors -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- Assume the uncurried form of `f` is measurable, `p ≠ 0`, and `p ≠ ⊤`. Then the map `fun x =>
n[w,p,f x]` is measurable. -/
private theorem measurable_velocityNorm {X : Type*} [MeasurableSpace X]
    {f : X → V → ℝ} (hf : Measurable (Function.uncurry f))
    (w : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    Measurable (fun x => n[w,p,f x]) := by
  let F (z : X × V) := bracket z.2 ^ w * f z.1 z.2
  have hF : Measurable F := ((continuous_bracket_rpow w).measurable.comp measurable_snd).mul hf
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  exact ENNReal.measurable_toReal.comp
    (ENNReal.continuous_rpow_const.measurable.comp (hF.enorm.pow_const _).lintegral_prod_right')

/-- Assume `f` belongs to $L^2$ with respect to `ν`, `g` belongs to $L^2$ with respect to `ν`, `∀
x, 0 ≤ f x`, and `∀ x, 0 ≤ g x`. Then `(∫ x, f x * g x ∂ν)` is bounded above by `(eLpNorm f 2
ν).toReal * (eLpNorm g 2 ν).toReal`. -/
private theorem integral_mul_two_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂ν) ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) ν)
    (by simpa using hg : MemLp g (ENNReal.ofReal 2) ν)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hg]
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The zeroth-order adjoint profile uses a bounded low moment of the
test and a square-integrable high moment of the frozen background. -/
theorem integral_adjoint_profile_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {m g f : X → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable m ν) (hg : MemLp g 2 ν) (hf : MemLp f 2 ν)
    (hm₀ : ∀ᵐ x ∂ν, 0 ≤ m x) (hmM : ∀ᵐ x ∂ν, m x ≤ M)
    (hg₀ : ∀ x, 0 ≤ g x) (hf₀ : ∀ x, 0 ≤ f x) :
    Integrable (fun x => m x * g x * f x) ν ∧
      (∫ x, m x * g x * f x ∂ν) ≤
        M * (eLpNorm g 2 ν).toReal * (eLpNorm f 2 ν).toReal := by
  have hp : Integrable (fun x => g x * f x) ν := hg.integrable_mul hf
  have hdom : ∀ᵐ x ∂ν, m x * g x * f x ≤ M * (g x * f x) := by
    filter_upwards [hmM] with x hx
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (hg₀ x) (hf₀ x))
  have hi := (hp.const_mul M).mono'
    ((hm.mul hg.aestronglyMeasurable).mul hf.aestronglyMeasurable) (by
      filter_upwards [hdom, hm₀] with x hx hx₀
      change ‖m x * g x * f x‖ ≤ M * (g x * f x)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx₀ (hg₀ x)) (hf₀ x))]
      exact hx)
  have h := integral_mono_ae hi (hp.const_mul M) hdom
  by_cases hM : 0 ≤ M
  · refine ⟨hi, h.trans ?_⟩
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_mul_two_le hg hf hg₀ hf₀) hM
  · have hfalse : ∀ᵐ _ : X ∂ν, False := by
      filter_upwards [hm₀, hmM] with x h₁ h₂
      exact hM (h₁.trans h₂)
    have hν : ν = 0 := by simpa using hfalse
    subst ν
    simp

/-- Both diagonal errors for the undifferentiated frozen equation.
Only the low velocity moments of the test are bounded pointwise in space. -/
theorem integral_adjoint_diagonal_errors_of_profiles_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {γ k M : ℝ} (f : X → V → ℝ) (hf : Measurable (Function.uncurry f))
    (G₀ G₁ : X → ℝ) (hG₀' : ∀ x, 0 ≤ G₀ x) (hG₁' : ∀ x, 0 ≤ G₁ x) :
    let U (x : X) := n[k,2,f x]
    let W (x : X) := n[k + γ / 2,2,f x]
    let P (x : X) := n[γ,1,f x] * G₁ x * W x
    let R (x : X) := U x ^ 2 + n[1 + γ,1,f x] * G₀ x * U x
    MemLp U 2 ν → MemLp W 2 ν → MemLp G₀ 2 ν → MemLp G₁ 2 ν →
    (∀ᵐ x ∂ν, n[γ,1,f x] ≤ M ∧ n[1 + γ,1,f x] ≤ M) →
    Integrable P ν ∧ Integrable R ν ∧
      (∫ x, P x ∂ν) ≤ M * (eLpNorm G₁ 2 ν).toReal * (eLpNorm W 2 ν).toReal ∧
      (∫ x, R x ∂ν) ≤ (∫ x, U x ^ 2 ∂ν) +
        M * (eLpNorm G₀ 2 ν).toReal * (eLpNorm U 2 ν).toReal := by
  intro U W P R hU hW hG₀ hG₁ hM
  have hm (p : ℝ) : Measurable (fun x => n[p,1,f x]) :=
    measurable_velocityNorm hf p one_ne_zero ENNReal.one_ne_top
  obtain ⟨hP, hPle⟩ := integral_adjoint_profile_le (hm γ).aestronglyMeasurable hG₁ hW
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (hM.mono fun _ hx => hx.1)
    hG₁' (fun _ => ENNReal.toReal_nonneg)
  obtain ⟨hR, hRle⟩ := integral_adjoint_profile_le (hm (1 + γ)).aestronglyMeasurable hG₀ hU
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (hM.mono fun _ hx => hx.2)
    hG₀' (fun _ => ENNReal.toReal_nonneg)
  have hUsq : Integrable (fun x => U x ^ 2) ν :=
    (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mp hU
  refine ⟨hP, hUsq.add hR, hPle, ?_⟩
  unfold R
  rw [integral_add hUsq hR]
  exact add_le_add le_rfl hRle

/-- The error profiles for a differentiated test with uniform upper
bounds on the two frozen velocity norms. -/
theorem exists_integral_diagonal_errors_of_bounded_background {γ k : ℝ}
    (hk : 5 / 2 + γ < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type*} [MeasurableSpace X] (ν : Measure X)
      (f : X → V → ℝ) {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      let U (x : X) := n[k,2,f x]
      let W (x : X) := n[k + γ / 2,2,f x]
      let P (x : X) := n[γ,1,f x] * M₁ * W x
      let R (x : X) := U x ^ 2 + n[1 + γ,1,f x] * M₀ * U x
      Measurable (Function.uncurry f) →
      MemLp U 2 ν → MemLp W 2 ν →
      (∀ᵐ x ∂ν, N[k,2,f x] ≠ ⊤) →
      Integrable P ν ∧ Integrable R ν ∧
        (∫ x, P x ∂ν) ≤ C * M₁ * (eLpNorm U 2 ν).toReal * (eLpNorm W 2 ν).toReal ∧
        (∫ x, R x ∂ν) ≤ (1 + C * M₀) * (∫ x, U x ^ 2 ∂ν) := by
  obtain ⟨A, hA, ha⟩ := exists_eLpNorm_weighted_one_le_two (p := γ) (k := k) (by linarith)
  obtain ⟨B, hB, hb⟩ := exists_eLpNorm_weighted_one_le_two (p := 1 + γ) (k := k) (by linarith)
  let C := max A.toReal B.toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  refine ⟨C, hC, fun {X} _ ν f {M₀ M₁} hM₀ hM₁ => ?_⟩
  intro U W P R hf hU hW hfin
  have hm : ∀ᵐ x ∂ν, n[γ,1,f x] ≤ C * U x ∧ n[1 + γ,1,f x] ≤ C * U x := by
    filter_upwards [hfin] with x hx
    have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
    have ha' := ENNReal.toReal_mono (ENNReal.mul_ne_top hA hx) (ha hfx)
    have hb' := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hx) (hb hfx)
    rw [ENNReal.toReal_mul] at ha' hb'
    exact ⟨ha'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg),
      hb'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩
  have hP : Measurable P :=
    ((measurable_velocityNorm hf γ one_ne_zero ENNReal.one_ne_top).mul_const M₁).mul
      (measurable_velocityNorm hf (k + γ / 2) (by norm_num) (by norm_num))
  have hR : Measurable R :=
    ((measurable_velocityNorm hf k (by norm_num) (by norm_num)).pow_const 2).add
      (((measurable_velocityNorm hf (1 + γ) one_ne_zero ENNReal.one_ne_top).mul_const M₀).mul
        (measurable_velocityNorm hf k (by norm_num) (by norm_num)))
  have hp : ∀ᵐ x ∂ν, P x ≤ C * M₁ * (U x * W x) := by
    filter_upwards [hm] with x hx
    change n[γ,1,f x] * M₁ * W x ≤ _
    calc
      _ ≤ (C * U x) * M₁ * W x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx.1 hM₁) ENNReal.toReal_nonneg
      _ = _ := by ring
  have hr : ∀ᵐ x ∂ν, R x ≤ (1 + C * M₀) * U x ^ 2 := by
    filter_upwards [hm] with x hx
    change U x ^ 2 + n[1 + γ,1,f x] * M₀ * U x ≤ _
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 hM₀)
      (show 0 ≤ U x from ENNReal.toReal_nonneg)
    linarith only [h]
  have hPW := (hU.integrable_mul hW).const_mul (C * M₁)
  have hRU := ((memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mp hU).const_mul (1 + C * M₀)
  have hPi := hPW.mono' hP.aestronglyMeasurable (hp.mono fun x hx => by
    rwa [Real.norm_of_nonneg (by unfold P W; positivity)])
  have hRi := hRU.mono' hR.aestronglyMeasurable (hr.mono fun x hx => by
    rwa [Real.norm_of_nonneg (by unfold R U; positivity)])
  refine ⟨hPi, hRi, (integral_mono_ae hPi hPW hp).trans ?_, ?_⟩
  · rw [integral_const_mul, mul_assoc (C * M₁)]
    exact mul_le_mul_of_nonneg_left (integral_mul_two_le hU hW
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)) (mul_nonneg hC hM₁)
  · simpa only [integral_const_mul] using integral_mono_ae hRi hRU hr

end KineticTheory.Boltzmann.AMSY
