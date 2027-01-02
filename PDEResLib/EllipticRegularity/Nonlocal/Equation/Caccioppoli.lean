import PDEResLib.EllipticRegularity.Elliptic.Energy.Class
import PDEResLib.EllipticRegularity.Nonlocal.Energy.Class
import PDEResLib.EllipticRegularity.Nonlocal.Equation.TestFunctions
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# The Caccioppoli inequality for nonlocal equations

Weak subsolutions of `L_K u ≤ f` satisfy the fractional Caccioppoli inequality with tail, for all
truncations `(u − k)₊` and all balls in `Ω`. For `f = 0` this is membership in the fractional
De Giorgi class `MemFDGPlus` of `Nonlocal/Energy/Class.lean`.

## Main results

* `HasLocalEnergy.caccioppoli_form`: the lower bound of the form on truncations, for functions of
  local energy. It is used for parabolic equations as well.
* `IsNonlocalWeakSub.caccioppoli`: the inequality with a right-hand side.
* `IsNonlocalWeakSub.memFDGPlus`: subsolutions of `L_K u ≤ 0` are in the De Giorgi class.

## Proof

Test with `φ = η² (u − k)₊`. The inequality `mul_sq_sub_le_cutoff` absorbs the antisymmetric part
of the kernel, and the mixed terms, where `u(x) > k > u(y)`, are kept on the left: they give the
good term of the class.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016), Theorem 1.4.
* M. Cozzi, *Regularity results and Harnack inequalities for minimizers and solutions of nonlocal
  problems: a unified approach via fractional De Giorgi classes*, J. Funct. Anal. 272 (2017).
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u η : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **From a pointwise to an integrated inequality** for an integrable function `I` whose integral
has no sign: if `0 ≤ P ≤ I + N`, then `∫ P₊ + 2 c₋ ≤ ∫ N₊ + 2 c₊` with `c = ½ ∫ I`. The right side
may be infinite. -/
theorem lintegral_add_ofReal_neg_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {I P N : X → ℝ} (hI : Integrable I μ) (hP0 : ∀ x, 0 ≤ P x) (hP : ∀ᵐ x ∂μ, P x ≤ I x + N x) :
    ∫⁻ x, ENNReal.ofReal (P x) ∂μ + 2 * ENNReal.ofReal (-(1 / 2 * ∫ x, I x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (N x) ∂μ + 2 * ENNReal.ofReal (1 / 2 * ∫ x, I x ∂μ) := by
  set a := ∫⁻ x, ENNReal.ofReal (I x) ∂μ with ha
  set b := ∫⁻ x, ENNReal.ofReal (-I x) ∂μ with hb
  have ha' : a ≠ ⊤ := hI.lintegral_lt_top.ne
  have hb' : b ≠ ⊤ := hI.neg.lintegral_lt_top.ne
  have h2 (t : ℝ) : 2 * ENNReal.ofReal (1 / 2 * t) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have h1 : a + ENNReal.ofReal (-∫ x, I x ∂μ) = b + ENNReal.ofReal (∫ x, I x ∂μ) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI, ← ha, ← hb, neg_sub,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha', ENNReal.ofReal_toReal hb', add_tsub_eq_max, add_tsub_eq_max,
      max_comm]
  rw [← mul_neg, h2, h2]
  refine (ENNReal.add_le_add_iff_left hb').1 ?_
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (-I x)) μ := hI.neg.aemeasurable.ennreal_ofReal
  rw [← add_assoc, add_left_comm b, ← h1, ← add_assoc, add_comm _ a, hb, ha,
    ← lintegral_add_left' hm, ← lintegral_add_left' hI.aemeasurable.ennreal_ofReal]
  gcongr ?_ + _
  refine lintegral_mono_ae (hP.mono fun x hx ↦ ?_)
  rcases le_total (I x) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← ENNReal.ofReal_add (by linarith) (hP0 x)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -I x ≤ 0), zero_add]
    exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_add_le

/-- The positive part of an integral is at most the integral of the positive part. -/
theorem ofReal_integral_le_lintegral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (g : Y → ℝ) :
    ENNReal.ofReal (∫ y, g y ∂ν) ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
  by_cases hi : Integrable g ν
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · simp [integral_undef hi]

/-- **Lipschitz cutoffs**: `η = 1` on `B_ρ(x₀)`, `η = 0` outside `B_ρ'(x₀)`, `0 ≤ η ≤ 1`, with
Lipschitz constant `1/(ρ' − ρ)`. -/
theorem exists_lipschitz_ball_cutoff {X : Type*} [PseudoMetricSpace X] (x₀ : X) {ρ ρ' : ℝ}
    (h : ρ < ρ') : ∃ η : X → ℝ, LipschitzWith (ρ' - ρ)⁻¹.toNNReal η ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x, η x ≤ 1) ∧ (∀ x ∈ ball x₀ ρ, η x = 1) ∧ ∀ x ∉ ball x₀ ρ', η x = 0 := by
  have hp : 0 < ρ' - ρ := sub_pos.2 h
  refine ⟨fun x ↦ thickenedIndicator hp (ball x₀ ρ) x, ?_, fun x ↦ NNReal.coe_nonneg _,
    fun x ↦ mod_cast thickenedIndicator_le_one hp _ x,
    fun x hx ↦ by simp [thickenedIndicator_one hp _ hx], fun x hx ↦ ?_⟩
  · rw [Real.toNNReal_inv]
    exact lipschitzWith_thickenedIndicator hp _
  · simpa using thickenedIndicator_zero hp _ fun h ↦
      hx (by simpa using thickening_ball x₀ (ρ' - ρ) ρ h)

/-- The terms kept on the left of the Caccioppoli inequality: the energy of `η w₊` and the mixed
terms `η² w₊(x) w₋(y) |x − y|^{−d−2s}`, with `w = u − k`. -/
def caccioppoliLeft (s lam : ℝ) (u η : E → ℝ) (k : ℝ) (z : E × E) : ℝ :=
  lam / 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 * max (u z.1 - k) 0 - η z.2 * max (u z.2 - k) 0) ^ 2 +
    lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 ^ 2 * max (u z.1 - k) 0 * max (k - u z.2) 0 +
        η z.2 ^ 2 * max (u z.2 - k) 0 * max (k - u z.1) 0)

/-- Half of the error terms of the Caccioppoli inequality: near the diagonal
`w₊(x)² (Lam |η(x) − η(y)|² |x − y|^{−d−2s} + T/lam)` on `B × B`, with `T` the antisymmetric part,
and far from it `Lam w₊(x) w₊(y) |x − y|^{−d−2s}` for `x ∈ B'`, `y ∉ B`. -/
def caccioppoliRight (s lam Lam : ℝ) (K : E → E → ℝ) (u η : E → ℝ) (k : ℝ) (B B' : Set E)
    (z : E × E) : ℝ :=
  (B ×ˢ B).indicator (fun z ↦ max (u z.1 - k) 0 ^ 2 *
      (Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (η z.1 - η z.2) ^ 2 +
        kernelDrift s K z / lam)) z +
    (B' ×ˢ Bᶜ).indicator (fun z ↦ Lam * (max (u z.1 - k) 0 *
      (max (u z.2 - k) 0 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))))) z

/-- `(w − w')(φ K − φ' K')` for `φ = η² w₊`: the product of positive parts and the mixed terms. -/
theorem nonlocalIntegrand_cutoff_eq (k : ℝ) (z : E × E) :
    nonlocalIntegrand K u (fun x ↦ η x ^ 2 * max (u x - k) 0) z =
      (max (u z.1 - k) 0 - max (u z.2 - k) 0) *
          (η z.1 ^ 2 * max (u z.1 - k) 0 * K z.1 z.2 -
            η z.2 ^ 2 * max (u z.2 - k) 0 * K z.2 z.1) +
        (η z.1 ^ 2 * max (u z.1 - k) 0 * max (k - u z.2) 0 * K z.1 z.2 +
          η z.2 ^ 2 * max (u z.2 - k) 0 * max (k - u z.1) 0 * K z.2 z.1) := by
  have h (t : ℝ) : t - k = max (t - k) 0 - max (k - t) 0 := by
    rw [← neg_sub t k, max_zero_sub_max_neg_zero_eq_self]
  have h0 (t : ℝ) : max (t - k) 0 * max (k - t) 0 = 0 := by
    rcases le_total t k with h | h
    · rw [max_eq_right (by linarith), zero_mul]
    · rw [max_eq_right (by linarith : k - t ≤ 0), mul_zero]
  have e : u z.1 - u z.2 = max (u z.1 - k) 0 - max (k - u z.1) 0 -
      (max (u z.2 - k) 0 - max (k - u z.2) 0) := by rw [← h, ← h]; ring
  simp only [nonlocalIntegrand, e]
  linear_combination (-η z.1 ^ 2 * K z.1 z.2) * h0 (u z.1) + (-η z.2 ^ 2 * K z.2 z.1) * h0 (u z.2)

/-- The left terms are nonnegative. -/
theorem caccioppoliLeft_nonneg (hlam : 0 ≤ lam) (k : ℝ) (z : E × E) :
    0 ≤ caccioppoliLeft s lam u η k z := by
  unfold caccioppoliLeft
  have h1 := le_max_right (u z.1 - k) 0
  have h2 := le_max_right (u z.2 - k) 0
  have h3 := le_max_right (k - u z.1) 0
  have h4 := le_max_right (k - u z.2) 0
  positivity

/-- The right terms are nonnegative. -/
theorem caccioppoliRight_nonneg (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam) (k : ℝ) (B B' : Set E)
    (z : E × E) : 0 ≤ caccioppoliRight s lam Lam K u η k B B' z := by
  have hD := kernelDrift_nonneg s K
  unfold caccioppoliRight
  refine add_nonneg (indicator_nonneg (fun z _ ↦ ?_) z) (indicator_nonneg (fun z _ ↦ ?_) z)
  · have := hD z
    positivity
  · have h1 := le_max_right (u z.1 - k) 0
    have h2 := le_max_right (u z.2 - k) 0
    positivity

/-- The far case of the pointwise inequality: `η(y) = 0`. -/
theorem sq_le_cutoff_far {κ K₁ a b t : ℝ} (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) (h1 : lam * κ ≤ K₁)
    (h2 : K₁ ≤ Lam * κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lam / 2 * κ * (t * a) ^ 2 ≤ (a - b) * (t ^ 2 * a * K₁) + Lam * (a * (b * κ)) := by
  have hlk : 0 ≤ lam * κ := by positivity
  have h3 : t ^ 2 * a ^ 2 * (lam * κ) ≤ t ^ 2 * a ^ 2 * K₁ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : t ^ 2 * (a * b * K₁) ≤ 1 * (a * b * (Lam * κ)) :=
    mul_le_mul (pow_le_one₀ ht ht1) (mul_le_mul_of_nonneg_left h2 (by positivity))
      (mul_nonneg (by positivity) (hlk.trans h1)) zero_le_one
  have h5 : 0 ≤ t ^ 2 * a ^ 2 * (lam * κ) := by positivity
  nlinarith

/-- **The pointwise Caccioppoli inequality** for the test function `η² (u − k)₊`. -/
theorem caccioppoliLeft_le {B B' : Set E} (hBB' : B' ⊆ B) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) (hη : ∀ x ∉ B', η x = 0) (hlam : 0 < lam) (hL : lam ≤ Lam) (k : ℝ)
    {z : E × E} (h1 : lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.1 z.2)
    (h1' : lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.2 z.1)
    (h2 : K z.1 z.2 ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
    (h2' : K z.2 z.1 ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) :
    caccioppoliLeft s lam u η k z ≤
      nonlocalIntegrand K u (fun x ↦ η x ^ 2 * max (u x - k) 0) z +
        (caccioppoliRight s lam Lam K u η k B B' z +
          caccioppoliRight s lam Lam K u η k B B' z.swap) := by
  have hR := caccioppoliRight_nonneg (s := s) (K := K) (u := u) (η := η) hlam.le (hlam.le.trans hL)
    k B B'
  -- the far part, where the second point is outside `B`
  have far (w : E × E) (hw : w.2 ∉ B) (h1 : lam * ‖w.1 - w.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K w.1 w.2)
      (h2 : K w.1 w.2 ≤ Lam * ‖w.1 - w.2‖ ^ (-((d : ℝ) + 2 * s))) :
      lam / 2 * ‖w.1 - w.2‖ ^ (-((d : ℝ) + 2 * s)) *
          (η w.1 * max (u w.1 - k) 0 - η w.2 * max (u w.2 - k) 0) ^ 2 ≤
        (max (u w.1 - k) 0 - max (u w.2 - k) 0) * (η w.1 ^ 2 * max (u w.1 - k) 0 * K w.1 w.2 -
          η w.2 ^ 2 * max (u w.2 - k) 0 * K w.2 w.1) +
        caccioppoliRight s lam Lam K u η k B B' w := by
    rw [hη _ fun h ↦ hw (hBB' h)]
    by_cases hw1 : w.1 ∈ B'
    · rw [caccioppoliRight, indicator_of_notMem (show w ∉ B ×ˢ B from fun h ↦ hw h.2),
        indicator_of_mem (show w ∈ B' ×ˢ Bᶜ from ⟨hw1, hw⟩)]
      simpa using sq_le_cutoff_far hlam.le (by positivity) h1 h2 (le_max_right (u w.1 - k) 0)
        (le_max_right (u w.2 - k) 0) (hη0 w.1) (hη1 w.1)
    · simpa [hη _ hw1] using hR w
  have key : lam / 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
        (η z.1 * max (u z.1 - k) 0 - η z.2 * max (u z.2 - k) 0) ^ 2 ≤
      (max (u z.1 - k) 0 - max (u z.2 - k) 0) * (η z.1 ^ 2 * max (u z.1 - k) 0 * K z.1 z.2 -
        η z.2 ^ 2 * max (u z.2 - k) 0 * K z.2 z.1) +
      (caccioppoliRight s lam Lam K u η k B B' z +
        caccioppoliRight s lam Lam K u η k B B' z.swap) := by
    by_cases hB2 : z.2 ∈ B
    · by_cases hB1 : z.1 ∈ B
      · rw [caccioppoliRight, caccioppoliRight, indicator_of_mem (show z ∈ B ×ˢ B from ⟨hB1, hB2⟩),
          indicator_of_notMem (show z ∉ B' ×ˢ Bᶜ from fun h ↦ h.2 hB2),
          indicator_of_mem (show z.swap ∈ B ×ˢ B from ⟨hB2, hB1⟩),
          indicator_of_notMem (show z.swap ∉ B' ×ˢ Bᶜ from fun h ↦ h.2 hB1), kernelDrift_swap]
        have := mul_sq_sub_le_cutoff hlam (by positivity) h1 h1' h2 h2' (kernelDrift_nonneg s K z)
          (sq_sub_eq_kernelDrift_mul s K z).le hL (le_max_right (u z.1 - k) 0)
          (le_max_right (u z.2 - k) 0) (hη0 z.1) (hη1 z.1) (hη0 z.2) (hη1 z.2)
        simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2,
          ← neg_sub (η z.1) (η z.2), neg_sq,
          add_zero]
        linarith
      · have h := far z.swap hB1 (by simpa [norm_sub_rev] using h1')
          (by simpa [norm_sub_rev] using h2')
        simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2] at h
        linarith [hR z]
    · linarith [far z hB2 h1 h2, hR z.swap]
  rw [nonlocalIntegrand_cutoff_eq, caccioppoliLeft]
  have m1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ η z.1 ^ 2 * max (u z.1 - k) 0 *
    max (k - u z.2) 0 by positivity)
  have m2 := mul_le_mul_of_nonneg_left h1' (show 0 ≤ η z.2 ^ 2 * max (u z.2 - k) 0 *
    max (k - u z.1) 0 by positivity)
  linarith

/-! ### The integrals of the two sides -/

/-- The left side controls the energy of `(u − k)₊` and the good term on the ball where
`η = 1`. -/
theorem gagliardoBall_add_fdgGoodTerm_le (hu : AEStronglyMeasurable u volume) (hlam : 0 ≤ lam)
    {x₀ : E} {ρ : ℝ} (hη : ∀ x ∈ ball x₀ ρ, η x = 1) (k : ℝ) :
    ENNReal.ofReal (lam / 2) * (gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ +
        fdgGoodTerm s u k x₀ ρ) ≤
      ∫⁻ z, ENNReal.ofReal (caccioppoliLeft s lam u η k z) ∂(volume.prod volume) := by
  set B := ball x₀ ρ
  have hu1 : AEMeasurable (fun z : E × E ↦ u z.1) (volume.prod volume) := hu.comp_fst.aemeasurable
  have hu2 : AEMeasurable (fun z : E × E ↦ u z.2) (volume.prod volume) := hu.comp_snd.aemeasurable
  set g₁ : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    ((max (u z.1 - k) 0 - max (u z.2 - k) 0) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
  set g₂ : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (u z.1 - k) 0) *
    ENNReal.ofReal (max (k - u z.2) 0 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
  have hg₁ : AEMeasurable g₁ (volume.prod volume) := by fun_prop
  have hg₂ : AEMeasurable g₂ (volume.prod volume) := by fun_prop
  have hB : MeasurableSet B := measurableSet_ball
  have e₁ : gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ =
      ∫⁻ z, (B ×ˢ B).indicator g₁ z ∂(volume.prod volume) := by
    rw [lintegral_indicator (hB.prod hB), setLIntegral_prod _ hg₁.restrict]
    rfl
  have e₂ : fdgGoodTerm s u k x₀ ρ =
      ∫⁻ z, (B ×ˢ univ).indicator g₂ z ∂(volume.prod volume) := by
    rw [lintegral_indicator (hB.prod .univ), setLIntegral_prod _ hg₂.restrict,
      Measure.restrict_univ]
    simp only [g₂, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [e₁, e₂, ← lintegral_add_left' (hg₁.indicator (hB.prod hB)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  have h1 : (B ×ˢ B).indicator g₁ z ≤ ENNReal.ofReal (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 * max (u z.1 - k) 0 - η z.2 * max (u z.2 - k) 0) ^ 2) :=
    indicator_apply_le' (fun hz ↦ by rw [hη _ hz.1, hη _ hz.2, one_mul, one_mul, mul_comm])
      fun _ ↦ zero_le
  have h2 : (B ×ˢ univ).indicator g₂ z ≤ ENNReal.ofReal
      (2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
        (η z.1 ^ 2 * max (u z.1 - k) 0 * max (k - u z.2) 0 +
          η z.2 ^ 2 * max (u z.2 - k) 0 * max (k - u z.1) 0)) := by
    refine indicator_apply_le' (fun hz ↦ ?_) fun _ ↦ zero_le
    simp only [g₂]
    rw [← ENNReal.ofReal_mul (le_max_right _ _), hη _ hz.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have n1 : 0 ≤ max (u z.1 - k) 0 * max (k - u z.2) 0 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by
      positivity
    have n2 : 0 ≤ η z.2 ^ 2 * max (u z.2 - k) 0 * max (k - u z.1) 0 *
      ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by positivity
    linarith
  refine (mul_le_mul' le_rfl (add_le_add h1 h2)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    caccioppoliLeft]
  congr 1
  ring

/-- The constant `d |B_1| 2^{2−2s} / (2 − 2s)` of `∫_{B_{2r}} |h|^{2−d−2s} dh = c r^{2−2s}`. -/
def cutoffConst (d : ℕ) (s : ℝ) : ℝ :=
  d * 2 ^ (2 - 2 * s) / (2 - 2 * s) * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- The cutoff constant is nonnegative. -/
theorem cutoffConst_nonneg (hs1 : s < 1) : 0 ≤ cutoffConst d s := by
  have : 0 < 2 - 2 * s := by linarith
  unfold cutoffConst
  positivity

/-- `∫_{B_r(x₀)} |η(x) − η(y)|² |x − y|^{−d−2s} dy ≤ c L² r^{2−2s}` for `x ∈ B_r(x₀)` and `η`
Lipschitz with constant `L`. -/
theorem lintegral_sq_sub_cutoff_le (hd : 0 < d) (hs1 : s < 1) {L : ℝ≥0} (hη : LipschitzWith L η)
    {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball x₀ r) :
    ∫⁻ y in ball x₀ r, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2) ≤
      ENNReal.ofReal (L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hp : 0 < 2 - 2 * s := by linarith
  have hpt (y : E) : ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * ‖y - x‖ₑ ^ (2 - d - 2 * s) := by
    have h1 : (η x - η y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← mul_pow, ← sq_abs, ← Real.dist_eq, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hη.dist_le_mul x y) 2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((ENNReal.ofReal_mul (by positivity)).trans_le
      (mul_le_mul' le_rfl (ofReal_norm_rpow_le_enorm_rpow (y - x) (2 - d - 2 * s))))
    rw [norm_sub_rev y x, show (2 - d - 2 * s : ℝ) = -((d : ℝ) + 2 * s) + 2 by ring]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Real.le_rpow_add (norm_nonneg _) _ _) (by positivity)
  have hsub : ball x₀ r ⊆ ball x (2 * r) := fun y hy ↦ by
    rw [mem_ball] at *
    linarith [dist_triangle_right y x x₀]
  refine ((lintegral_mono hpt).trans (lintegral_mono_set hsub)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_ball_norm_sub (μ := volume)
      (fun h : E ↦ ‖h‖ₑ ^ (2 - d - 2 * s)) x (2 * r), lintegral_ball_norm_rpow volume
      (by rw [finrank_euclideanSpace_fin]; linarith) (by positivity), finrank_euclideanSpace_fin,
    show (d : ℝ) + (2 - d - 2 * s) = 2 - 2 * s by ring,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), cutoffConst,
    Real.mul_rpow two_pos.le hr.le]
  congr 1
  ring

/-- The error term near the diagonal is measurable. -/
private theorem aemeasurable_caccioppoliNear (hK : Measurable (Function.uncurry K))
    (hu : AEStronglyMeasurable u volume) (hη : Measurable η) (k : ℝ) :
    AEMeasurable (fun z : E × E ↦ max (u z.1 - k) 0 ^ 2 *
      (Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (η z.1 - η z.2) ^ 2 + kernelDrift s K z / lam))
      (volume.prod volume) := by
  have hu1 : AEMeasurable (fun z : E × E ↦ u z.1) (volume.prod volume) := hu.comp_fst.aemeasurable
  have hD := measurable_kernelDrift hK s
  fun_prop

/-- The right terms are measurable. -/
theorem aemeasurable_caccioppoliRight (hK : Measurable (Function.uncurry K))
    (hu : AEStronglyMeasurable u volume) (hη : Measurable η) (k : ℝ) (x₀ : E) (r r' : ℝ) :
    AEMeasurable (caccioppoliRight s lam Lam K u η k (ball x₀ r) (ball x₀ r'))
      (volume.prod volume) := by
  have hu1 : AEMeasurable (fun z : E × E ↦ u z.1) (volume.prod volume) := hu.comp_fst.aemeasurable
  have hu2 : AEMeasurable (fun z : E × E ↦ u z.2) (volume.prod volume) := hu.comp_snd.aemeasurable
  exact ((aemeasurable_caccioppoliNear hK hu hη k).indicator
    (measurableSet_ball.prod measurableSet_ball)).add
      (AEMeasurable.indicator (by fun_prop) (measurableSet_ball.prod measurableSet_ball.compl))

/-- The integral of the positive part of two functions cut off outside product sets is at most the
sum of the iterated integrals over these sets. -/
private theorem lintegral_ofReal_add_indicator_prod_le {S T S' T' : Set E} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hS' : MeasurableSet S') (hT' : MeasurableSet T') {g g' : E × E → ℝ}
    (hg : AEMeasurable g (volume.prod volume)) :
    ∫⁻ z, ENNReal.ofReal ((S ×ˢ T).indicator g z + (S' ×ˢ T').indicator g' z)
        ∂(volume.prod volume) ≤
      (∫⁻ x in S, ∫⁻ y in T, ENNReal.ofReal (g (x, y))) +
        ∫⁻ x in S', ∫⁻ y in T', ENNReal.ofReal (g' (x, y)) := by
  have h {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T) (g : E × E → ℝ) :
      ∫⁻ z, ENNReal.ofReal ((S ×ˢ T).indicator g z) ∂(volume.prod volume) ≤
        ∫⁻ x in S, ∫⁻ y in T, ENNReal.ofReal (g (x, y)) := by
    have e (z : E × E) : ENNReal.ofReal ((S ×ˢ T).indicator g z) =
        (S ×ˢ T).indicator (fun z ↦ ENNReal.ofReal (g z)) z :=
      (congrFun (indicator_comp_of_zero ENNReal.ofReal_zero) z).symm
    simp only [e]
    rw [lintegral_indicator (hS.prod hT), ← Measure.prod_restrict]
    exact lintegral_prod_le _
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_left' (hg.indicator (hS.prod hT)).ennreal_ofReal]
  exact add_le_add (h hS hT g) (h hS' hT' g')

/-- **The error terms near the diagonal**. -/
private theorem lintegral_caccioppoliNear_le (hd : 0 < d) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) (hLam : 0 ≤ Lam) {L : ℝ≥0} (hη : LipschitzWith L η)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (v : E → ℝ) :
    ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ENNReal.ofReal (v x ^ 2 *
        (Lam * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2 + kernelDrift s K (x, y) / lam)) ≤
      ENNReal.ofReal (Lam * (L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) + A / lam) *
        (∫⁻ x in ball x₀ r, ENNReal.ofReal (v x ^ 2)) := by
  have hlam := hK.lam_pos
  have hc := cutoffConst_nonneg (d := d) hs1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hK.drift] with x hx hdr
  simp only [ENNReal.ofReal_mul (sq_nonneg (v x))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
  refine mul_le_mul' ((lintegral_mono fun y ↦ ENNReal.ofReal_add_le).trans ?_) le_rfl
  have hηm := hη.continuous.measurable
  simp only [mul_assoc Lam, div_eq_mul_inv, ENNReal.ofReal_mul hLam,
    ENNReal.ofReal_mul (kernelDrift_nonneg s K _)]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_add
      (mul_nonneg hLam (by positivity)) (mul_nonneg hK.drift_nonneg (by positivity)),
    ENNReal.ofReal_mul hLam, ENNReal.ofReal_mul hK.drift_nonneg]
  gcongr
  · exact lintegral_sq_sub_cutoff_le hd hs1 hη hr hx
  · exact (setLIntegral_le_lintegral _ _).trans hdr

/-- **The error terms far from the diagonal**, for a nonnegative function `v`. -/
private theorem lintegral_caccioppoliFar_le (hs : 0 < s) (hLam : 0 ≤ Lam) {x₀ : E} {ρ r : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) {v : E → ℝ} (hv : ∀ x, 0 ≤ v x)
    (hvm : AEStronglyMeasurable v volume) :
    ∫⁻ x in ball x₀ ((r + ρ) / 2), ∫⁻ y in (ball x₀ r)ᶜ,
        ENNReal.ofReal (Lam * (v x * (v y * ‖x - y‖ ^ (-((d : ℝ) + 2 * s))))) ≤
      ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
        ((∫⁻ x in ball x₀ r, ENNReal.ofReal (v x)) * tailIntegral d s v x₀ r) := by
  have hr : 0 < r := hρ.trans hρr
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  set M := Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)
  have hM : 0 ≤ M := by positivity
  have hpt : ∀ x ∈ ball x₀ ((r + ρ) / 2), ∀ y ∈ (ball x₀ r)ᶜ,
      ENNReal.ofReal (Lam * (v x * (v y * ‖x - y‖ ^ (-((d : ℝ) + 2 * s))))) ≤
        ENNReal.ofReal M * ENNReal.ofReal (v x) *
          (‖v y‖ₑ * ENNReal.ofReal (‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)))) := by
    intro x hx y hy
    rw [Real.eNorm_of_nonneg (hv y), ← ENNReal.ofReal_mul (hv y), ← ENNReal.ofReal_mul hM,
      ← ENNReal.ofReal_mul (mul_nonneg hM (hv x))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := norm_sub_rpow_neg_le (q := (d : ℝ) + 2 * s) (by positivity)
      (show (r + ρ) / 2 < r by linarith) (mem_ball_iff_norm.1 hx).le
      (not_lt.1 (mt mem_ball_iff_norm.2 hy))
    rw [show r - (r + ρ) / 2 = (r - ρ) / 2 by ring, div_div_eq_mul_div, mul_comm r 2] at h
    linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hLam (hv x)) (hv y))]
  calc _ ≤ ∫⁻ x in ball x₀ ((r + ρ) / 2),
        ENNReal.ofReal M * ENNReal.ofReal (v x) * tailIntegral d s v x₀ r := by
        refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
        refine (setLIntegral_mono' measurableSet_ball.compl (hpt x hx)).trans_eq ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top), tailIntegral]
    _ ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal M * ENNReal.ofReal (v x) * tailIntegral d s v x₀ r :=
        lintegral_mono_set (ball_subset_ball (by linarith))
    _ = _ := by
        rw [lintegral_mul_const'' _ (hvm.aemeasurable.ennreal_ofReal.restrict.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]

/-- **The error terms**: the integral of `caccioppoliRight` for the balls `B_r(x₀)` and
`B_{(r+ρ)/2}(x₀)`. -/
theorem lintegral_caccioppoliRight_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) (hLam : 0 ≤ Lam) (hu : AEStronglyMeasurable u volume)
    {L : ℝ≥0} (hη : LipschitzWith L η) {x₀ : E} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (k : ℝ) :
    ∫⁻ z, ENNReal.ofReal (caccioppoliRight s lam Lam K u η k (ball x₀ r) (ball x₀ ((r + ρ) / 2)) z)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (Lam * (L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) + A / lam) *
          (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
        ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
          ((∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
            tailIntegral d s (fun y ↦ max (u y - k) 0) x₀ r) := by
  refine (lintegral_ofReal_add_indicator_prod_le measurableSet_ball measurableSet_ball
    measurableSet_ball measurableSet_ball.compl (aemeasurable_caccioppoliNear hK.measurable hu
      hη.continuous.measurable k)).trans (add_le_add ?_ ?_)
  · exact lintegral_caccioppoliNear_le hd hs1 hK hLam hη (hρ.trans hρr) fun x ↦ max (u x - k) 0
  · exact lintegral_caccioppoliFar_le (v := fun x ↦ max (u x - k) 0) hs hLam hρ hρr
      (fun x ↦ le_max_right _ _)
      ((hu.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)

/-! ### The Caccioppoli inequality -/

/-- The constant of the Caccioppoli inequality on balls of radius at most `R₀`. -/
def caccioppoliConst (d : ℕ) (s lam Lam A R₀ : ℝ) : ℝ :=
  4 / lam * (4 * cutoffConst d s * Lam + A * R₀ ^ (2 * s) / lam + Lam * 2 ^ ((d : ℝ) + 2 * s))

/-- The constant of the Caccioppoli inequality is nonnegative. -/
theorem caccioppoliConst_nonneg {R₀ : ℝ} (hs1 : s < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hA : 0 ≤ A) (hR₀ : 0 ≤ R₀) : 0 ≤ caccioppoliConst d s lam Lam A R₀ := by
  have := cutoffConst_nonneg (d := d) hs1
  unfold caccioppoliConst
  positivity

/-- **The cutoffs of the Caccioppoli inequality** between `B_ρ` and `B_{(r+ρ)/2}`. -/
structure IsCaccioppoliCutoff (x₀ : E) (ρ r : ℝ) (η : E → ℝ) : Prop where
  /-- Lipschitz continuity. -/
  lipschitz : LipschitzWith ((r + ρ) / 2 - ρ)⁻¹.toNNReal η
  /-- The cutoff is nonnegative. -/
  nonneg : ∀ x, 0 ≤ η x
  /-- The cutoff is at most one. -/
  le_one : ∀ x, η x ≤ 1
  /-- The cutoff is one on the small ball. -/
  eq_one : ∀ x ∈ ball x₀ ρ, η x = 1
  /-- The cutoff vanishes outside the middle ball. -/
  eq_zero : ∀ x ∉ ball x₀ ((r + ρ) / 2), η x = 0

/-- Cutoffs exist. -/
theorem exists_isCaccioppoliCutoff (x₀ : E) {ρ r : ℝ} (hρr : ρ < r) :
    ∃ η : E → ℝ, IsCaccioppoliCutoff x₀ ρ r η := by
  obtain ⟨η, h1, h2, h3, h4, h5⟩ :=
    exists_lipschitz_ball_cutoff x₀ (show ρ < (r + ρ) / 2 by linarith)
  exact ⟨η, h1, h2, h3, h4, h5⟩

/-- The square of a cutoff is Lipschitz with compact support in the closed middle ball. -/
theorem IsCaccioppoliCutoff.sq {x₀ : E} {ρ r : ℝ} (h : IsCaccioppoliCutoff x₀ ρ r η) :
    LipschitzWith (2 * ((r + ρ) / 2 - ρ)⁻¹.toNNReal) (fun x ↦ η x ^ 2) ∧
      HasCompactSupport (fun x ↦ η x ^ 2) ∧
        tsupport (fun x ↦ η x ^ 2) ⊆ closedBall x₀ ((r + ρ) / 2) := by
  have hsupp : tsupport (fun x ↦ η x ^ 2) ⊆ closedBall x₀ ((r + ρ) / 2) :=
    closure_minimal (fun x hx ↦ by
      by_contra h1
      exact hx (by simp [h.eq_zero x fun h' ↦ h1 (ball_subset_closedBall h')])) isClosed_closedBall
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, (isCompact_closedBall x₀ _).of_isClosed_subset
    (isClosed_tsupport _) hsupp, hsupp⟩
  have h1 := h.lipschitz.dist_le_mul x y
  rw [Real.dist_eq] at h1 ⊢
  rw [sq_sub_sq, abs_mul, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  refine mul_le_mul ?_ h1 (abs_nonneg _) two_pos.le
  rw [abs_of_nonneg (add_nonneg (h.nonneg x) (h.nonneg y))]
  linarith [h.le_one x, h.le_one y]

/-- `η² (u − k)₊` is a test function. -/
theorem IsCaccioppoliCutoff.isNonlocalTest (hs : 0 < s) (hs1 : s < 1) (hΩ : IsOpen Ω)
    (hu : HasLocalEnergy s Ω u) {x₀ : E} {ρ r : ℝ} (hr : closedBall x₀ ((r + ρ) / 2) ⊆ Ω)
    (h : IsCaccioppoliCutoff x₀ ρ r η) (k : ℝ) :
    IsNonlocalTest s Ω fun x ↦ η x ^ 2 * max (u x - k) 0 := by
  obtain ⟨h1, h2, h3⟩ := h.sq
  exact (hu.max_sub hs k).isNonlocalTest_mul hs hs1 hΩ h1 h2 (h3.trans hr)

/-- **The lower bound of the form on truncations**: the energy of `(u − k)₊` and the good term on
`B_ρ` are controlled by `E_K(u, η² (u − k)₊)` and the terms of lower order. The form may be
negative. -/
theorem HasLocalEnergy.caccioppoli_form (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω) (hu : HasLocalEnergy s Ω u)
    {x₀ : E} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr : closedBall x₀ ((r + ρ) / 2) ⊆ Ω)
    (hη : IsCaccioppoliCutoff x₀ ρ r η) (k : ℝ) :
    ENNReal.ofReal (lam / 2) * (gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ +
        fdgGoodTerm s u k x₀ ρ) +
        2 * ENNReal.ofReal (-nonlocalForm K u fun x ↦ η x ^ 2 * max (u x - k) 0) ≤
      2 * (ENNReal.ofReal (Lam * ((2 / (r - ρ)) ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) +
            A / lam) * (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
          ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
            ((∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
              tailIntegral d s (fun y ↦ max (u y - k) 0) x₀ r)) +
        2 * ENNReal.ofReal (nonlocalForm K u fun x ↦ η x ^ 2 * max (u x - k) 0) := by
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  have hlam := hK.lam_pos
  have hL : lam ≤ Lam := hK.le hd
  have hLam : 0 ≤ Lam := hlam.le.trans hL
  have hum := hu.weighted.aestronglyMeasurable
  have htest := hη.isNonlocalTest hs hs1 hΩ hu hr k
  have hI := integrable_nonlocalIntegrand hs hK hu hΩ htest
  have key := lintegral_add_ofReal_neg_le hI
    (caccioppoliLeft_nonneg (s := s) (u := u) (η := η) hlam.le k)
    (N := fun z ↦ caccioppoliRight s lam Lam K u η k (ball x₀ r) (ball x₀ ((r + ρ) / 2)) z +
      caccioppoliRight s lam Lam K u η k (ball x₀ r) (ball x₀ ((r + ρ) / 2)) z.swap) (by
      filter_upwards [hK.lower, hK.upper, hK.transpose.lower, hK.transpose.upper]
        with z h1 h2 h1' h2'
      exact caccioppoliLeft_le (ball_subset_ball (by linarith)) hη.nonneg hη.le_one hη.eq_zero
        hlam hL k h1 h1' h2 h2')
  refine (add_le_add_left (gagliardoBall_add_fdgGoodTerm_le hum hlam.le hη.eq_one k) _).trans
    (key.trans ?_)
  gcongr ?_ + _
  have hR := lintegral_caccioppoliRight_le hd hs hs1 hK hLam hum hη.lipschitz hρ hρr (x₀ := x₀) k
  have hLip : (((r + ρ) / 2 - ρ)⁻¹.toNNReal : ℝ) = 2 / (r - ρ) := by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 (by linarith)),
      show (r + ρ) / 2 - ρ = (r - ρ) / 2 by ring, inv_div]
  rw [hLip] at hR
  have hm := (aemeasurable_caccioppoliRight (s := s) (lam := lam) (Lam := Lam) hK.measurable hum
    hη.lipschitz.continuous.measurable k x₀ r ((r + ρ) / 2)).ennreal_ofReal
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_left' hm, lintegral_prod_swap (μ := volume) (ν := volume) fun z ↦
    ENNReal.ofReal (caccioppoliRight s lam Lam K u η k (ball x₀ r) (ball x₀ ((r + ρ) / 2)) z),
    ← two_mul]
  exact mul_le_mul' le_rfl hR

/-- **The Caccioppoli inequality before simplification of the constants**, for the cutoff between
`B_ρ` and `B_{(r+ρ)/2}`. -/
theorem IsNonlocalWeakSub.caccioppoli_aux (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω) (hu : IsNonlocalWeakSub s Ω K f u)
    {x₀ : E} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr : ball x₀ r ⊆ Ω) (k : ℝ) :
    ENNReal.ofReal (lam / 2) * (gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ +
        fdgGoodTerm s u k x₀ ρ) ≤
      2 * (ENNReal.ofReal (Lam * ((2 / (r - ρ)) ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) +
            A / lam) * (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
          ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
            ((∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
              tailIntegral d s (fun y ↦ max (u y - k) 0) x₀ r)) +
        2 * ∫⁻ x in ball x₀ r, ENNReal.ofReal (f x * max (u x - k) 0) := by
  obtain ⟨η, hη⟩ := exists_isCaccioppoliCutoff x₀ hρr
  replace hr : closedBall x₀ ((r + ρ) / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hr
  refine le_self_add.trans ((hu.1.caccioppoli_form hd hs hs1 hK hΩ hρ hρr hr hη k).trans ?_)
  gcongr _ + 2 * ?_
  refine (ENNReal.ofReal_le_ofReal (hu.2 _ (hη.isNonlocalTest hs hs1 hΩ hu.1 hr k) fun x ↦
    mul_nonneg (sq_nonneg _) (le_max_right _ _))).trans ((ofReal_integral_le_lintegral _).trans ?_)
  calc _ ≤ ∫⁻ x, (ball x₀ r).indicator (fun x ↦ ENNReal.ofReal (f x * max (u x - k) 0)) x := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ ball x₀ r
        · rw [indicator_of_mem hx, mul_left_comm, ENNReal.ofReal_mul (sq_nonneg _)]
          refine mul_le_of_le_one_left zero_le ?_
          exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (hη.nonneg x) (hη.le_one x))
        · have : η x = 0 := hη.eq_zero x fun h ↦ hx (ball_subset_ball (by linarith) h)
          simp [this]
    _ = _ := lintegral_indicator measurableSet_ball _

/-- **The constants of the Caccioppoli inequality**: comparison of the terms of lower order of
`HasLocalEnergy.caccioppoli_form` with those of the fractional De Giorgi class, on balls of radius
`r ≤ R₀`. -/
theorem caccioppoli_terms_le (hs : 0 ≤ s) (hs1 : s < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hA : 0 ≤
    A)
    {R₀ ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hrR : r ≤ R₀) (v : E → ℝ) (x₀ : E) (I₁ I₂ : ℝ≥0∞) :
    2 * (ENNReal.ofReal (Lam * ((2 / (r - ρ)) ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) +
          A / lam) * I₂ + ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
            (I₁ * tailIntegral d s v x₀ r)) ≤
      ENNReal.ofReal (lam / 2) * (ENNReal.ofReal (caccioppoliConst d s lam Lam A R₀) *
        (ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) * I₂ +
          ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) * I₁ *
            fractionalTail d s v x₀ r)) := by
  have hr0 : 0 < r := hρ.trans hρr
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  have hR₀ : 0 ≤ R₀ := hr0.le.trans hrR
  have hc := cutoffConst_nonneg (d := d) hs1
  set T := tailIntegral d s v x₀ r
  set q := r ^ (2 * (1 - s)) / (r - ρ) ^ 2 with hq
  set B := caccioppoliConst d s lam Lam A R₀ with hB
  have hq0 : 0 ≤ q := by positivity
  have c₁ : 4 / lam * (Lam * ((2 / (r - ρ)) ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) +
      A / lam) ≤ B * q := by
    have e1 : Lam * ((2 / (r - ρ)) ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) =
        4 * cutoffConst d s * Lam * q := by
      rw [hq, show 2 * (1 - s) = 2 - 2 * s by ring, div_pow]
      ring
    have e2 : 1 ≤ R₀ ^ (2 * s) * q := by
      have h1 : r ^ (2 * s) * r ^ (2 * (1 - s)) = r ^ 2 := by
        rw [← Real.rpow_add hr0, ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      calc (1 : ℝ) ≤ r ^ 2 / (r - ρ) ^ 2 := by
            rw [one_le_div (by positivity)]
            exact pow_le_pow_left₀ hrρ.le (by linarith) 2
        _ = r ^ (2 * s) * q := by rw [hq, ← mul_div_assoc, h1]
        _ ≤ _ := by gcongr
    have e3 : A / lam ≤ A * R₀ ^ (2 * s) / lam * q :=
      (le_mul_of_one_le_right (by positivity) e2).trans_eq (by ring)
    have e4 : 0 ≤ Lam * 2 ^ ((d : ℝ) + 2 * s) * q := by positivity
    rw [e1, hB, caccioppoliConst, mul_assoc (4 / lam)]
    gcongr
    linarith
  have c₂ : 4 / lam * (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) ≤
      B * (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) := by
    rw [hB, caccioppoliConst, mul_assoc (4 / lam), mul_div_assoc, Real.mul_rpow two_pos.le
      (by positivity), ← mul_assoc Lam]
    gcongr
    have : 0 ≤ 4 * cutoffConst d s * Lam + A * R₀ ^ (2 * s) / lam := by positivity
    linarith
  have hB0 : 0 ≤ B := caccioppoliConst_nonneg hs1 hlam hLam hA hR₀
  have hT : T = ENNReal.ofReal (r ^ (-(2 * s))) * fractionalTail d s v x₀ r := by
    rw [fractionalTail_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hhalf : ∀ x : ℝ, 0 ≤ x → 2 * ENNReal.ofReal x =
      ENNReal.ofReal (lam / 2) * ENNReal.ofReal (4 / lam * x) := fun x hx ↦ by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [mul_add, ← mul_assoc (2 : ℝ≥0∞) _ I₂, ← mul_assoc (2 : ℝ≥0∞) _ (I₁ * T),
    hhalf _ (by positivity), hhalf _ (by positivity), mul_assoc _ _ I₂, mul_assoc _ _ (I₁ * T),
    ← mul_add]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ ENNReal.ofReal (B * q) * I₂ +
          ENNReal.ofReal (B * (r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) * (I₁ * T) := by gcongr
    _ = _ := by
        rw [hT, ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul hB0,
          ENNReal.ofReal_mul (show 0 ≤ (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) by positivity)]
        ring

/-- **The Caccioppoli inequality with tail** for weak subsolutions of `L_K u ≤ f`, on all balls
`B_r(x₀) ⊆ Ω` with `r ≤ R₀` and for all truncations `(u − k)₊`. The constant depends only on `d`,
`s`, the constants of the kernel, and `R₀`; for symmetric kernels (`A = 0`) it does not depend
on `R₀`. -/
theorem IsNonlocalWeakSub.caccioppoli (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω) (hu : IsNonlocalWeakSub s Ω K f u)
    {R₀ : ℝ} {x₀ : E} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr : ball x₀ r ⊆ Ω) (hrR : r ≤ R₀)
    (k : ℝ) :
    gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ + fdgGoodTerm s u k x₀ ρ ≤
      ENNReal.ofReal (caccioppoliConst d s lam Lam A R₀) *
          (ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) *
              (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
            ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
              (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
                fractionalTail d s (fun y ↦ max (u y - k) 0) x₀ r) +
        ENNReal.ofReal (4 / lam) *
          ∫⁻ x in ball x₀ r, ENNReal.ofReal (f x * max (u x - k) 0) := by
  have hlam := hK.lam_pos
  have hLam : 0 ≤ Lam := hlam.le.trans (hK.le hd)
  have h := (hu.caccioppoli_aux hd hs hs1 hK hΩ hρ hρr hr k).trans (add_le_add_left
    (caccioppoli_terms_le hs.le hs1 hlam hLam hK.drift_nonneg hρ hρr hrR _ x₀ _ _) _)
  have hinv : ∀ X : ℝ≥0∞, ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (lam / 2) * X) = X := fun X ↦
    by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show 2 / lam * (lam / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  have hfour : ENNReal.ofReal (2 / lam) * 2 = ENNReal.ofReal (4 / lam) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h2 := mul_le_mul_right h (ENNReal.ofReal (2 / lam))
  rwa [hinv, mul_add, hinv, ← mul_assoc _ 2, hfour] at h2

/-- **Weak subsolutions are in the fractional De Giorgi class** `DG⁺`: this is the class to which
the local boundedness and Hölder theorems of `Nonlocal/Energy/Class.lean` apply. -/
theorem IsNonlocalWeakSub.memFDGPlus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsNonlocalKernel s lam Lam A K) {z : E} {R R₀ : ℝ} (hR : R ≤ R₀)
    (hu : IsNonlocalWeakSub s (ball z R) K 0 u) :
    MemFDGPlus s (caccioppoliConst d s lam Lam A R₀) (ball z R) u := by
  intro x₀ r hr ρ hρ hρr k
  have hrR : r ≤ R := radius_le_of_ball_subset (d := ⟨d, hd⟩)
    (pos_of_mem_ball (hr (mem_ball_self (hρ.trans hρr)))) hr
  simpa using hu.caccioppoli hd hs hs1 hK isOpen_ball hρ hρr hr (hrR.trans hR) k

end EllipticRegularity
