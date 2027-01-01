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
  set c := 1 / 2 * ∫ x, I x ∂μ with hc
  set J := ∫⁻ x, ENNReal.ofReal (-I x) ∂μ
  have hJ : J ≠ ⊤ := hI.neg.lintegral_lt_top.ne
  have h1 : ∫⁻ x, ENNReal.ofReal (I x) ∂μ + 2 * ENNReal.ofReal (-c) =
      J + 2 * ENNReal.ofReal c := by
    have e := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI
    have hI' : ∫⁻ x, ENNReal.ofReal (I x) ∂μ ≠ ⊤ := hI.lintegral_lt_top.ne
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add hI' (by finiteness), ENNReal.toReal_add hJ (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal',
      ENNReal.toReal_ofNat]
    have h2 : max c 0 - max (-c) 0 = c := by
      rcases le_total c 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    linarith
  refine (ENNReal.add_le_add_iff_left hJ).1 ?_
  calc J + (∫⁻ x, ENNReal.ofReal (P x) ∂μ + 2 * ENNReal.ofReal (-c))
      = ∫⁻ x, (ENNReal.ofReal (-I x) + ENNReal.ofReal (P x)) ∂μ + 2 * ENNReal.ofReal (-c) := by
        have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (-I x)) μ :=
          hI.neg.aemeasurable.ennreal_ofReal
        rw [lintegral_add_left' hm, add_assoc]
    _ ≤ ∫⁻ x, (ENNReal.ofReal (I x) + ENNReal.ofReal (N x)) ∂μ + 2 * ENNReal.ofReal (-c) := by
        gcongr ?_ + _
        refine lintegral_mono_ae ?_
        filter_upwards [hP] with x hx
        rcases le_total (I x) 0 with h | h
        · rw [ENNReal.ofReal_of_nonpos h, zero_add]
          rw [← ENNReal.ofReal_add (by linarith) (hP0 x)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [ENNReal.ofReal_of_nonpos (by linarith : -I x ≤ 0), zero_add]
          exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_add_le
    _ = (∫⁻ x, ENNReal.ofReal (I x) ∂μ + 2 * ENNReal.ofReal (-c)) +
          ∫⁻ x, ENNReal.ofReal (N x) ∂μ := by
        rw [lintegral_add_left' hI.aemeasurable.ennreal_ofReal _, add_right_comm]
    _ = _ := by
        rw [h1, add_assoc, add_comm (2 * ENNReal.ofReal c)]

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
  refine ⟨fun x ↦ max 0 (min 1 ((ρ' - dist x x₀) * (ρ' - ρ)⁻¹)), ?_, fun x ↦ le_max_left _ _,
    fun x ↦ max_le zero_le_one (min_le_left _ _), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).const_min 1 |>.const_max 0
    rw [Real.coe_toNNReal _ (inv_pos.2 hp).le, Real.dist_eq, ← sub_mul, abs_mul,
      abs_of_pos (inv_pos.2 hp), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hp).le
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le x y x₀
  · have : 1 ≤ (ρ' - dist x x₀) * (ρ' - ρ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hp]
      linarith [mem_ball.1 hx]
    simp [min_eq_left this]
  · have : (ρ' - dist x x₀) * (ρ' - ρ)⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 (mt mem_ball.2 hx)])
        (inv_pos.2 hp).le
    exact max_eq_left ((min_le_right _ _).trans this)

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
    rcases le_total t k with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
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
  have hLam : 0 ≤ Lam := hlam.le.trans hL
  have hR := caccioppoliRight_nonneg (s := s) (K := K) (u := u) (η := η) hlam.le hLam k B B' z
  have hR' := caccioppoliRight_nonneg (s := s) (K := K) (u := u) (η := η) hlam.le hLam k B B'
    z.swap
  rw [nonlocalIntegrand_cutoff_eq, caccioppoliLeft]
  set κ := ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) with hκdef
  have hκ : 0 ≤ κ := by positivity
  have ha : 0 ≤ max (u z.1 - k) 0 := le_max_right _ _
  have hb : 0 ≤ max (u z.2 - k) 0 := le_max_right _ _
  have m1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ η z.1 ^ 2 * max (u z.1 - k) 0 *
    max (k - u z.2) 0 from mul_nonneg (mul_nonneg (sq_nonneg _) ha) (le_max_right _ _))
  have m2 := mul_le_mul_of_nonneg_left h1' (show 0 ≤ η z.2 ^ 2 * max (u z.2 - k) 0 *
    max (k - u z.1) 0 from mul_nonneg (mul_nonneg (sq_nonneg _) hb) (le_max_right _ _))
  suffices h : lam / 2 * κ * (η z.1 * max (u z.1 - k) 0 - η z.2 * max (u z.2 - k) 0) ^ 2 ≤
      (max (u z.1 - k) 0 - max (u z.2 - k) 0) *
        (η z.1 ^ 2 * max (u z.1 - k) 0 * K z.1 z.2 -
          η z.2 ^ 2 * max (u z.2 - k) 0 * K z.2 z.1) +
      (caccioppoliRight s lam Lam K u η k B B' z +
        caccioppoliRight s lam Lam K u η k B B' z.swap) by linarith
  by_cases hB : z.1 ∈ B ∧ z.2 ∈ B
  · have hswap : kernelDrift s K z.swap = kernelDrift s K z := by
      simp only [kernelDrift, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2]
      ring
    have e1 : caccioppoliRight s lam Lam K u η k B B' z = max (u z.1 - k) 0 ^ 2 *
        (Lam * κ * (η z.1 - η z.2) ^ 2 + kernelDrift s K z / lam) := by
      rw [caccioppoliRight, indicator_of_mem (show z ∈ B ×ˢ B from hB),
        indicator_of_notMem (show z ∉ B' ×ˢ Bᶜ from fun h ↦ h.2 hB.2), add_zero]
    have e2 : caccioppoliRight s lam Lam K u η k B B' z.swap = max (u z.2 - k) 0 ^ 2 *
        (Lam * κ * (η z.1 - η z.2) ^ 2 + kernelDrift s K z / lam) := by
      rw [caccioppoliRight, indicator_of_mem (show z.swap ∈ B ×ˢ B from hB.symm),
        indicator_of_notMem (show z.swap ∉ B' ×ˢ Bᶜ from fun h ↦ h.2 hB.1), add_zero, hswap]
      simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2, ← hκdef]
      ring
    rw [e1, e2, ← add_mul]
    exact mul_sq_sub_le_cutoff hlam hκ h1 h1' h2 h2' (kernelDrift_nonneg s K z)
      (sq_sub_eq_kernelDrift_mul s K z).le hL ha hb (hη0 _) (hη1 _) (hη0 _) (hη1 _)
  by_cases hz1 : z.1 ∈ B'
  · have hz2 : z.2 ∉ B := fun h ↦ hB ⟨hBB' hz1, h⟩
    have e1 : caccioppoliRight s lam Lam K u η k B B' z =
        Lam * (max (u z.1 - k) 0 * (max (u z.2 - k) 0 * κ)) := by
      rw [caccioppoliRight, indicator_of_notMem (show z ∉ B ×ˢ B from fun h ↦ hz2 h.2),
        indicator_of_mem (show z ∈ B' ×ˢ Bᶜ from ⟨hz1, hz2⟩), zero_add]
    have h := sq_le_cutoff_far hlam.le hκ h1 h2 ha hb (hη0 z.1) (hη1 z.1)
    rw [hη _ fun h ↦ hz2 (hBB' h), e1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]
    linarith
  by_cases hz2 : z.2 ∈ B'
  · have hz1' : z.1 ∉ B := fun h ↦ hB ⟨h, hBB' hz2⟩
    have e2 : caccioppoliRight s lam Lam K u η k B B' z.swap =
        Lam * (max (u z.2 - k) 0 * (max (u z.1 - k) 0 * κ)) := by
      rw [caccioppoliRight, indicator_of_notMem (show z.swap ∉ B ×ˢ B from fun h ↦ hz1' h.2),
        indicator_of_mem (show z.swap ∈ B' ×ˢ Bᶜ from ⟨hz2, hz1'⟩), zero_add]
      simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2, ← hκdef]
    have h := sq_le_cutoff_far hlam.le hκ h1' h2' hb ha (hη0 z.2) (hη1 z.2)
    rw [hη _ hz1, e2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub,
      neg_sq]
    linarith
  · rw [hη _ hz1, hη _ hz2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      mul_zero, zero_add]
    exact add_nonneg hR hR'

/-! ### The integrals of the two sides -/

/-- The left side controls the energy of `(u − k)₊` and the good term on the ball where
`η = 1`. -/
theorem gagliardoBall_add_fdgGoodTerm_le (hu : AEStronglyMeasurable u volume) (hlam : 0 ≤ lam)
    {x₀ : E} {ρ : ℝ} (hη : ∀ x ∈ ball x₀ ρ, η x = 1) (k : ℝ) :
    ENNReal.ofReal (lam / 2) * (gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ +
        fdgGoodTerm s u k x₀ ρ) ≤
      ∫⁻ z, ENNReal.ofReal (caccioppoliLeft s lam u η k z) ∂(volume.prod volume) := by
  set g₁ : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    ((max (u z.1 - k) 0 - max (u z.2 - k) 0) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
  set g₂ : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (u z.1 - k) 0) *
    ENNReal.ofReal (max (k - u z.2) 0 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
  have hκ : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by fun_prop
  have hu1 : AEMeasurable (fun z : E × E ↦ u z.1) (volume.prod volume) := hu.comp_fst.aemeasurable
  have hu2 : AEMeasurable (fun z : E × E ↦ u z.2) (volume.prod volume) := hu.comp_snd.aemeasurable
  have hg₁ : AEMeasurable g₁ (volume.prod volume) :=
    ((((hu1.sub_const k).max aemeasurable_const).sub ((hu2.sub_const k).max
      aemeasurable_const)).pow_const 2).mul hκ.aemeasurable |>.ennreal_ofReal
  have hg₂ : AEMeasurable g₂ (volume.prod volume) :=
    ((hu1.sub_const k).max aemeasurable_const).ennreal_ofReal.mul
      (((hu2.const_sub k).max aemeasurable_const).mul hκ.aemeasurable).ennreal_ofReal
  have e₁ : gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ =
      ∫⁻ z, (ball x₀ ρ ×ˢ ball x₀ ρ).indicator g₁ z ∂(volume.prod volume) := by
    rw [lintegral_indicator (measurableSet_ball.prod measurableSet_ball), ← Measure.prod_restrict,
      lintegral_prod _ (hg₁.mono_measure (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self))]
    rfl
  have e₂ : fdgGoodTerm s u k x₀ ρ =
      ∫⁻ z, (ball x₀ ρ ×ˢ univ).indicator g₂ z ∂(volume.prod volume) := by
    rw [lintegral_indicator (measurableSet_ball.prod MeasurableSet.univ), ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod _ (hg₂.mono_measure (Measure.prod_mono
        Measure.restrict_le_self le_rfl))]
    simp only [g₂, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [e₁, e₂, ← lintegral_add_left' (hg₁.indicator (measurableSet_ball.prod measurableSet_ball)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  have ha : 0 ≤ max (u z.1 - k) 0 := le_max_right _ _
  have hb : 0 ≤ max (u z.2 - k) 0 := le_max_right _ _
  have ha' : 0 ≤ max (k - u z.1) 0 := le_max_right _ _
  have hb' : 0 ≤ max (k - u z.2) 0 := le_max_right _ _
  have h1 : (ball x₀ ρ ×ˢ ball x₀ ρ).indicator g₁ z ≤ ENNReal.ofReal
      (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
        (η z.1 * max (u z.1 - k) 0 - η z.2 * max (u z.2 - k) 0) ^ 2) := by
    by_cases hz : z ∈ ball x₀ ρ ×ˢ ball x₀ ρ
    · rw [indicator_of_mem hz, hη _ hz.1, hη _ hz.2, one_mul, one_mul, mul_comm]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have h2 : (ball x₀ ρ ×ˢ univ).indicator g₂ z ≤ ENNReal.ofReal
      (2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
        (η z.1 ^ 2 * max (u z.1 - k) 0 * max (k - u z.2) 0 +
          η z.2 ^ 2 * max (u z.2 - k) 0 * max (k - u z.1) 0)) := by
    by_cases hz : z ∈ ball x₀ ρ ×ˢ (univ : Set E)
    · rw [indicator_of_mem hz, hη _ hz.1]
      simp only [g₂]
      rw [← ENNReal.ofReal_mul ha]
      refine ENNReal.ofReal_le_ofReal ?_
      have n1 : 0 ≤ max (u z.1 - k) 0 * max (k - u z.2) 0 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by
        positivity
      have n2 : 0 ≤ η z.2 ^ 2 * max (u z.2 - k) 0 * max (k - u z.1) 0 *
        ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by positivity
      linarith
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine (mul_le_mul' le_rfl (add_le_add h1 h2)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [caccioppoliLeft]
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
  set b : ℝ := 2 - d - 2 * s
  have hpt (y : E) : ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * ‖y - x‖ₑ ^ b := by
    have h1 : (η x - η y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      have := hη.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm] at this
      gcongr
    have h2 : ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2 ≤ L ^ 2 * ‖y - x‖ ^ b := by
      rcases eq_or_ne x y with rfl | hxy
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
      · have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        calc _ ≤ ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (L ^ 2 * ‖x - y‖ ^ 2) := by gcongr
          _ = L ^ 2 * ‖y - x‖ ^ b := by
            rw [norm_sub_rev y x, mul_left_comm, ← Real.rpow_natCast ‖x - y‖ 2,
              ← Real.rpow_add hn]
            congr 2
            push_cast
            ring
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (ofReal_norm_rpow_le_enorm_rpow _ _)
  have hsub : ball x₀ r ⊆ ball x (2 * r) := fun y hy ↦ by
    rw [mem_ball] at *
    linarith [dist_triangle_right y x x₀]
  calc _ ≤ ∫⁻ y in ball x (2 * r), ENNReal.ofReal (L ^ 2) * ‖y - x‖ₑ ^ b :=
        (lintegral_mono fun y ↦ hpt y).trans (lintegral_mono_set hsub)
    _ = ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (d * (2 * r) ^ (2 - 2 * s) / (2 - 2 * s)) *
          volume (ball (0 : E) 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_ball_norm_sub (μ := volume) (fun h : E ↦ ‖h‖ₑ ^ b) x (2 * r),
          lintegral_ball_norm_rpow volume
            (by rw [finrank_euclideanSpace_fin]; simp only [b]; linarith) (by positivity),
          finrank_euclideanSpace_fin, show (d : ℝ) + b = 2 - 2 * s by
            simp only [b]; ring]
    _ = _ := by
        rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), cutoffConst,
          Real.mul_rpow two_pos.le hr.le]
        congr 1
        ring

/-- The right terms are measurable. -/
theorem aemeasurable_caccioppoliRight (hK : Measurable (Function.uncurry K))
    (hu : AEStronglyMeasurable u volume) (hη : Measurable η) (k : ℝ) (x₀ : E) (r r' : ℝ) :
    AEMeasurable (caccioppoliRight s lam Lam K u η k (ball x₀ r) (ball x₀ r'))
      (volume.prod volume) := by
  have hκ : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by fun_prop
  have h1 : Measurable fun z : E × E ↦ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 - η z.2) ^ 2 + kernelDrift s K z / lam :=
    (by fun_prop : Measurable fun z : E × E ↦ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 - η z.2) ^ 2).add ((measurable_kernelDrift hK s).div_const lam)
  have ha1 := (hu.comp_fst (ν := (volume : Measure E))).aemeasurable.sub_const k |>.max
    (aemeasurable_const (b := (0 : ℝ)))
  have ha2 := (hu.comp_snd (μ := (volume : Measure E))).aemeasurable.sub_const k |>.max
    (aemeasurable_const (b := (0 : ℝ)))
  exact (((ha1.pow_const 2).mul h1.aemeasurable).indicator
    (measurableSet_ball.prod measurableSet_ball)).add
      (((ha1.mul (ha2.mul hκ.aemeasurable)).const_mul Lam).indicator
        (measurableSet_ball.prod measurableSet_ball.compl))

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
  have hr : 0 < r := hρ.trans hρr
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  have hlam := hK.lam_pos
  have ha (x : E) : 0 ≤ max (u x - k) 0 := le_max_right _ _
  have hD := kernelDrift_nonneg s K
  set g₁ : E × E → ℝ := fun z ↦ max (u z.1 - k) 0 ^ 2 *
    (Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (η z.1 - η z.2) ^ 2 + kernelDrift s K z / lam)
  set g₂ : E × E → ℝ := fun z ↦ Lam * (max (u z.1 - k) 0 *
    (max (u z.2 - k) 0 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))))
  have hg₁ : ∀ z, 0 ≤ g₁ z := fun z ↦ by have := hD z; positivity
  have hg₂ : ∀ z, 0 ≤ g₂ z := fun z ↦ by have := ha z.1; have := ha z.2; positivity
  have near : ∫⁻ z, ENNReal.ofReal ((ball x₀ r ×ˢ ball x₀ r).indicator g₁ z)
      ∂(volume.prod volume) ≤
        ENNReal.ofReal (Lam * (L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) + A / lam) *
          (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) := by
    have e : ∀ z, ENNReal.ofReal ((ball x₀ r ×ˢ ball x₀ r).indicator g₁ z) =
        (ball x₀ r ×ˢ ball x₀ r).indicator (fun z ↦ ENNReal.ofReal (g₁ z)) z := fun z ↦ by
      by_cases hz : z ∈ ball x₀ r ×ˢ ball x₀ r <;> simp [hz]
    simp only [e]
    rw [lintegral_indicator (measurableSet_ball.prod measurableSet_ball), ← Measure.prod_restrict]
    refine (lintegral_prod_le _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hK.drift] with x hx hdr
    simp only [g₁, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    calc ∫⁻ y in ball x₀ r, ENNReal.ofReal (Lam * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) *
            (η x - η y) ^ 2 + kernelDrift s K (x, y) / lam)
        ≤ ∫⁻ y in ball x₀ r, (ENNReal.ofReal Lam *
              ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2) +
            ENNReal.ofReal (kernelDrift s K (x, y)) * ENNReal.ofReal lam⁻¹) := by
          refine lintegral_mono fun y ↦ ?_
          rw [← ENNReal.ofReal_mul hLam, ← ENNReal.ofReal_mul (hD _), ← div_eq_mul_inv, mul_assoc]
          exact ENNReal.ofReal_add_le
      _ = ENNReal.ofReal Lam * (∫⁻ y in ball x₀ r,
              ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * (η x - η y) ^ 2)) +
            (∫⁻ y in ball x₀ r, ENNReal.ofReal (kernelDrift s K (x, y))) *
              ENNReal.ofReal lam⁻¹ := by
          have hηm := hη.continuous.measurable
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Lam * ENNReal.ofReal (L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))) +
            ENNReal.ofReal A * ENNReal.ofReal lam⁻¹ := by
          gcongr
          · exact lintegral_sq_sub_cutoff_le hd hs1 hη hr hx
          · exact (setLIntegral_le_lintegral _ _).trans hdr
      _ = _ := by
          have := cutoffConst_nonneg (d := d) hs1
          have := hK.drift_nonneg
          rw [← ENNReal.ofReal_mul hLam, ← ENNReal.ofReal_mul hK.drift_nonneg,
            ← ENNReal.ofReal_add (by positivity) (by positivity), div_eq_mul_inv]
  have far : ∫⁻ z, ENNReal.ofReal ((ball x₀ ((r + ρ) / 2) ×ˢ (ball x₀ r)ᶜ).indicator g₂ z)
      ∂(volume.prod volume) ≤ ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
          ((∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
            tailIntegral d s (fun y ↦ max (u y - k) 0) x₀ r) := by
    have e : ∀ z, ENNReal.ofReal ((ball x₀ ((r + ρ) / 2) ×ˢ (ball x₀ r)ᶜ).indicator g₂ z) =
        (ball x₀ ((r + ρ) / 2) ×ˢ (ball x₀ r)ᶜ).indicator (fun z ↦ ENNReal.ofReal (g₂ z)) z :=
      fun z ↦ by by_cases hz : z ∈ ball x₀ ((r + ρ) / 2) ×ˢ (ball x₀ r)ᶜ <;> simp [hz]
    simp only [e]
    rw [lintegral_indicator (measurableSet_ball.prod measurableSet_ball.compl),
      ← Measure.prod_restrict]
    refine (lintegral_prod_le _).trans ?_
    have hpt : ∀ x ∈ ball x₀ ((r + ρ) / 2), ∀ y ∈ (ball x₀ r)ᶜ, ENNReal.ofReal (g₂ (x, y)) ≤
        ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
          ENNReal.ofReal (max (u x - k) 0) * (‖max (u y - k) 0‖ₑ *
            ENNReal.ofReal (‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)))) := by
      intro x hx y hy
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ha y), ← ENNReal.ofReal_mul (ha y),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by have := ha x; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy' : r ≤ ‖y - x₀‖ := by simpa [dist_eq_norm] using hy
      have hx' : ‖x - x₀‖ < (r + ρ) / 2 := by simpa [dist_eq_norm] using hx
      have h1 : (r - ρ) / (2 * r) * ‖y - x₀‖ ≤ ‖x - y‖ := by
        have h2 : ‖y - x₀‖ - ‖x - x₀‖ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le (y - x₀) (x - x₀)
          rwa [sub_sub_sub_cancel_right, norm_sub_rev y x] at this
        have h3 : (r - ρ) / (2 * r) * ‖y - x₀‖ =
            ‖y - x₀‖ - (r + ρ) / 2 * (‖y - x₀‖ / r) := by field_simp; ring
        have h4 : 1 ≤ ‖y - x₀‖ / r := (one_le_div hr).2 hy'
        nlinarith
      have h5 : ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤
          (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s)) := by
        have hy0 : 0 < ‖y - x₀‖ := hr.trans_le hy'
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1
          (by linarith [d.cast_nonneg (α := ℝ)])).trans (le_of_eq ?_)
        rw [Real.mul_rpow (by positivity) hy0.le, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), inv_div]
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Lam * max (u x - k) 0 * max (u y - k) 0 from
        mul_nonneg (mul_nonneg hLam (ha x)) (ha y))
      simp only [g₂]
      linarith
    calc _ ≤ ∫⁻ x in ball x₀ ((r + ρ) / 2),
          ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (max (u x - k) 0) *
              tailIntegral d s (fun y ↦ max (u y - k) 0) x₀ r := by
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          refine (setLIntegral_mono' measurableSet_ball.compl (hpt x hx)).trans (le_of_eq ?_)
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top), tailIntegral]
      _ ≤ ∫⁻ x in ball x₀ r,
          ENNReal.ofReal (Lam * (2 * r / (r - ρ)) ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (max (u x - k) 0) *
              tailIntegral d s (fun y ↦ max (u y - k) 0) x₀ r :=
          lintegral_mono_set (ball_subset_ball (by linarith))
      _ = _ := by
          have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (max (u x - k) 0))
              (volume.restrict (ball x₀ r)) :=
            ((hu.aemeasurable.sub_const k).max aemeasurable_const).ennreal_ofReal.restrict
          rw [lintegral_mul_const'' _ (hm.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_add_le).trans ?_
  refine (lintegral_add_left' ?_ _).trans_le (add_le_add near far)
  refine (AEMeasurable.indicator ?_ (measurableSet_ball.prod measurableSet_ball)).ennreal_ofReal
  have hηm := hη.continuous.measurable
  have h1 : Measurable fun z : E × E ↦ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 - η z.2) ^ 2 + kernelDrift s K z / lam :=
    (by fun_prop : Measurable fun z : E × E ↦ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) *
      (η z.1 - η z.2) ^ 2).add ((measurable_kernelDrift hK.measurable s).div_const lam)
  exact (((hu.comp_fst.aemeasurable.sub_const k).max aemeasurable_const).pow_const 2).mul
    h1.aemeasurable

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
    have e3 : A / lam ≤ A * R₀ ^ (2 * s) / lam * q := by
      calc A / lam = A / lam * 1 := (mul_one _).symm
        _ ≤ A / lam * (R₀ ^ (2 * s) * q) := by gcongr
        _ = _ := by ring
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
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrR : r ≤ R := by
    have hr0 := hρ.trans hρr
    have hR0 := pos_of_mem_ball (hr (mem_ball_self hr0))
    have h := Metric.diam_mono hr isBounded_ball
    rw [Metric.diam_ball_eq _ hr0.le, Metric.diam_ball_eq _ hR0.le] at h
    linarith
  simpa using hu.caccioppoli hd hs hs1 hK isOpen_ball hρ hρr hr (hrR.trans hR) k

end EllipticRegularity
