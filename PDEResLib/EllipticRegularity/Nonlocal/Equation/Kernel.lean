import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Kernels of nonlocal operators of order `2s`

The operator is `L_K u(x) = p.v. ∫ (u(x) − u(y)) K(x, y) dy` on `EuclideanSpace ℝ (Fin d)`.

## Main definitions

* `IsNonlocalKernel s lam Lam A K`: the measurable kernel `K` satisfies
  `lam |x − y|^{−d−2s} ≤ K(x, y) ≤ Lam |x − y|^{−d−2s}` for almost every `(x, y)`, and its
  antisymmetric part is controlled by the symmetric one:
  `∫ (K(x, y) − K(y, x))² |x − y|^{d+2s} dy ≤ A` for almost every `x`.

## Main results

* `IsNonlocalKernel.of_symm`: a symmetric kernel with the two-sided bound satisfies the condition
  with `A = 0`.
* `IsNonlocalKernel.transpose`: the kernel `K(y, x)` of the adjoint operator is of the same class.
* `mul_sq_sub_le_cutoff`: the algebraic inequality behind the Caccioppoli inequality.

## Implementation notes

No regularity of `K` in `x` is assumed. The condition on the antisymmetric part is that of
Felsinger–Kassmann–Voigt, *The Dirichlet problem for nonlocal operators* (Math. Z. 2015), with the
symmetric part replaced by the comparable power `|x − y|^{−d−2s}`. It is of lower order: under
`x ↦ r x` the constant `A` becomes `r^{2s} A`.

## References

* M. Felsinger, M. Kassmann, P. Voigt, *The Dirichlet problem for nonlocal operators*, Math. Z. 279
  (2015).
* M. Kassmann, M. Weidner, *Nonlocal operators related to nonsymmetric forms I: Hölder estimates*,
  Math. Ann. 393 (2025).
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Kernels of order `2s`** comparable to `|x − y|^{−d−2s}`, with antisymmetric part controlled by
the symmetric one. -/
structure IsNonlocalKernel (s lam Lam A : ℝ) (K : E → E → ℝ) : Prop where
  /-- The ellipticity constant is positive. -/
  lam_pos : 0 < lam
  /-- The constant of the antisymmetric part is nonnegative. -/
  drift_nonneg : 0 ≤ A
  /-- The kernel is measurable. -/
  measurable : Measurable (Function.uncurry K)
  /-- The lower bound. -/
  lower : ∀ᵐ z : E × E ∂volume.prod volume,
    lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ K z.1 z.2
  /-- The upper bound. -/
  upper : ∀ᵐ z : E × E ∂volume.prod volume,
    K z.1 z.2 ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
  /-- The bound for the antisymmetric part. -/
  drift : ∀ᵐ x : E, ∫⁻ y, ENNReal.ofReal ((K x y - K y x) ^ 2 * ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
    ENNReal.ofReal A

/-- In positive dimension the diagonal of `E × E` is a null set. -/
theorem ae_fst_ne_snd (hd : 0 < d) : ∀ᵐ z : E × E ∂volume.prod volume, z.1 ≠ z.2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    (.of_forall fun x ↦ ?_)
  filter_upwards [Measure.ae_ne volume x] with y hy using hy.symm

/-- Symmetric kernels comparable to `|x − y|^{−d−2s}` have no antisymmetric part. -/
theorem IsNonlocalKernel.of_symm (hd : 0 < d) {s lam Lam : ℝ} {K : E → E → ℝ} (hlam : 0 < lam)
    (hK : Measurable (Function.uncurry K)) (hsymm : ∀ x y, K x y = K y x)
    (hlower : ∀ x y, x ≠ y → lam * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ K x y)
    (hupper : ∀ x y, x ≠ y → K x y ≤ Lam * ‖x - y‖ ^ (-((d : ℝ) + 2 * s))) :
    IsNonlocalKernel s lam Lam 0 K where
  lam_pos := hlam
  drift_nonneg := le_rfl
  measurable := hK
  lower := (ae_fst_ne_snd hd).mono fun z hz ↦ hlower _ _ hz
  upper := (ae_fst_ne_snd hd).mono fun z hz ↦ hupper _ _ hz
  drift := .of_forall fun x ↦ by simp [hsymm x]

/-- The ellipticity constants are ordered. -/
theorem IsNonlocalKernel.le (hd : 0 < d) {s lam Lam A : ℝ} {K : E → E → ℝ}
    (h : IsNonlocalKernel s lam Lam A K) : lam ≤ Lam := by
  obtain ⟨z, h1, h2, h3⟩ := (h.lower.and (h.upper.and (ae_fst_ne_snd hd))).exists
  exact le_of_mul_le_mul_right (h1.trans h2)
    (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h3)) _)

/-- The transposed kernel is of the same class. -/
theorem IsNonlocalKernel.transpose {s lam Lam A : ℝ} {K : E → E → ℝ}
    (h : IsNonlocalKernel s lam Lam A K) : IsNonlocalKernel s lam Lam A fun x y ↦ K y x where
  lam_pos := h.lam_pos
  drift_nonneg := h.drift_nonneg
  measurable := h.measurable.comp measurable_swap
  lower := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.lower] with z hz
    simpa [norm_sub_rev] using hz
  upper := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.upper] with z hz
    simpa [norm_sub_rev] using hz
  drift := by
    filter_upwards [h.drift] with x hx
    refine le_of_eq_of_le (lintegral_congr fun y ↦ ?_) hx
    congr 2
    ring

/-- `(a − b)(η² a K − η'² b K')` in terms of `η a − η' b` and the parts of the kernel. -/
theorem cutoff_product_eq (a b η η' K K' : ℝ) :
    (a - b) * (η ^ 2 * a * K - η' ^ 2 * b * K') =
      (K + K') / 2 * ((η * a - η' * b) ^ 2 - a * b * (η - η') ^ 2) +
        (K - K') / 2 * ((η * a - η' * b) * (η * a + η' * b) -
          a * b * (η - η') * (η + η')) := by
  ring

/-- **The algebraic inequality of the Caccioppoli estimate**: for a kernel with
`lam k ≤ K, K' ≤ Lam k`, `(K − K')² ≤ T k`, nonnegative `a, b` and cutoffs `η, η' ∈ [0, 1]`,
`(lam/2) k (η a − η' b)² ≤ (a − b)(η² a K − η'² b K') + (a² + b²)(Lam k (η − η')² + T/lam)`. -/
theorem mul_sq_sub_le_cutoff {lam Lam k K K' T a b η η' : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (h1 : lam * k ≤ K) (h1' : lam * k ≤ K') (h2 : K ≤ Lam * k) (h2' : K' ≤ Lam * k)
    (hT : 0 ≤ T) (hD : (K - K') ^ 2 ≤ T * k) (hL : lam ≤ Lam) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hη' : 0 ≤ η') (hη1' : η' ≤ 1) :
    lam / 2 * k * (η * a - η' * b) ^ 2 ≤ (a - b) * (η ^ 2 * a * K - η' ^ 2 * b * K') +
      (a ^ 2 + b ^ 2) * (Lam * k * (η - η') ^ 2 + T / lam) := by
  have hLam : 0 < Lam := hlam.trans_le hL
  have young {c : ℝ} (hc : 0 < c) (x y : ℝ) :
      |(K - K') / 2 * (x * y)| ≤ c / 2 * k * x ^ 2 + T * y ^ 2 / (8 * c) := by
    have hU : 0 ≤ c / 2 * k * x ^ 2 := by positivity
    have hV : 0 ≤ T * y ^ 2 / (8 * c) := by positivity
    refine abs_le_of_sq_le_sq ?_ (add_nonneg hU hV)
    have hUV : c / 2 * k * x ^ 2 * (T * y ^ 2 / (8 * c)) = T * k * (x * y) ^ 2 / 16 := by
      field_simp
      ring
    have h := mul_le_mul_of_nonneg_right hD (sq_nonneg (x * y))
    nlinarith [sq_nonneg (c / 2 * k * x ^ 2 - T * y ^ 2 / (8 * c))]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hab2 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have e1 := (abs_le.mp (young hlam (η * a - η' * b) (η * a + η' * b))).1
  have e2 := mul_le_mul_of_nonneg_left
    (abs_le.mp (young hLam (η - η') (η + η'))).2 hab
  have e3 : lam * k * (η * a - η' * b) ^ 2 ≤ (K + K') / 2 * (η * a - η' * b) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e4 : (K + K') / 2 * (a * b * (η - η') ^ 2) ≤ Lam * k * (a * b * (η - η') ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e5 : T * (η * a + η' * b) ^ 2 / (8 * lam) ≤ (a ^ 2 + b ^ 2) * (T / lam) / 4 := by
    have h : (η * a + η' * b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      have h0 : η * a + η' * b ≤ a + b :=
        add_le_add (mul_le_of_le_one_left ha hη1) (mul_le_of_le_one_left hb hη1')
      nlinarith [pow_le_pow_left₀ (by positivity) h0 2]
    calc _ ≤ T * (2 * (a ^ 2 + b ^ 2)) / (8 * lam) := by gcongr
      _ = _ := by field_simp; ring
  have e6 : a * b * (T * (η + η') ^ 2 / (8 * Lam)) ≤ (a ^ 2 + b ^ 2) * (T / lam) / 4 := by
    have h : (η + η') ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ a * b * (T * 4 / (8 * lam)) := by gcongr
      _ = 2 * (a * b) * (T / lam) / 4 := by field_simp; ring
      _ ≤ _ := by gcongr
  have e7 : Lam * k * (a * b * (η - η') ^ 2) * 2 ≤
      (a ^ 2 + b ^ 2) * (Lam * k * (η - η') ^ 2) := by
    have := mul_le_mul_of_nonneg_right hab2 (show 0 ≤ Lam * k * (η - η') ^ 2 by positivity)
    linarith
  have e8 : 0 ≤ (a ^ 2 + b ^ 2) * (T / lam) := by positivity
  have e9 : 0 ≤ Lam * k * (a * b * (η - η') ^ 2) := by positivity
  rw [cutoff_product_eq]
  linarith

end EllipticRegularity
