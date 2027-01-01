import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.DuBoisReymond1D
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The du Bois-Reymond lemma on an interval

If `q` is integrable on `(a,b)` and `∫_a^b q φ' = 0` for every `φ ∈ C_c^∞((a,b))`, then `q` is a.e.
equal to a constant on `(a,b)`
(`DuBoisReymond.ae_eq_const_of_integral_mul_deriv_eq_zero_of_integrableOn`). For continuous `q`
the equality holds everywhere on `(a,b)` (`DuBoisReymond.eq_const_of_integral_mul_deriv_eq_zero`);
this is the form of the fundamental lemma of the calculus of variations needed to pass from the
weak Euler–Lagrange equation `∫ L_p(u') φ' = 0` to `L_p(u') = const`.

The proof is the classical one: with `ψ₀ ∈ C_c^∞((a,b))`, `∫ ψ₀ = 1`, and `k = ∫ q ψ₀`, every
`ψ ∈ C_c^∞((a,b))` satisfies `ψ − (∫ψ) ψ₀ = χ'` for some `χ ∈ C_c^∞((a,b))`, whence
`∫ (q − k) ψ = 0`; the fundamental lemma of the calculus of variations for locally integrable
functions (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) gives `q = k` a.e.

This is the scalar core of the identification of a function with an `L¹` weak derivative with
the primitive of that derivative (Evans §5.9.2), used for the energy identity of weak parabolic
solutions.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace DuBoisReymond

/-- **du Bois-Reymond lemma, `L¹` version**: if `q` is integrable on `(a,b)` and
`∫_a^b q φ' = 0` for every `φ ∈ C_c^∞((a,b))`, then `q` is a.e. constant on `(a,b)`. -/
theorem ae_eq_const_of_integral_mul_deriv_eq_zero_of_integrableOn {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo a b))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, q x * deriv φ x = 0) :
    ∃ k : ℝ, ∀ᵐ x ∂(volume.restrict (Ioo a b)), q x = k := by
  obtain ⟨ψ₀, hψ₀s, hψ₀c, hψ₀supp, -, hψ₀1⟩ := exists_testFunction_integral_one hab
  -- we extend `q` by zero
  set Q := (Ioo a b).indicator q with hQdef
  have hQ : Integrable Q := hq.integrable_indicator measurableSet_Ioo
  have hQmul {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
      Integrable fun x ↦ Q x * ψ x :=
    have ⟨_, hC⟩ := hψ.bounded_above_of_compact_support hψc
    hQ.mul_bdd hψ.aestronglyMeasurable (.of_forall hC)
  have hψ₀i := hψ₀s.continuous.integrable_of_hasCompactSupport (μ := volume) hψ₀c
  set k := ∫ y, Q y * ψ₀ y
  have key (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψsupp : tsupport ψ ⊆ Ioo a b) : ∫ x, ψ x • (Q x - k) = 0 := by
    have hψi := hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hψc
    -- `ψ − (∫ ψ) ψ₀` is the derivative of a test function
    obtain ⟨χ, hχs, hχc, hχsupp, hχd⟩ := exists_primitive_of_tsupport_subset
      (φ := fun x ↦ ψ x - (∫ y, ψ y) * ψ₀ x) (a := a) (b := b)
      (hψ.sub (contDiff_const.mul hψ₀s)) (hψc.sub hψ₀c.mul_left)
      ((closure_mono (Function.support_sub _ _)).trans <| closure_union.trans_subset <|
        union_subset hψsupp (tsupport_mul_subset_right.trans hψ₀supp))
      (by rw [integral_sub hψi (hψ₀i.const_mul _), integral_const_mul, hψ₀1, mul_one, sub_self])
    have hχ := h χ hχs hχc hχsupp
    rw [hχd, ← integral_indicator measurableSet_Ioo] at hχ
    simp_rw [indicator_mul_left, ← hQdef, mul_sub, mul_left_comm (Q _)] at hχ
    rw [integral_sub (hQmul hψ.continuous hψc) ((hQmul hψ₀s.continuous hψ₀c).const_mul _),
      integral_const_mul] at hχ
    simp_rw [smul_eq_mul, mul_sub, mul_comm (ψ _) (Q _)]
    rw [integral_sub (hQmul hψ.continuous hψc) (hψi.mul_const k), integral_mul_const, hχ]
  refine ⟨k, (ae_restrict_iff' measurableSet_Ioo).2 ?_⟩
  filter_upwards [isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hQ.locallyIntegrable.sub (locallyIntegrable_const k) |>.locallyIntegrableOn _) key]
    with x hx hxI
  simpa [hQdef, hxI, sub_eq_zero] using hx hxI

/-- **du Bois-Reymond lemma**: if `q` is continuous and `∫ q φ' = 0` for every
`φ ∈ C_c^∞((a,b))`, then `q` is constant on `(a,b)`. -/
theorem eq_const_of_integral_mul_deriv_eq_zero {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : Continuous q)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x, q x * deriv φ x = 0) :
    ∃ k : ℝ, ∀ x ∈ Ioo a b, q x = k := by
  obtain ⟨k, hk⟩ := ae_eq_const_of_integral_mul_deriv_eq_zero_of_integrableOn hab
    (hq.integrableOn_Icc.mono_set Ioo_subset_Icc_self) fun φ hφ hc hs ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h φ hφ hc hs]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hs (tsupport_deriv_subset h')), mul_zero]
  exact ⟨k, Measure.eqOn_Ioo_of_ae_eq volume hk hq.continuousOn continuousOn_const⟩

end DuBoisReymond
