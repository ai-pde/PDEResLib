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
  refine ⟨∫ y in Ioo a b, q y * ψ₀ y, ?_⟩
  set k : ℝ := ∫ y in Ioo a b, q y * ψ₀ y with hk
  -- `q · ψ` is integrable on `(a,b)` for bounded continuous `ψ`
  have hqmul : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      IntegrableOn (fun x ↦ q x * ψ x) (Ioo a b) := by
    intro ψ hψ hψc
    obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
    have := Integrable.bdd_mul hq hψ.aestronglyMeasurable (Eventually.of_forall hC)
    exact this.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  -- `∫ ψ (q − k) = 0` for every test function `ψ`
  have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, ψ x • (q x - k) = 0 := by
    intro ψ hψ hψc hψsupp
    set I : ℝ := ∫ y, ψ y with hI
    set φ : ℝ → ℝ := fun x ↦ ψ x - I * ψ₀ x with hφ
    have hφs : ContDiff ℝ ∞ φ := hψ.sub (contDiff_const.mul hψ₀s)
    have hψ₀c' : HasCompactSupport fun x ↦ I * ψ₀ x := hψ₀c.mul_left
    have hφc : HasCompactSupport φ := hψc.sub hψ₀c'
    have hφsupp : tsupport φ ⊆ Ioo a b := by
      have hsub : Function.support φ ⊆ tsupport ψ ∪ tsupport ψ₀ := by
        intro x hx
        by_contra hnot
        rw [mem_union, not_or] at hnot
        have h1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
        have h2 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport hnot.2
        apply hx
        simp [hφ, h1, h2]
      have hcl : IsClosed (tsupport ψ ∪ tsupport ψ₀) :=
        (isClosed_tsupport _).union (isClosed_tsupport _)
      exact (closure_minimal hsub hcl).trans (union_subset hψsupp hψ₀supp)
    have hψint : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hψ₀int : Integrable ψ₀ := hψ₀s.continuous.integrable_of_hasCompactSupport hψ₀c
    have hφ0 : ∫ x, φ x = 0 := by
      simp only [hφ]
      rw [integral_sub hψint (hψ₀int.const_mul I), integral_const_mul, hψ₀1]
      ring
    obtain ⟨χ, hχs, hχc, hχsupp, hχd⟩ := exists_primitive_of_tsupport_subset hφs hφc hφsupp hφ0
    have hχ := h χ hχs hχc hχsupp
    rw [hχd] at hχ
    have hqψ := hqmul ψ hψ.continuous hψc
    have hqψ₀ := hqmul ψ₀ hψ₀s.continuous hψ₀c
    have hexp : (fun x ↦ q x * φ x) = fun x ↦ q x * ψ x - I * (q x * ψ₀ x) := by
      funext x; simp only [hφ]; ring
    rw [hexp, integral_sub hqψ (hqψ₀.const_mul I), integral_const_mul] at hχ
    -- `ψ` vanishes off `(a,b)`
    have hψ0 : ∀ x, x ∉ Ioo a b → ψ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hψsupp h')
    have hI' : ∫ y in Ioo a b, ψ y = I := by
      rw [hI]; exact setIntegral_eq_integral_of_forall_compl_eq_zero hψ0
    have hwhole : ∫ x, ψ x • (q x - k) = ∫ x in Ioo a b, ψ x • (q x - k) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hψ0 x hx, zero_smul]).symm
    rw [hwhole]
    have hexp2 : (fun x ↦ ψ x • (q x - k)) = fun x ↦ q x * ψ x - k * ψ x := by
      funext x; simp only [smul_eq_mul]; ring
    rw [hexp2, integral_sub hqψ (hψint.integrableOn.const_mul k), integral_const_mul, hI']
    linarith
  have hloc : LocallyIntegrableOn (fun x ↦ q x - k) (Ioo a b) volume := by
    refine (hq.sub ?_).locallyIntegrableOn
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with x hx hxI
  linarith [hx hxI]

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
