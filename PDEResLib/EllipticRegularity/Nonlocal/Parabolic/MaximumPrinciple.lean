import PDEResLib.EllipticRegularity.Nonlocal.Equation.Dirichlet
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Testing
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# The maximum principle for parabolic nonlocal equations
 Let `u` satisfy `∂ₜu + L_{K(t)} u ≤ 0` in `(0, T) × Ω`, with `u ≤ 0` outside `Ω` and at the time
`0`. Then `u ≤ 0`. The kernels are measurable in time and need not be symmetric.

## Main results

* `HasParabolicEnergy.ae_nonpos`: the maximum principle.
* `neg_mul_integral_sq_le_nonlocalForm_max`: `−(2A/lam) ∫ u₊² ≤ E(u, u₊)`.
* `IsCompact.exists_lipschitz_cutoff`: Lipschitz cutoff functions in proper metric spaces.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A T : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
  {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Grönwall's inequality** for `G(t) ≤ c ∫₀ᵗ G`. -/
theorem nonpos_of_le_mul_integral {G : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hG : ContinuousOn G (Icc 0 T)) (h : ∀ t ∈ Icc 0 T, G t ≤ c * ∫ τ in (0 : ℝ)..t, G τ) :
    ∀ t ∈ Icc 0 T, G t ≤ 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set H : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * ∫ τ in (0 : ℝ)..t, G τ with hH
  have hGi : IntegrableOn G (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hG.integrableOn_compact isCompact_Icc
  have hHc : ContinuousOn H (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval hGi
    rw [uIcc_of_le hT] at this
    exact (by fun_prop : Continuous fun t ↦ Real.exp (-c * t)).continuousOn.mul this
  have hanti : AntitoneOn H (Icc 0 T) := by
    have hder : ∀ x ∈ interior (Icc 0 T), HasDerivAt H
        (Real.exp (-c * x) * (-c) * (∫ τ in (0 : ℝ)..x, G τ) + Real.exp (-c * x) * G x) x := by
      intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, G τ) (G x) x := by
        refine intervalIntegral.integral_hasDerivAt_right
          ((hG.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le) ?_
          (hG.continuousAt (Icc_mem_nhds hx.1 hx.2))
        exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hG.mono Ioo_subset_Icc_self) x hx
      have h2 : HasDerivAt (fun t ↦ Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-c)).exp
      exact h2.mul h1
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hHc
      (fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hder x hx).deriv]
    have h1 := h x (interior_subset hx)
    nlinarith [Real.exp_pos (-c * x)]
  have h1 := hanti (left_mem_Icc.2 hT) ht ht.1
  have h2 : H 0 = 0 := by simp [hH]
  rw [h2] at h1
  have h3 : ∫ τ in (0 : ℝ)..t, G τ ≤ 0 := nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
  exact (h t ht).trans (mul_nonpos_of_nonneg_of_nonpos hc h3)

/-- **A lower bound of the form** on truncations: `−(2A/lam) ∫ (u)₊² ≤ E(u, u₊)`. -/
theorem neg_mul_integral_sq_le_nonlocalForm_max {K : E → E → ℝ} {u : E → ℝ} (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K)
    (hum : Measurable u) (hu : HasLocalEnergy s Ω' u) (hΩ' : IsOpen Ω')
    (hw : IsNonlocalTest s Ω' fun x ↦ max (u x) 0) :
    -(2 * A / lam) * ∫ x, max (u x) 0 ^ 2 ≤ nonlocalForm K u fun x ↦ max (u x) 0 := by
  have hlam := hK.lam_pos
  have h1 := gagliardoSq_max_sub_le (k := 0) hs hK hum hu hΩ' (by simpa only [sub_zero] using hw)
  simp only [sub_zero] at h1
  obtain ⟨hi, h2⟩ := integrable_add_sq_mul_kernelDrift hK hw.memLp
  have h3 : ∫ z : E × E, max (u z.1) 0 ^ 2 * activeDrift s K u 0 z ∂(volume.prod volume) ≤
      2 * A * ∫ x, max (u x) 0 ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun z ↦ ?_) hi (.of_forall fun z ↦ ?_)).trans h2
    · exact mul_nonneg (sq_nonneg _) (activeDrift_mem s K u 0 z).1
    · have h4 := activeDrift_mem s K u 0 z
      exact (mul_le_mul_of_nonneg_left h4.2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (h4.1.trans h4.2))
  have h5 := (gagliardoSq_nonneg s _).trans h1
  have h6 : 0 ≤ 4 / lam * (nonlocalForm K u (fun x ↦ max (u x) 0) +
      2 * A / lam * ∫ x, max (u x) 0 ^ 2) := by
    refine h5.trans ?_
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 / lam ^ 2 by positivity)
    have h8 : 4 / lam * (nonlocalForm K u (fun x ↦ max (u x) 0) +
        2 * A / lam * ∫ x, max (u x) 0 ^ 2) = 4 / lam * nonlocalForm K u (fun x ↦ max (u x) 0) +
          4 / lam ^ 2 * (2 * A * ∫ x, max (u x) 0 ^ 2) := by
      field_simp
    linarith
  have h9 := nonneg_of_mul_nonneg_right h6 (by positivity)
  linarith

/-- Lipschitz cutoff functions: `ζ = 1` on a compact set, with compact support in an open set. -/
theorem _root_.IsCompact.exists_lipschitz_cutoff {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (L : ℝ≥0) (ζ : X → ℝ), LipschitzWith L ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      (∀ x, 0 ≤ ζ x) ∧ ∀ x ∈ C, ζ x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hC.exists_cthickening_subset_open hU hCU
  have hsub : tsupport (fun x ↦ (thickenedIndicator hδ C x : ℝ)) ⊆ cthickening δ C := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    by_contra h
    refine hx ?_
    simp only [thickenedIndicator_zero hδ C fun h' ↦ h (thickening_subset_cthickening _ _ h'),
      NNReal.coe_zero]
  exact ⟨_, fun x ↦ (thickenedIndicator hδ C x : ℝ), lipschitzWith_thickenedIndicator hδ C,
    hC.cthickening.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hδU,
    fun x ↦ NNReal.coe_nonneg _, fun x hx ↦ by
      simp only [thickenedIndicator_one hδ C hx, NNReal.coe_one]⟩

/-- **The maximum principle for parabolic equations**: let `Ω` be bounded, and `u` of parabolic
energy on `[0, T] × Ω'` for a neighbourhood `Ω'` of the closure of `Ω`, with
`∂ₜu + L_{K(t)} u ≤ 0` in `Ω`, `u ≤ 0` outside `Ω`, and `u(0) ≤ 0`. Then `u ≤ 0`. -/
theorem HasParabolicEnergy.ae_nonpos (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : Bornology.IsBounded Ω) (hΩ' : IsOpen Ω')
    (hcl : closure Ω ⊆ Ω') (hu : HasParabolicEnergy s (Icc 0 T) Ω' u)
    (h0 : ∀ t ∈ Icc 0 T, ∀ x ∉ Ω, u t x ≤ 0) (hi : ∀ᵐ x : E, u 0 x ≤ 0)
    (h : ∀ a b, a ≤ b → Icc a b ⊆ Icc 0 T → ∀ φ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) →
      (∫ x, u b x * φ x) - (∫ x, u a x * φ x) +
        (∫ t in a..b, nonlocalForm (K t) (u t) φ) ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x : E, u t x ≤ 0 := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  obtain ⟨L, ζ, hζ, hζc, hζΩ, hζ0, hζ1⟩ := hΩ.isCompact_closure.exists_lipschitz_cutoff hΩ' hcl
  obtain ⟨D, hD, hζD, hDΩ⟩ := exists_compact_between hζc hΩ' hζΩ
  have hcD : closure Ω ⊆ interior D := fun x hx ↦
    hζD (subset_tsupport ζ (by rw [Function.mem_support, hζ1 x hx]; exact one_ne_zero))
  have hut (t : ℝ) : Measurable (u t) := hu.measurable.comp measurable_prodMk_left
  have e1 : ∀ t ∈ Icc 0 T, (fun x ↦ ζ x * max (u t x - 0) 0) = fun x ↦ max (u t x) 0 := by
    intro t ht
    funext x
    rw [sub_zero]
    by_cases hx : x ∈ Ω
    · rw [hζ1 x (subset_closure hx), one_mul]
    · rw [max_eq_right (h0 t ht x hx), mul_zero]
  have e2 : ∀ t ∈ Icc 0 T, (fun x ↦ ζ x * max (u t x - 0) 0 ^ 2) = fun x ↦ max (u t x) 0 ^ 2 := by
    intro t ht
    funext x
    have := congrFun (e1 t ht) x
    rw [sq, ← mul_assoc, this, sub_zero, sq]
  have htest : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasLocalEnergy s (interior D) (u t) ∧
      IsDirichletTest s Ω fun x ↦ max (u t x) 0 := by
    filter_upwards [hu.ae_hasLocalEnergy hDΩ hD subset_rfl, ae_restrict_mem measurableSet_Icc]
      with t ht htI
    exact ⟨ht, by simpa only [sub_zero] using
      ht.isDirichletTest_max_sub hs hΩ isOpen_interior hcD (h0 t htI) le_rfl⟩
  set G : ℝ → ℝ := fun t ↦ ∫ x, max (u t x) 0 ^ 2 with hG
  have hGc : ContinuousOn G (Icc 0 T) := by
    refine ((hu.max_sub hs 0).continuousOn_integral_cutoff_sq hζ.continuous hζc hζΩ).congr
      fun t ht ↦ ?_
    simp only [hG, e2 t ht]
  have hG0 : G 0 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi] with x hx
    simp only [max_eq_right hx, Pi.zero_apply, zero_pow two_ne_zero]
  have hlam : 0 < lam := by
    obtain ⟨t, ht⟩ := hK.kernel.exists
    exact ht.lam_pos
  have key : ∀ b ∈ Icc 0 T, G b ≤ 4 * |A| / lam * ∫ t in (0 : ℝ)..b, G t := by
    intro b hb
    have hbI : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
    have hr := ae_mono (Measure.restrict_mono hbI le_rfl) htest
    have h1 := hu.integral_sq_posPart_add_le hd hs hs1 hK hΩ' hζ hζc hζΩ hζ0 hb.1 hbI 0 (by
      filter_upwards [hr, ae_restrict_mem measurableSet_Icc] with t ht htI c hc
      have hφ := ht.2
      rw [← e1 t (hbI htI)] at hφ
      exact h c t hc.2 ((Icc_subset_Icc hc.1 htI.2).trans hbI) _ hφ fun x ↦
        mul_nonneg (hζ0 x) (le_max_right _ _))
    rw [e2 b hb, e2 0 (left_mem_Icc.2 hT)] at h1
    have hform := hu.integrableOn_nonlocalForm_cutoff hd hs hs1 hK hΩ' (hu.max_sub hs 0) hζ hζc hζΩ
      hb.1 hbI
    have h3 : (∫ t in (0 : ℝ)..b, -(2 * |A| / lam) * G t) ≤
        ∫ t in (0 : ℝ)..b, nonlocalForm (K t) (u t) fun x ↦ ζ x * max (u t x - 0) 0 := by
      refine intervalIntegral.integral_mono_ae_restrict hb.1
        (((hGc.mono hbI).intervalIntegrable_of_Icc hb.1).const_mul _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).2 hform) ?_
      filter_upwards [hr, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hK.kernel]
        with t ht htI hKt
      rw [e1 t (hbI htI)]
      refine le_trans ?_ (neg_mul_integral_sq_le_nonlocalForm_max hs hKt (hut t) ht.1
        isOpen_interior (ht.2.isNonlocalTest hΩ hcD))
      refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (integral_nonneg fun x ↦ sq_nonneg _)
      gcongr
      exact le_abs_self A
    rw [intervalIntegral.integral_const_mul] at h3
    change 1 / 2 * G b + _ ≤ 1 / 2 * G 0 at h1
    rw [hG0] at h1
    have : 4 * |A| / lam * (∫ t in (0 : ℝ)..b, G t) = 2 * (2 * |A| / lam * ∫ t in (0 : ℝ)..b, G t)
      := by
      ring
    linarith
  have h1 := nonpos_of_le_mul_integral (by positivity) hGc key t₀ ht₀
  have hint : Integrable fun x ↦ max (u t₀ x) 0 ^ 2 := by
    rw [← e2 t₀ ht₀]
    have hm := (hu.max_sub hs 0).memLp _ hζΩ hζc t₀ ht₀
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) fun x hx ↦
      subset_tsupport ζ (left_ne_zero_of_mul hx)).1 ?_
    exact IntegrableOn.continuousOn_mul hζ.continuous.continuousOn hm.integrable_sq hζc
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).1
    (le_antisymm h1 (integral_nonneg fun x ↦ sq_nonneg _))
  filter_upwards [h2] with x hx
  exact max_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
end EllipticRegularity
