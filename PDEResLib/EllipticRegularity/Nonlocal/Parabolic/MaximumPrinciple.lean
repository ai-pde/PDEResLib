import PDEResLib.EllipticRegularity.Nonlocal.Equation.Dirichlet
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Testing
import PDEResLib.Toolkit.ODE.GronwallIntegral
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
  exact nonpos_of_le_integral_mul (β := fun _ ↦ c) intervalIntegrable_const (.of_forall fun _ ↦ hc)
    ((hG.intervalIntegrable_of_Icc hT).const_mul c)
    (by simpa only [intervalIntegral.integral_const_mul] using h) ht

/-- **A lower bound of the form** on truncations: `−(2A/lam) ∫ (u)₊² ≤ E(u, u₊)`. -/
theorem neg_mul_integral_sq_le_nonlocalForm_max {K : E → E → ℝ} {u : E → ℝ} (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K)
    (hum : Measurable u) (hu : HasLocalEnergy s Ω' u) (hΩ' : IsOpen Ω')
    (hw : IsNonlocalTest s Ω' fun x ↦ max (u x) 0) :
    -(2 * A / lam) * ∫ x, max (u x) 0 ^ 2 ≤ nonlocalForm K u fun x ↦ max (u x) 0 := by
  have hlam := hK.lam_pos
  have h1 := gagliardoSq_max_sub_le (k := 0) hs hK hum hu hΩ' (by simpa only [sub_zero] using hw)
  simp only [sub_zero] at h1
  have h2 := integral_sq_mul_activeDrift_le hK hum 0 hw.memLp
  have h3 := mul_nonneg (show 0 ≤ lam ^ 2 / 4 by positivity) ((gagliardoSq_nonneg s _).trans h1)
  have h4 : 0 ≤ A * ∫ x, max (u x) 0 ^ 2 := mul_nonneg hK.drift_nonneg (by positivity)
  rw [← neg_div, div_mul_eq_mul_div, div_le_iff₀ hlam]
  field_simp at h3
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
  have hum := hu.measurable
  have e1 : ∀ t ∈ Icc 0 T, ∀ x, ζ x * max (u t x - 0) 0 = max (u t x) 0 := fun t ht x ↦ by
    rw [sub_zero]
    by_cases hx : x ∈ Ω
    · rw [hζ1 x (subset_closure hx), one_mul]
    · rw [max_eq_right (h0 t ht x hx), mul_zero]
  have e2 : ∀ t ∈ Icc 0 T, ∀ x, ζ x * max (u t x - 0) 0 ^ 2 = max (u t x) 0 ^ 2 := fun t ht x ↦ by
    rw [sq, ← mul_assoc, e1 t ht, sub_zero, sq]
  have htest : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasLocalEnergy s (interior D) (u t) ∧
      IsDirichletTest s Ω fun x ↦ max (u t x) 0 := by
    filter_upwards [hu.ae_hasLocalEnergy hDΩ hD subset_rfl, ae_restrict_mem measurableSet_Icc]
      with t ht htI
    exact ⟨ht, by simpa only [sub_zero] using
      ht.isDirichletTest_max_sub hs hΩ isOpen_interior hcD (h0 t htI) le_rfl⟩
  set G : ℝ → ℝ := fun t ↦ ∫ x, max (u t x) 0 ^ 2 with hG
  have hGc : ContinuousOn G (Icc 0 T) :=
    ((hu.max_sub hs 0).continuousOn_integral_cutoff_sq hζ.continuous hζc hζΩ).congr fun t ht ↦ by
      simp only [hG, e2 t ht]
  have hG0 : G 0 = 0 := integral_eq_zero_of_ae (hi.mono fun x hx ↦ by simp [max_eq_right hx])
  obtain ⟨t₁, hKt₁⟩ := hK.kernel.exists
  have hlam := hKt₁.lam_pos
  have hA := hKt₁.drift_nonneg
  have key : ∀ b ∈ Icc 0 T, G b ≤ 4 * A / lam * ∫ t in (0 : ℝ)..b, G t := by
    intro b hb
    have hbI : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
    have hr := ae_mono (Measure.restrict_mono hbI le_rfl) htest
    have h1 := hu.integral_sq_posPart_add_le hd hs hs1 hK hΩ' hζ hζc hζΩ hζ0 hb.1 hbI 0 (by
      filter_upwards [hr, ae_restrict_mem measurableSet_Icc] with t ht htI c hc
      simp only [e1 t (hbI htI)]
      exact h c t hc.2 ((Icc_subset_Icc hc.1 htI.2).trans hbI) _ ht.2 fun x ↦ le_max_right _ _)
    simp only [e2 b hb, e2 0 (left_mem_Icc.2 hT)] at h1
    have h3 : (∫ t in (0 : ℝ)..b, -(2 * A / lam) * G t) ≤
        ∫ t in (0 : ℝ)..b, nonlocalForm (K t) (u t) fun x ↦ ζ x * max (u t x - 0) 0 := by
      refine intervalIntegral.integral_mono_ae_restrict hb.1
        (((hGc.mono hbI).intervalIntegrable_of_Icc hb.1).const_mul _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).2
          (hu.integrableOn_nonlocalForm_cutoff hd hs hs1 hK hΩ' (hu.max_sub hs 0) hζ hζc hζΩ
            hb.1 hbI)) ?_
      filter_upwards [hr, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hK.kernel]
        with t ht htI hKt
      simp only [e1 t (hbI htI)]
      exact neg_mul_integral_sq_le_nonlocalForm_max hs hKt (by fun_prop) ht.1 isOpen_interior
        (ht.2.isNonlocalTest hΩ hcD)
    rw [intervalIntegral.integral_const_mul] at h3
    change 1 / 2 * G b + _ ≤ 1 / 2 * G 0 at h1
    rw [hG0] at h1
    linear_combination 2 * h1 + 2 * h3
  have hm := ((hu.max_sub hs 0).cutoff_memLp_tendsto hζ.continuous hζc hζΩ).1 t₀ ht₀
  simp only [e1 t₀ ht₀] at hm
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hm.integrable_sq).1
    (le_antisymm (nonpos_of_le_mul_integral (by positivity) hGc key t₀ ht₀)
      (integral_nonneg fun x ↦ sq_nonneg _))
  exact h2.mono fun x hx ↦ max_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
