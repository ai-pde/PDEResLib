import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.CutoffEnergy

/-!
# Testing parabolic nonlocal equations with truncations of the solution
 For a subsolution `u` of `∂ₜu + L_{K(t)} u ≤ 0` and a Lipschitz function `ζ ≥ 0` with compact
support in `Ω`, the function `ζ (u − k)₊` is an admissible test function: `½ ∫ ζ (u(b) − k)₊² +
∫_a^b E_{K(t)}(u(t), ζ (u(t) − k)₊) dt ≤ ½ ∫ ζ (u(a) − k)₊²`.

## Main results

* `le_of_forall_increment_le`: a chain rule for functions with one-sided increments.
* `IsParabolicNonlocalSub.integral_sq_posPart_add_le`: the energy inequality.

## Proof
 The equation on `[c, t]` is tested with the value of `ζ (u − k)₊` at the time `t`. This is
integrated over `t`, with `c = max(t − h, a)`, and `h → 0`. The error is a translation in time by at
most `h` in the energy norm, which tends to zero after integration in time.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

/-- Change of variables `t = τ + r` on an interval. -/
private theorem setIntegral_indicator_shift {Φ : ℝ → ℝ → ℝ} {a b r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Icc a b, {p : ℝ × ℝ | a + p.1 ≤ p.2}.indicator (fun p ↦ Φ (p.2 - p.1) p.2) (r, t) =
        ∫ τ in Icc a (b - r), Φ τ (τ + r)) ∧
      (IntegrableOn (fun τ ↦ Φ τ (τ + r)) (Icc a (b - r)) → IntegrableOn (fun t ↦
        {p : ℝ × ℝ | a + p.1 ≤ p.2}.indicator (fun p ↦ Φ (p.2 - p.1) p.2) (r, t)) (Icc a b)) := by
  have e : ∀ t : ℝ, (Icc a b).indicator (fun t ↦ {p : ℝ × ℝ | a + p.1 ≤ p.2}.indicator
      (fun p ↦ Φ (p.2 - p.1) p.2) (r, t)) t =
        (Icc a (b - r)).indicator (fun τ ↦ Φ τ (τ + r)) (t - r) := fun t ↦ by
    simp only [indicator, mem_Icc, mem_ofPred_eq, sub_add_cancel]
    by_cases h1 : a + r ≤ t
    · by_cases h2 : t ≤ b
      · rw [ite_eq_left ⟨by linarith, h2⟩, ite_eq_left h1, ite_eq_left ⟨by linarith, by linarith⟩]
      · rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_right fun h ↦ h2 (by linarith [h.2])]
    · have h3 : ¬(a ≤ t - r ∧ t - r ≤ b - r) := fun h ↦ h1 (by linarith [h.1])
      rw [ite_eq_right h1, ite_eq_right h3, ite_self]
  constructor
  · rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    simp only [e]
    exact integral_sub_right_eq_self _ r
  · intro h
    rw [← integrable_indicator_iff measurableSet_Icc] at h ⊢
    exact (h.comp_sub_right r).congr (.of_forall fun t ↦ (e t).symm)

/-- **From increments to the energy inequality**: let `G` be continuous on `[a, b]` with
`½ G(t) − ½ G(c) + ∫_c^t Φ(τ, t) dτ ≤ 0` for `c ≤ t`, for almost every `t`. If
`∫_a^{b−r} Φ(τ, τ + r) dτ → ℓ` as `r → 0+`, with uniform integrability, then
`½ G(b) − ½ G(a) + ℓ ≤ 0`. -/
theorem le_of_forall_increment_le {Φ : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {a b M ℓ : ℝ} (hab : a < b)
    (hΦ : StronglyMeasurable (Function.uncurry Φ)) (hG : ContinuousOn G (Icc a b))
    (h1 : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ c ∈ Icc a t,
      1 / 2 * G t - 1 / 2 * G c + ∫ τ in c..t, Φ τ t ≤ 0)
    (h2 : ∀ r, 0 < r → r ≤ b - a → IntegrableOn (fun τ ↦ Φ τ (τ + r)) (Icc a (b - r)) ∧
      ∫ τ in Icc a (b - r), |Φ τ (τ + r)| ≤ M)
    (h3 : Tendsto (fun r ↦ ∫ τ in Icc a (b - r), Φ τ (τ + r)) (𝓝[>] 0) (𝓝 ℓ)) :
    1 / 2 * G b - 1 / 2 * G a + ℓ ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a small time step
  obtain ⟨h₀, hh₀, hg⟩ : ∃ h₀ > 0, ∀ r, 0 < r → r < h₀ →
      ℓ - ε / 2 ≤ ∫ τ in Icc a (b - r), Φ τ (τ + r) := by
    obtain ⟨h₀, hh₀, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h3.eventually (Ici_mem_nhds (show ℓ - ε / 2 < ℓ by linarith)))
    exact ⟨h₀, hh₀, fun r hr hr' ↦ H ⟨hr, hr'⟩⟩
  obtain ⟨h₁, hh₁, hGb⟩ : ∃ h₁ > 0, ∀ t ∈ Icc a b, b - t < h₁ → G b - ε ≤ G t := by
    obtain ⟨h₁, hh₁, H⟩ := Metric.continuousWithinAt_iff.1 (hG b (right_mem_Icc.2 hab.le)) ε hε
    refine ⟨h₁, hh₁, fun t ht htb ↦ ?_⟩
    have := H ht (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; exact htb)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  set h := min (min (h₀ / 2) (h₁ / 2)) (b - a) with hh
  have hpos : 0 < h := by have := sub_pos.2 hab; positivity
  have hle0 : h ≤ h₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hle1 : h ≤ h₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hle2 : h ≤ b - a := min_le_right _ _
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | a + p.1 ≤ p.2} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  set F : ℝ × ℝ → ℝ := A.indicator fun p ↦ Φ (p.2 - p.1) p.2 with hF
  have hFm : StronglyMeasurable F := (hΦ.comp_measurable
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2))).indicator hAm
  have hFint : Integrable F ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Icc a b))) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (setIntegral_indicator_shift hr.1.le).2 (h2 r hr.1 (hr.2.trans hle2)).1
    · refine Integrable.mono' (integrable_const M)
        (hFm.norm.integral_prod_right' (ν := volume.restrict (Icc a b))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine le_trans (le_of_eq ?_) (h2 r hr.1 (hr.2.trans hle2)).2
      rw [← (setIntegral_indicator_shift (Φ := fun τ t ↦ |Φ τ t|) hr.1.le).1]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [hF, norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
      rfl
  have hinner : ∀ t ∈ Icc a b, ∫ r in Ioc 0 h, F (r, t) = ∫ τ in (max (t - h) a)..t, Φ τ t := by
    intro t ht
    have hc : max (t - h) a ≤ t := max_le (by linarith) ht.1
    have h4 := intervalIntegral.integral_comp_sub_left (fun τ ↦ Φ τ t) t (a := 0)
      (b := t - max (t - h) a)
    rw [sub_sub_cancel, sub_zero] at h4
    rw [← h4, intervalIntegral.integral_of_le (sub_nonneg.2 hc), ← integral_indicator
      measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1 with r
    simp only [hF, hA, indicator, mem_Ioc, mem_ofPred_eq]
    by_cases hr0 : 0 < r
    · by_cases hr1 : r ≤ h
      · by_cases hr2 : a + r ≤ t
        · have h5 : r ≤ t - max (t - h) a := by
            rw [le_sub_comm]
            exact max_le (by linarith) (by linarith)
          rw [ite_eq_left ⟨hr0, hr1⟩, ite_eq_left hr2, ite_eq_left ⟨hr0, h5⟩]
        · rw [ite_eq_left ⟨hr0, hr1⟩, ite_eq_right hr2, ite_eq_right fun h5 ↦ hr2 ?_]
          linarith [h5.2, le_max_right (t - h) a]
      · rw [ite_eq_right fun h5 ↦ hr1 h5.2, ite_eq_right fun h5 ↦ hr1 ?_]
        linarith [h5.2, le_max_left (t - h) a]
    · rw [ite_eq_right fun h5 ↦ hr0 h5.1, ite_eq_right fun h5 ↦ hr0 h5.1]
  have hGi : IntegrableOn G (Icc a b) := hG.integrableOn_Icc
  have hGs : ContinuousOn (fun t ↦ G (max (t - h) a)) (Icc a b) :=
    hG.comp (by fun_prop) fun t ht ↦ ⟨le_max_right _ _, max_le (by linarith [ht.2]) hab.le⟩
  have key : ∫ t in Icc a b, (1 / 2 * G t - 1 / 2 * G (max (t - h) a) + ∫ r in Ioc 0 h, F (r, t)) ≤
      0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [hinner t htI]
    exact ht _ ⟨le_max_right _ _, max_le (by linarith) htI.1⟩
  have hswap : ∫ t in Icc a b, ∫ r in Ioc 0 h, F (r, t) = ∫ r in Ioc 0 h, ∫ t in Icc a b, F (r, t)
    :=
    (integral_integral_swap (f := fun r t ↦ F (r, t)) hFint).symm
  have hlow : h * (ℓ - ε / 2) ≤ ∫ r in Ioc 0 h, ∫ t in Icc a b, F (r, t) := by
    have e1 : h * (ℓ - ε / 2) = ∫ _ in Ioc 0 h, (ℓ - ε / 2) := by simp [hpos.le]
    rw [e1]
    refine setIntegral_mono_on (integrable_const _) hFint.integral_prod_left measurableSet_Ioc
      fun r hr ↦ ?_
    rw [(setIntegral_indicator_shift hr.1.le).1]
    exact hg r hr.1 (by linarith [hr.2])
  have hGlow : h * (G b - ε) - h * G a ≤
      (∫ t in Icc a b, G t) - ∫ t in Icc a b, G (max (t - h) a) := by
    have hGi' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable G volume x y := fun x hx y hy ↦
      (hG.mono (ordConnected_Icc.uIcc_subset hx hy)).intervalIntegrable
    have hGs' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        IntervalIntegrable (fun t ↦ G (max (t - h) a)) volume x y := fun x hx y hy ↦
      (hGs.mono (ordConnected_Icc.uIcc_subset hx hy)).intervalIntegrable
    have ma : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have mb : b ∈ Icc a b := right_mem_Icc.2 hab.le
    have m1 : a + h ∈ Icc a b := ⟨by linarith, by linarith⟩
    have m2 : b - h ∈ Icc a b := ⟨by linarith, by linarith⟩
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hGi' a ma _ m2) (hGi' _ m2 b mb),
      ← intervalIntegral.integral_add_adjacent_intervals (hGs' a ma _ m1) (hGs' _ m1 b mb)]
    have e1 : ∫ t in a..(a + h), G (max (t - h) a) = h * G a := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ G a) fun t ht ↦ ?_]
      · simp
      · rw [uIcc_of_le m1.1] at ht
        simp only
        rw [max_eq_right (by linarith [ht.2])]
    have e2 : ∫ t in (a + h)..b, G (max (t - h) a) = ∫ t in a..(b - h), G t := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ G (t - h)) fun t ht ↦ ?_]
      · rw [intervalIntegral.integral_comp_sub_right, add_sub_cancel_right]
      · rw [uIcc_of_le m1.2] at ht
        simp only
        rw [max_eq_left (by linarith [ht.1])]
    have e3 : h * (G b - ε) ≤ ∫ t in (b - h)..b, G t := by
      have := intervalIntegral.integral_mono_on m2.2 intervalIntegrable_const (hGi' _ m2 b mb)
        (f := fun _ ↦ G b - ε) fun t ht ↦ hGb t ⟨m2.1.trans ht.1, ht.2⟩ (by linarith [ht.1])
      rwa [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at this
    rw [e1, e2]
    linarith
  have i1 : Integrable (fun t ↦ 1 / 2 * G t) (volume.restrict (Icc a b)) := hGi.const_mul _
  have i2 : Integrable (fun t ↦ 1 / 2 * G (max (t - h) a)) (volume.restrict (Icc a b)) :=
    hGs.integrableOn_Icc.const_mul _
  have i12 : Integrable (fun t ↦ 1 / 2 * G t - 1 / 2 * G (max (t - h) a))
    (volume.restrict (Icc a b)) := i1.sub i2
  rw [integral_add i12 hFint.integral_prod_right, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, hswap] at key
  have h5 : h * (1 / 2 * G b - 1 / 2 * G a + ℓ - ε) ≤ 0 := by linarith
  have h6 : 1 / 2 * G b - 1 / 2 * G a + ℓ - ε ≤ 0 := by
    by_contra h7
    exact absurd h5 (not_le.2 (mul_pos hpos (not_le.1 h7)))
  linarith

/-- Translation of a nonnegative integrable function on an interval. -/
private theorem setIntegral_shift_le {q : ℝ → ℝ} {a b r : ℝ} (hr : 0 ≤ r) (hq0 : ∀ t, 0 ≤ q t)
    (hq : IntegrableOn q (Icc a b)) : IntegrableOn (fun τ ↦ q (τ + r)) (Icc a (b - r)) ∧
      ∫ τ in Icc a (b - r), q (τ + r) ≤ ∫ t in Icc a b, q t := by
  have h1 : Integrable ((Icc a b).indicator q) := (integrable_indicator_iff measurableSet_Icc).2 hq
  have h2 := h1.comp_add_right r
  have e : ∀ τ ∈ Icc a (b - r), q (τ + r) = (Icc a b).indicator q (τ + r) := fun τ hτ ↦
    (indicator_of_mem (show τ + r ∈ Icc a b from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) q).symm
  refine ⟨h2.integrableOn.congr_fun (fun τ hτ ↦ (e τ hτ).symm) measurableSet_Icc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc e]
  refine (setIntegral_le_integral h2 (.of_forall fun τ ↦ indicator_nonneg (fun t _ ↦ hq0 t)
    _)).trans
    (le_of_eq ?_)
  rw [integral_add_right_eq_self (fun t ↦ (Icc a b).indicator q t) r,
    integral_indicator measurableSet_Icc]

variable {d : ℕ} {s lam Lam A : ℝ} {I : Set ℝ} {Ω C : Set (EuclideanSpace ℝ (Fin d))}
  {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ζ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Cutoffs of functions of parabolic energy are continuous paths in `L²`. -/
theorem HasParabolicEnergy.cutoff_memLp_tendsto (h : HasParabolicEnergy s I Ω v)
    (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) :
    (∀ t ∈ I, MemLp (fun x ↦ ζ x * v t x) 2 volume) ∧
      ∀ t ∈ I, Tendsto (fun τ ↦ ∫ x, (ζ x * v τ x - ζ x * v t x) ^ 2) (𝓝[I] t) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hζ.bounded_above_of_compact_support hζc
  simp only [Real.norm_eq_abs] at hM
  have hvt (t : ℝ) : Measurable (v t) := h.measurable.comp measurable_prodMk_left
  have h0 {x : E} (hx : x ∉ tsupport ζ) : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hmem : ∀ t ∈ I, MemLp (fun x ↦ ζ x * v t x) 2 (volume.restrict (tsupport ζ)) := fun t ht ↦ by
    refine (h.memLp _ hζΩ hζc t ht).of_le_mul (c := M)
      (hζ.measurable.mul (hvt t)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hmem t ht
    rw [← memLp_indicator_iff_restrict hζc.measurableSet.nullMeasurableSet] at h1
    rwa [indicator_eq_self.2 fun x hx ↦ subset_tsupport ζ fun h2 ↦ hx (by simp only [h2, zero_mul])]
      at h1
  · have h1 := (h.tendsto _ hζΩ hζc t ht).const_mul (M ^ 2)
    rw [mul_zero] at h1
    refine squeeze_zero' (.of_forall fun τ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ) fun x hx ↦ by
      simp [h0 hx], ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (((h.memLp _ hζΩ hζc τ hτ).sub (h.memLp _ hζΩ hζc t ht)).integrable_sq.const_mul _)
      (.of_forall fun x ↦ ?_)
    simp only [← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [neg_abs_le (ζ x), hM x])
      (by linarith [le_abs_self (ζ x), hM x])) (sq_nonneg _)

/-- The weighted energy `∫ ζ v(t)²` is continuous in time. -/
theorem HasParabolicEnergy.continuousOn_integral_cutoff_sq (h : HasParabolicEnergy s I Ω v)
    (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) :
    ContinuousOn (fun t ↦ ∫ x, ζ x * v t x ^ 2) I := by
  obtain ⟨h1, h2⟩ := h.cutoff_memLp_tendsto hζ hζc hζΩ
  have e : ∀ t, ∫ x, ζ x * v t x ^ 2 = ∫ x in tsupport ζ, (ζ x * v t x) * v t x := fun t ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]]
    congr 1 with x
    ring
  simp only [e]
  refine continuousOn_integral_mul_of_tendsto_sq (F := fun t x ↦ ζ x * v t x)
    (fun t ht ↦ (h1 t ht).restrict _) (h.memLp _ hζΩ hζc) (fun t ht ↦ ?_) (h.tendsto _ hζΩ hζc)
  refine squeeze_zero' (.of_forall fun τ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ (h2 t ht)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact setIntegral_le_integral ((h1 τ hτ).sub (h1 t ht)).integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)

/-- The increment of the energy: `½ ∫ ζ (w − k)₊² − ½ ∫ ζ (w' − k)₊² ≤ ∫ (w − w') ζ (w − k)₊`. -/
theorem half_integral_sq_posPart_sub_le {w w' : E → ℝ} (hζ : Continuous ζ)
    (hζc : HasCompactSupport ζ) (hζ0 : ∀ x, 0 ≤ ζ x) (hw : MemLp w 2 (volume.restrict (tsupport ζ)))
    (hw' : MemLp w' 2 (volume.restrict (tsupport ζ))) (hwm : Measurable w) (hwm' : Measurable w')
    (k : ℝ) :
    1 / 2 * (∫ x, ζ x * max (w x - k) 0 ^ 2) - 1 / 2 * (∫ x, ζ x * max (w' x - k) 0 ^ 2) ≤
      (∫ x, w x * (ζ x * max (w x - k) 0)) - ∫ x, w' x * (ζ x * max (w x - k) 0) := by
  have : IsFiniteMeasure (volume.restrict (tsupport ζ)) := ⟨by simpa using hζc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hζ.bounded_above_of_compact_support hζc
  have hp : ∀ g : E → ℝ, Measurable g → MemLp g 2 (volume.restrict (tsupport ζ)) →
      MemLp (fun x ↦ max (g x - k) 0) 2 (volume.restrict (tsupport ζ)) := fun g hgm hg ↦ by
    refine (hg.sub (memLp_const k)).mono ((hgm.sub_const k).max
      measurable_const).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hi : ∀ g h : E → ℝ, MemLp g 2 (volume.restrict (tsupport ζ)) →
      MemLp h 2 (volume.restrict (tsupport ζ)) → Integrable fun x ↦ ζ x * (g x * h x) :=
    fun g h hg hh ↦ by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) fun x hx ↦
      subset_tsupport ζ fun h2 ↦ hx (by simp only [h2, zero_mul])).1 ?_
    exact (hg.integrable_mul hh).bdd_mul hζ.aestronglyMeasurable (.of_forall hM)
  have pw := hp w hwm hw
  have pw' := hp w' hwm' hw'
  have i1 := hi _ _ pw pw
  have i2 := hi _ _ pw' pw'
  have i3 := hi _ _ hw pw
  have i4 := hi _ _ hw' pw
  have e1 : ∀ g : E → ℝ, ∫ x, ζ x * max (g x - k) 0 ^ 2 =
      ∫ x, ζ x * (max (g x - k) 0 * max (g x - k) 0) := fun g ↦ by simp only [sq]
  have e2 : ∀ g : E → ℝ, ∫ x, g x * (ζ x * max (w x - k) 0) =
      ∫ x, ζ x * (g x * max (w x - k) 0) := fun g ↦ by simp only [mul_left_comm]
  rw [e1, e1, e2, e2, ← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
    (i2.const_mul _), ← integral_sub i3 i4]
  refine integral_mono ((i1.const_mul _).sub (i2.const_mul _)) (i3.sub i4) fun x ↦ ?_
  have h1 : 1 / 2 * (max (w x - k) 0 * max (w x - k) 0) -
      1 / 2 * (max (w' x - k) 0 * max (w' x - k) 0) ≤
        w x * max (w x - k) 0 - w' x * max (w x - k) 0 := by
    have h2 := le_max_left (w' x - k) 0
    rcases le_total (w x - k) 0 with h | h
    · rw [max_eq_right h]
      nlinarith [mul_self_nonneg (max (w' x - k) 0)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (w x - k - max (w' x - k) 0), mul_le_mul_of_nonneg_left h2 h]
  have := mul_le_mul_of_nonneg_left h1 (hζ0 x)
  simp only
  linarith

/-- A square root of a sum is at most a constant if its square is. -/
private theorem sqrt_integral_sq_sub_le {f g : E → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {S : ℝ} (h1 : ∫ x, f x ^ 2 ≤ S) (h2 : ∫ x, g x ^ 2 ≤ S) :
    √(∫ x, (f x - g x) ^ 2) ≤ √(4 * S) := by
  refine Real.sqrt_le_sqrt ?_
  have h3 : ∫ x, (f x - g x) ^ 2 ≤ ∫ x, (2 * f x ^ 2 + 2 * g x ^ 2) :=
    integral_mono (hf.sub hg).integrable_sq ((hf.integrable_sq.const_mul 2).add
      (hg.integrable_sq.const_mul 2)) fun x ↦ by nlinarith [sq_nonneg (f x + g x)]
  rw [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h3
  linarith

/-- The energy norm of the translation of a cutoff by `r` tends to zero, after integration in
time. -/
private theorem HasParabolicEnergy.tendsto_cutoff_translation (hd : 0 < d) (hs : 0 < s)
    (hs1 : s < 1) (hΩ : IsOpen Ω) (hv : HasParabolicEnergy s I Ω v) (hζ : LipschitzWith L ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) {a b : ℝ} (hI : Icc a b ⊆ I) :
    (∀ r : ℝ, 0 ≤ r → IntegrableOn (fun τ ↦
        gagliardoSq s ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) +
          ∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2) (Icc a (b - r))) ∧
      Tendsto (fun r ↦ ∫ τ in Icc a (b - r),
        (gagliardoSq s ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) +
          ∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hW : Measurable (Function.uncurry fun t x ↦ ζ x * v t x) :=
    (hζ.continuous.measurable.comp measurable_snd).mul hv.measurable
  set H : ℝ → E × E → ℝ := fun t z ↦ (ζ z.1 * v t z.1 - ζ z.2 * v t z.2) *
    √(‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) with hH
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun p : ℝ × E × E ↦ ζ p.2.1 * v p.1 p.2.1 :=
      hW.comp (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable fun p : ℝ × E × E ↦ ζ p.2.2 * v p.1 p.2.2 :=
      hW.comp (measurable_fst.prodMk measurable_snd.snd)
    exact (h1.sub h2).mul (by fun_prop)
  have hk (z : E × E) : √(‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) ^ 2 =
      ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := Real.sq_sqrt (by positivity)
  obtain ⟨i1, i2⟩ := hv.integrable_cutoff_energy hd hs hs1 hζ hζc hΩ hζΩ hI
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
  obtain ⟨j1, l1⟩ := tendsto_setIntegral_time_translation (ν := (volume : Measure (E × E))) hHm
    (i1.congr (.of_forall fun p ↦ by simp only [hH, mul_pow, hk]))
  obtain ⟨j2, l2⟩ := tendsto_setIntegral_time_translation (ν := (volume : Measure E)) hW i2
  have e1 : ∀ r τ, ∫ z, (H (τ + r) z - H τ z) ^ 2 =
      gagliardoSq s ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) := fun r τ ↦ by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hH, ← sub_mul, mul_pow, hk, Pi.sub_apply]
    ring
  simp only [e1] at j1 l1
  refine ⟨fun r hr ↦ (j1 r hr).add (j2 r hr), ?_⟩
  have h := l1.add l2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (integral_add (j1 r (le_of_lt hr)) (j2 r (le_of_lt hr))).symm

/-- The tail term of the error tends to zero. -/
private theorem HasParabolicEnergy.tendsto_weightedIntegral_mul_translation
    (hu : HasParabolicEnergy s I Ω u) (hv : HasParabolicEnergy s I Ω v) (hζ : Continuous ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) {a b S : ℝ} (hI : Icc a b ⊆ I)
    (hS : ∀ t ∈ Icc a b, ∫ x, (ζ x * v t x) ^ 2 ≤ S) :
    (∀ r : ℝ, 0 ≤ r → IntegrableOn (fun τ ↦ weightedIntegral s (u τ) *
        √(∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2)) (Icc a (b - r))) ∧
      Tendsto (fun r ↦ ∫ τ in Icc a (b - r), weightedIntegral s (u τ) *
        √(∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hmem, htend⟩ := hv.cutoff_memLp_tendsto hζ hζc hζΩ
  have hN := hu.integrableOn_weightedIntegral hI
  have hW : Measurable (Function.uncurry fun t x ↦ ζ x * v t x) :=
    (hζ.measurable.comp measurable_snd).mul hv.measurable
  have hm (r : ℝ) : Measurable fun τ ↦
      √(∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2) := by
    have h1 : Measurable fun p : ℝ × E ↦ ζ p.2 * v (p.1 + r) p.2 :=
      hW.comp ((measurable_fst.add_const r).prodMk measurable_snd)
    exact ((((h1.sub hW).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure E))).measurable).sqrt
  have hbound : ∀ r : ℝ, 0 ≤ r → ∀ τ ∈ Icc a (b - r), weightedIntegral s (u τ) *
      √(∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2) ≤
        weightedIntegral s (u τ) * √(4 * S) := fun r hr τ hτ ↦ by
    have h1 : τ ∈ Icc a b := ⟨hτ.1, by linarith [hτ.2]⟩
    have h2 : τ + r ∈ Icc a b := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact mul_le_mul_of_nonneg_left (sqrt_integral_sq_sub_le (hmem _ (hI h2)) (hmem _ (hI h1))
      (hS _ h2) (hS _ h1)) (weightedIntegral_nonneg _ _)
  have hsub : ∀ r : ℝ, 0 ≤ r → Icc a (b - r) ⊆ Icc a b := fun r hr ↦
    Icc_subset_Icc le_rfl (by linarith)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · refine ((hN.mono_set (hsub r hr)).mul_const √(4 * S)).mono'
      ((hN.mono_set (hsub r hr)).aestronglyMeasurable.mul (hm r).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_of_nonneg (mul_nonneg (weightedIntegral_nonneg _ _) (Real.sqrt_nonneg _))]
    exact hbound r hr τ hτ
  · have hlim : Tendsto (fun r ↦ ∫ τ in Icc a b, (Icc a (b - r)).indicator (fun τ ↦
        weightedIntegral s (u τ) *
          √(∫ x, ((fun x ↦ ζ x * v (τ + r) x) - fun x ↦ ζ x * v τ x) x ^ 2)) τ) (𝓝[>] 0)
        (𝓝 (∫ _ in Icc a b, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun τ ↦ weightedIntegral s (u τ) * √(4 * S)) (.of_forall fun r ↦
          (hN.aestronglyMeasurable.mul (hm r).aestronglyMeasurable).indicator measurableSet_Icc)
        ?_ (hN.mul_const _) ?_
      · filter_upwards [self_mem_nhdsWithin] with r hr
        refine .of_forall fun τ ↦ ?_
        by_cases hτ : τ ∈ Icc a (b - r)
        · rw [indicator_of_mem hτ, Real.norm_of_nonneg
            (mul_nonneg (weightedIntegral_nonneg _ _) (Real.sqrt_nonneg _))]
          exact hbound r (le_of_lt hr) τ hτ
        · rw [indicator_of_notMem hτ, norm_zero]
          exact mul_nonneg (weightedIntegral_nonneg _ _) (Real.sqrt_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rcases hτ.2.eq_or_lt with rfl | hτb
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hr : 0 < r := hr
          rw [indicator_of_notMem fun h ↦ by linarith [h.2]]
        · have h1 : Tendsto (fun r ↦ τ + r) (𝓝[>] 0) (𝓝[I] τ) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : Continuous fun r : ℝ ↦ τ + r := by fun_prop
              simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hτb)] with r hr
              exact hI ⟨by linarith [hτ.1, hr.1], by linarith [hr.2]⟩
          have h2 := (((htend τ (hI hτ)).comp h1).sqrt).const_mul (weightedIntegral s (u τ))
          rw [Real.sqrt_zero, mul_zero] at h2
          refine squeeze_zero (fun r ↦ indicator_nonneg (fun τ _ ↦
            mul_nonneg (weightedIntegral_nonneg _ _) (Real.sqrt_nonneg _)) τ) (fun r ↦ ?_) h2
          exact indicator_le_self' (fun _ _ ↦
            mul_nonneg (weightedIntegral_nonneg _ _) (Real.sqrt_nonneg _)) τ
    rw [integral_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (hsub r (le_of_lt hr))]

/-- **Convergence of the form with translated test functions**: if `W(t) = ζ v(t)`, then `∫_a^{b−r}
E_{K(τ)}(u(τ), W(τ + r)) dτ → ∫_a^b E_{K(τ)}(u(τ), W(τ)) dτ` as `r → 0+`, and the integrals of the
absolute values are bounded. -/
theorem HasParabolicEnergy.tendsto_integral_nonlocalForm_translation (hd : 0 < d) (hs : 0 < s)
    (hs1 : s < 1) (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω)
    (hu : HasParabolicEnergy s I Ω u) (hv : HasParabolicEnergy s I Ω v) (hζ : LipschitzWith L ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ I) :
    (∃ M : ℝ, ∀ r, 0 ≤ r →
      IntegrableOn (fun τ ↦ nonlocalForm (K τ) (u τ) fun x ↦ ζ x * v (τ + r) x) (Icc a (b - r)) ∧
        ∫ τ in Icc a (b - r), |nonlocalForm (K τ) (u τ) fun x ↦ ζ x * v (τ + r) x| ≤ M) ∧
      Tendsto (fun r ↦ ∫ τ in Icc a (b - r), nonlocalForm (K τ) (u τ) fun x ↦ ζ x * v (τ + r) x)
        (𝓝[>] 0) (𝓝 (∫ τ in Icc a b, nonlocalForm (K τ) (u τ) fun x ↦ ζ x * v τ x)) := by
  obtain ⟨C, hC, hζC, hCΩ⟩ := exists_compact_between hζc hΩ hζΩ
  obtain ⟨D, hD, hCD, hDΩ⟩ := exists_compact_between hC hΩ hCΩ
  obtain ⟨B, hB, hbd⟩ := exists_abs_nonlocalForm_le_young (d := d) hs Lam A hζc hC hζC
  set W : ℝ → E → ℝ := fun t x ↦ ζ x * v t x with hWdef
  set Φ : ℝ → ℝ → ℝ := fun τ t ↦ nonlocalForm (K τ) (u τ) (W t) with hΦdef
  have hW : Measurable (Function.uncurry W) :=
    (hζ.continuous.measurable.comp measurable_snd).mul hv.measurable
  have hΦm : StronglyMeasurable (Function.uncurry Φ) := by
    refine stronglyMeasurable_nonlocalForm (X := ℝ × ℝ) (K := fun p ↦ K p.1) (u := fun p ↦ u p.1)
      (φ := fun p ↦ W p.2) ?_ ?_ ?_
    · exact hK.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    · exact hu.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    · exact hW.comp (measurable_fst.snd.prodMk measurable_snd)
  have hW0 : ∀ t, ∀ x ∉ tsupport ζ, W t x = 0 := fun t x hx ↦ by
    simp only [hWdef, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  -- the good times
  have hgood : ∀ᵐ t, t ∈ Icc a b → HasLocalEnergy s (interior D) (u t) ∧
      IsNonlocalTest s (interior D) (W t) ∧ IsNonlocalKernel s lam Lam A (K t) := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hu.ae_hasLocalEnergy hDΩ hD hI, hv.ae_hasLocalEnergy hDΩ hD hI,
      ae_restrict_of_ae hK.kernel] with t h1 h2 h3
    exact ⟨h1, h2.isNonlocalTest_mul hs hs1 isOpen_interior hζ hζc
      ((hζC.trans interior_subset).trans hCD), h3⟩
  have hgood' : ∀ r : ℝ, ∀ᵐ τ, τ + r ∈ Icc a b → IsNonlocalTest s (interior D) (W (τ + r)) :=
    fun r ↦ ((measurePreserving_add_right volume r).quasiMeasurePreserving.ae hgood).mono
      fun τ h hτ ↦ (h hτ).2.1
  -- the energies
  set P : ℝ → ℝ := fun t ↦ localEnergySq s C (u t) with hP
  set T : ℝ → ℝ := fun t ↦ weightedIntegral s (u t) with hT
  set q : ℝ → ℝ := fun t ↦ gagliardoSq s (W t) + ∫ x, W t x ^ 2 with hq
  have hP0 : ∀ t, 0 ≤ P t := fun t ↦ localEnergySq_nonneg _ _ _
  have hT0 : ∀ t, 0 ≤ T t := fun t ↦ weightedIntegral_nonneg _ _
  have hq0 : ∀ t, 0 ≤ q t := fun t ↦ add_nonneg (gagliardoSq_nonneg _ _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hPi : IntegrableOn P (Icc a b) := hu.integrableOn_localEnergySq hCΩ hC hI
  have hTi : IntegrableOn T (Icc a b) := hu.integrableOn_weightedIntegral hI
  have hqi : IntegrableOn q (Icc a b) := by
    obtain ⟨i1, i2⟩ := hv.integrable_cutoff_energy hd hs hs1 hζ hζc hΩ hζΩ hI
    exact i1.integral_prod_left.add i2.integral_prod_left
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ t ∈ Icc a b, ∫ x, W t x ^ 2 ≤ S := by
    obtain ⟨h1, h2⟩ := hv.cutoff_memLp_tendsto hζ.continuous hζc hζΩ
    have h3 : ContinuousOn (fun t ↦ ∫ x, W t x ^ 2) (Icc a b) := by
      simpa only [sq] using (continuousOn_integral_mul_of_tendsto_sq h1 h1 h2 h2).mono hI
    obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn h3
    exact ⟨S, fun t ht ↦ (le_abs_self _).trans (hS t ht)⟩
  have hsub : ∀ r : ℝ, 0 ≤ r → Icc a (b - r) ⊆ Icc a b := fun r hr ↦
    Icc_subset_Icc le_rfl (by linarith)
  have hshift : ∀ r : ℝ, 0 ≤ r → ∀ τ ∈ Icc a (b - r), τ + r ∈ Icc a b := fun r hr τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hm1 (r : ℝ) : AEStronglyMeasurable (fun τ ↦ Φ τ (τ + r)) volume :=
    (hΦm.comp_measurable (by fun_prop : Measurable fun τ : ℝ ↦ (τ, τ + r))).aestronglyMeasurable
  -- the uniform bound
  have hfirst : ∀ r, 0 ≤ r → IntegrableOn (fun τ ↦ Φ τ (τ + r)) (Icc a (b - r)) ∧
      ∫ τ in Icc a (b - r), |Φ τ (τ + r)| ≤ B * ((∫ t in Icc a b, P t) + (∫ t in Icc a b, q t) +
        (∫ t in Icc a b, T t) * √S) := fun r hr ↦ by
    obtain ⟨j1, j2⟩ := setIntegral_shift_le hr hq0 hqi
    have iP := hPi.mono_set (hsub r hr)
    have iT := (hTi.mono_set (hsub r hr)).mul_const √S
    have iPq : IntegrableOn (fun τ ↦ P τ + q (τ + r)) (Icc a (b - r)) := iP.add j1
    have iall : IntegrableOn (fun τ ↦ B * (P τ + q (τ + r) + T τ * √S)) (Icc a (b - r)) :=
      (iPq.add iT).const_mul B
    have hpt : ∀ᵐ τ ∂volume.restrict (Icc a (b - r)),
        ‖Φ τ (τ + r)‖ ≤ B * (P τ + q (τ + r) + T τ * √S) := by
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_of_ae (hgood' r),
        ae_restrict_mem measurableSet_Icc] with τ h1 h2 hτ
      obtain ⟨g1, -, g3⟩ := h1 (hsub r hr hτ)
      have h3 := hbd lam (interior D) (K τ) (u τ) (W (τ + r)) g3 isOpen_interior hCD g1
        (h2 (hshift r hr τ hτ)) (hW0 _) 1 one_pos
      rw [one_mul, inv_one, one_mul] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hB.le)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS _ (hshift r hr τ hτ))) (hT0 τ)
    refine ⟨iall.mono' (hm1 r).restrict hpt, ?_⟩
    refine (integral_mono_ae (iall.mono' (hm1 r).restrict hpt).abs iall hpt).trans ?_
    rw [integral_const_mul, integral_add iPq iT, integral_add iP j1, integral_mul_const]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ j2) ?_) hB.le
    · exact setIntegral_mono_set hPi (.of_forall hP0) (.of_forall fun _ hx ↦ hsub r hr hx)
    · exact mul_le_mul_of_nonneg_right (setIntegral_mono_set hTi (.of_forall hT0)
        (.of_forall fun _ hx ↦ hsub r hr hx)) (Real.sqrt_nonneg _)
  refine ⟨⟨_, hfirst⟩, ?_⟩
  -- the error of the translation
  obtain ⟨hQi, hQ⟩ := hv.tendsto_cutoff_translation hd hs hs1 hΩ hζ hζc hζΩ hI
  obtain ⟨hRi, hR⟩ := hu.tendsto_weightedIntegral_mul_translation hv hζ.continuous hζc hζΩ hI hS
  set Q : ℝ → ℝ := fun r ↦ ∫ τ in Icc a (b - r),
    (gagliardoSq s (W (τ + r) - W τ) + ∫ x, (W (τ + r) - W τ) x ^ 2) with hQdef
  set R : ℝ → ℝ := fun r ↦ ∫ τ in Icc a (b - r), T τ * √(∫ x, (W (τ + r) - W τ) x ^ 2) with hRdef
  have h0 : IntegrableOn (fun τ ↦ Φ τ τ) (Icc a b) := by
    have := (hfirst 0 le_rfl).1
    simpa only [add_zero, sub_zero] using this
  have herr : ∀ r, 0 ≤ r → ∀ δ, 0 < δ →
      |(∫ τ in Icc a (b - r), Φ τ (τ + r)) - ∫ τ in Icc a (b - r), Φ τ τ| ≤
        B * (δ * (∫ t in Icc a b, P t) + δ⁻¹ * Q r + R r) := fun r hr δ hδ ↦ by
    have i1 := (hfirst r hr).1
    have i2 := h0.mono_set (hsub r hr)
    have iP := (hPi.mono_set (hsub r hr)).const_mul δ
    have iPQ : IntegrableOn (fun τ ↦ δ * P τ + δ⁻¹ * (gagliardoSq s (W (τ + r) - W τ) +
      ∫ x, (W (τ + r) - W τ) x ^ 2)) (Icc a (b - r)) := iP.add ((hQi r hr).const_mul δ⁻¹)
    have iall : IntegrableOn (fun τ ↦ B * (δ * P τ + δ⁻¹ * (gagliardoSq s (W (τ + r) - W τ) +
        ∫ x, (W (τ + r) - W τ) x ^ 2) + T τ * √(∫ x, (W (τ + r) - W τ) x ^ 2))) (Icc a (b - r)) :=
      (iPQ.add (hRi r hr)).const_mul B
    have hpt : ∀ᵐ τ ∂volume.restrict (Icc a (b - r)), |Φ τ (τ + r) - Φ τ τ| ≤
        B * (δ * P τ + δ⁻¹ * (gagliardoSq s (W (τ + r) - W τ) +
          ∫ x, (W (τ + r) - W τ) x ^ 2) + T τ * √(∫ x, (W (τ + r) - W τ) x ^ 2)) := by
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_of_ae (hgood' r),
        ae_restrict_mem measurableSet_Icc] with τ h1 h2 hτ
      obtain ⟨g1, g2, g3⟩ := h1 (hsub r hr hτ)
      have g4 := h2 (hshift r hr τ hτ)
      simp only [hΦdef]
      rw [← nonlocalForm_sub_right hs g3 g1 isOpen_interior g4 g2]
      exact hbd lam (interior D) (K τ) (u τ) _ g3 isOpen_interior hCD g1 (g4.sub g2)
        (fun x hx ↦ by rw [Pi.sub_apply, hW0 _ x hx, hW0 _ x hx, sub_zero]) δ hδ
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (i1.sub i2).abs iall hpt).trans ?_)
    rw [integral_const_mul, integral_add iPQ (hRi r hr), integral_add iP
      ((hQi r hr).const_mul δ⁻¹), integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left ?_ hδ.le) _) _) hB.le
    exact setIntegral_mono_set hPi (.of_forall hP0) (.of_forall fun _ hx ↦ hsub r hr hx)
  have hErr : Tendsto (fun r ↦ (∫ τ in Icc a (b - r), Φ τ (τ + r)) -
      ∫ τ in Icc a (b - r), Φ τ τ) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set p := ∫ t in Icc a b, P t with hp
    have hp0 : 0 ≤ p := integral_nonneg fun t ↦ hP0 t
    set δ := ε / (2 * B * (p + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have h1 : Tendsto (fun r ↦ B * (δ⁻¹ * Q r + R r)) (𝓝[>] 0) (𝓝 0) := by
      have := ((hQ.const_mul δ⁻¹).add hR).const_mul B
      simpa only [mul_zero, add_zero] using this
    filter_upwards [h1.eventually (Iio_mem_nhds (half_pos hε)), self_mem_nhdsWithin] with r h2 hr
    have h3 := herr r (le_of_lt hr) δ hδ
    have h4 : B * (δ * p) ≤ ε / 2 := by
      have : B * (δ * p) = ε / 2 * (p / (p + 1)) := by rw [hδdef]; field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h5 : B * (δ⁻¹ * Q r + R r) < ε / 2 := h2
    rw [Real.dist_eq, sub_zero]
    refine h3.trans_lt ?_
    linarith
  have hmain : Tendsto (fun r ↦ ∫ τ in Icc a (b - r), Φ τ τ) (𝓝[>] 0)
      (𝓝 (∫ τ in Icc a b, Φ τ τ)) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := fun τ ↦ Φ τ τ) (by rwa [uIcc_of_le hab.le])
    have h2 : Tendsto (fun r ↦ b - r) (𝓝[>] 0) (𝓝[uIcc a b] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ ↦ b - r := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with r hr
        rw [uIcc_of_le hab.le]
        exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h3 := (h1 b right_mem_uIcc).tendsto.comp h2
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at h3
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with r hr
    rw [Function.comp_apply, intervalIntegral.integral_of_le (by linarith [hr.2]),
      ← integral_Icc_eq_integral_Ioc]
  have := hErr.add hmain
  simpa only [sub_add_cancel, zero_add] using this

/-- **Integrability in time of the form** with the test functions `ζ v(t)`. -/
theorem HasParabolicEnergy.integrableOn_nonlocalForm_cutoff (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω)
    (hu : HasParabolicEnergy s I Ω u) (hv : HasParabolicEnergy s I Ω v) (hζ : LipschitzWith L ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) {a b : ℝ} (hab : a ≤ b)
    (hI : Icc a b ⊆ I) :
    IntegrableOn (fun τ ↦ nonlocalForm (K τ) (u τ) fun x ↦ ζ x * v τ x) (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨⟨M, hM⟩, -⟩ := hu.tendsto_integral_nonlocalForm_translation hd hs hs1 hK hΩ hv hζ hζc
    hζΩ hab hI
  simpa only [add_zero, sub_zero] using (hM 0 le_rfl).1

/-- **The energy inequality for truncations**, from the equation tested with the functions
`ζ (u(t) − k)₊`. The admissible test functions of the problem do not matter. -/
theorem HasParabolicEnergy.integral_sq_posPart_add_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω)
    (hu : HasParabolicEnergy s I Ω u) (hζ : LipschitzWith L ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) (hζ0 : ∀ x, 0 ≤ ζ x) {a b : ℝ}
    (hab : a ≤ b) (hI : Icc a b ⊆ I) (k : ℝ)
    (htest : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ c ∈ Icc a t,
      (∫ x, u t x * (ζ x * max (u t x - k) 0)) - (∫ x, u c x * (ζ x * max (u t x - k) 0)) +
        (∫ τ in c..t, nonlocalForm (K τ) (u τ) fun x ↦ ζ x * max (u t x - k) 0) ≤ 0) :
    1 / 2 * (∫ x, ζ x * max (u b x - k) 0 ^ 2) +
        (∫ t in a..b, nonlocalForm (K t) (u t) fun x ↦ ζ x * max (u t x - k) 0) ≤
      1 / 2 * ∫ x, ζ x * max (u a x - k) 0 ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hv := hu.max_sub hs k
  have hut (t : ℝ) : Measurable (u t) := hu.measurable.comp measurable_prodMk_left
  obtain ⟨⟨M, hM⟩, hlim⟩ := hu.tendsto_integral_nonlocalForm_translation hd hs hs1 hK hΩ hv hζ hζc
    hζΩ hab hI
  have hm : StronglyMeasurable (Function.uncurry fun τ t ↦
      nonlocalForm (K τ) (u τ) fun x ↦ ζ x * max (u t x - k) 0) := by
    refine stronglyMeasurable_nonlocalForm (X := ℝ × ℝ) (K := fun p ↦ K p.1) (u := fun p ↦ u p.1)
      (φ := fun p x ↦ ζ x * max (u p.2 x - k) 0) ?_ ?_ ?_
    · exact hK.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    · exact hu.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    · exact (hζ.continuous.measurable.comp measurable_snd).mul
        (hv.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have h1 : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ c ∈ Icc a t,
      1 / 2 * (∫ x, ζ x * max (u t x - k) 0 ^ 2) - 1 / 2 * (∫ x, ζ x * max (u c x - k) 0 ^ 2) +
        ∫ τ in c..t, nonlocalForm (K τ) (u τ) (fun x ↦ ζ x * max (u t x - k) 0) ≤ 0 := by
    filter_upwards [htest, ae_restrict_mem measurableSet_Icc] with t ht htI c hc
    have h3 := half_integral_sq_posPart_sub_le hζ.continuous hζc hζ0
      (hu.memLp _ hζΩ hζc t (hI htI)) (hu.memLp _ hζΩ hζc c (hI ⟨hc.1, hc.2.trans htI.2⟩))
      (hut t) (hut c) k
    linarith [ht c hc]
  have := le_of_forall_increment_le hab hm
    ((hv.continuousOn_integral_cutoff_sq hζ.continuous hζc hζΩ).mono hI) h1
    (fun r hr _ ↦ hM r hr.le) hlim
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  linarith

/-- **The energy inequality for truncations**: a subsolution `u` of `∂ₜu + L_{K(t)} u ≤ 0` on
`I × Ω` satisfies
`½ ∫ ζ (u(b) − k)₊² + ∫_a^b E_{K(t)}(u(t), ζ (u(t) − k)₊) dt ≤ ½ ∫ ζ (u(a) − k)₊²` for Lipschitz
functions `ζ ≥ 0` with compact support in `Ω`. -/
theorem IsParabolicNonlocalSub.integral_sq_posPart_add_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω)
    (hu : IsParabolicNonlocalSub s I Ω K 0 u) (hζ : LipschitzWith L ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) (hζ0 : ∀ x, 0 ≤ ζ x) {a b : ℝ}
    (hab : a ≤ b) (hI : Icc a b ⊆ I) (k : ℝ) :
    1 / 2 * (∫ x, ζ x * max (u b x - k) 0 ^ 2) +
        (∫ t in a..b, nonlocalForm (K t) (u t) fun x ↦ ζ x * max (u t x - k) 0) ≤
      1 / 2 * ∫ x, ζ x * max (u a x - k) 0 ^ 2 := by
  obtain ⟨D, hD, hζD, hDΩ⟩ := exists_compact_between hζc hΩ hζΩ
  refine hu.1.integral_sq_posPart_add_le hd hs hs1 hK hΩ hζ hζc hζΩ hζ0 hab hI k ?_
  filter_upwards [(hu.1.max_sub hs k).ae_hasLocalEnergy hDΩ hD hI, ae_restrict_mem
    measurableSet_Icc]
    with t ht htI c hc
  have hφ := (ht.isNonlocalTest_mul hs hs1 isOpen_interior hζ hζc hζD).mono
    (interior_subset.trans hDΩ)
  have h2 := hu.2 c t hc.2 ((Icc_subset_Icc hc.1 htI.2).trans hI) _ hφ fun x ↦
    mul_nonneg (hζ0 x) (le_max_right _ _)
  simpa only [Pi.zero_apply, zero_mul, integral_zero, intervalIntegral.integral_zero] using h2

end EllipticRegularity
