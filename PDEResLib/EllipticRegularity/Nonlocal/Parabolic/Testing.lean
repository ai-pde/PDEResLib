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
    (∫ t in Icc a b, {p : ℝ × ℝ | p.1 ≤ p.2 - a}.indicator (fun p ↦ Φ (p.2 - p.1) p.2) (r, t) =
        ∫ τ in Icc a (b - r), Φ τ (τ + r)) ∧
      (IntegrableOn (fun τ ↦ Φ τ (τ + r)) (Icc a (b - r)) → IntegrableOn (fun t ↦
        {p : ℝ × ℝ | p.1 ≤ p.2 - a}.indicator (fun p ↦ Φ (p.2 - p.1) p.2) (r, t)) (Icc a b)) := by
  have e (t : ℝ) : (Icc a b).indicator (fun t ↦ {p : ℝ × ℝ | p.1 ≤ p.2 - a}.indicator
      (fun p ↦ Φ (p.2 - p.1) p.2) (r, t)) t =
        (Icc a (b - r)).indicator (fun τ ↦ Φ τ (τ + r)) (t - r) := by
    simp only [indicator, mem_Icc, mem_ofPred_eq, sub_add_cancel, ← ite_and]
    exact if_congr ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1.2]⟩, fun h ↦
      ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1]⟩⟩ rfl rfl
  constructor
  · rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    simp only [e]
    exact integral_sub_right_eq_self _ r
  · intro h
    rw [← integrable_indicator_iff measurableSet_Icc] at h ⊢
    exact (h.comp_sub_right r).congr (.of_forall fun t ↦ (e t).symm)

/-- The integral of the increments `g(t) − g(t − h)` over `[a, b]` is the difference of the
integrals of `g` over `[b − h, b]` and `[a − h, a]`. -/
private theorem le_integral_sub_shift {g : ℝ → ℝ} (hg : Continuous g) {a b h m c : ℝ} (hab : a ≤ b)
    (hh : 0 ≤ h) (hm : ∀ t ∈ Icc (b - h) b, m ≤ g t) (hc : ∀ t ∈ Icc (a - h) a, g t ≤ c) :
    h * m - h * c ≤ ∫ t in Icc a b, (g t - g (t - h)) := by
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := hg.intervalIntegrable x y
  have e1 := intervalIntegral.integral_mono_on (sub_le_self b hh) intervalIntegrable_const
    (hi _ _) hm
  have e2 := intervalIntegral.integral_mono_on (sub_le_self a hh) (hi _ _)
    intervalIntegrable_const hc
  simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e1 e2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (hi _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hi _ _) (hi _ _) (hi _ _)]
  linarith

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
  -- the continuous extension of `G` by constants
  set g : ℝ → ℝ := fun t ↦ G (max (min t b) a) with hgdef
  have hg : Continuous g := hG.comp_continuous (by fun_prop) fun t ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) hab.le⟩
  have hgb : g b = G b := by simp [hgdef, hab.le]
  -- a small time step
  obtain ⟨h₀, hh₀, hh₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h3.eventually (Ici_mem_nhds (show ℓ - ε / 2 < ℓ by linarith)))
  obtain ⟨h₁, hh₁, hh₁'⟩ := Metric.continuous_iff.1 hg b ε hε
  obtain ⟨h, hpos, hlt⟩ := exists_between (lt_min (lt_min hh₀ hh₁) (sub_pos.2 hab))
  obtain ⟨⟨hle0, hle1⟩, hle2⟩ := (lt_min_iff.1 hlt).imp_left lt_min_iff.1
  set F : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 ≤ p.2 - a}.indicator fun p ↦ Φ (p.2 - p.1) p.2 with hF
  have hFm : StronglyMeasurable F := (hΦ.comp_measurable
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2))).indicator
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hFint : Integrable F ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Icc a b))) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (setIntegral_indicator_shift hr.1.le).2 (h2 r hr.1 (hr.2.trans hle2.le)).1
    · refine Integrable.mono' (integrable_const M)
        (hFm.norm.integral_prod_right' (ν := volume.restrict (Icc a b))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine le_trans (le_of_eq ?_) (h2 r hr.1 (hr.2.trans hle2.le)).2
      rw [← (setIntegral_indicator_shift (Φ := fun τ t ↦ |Φ τ t|) hr.1.le).1]
      simp only [hF, norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
  have hinner (t : ℝ) (ht : t ∈ Icc a b) :
      ∫ r in Ioc 0 h, F (r, t) = ∫ τ in (max (t - h) a)..t, Φ τ t := by
    have e : Ioc 0 h ∩ Iic (t - a) = Ioc 0 (t - max (t - h) a) := by
      rw [Ioc_inter_Iic, ← min_sub_sub_left, sub_sub_cancel]
    have h4 := intervalIntegral.integral_comp_sub_left (fun τ ↦ Φ τ t) t (a := 0)
      (b := t - max (t - h) a)
    rw [sub_sub_cancel, sub_zero] at h4
    rw [← h4, intervalIntegral.integral_of_le (sub_nonneg.2 (max_le (by linarith) ht.1)), ← e]
    exact setIntegral_indicator measurableSet_Iic
  have ig : IntegrableOn (fun t ↦ 1 / 2 * (g t - g (t - h))) (Icc a b) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have key : ∫ t in Icc a b, (1 / 2 * (g t - g (t - h)) + ∫ r in Ioc 0 h, F (r, t)) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with t ht htI
    have := ht _ ⟨le_max_right (t - h) a, max_le (by linarith) htI.1⟩
    simp only [hgdef, hinner t htI, min_eq_left htI.2, max_eq_left htI.1,
      min_eq_left (show t - h ≤ b by linarith [htI.2])]
    simp only [Pi.zero_apply]
    linarith
  rw [integral_add ig hFint.integral_prod_right, integral_const_mul,
    ← integral_integral_swap (f := fun r t ↦ F (r, t)) hFint] at key
  have hlow : h * (ℓ - ε / 2) ≤ ∫ r in Ioc 0 h, ∫ t in Icc a b, F (r, t) := by
    calc h * (ℓ - ε / 2) = ∫ _ in Ioc 0 h, (ℓ - ε / 2) := by simp [hpos.le]
      _ ≤ _ := by
        refine setIntegral_mono_on (integrable_const _) hFint.integral_prod_left measurableSet_Ioc
          fun r hr ↦ ?_
        rw [(setIntegral_indicator_shift hr.1.le).1]
        exact hh₀' ⟨hr.1, hr.2.trans_lt hle0⟩
  have hGlow := le_integral_sub_shift hg (m := G b - ε) (c := G a) hab.le hpos.le (fun t ht ↦ by
      have := (abs_lt.1 (hh₁' t (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [ht.1, ht.2]))).1
      linarith) fun t ht ↦ by simp [hgdef, ht.2, ht.2.trans hab.le]
  refine le_of_sub_nonpos (nonpos_of_mul_nonpos_right ?_ hpos)
  linarith

/-- Translation of a nonnegative integrable function on an interval. -/
private theorem setIntegral_shift_le {q : ℝ → ℝ} {a b r : ℝ} (hr : 0 ≤ r) (hq0 : ∀ t, 0 ≤ q t)
    (hq : IntegrableOn q (Icc a b)) : IntegrableOn (fun τ ↦ q (τ + r)) (Icc a (b - r)) ∧
      ∫ τ in Icc a (b - r), q (τ + r) ≤ ∫ t in Icc a b, q t := by
  have h2 := ((integrable_indicator_iff measurableSet_Icc).2 hq).comp_add_right r
  have e : ∀ τ ∈ Icc a (b - r), (Icc a b).indicator q (τ + r) = q (τ + r) := fun τ hτ ↦
    indicator_of_mem (show τ + r ∈ Icc a b from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) q
  refine ⟨h2.integrableOn.congr_fun e measurableSet_Icc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Icc e]
  refine (setIntegral_le_integral h2 (.of_forall fun τ ↦
    indicator_nonneg (fun t _ ↦ hq0 t) _)).trans_eq ?_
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
  have key {v : E → ℝ} (hv : MemLp v 2 (volume.restrict (tsupport ζ))) :=
    memLp_cutoff_mul hζ hM hζc.measurableSet (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) hv
  refine ⟨fun t ht ↦ (key (h.memLp _ hζΩ hζc t ht)).1, fun t ht ↦ ?_⟩
  have h1 := (h.tendsto _ hζΩ hζc t ht).const_mul (M ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun τ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simpa only [Pi.sub_apply, mul_sub] using
    (key ((h.memLp _ hζΩ hζc τ hτ).sub (h.memLp _ hζΩ hζc t ht))).2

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
  have hp {g : E → ℝ} (hgm : Measurable g) (hg : MemLp g 2 (volume.restrict (tsupport ζ))) :
      MemLp (fun x ↦ max (g x - k) 0) 2 (volume.restrict (tsupport ζ)) :=
    (hg.sub (memLp_const k)).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hi {g h : E → ℝ} (hg : MemLp g 2 (volume.restrict (tsupport ζ)))
      (hh : MemLp h 2 (volume.restrict (tsupport ζ))) : Integrable fun x ↦ ζ x * (g x * h x) :=
    (integrableOn_iff_integrable_of_support_subset fun x hx ↦
      subset_tsupport ζ (left_ne_zero_of_mul hx)).1
        ((hg.integrable_mul hh).bdd_mul hζ.aestronglyMeasurable (.of_forall hM))
  have pw := hp hwm hw
  have pw' := hp hwm' hw'
  have i1 := (hi pw pw).const_mul (1 / 2)
  have i2 := (hi pw' pw').const_mul (1 / 2)
  simp only [sq, mul_left_comm (w _), mul_left_comm (w' _)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2,
    ← integral_sub (hi hw pw) (hi hw' pw)]
  refine integral_mono (i1.sub i2) ((hi hw pw).sub (hi hw' pw)) fun x ↦ ?_
  have h1 : (w x - k) * max (w x - k) 0 = max (w x - k) 0 * max (w x - k) 0 := by
    rcases le_total (w x - k) 0 with h | h <;> simp [h]
  have h2 := mul_le_mul_of_nonneg_right (le_max_left (w' x - k) 0) (le_max_right (w x - k) 0)
  have h3 := mul_nonneg (hζ0 x) (sq_nonneg (max (w x - k) 0 - max (w' x - k) 0))
  have h4 := mul_le_mul_of_nonneg_left h2 (hζ0 x)
  simp only
  linear_combination 1 / 2 * h3 + h4 - ζ x * h1

/-- **Continuous paths in `L²` are uniformly continuous on compact intervals.** -/
private theorem exists_forall_sqrt_integral_sq_sub_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : ℝ → X → ℝ} {a b : ℝ} (hF : ∀ t ∈ Icc a b, MemLp (F t) 2 μ)
    (hF' : ∀ t ∈ Icc a b, Tendsto (fun τ ↦ ∫ x, (F τ x - F t x) ^ 2 ∂μ) (𝓝[Icc a b] t) (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, |t - t'| < ρ →
      √(∫ x, (F t x - F t' x) ^ 2 ∂μ) < η := by
  set G : Icc a b → Lp ℝ 2 μ := fun t ↦ (hF t t.2).toLp
  have hG (t t' : Icc a b) : dist (G t) (G t') = √(∫ x, (F t x - F t' x) ^ 2 ∂μ) := by
    have h := L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq
      ((hF t t.2).sub (hF t' t'.2))
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h
    rw [dist_edist, Lp.edist_toLp_toLp, h]
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t ↦
    tendsto_iff_dist_tendsto_zero.2 <| by
      simpa [hG] using ((tendsto_nhdsWithin_iff_subtype t.2 _ _).1 (hF' t t.2)).sqrt
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hGc) η hη
  exact ⟨ρ, hρ, fun t ht t' ht' h' ↦ (hG ⟨t, ht⟩ ⟨t', ht'⟩).symm.trans_lt (h h')⟩

/-- The energy norm of the translation of a cutoff by `r` tends to zero, after integration in
time. -/
private theorem HasParabolicEnergy.tendsto_cutoff_translation (hd : 0 < d) (hs : 0 < s)
    (hs1 : s < 1) (hΩ : IsOpen Ω) (hv : HasParabolicEnergy s I Ω v) (hζ : LipschitzWith L ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) {a b : ℝ} (hI : Icc a b ⊆ I) :
    (∀ r : ℝ, 0 ≤ r → IntegrableOn (fun τ ↦
        gagliardoSq s (fun x ↦ ζ x * v (τ + r) x - ζ x * v τ x) +
          ∫ x, (ζ x * v (τ + r) x - ζ x * v τ x) ^ 2) (Icc a (b - r))) ∧
      Tendsto (fun r ↦ ∫ τ in Icc a (b - r),
        (gagliardoSq s (fun x ↦ ζ x * v (τ + r) x - ζ x * v τ x) +
          ∫ x, (ζ x * v (τ + r) x - ζ x * v τ x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hvm := hv.measurable
  have hζm := hζ.continuous.measurable
  set H : ℝ → E × E → ℝ := fun t z ↦ (ζ z.1 * v t z.1 - ζ z.2 * v t z.2) *
    √(‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) with hH
  have hk (z : E × E) : √(‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) ^ 2 =
      ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := Real.sq_sqrt (by positivity)
  obtain ⟨i1, i2⟩ := hv.integrable_cutoff_energy hd hs hs1 hζ hζc hΩ hζΩ hI
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
  obtain ⟨j1, l1⟩ := tendsto_setIntegral_time_translation (ν := (volume : Measure (E × E)))
    (H := H) (by fun_prop) (i1.congr (.of_forall fun p ↦ by simp only [hH, mul_pow, hk]))
  obtain ⟨j2, l2⟩ := tendsto_setIntegral_time_translation (ν := (volume : Measure E))
    (H := fun t x ↦ ζ x * v t x) (by fun_prop) i2
  have e1 (r τ : ℝ) : ∫ z, (H (τ + r) z - H τ z) ^ 2 =
      gagliardoSq s (fun x ↦ ζ x * v (τ + r) x - ζ x * v τ x) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hH, ← sub_mul, mul_pow, hk]
    ring
  simp only [e1] at j1 l1
  refine ⟨fun r hr ↦ (j1 r hr).add (j2 r hr), ?_⟩
  have h := l1.add l2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (integral_add (j1 r (le_of_lt hr)) (j2 r (le_of_lt hr))).symm

/-- **A bound of the form along a path of test functions** `w(t)` with supports in a fixed compact
set and `‖w(t)‖₂ ≤ m`, integrated in time. -/
private theorem HasParabolicEnergy.exists_setIntegral_abs_nonlocalForm_le (hs : 0 < s)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hu : HasParabolicEnergy s I Ω u)
    {S C D : Set E} (hS : IsCompact S) (hC : IsCompact C) (hD : IsCompact D)
    (hSC : S ⊆ interior C) (hCD : C ⊆ interior D) (hDΩ : D ⊆ Ω) {a b : ℝ} (hI : Icc a b ⊆ I) :
    ∃ B : ℝ, 0 < B ∧ ∀ J ⊆ Icc a b, MeasurableSet J → ∀ w : ℝ → E → ℝ,
      Measurable (Function.uncurry w) →
      (∀ᵐ τ ∂volume.restrict J, IsNonlocalTest s (interior D) (w τ)) →
      (∀ τ, ∀ x ∉ S, w τ x = 0) →
      IntegrableOn (fun τ ↦ gagliardoSq s (w τ) + ∫ x, w τ x ^ 2) J →
      ∀ m, 0 ≤ m → (∀ τ ∈ J, √(∫ x, w τ x ^ 2) ≤ m) →
      IntegrableOn (fun τ ↦ nonlocalForm (K τ) (u τ) (w τ)) J ∧ ∀ δ, 0 < δ →
        ∫ τ in J, |nonlocalForm (K τ) (u τ) (w τ)| ≤
          B * (δ * (∫ t in Icc a b, localEnergySq s C (u t)) +
            δ⁻¹ * (∫ τ in J, (gagliardoSq s (w τ) + ∫ x, w τ x ^ 2)) +
              (∫ t in Icc a b, weightedIntegral s (u t)) * m) := by
  obtain ⟨B, hB, hbd⟩ := exists_abs_nonlocalForm_le_young (d := d) hs Lam A hS hC hSC
  refine ⟨B, hB, fun J hJ hJm w hw hwt hw0 hN m hm0 hm ↦ ?_⟩
  have hP := hu.integrableOn_localEnergySq (hCD.trans (interior_subset.trans hDΩ)) hC hI
  have hT := hu.integrableOn_weightedIntegral hI
  have hpt (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ τ ∂volume.restrict J, ‖nonlocalForm (K τ) (u τ) (w τ)‖ ≤
      B * (δ * localEnergySq s C (u τ) + δ⁻¹ * (gagliardoSq s (w τ) + ∫ x, w τ x ^ 2) +
        weightedIntegral s (u τ) * m) := by
    filter_upwards [hwt, ae_restrict_of_ae_restrict_of_subset hJ (hu.ae_hasLocalEnergy hDΩ hD hI),
      ae_restrict_of_ae hK.kernel, ae_restrict_mem hJm] with τ h1 h2 h3 hτ
    refine (hbd lam _ _ _ _ h3 isOpen_interior hCD h2 h1 (hw0 τ) δ hδ).trans ?_
    have := weightedIntegral_nonneg s (u τ)
    gcongr
    exact hm τ hτ
  have i1 (δ : ℝ) := (hP.mono_set hJ).integrable.const_mul δ
  have i2 (δ : ℝ) := (i1 δ).add (hN.integrable.const_mul δ⁻¹)
  have i3 := (hT.mono_set hJ).integrable.mul_const m
  have hi : IntegrableOn (fun τ ↦ nonlocalForm (K τ) (u τ) (w τ)) J :=
    (((i2 1).add i3).const_mul B).mono' (stronglyMeasurable_nonlocalForm hK.measurable
      hu.measurable hw).aestronglyMeasurable (hpt 1 one_pos)
  refine ⟨hi, fun δ hδ ↦ ?_⟩
  refine (integral_mono_ae hi.abs (((i2 δ).add i3).const_mul B) (hpt δ hδ)).trans ?_
  rw [integral_const_mul, integral_add' (i2 δ) i3, integral_add' (i1 δ) (hN.const_mul _),
    integral_const_mul, integral_const_mul, integral_mul_const]
  gcongr
  · exact .of_forall fun _ ↦ localEnergySq_nonneg _ _ _
  · exact .of_forall fun _ ↦ weightedIntegral_nonneg _ _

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
  obtain ⟨B, hB, key⟩ := hu.exists_setIntegral_abs_nonlocalForm_le hs hK hζc hC hD hζC hCD hDΩ hI
  set W : ℝ → E → ℝ := fun t x ↦ ζ x * v t x with hWdef
  set Φ : ℝ → ℝ → ℝ := fun τ t ↦ nonlocalForm (K τ) (u τ) (W t) with hΦdef
  have hvm := hv.measurable
  have hζm := hζ.continuous.measurable
  have hWr (r : ℝ) : Measurable (Function.uncurry fun τ ↦ W (τ + r)) := by fun_prop
  have hW0 (t : ℝ) : ∀ x ∉ tsupport ζ, W t x = 0 := fun x hx ↦ by
    simp only [hWdef, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨hmem, htend⟩ := hv.cutoff_memLp_tendsto hζ.continuous hζc hζΩ
  have hsub {r : ℝ} (hr : 0 ≤ r) : Icc a (b - r) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have hshift {r : ℝ} (hr : 0 ≤ r) {τ : ℝ} (hτ : τ ∈ Icc a (b - r)) : τ + r ∈ Icc a b :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have htest : ∀ᵐ t ∂volume.restrict (Icc a b), IsNonlocalTest s (interior D) (W t) :=
    (hv.ae_hasLocalEnergy hDΩ hD hI).mono fun t h ↦ h.isNonlocalTest_mul hs hs1
      isOpen_interior hζ hζc ((hζC.trans interior_subset).trans hCD)
  have htestr {r : ℝ} (hr : 0 ≤ r) :
      ∀ᵐ τ ∂volume.restrict (Icc a (b - r)), IsNonlocalTest s (interior D) (W (τ + r)) :=
    (ae_restrict_iff' measurableSet_Icc).2 <|
      ((measurePreserving_add_right volume r).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Icc).1 htest)).mono fun τ h hτ ↦ h (hshift hr hτ)
  obtain ⟨i1, i2⟩ := hv.integrable_cutoff_energy hd hs hs1 hζ hζc hΩ hζΩ hI
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_integral_mul_of_tendsto_sq hmem hmem htend htend).mono hI).sqrt)
  simp only [← sq] at hm
  have hfirst (r : ℝ) (hr : 0 ≤ r) := by
    obtain ⟨j1, j2⟩ := setIntegral_shift_le hr (fun t ↦ add_nonneg (gagliardoSq_nonneg s (W t))
      (integral_nonneg fun x ↦ sq_nonneg (W t x))) (i1.integral_prod_left.add i2.integral_prod_left)
    obtain ⟨k1, k2⟩ := key _ (hsub hr) measurableSet_Icc _ (hWr r) (htestr hr) (fun τ ↦ hW0 _) j1 m
      ((norm_nonneg _).trans (hm a (left_mem_Icc.2 hab.le))) fun τ hτ ↦
        (le_abs_self _).trans (hm _ (hshift hr hτ))
    exact And.intro k1 ((k2 1 one_pos).trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (add_le_add_right (mul_le_mul_of_nonneg_left j2 (by positivity)) _) _) hB.le))
  refine ⟨⟨_, hfirst⟩, ?_⟩
  -- the error of the translation
  have h0 : IntegrableOn (fun τ ↦ Φ τ τ) (Icc a b) := by simpa using (hfirst 0 le_rfl).1
  obtain ⟨hQi, hQ⟩ := hv.tendsto_cutoff_translation hd hs hs1 hΩ hζ hζc hζΩ hI
  have herr : Tendsto (fun r ↦ (∫ τ in Icc a (b - r), Φ τ (τ + r)) - ∫ τ in Icc a (b - r), Φ τ τ)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (half_pos hε)
      (B * ((∫ t in Icc a b, localEnergySq s C (u t)) + ∫ t in Icc a b, weightedIntegral s (u t)))
    obtain ⟨ρ, hρ, hη'⟩ := exists_forall_sqrt_integral_sq_sub_lt (fun t ht ↦ hmem t (hI ht))
      (fun t ht ↦ (htend t (hI ht)).mono_left (nhdsWithin_mono t hI)) hη
    have hQ' := hQ.const_mul (B * η⁻¹)
    rw [mul_zero] at hQ'
    filter_upwards [hQ'.eventually_lt_const (half_pos hε), Ioo_mem_nhdsGT hρ] with r h2 hr
    have hr0 := hr.1.le
    have htest' := ae_restrict_of_ae_restrict_of_subset (hsub hr0) htest
    have hk := (key _ (hsub hr0) measurableSet_Icc (fun τ ↦ W (τ + r) - W τ) (by fun_prop)
      (by filter_upwards [htestr hr0, htest'] with τ g1 g2 using g1.sub g2)
      (fun τ x hx ↦ by rw [Pi.sub_apply, hW0 _ x hx, hW0 _ x hx, sub_zero]) (hQi r hr0) η hη.le
      fun τ hτ ↦ (hη' _ (hshift hr0 hτ) _ (hsub hr0 hτ) (by
        rw [add_sub_cancel_left, abs_of_pos hr.1]; exact hr.2)).le).2 η hη
    rw [dist_zero_right, ← integral_sub (hfirst r hr0).1 (h0.mono_set (hsub hr0))]
    refine (norm_integral_le_integral_norm _).trans_lt (lt_of_eq_of_lt (integral_congr_ae ?_)
      (hk.trans_lt ?_))
    · filter_upwards [htestr hr0, htest', ae_restrict_of_ae_restrict_of_subset (hsub hr0)
        (hu.ae_hasLocalEnergy hDΩ hD hI), ae_restrict_of_ae hK.kernel] with τ g1 g2 g3 g4
      rw [nonlocalForm_sub_right hs g4 g3 isOpen_interior g1 g2, Real.norm_eq_abs]
    · simp only [hWdef, Pi.sub_apply, Pi.sub_def]
      linarith
  have hlim : Tendsto (fun r ↦ ∫ τ in Icc a (b - r), Φ τ τ) (𝓝[>] 0)
      (𝓝 (∫ τ in Icc a b, Φ τ τ)) := by
    refine (intervalIntegral.continuousOn_primitive_Icc h0 b (right_mem_Icc.2 hab.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun r : ℝ ↦ b - r).tendsto'
        0 b (sub_zero b)).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simpa only [sub_add_cancel, zero_add] using herr.add hlim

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
  obtain ⟨⟨M, hM⟩, hlim⟩ := hu.tendsto_integral_nonlocalForm_translation hd hs hs1 hK hΩ hv hζ hζc
    hζΩ hab hI
  have hum := hu.measurable
  have hζm := hζ.continuous.measurable
  have hm : StronglyMeasurable (Function.uncurry fun τ t ↦
      nonlocalForm (K τ) (u τ) fun x ↦ ζ x * max (u t x - k) 0) :=
    stronglyMeasurable_nonlocalForm (X := ℝ × ℝ) (K := fun p ↦ K p.1) (u := fun p ↦ u p.1)
      (φ := fun p x ↦ ζ x * max (u p.2 x - k) 0)
      (hK.measurable.comp (measurable_fst.fst.prodMk measurable_snd)) (by fun_prop) (by fun_prop)
  have h1 : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ c ∈ Icc a t,
      1 / 2 * (∫ x, ζ x * max (u t x - k) 0 ^ 2) - 1 / 2 * (∫ x, ζ x * max (u c x - k) 0 ^ 2) +
        ∫ τ in c..t, nonlocalForm (K τ) (u τ) (fun x ↦ ζ x * max (u t x - k) 0) ≤ 0 := by
    filter_upwards [htest, ae_restrict_mem measurableSet_Icc] with t ht htI c hc
    have h3 := half_integral_sq_posPart_sub_le hζ.continuous hζc hζ0
      (hu.memLp _ hζΩ hζc t (hI htI)) (hu.memLp _ hζΩ hζc c (hI ⟨hc.1, hc.2.trans htI.2⟩))
      (by fun_prop) (by fun_prop) k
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
