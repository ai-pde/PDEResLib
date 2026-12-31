import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import PDEResLib.EllipticRegularity.Nonlocal.Energy.FaberKrahn
import PDEResLib.EllipticRegularity.Nonlocal.Equation.Dirichlet

/-!
# Global bounds for the nonlocal Dirichlet problem

Weak subsolutions of `L_K u ≤ f` in a bounded set `Ω ⊆ B_R` which vanish outside `Ω` are bounded by
`C R^{2s − d/q} ‖f‖_{L^q(Ω)}`, for `q > d/(2s)`, `q ≥ 2`.

## Main results

* `exists_integral_sq_le_volume_rpow_mul_gagliardoSq`: the **fractional Faber–Krahn inequality** on
  the whole space.
* `exists_ae_le_of_nonlocalForm_le`: the bound for data `f` with `(∫_S f²)^{1/2} ≤ F |S|^θ`.
* `exists_ae_abs_le_of_isNonlocalDirichletSol`: the bound for `f ∈ L^q(Ω)`.

## Implementation notes

The levels are iterated without cutoff functions. For kernels which are not symmetric the constant
is uniform for `A R^{2s} ≤ κ`, where `A` is the bound of the antisymmetric part; for symmetric
kernels this is no restriction.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The energy as an iterated lower integral. -/
theorem HasGlobalEnergy.lintegral_eq (hφ : HasGlobalEnergy s φ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((φ x - φ y) ^ 2 * ‖x - y‖ ^ (-((d : ℝ) + 2 * s))) =
      ENNReal.ofReal (gagliardoSq s φ) := by
  rw [gagliardoSq, ofReal_integral_eq_lintegral_ofReal hφ.integrable_sq_sub
    (.of_forall fun z ↦ by positivity), lintegral_prod _
    hφ.integrable_sq_sub.aestronglyMeasurable.aemeasurable.ennreal_ofReal]

/-- **The fractional Faber–Krahn inequality** on the whole space: `∫ φ² ≤ C |S|^{2s/d} [φ]²` for
`φ ∈ H^s(ℝᵈ)` vanishing outside a bounded set `S`. -/
theorem exists_integral_sq_le_volume_rpow_mul_gagliardoSq (hd : 0 < d) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set E) (φ : E → ℝ), MeasurableSet S → Bornology.IsBounded S →
      IsDirichletTest s S φ →
      ∫ x, φ x ^ 2 ≤ C * (volume S).toReal ^ (2 * s / d) * gagliardoSq s φ := by
  obtain ⟨C, hC, h⟩ := exists_faberKrahn (d := d) hd hs
  refine ⟨C, hC, fun S φ hS hSb hφ ↦ ?_⟩
  obtain ⟨r, hr, hSr⟩ := hSb.subset_ball_lt 0 0
  have hSt : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  have hI0 : 0 ≤ ∫ x, φ x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have hG0 := gagliardoSq_nonneg s φ
  have hI : ∫⁻ x, ENNReal.ofReal (φ x ^ 2) = ENNReal.ofReal (∫ x, φ x ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hφ.memLp.integrable_sq
      (.of_forall fun x ↦ sq_nonneg _)).symm
  have hball : ∫⁻ x in ball (0 : E) r, ENNReal.ofReal (φ x ^ 2) =
      ENNReal.ofReal (∫ x, φ x ^ 2) := by
    rw [← hI]
    refine setLIntegral_eq_of_support_subset fun x hx ↦ hSr ?_
    by_contra hxS
    exact hx (by simp [hφ.zero x hxS])
  set c := C * (volume S).toReal ^ (2 * s / d)
  have hc : 0 ≤ c := by positivity
  have key : ∀ n : ℕ, ∫ x, φ x ^ 2 ≤
      c * (gagliardoSq s φ + ((n : ℝ) + 1) ^ (-(2 * s)) * ∫ x, φ x ^ 2) := fun n ↦ by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 := h 0 hr (by linarith : r < r + (n + 1)) φ S hS
      (hSr.trans (ball_subset_ball (by linarith))) fun y _ hy ↦ hφ.zero y hy
    rw [hball, add_sub_cancel_left] at h1
    have h2 : ENNReal.ofReal (∫ x, φ x ^ 2) ≤ ENNReal.ofReal
        (c * (gagliardoSq s φ + ((n : ℝ) + 1) ^ (-(2 * s)) * ∫ x, φ x ^ 2)) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hG0 (by positivity),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (-(2 * s))),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hSt, ← hφ.toHasGlobalEnergy.lintegral_eq, ← hI]
      gcongr
      · exact Measure.restrict_le_self
      · exact Measure.restrict_le_self
      · exact Measure.restrict_le_self
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have hlim : Tendsto (fun n : ℕ ↦ c * (gagliardoSq s φ + ((n : ℝ) + 1) ^ (-(2 * s)) *
      ∫ x, φ x ^ 2)) atTop (𝓝 (c * (gagliardoSq s φ + 0 * ∫ x, φ x ^ 2))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 * s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact ((h1.mul_const _).const_add _).const_mul _
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-- **Decay of the level sets**: the `L²` norm of `(u − k)₊` for a subsolution. -/
private theorem sqrt_integral_sq_max_sub_le {C₁ F θ R : ℝ} (hs : 0 < s)
    (hC₁ : 0 < C₁) (hFK : ∀ (S : Set E) (φ : E → ℝ), MeasurableSet S → Bornology.IsBounded S →
      IsDirichletTest s S φ →
      ∫ x, φ x ^ 2 ≤ C₁ * (volume S).toReal ^ (2 * s / d) * gagliardoSq s φ)
    {x₀ : E} (hΩ : Ω ⊆ ball x₀ R)
    (hK : IsNonlocalKernel s lam Lam A K)
    (hA : C₁ * (volume (ball x₀ R)).toReal ^ (2 * s / d) * (4 / lam ^ 2 * A) ≤ 1 / 2)
    (hF : 0 ≤ F) (hf : MemLp f 2 (volume.restrict Ω))
    (hfF : ∀ S ⊆ Ω, MeasurableSet S → √(∫ x in S, f x ^ 2) ≤ F * (volume S).toReal ^ θ)
    (hum : Measurable u) (hu : IsDirichletTest s Ω u)
    (h : ∀ φ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) → nonlocalForm K u φ ≤ ∫ x, f x * φ x)
    {k : ℝ} (hk : 0 ≤ k) :
    √(∫ x, max (u x - k) 0 ^ 2) ≤ 8 * C₁ / lam * F *
      (volume {x | k < u x}).toReal ^ (θ + 2 * s / d) := by
  have hlam := hK.lam_pos
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hΩ
  set S : Set E := {x | k < u x}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hum
  have hSΩ : S ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have : k < u x := hx
    rw [hu.zero x hxΩ] at this
    linarith
  set w : E → ℝ := fun x ↦ max (u x - k) 0
  have hwS : ∀ x ∉ S, w x = 0 := fun x hx ↦ by
    have h0 : u x ≤ k := not_lt.1 hx
    exact max_eq_right (by linarith)
  have hul := hu.toHasGlobalEnergy.hasLocalEnergy hs univ
  have hw : IsDirichletTest s Ω w := hul.isDirichletTest_max_sub hs hΩb isOpen_univ
    (subset_univ _) (fun x hx ↦ (hu.zero x hx).le) hk
  have hwS' : IsDirichletTest s S w := ⟨hw.toHasGlobalEnergy, hwS⟩
  set a := (volume S).toReal
  set W := √(∫ x, w x ^ 2)
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW : W ^ 2 = ∫ x, w x ^ 2 := Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
  have haR : a ≤ (volume (ball x₀ R)).toReal :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (hSΩ.trans hΩ))
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  -- the right side
  have h1 : ∫ x, f x * w x ≤ F * a ^ θ * W := by
    have e : ∫ x, f x * w x = ∫ x in S, f x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hwS x hx, mul_zero]).symm
    have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict S) (f := f) (g := w)
      Real.HolderConjugate.two_two (by
        simpa using hf.mono_measure (Measure.restrict_mono hSΩ le_rfl))
      (by simpa using hw.memLp.restrict S)
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h2
    have h3 : √(∫ x in S, w x ^ 2) = W := by
      congr 1
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hwS x hx, zero_pow two_ne_zero]
    rw [h3] at h2
    rw [e]
    have h5 : ∫ x in S, f x * w x ≤ ∫ x in S, |f x| * |w x| := by
      refine (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
      simp only [Real.norm_eq_abs, abs_mul]
    refine h5.trans ?_
    exact h2.trans (mul_le_mul_of_nonneg_right (hfF S hSΩ hSm) hW0)
  -- the energy inequality
  have h2 := gagliardoSq_max_sub_le hs hK hum hul isOpen_univ
    (hw.isNonlocalTest hΩb (subset_univ _))
  have h3 : ∫ z : E × E, w z.1 ^ 2 * activeDrift s K u k z ∂(volume.prod volume) ≤ A * W ^ 2 := by
    rw [hW]
    refine le_trans (integral_mono (integrable_sq_mul_activeDrift hK hum _ hw.memLp)
      (integrable_sq_mul_kernelDrift hK hw.memLp) fun z ↦ ?_)
      (integral_sq_mul_kernelDrift_le hK hw.memLp)
    exact mul_le_mul_of_nonneg_left (activeDrift_mem s K u k z).2 (sq_nonneg _)
  have h4 : gagliardoSq s w ≤ 4 / lam * (F * a ^ θ * W) + 4 / lam ^ 2 * (A * W ^ 2) := by
    refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((h w hw fun x ↦ le_max_right _ _).trans h1) (by positivity))
      (mul_le_mul_of_nonneg_left h3 (by positivity)))
  -- absorption
  have h5 := hFK S w hSm (hΩb.subset hSΩ) hwS'
  rw [← hW] at h5
  have hA0 := hK.drift_nonneg
  set b := C₁ * a ^ (2 * s / d)
  have hb0 : 0 ≤ b := by positivity
  have hb : b * (4 / lam ^ 2 * A) ≤ 1 / 2 := by
    refine le_trans ?_ hA
    simp only [b]
    gcongr
  have h6 : W ^ 2 ≤ 8 * C₁ / lam * F * (a ^ θ * a ^ (2 * s / d)) * W := by
    have h7 := h5.trans (mul_le_mul_of_nonneg_left h4 hb0)
    have h8 := mul_le_mul_of_nonneg_right hb (sq_nonneg W)
    have h9 : b * (4 / lam * (F * a ^ θ * W) + 4 / lam ^ 2 * (A * W ^ 2)) =
        1 / 2 * (8 * C₁ / lam * F * (a ^ θ * a ^ (2 * s / d)) * W) +
          b * (4 / lam ^ 2 * A) * W ^ 2 := by
      simp only [b]
      ring
    linarith
  rcases ha0.eq_or_lt with ha | ha
  · have h7 : W = 0 := by
      have : volume S = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 ha.symm with h | h
        · exact h
        · exact absurd h (hΩb.subset hSΩ).measure_lt_top.ne
      rw [show W = √(∫ x, w x ^ 2) from rfl, integral_eq_zero_of_ae, Real.sqrt_zero]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
      simp [hwS x hx]
    rw [h7]
    positivity
  · rw [Real.rpow_add ha]
    rcases hW0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · rw [sq] at h6
      exact le_of_mul_le_mul_right h6 h0

/-- The bound for measurable subsolutions and data with `F > 0`. -/
private theorem exists_ae_le_of_nonlocalForm_le_aux (hd : 0 < d) (hs : 0 < s) (hlam : 0 < lam)
    {θ : ℝ} (hθ : 1 / 2 < θ + 2 * s / d) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (Lam A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (x₀ : E) (R : ℝ), 0 < R → MeasurableSet Ω → Ω ⊆ ball x₀ R →
      A * R ^ (2 * s) ≤ κ → ∀ (f u : E → ℝ) (F : ℝ), 0 < F → MemLp f 2 (volume.restrict Ω) →
      (∀ S ⊆ Ω, MeasurableSet S → √(∫ x in S, f x ^ 2) ≤ F * (volume S).toReal ^ θ) →
      Measurable u → IsDirichletTest s Ω u →
      (∀ φ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) → nonlocalForm K u φ ≤ ∫ x, f x * φ x) →
      ∀ᵐ x : E, u x ≤ C * F * R ^ (d * θ + 2 * s - d / 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hFK⟩ := exists_integral_sq_le_volume_rpow_mul_gagliardoSq (d := d) hd hs
  have hω := volume_real_ball_pos d
  set ω := volume.real (ball (0 : E) 1)
  set c := 8 * C₁ / lam
  have hc : 0 < c := by positivity
  set e := θ + 2 * s / d
  have he : 0 < 2 * e - 1 := by linarith
  obtain ⟨C₂, hC₂, hlev⟩ := exists_eq_zero_of_level_radius_of_le (C := c ^ 2) (γ := 0) (β := 2)
    (ε := 2 * e - 1) (by positivity) le_rfl two_pos he
  refine ⟨lam ^ 2 / (8 * C₁ * ω ^ (2 * s / d)), C₂ * ω ^ (e - 1 / 2), by positivity, by positivity,
    fun Lam A K hK Ω x₀ R hR hΩm hΩ hA f u F hF hf hfF hum hu h ↦ ?_⟩
  have hBR : (volume (ball x₀ R)).toReal = R ^ d * ω := by
    rw [volume_ball_eq x₀ hR, ENNReal.toReal_ofReal (by positivity)]
  have hΩt : volume Ω ≠ ⊤ := ((measure_mono hΩ).trans_lt measure_ball_lt_top).ne
  have hA' : C₁ * (volume (ball x₀ R)).toReal ^ (2 * s / d) * (4 / lam ^ 2 * A) ≤ 1 / 2 := by
    have h1 : (R ^ d * ω) ^ (2 * s / d) = R ^ (2 * s) * ω ^ (2 * s / d) := by
      rw [Real.mul_rpow (by positivity) hω.le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 2
      field_simp
    rw [hBR, h1]
    rw [le_div_iff₀ (by positivity)] at hA
    calc C₁ * (R ^ (2 * s) * ω ^ (2 * s / d)) * (4 / lam ^ 2 * A)
        = A * R ^ (2 * s) * (8 * C₁ * ω ^ (2 * s / d)) / lam ^ 2 / 2 := by ring
      _ ≤ lam ^ 2 / lam ^ 2 / 2 := by gcongr
      _ = 1 / 2 := by rw [div_self (by positivity)]
  -- the measure of the level sets
  set U : ℝ → ℝ → ℝ := fun k _ ↦ (volume ({x | F * k < u x} ∩ Ω)).toReal
  have hUt : ∀ k, volume ({x | F * k < u x} ∩ Ω) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top hΩt (measure_mono inter_subset_right)
  have hUk : ∀ {k}, 0 ≤ k → {x | F * k < u x} ∩ Ω = {x | F * k < u x} := fun {k} hk ↦
    inter_eq_left.2 fun x hx ↦ by
      by_contra hxΩ
      have h1 : F * k < u x := hx
      rw [hu.zero x hxΩ] at h1
      exact h1.not_ge (by positivity)
  have hdec : ∀ k l ρ r : ℝ, 0 ≤ k → k < l → l ≤ 0 + C₂ * (R ^ d * ω) ^ (e - 1 / 2) → 1 / 2 ≤ ρ →
      ρ < r → r ≤ 1 → U l ρ ≤ c ^ 2 * (r - ρ) ^ (-(0 : ℝ)) * (l - k) ^ (-(2 : ℝ)) *
        U k r ^ (1 + (2 * e - 1)) := by
    intro k l ρ r hk hkl _ _ _ _
    have hFkl : 0 < F * (l - k) := mul_pos hF (sub_pos.2 hkl)
    have h1 := sqrt_integral_sq_max_sub_le hs hC₁ hFK hΩ hK hA' hF.le hf hfF hum hu h
      (mul_nonneg hF.le hk)
    set a := (volume {x | F * k < u x}).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hw := hu.toHasGlobalEnergy.hasLocalEnergy hs univ |>.isDirichletTest_max_sub hs
      (isBounded_ball.subset hΩ) isOpen_univ (subset_univ _) (fun x hx ↦ (hu.zero x hx).le)
      (mul_nonneg hF.le hk)
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := (volume : Measure E))
      (f := fun x ↦ max (u x - F * k) 0 ^ 2) (.of_forall fun x ↦ sq_nonneg _)
      hw.memLp.integrable_sq ((F * (l - k)) ^ 2)
    have h3 : U l ρ ≤ volume.real {x | (F * (l - k)) ^ 2 ≤ max (u x - F * k) 0 ^ 2} := by
      refine ENNReal.toReal_mono ?_ (measure_mono fun x hx ↦ ?_)
      · refine ne_top_of_le_ne_top (hUt k) (measure_mono fun x hx ↦ ?_)
        rw [hUk hk]
        by_contra hx'
        have h4 : u x ≤ F * k := not_lt.1 hx'
        have h5 : (F * (l - k)) ^ 2 ≤ max (u x - F * k) 0 ^ 2 := hx
        rw [max_eq_right (by linarith), zero_pow two_ne_zero] at h5
        exact h5.not_gt (by positivity)
      · have h4 : F * l < u x := hx.1
        exact pow_le_pow_left₀ hFkl.le (le_max_of_le_left (by linarith)) 2
    have h4 : (F * (l - k)) ^ 2 * U l ρ ≤ (c * F * a ^ e) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (h2.trans ?_)
      rw [← Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (max (u x - F * k) 0))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h5 : U k r = a := by simp only [U, hUk hk, a]
    rw [h5, neg_zero, Real.rpow_zero, mul_one, Real.rpow_neg (sub_pos.2 hkl).le, Real.rpow_two,
      add_sub_cancel, mul_comm (2 : ℝ) e, Real.rpow_mul ha, Real.rpow_two]
    have h6 : (F * (l - k)) ^ 2 * U l ρ ≤
        (F * (l - k)) ^ 2 * (c ^ 2 * ((l - k) ^ 2)⁻¹ * (a ^ e) ^ 2) := by
      refine h4.trans_eq ?_
      have := (sub_pos.2 hkl).ne'
      field_simp
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h0 := hlev U 0 1 (C₂ * (R ^ d * ω) ^ (e - 1 / 2)) one_pos (by positivity)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun ρ k l hkl ↦ ENNReal.toReal_mono (hUt k) (measure_mono (inter_subset_inter_left _
      fun x hx ↦ (mul_le_mul_of_nonneg_left hkl hF.le).trans_lt hx)))
    (fun _ _ _ _ ↦ le_rfl) hdec (by
      rw [Real.one_rpow, mul_one, show (2 * e - 1) / 2 = e - 1 / 2 by ring]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by linarith))
        hC₂.le
      rw [← hBR]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (inter_subset_right.trans hΩ)))
  rw [zero_add] at h0
  have h1 : volume ({x | F * (C₂ * (R ^ d * ω) ^ (e - 1 / 2)) < u x} ∩ Ω) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (hUt _)
  rw [hUk (by positivity)] at h1
  have h2 : F * (C₂ * (R ^ d * ω) ^ (e - 1 / 2)) =
      C₂ * ω ^ (e - 1 / 2) * F * R ^ (d * θ + 2 * s - d / 2) := by
    rw [Real.mul_rpow (by positivity) hω.le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
      show (d : ℝ) * (e - 1 / 2) = d * θ + 2 * s - d / 2 by simp only [e]; field_simp]
    ring
  rw [← h2]
  exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun x hx ↦ not_lt.1 hx

/-- **Global boundedness of subsolutions** which vanish outside `Ω ⊆ B_R`: if the data satisfies
`(∫_S f²)^{1/2} ≤ F |S|^θ` for `S ⊆ Ω`, with `θ + 2s/d > 1/2`, then
`u ≤ C F R^{dθ + 2s − d/2}` a.e. The constants depend only on `d`, `s`, `lam`, `θ`. -/
theorem exists_ae_le_of_nonlocalForm_le (hd : 0 < d) (hs : 0 < s) (hlam : 0 < lam)
    {θ : ℝ} (hθ : 1 / 2 < θ + 2 * s / d) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (Lam A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (x₀ : E) (R : ℝ), 0 < R → MeasurableSet Ω → Ω ⊆ ball x₀ R →
      A * R ^ (2 * s) ≤ κ → ∀ (f u : E → ℝ) (F : ℝ), 0 ≤ F → MemLp f 2 (volume.restrict Ω) →
      (∀ S ⊆ Ω, MeasurableSet S → √(∫ x in S, f x ^ 2) ≤ F * (volume S).toReal ^ θ) →
      IsDirichletTest s Ω u →
      (∀ φ, IsDirichletTest s Ω φ → (∀ x, 0 ≤ φ x) → nonlocalForm K u φ ≤ ∫ x, f x * φ x) →
      ∀ᵐ x : E, u x ≤ C * F * R ^ (d * θ + 2 * s - d / 2) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := exists_ae_le_of_nonlocalForm_le_aux (d := d) hd hs hlam hθ
  refine ⟨κ, C, hκ, hC, fun Lam A K hK Ω x₀ R hR hΩm hΩ hA f u F hF hf hfF hu h ↦ ?_⟩
  -- a measurable representative vanishing outside `Ω`
  have hm := hu.memLp.aestronglyMeasurable
  set u₁ : E → ℝ := Ω.indicator (hm.mk u)
  have he : u =ᵐ[volume] u₁ := by
    filter_upwards [hm.ae_eq_mk] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx]
      exact (indicator_of_mem hxΩ _).symm
    · rw [hu.zero x hxΩ]
      exact (indicator_of_notMem hxΩ _).symm
  have key : ∀ n : ℕ, ∀ᵐ x : E, u₁ x ≤
      C * (F + 1 / ((n : ℝ) + 1)) * R ^ (d * θ + 2 * s - d / 2) := fun n ↦ by
    have hn := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
    refine H Lam A K hK Ω x₀ R hR hΩm hΩ hA f u₁ _ (by positivity) hf (fun S hS hSm ↦
      (hfF S hS hSm).trans ?_) (hm.stronglyMeasurable_mk.measurable.indicator hΩm)
      ⟨hu.toHasGlobalEnergy.congr_ae he, fun x hx ↦ indicator_of_notMem hx _⟩ fun φ hφ hφ0 ↦ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [← nonlocalForm_congr_ae_left he]
      exact h φ hφ hφ0
  filter_upwards [he, ae_all_iff.2 key] with x hx hx'
  rw [hx]
  have hlim := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add F).const_mul
    C).mul_const (R ^ (d * θ + 2 * s - d / 2))
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hx'

/-- Data in `L^q(Ω)`, `q ≥ 2`, satisfies `(∫_S f²)^{1/2} ≤ ‖f‖_q |S|^{1/2 − 1/q}`. -/
theorem sqrt_setIntegral_sq_le {q : ℝ≥0∞} (hq : 2 ≤ q) {F : ℝ} (hF : 0 ≤ F)
    (hf : MemLp f q (volume.restrict Ω))
    (hfF : eLpNorm f q (volume.restrict Ω) ≤ ENNReal.ofReal F) {S : Set E} (hS : S ⊆ Ω)
    (hSt : volume S ≠ ⊤) :
    √(∫ x in S, f x ^ 2) ≤ F * (volume S).toReal ^ (1 / 2 - 1 / q.toReal) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSt
  have hfS := hf.mono_measure (Measure.restrict_mono hS le_rfl)
  have hfS2 := hfS.mono_exponent hq
  have hθ : 0 ≤ 1 / 2 - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with h | h
    · simp [h]
    · have h2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono h hq
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le two_pos h2
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hfS.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h1
  have h2 := h1.trans (mul_le_mul' ((eLpNorm_mono_measure f
    (Measure.restrict_mono hS le_rfl)).trans hfF) le_rfl)
  rw [← ENNReal.ofReal_toReal hSt, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ,
    ← ENNReal.ofReal_mul hF] at h2
  have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  rwa [← Real.sqrt_sq ENNReal.toReal_nonneg, toReal_eLpNorm_sq_eq_integral hfS2] at h3

/-- **Global boundedness for the Dirichlet problem** with zero exterior data: the solution of
`L_K u = f` in `Ω ⊆ B_R(x₀)`, `u = 0` outside `Ω`, satisfies `|u| ≤ C R^{2s − d/q} ‖f‖_{L^q(Ω)}`
a.e., for `q ≥ 2` with `q > d/(2s)`. -/
theorem exists_ae_abs_le_of_isNonlocalDirichletSol (hd : 0 < d) (hs : 0 < s) (hlam : 0 < lam)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (Lam A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (x₀ : E) (R : ℝ), 0 < R → MeasurableSet Ω → Ω ⊆ ball x₀ R →
      A * R ^ (2 * s) ≤ κ → ∀ (f u : E → ℝ) (F : ℝ), 0 ≤ F → MemLp f q (volume.restrict Ω) →
      eLpNorm f q (volume.restrict Ω) ≤ ENNReal.ofReal F → IsNonlocalDirichletSol s Ω K f 0 u →
      ∀ᵐ x : E, |u x| ≤ C * F * R ^ (2 * s - d / q.toReal) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hθ : 1 / 2 < 1 / 2 - 1 / q.toReal + 2 * s / d := by
    have : 1 / q.toReal < 2 * s / d := by
      rw [lt_div_iff₀ hd', one_div_mul_eq_div]
      exact hqd
    linarith
  obtain ⟨κ, C, hκ, hC, H⟩ := exists_ae_le_of_nonlocalForm_le (d := d) hd hs hlam hθ
  refine ⟨κ, C, hκ, hC, fun Lam A K hK Ω x₀ R hR hΩm hΩ hA f u F hF hf hfF hu ↦ ?_⟩
  have hΩt : volume Ω ≠ ⊤ := ((measure_mono hΩ).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩt
  have hf2 : MemLp f 2 (volume.restrict Ω) := hf.mono_exponent hq
  have hu0 : IsDirichletTest s Ω u := by simpa using hu.exterior
  have h1 := H Lam A K hK Ω x₀ R hR hΩm hΩ hA f u F hF hf2 (fun S hS _ ↦
    sqrt_setIntegral_sq_le hq hF hf hfF hS (ne_top_of_le_ne_top hΩt (measure_mono hS))) hu0
    fun φ hφ _ ↦ (hu.equation φ hφ).le
  have h2 := H Lam A K hK Ω x₀ R hR hΩm hΩ hA (-f) (-u) F hF hf2.neg (fun S hS _ ↦ by
    simpa using sqrt_setIntegral_sq_le hq hF hf hfF hS
      (ne_top_of_le_ne_top hΩt (measure_mono hS)))
    ⟨hu0.toHasGlobalEnergy.neg, fun x hx ↦ by simp [hu0.zero x hx]⟩ fun φ hφ _ ↦ by
      refine ((nonlocalForm_neg_left K u φ).trans ?_).le
      rw [hu.equation φ hφ, ← integral_neg]
      simp
  have e : (d : ℝ) * (1 / 2 - 1 / q.toReal) + 2 * s - d / 2 = 2 * s - d / q.toReal := by ring
  rw [e] at h1 h2
  filter_upwards [h1, h2] with x hx hx'
  exact abs_le.2 ⟨by linarith [show -u x ≤ _ from hx'], hx⟩

end EllipticRegularity
