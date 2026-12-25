import PDE.Basics.Wave.WaveEnergyConservation1D
import PDE.Basics.Wave.WaveIVP1D

/-!
# Equipartition of energy for the 1D wave equation with compactly supported data

For `u_tt = u_xx`, `u(·,0) = g`, `u_t(·,0) = h` with `g, h` supported in `[−R, R]`:
the solution has cone support, the kinetic and potential energies `k(t) = ∫ u_t²`, `p(t) = ∫ u_x²`
have constant sum, and by d'Alembert's formula `u_t = (a(x+t) + b(x−t))/2`,
`u_x = (a(x+t) − b(x−t))/2` with `a = g' + h`, `b = −g' + h`, so
`k(t) − p(t) = ∫ a(x+t) b(x−t) dx = 0` for `t > R` (disjoint supports).
-/

open Set Filter Topology MeasureTheory
open scoped Interval

namespace Wave

/-- If `f` is continuous and `tsupport f ⊆ Icc (-R) R`, then `f` vanishes for `|y| ≥ R`. -/
private lemma vanish_of_tsupport_Icc {f : ℝ → ℝ} (hcont : Continuous f)
    {R : ℝ} (hsupp : tsupport f ⊆ Icc (-R) R) : ∀ y, R ≤ |y| → f y = 0 := by
  -- f vanishes outside [-R, R]: if y ∉ Icc (-R) R then y ∉ tsupport f so f y = 0
  have hout : ∀ y, y ∉ Icc (-R) R → f y = 0 := by
    intro y hy
    have h1 : y ∉ tsupport f := fun hm => hy (hsupp hm)
    have h2 : y ∉ Function.support f := fun hm => h1 (subset_tsupport f hm)
    rwa [Function.mem_support, not_not] at h2
  -- The zero set is closed (f is continuous)
  have hclosed : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage hcont
  -- f vanishes on (R, ∞) and (-∞, -R)
  have hIoi : Ioi R ⊆ f ⁻¹' {0} := fun y (hy : R < y) => by
    simp only [mem_preimage, mem_singleton_iff]
    exact hout y (by simp only [mem_Icc, not_and_or, not_le]; right; linarith)
  have hIio : Iio (-R) ⊆ f ⁻¹' {0} := fun y (hy : y < -R) => by
    simp only [mem_preimage, mem_singleton_iff]
    exact hout y (by simp only [mem_Icc, not_and_or, not_le]; left; linarith)
  -- By closure: f vanishes on [R, ∞) and (-∞, -R]
  have hIci : Ici R ⊆ f ⁻¹' {0} := closure_Ioi R ▸ hclosed.closure_subset_iff.mpr hIoi
  have hIic : Iic (-R) ⊆ f ⁻¹' {0} :=
    closure_Iio (-R) ▸ hclosed.closure_subset_iff.mpr hIio
  intro y hy
  by_cases h : 0 ≤ y
  · have hy' : R ≤ y := by rwa [abs_of_nonneg h] at hy
    simpa using hIci (mem_Ici.mpr hy')
  · push Not at h
    have hy' : y ≤ -R := by rw [abs_of_neg h] at hy; linarith
    simpa using hIic (mem_Iic.mpr hy')

/-- d'Alembert's solution with data vanishing for `|y| ≥ R` vanishes outside the cone
`|x| ≤ R + c|t|`. -/
theorem dAlembert_hasConeSupport' {c : ℝ} (hc : 0 < c) {g h : ℝ → ℝ} {R : ℝ}
    (hg : ∀ y, R ≤ |y| → g y = 0) (hh : ∀ y, R ≤ |y| → h y = 0) :
    HasConeSupport c R (dAlembert c g h) := by
  intro x t hxt
  have hR : R ≤ |x| - c * |t| := by linarith
  -- Every point s between x - ct and x + ct satisfies |s| ≥ R
  have habs : ∀ s, s ∈ Set.uIcc (x - c * t) (x + c * t) → R ≤ |s| := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    have hsub : |s - x| ≤ c * |t| := by
      rw [abs_le]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;> nlinarith [abs_nonneg t, le_abs_self t, neg_abs_le t]
    -- |s| ≥ |x| - |s - x| ≥ |x| - c|t| ≥ R
    linarith [le_abs_self (|x| - |s|), abs_sub_abs_le_abs_sub x s, abs_sub_comm x s]
  have hg1 : g (x + c * t) = 0 := hg _ (habs _ (right_mem_uIcc))
  have hg2 : g (x - c * t) = 0 := hg _ (habs _ (left_mem_uIcc))
  have hint : ∫ s in (x - c * t)..(x + c * t), h s = 0 := by
    rw [show (∫ s in (x - c * t)..(x + c * t), h s) =
        ∫ s in (x - c * t)..(x + c * t), (0 : ℝ) from
      intervalIntegral.integral_congr (fun s hs => hh _ (habs s hs)),
      intervalIntegral.integral_zero]
  simp only [dAlembert, hg1, hg2, hint, add_zero, zero_div, mul_zero]

/-- d'Alembert's solution with data supported in `[−R, R]` vanishes outside the cone
`|x| < R + c|t|`. -/
theorem dAlembert_hasConeSupport {c : ℝ} (hc : 0 < c) {g h : ℝ → ℝ} {R : ℝ}
    (hcg : Continuous g) (hch : Continuous h)
    (hg : tsupport g ⊆ Icc (-R) R) (hh : tsupport h ⊆ Icc (-R) R) :
    HasConeSupport c R (dAlembert c g h) :=
  dAlembert_hasConeSupport' hc (vanish_of_tsupport_Icc hcg hg)
    (vanish_of_tsupport_Icc hch hh)

/-- A classical solution of the IVP with data supported in `[−R, R]` has cone support. -/
theorem IsSolutionWaveIVP1D.hasConeSupport {c : ℝ} (hc : 0 < c) {g h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D c g h u) {R : ℝ} (hg : tsupport g ⊆ Icc (-R) R)
    (hh : tsupport h ⊆ Icc (-R) R) : HasConeSupport c R u := by
  -- g is continuous: g = u(·, 0) and u is C²
  have hcg : Continuous g := by
    have : (fun x => u x 0) = g := funext hu.initPos
    rw [← this]
    exact hu.contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  -- h is continuous: h = deriv (u ·) 0 = dt u · 0
  have hch : Continuous h := by
    have : (fun x => deriv (u x) 0) = h := funext hu.initVel
    rw [← this]
    exact (contDiff_one_dt hu.contDiff).continuous.comp (continuous_id.prodMk continuous_const)
  -- u = dAlembert by eq_dAlembert, dAlembert has cone support
  intro x t hxt
  rw [hu.eq_dAlembert hc x t]
  exact dAlembert_hasConeSupport hc hcg hch hg hh x t hxt

/-- A classical solution of the IVP is a wave solution in the sense of the energy module. -/
theorem IsSolutionWaveIVP1D.isWaveSolution {c : ℝ} {g h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D c g h u) : IsWaveSolution c 0 0 u := by
  exact ⟨hu.contDiff, fun x t => by
    simp only [dtt, dt, dxx, dx, sub_zero, zero_mul, add_zero, Pi.zero_apply]
    exact hu.waveEq x t⟩

/-- The kinetic energy `k(t) = ∫ u_t²`. -/
noncomputable def kinetic (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ x : ℝ, dt u x t ^ 2

/-- The potential energy `p(t) = ∫ u_x²`. -/
noncomputable def potential (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ x : ℝ, dx u x t ^ 2

/-- **Conservation**: `k(t) + p(t)` is constant (`c = 1`). -/
theorem kinetic_add_potential_const {g h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D 1 g h u) {R : ℝ} (hg : tsupport g ⊆ Icc (-R) R)
    (hh : tsupport h ⊆ Icc (-R) R) (t : ℝ) :
    kinetic u t + potential u t = kinetic u 0 + potential u 0 := by
  -- u is a wave solution with c = 1 and has cone support
  have hwav : IsWaveSolution 1 0 0 u := hu.isWaveSolution
  have hsupp : HasConeSupport 1 R u := hu.hasConeSupport one_pos hg hh
  -- √(1/1) = 1
  have hsqrt : Real.sqrt (1 / 1) = 1 := by
    rw [div_one, Real.sqrt_one]
  -- totalEnergy 1 1 u t = totalEnergy 1 1 u 0
  have hTE := totalEnergy_eq_const one_pos one_pos (hsqrt ▸ hwav) (hsqrt ▸ hsupp) t
  -- kinetic u t = 2 * kineticEnergy 1 u t and potential u t = 2 * potentialEnergy 1 u t
  have hk : ∀ s, kinetic u s = 2 * kineticEnergy 1 u s := by
    intro s; simp only [kinetic, kineticEnergy, one_mul]; ring
  have hp : ∀ s, potential u s = 2 * potentialEnergy 1 u s := by
    intro s; simp only [potential, potentialEnergy]; ring
  rw [hk t, hp t, hk 0, hp 0, ← mul_add, ← mul_add]
  congr 1

/-- `u_t = (a(x+t) + b(x−t))/2` with `a = g' + h`, `b = −g' + h` (`c = 1`). -/
theorem dt_eq_of_isSolutionWaveIVP1D {g h : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D 1 g h u) (x t : ℝ) :
    dt u x t = ((deriv g (x + t) + h (x + t)) + (-(deriv g (x - t)) + h (x - t))) / 2 := by
  have hueq : ∀ τ, u x τ = dAlembert 1 g h x τ := fun τ => hu.eq_dAlembert one_pos x τ
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hhc : Continuous h := hh.continuous
  -- Antiderivative of h
  set H : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, h s
  have hHd : ∀ y, HasDerivAt H (h y) y := fun y =>
    (hhc.integral_hasStrictDerivAt 0 y).hasDerivAt
  -- Rewrite dAlembert using H
  have hI : ∀ τ, ∫ s in (x - 1 * τ)..(x + 1 * τ), h s =
      H (x + 1 * τ) - H (x - 1 * τ) := fun τ =>
    (intervalIntegral.integral_interval_sub_left
      (hhc.intervalIntegrable _ _) (hhc.intervalIntegrable _ _)).symm
  have hdecomp : (fun τ => dAlembert 1 g h x τ) = fun τ =>
      (g (x + 1 * τ) + g (x - 1 * τ)) / 2 +
      (1 / (2 * 1)) * (H (x + 1 * τ) - H (x - 1 * τ)) := by
    funext τ; simp only [dAlembert, hI]
  -- Inner affine maps
  have hin₁ : HasDerivAt (fun τ : ℝ => x + 1 * τ) 1 t := by
    simpa using ((hasDerivAt_id t).const_mul 1).const_add x
  have hin₂ : HasDerivAt (fun τ : ℝ => x - 1 * τ) (-1) t := by
    simpa using ((hasDerivAt_id t).const_mul 1).const_sub x
  -- Derivatives via chain rule
  have hg1 : HasDerivAt (fun τ => g (x + 1 * τ)) (deriv g (x + 1 * t) * 1) t :=
    (hgd _).hasDerivAt.comp t hin₁
  have hg2 : HasDerivAt (fun τ => g (x - 1 * τ)) (deriv g (x - 1 * t) * (-1)) t :=
    (hgd _).hasDerivAt.comp t hin₂
  have hH1 : HasDerivAt (fun τ => H (x + 1 * τ)) (h (x + 1 * t) * 1) t :=
    (hHd _).comp t hin₁
  have hH2 : HasDerivAt (fun τ => H (x - 1 * τ)) (h (x - 1 * t) * (-1)) t :=
    (hHd _).comp t hin₂
  -- Full HasDerivAt
  have hfull : HasDerivAt (fun τ =>
      (g (x + 1 * τ) + g (x - 1 * τ)) / 2 +
      (1 / (2 * 1)) * (H (x + 1 * τ) - H (x - 1 * τ)))
      ((deriv g (x + 1 * t) * 1 + deriv g (x - 1 * t) * (-1)) / 2 +
      (1 / (2 * 1)) * (h (x + 1 * t) * 1 - h (x - 1 * t) * (-1))) t :=
    ((hg1.add hg2).div_const 2).add ((hH1.sub hH2).const_mul _)
  -- Conclude
  have : dt u x t = deriv (fun τ => dAlembert 1 g h x τ) t := by rw [dt, funext hueq]
  rw [this, hdecomp, hfull.deriv]
  simp only [one_mul, mul_one, mul_neg_one]
  ring

/-- `u_x = (a(x+t) − b(x−t))/2`. -/
theorem dx_eq_of_isSolutionWaveIVP1D {g h : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D 1 g h u) (x t : ℝ) :
    dx u x t = ((deriv g (x + t) + h (x + t)) - (-(deriv g (x - t)) + h (x - t))) / 2 := by
  have hueq : ∀ ξ, u ξ t = dAlembert 1 g h ξ t := fun ξ => hu.eq_dAlembert one_pos ξ t
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hhc : Continuous h := hh.continuous
  -- Antiderivative of h
  set H : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, h s
  have hHd : ∀ y, HasDerivAt H (h y) y := fun y =>
    (hhc.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hHsub : ∀ ξ, ∫ s in (ξ - 1 * t)..(ξ + 1 * t), h s =
      H (ξ + 1 * t) - H (ξ - 1 * t) := fun ξ =>
    (intervalIntegral.integral_interval_sub_left
      (hhc.intervalIntegrable _ _) (hhc.intervalIntegrable _ _)).symm
  have hdecomp : (fun ξ => dAlembert 1 g h ξ t) = fun ξ =>
      (g (ξ + 1 * t) + g (ξ - 1 * t)) / 2 +
      (1 / (2 * 1)) * (H (ξ + 1 * t) - H (ξ - 1 * t)) := by
    funext ξ; simp only [dAlembert, hHsub]
  -- Derivatives in ξ (shifting by constant ±t)
  have hd1 : HasDerivAt (fun ξ => g (ξ + 1 * t)) (deriv g (x + 1 * t)) x :=
    (hgd _).hasDerivAt.comp_add_const x (1 * t)
  have hd2 : HasDerivAt (fun ξ => g (ξ - 1 * t)) (deriv g (x - 1 * t)) x :=
    (hgd _).hasDerivAt.comp_sub_const x (1 * t)
  have hd3p : HasDerivAt (fun ξ => H (ξ + 1 * t)) (h (x + 1 * t)) x :=
    (hHd _).comp_add_const x (1 * t)
  have hd3m : HasDerivAt (fun ξ => H (ξ - 1 * t)) (h (x - 1 * t)) x :=
    (hHd _).comp_sub_const x (1 * t)
  -- Full HasDerivAt
  have hfull : HasDerivAt (fun ξ =>
      (g (ξ + 1 * t) + g (ξ - 1 * t)) / 2 +
      (1 / (2 * 1)) * (H (ξ + 1 * t) - H (ξ - 1 * t)))
      ((deriv g (x + 1 * t) + deriv g (x - 1 * t)) / 2 +
      (1 / (2 * 1)) * (h (x + 1 * t) - h (x - 1 * t))) x :=
    ((hd1.add hd2).div_const 2).add ((hd3p.sub hd3m).const_mul _)
  have : dx u x t = deriv (fun ξ => dAlembert 1 g h ξ t) x := by rw [dx, funext hueq]
  rw [this, hdecomp, hfull.deriv]
  simp only [one_mul]
  ring

/-- **`k(t) − p(t) = ∫ a(x+t) b(x−t) dx`.** -/
theorem kinetic_sub_potential {g h : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D 1 g h u) {R : ℝ} (hgs : tsupport g ⊆ Icc (-R) R)
    (hhs : tsupport h ⊆ Icc (-R) R) (t : ℝ) :
    kinetic u t - potential u t =
      ∫ x : ℝ, (deriv g (x + t) + h (x + t)) * (-(deriv g (x - t)) + h (x - t)) := by
  -- Pointwise: dt u x t ^ 2 - dx u x t ^ 2 = a(x+t) * b(x-t)
  -- where a = g' + h, b = -g' + h
  have hpw : ∀ x, dt u x t ^ 2 - dx u x t ^ 2 =
      (deriv g (x + t) + h (x + t)) * (-(deriv g (x - t)) + h (x - t)) := by
    intro x
    rw [dt_eq_of_isSolutionWaveIVP1D hg hh hu x t,
      dx_eq_of_isSolutionWaveIVP1D hg hh hu x t]
    ring
  -- Integrability of dt² and dx²
  have hsupp : HasConeSupport 1 R u := hu.hasConeSupport one_pos hgs hhs
  have hint_dt : Integrable fun x => dt u x t ^ 2 :=
    integrable_dt_sq hu.contDiff hsupp t
  have hint_dx : Integrable fun x => dx u x t ^ 2 :=
    integrable_dx_sq hu.contDiff hsupp t
  -- kinetic u t - potential u t = ∫ (dt² - dx²) = ∫ a*b
  show (∫ x, dt u x t ^ 2) - (∫ x, dx u x t ^ 2) = _
  rw [← MeasureTheory.integral_sub hint_dt hint_dx]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ hpw)

/-- Helper: `deriv g` vanishes for `|y| ≥ R` when `g ∈ C²` and `tsupport g ⊆ Icc (-R) R`. -/
private lemma deriv_vanish_of_tsupport {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {R : ℝ} (hgs : tsupport g ⊆ Icc (-R) R) : ∀ y, R ≤ |y| → deriv g y = 0 := by
  have hgc : Continuous (deriv g) := hg.continuous_deriv (by norm_cast)
  exact vanish_of_tsupport_Icc hgc ((tsupport_deriv_subset).trans hgs)

/-- **Equipartition**: `k(t) = p(t)` for `t > R`. -/
theorem kinetic_eq_potential_of_lt {g h : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    {u : ℝ → ℝ → ℝ} (hu : IsSolutionWaveIVP1D 1 g h u) {R : ℝ} (hgs : tsupport g ⊆ Icc (-R) R)
    (hhs : tsupport h ⊆ Icc (-R) R) {t : ℝ} (ht : R < t) : kinetic u t = potential u t := by
  -- From kinetic_sub_potential, suffices to show the integral vanishes
  have hsub := kinetic_sub_potential hg hh hu hgs hhs t
  suffices h0 : ∫ x : ℝ, (deriv g (x + t) + h (x + t)) *
      (-(deriv g (x - t)) + h (x - t)) = 0 by linarith
  -- The integrand is 0 for all x: the supports of a(· + t) and b(· - t) are disjoint for t > R
  -- a(y) = deriv g y + h y vanishes for |y| ≥ R
  -- b(y) = -deriv g y + h y vanishes for |y| ≥ R
  have hg' : ∀ y, R ≤ |y| → deriv g y = 0 := deriv_vanish_of_tsupport hg hgs
  have hh' : ∀ y, R ≤ |y| → h y = 0 :=
    vanish_of_tsupport_Icc hh.continuous hhs
  -- For each x, the product a(x+t) * b(x-t) = 0:
  -- If a(x+t) ≠ 0, then |x+t| < R, so x < R - t < 0.
  -- If b(x-t) ≠ 0, then |x-t| < R, so x > -R + t > 0.
  -- These are contradictory.
  have hpw : ∀ x, (deriv g (x + t) + h (x + t)) * (-(deriv g (x - t)) + h (x - t)) = 0 := by
    intro x
    by_contra hab
    have hab1 : deriv g (x + t) + h (x + t) ≠ 0 := left_ne_zero_of_mul hab
    have hab2 : -(deriv g (x - t)) + h (x - t) ≠ 0 := right_ne_zero_of_mul hab
    -- a(x+t) ≠ 0 implies |x+t| < R
    have h1 : |x + t| < R := by
      by_contra hle
      push Not at hle
      have := hg' (x + t) hle
      have := hh' (x + t) hle
      simp_all
    -- b(x-t) ≠ 0 implies |x-t| < R
    have h2 : |x - t| < R := by
      by_contra hle
      push Not at hle
      have := hg' (x - t) hle
      have := hh' (x - t) hle
      simp_all
    -- |x + t| < R and |x - t| < R gives 2t ≤ |x+t| + |x-t| < 2R, contradiction
    have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg (x + t)) h1
    have h3 : 2 * t ≤ |x + t| + |x - t| := by
      have := abs_add_le (x + t) (-(x - t))
      rw [show (x + t) + -(x - t) = 2 * t from by ring, abs_neg] at this
      linarith [abs_of_pos (show 0 < 2 * t by linarith)]
    linarith
  simp only [hpw, MeasureTheory.integral_zero]

end Wave
