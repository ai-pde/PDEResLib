import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import PDEResLib.KineticTheory.Boltzmann.WeakSolutions.PhaseEquation
import PDEResLib.Toolkit.PDE.WeakSolutions.TestSeparation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-! # Strong time primitives of separated spatial moment identities -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology Interval

noncomputable section

namespace KineticTheory.Boltzmann.WeakSolutions

local notation "SpatialL2" d => Lp ℝ 2 (volume : Measure (Vel d))

/-- The physical moment and its total source after testing with compact spatial and time
factors. The total source includes the divergence of the velocity flux. -/
def HasSeparatedMomentEquation {d : ℕ} (T : ℝ) (q₀ : SpatialL2 d)
    (q r : ℝ → SpatialL2 d) : Prop :=
  ∀ c : 𝓢(Vel d, ℝ), HasCompactSupport c → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
    HasCompactSupport η → (∀ t ≥ T, η t = 0) →
      -(∫ t in Ioo 0 T, ⟪q t, c.toLp 2 volume⟫ * deriv η t) =
        η 0 * ⟪q₀, c.toLp 2 volume⟫ + ∫ t in Ioo 0 T, ⟪r t, c.toLp 2 volume⟫ * η t

/-- Compact separated tests with dense spatial factors determine the full Hilbert-space
primitive. A time bump extends the compact time-test identity to the test class of the
Toolkit time-regularity theorem. -/
theorem HasSeparatedMomentEquation.ae_eq_primitive {d : ℕ} {T : ℝ}
    (hT : 0 < T) {q₀ : SpatialL2 d} {q r : ℝ → SpatialL2 d}
    (hq : IntegrableOn q (Ioo 0 T)) (hr : IntegrableOn r (Ioo 0 T))
    (h : HasSeparatedMomentEquation T q₀ q r) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  let D := {z : SpatialL2 d | ∃ c : 𝓢(Vel d, ℝ), HasCompactSupport c ∧ c.toLp 2 volume = z}
  have hD : Dense D := (dense_range_toLp_of_hasCompactSupport
    (μ := (volume : Measure (Vel d))) (p := 2) (by norm_num)).mono (by
      rintro z ⟨c, rfl⟩
      refine ⟨c.2.1.toSchwartzMap c.2.2, c.2.1, ?_⟩
      apply Lp.ext
      exact ((c.2.1.toSchwartzMap c.2.2).coeFn_toLp two_ne_zero volume).trans
        (MemLp.coeFn_toLp _).symm)
  apply ae_eq_add_intervalIntegral_of_forall_weak_initial
    (hD.mono (Submodule.subset_span (R := ℝ))) hq hr
  rintro z ⟨c, hc, rfl⟩ η hη hEnd
  let χ : ContDiffBump (T / 2) := ⟨T / 2 + 1, T / 2 + 2, by positivity, by linarith⟩
  let θ (t : ℝ) := χ t * η t
  have hOne (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) (T + 1)) : χ t = 1 := by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(T / 2 + 1) ≤ t - T / 2 ∧ t - T / 2 ≤ T / 2 + 1
    constructor <;> linarith [ht.1, ht.2]
  have hθ (t : ℝ) (ht : t ∈ Icc 0 T) : θ t = η t := by
    change χ t * η t = η t
    rw [hOne t ⟨by linarith [ht.1], by linarith [ht.2]⟩, one_mul]
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) : deriv θ t = deriv η t := by
    have he : θ =ᶠ[𝓝 t] η := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < t by linarith [ht.1])
        (show t < T + 1 by linarith [ht.2])] with s hs
      change χ s * η s = η s
      rw [hOne s hs, one_mul]
    exact he.deriv_eq
  have hTest := h c hc θ (χ.contDiff.mul hη) χ.hasCompactSupport.mul_right
    (fun t ht => by
      change χ t * η t = 0
      rw [hEnd t ht, mul_zero])
  rw [hθ 0 ⟨le_rfl, hT.le⟩] at hTest
  have hL : (∫ t in Ioo 0 T, ⟪q t, c.toLp 2 volume⟫ * deriv θ t) =
      ∫ t in Ioo 0 T, ⟪q t, c.toLp 2 volume⟫ * deriv η t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hderiv t ht]
  have hR : (∫ t in Ioo 0 T, ⟪r t, c.toLp 2 volume⟫ * θ t) =
      ∫ t in Ioo 0 T, ⟪r t, c.toLp 2 volume⟫ * η t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hθ t (Ioo_subset_Icc_self ht)]
  rwa [hL, hR] at hTest

/-- A separated moment tested with support strictly before the terminal time
still determines its primitive on the entire open time interval. -/
theorem ae_eq_primitive_of_vanishesBeforeEnd {d : ℕ} {T : ℝ}
    {q₀ : SpatialL2 d} {q r : ℝ → SpatialL2 d}
    (hq : IntegrableOn q (Ioo 0 T)) (hr : IntegrableOn r (Ioo 0 T))
    (h : ∀ c : 𝓢(Vel d, ℝ), HasCompactSupport c →
      ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∃ τ < T, ∀ t ≥ τ, η t = 0) →
      -(∫ t in Ioo 0 T, ⟪q t, c.toLp 2 volume⟫ * deriv η t) =
        η 0 * ⟪q₀, c.toLp 2 volume⟫ + ∫ t in Ioo 0 T, ⟪r t, c.toLp 2 volume⟫ * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  let J := {b : ℚ // 0 < (b : ℝ) ∧ (b : ℝ) < T}
  let I (b : J) := Ioo (0 : ℝ) (b.1 : ℝ)
  have hsub (b : J) : I b ⊆ Ioo 0 T := fun _ ht => ⟨ht.1, ht.2.trans b.2.2⟩
  have hcover : Ioo 0 T = ⋃ b : J, I b := by
    ext t
    simp only [mem_iUnion]
    refine ⟨fun ht => ?_, fun ⟨b, hb⟩ => hsub b hb⟩
    obtain ⟨b, hb, hbT⟩ := exists_rat_btwn ht.2
    exact ⟨⟨b, ht.1.trans hb, hbT⟩, ht.1, hb⟩
  rw [hcover, ae_restrict_iUnion_iff]
  intro b
  apply HasSeparatedMomentEquation.ae_eq_primitive b.2.1 (hq.mono_set (hsub b))
    (hr.mono_set (hsub b))
  intro c hc η hη hηc hEnd
  have hη' {t : ℝ} (ht : (b.1 : ℝ) < t) : deriv η t = 0 := by
    have he : η =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hEnd s hs.le
    simpa using he.deriv_eq
  have hs (t : ℝ) (ht : t ∈ Ioo 0 T \ I b) : (b.1 : ℝ) ≤ t :=
    le_of_not_gt fun hb => ht.2 ⟨ht.1.1, hb⟩
  have hL := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (f := fun t => ⟪q t, c.toLp 2 volume⟫ * deriv η t)
    measurableSet_Ioo.nullMeasurableSet (hsub b) (by
      filter_upwards [volume.ae_ne (b.1 : ℝ)] with t hne
      intro ht
      rw [hη' ((hs t ht).lt_of_ne hne.symm), mul_zero])
  have hR := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (f := fun t => ⟪r t, c.toLp 2 volume⟫ * η t)
    measurableSet_Ioo (hsub b) (fun t ht => by rw [hEnd _ (hs t ht), mul_zero])
  change -(∫ t in I b, ⟪q t, c.toLp 2 volume⟫ * deriv η t) =
    η 0 * ⟪q₀, c.toLp 2 volume⟫ + ∫ t in I b, ⟪r t, c.toLp 2 volume⟫ * η t
  rw [← hL, ← hR]
  exact h c hc η hη hηc ⟨b.1, b.2.2, hEnd⟩

/-- A spatial L² moment has a strong time primitive once the tested collision source
and flux together are represented by an integrable spatial L² field. -/
theorem HasPhaseWeakEquation.ae_eq_moment_primitive {d : ℕ} {T : ℝ}
    {F₀ : PhaseSpace d d → ℝ} {F : ℝ → PhaseSpace d d → ℝ}
    {source : PhaseTest d T → ℝ} (h : HasPhaseWeakEquation d T F₀ F source)
    {q₀ : SpatialL2 d} {q r : ℝ → SpatialL2 d}
    (hq : IntegrableOn q (Ioo 0 T)) (hr : IntegrableOn r (Ioo 0 T))
    (ψ : 𝓢(Vel d, ℝ)) (hψ : HasCompactSupport ψ)
    (h₀ : (q₀ : Vel d → ℝ) =ᵐ[volume] velocityMoment volume F₀ ψ)
    (hQ : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (q t : Vel d → ℝ) =ᵐ[volume] velocityMoment volume (F t) ψ)
    (hTest : ∀ (η : 𝓢(ℝ × Vel d, ℝ)) (hη : HasCompactSupport η)
      (hEnd : ∃ τ < T, ∀ t ≥ τ, ∀ x, η (t, x) = 0),
      let flux (t : ℝ) := ∑ j : Fin d, ∫ x,
        fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1) *
          velocityMoment volume (F t) (fun v : Vel d => v j * ψ v) x
      Integrable (fun z : PhaseSpace d d => F₀ z * (η (0, z.1) * ψ z.2)) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Integrable (fun z : PhaseSpace d d =>
          F t z * (fderiv ℝ η (t, z.1) (1, 0) * ψ z.2)) volume ∧
        ∀ j : Fin d, Integrable (fun z : PhaseSpace d d =>
          F t z * (fderiv ℝ η (t, z.1) (0, EuclideanSpace.single j 1) * (z.2 j * ψ z.2)))
            volume) ∧
      IntegrableOn flux (Ioo 0 T) ∧
      source (PhaseTest.moment η ψ hη hψ hEnd) + (∫ t in Ioo 0 T, flux t) =
        ∫ t in Ioo 0 T, ∫ x, η (t, x) * r t x) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  apply ae_eq_primitive_of_vanishesBeforeEnd hq hr
  intro c hc ρ hρ hρc hρEnd
  let p := hρc.toSchwartzMap hρ
  let η := schwartzTensor p c
  have hη : HasCompactSupport η := by
    refine HasCompactSupport.intro (hρc.isCompact.prod hc.isCompact) ?_
    intro z hz
    rcases not_and_or.1 (mt mem_prod.2 hz) with ht | hx
    · change ρ z.1 * c z.2 = 0
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
    · change ρ z.1 * c z.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨τ, hτ, hτ₀⟩ := hρEnd
  have hEnd : ∃ τ < T, ∀ t ≥ τ, ∀ x, η (t, x) = 0 :=
    ⟨τ, hτ, fun t ht x => by change ρ t * c x = 0; rw [hτ₀ t ht, zero_mul]⟩
  have hd (t : ℝ) (x : Vel d) : fderiv ℝ η (t, x) (1, 0) = deriv ρ t * c x := by
    rw [fderiv_schwartzTensor]
    simp only [fderiv_apply_one_eq_deriv, map_zero, mul_zero, add_zero]
    rfl
  have hpair (u : SpatialL2 d) {v : Vel d → ℝ} (hv : (u : Vel d → ℝ) =ᵐ[volume] v)
      (k : ℝ) : (∫ x, (k * c x) * v x) = ⟪u, c.toLp 2 volume⟫ * k := by
    simp only [mul_assoc, integral_const_mul, L2.inner_def, Real.inner_apply]
    rw [mul_comm k]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv, c.coeFn_toLp two_ne_zero volume] with x hx hcx
    rw [hx, hcx, mul_comm]
  obtain ⟨hi₀, hi, hFlux, hSource⟩ := hTest η hη hEnd
  have hMom := h.moment_identity η ψ hη hψ hEnd hi₀ hi
  have hL : (∫ t in Ioo 0 T, (∫ x, fderiv ℝ η (t, x) (1, 0) *
      velocityMoment volume (F t) ψ x) +
      ∑ j : Fin d, ∫ x, fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1) *
        velocityMoment volume (F t) (fun v : Vel d => v j * ψ v) x) =
      ∫ t in Ioo 0 T, ⟪q t, c.toLp 2 volume⟫ * deriv ρ t +
      ∑ j : Fin d, ∫ x, fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1) *
        velocityMoment volume (F t) (fun v : Vel d => v j * ψ v) x := by
    apply integral_congr_ae
    filter_upwards [hQ] with t ht
    simp only [hd, hpair (q t) ht]
  have hTime : IntegrableOn (fun t => ⟪q t, c.toLp 2 volume⟫ * deriv ρ t) (Ioo 0 T) := by
    let D := SchwartzMap.derivCLM ℝ ℝ p
    have hD (t : ℝ) : D t = deriv ρ t := SchwartzMap.derivCLM_apply ℝ p t
    refine (hq.inner_const _).mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 D) ?_ ?_
    · exact D.continuous.aestronglyMeasurable.congr (ae_of_all _ hD)
    · exact ae_of_all _ fun t => by rw [← hD]; exact SchwartzMap.norm_le_seminorm ℝ D t
  have hIC : (∫ x, η (0, x) * velocityMoment volume F₀ ψ x) =
      ρ 0 * ⟪q₀, c.toLp 2 volume⟫ := by
    change (∫ x, (ρ 0 * c x) * velocityMoment volume F₀ ψ x) = _
    exact (hpair q₀ h₀ (ρ 0)).trans (mul_comm _ _)
  have hRC : (∫ t in Ioo 0 T, ∫ x, η (t, x) * r t x) =
      ∫ t in Ioo 0 T, ⟪r t, c.toLp 2 volume⟫ * ρ t :=
    integral_congr_ae (ae_of_all _ fun t => by
      change (∫ x, (ρ t * c x) * r t x) = _
      exact hpair (r t) EventuallyEq.rfl (ρ t))
  rw [hL, integral_add hTime hFlux, hIC] at hMom
  rw [hRC] at hSource
  linarith only [hMom, hSource]

end KineticTheory.Boltzmann.WeakSolutions
