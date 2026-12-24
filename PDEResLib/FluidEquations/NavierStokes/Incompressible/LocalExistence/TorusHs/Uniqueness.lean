import PDEResLib.FluidEquations.NavierStokes.Incompressible.LocalExistence.TorusHs.Existence

/-!
# Incompressible Navier–Stokes on `𝕋ᵈ` in `Hˢ`: uniqueness

Copied from `Galerkin/Tests/Problem106/Uniqueness.lean`; declarations renamed.

**Theorem** (`ns_uniqueness`). Two solutions (`IsNSSolution`, bounded in `Hˢ`) with the
same `ν ≥ 0` and data agree a.e. on `(0,T]`. As for Euler (`euler_uniqueness`): the
difference
estimate `ae_norm_sq_sub_le_ns` with `vᵢ = ι uᵢ` and pde_ai's Grönwall lemma
`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`.

**Theorem** (`ns_localWellPosed`). Local well-posedness: existence on `[0,
c/(1 + ‖u₀‖)]` (`c` independent
of `ν`), continuity into `Hˢ`, and uniqueness among solutions bounded in `Hˢ`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- **Navier–Stokes, uniqueness** for Navier–Stokes among solutions bounded in `Hˢ`. -/
theorem ns_uniqueness (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν) {T : ℝ}
    {u₀ : Solenoidal d s} {u₁ u₂ : ℝ → Solenoidal d (s + 1)}
    (h₁ : IsNSSolution hs ν u₀ T u₁) (h₂ : IsNSSolution hs ν u₀ T u₂) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u₁ t = u₂ t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]
    simp
  have hss : s ≤ s + 1 := by linarith
  obtain ⟨hu₁, R₁, hR₁⟩ := h₁
  obtain ⟨hu₂, R₂, hR₂⟩ := h₂
  have hμ : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  -- the difference estimate with `vᵢ = ι uᵢ`, `K = max R₁ R₂`, `R = max R₂ 0`
  have hdiff := ae_norm_sq_sub_le_ns hs hν hT hu₁ hu₂
    ((TorusSobolev.Solenoidal.inclusion hss).continuous.comp_aestronglyMeasurable hu₁.1.aestronglyMeasurable)
    ((TorusSobolev.Solenoidal.inclusion hss).continuous.comp_aestronglyMeasurable hu₂.1.aestronglyMeasurable)
        (K := max R₁ R₂)
    (R := max R₂ 0) (hR₁.mono fun _ h => h.trans (le_max_left _ _))
    (hR₂.mono fun _ h => h.trans (le_max_right _ _))
    (hR₂.mono fun _ h => h.trans (le_max_left _ _))
  set y : ℝ → ℝ := fun τ => ‖l2emb hs (TorusSobolev.Solenoidal.inclusion hss (u₁ τ - u₂ τ))‖ ^ 2
      with hy
  set K' : ℝ := 2 * l2DriftConst d hs * max R₂ 0 with hK'
  have hK'0 : 0 ≤ K' := by
    have := l2DriftConst_nonneg (d := d) hs
    positivity
  have hyI : IntervalIntegrable y volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ?_
    have hm : MemLp (fun τ => l2emb hs (TorusSobolev.Solenoidal.inclusion hss (u₁ τ - u₂ τ)))
        (2 : ℕ)
        (volume.restrict (Ioc 0 T)) :=
      ((l2emb hs).comp (TorusSobolev.Solenoidal.inclusion hss)).comp_memLp'
          (by exact_mod_cast hu₁.1.sub hu₂.1)
    exact hm.integrable_norm_pow two_ne_zero
  set η : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, y τ with hη
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    hyI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y t ≤ K' * η t := by
    filter_upwards [hdiff] with t ht
    simpa only [hy, hη, hK', ← map_sub, ← sq] using ht
  have hineq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), deriv η t ≤ K' * η t + 0 := by
    have hder := (ae_restrict_iff' measurableSet_Icc).2
      (hyI.ae_hasDerivAt_integral.mono fun t ht htI => ht (by rwa [uIcc_of_le hT.le]))
    rw [← hμ] at hder ⊢
    filter_upwards [hder, hle] with t ht1 ht2
    rw [(ht1 0 left_mem_uIcc).deriv, add_zero]
    exact ht2
  have hgr := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral (φ := fun _ => (0 : ℝ))
      (δ := 0) hT.le hK'0 hηac
    intervalIntegrable_const hineq (fun _ _ => le_rfl) (by simp [hη]) le_rfl
  filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have h1 := hgr t (Ioc_subset_Icc_self htI)
  simp only [intervalIntegral.integral_zero, add_zero, mul_zero] at h1
  have h2 : y t = 0 := le_antisymm (ht.trans (mul_nonpos_of_nonneg_of_nonpos hK'0 h1))
      (by positivity)
  have h3 : l2emb hs (TorusSobolev.Solenoidal.inclusion hss (u₁ t - u₂ t)) = l2emb hs
      (TorusSobolev.Solenoidal.inclusion hss 0) := by
    rw [map_zero, map_zero]; simpa [hy] using h2
  exact sub_eq_zero.1 (TorusSobolev.Solenoidal.inclusion_injective hss (l2emb_injective hs h3))

/-- **Local well-posedness of the incompressible Navier–Stokes equations** in `Hˢ(𝕋ᵈ)`,
`d ≥ 2`, `s > d/2 + 1`, with lifespan `c/(1 + ‖u₀‖_{Hˢ})` uniform in the viscosity `ν > 0`. -/
theorem ns_localWellPosed (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ u₀ : Solenoidal d s,
      ∃ u : ℝ → Solenoidal d (s + 1), IsNSSolution hs ν u₀ (c / (1 + ‖u₀‖)) u ∧
        (∃ uc : ℝ → Solenoidal d s, ContinuousOn uc (Icc 0 (c / (1 + ‖u₀‖))) ∧
          (∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖u₀‖)))),
            uc t = TorusSobolev.Solenoidal.inclusion (by linarith) (u t)) ∧
          uc 0 = u₀ ∧ ∀ t ∈ Icc 0 (c / (1 + ‖u₀‖)), ‖uc t‖ ≤ 2 * ‖u₀‖ + 1) ∧
        ∀ u', IsNSSolution hs ν u₀ (c / (1 + ‖u₀‖)) u' →
          ∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖u₀‖)))), u' t = u t := by
  obtain ⟨c, hc, h⟩ := ns_existence (d := d) hd hs
  refine ⟨c, hc, fun ν hν u₀ => ?_⟩
  obtain ⟨u, hu, huc⟩ := h ν hν u₀
  exact ⟨u, hu, huc, fun u' hu' => ns_uniqueness hs hν.le hu' hu⟩

end FluidEquations.IncompressibleTorus
