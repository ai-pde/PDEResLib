import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Existence
import PDEResLib.Toolkit.ODE.AbsolutelyContinuous

/-!
# Quasilinear symmetric hyperbolic systems on `ℝⁿ`: uniqueness and local well-posedness

**Theorem** (`quasi_uniqueness`). Two solutions bounded in `Hˢ` with the same data agree a.e.

**Theorem** (`quasilinear_localWellPosed`). For `s > n/2 + 1` there is `c > 0` such that for every
real `u₀ ∈ Hˢ(ℝⁿ; ℝᵐ)` there is a solution on `[0, c/(1 + ‖u₀‖)]`, bounded by `2‖u₀‖ + 1` in `Hˢ`
and continuous into `L²`, and it is the only solution bounded in `Hˢ`.

Proof of uniqueness: the difference estimate of `Existence.lean` with `vᵢ = uᵢ` gives
`y(t) ≤ K ∫₀ᵗ y` a.e. for `y = ‖u₁ − u₂‖²_{L²}`; Grönwall (pde_ai's
`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`) gives `y = 0` a.e.
-/

open MeasureTheory Set PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- **Uniqueness** in `L^∞(0,T; Hˢ)`. -/
theorem quasi_uniqueness (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ} {u₀ : 𝐇ᵣ[n, m] s}
    {u₁ u₂ : ℝ → 𝐇ᵣ[n, m] s} (h₁ : IsQuasiSolution a hs u₀ T u₁)
    (h₂ : IsQuasiSolution a hs u₀ T u₂) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u₁ t = u₂ t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]
    simp
  obtain ⟨hu₁, R₁, hR₁⟩ := h₁
  obtain ⟨hu₂, R₂, hR₂⟩ := h₂
  have hμ : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  -- the difference estimate with `vᵢ = uᵢ`, `K = max (max R₁ R₂) 0`, `R = max R₂ 0`
  have hdiff := ae_norm_sq_sub_le_quasi a hs hT hu₁ hu₂
    hu₁.1.aestronglyMeasurable hu₂.1.aestronglyMeasurable
    (K := max (max R₁ R₂) 0) (R := max R₂ 0)
    (hR₁.mono fun _ h => h.trans ((le_max_left _ _).trans (le_max_left _ _)))
    (hR₂.mono fun _ h => h.trans ((le_max_right _ _).trans (le_max_left _ _)))
    (hR₂.mono fun _ h => h.trans (le_max_left _ _))
  set y : ℝ → ℝ := fun τ => ‖l2emb n m hs (u₁ τ - u₂ τ)‖ ^ 2 with hy
  set K' : ℝ := 2 * quasiL2Const a hs * max (max R₁ R₂) 0
    + 2 * opVarL2Const a hs * max R₂ 0 with hK'
  have hK'0 : 0 ≤ K' := by
    have := quasiL2Const_nonneg a hs
    have := opVarL2Const_nonneg a hs
    positivity
  have hyI : IntervalIntegrable y volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ?_
    have hm : MemLp (fun τ => l2emb n m hs (u₁ τ - u₂ τ)) 2 (volume.restrict (Ioc 0 T)) :=
      (l2emb n m hs).comp_memLp' (hu₁.1.sub hu₂.1)
    exact hm.integrable_norm_pow two_ne_zero
  set η : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, y τ with hη
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    hyI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y t ≤ K' * η t := by
    filter_upwards [hdiff] with t ht
    simp only [← sq] at ht
    simp only [hy, hη, hK']
    linarith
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
  have h3 : l2emb n m hs (u₁ t - u₂ t) = l2emb n m hs 0 := by
    rw [map_zero]; simpa [hy] using h2
  exact sub_eq_zero.1 (l2emb_injective hs h3)

/-- **Local well-posedness** of quasilinear symmetric hyperbolic systems with affine coefficients
on `ℝⁿ` in `Hˢ`, `s > n/2 + 1`. -/
theorem quasilinear_localWellPosed (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u₀ : 𝐇ᵣ[n, m] s, ∃ u : ℝ → 𝐇ᵣ[n, m] s,
      IsQuasiSolution a hs u₀ (c / (1 + ‖u₀‖)) u ∧ StronglyMeasurable u ∧
      (∀ t, ‖u t‖ ≤ 2 * ‖u₀‖ + 1) ∧
      ContinuousOn (fun t => l2emb n m hs (u t)) (Icc 0 (c / (1 + ‖u₀‖))) ∧
      ∀ u', IsQuasiSolution a hs u₀ (c / (1 + ‖u₀‖)) u' →
        ∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖u₀‖)))), u' t = u t := by
  obtain ⟨c, hc, h⟩ := quasi_existence a hn hm hs
  refine ⟨c, hc, fun u₀ => ?_⟩
  obtain ⟨u, hu, hum, hub, huc⟩ := h u₀
  exact ⟨u, hu, hum, hub, huc, fun u' hu' => quasi_uniqueness a hs hu' hu⟩

end HyperbolicEquations.Quasilinear
