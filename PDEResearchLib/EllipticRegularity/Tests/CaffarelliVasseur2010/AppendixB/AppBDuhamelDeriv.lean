import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelPairing

/-!
# Appendix B, Duhamel formula: the time derivative of the pairing

`H(σ) = ∫ κ(σ, z) m(σ, z) dz = ∫ g(σ, y) (P_{t−σ} ∗ ψ)(y + (t−σ)c) dy` is the pairing of the solution
with the solution of the adjoint problem `∂_σφ + c·∇φ − Λφ = 0`, `φ(t) = ψ`. We show

* `continuousWithinAt_Hfun` — `H` is continuous on `[t₁, t)`;
* `hasDerivWithinAt_Hfun` — `H` has right derivative
  `D(σ) = ∫ κ(σ) A(σ) + ∫ ∂_σκ(σ) m(σ)` on `[t₁, t)` (weak formulation + Hölder continuity in time);
* `tendsto_Hfun` — `H(σ) → ∫ g(t) ψ` as `σ → t⁻` (`∫ P_τ |z|^α = O(τ^α)`).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

open PDEResLib.Laplace (halfSpacePoissonKernel halfSpacePoissonKernel_nonneg
  integrable_halfSpacePoissonKernel integral_halfSpacePoissonKernel)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "PK" => halfSpacePoissonKernel E

/-- `H(σ) = ∫ κ(σ, z) m(σ, z) dz`. -/
def Hfun (g : ℝ × E → ℝ) (ψ : E → ℝ) (t : ℝ) (c : E) (σ : ℝ) : ℝ :=
  ∫ z, kap t c σ z * mPair g ψ σ z

/-- `D(σ) = ∫ κ(σ) A(σ) + ∫ ∂_σκ(σ) m(σ)`. -/
def Dfun (g : ℝ × E → ℝ) (w : ℝ × E → E) (ψ : E → ℝ) (t : ℝ) (c : E) (σ : ℝ) : ℝ :=
  (∫ z, kap t c σ z * aPair g w ψ σ z) + ∫ z, kapD t c σ z * mPair g ψ σ z

/-- A Hölder continuous function is continuous. -/
theorem continuousOn_of_holder {f : ℝ → ℝ} {S : Set ℝ} {L α : ℝ} (hα : 0 < α)
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * |x - y| ^ α) : ContinuousOn f S := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun y => L * |y - x| ^ α) (𝓝[S] x) (𝓝 0) := by
    have : Continuous fun y => L * |y - x| ^ α := by
      have := Real.continuous_rpow_const hα.le; fun_prop
    simpa [Real.zero_rpow hα.ne'] using (this.tendsto x).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_eq_abs]; exact h y hy x hx

section Deriv

variable {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {t₁ α C t : ℝ} {c : EuclideanSpace ℝ (Fin N)}

/-- `H` is continuous within `[t₁, ∞)` at every `σ₀ ∈ [t₁, t)`. -/
theorem continuousWithinAt_Hfun (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hα : 0 < α) (hψi : Integrable ψ) {σ₀ : ℝ} (h₀ : t₁ ≤ σ₀) (h₀t : σ₀ < t) :
    ContinuousWithinAt (Hfun g ψ t c) (Ici t₁) σ₀ := by
  set I := ∫ y, |ψ y|
  have hm0 : ∀ z, |mPair g ψ σ₀ z| ≤ C * I := abs_mPair_le hg hψi h₀
  have hK := continuousAt_kap t c (continuous_mPair hgc hg hψi h₀).aestronglyMeasurable hm0 h₀t
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun σ => C * (|σ - σ₀| ^ α + ‖(0 : E)‖ ^ α) * I +
      ‖(∫ z, kap t c σ z * mPair g ψ σ₀ z) - ∫ z, kap t c σ₀ z * mPair g ψ σ₀ z‖)
      (𝓝[Ici t₁] σ₀) (𝓝 0) := by
    have h1 : Tendsto (fun σ => C * (|σ - σ₀| ^ α + ‖(0 : E)‖ ^ α) * I) (𝓝 σ₀) (𝓝 0) := by
      have : Continuous fun σ => C * (|σ - σ₀| ^ α + ‖(0 : E)‖ ^ α) * I := by
        have := Real.continuous_rpow_const hα.le; fun_prop
      simpa [Real.zero_rpow hα.ne'] using this.tendsto σ₀
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hK.tendsto)
    simpa using (h1.add h2).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₀t)]
    with σ hσ hσt
  have hσ : t₁ ≤ σ := hσ
  have hσt : σ < t := hσt
  have hm : ∀ z, |mPair g ψ σ z - mPair g ψ σ₀ z| ≤ C * (|σ - σ₀| ^ α + ‖(0 : E)‖ ^ α) * I := by
    intro z; have := abs_mPair_sub_le hgc hg hψi hσ h₀ z z; rwa [sub_self] at this
  have hsplit : Hfun g ψ t c σ - Hfun g ψ t c σ₀ =
      (∫ z, kap t c σ z * (mPair g ψ σ z - mPair g ψ σ₀ z)) +
        ((∫ z, kap t c σ z * mPair g ψ σ₀ z) - ∫ z, kap t c σ₀ z * mPair g ψ σ₀ z) := by
    simp only [Hfun, mul_sub]
    rw [integral_sub (integrable_kap_mul hσt c (continuous_mPair hgc hg hψi hσ).aestronglyMeasurable
      (abs_mPair_le hg hψi hσ)) (integrable_kap_mul hσt c
        (continuous_mPair hgc hg hψi h₀).aestronglyMeasurable hm0)]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [Real.norm_eq_abs]
  exact abs_integral_kap_mul_le hσt c hm

/-- **Right derivative of `H`** on `[t₁, t)`: `D(σ) = ∫ κ A + ∫ ∂_σκ m`. -/
theorem hasDerivWithinAt_Hfun {θ : ℝ → E → ℝ} {u : ℝ → E → E} (hN : 1 ≤ N)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁) (hgc : Continuous g)
    (hwc : Continuous w) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C) (hα : 0 < α)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {σ : ℝ} (hσ : t₁ ≤ σ) (hσt : σ < t) :
    HasDerivWithinAt (Hfun g ψ t c) (Dfun g w ψ t c σ) (Ioi σ) σ := by
  have hψi := testFn_integrable hψ hψc
  set I := ∫ y, |ψ y|
  set LA := ∫ y, (2 * C ^ 2 * ‖fderiv ℝ ψ y‖ + C * |fracLap ψ y|)
  set BA := C * ∫ y, (C * ‖fderiv ℝ ψ y‖ + |fracLap ψ y|)
  have hgB : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C := hg.1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hgB (t₁, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  have hwB : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C := hw.1
  have hmσ : ∀ z, |mPair g ψ σ z| ≤ C * I := abs_mPair_le hg hψi hσ
  have hAσ : ∀ z, |aPair g w ψ σ z| ≤ BA := abs_aPair_le hN hg hw hψ hψc hσ
  have hmc := continuous_mPair hgc hg hψi hσ
  have hAc := continuous_aPair hN hgc hwc hg hw hψ hψc hσ
  rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi σ) (by simp)]
  -- the two pieces
  have hT2 := tendsto_slope_kap t c hmc.aestronglyMeasurable hmσ hσt
  have hT1a : Tendsto (fun r => ∫ z, kap t c r z * aPair g w ψ σ z) (𝓝[>] σ)
      (𝓝 (∫ z, kap t c σ z * aPair g w ψ σ z)) :=
    ((continuousAt_kap t c hAc.aestronglyMeasurable hAσ hσt).tendsto).mono_left nhdsWithin_le_nhds
  have hT1b : Tendsto (fun r : ℝ => LA * (r - σ) ^ α) (𝓝[>] σ) (𝓝 0) := by
    have : ContinuousAt (fun r : ℝ => LA * (r - σ) ^ α) σ := by
      have := Real.continuous_rpow_const hα.le; fun_prop
    simpa [Real.zero_rpow hα.ne'] using this.tendsto.mono_left nhdsWithin_le_nhds
  -- the error term
  set Err : ℝ → ℝ := fun r => (r - σ)⁻¹ * (∫ z, kap t c r z * (mPair g ψ r z - mPair g ψ σ z)) -
    ∫ z, kap t c r z * aPair g w ψ σ z
  have hErr : Tendsto Err (𝓝[>] σ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hT1b
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσt)]
      with r hr hrt
    have hr : σ < r := hr
    have hrt : r < t := hrt
    have hpos : 0 < r - σ := sub_pos.2 hr
    have hloc : ∀ z, |(r - σ)⁻¹ * (mPair g ψ r z - mPair g ψ σ z) - aPair g w ψ σ z| ≤
        LA * (r - σ) ^ α := by
      intro z
      rw [mPair_sub hN hsol ht₁ hgc hwc hgB hwB hθg huw hψ hψc z hσ hr.le]
      have hcont : ContinuousOn (fun ρ => aPair g w ψ ρ z) (Ici t₁) :=
        continuousOn_of_holder hα (fun x hx y hy => abs_aPair_sub_le hN hgc hwc hg hw hα hψ hψc
          hx hy z |>.trans_eq (mul_comm _ _))
      have hii : IntervalIntegrable (fun ρ => aPair g w ψ ρ z) volume σ r :=
        (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hσ))).intervalIntegrable_of_Icc
          hr.le
      have hdiff : (r - σ)⁻¹ * (∫ ρ in σ..r, aPair g w ψ ρ z) - aPair g w ψ σ z =
          (r - σ)⁻¹ * ∫ ρ in σ..r, (aPair g w ψ ρ z - aPair g w ψ σ z) := by
        rw [intervalIntegral.integral_sub hii intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
      rw [hdiff, abs_mul, abs_inv, abs_of_pos hpos, ← Real.norm_eq_abs]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := r)
        (f := fun ρ => aPair g w ψ ρ z - aPair g w ψ σ z) (C := LA * (r - σ) ^ α)
        (fun ρ hρ => by
          rw [uIoc_of_le hr.le] at hρ
          rw [Real.norm_eq_abs]
          refine (abs_aPair_sub_le hN hgc hwc hg hw hα hψ hψc (hσ.trans hρ.1.le) hσ z).trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.le) ?_
          · rw [abs_of_pos (sub_pos.2 hρ.1)]; linarith [hρ.2]
          · exact integral_nonneg fun y => add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
              (mul_nonneg hC0 (abs_nonneg _)))
      rw [abs_of_pos hpos] at hb
      calc (r - σ)⁻¹ * ‖∫ ρ in σ..r, (aPair g w ψ ρ z - aPair g w ψ σ z)‖
          ≤ (r - σ)⁻¹ * (LA * (r - σ) ^ α * (r - σ)) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hpos.le)
        _ = LA * (r - σ) ^ α := by field_simp
    have hmr : ∀ z, |mPair g ψ r z - mPair g ψ σ z| ≤ 2 * (C * I) := fun z =>
      (abs_sub _ _).trans (by linarith [abs_mPair_le hg hψi (hσ.trans hr.le) z, hmσ z])
    have i1 : Integrable fun z => kap t c r z * (mPair g ψ r z - mPair g ψ σ z) :=
      integrable_kap_mul hrt c ((continuous_mPair hgc hg hψi (hσ.trans hr.le)).sub
        hmc).aestronglyMeasurable hmr
    have hErr_eq : Err r = ∫ z, kap t c r z *
        ((r - σ)⁻¹ * (mPair g ψ r z - mPair g ψ σ z) - aPair g w ψ σ z) := by
      simp only [Err]
      rw [← integral_const_mul, ← integral_sub (i1.const_mul _)
        (integrable_kap_mul hrt c hAc.aestronglyMeasurable hAσ)]
      congr 1; funext z; ring
    rw [hErr_eq, Real.norm_eq_abs]
    exact abs_integral_kap_mul_le hrt c hloc
  have hsum := (hErr.add hT1a).add hT2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσt)]
    with r hr hrt
  have hr : σ < r := hr
  have hrt : r < t := hrt
  rw [slope_def_field]
  have hsplit : Hfun g ψ t c r - Hfun g ψ t c σ =
      (∫ z, kap t c r z * (mPair g ψ r z - mPair g ψ σ z)) +
        ((∫ z, kap t c r z * mPair g ψ σ z) - ∫ z, kap t c σ z * mPair g ψ σ z) := by
    simp only [Hfun, mul_sub]
    rw [integral_sub (integrable_kap_mul hrt c (continuous_mPair hgc hg hψi
      (hσ.trans hr.le)).aestronglyMeasurable (abs_mPair_le hg hψi (hσ.trans hr.le)))
      (integrable_kap_mul hrt c hmc.aestronglyMeasurable hmσ)]
    ring
  rw [hsplit]
  simp only [Err]
  field_simp
  ring

/-- **Endpoint**: `H(σ) → ∫ g(t) ψ` as `σ → t⁻` (`|m(σ, z) − m(t, 0)| ≲ |t − σ|^α + |z|^α` and
`∫ P_τ |z|^α = O(τ^α)`). -/
theorem tendsto_Hfun (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hα : 0 < α)
    (hα1 : α < 1) (hψi : Integrable ψ) (ht : t₁ < t) :
    Tendsto (Hfun g ψ t c) (𝓝[<] t) (𝓝 (∫ y, g (t, y) * ψ y)) := by
  set I := ∫ y, |ψ y|
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hg.1 (t₁, 0) ⟨mem_Ici.2 le_rfl, trivial⟩)
  set M := ∫ z : E, PK 1 z * ‖z‖ ^ α
  have hmt : ∫ y, g (t, y) * ψ y = mPair g ψ t 0 := by simp [mPair]
  rw [hmt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun σ => C * I * ((t - σ) ^ α * (1 + ‖c‖ ^ α + M))) (𝓝[<] t) (𝓝 0) := by
    have : ContinuousAt (fun σ : ℝ => C * I * ((t - σ) ^ α * (1 + ‖c‖ ^ α + M))) t := by
      have := Real.continuous_rpow_const hα.le; fun_prop
    simpa [Real.zero_rpow hα.ne'] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with σ hσt hσ
  have hσt : σ < t := hσt
  have hσ : t₁ < σ := hσ
  set τ := t - σ
  have hτ : 0 < τ := sub_pos.2 hσt
  obtain ⟨hPi, hPM⟩ := integral_poissonKernel_mul_rpow (N := N) hα.le hα1 hτ
  have hshift : Hfun g ψ t c σ = ∫ z, PK τ z * mPair g ψ σ (z - τ • c) := by
    rw [Hfun, ← integral_add_right_eq_self (fun z => PK τ z * mPair g ψ σ (z - τ • c)) (τ • c)]
    simp only [kap, add_sub_cancel_right, τ]
  have hPint : Integrable (PK τ) := integrable_halfSpacePoissonKernel hτ
  have hmeas : AEStronglyMeasurable (fun z => mPair g ψ σ (z - τ • c)) volume :=
    ((continuous_mPair hgc hg hψi hσ.le).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hmb : ∀ z, |mPair g ψ σ (z - τ • c)| ≤ C * I := fun z => abs_mPair_le hg hψi hσ.le _
  have hdiff : Hfun g ψ t c σ - mPair g ψ t 0 =
      ∫ z, PK τ z * (mPair g ψ σ (z - τ • c) - mPair g ψ t 0) := by
    rw [hshift]
    simp_rw [mul_sub]
    rw [integral_sub (hPint.mul_bdd hmeas (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hmb z)) (hPint.mul_const _), integral_mul_const,
      integral_halfSpacePoissonKernel hτ, one_mul]
  have hcα : (τ * ‖c‖) ^ α = τ ^ α * ‖c‖ ^ α := Real.mul_rpow hτ.le (norm_nonneg _)
  set K1 := C * I * (τ ^ α + τ ^ α * ‖c‖ ^ α)
  have hbi : Integrable fun z => K1 * PK τ z + C * I * (PK τ z * ‖z‖ ^ α) :=
    (hPint.const_mul K1).add (hPi.const_mul _)
  rw [hdiff]
  calc ‖∫ z, PK τ z * (mPair g ψ σ (z - τ • c) - mPair g ψ t 0)‖
      ≤ ∫ z, (K1 * PK τ z + C * I * (PK τ z * ‖z‖ ^ α)) :=
        norm_integral_le_of_norm_le hbi (ae_of_all _ fun z => by
          have hP0 := halfSpacePoissonKernel_nonneg («E» := E) hτ.le z
          rw [norm_mul, Real.norm_of_nonneg hP0, Real.norm_eq_abs]
          have h1 := abs_mPair_sub_le hgc hg hψi hσ.le ht.le (z - τ • c) 0
          rw [sub_zero, abs_sub_comm σ t] at h1
          have h2 : ‖z - τ • c‖ ^ α ≤ ‖z‖ ^ α + (τ * ‖c‖) ^ α := by
            refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hα.le).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hτ.le]
            exact Real.rpow_add_le_add_rpow (norm_nonneg _) (by positivity) hα.le hα1.le
          rw [abs_of_pos hτ] at h1
          rw [hcα] at h2
          have h3 : |mPair g ψ σ (z - τ • c) - mPair g ψ t 0| ≤
              C * I * (τ ^ α + τ ^ α * ‖c‖ ^ α) + C * I * ‖z‖ ^ α := by
            refine h1.trans ?_
            have := mul_le_mul_of_nonneg_left (add_le_add_left h2 (τ ^ α)) (mul_nonneg hC0 hI)
            nlinarith [this]
          calc PK τ z * |mPair g ψ σ (z - τ • c) - mPair g ψ t 0|
              ≤ PK τ z * (C * I * (τ ^ α + τ ^ α * ‖c‖ ^ α) + C * I * ‖z‖ ^ α) :=
                mul_le_mul_of_nonneg_left h3 hP0
            _ = _ := by ring)
    _ = C * I * (τ ^ α * (1 + ‖c‖ ^ α + M)) := by
        rw [integral_add (hPint.const_mul K1) (hPi.const_mul _), integral_const_mul,
          integral_const_mul, integral_halfSpacePoissonKernel hτ, hPM]
        ring

end Deriv

end CaffarelliVasseur2010
