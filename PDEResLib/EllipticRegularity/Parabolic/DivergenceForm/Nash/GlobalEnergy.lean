import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Composition
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.WeightedPoincare
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder

/-!
# Energy inequalities on the whole space

Weak subsolutions of `∂ₜu − ∇·(A ∇u) + b·∇u = 0` in `L²((T₀, T₁); H¹(ℝᵈ))` satisfy the tested
inequality without a cutoff function in space.

## Main results

* `exists_forall_weighted_slice_le_of_field`: the tested inequality for `∂ₜu + P − ∇·R ≤ 0`.
* `IsWeakSubsolution.exists_forall_weighted_slice_le`: the tested inequality between two times, with
  a bounded smooth weight.
* `IsWeakSubsolution.exists_forall_global_slice_le`: the tested inequality between two times.
* `IsWeakSubsolution.exists_forall_global_sq_sub_le`: the energy inequality for `(u − k)₊`, `k ≥ 0`,
  without drift.
* `IsWeakSubsolution.exists_forall_lintegral_le`: the mass of `u₊` is nonincreasing, without drift.

## Implementation notes

The cutoff functions `ζₙ` tend to one and `|∇ζₙ| ≤ C/n`. The integrals converge by dominated
convergence, because `w`, `∇w` and `∇u` are square integrable on `(T₀, T₁) × ℝᵈ`.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology ContDiff Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The square of the `L²` norm as an integral. -/
theorem toReal_eLpNorm_two_sq {X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] {f : X → G} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← ENNReal.toReal_pow, eLpNorm_two_sq hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg _)
      hf.norm.integrable_sq.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Cutoff functions on the whole space that tend to one with bounded and vanishing gradients. -/
private theorem exists_cutoff_seq (d : ℕ+) :
    ∃ (C : ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ), 0 < C ∧ (∀ n, ContDiff ℝ ∞ (ζ n)) ∧
      (∀ n, HasCompactSupport (ζ n)) ∧ (∀ n x, ζ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n x, ‖fderiv ℝ (ζ n) x‖ ≤ C / (n + 1)) ∧ ∀ x, ∀ᶠ n in atTop, ζ n x = 1 := by
  obtain ⟨C, hC, h⟩ := exists_radial_cutoff d
  choose ζ h1 h2 _ h4 h5 h6 _ using fun n : ℕ ↦ h 0 ((n : ℝ) + 1) (by positivity)
  refine ⟨C, ζ, hC, h1, h2, h5, h6, fun x ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine h4 n x (mem_ball_zero_iff.2 ?_)
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

variable {T₀ T₁ lam Lam B : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {u w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du Dw : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- The tested field with a weight is integrable. -/
private theorem integrable_weighted_field {P : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : MemL2H1 T₀ T₁ ⊤ w Dw)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) {N N' : ℝ}
    (hηb : ∀ x, ‖η x‖ ≤ N) (hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ N')
    (hP : MemLp P 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hR : MemLp R 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) :
    IntegrableOn (fun z ↦ (η z.2 • Dw z + w z • fderiv ℝ η z.2) (R z) + P z * (η z.2 * w z))
      (Ioo T₀ T₁ ×ˢ univ) := by
  have hηm : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ η z.2)
      (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hDηc : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have i1 : IntegrableOn (fun z ↦ Dw z (R z)) (Ioo T₀ T₁ ×ˢ univ) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).memLp_of_bilin 1 hw.memLp_deriv hR)
  have i2 : IntegrableOn (fun z ↦ P z * w z) (Ioo T₀ T₁ ×ˢ univ) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hP hw.memLp)
  have i3 : IntegrableOn (fun z ↦ ‖w z‖ * ‖R z‖) (Ioo T₀ T₁ ×ˢ univ) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hw.memLp.norm
      hR.norm)
  have j1 : IntegrableOn (fun z ↦ w z * fderiv ℝ η z.2 (R z))
      (Ioo T₀ T₁ ×ˢ univ) := by
    refine (i3.const_mul N').mono' (hw.memLp.aestronglyMeasurable.mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hDηc.comp continuous_snd).aestronglyMeasurable.prodMk hR.aestronglyMeasurable)))
      (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    calc ‖w z‖ * ‖fderiv ℝ η z.2 (R z)‖
        ≤ ‖w z‖ * (N' * ‖R z‖) := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ (hηD _) _
      _ = _ := by ring
  refine (((Integrable.bdd_mul i1 hηm (.of_forall fun z ↦ hηb z.2)).add j1).add
    (Integrable.bdd_mul i2 hηm (.of_forall fun z ↦ hηb z.2))).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The limit of the energies as the cutoff functions tend to one. -/
private theorem tendsto_integral_cutoff {G w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {ζ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {C N : ℝ}
    {s : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hC : 0 < C) (hN : 0 ≤ N) (hηb : ∀ x, ‖η x‖ ≤ N)
    (hζI : ∀ n x, ζ n x ∈ Icc (0 : ℝ) 1) (hζD : ∀ n x, ‖fderiv ℝ (ζ n) x‖ ≤ C / (n + 1))
    (hζ1 : ∀ x, ∀ᶠ n in atTop, ζ n x = 1) (hG : IntegrableOn G s)
    (hi : IntegrableOn (fun z ↦ ‖w z‖ * ‖R z‖) s)
    (hm : ∀ n, AEStronglyMeasurable (fun z ↦ ζ n z.2 * G z +
      η z.2 * w z * fderiv ℝ (ζ n) z.2 (R z)) (volume.restrict s)) :
    Tendsto (fun n ↦ ∫ z in s, (ζ n z.2 * G z + η z.2 * w z * fderiv ℝ (ζ n) z.2 (R z))) atTop
      (𝓝 (∫ z in s, G z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖G z‖ +
    N * C * (‖w z‖ * ‖R z‖)) hm (hG.norm.add (hi.const_mul (N * C)))
    (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
  · have h3 := hζI n z.2
    have h4 : ‖fderiv ℝ (ζ n) z.2‖ ≤ C := (hζD n z.2).trans (div_le_self hC.le (by simp))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg h3.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h3.2
    · rw [norm_mul, norm_mul]
      calc ‖η z.2‖ * ‖w z‖ * ‖fderiv ℝ (ζ n) z.2 (R z)‖
          ≤ N * ‖w z‖ * (C * ‖R z‖) := by
            gcongr
            · exact hηb _
            · exact ContinuousLinearMap.le_of_opNorm_le _ h4 _
        _ = _ := by ring
  · have h5 : Tendsto (fun n ↦ fderiv ℝ (ζ n) z.2 (R z)) atTop (𝓝 0) := by
      have h6 : Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1) * ‖R z‖) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const ‖R z‖
      exact squeeze_zero_norm (fun n ↦ ContinuousLinearMap.le_of_opNorm_le _ (hζD n z.2) _) h6
    have h7 := (h5.const_mul (η z.2 * w z)).const_add (G z)
    rw [mul_zero, add_zero] at h7
    refine h7.congr' ((hζ1 z.2).mono fun n hn ↦ ?_)
    beta_reduce
    rw [hn, one_mul]

/-- The tested inequality with a cutoff function, on the whole space. -/
private theorem exists_forall_cutoff_slice_le {P : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hP : MemLp P 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hR : MemLp R 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (heq : ∀ φ : 𝓓(timeCylinder T₀ T₁ (⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z in Ioo T₀ T₁ ×ˢ univ,
        (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, R z) + P z * φ z) ≤ 0)
    (hw : MemL2H1 T₀ T₁ ⊤ w Dw) (hw0 : ∀ z, 0 ≤ w z) {H : ℝ → ℝ}
    (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) (Ioo T₀ T₁ ×ˢ univ))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζ0 : ∀ x, 0 ≤ ζ x) :
    IntegrableOn (fun z ↦ (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z))
      (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, ζ x * H (u (t₂, x))) +
        ∫ z in Ioc t₁ t₂ ×ˢ univ, ((ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) +
          P z * (ζ z.2 * w z)) ≤ ∫ x, ζ x * H (u (t₁, x)) := by
  have h := exists_forall_slice_le (Ω := ⊤) (H := H) hu hP hR heq hw hw0 hH hHi hζ hζc
    (subset_univ _) hζ0
  rw [Opens.coe_top, Measure.restrict_univ] at h
  exact h

/-- **The tested inequality on the whole space for a field and a source**: let `∂ₜu + P − ∇·R ≤ 0`
on `(T₀, T₁) × ℝᵈ` with square integrable `P` and `R`, let `w ≥ 0` in `L²(H¹)` be a subgradient of
`H` at `u`, let `H(u)` be integrable, and let `η ≥ 0` be a bounded smooth weight with bounded
gradient. Then `∫ η H(u(t₂)) + ∫_{t₁}^{t₂} ∫ (⟪R, ∇(η w)⟫ + P η w) ≤ ∫ η H(u(t₁))` for all times
`t₁ ≤ t₂` outside a null set. -/
theorem exists_forall_weighted_slice_le_of_field {P : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hP : MemLp P 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hR : MemLp R 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (heq : ∀ φ : 𝓓(timeCylinder T₀ T₁ (⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z in Ioo T₀ T₁ ×ˢ univ,
        (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, R z) + P z * φ z) ≤ 0)
    (hw : MemL2H1 T₀ T₁ ⊤ w Dw) (hw0 : ∀ z, 0 ≤ w z) {H : ℝ → ℝ}
    (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) (Ioo T₀ T₁ ×ˢ univ))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) {N N' : ℝ}
    (hηN : ∀ x, η x ≤ N) (hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ N') :
    IntegrableOn (fun z ↦ (η z.2 • Dw z + w z • fderiv ℝ η z.2) (R z) +
        P z * (η z.2 * w z))
      (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      (∀ t ∈ S, Integrable fun x ↦ H (u (t, x))) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, η x * H (u (t₂, x))) +
        ∫ z in Ioc t₁ t₂ ×ˢ univ, ((η z.2 • Dw z + w z • fderiv ℝ η z.2) (R z) +
          P z * (η z.2 * w z)) ≤ ∫ x, η x * H (u (t₁, x)) := by
  obtain ⟨C, ζ, hC, hζ, hζc, hζI, hζD, hζ1⟩ := exists_cutoff_seq d
  have hN : 0 ≤ N := (hη0 0).trans (hηN 0)
  have hηb (x) : ‖η x‖ ≤ N := by
    rw [Real.norm_of_nonneg (hη0 x)]
    exact hηN x
  have i3 : IntegrableOn (fun z ↦ ‖w z‖ * ‖R z‖) (Ioo T₀ T₁ ×ˢ univ) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hw.memLp.norm
      hR.norm)
  have i4 := integrable_weighted_field hw hη hηb hηD hP hR
  have hsl : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), Integrable fun x ↦ H (u (t, x)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hHi
    exact hHi.prod_right_ae
  choose hK S hS hST hle using fun n ↦ exists_forall_cutoff_slice_le hu hP hR heq hw hw0 hH hHi
    ((hζ n).mul hη) ((hζc n).mul_right) fun x ↦ mul_nonneg (hζI n x).1 (hη0 x)
  refine ⟨i4, (⋂ n, S n) ∩ {t | Integrable fun x ↦ H (u (t, x))}, ?_,
    fun t ht ↦ hST 0 (mem_iInter.1 ht.1 0), fun t ht ↦ ht.2, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hS, hsl] with t h1 h2
    exact ⟨mem_iInter.2 h1, h2⟩
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST 0 (mem_iInter.1 h1.1 0)).1.trans ht.1,
      ht.2.trans_lt (hST 0 (mem_iInter.1 h2.1 0)).2⟩) Subset.rfl
  have hslice (t : ℝ) (ht : Integrable fun x ↦ H (u (t, x))) :
      Tendsto (fun n ↦ ∫ x, ζ n x * η x * H (u (t, x))) atTop (𝓝 (∫ x, η x * H (u (t, x)))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦
      ((hζ n).mul hη).continuous.aestronglyMeasurable.mul ht.aestronglyMeasurable)
      (ht.norm.const_mul N) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (hζI n x).1]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
        (hζI n x).2).trans (hηb x)) (norm_nonneg _)
    · exact tendsto_const_nhds.congr' ((hζ1 x).mono fun n hn ↦ by simp only [hn, one_mul])
  have hD (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun x ↦ ζ n x * η x) x = ζ n x • fderiv ℝ η x + η x • fderiv ℝ (ζ n) x :=
    fderiv_fun_mul ((hζ n).differentiable (by simp) x) (hη.differentiable (by simp) x)
  set G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (η z.2 • Dw z + w z • fderiv ℝ η z.2) (R z) + P z * (η z.2 * w z)
  have hG (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
      ((ζ n z.2 * η z.2) • Dw z + w z • fderiv ℝ (fun x ↦ ζ n x * η x) z.2) (R z) +
        P z * (ζ n z.2 * η z.2 * w z) =
      ζ n z.2 * G z + η z.2 * w z * fderiv ℝ (ζ n) z.2 (R z) := by
    simp only [G, hD, add_apply, smul_apply, smul_eq_mul]
    ring
  have henergy := tendsto_integral_cutoff (R := R) (w := w) hC hN hηb hζI hζD hζ1
    (i4.mono_set hsub) (i3.mono_set hsub)
    fun n ↦ (((hK n).mono_set hsub).congr (.of_forall (hG n))).aestronglyMeasurable
  refine le_of_tendsto_of_tendsto' ((hslice t₂ h2.2).add henergy) (hslice t₁ h1.2) fun n ↦ ?_
  have h3 := hle n t₁ (mem_iInter.1 h1.1 n) t₂ (mem_iInter.1 h2.1 n) h12
  simp only [hG] at h3
  exact h3

/-- **The tested inequality on the whole space**: let `u` be a subsolution on `(T₀, T₁) × ℝᵈ`, let
`w ≥ 0` in `L²(H¹)` be a subgradient of `H` at `u`, let `H(u)` be integrable, and let `η ≥ 0` be a
bounded smooth weight with bounded gradient. Then
`∫ η H(u(t₂)) + ∫_{t₁}^{t₂} ∫ (⟪A ∇u, ∇(η w)⟫ + (b·∇u) η w) ≤ ∫ η H(u(t₁))` for all times `t₁ ≤ t₂`
outside a null set. -/
theorem IsWeakSubsolution.exists_forall_weighted_slice_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b)
    (hw : MemL2H1 T₀ T₁ ⊤ w Dw) (hw0 : ∀ z, 0 ≤ w z) {H : ℝ → ℝ}
    (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) (Ioo T₀ T₁ ×ˢ univ))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) {N N' : ℝ}
    (hηN : ∀ x, η x ≤ N) (hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ N') :
    IntegrableOn (fun z ↦ (η z.2 • Dw z + w z • fderiv ℝ η z.2) (A z (gradOf (Du z))) +
        Du z (b z) * (η z.2 * w z))
      (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      (∀ t ∈ S, Integrable fun x ↦ H (u (t, x))) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, η x * H (u (t₂, x))) +
        ∫ z in Ioc t₁ t₂ ×ˢ univ, ((η z.2 • Dw z + w z • fderiv ℝ η z.2) (A z (gradOf (Du z))) +
          Du z (b z) * (η z.2 * w z)) ≤ ∫ x, η x * H (u (t₁, x)) := by
  exact exists_forall_weighted_slice_le_of_field h.1.memLp (h.1.memLp_drift hA) (h.1.memLp_flux hA)
    h.integral_tested_le hw hw0 hH hHi hη hη0 hηN hηD

/-- **The tested inequality on the whole space** without weight:
`∫ H(u(t₂)) + ∫_{t₁}^{t₂} ∫ (⟪A ∇u, ∇w⟫ + (b·∇u) w) ≤ ∫ H(u(t₁))` for all times `t₁ ≤ t₂` outside a
null set. -/
theorem IsWeakSubsolution.exists_forall_global_slice_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b)
    (hw : MemL2H1 T₀ T₁ ⊤ w Dw) (hw0 : ∀ z, 0 ≤ w z) {H : ℝ → ℝ}
    (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) (Ioo T₀ T₁ ×ˢ univ)) :
    IntegrableOn (fun z ↦ Dw z (A z (gradOf (Du z))) + Du z (b z) * w z)
      (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      (∀ t ∈ S, Integrable fun x ↦ H (u (t, x))) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, H (u (t₂, x))) +
        ∫ z in Ioc t₁ t₂ ×ˢ univ, (Dw z (A z (gradOf (Du z))) + Du z (b z) * w z) ≤
        ∫ x, H (u (t₁, x)) := by
  simpa using h.exists_forall_weighted_slice_le hA hw hw0 hH hHi (η := fun _ ↦ 1) contDiff_const
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (N' := 0) (fun _ ↦ by simp)

/-! ### The square integral and the mass of the positive part -/

/-- **The energy inequality on the whole space** for the truncations `(u − k)₊`, `k ≥ 0`, of a
subsolution of `∂ₜu − ∇·(A ∇u) = 0`. -/
theorem IsWeakSubsolution.exists_forall_global_sq_sub_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) {k : ℝ} (hk : 0 ≤ k) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      (∀ t ∈ S, Integrable fun x ↦ max (u (t, x) - k) 0 ^ 2) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, max (u (t₂, x) - k) 0 ^ 2) +
        2 * lam * ∫ z in Ioc t₁ t₂ ×ˢ univ, ‖{z | k < u z}.indicator Du z‖ ^ 2 ≤
        ∫ x, max (u (t₁, x) - k) 0 ^ 2 := by
  have hw := h.1.posPart_sub_of_nonneg hk
  have hi : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) := hw.memLp.integrable_sq
  have hDi : IntegrableOn (fun z ↦ ‖{z | k < u z}.indicator Du z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp_deriv.norm.integrable_sq
  obtain ⟨hK, S, hS, hST, hSi, hle⟩ := h.exists_forall_global_slice_le hA hw
    (H := fun y ↦ max (y - k) 0 ^ 2 / 2) (fun z ↦ le_max_right _ _)
    (fun z y ↦ half_posPart_sq_add_le k (u z) y) (hi.div_const 2)
  refine ⟨S, hS, hST, fun t ht ↦ ?_, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  · refine ((hSi t ht).const_mul 2).congr (.of_forall fun x ↦ ?_)
    ring
  have h3 := hle t₁ h1 t₂ h2 h12
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
  have h4 : ∫ z in Ioc t₁ t₂ ×ˢ univ, lam * ‖{z | k < u z}.indicator Du z‖ ^ 2 ≤
      ∫ z in Ioc t₁ t₂ ×ˢ univ, ({z | k < u z}.indicator Du z (A z (gradOf (Du z))) +
        Du z ((0 : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z) *
          max (u z - k) 0) := by
    refine setIntegral_mono_ae_restrict (IntegrableOn.mono_set (hDi.const_mul lam) hsub)
      (hK.mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hA.lower] with z hz
    have h5 := hz (gradOf (Du z))
    rw [real_inner_comm, inner_gradOf, norm_gradOf] at h5
    by_cases h6 : k < u z
    · rw [indicator_of_mem (show z ∈ {z | k < u z} from h6)]
      simpa using h5
    · rw [indicator_of_notMem (show z ∉ {z | k < u z} from h6)]
      simp
  rw [integral_const_mul] at h4
  rw [integral_div, integral_div] at h3
  linarith

/-- **The energy inequality on the whole space** for the positive part of a subsolution of
`∂ₜu − ∇·(A ∇u) = 0`. -/
theorem IsWeakSubsolution.exists_forall_global_sq_le (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      (∀ t ∈ S, Integrable fun x ↦ max (u (t, x)) 0 ^ 2) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, max (u (t₂, x)) 0 ^ 2) +
        2 * lam * ∫ z in Ioc t₁ t₂ ×ˢ univ, ‖{z | 0 < u z}.indicator Du z‖ ^ 2 ≤
        ∫ x, max (u (t₁, x)) 0 ^ 2 := by
  simpa only [sub_zero] using h.exists_forall_global_sq_sub_le hA le_rfl

/-- The convex function `√(y₊² + δ²) − δ`, its derivative and its bounds. -/
theorem sqrt_posPart_facts {δ : ℝ} (hδ : 0 < δ) (y y' : ℝ) :
    √(max y 0 ^ 2 + δ ^ 2) - δ + max y 0 / √(max y 0 ^ 2 + δ ^ 2) * (y' - y) ≤
      √(max y' 0 ^ 2 + δ ^ 2) - δ ∧
    0 ≤ √(max y 0 ^ 2 + δ ^ 2) - δ ∧ √(max y 0 ^ 2 + δ ^ 2) - δ ≤ max y 0 ∧
    √(max y 0 ^ 2 + δ ^ 2) - δ ≤ (2 * δ)⁻¹ * max y 0 ^ 2 := by
  set p := max y 0
  set q := max y' 0
  have hp : 0 ≤ p := le_max_right _ _
  have hq : 0 ≤ q := le_max_right _ _
  have hs : 0 < √(p ^ 2 + δ ^ 2) := by positivity
  have hs2 : √(p ^ 2 + δ ^ 2) ^ 2 = p ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : p * q + δ ^ 2 ≤ √(q ^ 2 + δ ^ 2) * √(p ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (p - q))]
    have h2 : p * (y' - y) ≤ p * (q - p) := by
      rcases le_total y 0 with h3 | h3
      · simp [p, max_eq_right h3]
      · have h4 : p = y := max_eq_left h3
        have h5 : y' ≤ q := le_max_left _ _
        exact mul_le_mul_of_nonneg_left (by linarith) hp
    have h3 : √(p ^ 2 + δ ^ 2) + p / √(p ^ 2 + δ ^ 2) * (y' - y) ≤ √(q ^ 2 + δ ^ 2) := by
      rw [div_mul_eq_mul_div, ← sub_nonneg]
      have e : √(q ^ 2 + δ ^ 2) - (√(p ^ 2 + δ ^ 2) + p * (y' - y) / √(p ^ 2 + δ ^ 2)) =
          (√(q ^ 2 + δ ^ 2) * √(p ^ 2 + δ ^ 2) - √(p ^ 2 + δ ^ 2) ^ 2 - p * (y' - y)) /
            √(p ^ 2 + δ ^ 2) := by
        field_simp
        ring
      rw [e, hs2]
      refine div_nonneg ?_ hs.le
      nlinarith
    linarith
  · rw [sub_nonneg]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hp hδ.le]
  · rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : ((2 * δ)⁻¹ * p ^ 2 + δ) ^ 2 = ((2 * δ)⁻¹ * p ^ 2) ^ 2 + p ^ 2 + δ ^ 2 := by
      field_simp
      ring
    rw [e]
    linarith [sq_nonneg ((2 * δ)⁻¹ * p ^ 2)]

/-- The derivative of `s ↦ s / √(s² + δ²)`. -/
private theorem hasDerivAt_div_sqrt {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ s / √(s ^ 2 + δ ^ 2)) ∧
    ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s / √(s ^ 2 + δ ^ 2)) (δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3) s ∧
      0 ≤ δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3 ∧ |δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3| ≤ δ⁻¹ := by
  have hpos (s : ℝ) : 0 < s ^ 2 + δ ^ 2 := by positivity
  refine ⟨contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ (hpos s).ne')
    fun s ↦ (Real.sqrt_pos.2 (hpos s)).ne', fun s ↦ ?_⟩
  have hs : 0 < √(s ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (hpos s)
  have hs2 : √(s ^ 2 + δ ^ 2) ^ 2 = s ^ 2 + δ ^ 2 := Real.sq_sqrt (hpos s).le
  have h0 : 0 ≤ δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3 := by positivity
  refine ⟨?_, h0, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + δ ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (δ ^ 2)
    refine ((hasDerivAt_id s).div (h1.sqrt (hpos s).ne') hs.ne').congr_deriv ?_
    simp only [id]
    field_simp
    rw [hs2]
    ring
  · rw [abs_of_nonneg h0]
    have h1 : δ ≤ √(s ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
    calc δ ^ 2 / √(s ^ 2 + δ ^ 2) ^ 3 ≤ δ ^ 2 / δ ^ 3 := by gcongr
      _ = δ⁻¹ := by field_simp

/-- The integral of `√(u₊² + δ²) − δ` is nonincreasing in time. -/
theorem IsWeakSubsolution.exists_forall_sqrt_posPart_le (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
        ∫⁻ x, ENNReal.ofReal (√(max (u (t₂, x)) 0 ^ 2 + δ ^ 2) - δ) ≤
          ∫⁻ x, ENNReal.ofReal (√(max (u (t₁, x)) 0 ^ 2 + δ ^ 2) - δ) := by
  obtain ⟨hψ, hψ'⟩ := hasDerivAt_div_sqrt hδ
  have hw := h.1.posPart.comp_contDiff_sub hψ (fun s ↦ (hψ' s).1) fun s ↦ (hψ' s).2.2
  simp only [zero_div, sub_zero] at hw
  have hi : IntegrableOn (fun z ↦ max (u z) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    h.1.posPart.memLp.integrable_sq
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    h.1.memLp.aestronglyMeasurable
  have hHc : Continuous fun y : ℝ ↦ √(max y 0 ^ 2 + δ ^ 2) - δ := by fun_prop
  obtain ⟨-, S, hS, hST, hSi, hle⟩ := h.exists_forall_global_slice_le hA hw
    (H := fun y ↦ √(max y 0 ^ 2 + δ ^ 2) - δ) (fun z ↦ by positivity)
    (fun z y ↦ (sqrt_posPart_facts hδ (u z) y).1)
    ((hi.const_mul (2 * δ)⁻¹).mono' (hHc.comp_aestronglyMeasurable hum) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sqrt_posPart_facts hδ (u z) 0).2.1]
      exact (sqrt_posPart_facts hδ (u z) 0).2.2.2))
  refine ⟨S, hS, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have h3 := hle t₁ h1 t₂ h2 h12
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
  rw [← ofReal_integral_eq_lintegral_ofReal (hSi t₁ h1)
      (.of_forall fun x ↦ (sqrt_posPart_facts hδ _ 0).2.1),
    ← ofReal_integral_eq_lintegral_ofReal (hSi t₂ h2)
      (.of_forall fun x ↦ (sqrt_posPart_facts hδ _ 0).2.1)]
  refine ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right ?_).trans h3)
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hA.lower] with z hz
  have h5 := hz (gradOf (Du z))
  rw [real_inner_comm, inner_gradOf] at h5
  have h6 := (mul_nonneg hA.lam_pos.le (sq_nonneg _)).trans h5
  by_cases h7 : 0 < u z
  · rw [indicator_of_mem (show z ∈ {z | 0 < u z} from h7)]
    simpa using mul_nonneg (hψ' (max (u z) 0)).2.1 h6
  · rw [indicator_of_notMem (show z ∉ {z | 0 < u z} from h7)]
    simp

/-- The integral of `g₊` as a limit of the integrals of `√(g₊² + δ²) − δ`. -/
theorem lintegral_ofReal_le_of_forall_sqrt {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hum : AEMeasurable g volume) {K : ℝ≥0∞} (h : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal
      (√(max (g x) 0 ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1)) ≤ K) :
    ∫⁻ x, ENNReal.ofReal (g x) ≤ K := by
  have hlim (y : ℝ) : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (√(max y 0 ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal y)) := by
    have h3 : Continuous fun δ : ℝ ↦ ENNReal.ofReal (√(max y 0 ^ 2 + δ ^ 2) - δ) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h4 := (h3.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero,
      Real.sqrt_sq (le_max_right y 0), ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left zero_le] at h4
    exact h4
  calc ∫⁻ x, ENNReal.ofReal (g x)
      = ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal
          (√(max (g x) 0 ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1))) atTop :=
        lintegral_congr fun x ↦ (hlim _).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal
          (√(max (g x) 0 ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1))) atTop :=
        lintegral_liminf_le' fun n ↦ ((((hum.max aemeasurable_const).pow_const 2).add_const
          _).sqrt.sub_const _).ennreal_ofReal
    _ ≤ K := liminf_le_of_frequently_le' (Eventually.of_forall h).frequently

/-- **The mass of the positive part is nonincreasing**: for a subsolution of
`∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ`, `∫ u₊(t₂) ≤ ∫ u₊(t₁)` for all times `t₁ ≤ t₂` outside a
null set. The integrals may be infinite. -/
theorem IsWeakSubsolution.exists_forall_lintegral_le (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
        ∫⁻ x, ENNReal.ofReal (u (t₂, x)) ≤ ∫⁻ x, ENNReal.ofReal (u (t₁, x)) := by
  have hδ (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose S hS hle using fun n : ℕ ↦ h.exists_forall_sqrt_posPart_le hA (hδ n)
  refine ⟨(⋂ n, S n) ∩ {t | AEStronglyMeasurable (fun x ↦ u (t, x)) volume}, ?_,
    fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hS, ae_memLp_slice h.1.memLp] with t h1 h2
    exact ⟨mem_iInter.2 h1, by simpa using h2.aestronglyMeasurable⟩
  have hum : AEMeasurable (fun x ↦ u (t₂, x)) volume := h2.2.aemeasurable
  refine lintegral_ofReal_le_of_forall_sqrt hum fun n ↦ ?_
  refine (hle n t₁ (mem_iInter.1 h1.1 n) t₂ (mem_iInter.1 h2.1 n) h12).trans ?_
  refine lintegral_mono fun x ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (sqrt_posPart_facts (hδ n) _ 0).2.2.1).trans ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

end EllipticRegularity.Parabolic
