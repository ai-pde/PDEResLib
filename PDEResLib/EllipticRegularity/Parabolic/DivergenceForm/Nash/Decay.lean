import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.DecayInTime
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.ReverseHolder
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Nash.GlobalEnergy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Nash

/-!
# Nash's decay estimate

Weak solutions of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` satisfy
`|u(t, x)| ≤ C (t − s)^{−d/2} ∫ |u(s)|`, with a constant that depends only on the dimension and the
ellipticity constants. This is the on-diagonal bound for the fundamental solution.

## Main results

* `exists_integral_sq_le_of_isWeakSubsolution`: **Nash's decay estimate** for the square integral.
* `ae_slab_of_ae_cylinder`: properties that hold almost everywhere on cylinders hold almost
  everywhere on `(T₀, T₁) × ℝᵈ`.
* `exists_ae_le_rpow_of_isWeakSubsolution`: the pointwise bound for subsolutions of bounded mass.
* `exists_ae_abs_le_integral_of_isWeakSolution`: the bound from `L¹` to `L^∞` for solutions.

## Implementation notes

Nash's inequality and the energy inequality give `y' ≤ −c y^{1+2/d}` for `y(t) = ∫ u₊(t)²`, in
integrated form. The pointwise bound follows from the square integral bound by local boundedness,
so the adjoint equation is not needed.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
* E. B. Fabes, D. W. Stroock, *A new proof of Moser's parabolic Harnack inequality using the old
  ideas of Nash*, Archive for Rational Mechanics and Analysis 96 (1986), 327–338.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- Nash's inequality for the squares of the norms of a function of mass at most `M`. -/
private theorem exists_nash_sq (d : ℕ+) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, 0 ≤ f x) → MemWkp volume ⊤ 2 1 f → weakFDeriv volume ⊤ f =ᵐ[volume] Df →
      ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal M →
      (∫ x, f x ^ 2) ^ (1 + 2 / (d : ℝ)) ≤ K * (M ^ 2) ^ (2 / (d : ℝ)) * ∫ x, ‖Df x‖ ^ 2 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.pos
  have hβ : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)  := volume_real_ball_pos d
  set K : ℝ := 2 ^ (1 + 2 / (d : ℝ)) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (-(1 / (d : ℝ))) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K ^ 2, by positivity, fun f Df M hM hf0 hf hDf hfM ↦ ?_⟩
  have hf2 : MemLp f 2 volume := by simpa using hf.memLp
  have hD2 : MemLp (weakFDeriv volume ⊤ f) 2 volume := by simpa using hf.memLp_weakFDeriv le_rfl
  have e1 : eLpNorm f 1 volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf2.aestronglyMeasurable]
    exact (lintegral_congr fun x ↦ Real.eNorm_of_nonneg (hf0 x)).trans_le hfM
  have hf1 : MemLp f 1 volume :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (e1.trans_lt ENNReal.ofReal_lt_top)
  have h := eLpNorm_two_rpow_le_nash hf hf1
  rw [finrank_euclideanSpace_fin, ← hK] at h
  have h1 := ENNReal.toReal_le_of_le_ofReal hM e1
  have h2 : (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, f x ^ 2 := by
    rw [toReal_eLpNorm_two_sq hf2]
    simp
  have h3 : (eLpNorm (weakFDeriv volume ⊤ f) 2 volume).toReal ^ 2 = ∫ x, ‖Df x‖ ^ 2 := by
    rw [toReal_eLpNorm_two_sq hD2]
    exact integral_congr_ae (hDf.mono fun x hx ↦ by simp only [hx])
  rw [← h2, ← h3]
  set a := (eLpNorm f 2 volume).toReal
  set g := (eLpNorm (weakFDeriv volume ⊤ f) 2 volume).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hg : 0 ≤ g := ENNReal.toReal_nonneg
  calc (a ^ 2) ^ (1 + 2 / (d : ℝ)) = (a ^ (1 + 2 / (d : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_mul ha,
          mul_comm]
    _ ≤ (K * (g * M ^ (2 / (d : ℝ)))) ^ 2 := by
        refine pow_le_pow_left₀ (Real.rpow_nonneg ha _) (h.trans ?_) 2
        gcongr
    _ = K ^ 2 * (M ^ 2) ^ (2 / (d : ℝ)) * g ^ 2 := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM, mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul hM,
          Real.rpow_natCast]
        ring

/-- A lower bound `a ≤ ∫ g(t, x) dx` for almost every `t ∈ (t₁, t₂]` gives
`(t₂ − t₁) a ≤ ∫∫ g` over `(t₁, t₂] × ℝᵈ`. -/
private theorem sub_mul_le_setIntegral_prod {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₁ t₂ a : ℝ}
    (hg : IntegrableOn g (Ioc t₁ t₂ ×ˢ univ)) (h12 : t₁ ≤ t₂)
    (h : ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂), a ≤ ∫ x, g (t, x)) :
    (t₂ - t₁) * a ≤ ∫ z in Ioc t₁ t₂ ×ˢ univ, g z := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hg
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hg]
  have h1 := integral_mono_ae (integrable_const a) hg.integral_prod_left h
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le h12, smul_eq_mul] at h1

/-- The constants of Nash's decay estimate: a bound of `Y^{1/D}` as a bound of `Y`. -/
private theorem le_mul_rpow_of_rpow_le {Y M K lam p D τ : ℝ} (hY : 0 ≤ Y) (hM : 0 < M) (hK : 0 < K)
    (hlam : 0 < lam) (hD : 0 ≤ D) (hpD : p * D = 1) (hq : 0 < 1 - (2 : ℝ) ^ (-p)) (hτ : 0 < τ)
    (h : Y ^ p ≤ 2 / (2 * lam / (K * (M ^ 2) ^ p) * (1 - 2 ^ (-p)) * τ)) :
    Y ≤ (K / (lam * (1 - 2 ^ (-p)))) ^ D * M ^ 2 * τ ^ (-D) := by
  calc Y = (Y ^ p) ^ D := by rw [← Real.rpow_mul hY, hpD, Real.rpow_one]
    _ ≤ (2 / (2 * lam / (K * (M ^ 2) ^ p) * (1 - 2 ^ (-p)) * τ)) ^ D := by gcongr
    _ = (K / (lam * (1 - 2 ^ (-p))) * (M ^ 2) ^ p * τ⁻¹) ^ D := by
        congr 1
        field_simp
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hpD,
          Real.rpow_one, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]

/-- **The differential inequality in integrated form**: if `y^{1+p} ≤ k ∫ |G(t, ·)|²` for almost
every `t`, and `y(t₂) + 2 lam ∫∫ |G|² ≤ y(t₁)`, then `y(t₂) + (2 lam/k) y(t₂)^{1+p} (t₂ − t₁) ≤
y(t₁)`, as `y` is nonincreasing. -/
private theorem add_rpow_mul_le_of_energy {T₀ T₁ lam k p : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hp : 0 < p) {S : Set ℝ} {y : ℝ → ℝ}
    {G : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hG : IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ)) (hy : ∀ t, 0 ≤ y t)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) (hST : S ⊆ Ioo T₀ T₁)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), y t ^ (1 + p) ≤ k * ∫ x, ‖G (t, x)‖ ^ 2)
    (hle : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
      y t₂ + 2 * lam * ∫ z in Ioc t₁ t₂ ×ˢ univ, ‖G z‖ ^ 2 ≤ y t₁) :
    ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → y t₂ + 2 * lam / k * y t₂ ^ (1 + p) * (t₂ - t₁) ≤ y t₁ := by
  intro t₁ h1 t₂ h2 h12
  have hsub : Ioc t₁ t₂ ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩
  have h3 : (t₂ - t₁) * (k⁻¹ * y t₂ ^ (1 + p)) ≤ ∫ z in Ioc t₁ t₂ ×ˢ univ, ‖G z‖ ^ 2 := by
    refine sub_mul_le_setIntegral_prod (hG.mono_set (prod_mono hsub Subset.rfl)) h12 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hslice,
      ae_restrict_of_ae_restrict_of_subset hsub hS, ae_restrict_mem measurableSet_Ioc]
      with t h4 h5 h6
    have h7 : y t₂ ≤ y t := (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (integral_nonneg fun z ↦ sq_nonneg _))).trans (hle t h5 t₂ h2 h6.2)
    rw [inv_mul_le_iff₀ hk]
    exact (Real.rpow_le_rpow (hy _) h7 (by positivity)).trans h4
  refine (add_le_add_right ?_ _).trans (hle t₁ h1 t₂ h2 h12)
  calc 2 * lam / k * y t₂ ^ (1 + p) * (t₂ - t₁)
      = 2 * lam * ((t₂ - t₁) * (k⁻¹ * y t₂ ^ (1 + p))) := by ring
    _ ≤ _ := by gcongr

/-- **Nash's decay estimate**: if `∂ₜu − ∇·(A ∇u) ≤ 0` on `(T₀, T₁) × ℝᵈ` and `∫ u₊(t) ≤ M` for
almost every `t`, then `∫ u₊(t)² ≤ C M² (t − T₀)^{−d/2}`. There is no condition on the size of `u`
at the initial time. The constant depends only on the dimension and the lower ellipticity
constant. -/
theorem exists_integral_sq_le_of_isWeakSubsolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Lam B M : ℝ),
      IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0 → 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫⁻ x, ENNReal.ofReal (u (t, x)) ≤ ENNReal.ofReal M) →
      ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), (Integrable fun x ↦ max (u (t, x)) 0 ^ 2) ∧
        ∫ x, max (u (t, x)) 0 ^ 2 ≤ C * M ^ 2 * (t - T₀) ^ (-((d : ℝ) / 2)) := by
  obtain ⟨K, hK, hnash⟩ := exists_nash_sq d
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.pos
  set p : ℝ := 2 / (d : ℝ) with hp
  have hp0 : 0 < p := by positivity
  have hq : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hp0))
  refine ⟨(K / (lam * (1 - 2 ^ (-p)))) ^ ((d : ℝ) / 2), by positivity,
    fun T₀ T₁ A u Du Lam B M hu hA hM hmass ↦ ?_⟩
  obtain ⟨S, hS, hST, hSi, hle⟩ := hu.exists_forall_global_sq_le hA
  have hw := hu.1.posPart
  set Dw := {z | 0 < u z}.indicator Du
  set y : ℝ → ℝ := fun t ↦ ∫ x, max (u (t, x)) 0 ^ 2 with hy
  have hy0 (t : ℝ) : 0 ≤ y t := integral_nonneg fun x ↦ sq_nonneg _
  have hDi : IntegrableOn (fun z ↦ ‖Dw z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp_deriv.norm.integrable_sq
  -- Nash's inequality on almost every slice
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      y t ^ (1 + p) ≤ K * (M ^ 2) ^ p * ∫ x, ‖Dw (t, x)‖ ^ 2 := by
    filter_upwards [hw.ae_memWkp, hmass] with t h1 h2
    refine hnash _ _ M hM (fun x ↦ le_max_right _ _) h1.1 (by simpa using h1.2) ?_
    simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)] using h2
  rcases hM.eq_or_lt with rfl | hM0
  · filter_upwards [hS, hslice] with t ht h1
    refine ⟨hSi t ht, le_of_eq ?_⟩
    rw [zero_pow two_ne_zero, Real.zero_rpow hp0.ne', mul_zero, zero_mul] at h1
    have h2 : y t ^ (1 + p) = 0 := le_antisymm h1 (Real.rpow_nonneg (hy0 t) _)
    rw [zero_pow two_ne_zero, mul_zero, zero_mul]
    exact ((Real.rpow_eq_zero (hy0 t) (by positivity)).1 h2)
  have hc0 : 0 < K * (M ^ 2) ^ p := by positivity
  filter_upwards [hS] with t ht
  refine ⟨hSi t ht, ?_⟩
  have htT := (hST ht).1
  have h1 := rpow_le_of_forall_add_rpow_mul_le htT (by positivity) hp0
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (hST ht).2.le) hS) ht
    (fun s _ ↦ hy0 s) fun t₁ h1 t₂ h2 _ h12 _ ↦
      add_rpow_mul_le_of_energy hlam hc0 hp0 hDi hy0 hS hST hslice hle t₁ h1 t₂ h2 h12
  exact le_mul_rpow_of_rpow_le (hy0 t) hM0 hK hlam (by positivity)
    (by rw [hp]; field_simp) hq (sub_pos.2 htT) h1

/-- The mean of `u₊²` over a cylinder, when its integral over almost every slice is at most `Y`. -/
theorem setLAverage_cylinder_le {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {R Y : ℝ} (hR : 0 < R)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc (z.1 - R ^ 2) z.1 ×ˢ univ)))
    (h : ∀ᵐ t ∂volume.restrict (Ioc (z.1 - R ^ 2) z.1),
      (Integrable fun x ↦ max (u (t, x)) 0 ^ 2) ∧ ∫ x, max (u (t, x)) 0 ^ 2 ≤ Y) :
    ⨍⁻ y in cylinder z R, ENNReal.ofReal (max (u y - 0) 0 ^ 2) ≤
      ENNReal.ofReal (Y / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ (d : ℕ))⁻¹) := by
  have hβ : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)  := volume_real_ball_pos d
  have h1 : ∫⁻ y in cylinder z R, ENNReal.ofReal (max (u y - 0) 0 ^ 2) ≤
      ENNReal.ofReal (R ^ 2 * Y) := by
    calc ∫⁻ y in cylinder z R, ENNReal.ofReal (max (u y - 0) 0 ^ 2)
        ≤ ∫⁻ y in Ioc (z.1 - R ^ 2) z.1 ×ˢ univ, ENNReal.ofReal (max (u y) 0 ^ 2) := by
          simp only [sub_zero]
          exact lintegral_mono_set (prod_mono Subset.rfl (subset_univ _))
      _ = ∫⁻ t in Ioc (z.1 - R ^ 2) z.1, ∫⁻ x, ENNReal.ofReal (max (u (t, x)) 0 ^ 2) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hu ⊢
          exact lintegral_prod _ ((hu.aemeasurable.max aemeasurable_const).pow_const
            2).ennreal_ofReal
      _ ≤ ∫⁻ _ in Ioc (z.1 - R ^ 2) z.1, ENNReal.ofReal Y := by
          refine lintegral_mono_ae (h.mono fun t ht ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal ht.1 (.of_forall fun x ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ht.2
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_sub_cancel, mul_comm,
            ENNReal.ofReal_mul (by positivity)]
  rw [setLAverage_eq, volume_cylinder z hR, ← ofReal_measureReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.div_le_div_right h1 _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
  ring

/-- The square root of the mean of `u₊²` over a cylinder, when its integral over almost every slice
is at most `Y`. -/
theorem laverage_cylinder_le {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {R Y : ℝ} (hR : 0 < R) (hY : 0 ≤ Y)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc (z.1 - R ^ 2) z.1 ×ˢ univ)))
    (h : ∀ᵐ t ∂volume.restrict (Ioc (z.1 - R ^ 2) z.1),
      (Integrable fun x ↦ max (u (t, x)) 0 ^ 2) ∧ ∫ x, max (u (t, x)) 0 ^ 2 ≤ Y) :
    ((⨍⁻ y in cylinder z R, ENNReal.ofReal (max (u y - 0) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
      √(Y / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * √(R ^ (d : ℕ))⁻¹ := by
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  exact ENNReal.rpow_le_rpow (setLAverage_cylinder_le hR hu h) (by norm_num)

/-- A property that holds almost everywhere on the cylinders `Q_{R/2}(z)` with `z₁ = T₀ + 2R²` holds
almost everywhere on `(T₀, T₁) × ℝᵈ`. -/
theorem ae_slab_of_ae_cylinder {T₀ T₁ : ℝ} {P : ℝ × EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → z.1 = T₀ + 2 * R ^ 2 → z.1 < T₁ →
      ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), P y) :
    ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))), P z := by
  refine ae_restrict_of_forall_nhds (measurableSet_Ioo.prod .univ) fun z₀ hz ↦ ?_
  have h0 : T₀ < z₀.1 := hz.1.1
  have h1 : z₀.1 < T₁ := hz.1.2
  obtain ⟨ε, hε0, hε⟩ := exists_between
    (lt_min (by linarith : 0 < T₁ - z₀.1) (by linarith : 0 < (z₀.1 - T₀) / 8))
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε
  have hR2 : √((z₀.1 + ε - T₀) / 2) ^ 2 = (z₀.1 + ε - T₀) / 2 := Real.sq_sqrt (by linarith)
  have hR0 : 0 < √((z₀.1 + ε - T₀) / 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨_, prod_mem_nhds (Ioc_mem_nhds ?_ ?_) (ball_mem_nhds _ (by positivity)),
    h (z₀.1 + ε, z₀.2) _ hR0 ?_ ?_⟩
  · rw [div_pow, hR2]
    linarith
  · linarith
  · rw [hR2]
    ring
  · linarith

/-- The constants of the pointwise decay: `√(C₁ M² a^{−δ}/β) √(a^{−δ}) ≤ √(C₁/β) 2^δ M τ^{−δ}` for
`0 < τ ≤ 2a`. -/
private theorem sqrt_mul_sqrt_rpow_le {C₁ β M a δ τ : ℝ} (hC₁ : 0 < C₁) (hβ : 0 < β) (hM : 0 ≤ M)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hτa : τ ≤ 2 * a) :
    √(C₁ * M ^ 2 * a ^ (-δ) / β) * √(a ^ (-δ)) ≤ √(C₁ / β) * 2 ^ δ * M * τ ^ (-δ) := by
  have h1 : a ^ (-δ) ≤ 2 ^ δ * τ ^ (-δ) := by
    calc a ^ (-δ) ≤ (τ / 2) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hδ)
      _ = _ := by
          rw [Real.div_rpow hτ.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  calc √(C₁ * M ^ 2 * a ^ (-δ) / β) * √(a ^ (-δ)) = √(C₁ / β) * M * a ^ (-δ) := by
        rw [show C₁ * M ^ 2 * a ^ (-δ) / β = C₁ / β * M ^ 2 * a ^ (-δ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hM, mul_assoc,
          Real.mul_self_sqrt (by positivity)]
    _ ≤ √(C₁ / β) * M * (2 ^ δ * τ ^ (-δ)) := by gcongr
    _ = _ := by ring

/-- **The pointwise decay of subsolutions of bounded mass**: if `∂ₜu − ∇·(A ∇u) ≤ 0` on
`(T₀, T₁) × ℝᵈ` and `∫ u₊(t) ≤ M` for almost every `t`, then `u(t, x) ≤ C M (t − T₀)^{−d/2}` almost
everywhere. The constant depends only on the dimension and the ellipticity constants. -/
theorem exists_ae_le_rpow_of_isWeakSubsolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (M : ℝ),
      IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 → 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫⁻ x, ENNReal.ofReal (u (t, x)) ≤ ENNReal.ofReal M) →
      ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
        u z ≤ C * M * (z.1 - T₀) ^ (-((d : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hL2⟩ := exists_integral_sq_le_of_isWeakSubsolution d hlam
  obtain ⟨C₂, hC₂, hbd⟩ := exists_ae_le_of_isWeakSubsolution d hlam Lam 0
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβd
  have hβ : 0 < β  := volume_real_ball_pos d
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.pos
  refine ⟨C₂ * √(C₁ / β) * 2 ^ ((d : ℝ) / 2), by positivity,
    fun T₀ T₁ A u Du M hu hA hM hmass ↦ ?_⟩
  have hdec := hL2 T₀ T₁ A u Du Lam 0 M hu hA hM hmass
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    hu.1.memLp.aestronglyMeasurable
  refine ae_slab_of_ae_cylinder fun z R hR0 hz h1 ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, a = R ^ 2 := ⟨_, rfl⟩
  have hR2 := ha.symm
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  have hsub : Ioc (z.1 - R ^ 2) z.1 ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hRd : (R ^ (d : ℕ))⁻¹ = a ^ (-((d : ℝ) / 2)) := by
    rw [Real.rpow_neg ha0.le, Real.rpow_div_two_eq_sqrt _ ha0.le, ha, Real.sqrt_sq hR0.le,
      Real.rpow_natCast]
  have h2 := laverage_cylinder_le (u := u) (z := z) (Y := C₁ * M ^ 2 * a ^ (-((d : ℝ) / 2))) hR0
    (by positivity) (hum.mono_measure (Measure.restrict_mono (prod_mono hsub Subset.rfl)
      le_rfl)) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdec,
        ae_restrict_mem measurableSet_Ioc] with t h3 h4
      refine ⟨h3.1, h3.2.trans ?_⟩
      gcongr ?_ * ?_
      exact Real.rpow_le_rpow_of_nonpos ha0 (by linarith [h4.1]) (neg_nonpos.2 (by positivity)))
  have h3 := hbd T₀ T₁ ⊤ A 0 u Du 0 hu hA z R hR0 (by linarith) (by linarith) (subset_univ _)
    (by simp) 0
  filter_upwards [h3, ae_restrict_mem (measurableSet_cylinder _ _)] with y h5 hy
  refine h5.trans ?_
  have h6 : y.1 ≤ z.1 := hy.1.2
  have h7 : 0 < y.1 - T₀ := by
    have := hy.1.1
    rw [div_pow, hR2] at this
    linarith
  rw [zero_add]
  rw [hRd] at h2
  refine (mul_le_mul_of_nonneg_left (h2.trans (sqrt_mul_sqrt_rpow_le hC₁ hβ hM ha0 (by positivity)
    h7 (by linarith))) hC₂.le).trans_eq ?_
  ring

/-- **The bound from `L¹` to `L^∞`**: a weak solution of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ`
satisfies `|u(t, x)| ≤ C (t − s)^{−d/2} ∫ |u(s)|` for almost all `(t, x)` with `t > s`, for almost
every time `s` with `u(s)` integrable. The constant depends only on the dimension and the
ellipticity constants. -/
theorem exists_ae_abs_le_integral_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), (Integrable fun x ↦ u (s, x)) →
        ∀ᵐ z ∂volume.restrict (Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
          |u z| ≤ C * (∫ x, |u (s, x)|) * (z.1 - s) ^ (-((d : ℝ) / 2)) := by
  obtain ⟨C, hC, h⟩ := exists_ae_le_rpow_of_isWeakSubsolution d hlam Lam
  refine ⟨C, hC, fun T₀ T₁ A u Du hu hA ↦ ?_⟩
  have hu' : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) := by
    simpa using hu.neg.isWeakSubsolution
  -- the bound from above for a subsolution whose positive part is at most `|u|`
  have key (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (hv : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 v Dv) (hvu : ∀ z, v z ≤ |u z|) :
      ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), (Integrable fun x ↦ u (s, x)) →
        ∀ᵐ z ∂volume.restrict (Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
          v z ≤ C * (∫ x, |u (s, x)|) * (z.1 - s) ^ (-((d : ℝ) / 2)) := by
    obtain ⟨S, hS, hle⟩ := hv.exists_forall_lintegral_le hA
    filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with s hs hsT hsi
    have hsub := timeCylinder_mono hsT.1.le (le_refl T₁)
      (le_refl (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
    refine h s T₁ A v Dv _ (hv.mono hsT.1.le le_rfl le_rfl) (hA.mono hsub)
      (integral_nonneg fun x ↦ abs_nonneg _) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsT.1.le) hS,
      ae_restrict_mem measurableSet_Ioo] with t ht hst
    refine (hle s hs t ht hst.1.le).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hsi.abs (.of_forall fun x ↦ abs_nonneg _)]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hvu _)
  filter_upwards [key u Du hu.isWeakSubsolution fun z ↦ le_abs_self _,
    key (-u) (-Du) hu' fun z ↦ neg_le_abs _] with s h1 h2 hsi
  filter_upwards [h1 hsi, h2 hsi] with z h3 h4
  exact abs_le'.2 ⟨h3, h4⟩

end EllipticRegularity.Parabolic
