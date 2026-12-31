import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.LaxMilgramVariants

/-!
# Poincaré-free coercivity for operators with drift and a positive potential

For `Lu = −Σ∂ᵢ(aᵢⱼ∂ⱼu) + Σ bᵢ∂ᵢu + cu` on an open set `Ω ⊆ ℝᵈ` with uniformly elliptic principal
part (`θ`), drift bounded in the Euclidean norm `|b(x)|² = Σᵢ bᵢ(x)² ≤ Mb²` a.e. on `Ω`, and
potential `c ≥ c₀` a.e. on `Ω`, the bilinear form is coercive on `H¹₀(Ω)` as soon as

  `Mb² < 4 θ c₀`

(`bilinCLM_isCoercive_of_drift_potential`), with no Poincaré inequality needed:
`|∫ (b·Du) u| ≤ ∫ Mb |Du||u| ≤ θs ∫|Du|² + c₀s ∫u²` for a suitable `s < 1` (pointwise Young), so
`B(u,u) ≥ (1−s)(θ‖Du‖² + c₀‖u‖²)`. Consequently `Lu = F` has a unique weak solution for every
`F ∈ H⁻¹(Ω)` (`existsUnique_weakSolutionDual_of_drift_potential`). Typical use: the operator
`−(1/9)Δu + 9u + x·Du` on a subset of the unit ball (`θ = 1/9`, `c₀ = 9`, `Mb = 1`).

Also `parabilinform_congr_on`: the form only sees the coefficient values on `Ω`, which allows
replacing unbounded coefficients (such as `b(x) = x`) by bounded ones agreeing with them on `Ω`.
-/

open MeasureTheory Filter TopologicalSpace ParabolicCoeffs PDEResLib
open scoped InnerProductSpace

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **The form only depends on the coefficients on `Ω`.** -/
theorem parabilinform_congr_on (P P' : ParabolicCoeffs d)
    (ha : ∀ i j, ∀ x ∈ Ω, P.a i j x = P'.a i j x) (hb : ∀ i, ∀ x ∈ Ω, P.b i x = P'.b i x)
    (hc : ∀ x ∈ Ω, P.c x = P'.c x) (u v : H1Zero volume Ω ℝ) :
    parabilinform P u v = parabilinform P' u v := by
  unfold parabilinform
  refine integral_congr_ae ?_
  have hmem : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), x ∈ Ω :=
    ae_restrict_mem Ω.isOpen.measurableSet
  filter_upwards [hmem] with x hx
  have h1 : ∀ i j, P.a i j x = P'.a i j x := fun i j ↦ ha i j x hx
  have h2 : ∀ i, P.b i x = P'.b i x := fun i ↦ hb i x hx
  simp only [h1, h2, hc x hx]

/-- **Pointwise Young inequality for the drift term**: if `Σᵢ bᵢ² ≤ Mb²` and `Mb² ≤ 4AC` with
`A, C ≥ 0`, then `−(A Σᵢ pᵢ² + C w²) ≤ (Σᵢ bᵢ pᵢ) w`. -/
theorem neg_le_drift_term {b p : Fin d → ℝ} {Mb A C w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : ∑ i, b i ^ 2 ≤ Mb ^ 2) (hMb : Mb ^ 2 ≤ 4 * A * C) :
    -(A * ∑ i, p i ^ 2 + C * (w * w)) ≤ (∑ i, b i * p i) * w := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b p
  set Pp := ∑ i, p i ^ 2 with hPp_def
  set Q := w * w with hQ_def
  have hPp : 0 ≤ Pp := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQ : 0 ≤ Q := mul_self_nonneg w
  have h1 : ((∑ i, b i * p i) * w) ^ 2 ≤ 4 * A * C * Pp * Q := by
    have hstep : (∑ i, b i * p i) ^ 2 ≤ Mb ^ 2 * Pp :=
      hCS.trans (mul_le_mul_of_nonneg_right hb hPp)
    have hstep2 : Mb ^ 2 * Pp ≤ 4 * A * C * Pp := mul_le_mul_of_nonneg_right hMb hPp
    calc ((∑ i, b i * p i) * w) ^ 2 = (∑ i, b i * p i) ^ 2 * Q := by ring
      _ ≤ (4 * A * C * Pp) * Q := mul_le_mul_of_nonneg_right (hstep.trans hstep2) hQ
      _ = 4 * A * C * Pp * Q := by ring
  have h2 : 4 * A * C * Pp * Q ≤ (A * Pp + C * Q) ^ 2 := by
    nlinarith [sq_nonneg (A * Pp - C * Q)]
  have h3 : |(∑ i, b i * p i) * w| ≤ |A * Pp + C * Q| := sq_le_sq.mp (h1.trans h2)
  have hAC : 0 ≤ A * Pp + C * Q := by positivity
  rw [abs_of_nonneg hAC] at h3
  exact neg_le_of_abs_le h3

/-- The drift term against Young's inequality, integrated: if `Σᵢ bᵢ² ≤ Mb²` a.e. on `Ω` and
`Mb² ≤ 4AC` with `A, C ≥ 0`, then `−(A Σᵢ ‖∂ᵢu‖² + C ‖u‖²) ≤ ∫_Ω Σᵢ bᵢ ∂ᵢu u`. -/
theorem neg_le_integral_drift (P : ParabolicCoeffs d) {M Mb A C : ℝ} (hM : P.IsBounded M)
    (hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hAC : Mb ^ 2 ≤ 4 * A * C) (u : H1Zero volume Ω ℝ) :
    -(A * ∑ i, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 + C * ‖u.val.toLp‖ ^ 2)
      ≤ ∫ x in Ω, (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x) := by
  have hMb := hM.2.1
  have huf : MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω) :=
    Lp.memLp u.val.toLp
  have hIB : Integrable (fun x ↦ ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x)
      (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦
      coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i) _ _ (Lp.memLp _) huf)
  have hIsq : ∀ i, Integrable (fun x ↦ u.val.partialDerivLp i le_rfl x ^ 2) (volume.restrict Ω) :=
    fun i ↦ (Lp.memLp _).integrable_sq
  have hT_int : ∑ i, ‖u.val.partialDerivLp i le_rfl‖ ^ 2
      = ∫ x in Ω, (∑ i, u.val.partialDerivLp i le_rfl x ^ 2) := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hIsq i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sq_eq_integral_mul_self]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (sq _).symm)
  have hI1 : Integrable (fun x ↦ A * ∑ i, u.val.partialDerivLp i le_rfl x ^ 2)
      (volume.restrict Ω) :=
    (integrable_finsetSum _ fun i _ ↦ hIsq i).const_mul _
  have hI2 : Integrable (fun x ↦ C * (u.val x * u.val x)) (volume.restrict Ω) :=
    (huf.integrable_mul huf).const_mul _
  rw [hT_int, norm_sq_eq_integral_mul_self, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hI1 hI2, ← integral_neg]
  refine integral_mono_ae (hI1.add hI2).neg hIB ?_
  filter_upwards [hb] with x hx
  have h := neg_le_drift_term (b := fun i ↦ P.b i x)
    (p := fun i ↦ u.val.partialDerivLp i le_rfl x) (w := u.val x) hA hC hx hAC
  rw [Finset.sum_mul] at h
  exact h

/-- **Coercivity with drift and positive potential** (Poincaré-free). If `P` is bounded, uniformly
elliptic (`θ`), with `Σᵢ bᵢ(x)² ≤ Mb²` and `c(x) ≥ c₀` for a.e. `x ∈ Ω`, and `Mb² < 4θc₀`, then
the form `B` is coercive on `H¹₀(Ω)`. -/
theorem bilinCLM_isCoercive_of_drift_potential (P : ParabolicCoeffs d) {M θ Mb c₀ : ℝ}
    (hM : P.IsBounded M) (hell : P.IsUniformlyParabolic Ω θ)
    (hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hc : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), c₀ ≤ P.c x)
    (hkey : Mb ^ 2 < 4 * θ * c₀) :
    IsCoercive (bilinCLM (Ω := Ω) P hM) := by
  have hMa := hM.1
  have hMc := hM.2.2
  have hθ : 0 < θ := hell.1
  have hc₀ : 0 < c₀ := by
    by_contra h
    push Not at h
    have : 4 * θ * c₀ ≤ 0 := by nlinarith
    nlinarith [sq_nonneg Mb]
  -- the weight `s ∈ (0,1)` with `Mb² ≤ 4 (θs)(c₀s)`
  set r := Mb ^ 2 / (4 * θ * c₀) with hr
  have h4 : (0 : ℝ) < 4 * θ * c₀ := by positivity
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg _) h4.le
  have hr1 : r < 1 := (div_lt_one h4).mpr hkey
  set s := (r + 1) / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by linarith
  have hsr : r ≤ s ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hMb2 : Mb ^ 2 ≤ 4 * (θ * s) * (c₀ * s) := by
    have hMb_eq : Mb ^ 2 = r * (4 * θ * c₀) := by
      rw [hr]; field_simp
    rw [hMb_eq]
    have := mul_le_mul_of_nonneg_right hsr h4.le
    nlinarith
  refine ⟨(1 - s) * min θ c₀, mul_pos (by linarith) (lt_min hθ hc₀), fun u ↦ ?_⟩
  have huf : MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω) :=
    Lp.memLp u.val.toLp
  have hIC : Integrable (fun x ↦ P.c x * u.val x * u.val x) (volume.restrict Ω) :=
    coeff_integrable P.c P.cMeasurable.aestronglyMeasurable hMc _ _ huf huf
  -- gradient part `T` and `L²` part `L` of the `H¹` norm
  set T := ∑ i : Fin d, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 with hT
  set L := ‖u.val.toLp‖ ^ 2 with hL
  have hsplitN : ‖u‖ ^ 2 = L + T := WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  have hgrad := parabilinform_principal_lower_norm P hell hMa u
  -- drift part: `−(θs T + c₀s L) ≤ ∫ Σ bᵢ ∂ᵢu u`
  have hdrift := neg_le_integral_drift P hM hb (by positivity : (0 : ℝ) ≤ θ * s)
    (by positivity : (0 : ℝ) ≤ c₀ * s) hMb2 u
  -- potential part: `c₀ L ≤ ∫ c u u`
  have hpot : c₀ * L ≤ ∫ x in Ω, P.c x * u.val x * u.val x := by
    rw [hL, norm_sq_eq_integral_mul_self, ← integral_const_mul]
    refine integral_mono_ae ((huf.integrable_mul huf).const_mul c₀) hIC ?_
    filter_upwards [hc] with x hx
    have hsq : 0 ≤ u.val x * u.val x := mul_self_nonneg _
    calc c₀ * (u.val x * u.val x) ≤ P.c x * (u.val x * u.val x) := mul_le_mul_of_nonneg_right hx hsq
      _ = P.c x * u.val x * u.val x := by ring
  -- combine
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hL0 : 0 ≤ L := sq_nonneg _
  have hmθ : min θ c₀ * T ≤ θ * T := mul_le_mul_of_nonneg_right (min_le_left _ _) hT0
  have hmc : min θ c₀ * L ≤ c₀ * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL0
  have h1s : 0 ≤ 1 - s := by linarith
  calc (1 - s) * min θ c₀ * ‖u‖ * ‖u‖ = (1 - s) * (min θ c₀ * (L + T)) := by
        rw [mul_assoc ((1 - s) * min θ c₀), ← sq, hsplitN]; ring
    _ ≤ (1 - s) * (θ * T + c₀ * L) :=
        mul_le_mul_of_nonneg_left (by linarith) h1s
    _ = θ * T - θ * s * T + (c₀ * L - c₀ * s * L) := by ring
    _ ≤ bilinCLM (Ω := Ω) P hM u u := by
        rw [bilinCLM_apply, parabilinform_eq_add P hM]
        linarith [hgrad, hdrift, hpot]

/-- **Existence and uniqueness with drift and positive potential** (Poincaré-free): for bounded,
uniformly elliptic `P` with `Σᵢ bᵢ² ≤ Mb²`, `c ≥ c₀` a.e. on `Ω` and `Mb² < 4θc₀`, the problem
`Lu = F in Ω`, `u = 0 on ∂Ω` has a unique weak solution for every `F ∈ H⁻¹(Ω)`. -/
theorem existsUnique_weakSolutionDual_of_drift_potential (P : ParabolicCoeffs d) {M θ Mb c₀ : ℝ}
    (hM : P.IsBounded M) (hell : P.IsUniformlyParabolic Ω θ)
    (hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hc : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), c₀ ≤ P.c x)
    (hkey : Mb ^ 2 < 4 * θ * c₀) (F : H1Neg volume Ω ℝ) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolutionDual P F u :=
  existsUnique_weakSolutionDual_of_isCoercive P hM
    (bilinCLM_isCoercive_of_drift_potential P hM hell hb hc hkey) F

end Elliptic
