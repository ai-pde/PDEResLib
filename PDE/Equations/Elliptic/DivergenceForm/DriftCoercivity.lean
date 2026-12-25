import PDE.Equations.Elliptic.DivergenceForm.LaxMilgramVariants

/-!
# Poincaré-free coercivity for operators with drift and a positive potential

For `Lu = −Σ∂ᵢ(aᵢⱼ∂ⱼu) + Σ bᵢ∂ᵢu + cu` with uniformly elliptic principal part (`θ`), drift bounded
in the Euclidean norm `|b(x)|² = Σᵢ bᵢ(x)² ≤ Mb²` a.e. on `U`, and potential `c ≥ c₀` a.e. on `U`,
the bilinear form is coercive on `H¹₀(U)` as soon as

  `Mb² < 4 θ c₀`

(`bilinCLM_isCoercive_of_drift_potential`), with no Poincaré inequality needed:
`|∫ (b·Du) u| ≤ ∫ Mb |Du||u| ≤ θs ∫|Du|² + c₀s ∫u²` for a suitable `s < 1` (pointwise Young), so
`B(u,u) ≥ (1−s)(θ‖Du‖² + c₀‖u‖²)`. Consequently `Lu = F` has a unique weak solution for every
`F ∈ H⁻¹(U)` (`existsUnique_weakSolutionDual_of_drift_potential`). Typical use: the operator
`−(1/9)Δu + 9u + x·Du` on a subset of the unit ball (`θ = 1/9`, `c₀ = 9`, `Mb = 1`).

Also `parabilinform_congr_on`: the form only sees the coefficient values on `U`, which allows
replacing unbounded coefficients (such as `b(x) = x`) by bounded ones agreeing with them on `U`.
-/

open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **The form only depends on the coefficients on `U`.** -/
theorem parabilinform_congr_on (P P' : ParabolicCoeffs d)
    (ha : ∀ i j, ∀ x ∈ U, P.a i j x = P'.a i j x) (hb : ∀ i, ∀ x ∈ U, P.b i x = P'.b i x)
    (hc : ∀ x ∈ U, P.c x = P'.c x) (u v : H1U0 d U hU) :
    parabilinform P u v = parabilinform P' u v := by
  unfold parabilinform
  refine integral_congr_ae ?_
  have hmem : ∀ᵐ x ∂(μU d U), x ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hmem] with x hx
  have h1 : ∀ i j, P.a i j x = P'.a i j x := fun i j => ha i j x hx
  have h2 : ∀ i, P.b i x = P'.b i x := fun i => hb i x hx
  simp only [h1, h2, hc x hx]

/-- **Pointwise Young inequality for the drift term**: if `Σᵢ bᵢ² ≤ Mb²` and `Mb² ≤ 4AC` with
`A, C ≥ 0`, then `−(A Σᵢ pᵢ² + C w²) ≤ (Σᵢ bᵢ pᵢ) w`. -/
theorem neg_le_drift_term {b p : Fin d → ℝ} {Mb A C w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : ∑ i, b i ^ 2 ≤ Mb ^ 2) (hMb : Mb ^ 2 ≤ 4 * A * C) :
    -(A * ∑ i, p i ^ 2 + C * (w * w)) ≤ (∑ i, b i * p i) * w := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b p
  set Pp := ∑ i, p i ^ 2 with hPp_def
  set Q := w * w with hQ_def
  have hPp : 0 ≤ Pp := Finset.sum_nonneg fun i _ => sq_nonneg _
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

set_option maxHeartbeats 800000 in
/-- **Coercivity with drift and positive potential** (Poincaré-free). If `P` is bounded, uniformly
elliptic (`θ`), with `Σᵢ bᵢ(x)² ≤ Mb²` and `c(x) ≥ c₀` for a.e. `x ∈ U`, and `Mb² < 4θc₀`, then
the form `B` is coercive on `H¹₀(U)`. -/
theorem bilinCLM_isCoercive_of_drift_potential (P : ParabolicCoeffs d) {M θ Mb c₀ : ℝ}
    (hM : P.IsBounded M) (hell : P.IsUniformlyParabolic U θ)
    (hb : ∀ᵐ x ∂(μU d U), ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hc : ∀ᵐ x ∂(μU d U), c₀ ≤ P.c x) (hkey : Mb ^ 2 < 4 * θ * c₀) :
    IsCoercive (bilinCLM (hU := hU) P hM) := by
  have hMa := hM.1
  have hMb := hM.2.1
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
  refine ⟨(1 - s) * min θ c₀, mul_pos (by linarith) (lt_min hθ hc₀), fun u => ?_⟩
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  -- integrability of the three groups
  have hIa : ∀ i j, Integrable
      (fun x => P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    fun i j => coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _ (hpu i) (hpu j)
  have hIA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIa i j))
  have hIb_term : ∀ i, Integrable
      (fun x => P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    fun i => coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _ (hpu i) huf
  have hIB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIb_term i)
  have hIC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ huf huf
  have hIAB : Integrable
      (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x)
        + (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x)) (μU d U) := hIA.add hIB
  have hsplit : parabilinform P u u
      = (∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U))
        + (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U))
        + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB]
  -- gradient part `T` and `L²` part `L` of the `H¹` norm
  set T := ∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2 with hT
  set L := ‖WkpU.toLp u.val‖ ^ 2 with hL
  have hsplitN : ‖u‖ ^ 2 = L + T := by
    rw [H1_norm_sq_split u,
        sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)]
    exact congrArg (‖WkpU.toLp u.val‖ ^ 2 + ·) (Finset.sum_congr rfl (fun i _ => rfl))
  have hgrad : θ * T ≤ ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U) := by
    have h := parabilinform_principal_lower P hell hMa u
    rwa [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (norm_toLp_sq (partialU i u) (hpu i)).symm)] at h
  have hIsq : ∀ i, Integrable (fun x => partialU i u x ^ 2) (μU d U) := fun i =>
    (hpu i).integrable_sq
  have hT_int : T = ∫ x, (∑ i, partialU i u x ^ 2) ∂(μU d U) := by
    rw [integral_finsetSum Finset.univ (fun i _ => hIsq i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_toLp_sq (partialU i u) (hpu i)]
    exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
  have hL_int : L = ∫ x, (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U) :=
    norm_toLp_sq _ huf
  -- drift part: `−(θs T + c₀s L) ≤ ∫ Σ bᵢ ∂ᵢu u`
  have hdrift : -(θ * s * T + c₀ * s * L)
      ≤ ∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U) := by
    have hI1 : Integrable (fun x => θ * s * ∑ i, partialU i u x ^ 2) (μU d U) :=
      (integrable_finsetSum _ fun i _ => hIsq i).const_mul _
    have hI2 : Integrable (fun x => c₀ * s * ((u : (Fin d → ℝ) → ℝ) x *
        (u : (Fin d → ℝ) → ℝ) x)) (μU d U) :=
      (huf.integrable_mul huf).const_mul _
    rw [hT_int, hL_int, ← integral_const_mul, ← integral_const_mul, ← integral_add hI1 hI2,
      ← integral_neg]
    refine integral_mono_ae (hI1.add hI2).neg hIB ?_
    filter_upwards [hb] with x hx
    have h := neg_le_drift_term (b := fun i => P.b i x) (p := fun i => partialU i u x)
      (w := (u : (Fin d → ℝ) → ℝ) x) (by positivity : (0 : ℝ) ≤ θ * s)
      (by positivity : (0 : ℝ) ≤ c₀ * s) hx hMb2
    rw [Finset.sum_mul] at h
    exact h
  -- potential part: `c₀ L ≤ ∫ c u u`
  have hpot : c₀ * L ≤ ∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x
      ∂(μU d U) := by
    rw [hL_int, ← integral_const_mul]
    refine integral_mono_ae ((huf.integrable_mul huf).const_mul c₀) hIC ?_
    filter_upwards [hc] with x hx
    have hsq : 0 ≤ (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x := mul_self_nonneg _
    calc c₀ * ((u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x)
        ≤ P.c x * ((u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x) :=
          mul_le_mul_of_nonneg_right hx hsq
      _ = P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x := by ring
  -- combine
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hL0 : 0 ≤ L := sq_nonneg _
  have hmθ : min θ c₀ * T ≤ θ * T := mul_le_mul_of_nonneg_right (min_le_left _ _) hT0
  have hmc : min θ c₀ * L ≤ c₀ * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL0
  have h1s : 0 ≤ 1 - s := by linarith
  calc (1 - s) * min θ c₀ * ‖u‖ * ‖u‖ = (1 - s) * (min θ c₀ * (L + T)) := by
        rw [mul_assoc ((1 - s) * min θ c₀), ← sq, hsplitN]; ring
    _ ≤ (1 - s) * (θ * T + c₀ * L) :=
        mul_le_mul_of_nonneg_left (by linarith) h1s
    _ = θ * T - θ * s * T + (c₀ * L - c₀ * s * L) := by ring
    _ ≤ bilinCLM (hU := hU) P hM u u := by
        rw [bilinCLM_apply, hsplit]
        linarith [hgrad, hdrift, hpot]

/-- **Existence and uniqueness with drift and positive potential** (Poincaré-free): for bounded,
uniformly elliptic `P` with `Σᵢ bᵢ² ≤ Mb²`, `c ≥ c₀` a.e. on `U` and `Mb² < 4θc₀`, the problem
`Lu = F in U`, `u = 0 on ∂U` has a unique weak solution for every `F ∈ H⁻¹(U)`. -/
theorem existsUnique_weakSolutionDual_of_drift_potential (P : ParabolicCoeffs d) {M θ Mb c₀ : ℝ}
    (hM : P.IsBounded M) (hell : P.IsUniformlyParabolic U θ)
    (hb : ∀ᵐ x ∂(μU d U), ∑ i, P.b i x ^ 2 ≤ Mb ^ 2)
    (hc : ∀ᵐ x ∂(μU d U), c₀ ≤ P.c x) (hkey : Mb ^ 2 < 4 * θ * c₀) (F : H1U0_dual d U hU) :
    ∃! u : H1U0 d U hU, IsWeakSolutionDual P F u :=
  existsUnique_weakSolutionDual_of_isCoercive P hM
    (bilinCLM_isCoercive_of_drift_potential P hM hell hb hc hkey) F

end Elliptic
