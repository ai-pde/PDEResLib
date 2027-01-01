import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.ParabolicOperator

/-!
# Properties of the parabolic bilinear form

The lead-in facts about `parabilinform` on `H¹₀(Ω) = H1Zero volume Ω ℝ` for uniformly parabolic,
bounded coefficients:

* coefficient integrability (`coeff_integral_bound`, `coeff_integrable`, for any measure);
* **boundedness** `|B[u,v]| ≤ C·‖u‖_{H¹}·‖v‖_{H¹}` (`parabilinform_bound`);
* the principal-part lower bound and the **Gårding inequality**
  (`parabilinform_principal_lower`, `half_mul_sq_sub_mul_sq_le_parabilinform`);
* **bilinearity**: additivity and homogeneity in each slot, together with the finite-sum
  versions (`parabilinform_add_left` … `parabilinform_sum_right`).

The `H¹` norm splits as `‖u‖² = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²_{L²}`
(`WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum`), and `‖∂ᵢu‖_{L²} ≤ ‖u‖_{H¹}`
(`WkpSpace.norm_partialDerivLp_le`).
-/

open MeasureTheory Filter TopologicalSpace PDEResLib

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
variable (P : ParabolicCoeffs d)

/-- `a b ≤ ε a² + b²/(4ε)` for `ε > 0`. This is Young's inequality with `ε` (Cauchy's inequality
with `ε`). -/
lemma mul_le_mul_sq_add_sq_div_four_mul {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  have h4ε : (0:ℝ) < 4 * ε := by linarith
  rw [← sub_nonneg]
  have hid : ε * a ^ 2 + b ^ 2 / (4 * ε) - a * b = (2 * ε * a - b) ^ 2 / (4 * ε) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg (sq_nonneg _) h4ε.le

section Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `‖φ‖²_{L²} = ∫ φ φ` for a real function `φ ∈ L²(μ)`. -/
lemma norm_toLp_sq (φ : α → ℝ) (hφ : MemLp φ 2 μ) :
    ‖hφ.toLp φ‖ ^ 2 = ∫ x, φ x * φ x ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [Real.inner_apply, hx]

/-- `‖g‖²_{L²} = ∫ g g` for `g ∈ L²(μ)`. -/
lemma norm_sq_eq_integral_mul_self (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, g x * g x ∂μ := by
  have h := norm_toLp_sq (g : α → ℝ) (Lp.memLp g)
  rwa [Lp.toLp_coeFn] at h

/-- `L²` Cauchy–Schwarz: `|∫ f g| ≤ ‖f‖_{L²} ‖g‖_{L²}`. -/
lemma integral_mul_le_L2 (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have heq : ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [Real.inner_apply, hfx, hgx]
  rw [heq]
  exact abs_real_inner_le_norm _ _

/-- a,b,c parabolic coefficients bound in bilinear form -/
lemma coeff_integral_bound
    (a : α → ℝ) (ha : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, a x * f x * g x ∂μ| ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  have hb (x) : ‖a x * f x‖ ≤ M * ‖f x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have haf : MemLp (fun x ↦ a x * f x) 2 μ := hf.of_le_mul (ha.mul hf.aestronglyMeasurable)
    (ae_of_all _ hb)
  refine (integral_mul_le_L2 _ _ haf hg).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (Lp.norm_le_mul_norm_of_ae_le_mul ?_) (norm_nonneg _)
  filter_upwards [haf.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  exact hb x

/-- The bound `coeff_integral_bound` for elements `f, g` of `L²(μ)`. -/
lemma coeff_integral_bound_Lp
    (a : α → ℝ) (ha : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ x, |a x| ≤ M) (f g : Lp ℝ 2 μ) :
    |∫ x, a x * f x * g x ∂μ| ≤ M * (‖f‖ * ‖g‖) := by
  have h := coeff_integral_bound a ha hM f g (Lp.memLp f) (Lp.memLp g)
  rwa [Lp.toLp_coeFn, Lp.toLp_coeFn] at h

/-- Integrability of a single bilinear-form term `a·f·g` (bounded, almost everywhere strongly
measurable `a`, `f g ∈ L²`). -/
lemma coeff_integrable
    (a : α → ℝ) (ha : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ a x * f x * g x) μ := by
  have h := Integrable.bdd_mul (hf.integrable_mul hg) ha
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (a x)).le.trans (hM x))
  simpa [mul_assoc] using h

end Measure

variable {P} in
/-- The principal part `Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv` is integrable. -/
private lemma integrable_principal {M : ℝ} (hMa : ∀ i j, ∀ x, |P.a i j x| ≤ M)
    (u v : H1Zero volume Ω ℝ) :
    Integrable (fun x ↦ ∑ i, ∑ j,
      P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      (volume.restrict Ω) :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    coeff_integrable (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j) _ _ (Lp.memLp _)
      (Lp.memLp _)

variable {P} in
/-- The drift part `Σᵢ bᵢ ∂ᵢu v` and the potential part `c u v` are integrable. -/
private lemma integrable_drift_and_potential {M : ℝ} (hP : P.IsBounded M)
    (u v : H1Zero volume Ω ℝ) :
    Integrable (fun x ↦ ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x)
      (volume.restrict Ω) ∧
    Integrable (fun x ↦ P.c x * u.val x * v.val x) (volume.restrict Ω) :=
  ⟨integrable_finsetSum _ fun i _ ↦ coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable
    (hP.2.1 i) _ _ (Lp.memLp _) (Lp.memLp v.val.toLp), coeff_integrable P.c
    P.cMeasurable.aestronglyMeasurable hP.2.2 _ _ (Lp.memLp u.val.toLp) (Lp.memLp v.val.toLp)⟩

/-- The full bilinear-form integrand is integrable -/
lemma parabilinform_integrand_integrable {M : ℝ} (hP_bdd : P.IsBounded M)
    (u v : H1Zero volume Ω ℝ) :
    Integrable (fun x ↦
      (∑ i, ∑ j, P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      + (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x)
      + P.c x * u.val x * v.val x) (volume.restrict Ω) :=
 
  ((integrable_principal hP_bdd.1 u v).add (integrable_drift_and_potential hP_bdd u v).1).add
    (integrable_drift_and_potential hP_bdd u v).2

/-- The form split into its principal, drift and potential parts:
`B[u,v] = ∫ Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + ∫ Σᵢ bᵢ ∂ᵢu v + ∫ c u v`. -/
lemma parabilinform_eq_add {M : ℝ} (hP_bdd : P.IsBounded M) (u v : H1Zero volume Ω ℝ) :
    parabilinform P u v
      = (∫ x in Ω, ∑ i, ∑ j,
          P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
        + (∫ x in Ω, ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x)
        + ∫ x in Ω, P.c x * u.val x * v.val x := by
  have hA := integrable_principal hP_bdd.1 u v
  obtain ⟨hB, hC⟩ := integrable_drift_and_potential hP_bdd u v
  rw [parabilinform, integral_add (hA.fun_add hB) hC, integral_add hA hB]

/-- **(B1) Bilinear-form boundedness** `b(u,v) < M(d^2+d+1)*uv norms . -/
lemma parabilinform_bound (M : ℝ) (hM : P.IsBounded M) (u v : H1Zero volume Ω ℝ) :
    |parabilinform P u v| ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM.2.2 0)
  have hu := HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) u
  have hv := HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) v
  have hDu (i : Fin d) := u.val.norm_partialDerivLp_le i le_rfl
  have hDv (i : Fin d) := v.val.norm_partialDerivLp_le i le_rfl
  -- every coefficient term is at most `M ‖u‖ ‖v‖`
  have key {a : EuclideanSpace ℝ (Fin d) → ℝ} (ha : Measurable a) (hMa : ∀ x, |a x| ≤ M)
      (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (hf : ‖f‖ ≤ ‖u‖)
      (hg : ‖g‖ ≤ ‖v‖) : ‖∫ x in Ω, a x * f x * g x‖ ≤ M * (‖u‖ * ‖v‖) :=
    (coeff_integral_bound_Lp a ha.aestronglyMeasurable hMa f g).trans (by gcongr)
  rw [parabilinform_eq_add P hM, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      coeff_integrable _ (P.aMeasurable i j).aestronglyMeasurable (hM.1 i j) _ _ (Lp.memLp _)
        (Lp.memLp _),
    integral_finsetSum _ fun i _ ↦ coeff_integrable _ (P.bMeasurable i).aestronglyMeasurable
      (hM.2.1 i) _ _ (Lp.memLp _) (Lp.memLp v.val.toLp)]
  simp_rw [integral_finsetSum _ fun j _ ↦ coeff_integrable _
    (P.aMeasurable _ j).aestronglyMeasurable (hM.1 _ j) _ _ (Lp.memLp _) (Lp.memLp _)]
  refine (norm_add₃_le.trans (add_le_add_three
    (norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦
      key (P.aMeasurable i j) (hM.1 i j) _ _ (hDu i) (hDv j))
    (norm_sum_le_of_le _ fun i _ ↦ key (P.bMeasurable i) (hM.2.1 i) _ v.val.toLp (hDu i) hv)
    (key P.cMeasurable hM.2.2 u.val.toLp v.val.toLp hu hv))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- parabolic condition applied to ej,ei = diu,dju -/
lemma parabilinform_principal_lower {θ M : ℝ}
    (hP_para : P.IsUniformlyParabolic Ω θ) (hMa : ∀ i j, ∀ x, |P.a i j x| ≤ M)
    (u : H1Zero volume Ω ℝ) :
    θ * (∑ i : Fin d, ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x)
      ≤ ∫ x in Ω, (∑ i, ∑ j,
          P.a i j x * u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp j le_rfl x) := by
  have hIsq (i : Fin d) : Integrable (fun x ↦ u.val.partialDerivLp i le_rfl x *
      u.val.partialDerivLp i le_rfl x) (volume.restrict Ω) :=
    (Lp.memLp (u.val.partialDerivLp i le_rfl)).integrable_mul
      (Lp.memLp (u.val.partialDerivLp i le_rfl))
  rw [← integral_finsetSum _ fun i _ ↦ hIsq i, ← integral_const_mul]
  refine integral_mono_ae ((integrable_finsetSum _ fun i _ ↦ hIsq i).const_mul θ)
    (integrable_principal hMa u u) ?_
  filter_upwards [hP_para.2] with x hx
  simpa only [pow_two] using hx fun i ↦ u.val.partialDerivLp i le_rfl x

/-- The principal lower bound in `L²` norms: `θ Σᵢ ‖∂ᵢu‖² ≤ ∫ Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼu`. -/
lemma parabilinform_principal_lower_norm {θ M : ℝ}
    (hP_para : P.IsUniformlyParabolic Ω θ) (hMa : ∀ i j, ∀ x, |P.a i j x| ≤ M)
    (u : H1Zero volume Ω ℝ) :
    θ * ∑ i, ‖u.val.partialDerivLp i le_rfl‖ ^ 2
      ≤ ∫ x in Ω, (∑ i, ∑ j,
          P.a i j x * u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp j le_rfl x) := by
  have h := parabilinform_principal_lower P hP_para hMa u
  simp_rw [← norm_sq_eq_integral_mul_self] at h
  exact h

/-- Gårding coercivity: `(θ/2)‖u‖²_{H¹} − C ‖u‖²_{L²} ≤ B[u, u]`. This is Gårding's inequality. -/
lemma half_mul_sq_sub_mul_sq_le_parabilinform {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : P.IsUniformlyParabolic Ω θ) (hP_bdd : P.IsBounded M) (u : H1Zero volume Ω ℝ) :
    (θ / 2) * ‖u‖ ^ 2 - (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) * ‖u.val.toLp‖ ^ 2
      ≤ parabilinform P u u := by
  have _ := hMpos
  have hA := parabilinform_principal_lower_norm P hP_para hP_bdd.1 u
  have hN : ‖u‖ ^ 2 = ‖u.val.toLp‖ ^ 2 + ∑ i : Fin d, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 :=
    WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  -- drift part: `|∫ bᵢ ∂ᵢu u| ≤ M ‖∂ᵢu‖ ‖u‖ ≤ (θ/2) ‖∂ᵢu‖² + (M²/2θ) ‖u‖²`
  have hB (i : Fin d) : ‖∫ x in Ω, P.b i x * u.val.partialDerivLp i le_rfl x * u.val x‖ ≤
      θ / 2 * ‖u.val.partialDerivLp i le_rfl‖ ^ 2 + M ^ 2 / (2 * θ) * ‖u.val.toLp‖ ^ 2 := by
    refine (coeff_integral_bound_Lp _ (P.bMeasurable i).aestronglyMeasurable (hP_bdd.2.1 i) _
      u.val.toLp).trans ?_
    convert mul_le_mul_sq_add_sq_div_four_mul (a := ‖u.val.partialDerivLp i le_rfl‖)
      (b := M * ‖u.val.toLp‖) (half_pos hθ) using 1
    · ring
    · field_simp
      ring
  have hB' := (abs_le.1 (norm_sum_le_of_le Finset.univ fun i _ ↦ hB i)).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hB'
  have hC := (abs_le.1 (coeff_integral_bound_Lp P.c P.cMeasurable.aestronglyMeasurable hP_bdd.2.2
    u.val.toLp u.val.toLp)).1
  rw [parabilinform_eq_add P hP_bdd, hN, integral_finsetSum _ fun i _ ↦ coeff_integrable _
    (P.bMeasurable i).aestronglyMeasurable (hP_bdd.2.1 i) _ _ (Lp.memLp _) (Lp.memLp u.val.toLp)]
  have hd : (d : ℝ) * (M ^ 2 / (2 * θ) * ‖u.val.toLp‖ ^ 2) =
      M ^ 2 * d / (2 * θ) * ‖u.val.toLp‖ ^ 2 := by ring
  change _ ≤ _ + _ + ∫ x in Ω, P.c x * u.val.toLp x * u.val.toLp x
  linarith

/-- `∂ᵢ(u₁ + u₂) = ∂ᵢu₁ + ∂ᵢu₂` and `u₁ + u₂` a.e., for `u₁, u₂ ∈ H¹₀(Ω)`. -/
private lemma ae_add (u₁ u₂ : H1Zero volume Ω ℝ) :
    (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), ∀ i,
      (u₁ + u₂).val.partialDerivLp i le_rfl x
        = u₁.val.partialDerivLp i le_rfl x + u₂.val.partialDerivLp i le_rfl x) ∧
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (u₁ + u₂).val x = u₁.val x + u₂.val x := by
  refine ⟨ae_all_iff.2 fun i ↦ ?_, Lp.coeFn_add u₁.val.toLp u₂.val.toLp⟩
  have h : (u₁ + u₂).val.partialDerivLp i le_rfl
      = u₁.val.partialDerivLp i le_rfl + u₂.val.partialDerivLp i le_rfl :=
    WkpSpace.partialDerivLp_add i le_rfl u₁.val u₂.val
  rw [h]
  exact Lp.coeFn_add _ _

/-- `∂ᵢ(k • u) = k ∂ᵢu` and `k • u` a.e., for `u ∈ H¹₀(Ω)`. -/
private lemma ae_smul (k : ℝ) (u : H1Zero volume Ω ℝ) :
    (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), ∀ i,
      (k • u).val.partialDerivLp i le_rfl x = k * u.val.partialDerivLp i le_rfl x) ∧
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), (k • u).val x = k * u.val x := by
  refine ⟨ae_all_iff.2 fun i ↦ ?_, Lp.coeFn_smul k u.val.toLp⟩
  have h : (k • u).val.partialDerivLp i le_rfl = k • u.val.partialDerivLp i le_rfl :=
    WkpSpace.partialDerivLp_smul i le_rfl k u.val
  rw [h]
  exact Lp.coeFn_smul _ _

/-- Bilinear form is bilinear -/
lemma parabilinform_add_left {M : ℝ} (hP_bdd : P.IsBounded M) (u₁ u₂ v : H1Zero volume Ω ℝ) :
    parabilinform P (u₁ + u₂) v = parabilinform P u₁ v + parabilinform P u₂ v := by
  unfold parabilinform
  rw [← integral_add (parabilinform_integrand_integrable (P := P) hP_bdd u₁ v)
    (parabilinform_integrand_integrable (P := P) hP_bdd u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [(ae_add u₁ u₂).1, (ae_add u₁ u₂).2] with x hx hxu
  simp only [hx, hxu, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- `parabilinform P (k • u) v` equals `k * parabilinform P u v`. -/
lemma parabilinform_smul_left (k : ℝ) (u v : H1Zero volume Ω ℝ) :
    parabilinform P (k • u) v = k * parabilinform P u v := by
  unfold parabilinform
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(ae_smul k u).1, (ae_smul k u).2] with x hx hxu
  simp only [hx, hxu]
  simp_rw [show ∀ a b c : ℝ, a * (k * b) * c = k * (a * b * c) from fun a b c ↦ by ring]
  simp only [← Finset.mul_sum]
  ring

/-- If `M` is bounded, then `parabilinform` preserves addition in the second argument. -/
lemma parabilinform_add_right {M : ℝ} (hP_bdd : P.IsBounded M) (u v₁ v₂ : H1Zero volume Ω ℝ) :
    parabilinform P u (v₁ + v₂) = parabilinform P u v₁ + parabilinform P u v₂ := by
  unfold parabilinform
  rw [← integral_add (parabilinform_integrand_integrable (P := P) hP_bdd u v₁)
    (parabilinform_integrand_integrable (P := P) hP_bdd u v₂)]
  refine integral_congr_ae ?_
  filter_upwards [(ae_add v₁ v₂).1, (ae_add v₁ v₂).2] with x hx hxv
  simp only [hx, hxv, mul_add, Finset.sum_add_distrib]
  ring

/-- `parabilinform P u (k • v)` equals `k * parabilinform P u v`. -/
lemma parabilinform_smul_right (k : ℝ) (u v : H1Zero volume Ω ℝ) :
    parabilinform P u (k • v) = k * parabilinform P u v := by
  unfold parabilinform
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(ae_smul k v).1, (ae_smul k v).2] with x hx hxv
  simp only [hx, hxv]
  simp_rw [show ∀ a b c : ℝ, a * b * (k * c) = k * (a * b * c) from fun a b c ↦ by ring]
  simp only [← Finset.mul_sum]
  ring

/-- `parabilinform P 0 v` vanishes. -/
lemma parabilinform_zero_left (v : H1Zero volume Ω ℝ) : parabilinform P 0 v = 0 := by
  rw [show (0 : H1Zero volume Ω ℝ) = (0 : ℝ) • v from (zero_smul ℝ v).symm,
      parabilinform_smul_left, zero_mul]

/-- `parabilinform P u 0` vanishes. -/
lemma parabilinform_zero_right (u : H1Zero volume Ω ℝ) : parabilinform P u 0 = 0 := by
  rw [show (0 : H1Zero volume Ω ℝ) = (0 : ℝ) • u from (zero_smul ℝ u).symm,
      parabilinform_smul_right, zero_mul]

/-- Left slot expands over a finite linear combination. -/
lemma parabilinform_sum_left {M : ℝ} (hP_bdd : P.IsBounded M) {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (w : ι → H1Zero volume Ω ℝ) (v : H1Zero volume Ω ℝ) :
    parabilinform P (∑ j ∈ s, a j • w j) v = ∑ j ∈ s, a j * parabilinform P (w j) v := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, parabilinform_zero_left]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, parabilinform_add_left (P := P) hP_bdd,
        parabilinform_smul_left, ih]

/-- Right slot expands over a finite linear combination. -/
lemma parabilinform_sum_right {M : ℝ} (hP_bdd : P.IsBounded M) {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (w : ι → H1Zero volume Ω ℝ) (u : H1Zero volume Ω ℝ) :
    parabilinform P u (∑ j ∈ s, a j • w j) = ∑ j ∈ s, a j * parabilinform P u (w j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, parabilinform_zero_right]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, parabilinform_add_right (P := P) hP_bdd,
        parabilinform_smul_right, ih]
