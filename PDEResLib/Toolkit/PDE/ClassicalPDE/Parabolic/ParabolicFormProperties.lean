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
lemma coeff_integral_bound [Nonempty α]
    (a : α → ℝ) (ha : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, a x * f x * g x ∂μ| ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have hafg : Integrable (fun x ↦ a x * f x * g x) μ := by
    have h := Integrable.bdd_mul hfg ha
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (a x)).le.trans (hM x))
    simpa [mul_assoc] using h
  have habs : Integrable (fun x ↦ |f x| * |g x|) μ := by
    simpa [abs_mul] using hfg.abs
  have step1 : |∫ x, a x * f x * g x ∂μ| ≤ ∫ x, M * (|f x| * |g x|) ∂μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono hafg.abs (habs.const_mul M) ?_)
    intro x
    change |a x * f x * g x| ≤ M * (|f x| * |g x|)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [integral_const_mul] at step1
  have hf' : MemLp (fun x ↦ |f x|) 2 μ := by simpa [Real.norm_eq_abs] using hf.norm
  have hg' : MemLp (fun x ↦ |g x|) 2 μ := by simpa [Real.norm_eq_abs] using hg.norm
  have hcs : ∫ x, |f x| * |g x| ∂μ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
    have hpos : 0 ≤ ∫ x, |f x| * |g x| ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcs0 := integral_mul_le_L2 (fun x ↦ |f x|) (fun x ↦ |g x|) hf' hg'
    rw [abs_of_nonneg hpos] at hcs0
    have e1 : ‖hf'.toLp (fun x ↦ |f x|)‖ = ‖hf.toLp f‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hf'.toLp _)), ← Real.sqrt_sq (norm_nonneg (hf.toLp f)),
          norm_toLp_sq, norm_toLp_sq]
      simp only [abs_mul_abs_self]
    have e2 : ‖hg'.toLp (fun x ↦ |g x|)‖ = ‖hg.toLp g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hg'.toLp _)), ← Real.sqrt_sq (norm_nonneg (hg.toLp g)),
          norm_toLp_sq, norm_toLp_sq]
      simp only [abs_mul_abs_self]
    rwa [e1, e2] at hcs0
  calc |∫ x, a x * f x * g x ∂μ|
      ≤ M * ∫ x, |f x| * |g x| ∂μ := step1
    _ ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
        have hMnn : 0 ≤ M := (abs_nonneg (a (Classical.arbitrary _))).trans (hM _)
        gcongr

/-- The bound `coeff_integral_bound` for elements `f, g` of `L²(μ)`. -/
lemma coeff_integral_bound_Lp [Nonempty α]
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

/-- **(B1) Bilinear-form boundedness** `b(u,v) < M(d^2+d+1)*uv norms . -/
lemma parabilinform_bound (M : ℝ) (hM : P.IsBounded M) (u v : H1Zero volume Ω ℝ) :
    |parabilinform P u v| ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  obtain ⟨hMa, hMb, hMc⟩ := hM
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hMc 0)
  set Du := fun i : Fin d ↦ u.val.partialDerivLp i le_rfl
  set Dv := fun i : Fin d ↦ v.val.partialDerivLp i le_rfl
  -- per-term bounds, all ≤ M‖u‖‖v‖
  have key_a : ∀ i j, |∫ x in Ω, P.a i j x * Du i x * Dv j x| ≤ M * ‖u‖ * ‖v‖ := by
    intro i j
    refine (coeff_integral_bound_Lp (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j)
      (Du i) (Dv j)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (u.val.norm_partialDerivLp_le i le_rfl) (v.val.norm_partialDerivLp_le j le_rfl)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  have key_b : ∀ i, |∫ x in Ω, P.b i x * Du i x * v.val x| ≤ M * ‖u‖ * ‖v‖ := by
    intro i
    refine (coeff_integral_bound_Lp (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i)
      (Du i) v.val.toLp).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (u.val.norm_partialDerivLp_le i le_rfl) (HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) v)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  have key_c : |∫ x in Ω, P.c x * u.val x * v.val x| ≤ M * ‖u‖ * ‖v‖ := by
    refine (coeff_integral_bound_Lp P.c P.cMeasurable.aestronglyMeasurable hMc u.val.toLp
      v.val.toLp).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) u)
        (HkZero.norm_toLpCLM_apply_le (𝕜 := ℝ) v) (norm_nonneg _) (norm_nonneg _)) hMnn
  -- integrability for the integral splits
  have hIa : ∀ i j, Integrable (fun x ↦ P.a i j x * Du i x * Dv j x) (volume.restrict Ω) :=
    fun i j ↦ coeff_integrable (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j) _ _
      (Lp.memLp _) (Lp.memLp _)
  have hIaj : ∀ i, Integrable
      (fun x ↦ ∑ j, P.a i j x * Du i x * Dv j x) (volume.restrict Ω) :=
    fun i ↦ integrable_finsetSum _ (fun j _ ↦ hIa i j)
  have hIA : Integrable
      (fun x ↦ ∑ i, ∑ j, P.a i j x * Du i x * Dv j x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ hIaj i)
  have hIb : ∀ i, Integrable (fun x ↦ P.b i x * Du i x * v.val x) (volume.restrict Ω) :=
    fun i ↦ coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i) _ _ (Lp.memLp _)
      (Lp.memLp v.val.toLp)
  have hIB : Integrable (fun x ↦ ∑ i, P.b i x * Du i x * v.val x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ hIb i)
  have hIC : Integrable (fun x ↦ P.c x * u.val x * v.val x) (volume.restrict Ω) :=
    coeff_integrable P.c P.cMeasurable.aestronglyMeasurable hMc _ _ (Lp.memLp u.val.toLp)
      (Lp.memLp v.val.toLp)
  -- single-lambda integrability for the `A+B` group (so `integral_add` β-matches the goal)
  have hIAB : Integrable
      (fun x ↦ (∑ i, ∑ j, P.a i j x * Du i x * Dv j x)
        + (∑ i, P.b i x * Du i x * v.val x)) (volume.restrict Ω) := hIA.add hIB
  -- split the integral into the three groups
  have heq : parabilinform P u v
      = (∑ i, ∑ j, ∫ x in Ω, P.a i j x * Du i x * Dv j x)
        + (∑ i, ∫ x in Ω, P.b i x * Du i x * v.val x)
        + (∫ x in Ω, P.c x * u.val x * v.val x) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB,
        integral_finsetSum Finset.univ (fun i _ ↦ hIaj i),
        integral_finsetSum Finset.univ (fun i _ ↦ hIb i),
        Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦
          integral_finsetSum Finset.univ (fun j _ ↦ hIa i j))]
  rw [heq]
  -- bound each group
  have bound_a :
      |∑ i, ∑ j, ∫ x in Ω, P.a i j x * Du i x * Dv j x| ≤ (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := by
    have heval : (∑ _i : Fin d, ∑ _j : Fin d, M * ‖u‖ * ‖v‖)
        = (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc |∑ i, ∑ j, ∫ x in Ω, P.a i j x * Du i x * Dv j x|
        ≤ ∑ i, |∑ j, ∫ x in Ω, P.a i j x * Du i x * Dv j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |∫ x in Ω, P.a i j x * Du i x * Dv j x| :=
          Finset.sum_le_sum (fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M * ‖u‖ * ‖v‖ :=
          Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ key_a i j))
      _ = (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := heval
  have bound_b :
      |∑ i, ∫ x in Ω, P.b i x * Du i x * v.val x| ≤ (d : ℝ) * (M * ‖u‖ * ‖v‖) := by
    have heval : (∑ _i : Fin d, M * ‖u‖ * ‖v‖) = (d : ℝ) * (M * ‖u‖ * ‖v‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |∑ i, ∫ x in Ω, P.b i x * Du i x * v.val x|
        ≤ ∑ i, |∫ x in Ω, P.b i x * Du i x * v.val x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M * ‖u‖ * ‖v‖ := Finset.sum_le_sum (fun i _ ↦ key_b i)
      _ = (d : ℝ) * (M * ‖u‖ * ‖v‖) := heval
  calc |(∑ i, ∑ j, ∫ x in Ω, P.a i j x * Du i x * Dv j x)
          + (∑ i, ∫ x in Ω, P.b i x * Du i x * v.val x)
          + (∫ x in Ω, P.c x * u.val x * v.val x)|
      ≤ |∑ i, ∑ j, ∫ x in Ω, P.a i j x * Du i x * Dv j x|
        + |∑ i, ∫ x in Ω, P.b i x * Du i x * v.val x|
        + |∫ x in Ω, P.c x * u.val x * v.val x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) + (d : ℝ) * (M * ‖u‖ * ‖v‖) + M * ‖u‖ * ‖v‖ :=
        add_le_add (add_le_add bound_a bound_b) key_c
    _ = M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by ring

/-- parabolic condition applied to ej,ei = diu,dju -/
lemma parabilinform_principal_lower {θ M : ℝ}
    (hP_para : P.IsUniformlyParabolic Ω θ) (hMa : ∀ i j, ∀ x, |P.a i j x| ≤ M)
    (u : H1Zero volume Ω ℝ) :
    θ * (∑ i : Fin d, ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x)
      ≤ ∫ x in Ω, (∑ i, ∑ j,
          P.a i j x * u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp j le_rfl x) := by
  set Du := fun i : Fin d ↦ u.val.partialDerivLp i le_rfl
  have hIsq : ∀ i, Integrable (fun x ↦ Du i x * Du i x) (volume.restrict Ω) :=
    fun i ↦ (Lp.memLp (Du i)).integrable_mul (Lp.memLp (Du i))
  have hIa : ∀ i j, Integrable
      (fun x ↦ P.a i j x * Du i x * Du j x) (volume.restrict Ω) :=
    fun i j ↦ coeff_integrable (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j) _ _
      (Lp.memLp _) (Lp.memLp _)
  have hIA : Integrable
      (fun x ↦ ∑ i, ∑ j, P.a i j x * Du i x * Du j x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hIa i j))
  have hIsum : Integrable (fun x ↦ ∑ i, Du i x * Du i x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ hIsq i)
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hIsq i), ← integral_const_mul]
  refine integral_mono_ae (hIsum.const_mul θ) hIA ?_
  filter_upwards [hP_para.2] with x hx
  have h := hx (fun i ↦ Du i x)
  simpa only [pow_two] using h

/-- Gårding coercivity: `(θ/2)‖u‖²_{H¹} − C ‖u‖²_{L²} ≤ B[u, u]`. This is Gårding's inequality. -/
lemma half_mul_sq_sub_mul_sq_le_parabilinform {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : P.IsUniformlyParabolic Ω θ) (hP_bdd : P.IsBounded M) (u : H1Zero volume Ω ℝ) :
    (θ / 2) * ‖u‖ ^ 2 - (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) * ‖u.val.toLp‖ ^ 2
      ≤ parabilinform P u u := by
  obtain ⟨hMa, hMb, hMc⟩ := hP_bdd
  have hM0 : M ≠ 0 := hMpos.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  set Du := fun i : Fin d ↦ u.val.partialDerivLp i le_rfl
  have huf : MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω) :=
    Lp.memLp u.val.toLp
  -- integrability of each group
  have hIa : ∀ i j, Integrable
      (fun x ↦ P.a i j x * Du i x * Du j x) (volume.restrict Ω) :=
    fun i j ↦ coeff_integrable (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j) _ _
      (Lp.memLp _) (Lp.memLp _)
  have hIA : Integrable
      (fun x ↦ ∑ i, ∑ j, P.a i j x * Du i x * Du j x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hIa i j))
  have hIb_term : ∀ i, Integrable
      (fun x ↦ P.b i x * Du i x * u.val x) (volume.restrict Ω) :=
    fun i ↦ coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i)
      _ _ (Lp.memLp _) huf
  have hIB : Integrable
      (fun x ↦ ∑ i, P.b i x * Du i x * u.val x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ hIb_term i)
  have hIC : Integrable (fun x ↦ P.c x * u.val x * u.val x) (volume.restrict Ω) :=
    coeff_integrable P.c P.cMeasurable.aestronglyMeasurable hMc _ _ huf huf
  have hIAB : Integrable
      (fun x ↦ (∑ i, ∑ j, P.a i j x * Du i x * Du j x)
        + (∑ i, P.b i x * Du i x * u.val x)) (volume.restrict Ω) := hIA.add hIB
  -- the three groups
  have hsplit : parabilinform P u u
      = (∫ x in Ω, (∑ i, ∑ j, P.a i j x * Du i x * Du j x))
        + (∫ x in Ω, (∑ i, P.b i x * Du i x * u.val x))
        + (∫ x in Ω, P.c x * u.val x * u.val x) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB]
  -- principal lower bound (G1), restated with L² norms
  have hIa_lb : θ * (∑ i : Fin d, ‖Du i‖ ^ 2)
      ≤ ∫ x in Ω, (∑ i, ∑ j, P.a i j x * Du i x * Du j x) := by
    have hg := parabilinform_principal_lower (P := P) hP_para hMa u
    rwa [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦
      (norm_sq_eq_integral_mul_self (Du i)).symm)] at hg
  -- b-term: |I_b| ≤ (θ/2) S + (M²d/2θ) L
  have hIb_ub : |∫ x in Ω, (∑ i, P.b i x * Du i x * u.val x)|
      ≤ (θ / 2) * (∑ i : Fin d, ‖Du i‖ ^ 2) + M ^ 2 * (d : ℝ) / (2 * θ) * ‖u.val.toLp‖ ^ 2 := by
    have hε : (0:ℝ) < θ / (2 * M) := div_pos hθ (by positivity)
    have hstep : ∀ i : Fin d,
        |∫ x in Ω, P.b i x * Du i x * u.val x|
        ≤ M * ((θ / (2 * M)) * ‖Du i‖ ^ 2 + ‖u.val.toLp‖ ^ 2 / (4 * (θ / (2 * M)))) := by
      intro i
      refine (coeff_integral_bound_Lp (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i)
        (Du i) u.val.toLp).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_sq_add_sq_div_four_mul hε) hMpos.le
    have hterm : ∀ i : Fin d, M * ((θ / (2 * M)) * ‖Du i‖ ^ 2
          + ‖u.val.toLp‖ ^ 2 / (4 * (θ / (2 * M))))
        = (θ / 2) * ‖Du i‖ ^ 2 + M ^ 2 / (2 * θ) * ‖u.val.toLp‖ ^ 2 := by
      intro i; field_simp; ring
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hIb_term i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ ↦ hstep i)).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- c-term: |I_c| ≤ M L
  have hIc_ub : |∫ x in Ω, P.c x * u.val x * u.val x| ≤ M * ‖u.val.toLp‖ ^ 2 := by
    have h := coeff_integral_bound_Lp P.c P.cMeasurable.aestronglyMeasurable hMc
      u.val.toLp u.val.toLp
    rwa [← pow_two] at h
  -- the `H¹` norm in coordinates
  have hA2 : ‖u‖ ^ 2 = ‖u.val.toLp‖ ^ 2 + ∑ i : Fin d, ‖Du i‖ ^ 2 :=
    WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  -- combine
  rw [hsplit]
  have hval : (θ / 2) * ‖u‖ ^ 2
        - (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) * ‖u.val.toLp‖ ^ 2
      = θ * (∑ i : Fin d, ‖Du i‖ ^ 2)
        - ((θ / 2) * (∑ i : Fin d, ‖Du i‖ ^ 2)
            + M ^ 2 * (d : ℝ) / (2 * θ) * ‖u.val.toLp‖ ^ 2)
        - M * ‖u.val.toLp‖ ^ 2 := by
    rw [hA2]; ring
  rw [hval]
  have hb := neg_abs_le (∫ x in Ω, (∑ i, P.b i x * Du i x * u.val x))
  have hc := neg_abs_le (∫ x in Ω, P.c x * u.val x * u.val x)
  linarith [hIa_lb, hIb_ub, hIc_ub, hb, hc]

/-- The full bilinear-form integrand is integrable -/
lemma parabilinform_integrand_integrable {M : ℝ} (hP_bdd : P.IsBounded M)
    (u v : H1Zero volume Ω ℝ) :
    Integrable (fun x ↦
      (∑ i, ∑ j, P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      + (∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x)
      + P.c x * u.val x * v.val x) (volume.restrict Ω) := by
  obtain ⟨hMa, hMb, hMc⟩ := hP_bdd
  have hA : Integrable (fun x ↦ ∑ i, ∑ j,
      P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
      coeff_integrable (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j) _ _ (Lp.memLp _)
        (Lp.memLp _)))
  have hB : Integrable
      (fun x ↦ ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦
      coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i) _ _
      (Lp.memLp _) (Lp.memLp v.val.toLp))
  have hC : Integrable (fun x ↦ P.c x * u.val x * v.val x) (volume.restrict Ω) :=
    coeff_integrable P.c P.cMeasurable.aestronglyMeasurable hMc _ _ (Lp.memLp u.val.toLp)
      (Lp.memLp v.val.toLp)
  exact (hA.add hB).add hC

/-- The form split into its principal, drift and potential parts:
`B[u,v] = ∫ Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + ∫ Σᵢ bᵢ ∂ᵢu v + ∫ c u v`. -/
lemma parabilinform_eq_add {M : ℝ} (hP_bdd : P.IsBounded M) (u v : H1Zero volume Ω ℝ) :
    parabilinform P u v
      = (∫ x in Ω, ∑ i, ∑ j,
          P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
        + (∫ x in Ω, ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x)
        + ∫ x in Ω, P.c x * u.val x * v.val x := by
  obtain ⟨hMa, hMb, hMc⟩ := hP_bdd
  have hA : Integrable (fun x ↦ ∑ i, ∑ j,
      P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
      coeff_integrable (P.a i j) (P.aMeasurable i j).aestronglyMeasurable (hMa i j) _ _ (Lp.memLp _)
        (Lp.memLp _)))
  have hB : Integrable
      (fun x ↦ ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ ↦
      coeff_integrable (P.b i) (P.bMeasurable i).aestronglyMeasurable (hMb i) _ _
      (Lp.memLp _) (Lp.memLp v.val.toLp))
  have hC : Integrable (fun x ↦ P.c x * u.val x * v.val x) (volume.restrict Ω) :=
    coeff_integrable P.c P.cMeasurable.aestronglyMeasurable hMc _ _ (Lp.memLp u.val.toLp)
      (Lp.memLp v.val.toLp)
  have hAB : Integrable (fun x ↦ (∑ i, ∑ j,
      P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x)
      + ∑ i, P.b i x * u.val.partialDerivLp i le_rfl x * v.val x) (volume.restrict Ω) := hA.add hB
  unfold parabilinform
  rw [integral_add hAB hC, integral_add hA hB]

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
