import PDE.Methods.Galerkin.Parabolic.ParabolicOperator

/-!
# Properties of the parabolic bilinear form

The lead-in facts about `parabilinform` for uniformly parabolic, bounded coefficients:

* coefficient integrability (`coeff_integral_bound`, `coeff_integrable`);
* **boundedness** `|B[u,v]| ≤ C·‖u‖_{H¹}·‖v‖_{H¹}` (`parabilinform_bound`);
* the principal-part lower bound and the **Gårding inequality**
  (`parabilinform_principal_lower`, `parabilinform_garding`);
* **bilinearity**: additivity and homogeneity in each slot, together with the finite-sum
  versions (`parabilinform_add_left` … `parabilinform_sum_right`).
-/

open MeasureTheory ENNReal Filter Topology NNReal


variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)

/-- Cauchy/Young's inequality-/
lemma cauchy_eps {a b ε : ℝ} (hε : 0 < ε) : a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  have h4ε : (0:ℝ) < 4 * ε := by linarith
  rw [← sub_nonneg]
  have hid : ε * a ^ 2 + b ^ 2 / (4 * ε) - a * b = (2 * ε * a - b) ^ 2 / (4 * ε) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg (sq_nonneg _) h4ε.le

/-- To LP -/
lemma norm_toLp_sq {d : ℕ+} {U : Set (Fin d → ℝ)} (φ : (Fin d → ℝ) → ℝ)
    (hφ : MemLp φ 2 (μU d U)) :
    ‖hφ.toLp φ‖ ^ 2 = ∫ x, φ x * φ x ∂(μU d U) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [Real.inner_apply, hx]

/-- Here to split norm, can remove when wkp.tolp is fixed -/
lemma H1_norm_sq_split {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} (u : H1U0 d U hU) :
    ‖u‖ ^ 2 = ‖WkpU.toLp u.val‖ ^ 2
      + ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = HkU.innerFormula u.val u.val := by
    have h := HkU.innerFormula_norm_sq u.val
    rwa [RCLike.re_to_real] at h
  rw [hnorm]
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  congr 1
  · exact (norm_toLp_sq _ (WkpU.memLp u.val)).symm
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    exact (norm_toLp_sq _ (WkpU.weakDeriv_memLp u.val (1 : ℕ+) (le_refl 1) s)).symm


/--partial derivative of u in L2 norm bound by u in h1 norm -/
lemma partialU_derivtoLp_le {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : H1U0 d U hU) (i : Fin d) :
    ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) (fun _ => i)‖ ≤ ‖u‖ := by
  have hsq : ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) (fun _ => i)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [H1_norm_sq_split u]
    have hmem : ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) (fun _ => i)‖ ^ 2
        ≤ ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun s : Fin 1 → Fin d => ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ (fun _ : Fin 1 => i))
    nlinarith [sq_nonneg ‖WkpU.toLp u.val‖, hmem]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- L2 CS, mathlib version does not work well -/
lemma integral_mul_le_L2 {d : ℕ+} {U : Set (Fin d → ℝ)} (f g : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    |∫ x, f x * g x ∂(μU d U)| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have heq : ∫ x, f x * g x ∂(μU d U) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [Real.inner_apply, hfx, hgx]
  rw [heq]
  exact abs_real_inner_le_norm _ _

/-- a,b,c parabolic coefficients bound in bilinear form -/
lemma coeff_integral_bound {d : ℕ+} {U : Set (Fin d → ℝ)}
    (a : (Fin d → ℝ) → ℝ) (ha : Measurable a) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    |∫ x, a x * f x * g x ∂(μU d U)| ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  have hfg : Integrable (fun x => f x * g x) (μU d U) := hf.integrable_mul hg
  have hafg : Integrable (fun x => a x * f x * g x) (μU d U) := by
    have h := Integrable.bdd_mul hfg ha.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs (a x)).le.trans (hM x))
    simpa [mul_assoc] using h
  have habs : Integrable (fun x => |f x| * |g x|) (μU d U) := by
    simpa [abs_mul] using hfg.abs
  have step1 : |∫ x, a x * f x * g x ∂(μU d U)| ≤ ∫ x, M * (|f x| * |g x|) ∂(μU d U) := by
    refine abs_integral_le_integral_abs.trans (integral_mono hafg.abs (habs.const_mul M) ?_)
    intro x
    show |a x * f x * g x| ≤ M * (|f x| * |g x|)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [integral_const_mul] at step1
  have hf' : MemLp (fun x => |f x|) 2 (μU d U) := by simpa [Real.norm_eq_abs] using hf.norm
  have hg' : MemLp (fun x => |g x|) 2 (μU d U) := by simpa [Real.norm_eq_abs] using hg.norm
  have hcs : ∫ x, |f x| * |g x| ∂(μU d U) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
    have hpos : 0 ≤ ∫ x, |f x| * |g x| ∂(μU d U) :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcs0 := integral_mul_le_L2 (fun x => |f x|) (fun x => |g x|) hf' hg'
    rw [abs_of_nonneg hpos] at hcs0
    have e1 : ‖hf'.toLp (fun x => |f x|)‖ = ‖hf.toLp f‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hf'.toLp _)), ← Real.sqrt_sq (norm_nonneg (hf.toLp f)),
          norm_toLp_sq, norm_toLp_sq]
      simp only [abs_mul_abs_self]
    have e2 : ‖hg'.toLp (fun x => |g x|)‖ = ‖hg.toLp g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hg'.toLp _)), ← Real.sqrt_sq (norm_nonneg (hg.toLp g)),
          norm_toLp_sq, norm_toLp_sq]
      simp only [abs_mul_abs_self]
    rwa [e1, e2] at hcs0
  calc |∫ x, a x * f x * g x ∂(μU d U)|
      ≤ M * ∫ x, |f x| * |g x| ∂(μU d U) := step1
    _ ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
        have hMnn : 0 ≤ M := (abs_nonneg (a 0)).trans (hM 0)
        gcongr

/-- Integrability of a single bilinear-form term `a·f·g` (bounded measurable `a`, `f g ∈ L²`). -/
lemma coeff_integrable {d : ℕ+} {U : Set (Fin d → ℝ)}
    (a : (Fin d → ℝ) → ℝ) (ha : Measurable a) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    Integrable (fun x => a x * f x * g x) (μU d U) := by
  have h := Integrable.bdd_mul (hf.integrable_mul hg) ha.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs (a x)).le.trans (hM x))
  simpa [mul_assoc] using h

/-- **(B1) Bilinear-form boundedness** `b(u,v) < M(d^2+d+1)*uv norms .-/
lemma parabilinform_bound (M : ℝ) (hM : P.IsBounded M) (u v : H1U0 d U hU) :
    |parabilinform P u v| ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  obtain ⟨hMa, hMb, hMc⟩ := hM
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hMc 0)
  -- MemLp of the building functions
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have hpv : ∀ j, MemLp (partialU j v) 2 (μU d U) := fun j =>
    WkpU.weakDeriv_memLp v.val 1 (le_refl 1) (fun _ => j)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  have hvf : MemLp (fun x => (v : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp v.val
  -- per-term bounds, all ≤ M‖u‖‖v‖
  have key_a : ∀ i j, |∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
      ≤ M * ‖u‖ * ‖v‖ := by
    intro i j
    refine (coeff_integral_bound (P.a i j) (P.aMeasurable i j) (hMa i j)
      (partialU i u) (partialU j v) (hpu i) (hpv j)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (partialU_derivtoLp_le u i) (partialU_derivtoLp_le v j)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  have key_b : ∀ i, |∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
      ≤ M * ‖u‖ * ‖v‖ := by
    intro i
    refine (coeff_integral_bound (P.b i) (P.bMeasurable i) (hMb i)
      (partialU i u) (fun x => (v : (Fin d → ℝ) → ℝ) x) (hpu i) hvf).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (partialU_derivtoLp_le u i) (H1U0.l2_norm_le_norm v)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  have key_c : |∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
      ≤ M * ‖u‖ * ‖v‖ := by
    refine (coeff_integral_bound P.c P.cMeasurable hMc
      (fun x => (u : (Fin d → ℝ) → ℝ) x) (fun x => (v : (Fin d → ℝ) → ℝ) x) huf hvf).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (H1U0.l2_norm_le_norm u) (H1U0.l2_norm_le_norm v)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  -- integrability for the integral splits
  have hIa : ∀ i j, Integrable
      (fun x => P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    fun i j => coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _ (hpu i) (hpv j)
  have hIaj : ∀ i, Integrable
      (fun x => ∑ j, P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    fun i => integrable_finsetSum _ (fun j _ => hIa i j)
  have hIA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIaj i)
  have hIb : ∀ i, Integrable
      (fun x => P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    fun i => coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _ (hpu i) hvf
  have hIB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIb i)
  have hIC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ huf hvf
  -- single-lambda integrability for the `A+B` group (so `integral_add` β-matches the goal)
  have hIAB : Integrable
      (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
        + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)) (μU d U) := hIA.add hIB
  -- split the integral into the three groups
  have heq : parabilinform P u v
      = (∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U))
        + (∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U))
        + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB,
        integral_finsetSum Finset.univ (fun i _ => hIaj i),
        integral_finsetSum Finset.univ (fun i _ => hIb i),
        Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
          integral_finsetSum Finset.univ (fun j _ => hIa i j))]
  rw [heq]
  -- bound each group
  have bound_a :
      |∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
        ≤ (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := by
    have heval : (∑ _i : Fin d, ∑ _j : Fin d, M * ‖u‖ * ‖v‖)
        = (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc |∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
        ≤ ∑ i, |∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M * ‖u‖ * ‖v‖ :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key_a i j))
      _ = (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := heval
  have bound_b :
      |∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        ≤ (d : ℝ) * (M * ‖u‖ * ‖v‖) := by
    have heval : (∑ _i : Fin d, M * ‖u‖ * ‖v‖) = (d : ℝ) * (M * ‖u‖ * ‖v‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        ≤ ∑ i, |∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M * ‖u‖ * ‖v‖ := Finset.sum_le_sum (fun i _ => key_b i)
      _ = (d : ℝ) * (M * ‖u‖ * ‖v‖) := heval
  calc |(∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U))
          + (∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U))
          + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U))|
      ≤ |∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
        + |∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        + |∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) + (d : ℝ) * (M * ‖u‖ * ‖v‖) + M * ‖u‖ * ‖v‖ :=
        add_le_add (add_le_add bound_a bound_b) key_c
    _ = M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by ring

/-- Reindex a sum over `Fin 1 → Fin d` (the A2 derivative index) as a sum over `Fin d`. -/
lemma sum_funUnique_fin {d : ℕ+} {M : Type*} [AddCommMonoid M] (F : (Fin 1 → Fin d) → M) :
    ∑ s : Fin 1 → Fin d, F s = ∑ i : Fin d, F (fun _ => i) := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d))
  intro s
  congr 1
  funext k
  exact congrArg s (Subsingleton.elim k _)

/-- parabolic condition applied to ej,ei = diu,dju -/
lemma parabilinform_principal_lower {θ M : ℝ}
    (hP_para : P.IsUniformlyParabolic U θ) (hMa : ∀ i j, ∀ x, |P.a i j x| ≤ M)
    (u : H1U0 d U hU) :
    θ * (∑ i : Fin d, ∫ x, partialU i u x * partialU i u x ∂(μU d U))
      ≤ ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U) := by
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have hIsq : ∀ i, Integrable (fun x => partialU i u x * partialU i u x) (μU d U) :=
    fun i => (hpu i).integrable_mul (hpu i)
  have hIa : ∀ i j, Integrable
      (fun x => P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    fun i j => coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _ (hpu i) (hpu j)
  have hIA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIa i j))
  have hIsum : Integrable (fun x => ∑ i, partialU i u x * partialU i u x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIsq i)
  rw [← integral_finsetSum Finset.univ (fun i _ => hIsq i), ← integral_const_mul]
  refine integral_mono_ae (hIsum.const_mul θ) hIA ?_
  filter_upwards [hP_para.2] with x hx
  have h := hx (fun i => partialU i u x)
  simpa only [pow_two] using h

/-- Gårding coercivity -/
lemma parabilinform_garding {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (hP_para : P.IsUniformlyParabolic U θ) (hP_bdd : P.IsBounded M) (u : H1U0 d U hU) :
    (θ / 2) * ‖u‖ ^ 2 - (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) * ‖WkpU.toLp u.val‖ ^ 2
      ≤ parabilinform P u u := by
  obtain ⟨hMa, hMb, hMc⟩ := hP_bdd
  have hM0 : M ≠ 0 := hMpos.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  have hLb : ‖huf.toLp (fun x => (u : (Fin d → ℝ) → ℝ) x)‖ = ‖WkpU.toLp u.val‖ := rfl
  -- integrability of each group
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
  -- the three groups
  have hsplit : parabilinform P u u
      = (∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U))
        + (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U))
        + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB]
  -- principal lower bound (G1), restated with L² norms
  have hIa_lb : θ * (∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2)
      ≤ ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j u x) ∂(μU d U) := by
    have hg := parabilinform_principal_lower (P := P) hP_para hMa u
    rwa [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (norm_toLp_sq (partialU i u) (hpu i)).symm)] at hg
  -- b-term: |I_b| ≤ (θ/2) S + (M²d/2θ) L
  have hIb_ub : |∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U)|
      ≤ (θ / 2) * (∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2)
        + M ^ 2 * (d : ℝ) / (2 * θ) * ‖WkpU.toLp u.val‖ ^ 2 := by
    have hε : (0:ℝ) < θ / (2 * M) := div_pos hθ (by positivity)
    have hstep : ∀ i : Fin d,
        |∫ x, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        ≤ M * ((θ / (2 * M)) * ‖(hpu i).toLp (partialU i u)‖ ^ 2
            + ‖WkpU.toLp u.val‖ ^ 2 / (4 * (θ / (2 * M)))) := by
      intro i
      refine (coeff_integral_bound (P.b i) (P.bMeasurable i) (hMb i)
        (partialU i u) (fun x => (u : (Fin d → ℝ) → ℝ) x) (hpu i) huf).trans ?_
      rw [hLb]
      exact mul_le_mul_of_nonneg_left (cauchy_eps hε) hMpos.le
    have hterm : ∀ i : Fin d, M * ((θ / (2 * M)) * ‖(hpu i).toLp (partialU i u)‖ ^ 2
          + ‖WkpU.toLp u.val‖ ^ 2 / (4 * (θ / (2 * M))))
        = (θ / 2) * ‖(hpu i).toLp (partialU i u)‖ ^ 2
          + M ^ 2 / (2 * θ) * ‖WkpU.toLp u.val‖ ^ 2 := by
      intro i; field_simp; ring
    rw [integral_finsetSum Finset.univ (fun i _ => hIb_term i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hstep i)).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- c-term: |I_c| ≤ M L
  have hIc_ub : |∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
      ≤ M * ‖WkpU.toLp u.val‖ ^ 2 := by
    have h := coeff_integral_bound P.c P.cMeasurable hMc
      (fun x => (u : (Fin d → ℝ) → ℝ) x) (fun x => (u : (Fin d → ℝ) → ℝ) x) huf huf
    simp only [hLb] at h
    rwa [← pow_two] at h
  -- A2 with the partials reindexed over `Fin d`
  have hA2 : ‖u‖ ^ 2
      = ‖WkpU.toLp u.val‖ ^ 2 + ∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2 := by
    rw [H1_norm_sq_split u,
        sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)]
    exact congrArg (‖WkpU.toLp u.val‖ ^ 2 + ·) (Finset.sum_congr rfl (fun i _ => rfl))
  -- combine
  rw [hsplit]
  have hval : (θ / 2) * ‖u‖ ^ 2
        - (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) * ‖WkpU.toLp u.val‖ ^ 2
      = θ * (∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2)
        - ((θ / 2) * (∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2)
            + M ^ 2 * (d : ℝ) / (2 * θ) * ‖WkpU.toLp u.val‖ ^ 2)
        - M * ‖WkpU.toLp u.val‖ ^ 2 := by
    rw [hA2]; ring
  rw [hval]
  have hb := neg_abs_le (∫ x, (∑ i, P.b i x * partialU i u x * (u : (Fin d → ℝ) → ℝ) x) ∂(μU d U))
  have hc := neg_abs_le (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (u : (Fin d → ℝ) → ℝ) x ∂(μU d U))
  linarith [hIa_lb, hIb_ub, hIc_ub, hb, hc]

/-- The full bilinear-form integrand is integrable  -/
lemma parabilinform_integrand_integrable {M : ℝ} (hP_bdd : P.IsBounded M) (u v : H1U0 d U hU) :
    Integrable (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
      + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
      + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) := by
  obtain ⟨hMa, hMb, hMc⟩ := hP_bdd
  have hA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _
        (WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i))
        (WkpU.weakDeriv_memLp v.val 1 (le_refl 1) (fun _ => j))))
  have hB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _
      (WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)) (WkpU.memLp v.val))
  have hC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ (WkpU.memLp u.val) (WkpU.memLp v.val)
  exact (hA.add hB).add hC
/--Bilinear form is bilinear-/
lemma parabilinform_add_left {M : ℝ} (hP_bdd : P.IsBounded M) (u₁ u₂ v : H1U0 d U hU) :
    parabilinform P (u₁ + u₂) v = parabilinform P u₁ v + parabilinform P u₂ v := by
  have partialU_add : ∀ i, (fun x => partialU i (u₁ + u₂) x)
      =ᵐ[μU d U] fun x => partialU i u₁ x + partialU i u₂ x :=
    fun i => WkpU.weakDeriv_add u₁.val u₂.val 1 (le_refl 1) (fun _ => i)
  have hcoeFn_add : (fun x => ((u₁ + u₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => (u₁ : (Fin d → ℝ) → ℝ) x + (u₂ : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_add u₁.val u₂.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i (u₁ + u₂) x * partialU j v x)
        + (∑ i, P.b i x * partialU i (u₁ + u₂) x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * ((u₁ + u₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x =>
        ((∑ i, ∑ j, P.a i j x * partialU i u₁ x * partialU j v x)
          + (∑ i, P.b i x * partialU i u₁ x * (v : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u₁ : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)
        + ((∑ i, ∑ j, P.a i j x * partialU i u₂ x * partialU j v x)
          + (∑ i, P.b i x * partialU i u₂ x * (v : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u₂ : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_add, hcoeFn_add] with x hx hxu
    simp only [hx, hxu, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae,
      integral_add (parabilinform_integrand_integrable (P := P) hP_bdd u₁ v)
        (parabilinform_integrand_integrable (P := P) hP_bdd u₂ v)]

lemma parabilinform_smul_left (k : ℝ) (u v : H1U0 d U hU) :
    parabilinform P (k • u) v = k * parabilinform P u v := by
  have partialU_smul : ∀ i, (fun x => partialU i (k • u) x)
      =ᵐ[μU d U] fun x => k • partialU i u x :=
    fun i => WkpU.weakDeriv_smul k u.val 1 (le_refl 1) (fun _ => i)
  have hcoeFn_smul : (fun x => ((k • u : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k • (u : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_smul k u.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i (k • u) x * partialU j v x)
        + (∑ i, P.b i x * partialU i (k • u) x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * ((k • u : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k * ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
        + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_smul, hcoeFn_smul] with x hx hxu
    simp only [hx, hxu, smul_eq_mul]
    simp_rw [show ∀ a b c : ℝ, a * (k * b) * c = k * (a * b * c) from fun a b c => by ring]
    simp only [← Finset.mul_sum]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae, integral_const_mul]

lemma parabilinform_add_right {M : ℝ} (hP_bdd : P.IsBounded M) (u v₁ v₂ : H1U0 d U hU) :
    parabilinform P u (v₁ + v₂) = parabilinform P u v₁ + parabilinform P u v₂ := by
  have partialU_add : ∀ j, (fun x => partialU j (v₁ + v₂) x)
      =ᵐ[μU d U] fun x => partialU j v₁ x + partialU j v₂ x :=
    fun j => WkpU.weakDeriv_add v₁.val v₂.val 1 (le_refl 1) (fun _ => j)
  have hcoeFn_add : (fun x => ((v₁ + v₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => (v₁ : (Fin d → ℝ) → ℝ) x + (v₂ : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_add v₁.val v₂.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j (v₁ + v₂) x)
        + (∑ i, P.b i x * partialU i u x * ((v₁ + v₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * ((v₁ + v₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x =>
        ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v₁ x)
          + (∑ i, P.b i x * partialU i u x * (v₁ : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v₁ : (Fin d → ℝ) → ℝ) x)
        + ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v₂ x)
          + (∑ i, P.b i x * partialU i u x * (v₂ : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v₂ : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_add, hcoeFn_add] with x hx hxv
    simp only [hx, hxv, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae,
      integral_add (parabilinform_integrand_integrable (P := P) hP_bdd u v₁)
        (parabilinform_integrand_integrable (P := P) hP_bdd u v₂)]

lemma parabilinform_smul_right (k : ℝ) (u v : H1U0 d U hU) :
    parabilinform P u (k • v) = k * parabilinform P u v := by
  have partialU_smul : ∀ j, (fun x => partialU j (k • v) x)
      =ᵐ[μU d U] fun x => k • partialU j v x :=
    fun j => WkpU.weakDeriv_smul k v.val 1 (le_refl 1) (fun _ => j)
  have hcoeFn_smul : (fun x => ((k • v : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k • (v : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_smul k v.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j (k • v) x)
        + (∑ i, P.b i x * partialU i u x * ((k • v : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * ((k • v : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k * ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
        + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_smul, hcoeFn_smul] with x hx hxv
    simp only [hx, hxv, smul_eq_mul]
    simp_rw [show ∀ a b c : ℝ, a * b * (k * c) = k * (a * b * c) from fun a b c => by ring]
    simp only [← Finset.mul_sum]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae, integral_const_mul]

lemma parabilinform_zero_left (v : H1U0 d U hU) : parabilinform P 0 v = 0 := by
  rw [show (0 : H1U0 d U hU) = (0 : ℝ) • v from (zero_smul ℝ v).symm,
      parabilinform_smul_left, zero_mul]

lemma parabilinform_zero_right (u : H1U0 d U hU) : parabilinform P u 0 = 0 := by
  rw [show (0 : H1U0 d U hU) = (0 : ℝ) • u from (zero_smul ℝ u).symm,
      parabilinform_smul_right, zero_mul]

/-- Left slot expands over a finite linear combination. -/
lemma parabilinform_sum_left {M : ℝ} (hP_bdd : P.IsBounded M) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (w : ι → H1U0 d U hU) (v : H1U0 d U hU) :
    parabilinform P (∑ j ∈ s, a j • w j) v = ∑ j ∈ s, a j * parabilinform P (w j) v := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, parabilinform_zero_left]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, parabilinform_add_left (P := P) hP_bdd,
        parabilinform_smul_left, ih]

/-- Right slot expands over a finite linear combination. -/
lemma parabilinform_sum_right {M : ℝ} (hP_bdd : P.IsBounded M) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (w : ι → H1U0 d U hU) (u : H1U0 d U hU) :
    parabilinform P u (∑ j ∈ s, a j • w j) = ∑ j ∈ s, a j * parabilinform P u (w j) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, parabilinform_zero_right]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, parabilinform_add_right (P := P) hP_bdd,
        parabilinform_smul_right, ih]

