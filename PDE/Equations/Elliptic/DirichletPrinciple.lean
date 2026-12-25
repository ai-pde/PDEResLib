import PDE.Methods.Galerkin.Basis.EllipticInverse

/-!
# Dirichlet's Principle in `H¹(Ω)`

For `u ∈ H¹(Ω) = W^{1,2}(Ω)` on an open set `Ω ⊆ ℝᵈ`, the following are equivalent:

* **weak harmonicity**: `∫_Ω Du · Dφ = 0` for every `φ ∈ C_c^∞(Ω)` (`IsWeaklyHarmonic`);
* **Dirichlet's principle**: `∫_Ω |Du|² ≤ ∫_Ω |Dv|²` for every `v ∈ H¹(Ω)` with `u − v ∈ H¹₀(Ω)`
  (`IsDirichletMinimizer`).

The Dirichlet form `a(u,w) = Σᵢ ⟪∂ᵢu, ∂ᵢw⟫_{L²}` (`dirichletForm`) is continuous in `w` for the
`H¹` norm, so weak harmonicity (vanishing on test functions) extends to `H¹₀(Ω) = closure C_c^∞(Ω)`;
the expansion `E(u + w) = E(u) + 2a(u,w) + E(w)` gives the minimising property. Conversely, testing
the minimising property with `v = u + s φ` and letting `s → 0` recovers `a(u, φ) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The `i`-th weak partial derivative of `u ∈ H¹(U)` as an `L²(U)` element. -/
noncomputable def gradComp (u : WkpU d 1 2 U hU) (i : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 1 le_rfl (fun _ => i)

/-- The Dirichlet energy `∫_U |Du|² = Σᵢ ‖∂ᵢu‖²_{L²}`. -/
noncomputable def dirichletEnergy (u : WkpU d 1 2 U hU) : ℝ := ∑ i, ‖gradComp u i‖ ^ 2

/-- The Dirichlet form `a(u,w) = Σᵢ ⟪∂ᵢu, ∂ᵢw⟫_{L²} = ∫_U Du · Dw`. -/
noncomputable def dirichletForm (u w : WkpU d 1 2 U hU) : ℝ := ∑ i, ⟪gradComp u i, gradComp w i⟫_ℝ

theorem gradComp_add (u w : WkpU d 1 2 U hU) (i : Fin d) :
    gradComp (u + w) i = gradComp u i + gradComp w i := by
  simp only [gradComp, WkpU.derivtoLp]
  apply Lp.ext
  filter_upwards [
    (WkpU.weakDeriv_memLp (u + w) 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).coeFn_toLp,
    Lp.coeFn_add ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).toLp _)
                  ((WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).toLp _),
    WkpU.weakDeriv_add u w 1 le_rfl (fun _ => i)] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at *
  linarith

theorem gradComp_smul (c : ℝ) (u : WkpU d 1 2 U hU) (i : Fin d) :
    gradComp (c • u) i = c • gradComp u i := by
  simp only [gradComp, WkpU.derivtoLp]
  apply Lp.ext
  filter_upwards [
    (WkpU.weakDeriv_memLp (c • u) 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
    Lp.coeFn_smul c ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).toLp _),
    WkpU.weakDeriv_smul c u 1 le_rfl (fun _ => i)] with x h1 h2 h3 h4
  simp only [h3, Pi.smul_apply, smul_eq_mul, h1, h4, h2]

theorem gradComp_sub (u w : WkpU d 1 2 U hU) (i : Fin d) :
    gradComp (u - w) i = gradComp u i - gradComp w i := by
  exact WkpU.derivToLp_sub u w 1 le_rfl (fun _ => i)

theorem dirichletForm_comm (u w : WkpU d 1 2 U hU) : dirichletForm u w = dirichletForm w u := by
  simp only [dirichletForm]
  congr 1; ext i; exact real_inner_comm _ _

theorem dirichletForm_self (u : WkpU d 1 2 U hU) : dirichletForm u u = dirichletEnergy u := by
  simp only [dirichletForm, dirichletEnergy]
  congr 1; ext i; exact real_inner_self_eq_norm_sq _

theorem dirichletForm_add_right (u v w : WkpU d 1 2 U hU) :
    dirichletForm u (v + w) = dirichletForm u v + dirichletForm u w := by
  simp only [dirichletForm, gradComp_add, inner_add_right, Finset.sum_add_distrib]

theorem dirichletForm_smul_right (u : WkpU d 1 2 U hU) (c : ℝ) (w : WkpU d 1 2 U hU) :
    dirichletForm u (c • w) = c * dirichletForm u w := by
  simp only [dirichletForm, gradComp_smul, real_inner_smul_right, Finset.mul_sum]

/-- `E(u + w) = E(u) + 2 a(u,w) + E(w)`. -/
theorem dirichletEnergy_add (u w : WkpU d 1 2 U hU) :
    dirichletEnergy (u + w) = dirichletEnergy u + 2 * dirichletForm u w + dirichletEnergy w := by
  simp only [dirichletEnergy, dirichletForm, gradComp_add]
  simp_rw [@norm_add_sq_real (Lp ℝ 2 (μU d U))]
  simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem dirichletEnergy_nonneg (u : WkpU d 1 2 U hU) : 0 ≤ dirichletEnergy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `|a(u,w)| ≤ d ‖u‖ ‖w‖` (Cauchy–Schwarz and `‖∂ᵢu‖_{L²} ≤ ‖u‖_{H¹}`). -/
theorem abs_dirichletForm_le (u w : WkpU d 1 2 U hU) :
    |dirichletForm u w| ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
  unfold dirichletForm
  calc |∑ i, ⟪gradComp u i, gradComp w i⟫_ℝ|
      ≤ ∑ i, |⟪gradComp u i, gradComp w i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp w i‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * ‖w‖ := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul
          (WkpU.norm_derivtoLp_le u 1 le_rfl _)
          (WkpU.norm_derivtoLp_le w 1 le_rfl _)
          (norm_nonneg _) (norm_nonneg _)
    _ = ↑(Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The Dirichlet form is continuous in its second argument. -/
theorem continuous_dirichletForm_right (u : WkpU d 1 2 U hU) : Continuous (dirichletForm u) := by
  unfold dirichletForm
  apply continuous_finsetSum
  intro i _
  have hLip : LipschitzWith 1 (fun w : WkpU d 1 2 U hU => gradComp w i) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← gradComp_sub]
    exact WkpU.norm_derivtoLp_le (w₁ - w₂) 1 le_rfl (fun _ => i)
  exact ((innerSL ℝ (gradComp u i)).continuous).comp hLip.continuous

/-- **Weak harmonicity**: `∫_U Du · Dφ = 0` for every test function `φ ∈ C_c^∞(U)`. -/
def IsWeaklyHarmonic (u : WkpU d 1 2 U hU) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, φ ∈ Cc_inftyU d U →
    ∫ x, ∑ i, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ φ x (Pi.single i 1) ∂(μU d U) = 0

/-- **Dirichlet's minimising property**: `∫|Du|² ≤ ∫|Dv|²` for all `v ∈ H¹(U)` with
`u − v ∈ H¹₀(U)`. -/
def IsDirichletMinimizer (u : WkpU d 1 2 U hU) : Prop :=
  ∀ v : WkpU d 1 2 U hU, u - v ∈ WkpU0 d 1 2 U hU → dirichletEnergy u ≤ dirichletEnergy v

/-- A test function `φ ∈ C_c^∞(U)` as an element of `H¹(U)`. -/
noncomputable def testFn {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) : WkpU d 1 2 U hU :=
  ⟨ccClass (U := U) hφ.2.2.continuous hφ.1, ccClass_mem_WkpU hφ⟩

theorem testFn_mem_baseSet {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    testFn (hU := hU) hφ ∈ WkpU0.baseSet d 1 2 U hU :=
  ⟨φ, hφ, ccClass_coe hφ.2.2.continuous hφ.1⟩

theorem testFn_mem_WkpU0 {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    testFn (hU := hU) hφ ∈ WkpU0 d 1 2 U hU :=
  subset_closure (testFn_mem_baseSet hφ)

/-- For `w ∈ H¹(U)` a.e. equal to a test function `φ`, `a(u,w) = ∫_U Du · Dφ` (the weak derivative
of `w` is the classical derivative of `φ`). -/
theorem dirichletForm_eq_integral_of_ae_eq (u w : WkpU d 1 2 U hU) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hw : ⇑w =ᵐ[μU d U] φ) :
    dirichletForm u w =
      ∫ x, ∑ i, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        fderiv ℝ φ x (Pi.single i 1) ∂(μU d U) := by
  -- Step 1: For each i, the weak derivative of w along direction i is a.e. equal to
  -- the classical derivative fderiv ℝ φ · (Pi.single i 1)
  have hwd : ∀ i : Fin d,
      (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
    intro i
    have hDCc := FderivCcinfty (fun _ : Fin 1 => i) hφ
    have hIs : IsWeakMultiDerivU U (fun _ : Fin 1 => i) w.val
        (ccClass (U := U) hDCc.2.2.continuous hDCc.1) :=
      isWeakMultiDerivU_one_of_Cc hU hφ (fun _ => i) hw
        (ccClass_coe hDCc.2.2.continuous hDCc.1)
    have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => i) w.val
        (WkpU.hasWeakDeriv w 1 le_rfl (fun _ => i))
        (ccClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
    exact huniq.trans ((ccClass_coe hDCc.2.2.continuous hDCc.1).trans
      (.of_forall fun x => by dsimp only; rw [iteratedFDeriv_one_apply]; rfl))
  -- Step 2: Each L² inner product ⟪∂ᵢu, ∂ᵢw⟫ equals the integral of the product
  -- of the weak derivative of u with the classical derivative of φ
  have inner_eq : ∀ i : Fin d,
      ⟪gradComp u i, gradComp w i⟫_ℝ =
      ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        fderiv ℝ φ x (Pi.single i 1) ∂(μU d U) := by
    intro i
    rw [show ⟪gradComp u i, gradComp w i⟫_ℝ =
        ∫ a, ⟪(gradComp u i : (Fin d → ℝ) → ℝ) a,
             (gradComp w i : (Fin d → ℝ) → ℝ) a⟫_ℝ ∂(μU d U) from L2.inner_def _ _]
    refine integral_congr_ae ?_
    filter_upwards [
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
      (WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).coeFn_toLp,
      hwd i] with x hu_ae hw_ae hwd_ae
    simp only [gradComp, WkpU.derivtoLp, RCLike.inner_apply, RCLike.conj_to_real] at hu_ae hw_ae ⊢
    rw [hu_ae, hw_ae, hwd_ae]; ring
  -- Step 3: Combine and swap ∑ and ∫
  simp only [dirichletForm, inner_eq]
  rw [← integral_finsetSum]
  intro i _
  exact (HkU.integrable_weakDeriv_mul u w 1 le_rfl (fun _ => i)).congr
    (by filter_upwards [hwd i] with x hx; simp only [hx])

theorem dirichletForm_testFn (u : WkpU d 1 2 U hU) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    dirichletForm u (testFn hφ) =
      ∫ x, ∑ i, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x *
        fderiv ℝ φ x (Pi.single i 1) ∂(μU d U) :=
  dirichletForm_eq_integral_of_ae_eq u _ hφ (ccClass_coe hφ.2.2.continuous hφ.1)

/-- Weak harmonicity extends from test functions to all of `H¹₀(U)` by density and continuity. -/
theorem IsWeaklyHarmonic.dirichletForm_eq_zero {u : WkpU d 1 2 U hU} (hu : IsWeaklyHarmonic u)
    {w : WkpU d 1 2 U hU} (hw : w ∈ WkpU0 d 1 2 U hU) : dirichletForm u w = 0 := by
  -- The set {w | a(u,w) = 0} is closed and contains the base set
  have hclosed : IsClosed {w : WkpU d 1 2 U hU | dirichletForm u w = 0} :=
    isClosed_eq (continuous_dirichletForm_right u) continuous_const
  have hbase : WkpU0.baseSet d 1 2 U hU ⊆ {w | dirichletForm u w = 0} := by
    intro v ⟨φ, hφ, hae⟩
    exact (dirichletForm_eq_integral_of_ae_eq u v hφ hae).trans (hu φ hφ)
  -- Since WkpU0 = closure(baseSet), and our set is closed, it contains WkpU0
  exact closure_minimal hbase hclosed hw

/-- **Dirichlet's principle**: weak harmonicity ⇔ minimality of the Dirichlet energy among all
`H¹` functions with the same trace (`u − v ∈ H¹₀(U)`). -/
theorem isWeaklyHarmonic_iff_isDirichletMinimizer (u : WkpU d 1 2 U hU) :
    IsWeaklyHarmonic u ↔ IsDirichletMinimizer u := by
  constructor
  · -- (⇒) Weak harmonicity implies Dirichlet minimality
    intro hu v huv
    -- w := v - u ∈ WkpU0 (negation of u - v)
    have hmem : v - u ∈ WkpU0 d 1 2 U hU := by
      rw [show v - u = -(u - v) from by abel]
      exact Submodule.neg_mem _ huv
    have hzero := hu.dirichletForm_eq_zero hmem
    have hexp := dirichletEnergy_add u (v - u)
    rw [hzero, mul_zero, add_zero] at hexp
    have hv : u + (v - u) = v := add_sub_cancel u v
    linarith [dirichletEnergy_nonneg (v - u), hv ▸ hexp]
  · -- (⇐) Dirichlet minimality implies weak harmonicity
    intro hmin φ hφ
    -- Let w := testFn hφ ∈ WkpU0, and show a(u,w) = 0
    set w := testFn (hU := hU) hφ with hw_def
    have hw_mem := testFn_mem_WkpU0 (hU := hU) hφ
    -- For every s : ℝ, v := u + s • w satisfies u - v = -(s • w) ∈ WkpU0
    have hmem : ∀ s : ℝ, u - (u + s • w) ∈ WkpU0 d 1 2 U hU := by
      intro s
      have : u - (u + s • w) = (-s) • w := by simp
      rw [this]; exact (WkpU0 d 1 2 U hU).smul_mem _ hw_mem
    -- So E(u) ≤ E(u + s•w) for all s
    have hineq : ∀ s : ℝ, dirichletEnergy u ≤ dirichletEnergy (u + s • w) :=
      fun s => hmin _ (hmem s)
    -- Expand: E(u + s•w) = E(u) + 2s·a(u,w) + s²·E(w)
    have hexp : ∀ s : ℝ,
        dirichletEnergy (u + s • w) =
        dirichletEnergy u + 2 * (s * dirichletForm u w) + s ^ 2 * dirichletEnergy w := by
      intro s
      have hEsmul : dirichletEnergy (s • w) = s ^ 2 * dirichletEnergy w := by
        simp only [dirichletEnergy, gradComp_smul, norm_smul, mul_pow, ← Finset.mul_sum]
        congr 1; simp [Real.norm_eq_abs, sq_abs]
      rw [dirichletEnergy_add, dirichletForm_smul_right, hEsmul]
    -- So ∀ s, 0 ≤ 2s·a + s²·E(w)
    have hquad : ∀ s : ℝ, 0 ≤ 2 * (s * dirichletForm u w) + s ^ 2 * dirichletEnergy w := by
      intro s; linarith [hineq s, hexp s]
    -- Conclude a(u,w) = 0
    set a := dirichletForm u w
    set E := dirichletEnergy w
    have hEnn : 0 ≤ E := dirichletEnergy_nonneg w
    -- If a ≠ 0, take s = -a/(E+1) to get a contradiction
    by_contra ha
    have ha' : a ≠ 0 := by
      intro heq; apply ha
      rw [← dirichletForm_testFn u hφ]; exact heq
    have hE1 : (0 : ℝ) < E + 1 := by linarith
    have hkey := hquad (-a / (E + 1))
    have : 2 * ((-a / (E + 1)) * a) + (-a / (E + 1)) ^ 2 * E =
        -(a ^ 2 * (E + 2)) / (E + 1) ^ 2 := by field_simp; ring
    rw [this] at hkey
    have : a ^ 2 * (E + 2) > 0 := by positivity
    have : (E + 1) ^ 2 > 0 := by positivity
    rw [neg_div] at hkey
    linarith [div_pos ‹a ^ 2 * (E + 2) > 0› ‹(E + 1) ^ 2 > 0›]

end Elliptic
