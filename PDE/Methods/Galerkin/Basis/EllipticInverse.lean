import PDE.Methods.Galerkin.Basis.RellichKondrachov
import PDE.FunctionSpaces.SobolevSpace.GelfandTriple

/-!
# The solution operator of the elliptic problem (G1–G2)

`R : L²(U) →L H¹₀(U)` sends `f` to the Riesz representer of `v ↦ ⟪f, ι v⟫_{L²}` - the weak
solution of the resolvent problem `(1 − Δ)u = f` for the full `H¹` inner product.  The
composite `S = ι ∘ R : L²(U) → L²(U)` is **symmetric**, **positive**, **compact** (by the
compact embedding of `Rellich.lean`), and **injective** (du Bois-Reymond through the
test-function classes - equivalently, `ι(H¹₀)` is dense in `L²(U)`).  These are exactly the
hypotheses of the spectral theorem applied in `spectral_eigenbasis.lean`.
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## G1: the solution operator `R : L²(U) → H¹₀(U)` and `S = ι ∘ R`

`R f` is the Riesz representer of the data functional `v ↦ ⟪f, ι v⟫_{L²}` - i.e. the weak
solution of the resolvent problem `(1 − Δ) u = f` with the full `H¹` inner product as the
bilinear form (no coercivity/Poincaré needed).  `S := ι ∘ R : L² → L²` is symmetric,
positive, and compact (G3d), so Mathlib's spectral theorem for compact self-adjoint
operators applies to it. -/

/-- **The solution operator** `R : L²(U) →L H¹₀(U)`:
`R f := Riesz⁻¹ (v ↦ ⟪f, ι v⟫_{L²})` - the inverse Riesz isometry composed with the Gelfand
inclusion `L2ToHinvCLM : L² →L H⁻¹`.  Both factors are already proven linear and bounded, so
no `mkContinuous` block (and no heartbeat raise) is needed; this replaced an inline
construction that re-proved `L2ToHinvCLM`'s fields at a 2M budget - the CompLpTimeout
pattern taken to its conclusion (guide §17.2). -/
noncomputable def solOp {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU :=
  ContinuousLinearMap.comp
    (HkU0_riesz.symm.toLinearIsometry.toContinuousLinearMap)
    (L2ToHinvCLM (d := d) (U := U) (hU := hU))

/-- **Defining identity of the solution operator**: `⟪R f, v⟫_{H¹} = ⟪f, ι v⟫_{L²}`. -/
lemma solOp_inner {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    (inner ℝ (solOp (hU := hU) f) v : ℝ) = inner ℝ f (H1U0.toL2CLM v) := by
  have h : (inner ℝ (HkU0_riesz.symm (L2ToHinvCLM (d := d) (U := U) (hU := hU) f)) v : ℝ)
      = (L2ToHinvCLM (d := d) (U := U) (hU := hU) f) v :=
    InnerProductSpace.toDual_symm_apply
  calc (inner ℝ (solOp (hU := hU) f) v : ℝ)
      = (L2ToHinvCLM (d := d) (U := U) (hU := hU) f) v := h
    _ = inner ℝ f (WkpU.toLp v.val) := L2ToHinvCLM_apply f v
    _ = inner ℝ f (H1U0.toL2CLM v) := by rw [H1U0.toL2CLM_apply]

/-- The compact self-adjoint operator `S = ι ∘ R : L²(U) → L²(U)`. -/
noncomputable def solOpL2 {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    Lp ℝ 2 (μU d U) →L[ℝ] Lp ℝ 2 (μU d U) :=
  H1U0.toL2CLM.comp (solOp (hU := hU))

/-- `⟪S f, g⟫_{L²} = ⟪R f, R g⟫_{H¹}` - the quadratic form of `S` is the `H¹` inner
product of the solutions. -/
lemma solOpL2_inner {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : Lp ℝ 2 (μU d U)) :
    (inner ℝ (solOpL2 (hU := hU) f) g : ℝ)
      = inner ℝ (solOp (hU := hU) f) (solOp (hU := hU) g) := by
  show (inner ℝ (H1U0.toL2CLM (solOp (hU := hU) f)) g : ℝ) = _
  rw [real_inner_comm, ← solOp_inner g (solOp (hU := hU) f)]
  exact real_inner_comm _ _

/-- **`S` is symmetric.** -/
theorem solOpL2_isSymmetric {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    LinearMap.IsSymmetric
      ((solOpL2 (d := d) (U := U) (hU := hU) :
        Lp ℝ 2 (μU d U) →L[ℝ] Lp ℝ 2 (μU d U)) :
          Lp ℝ 2 (μU d U) →ₗ[ℝ] Lp ℝ 2 (μU d U)) := by
  intro f g
  have h1 := solOpL2_inner (hU := hU) f g
  have h2 := solOpL2_inner (hU := hU) g f
  have h3 : (inner ℝ f (solOpL2 (hU := hU) g) : ℝ)
      = inner ℝ (solOpL2 (hU := hU) g) f := real_inner_comm _ _
  have h4 : (inner ℝ (solOp (hU := hU) g) (solOp (hU := hU) f) : ℝ)
      = inner ℝ (solOp (hU := hU) f) (solOp (hU := hU) g) := real_inner_comm _ _
  show (inner ℝ (solOpL2 (hU := hU) f) g : ℝ) = inner ℝ f (solOpL2 (hU := hU) g)
  rw [h1, h3, h2, h4]

/-- **`S` is positive**: `⟪S f, f⟫ = ‖R f‖² ≥ 0`. -/
theorem solOpL2_inner_self_nonneg {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) : 0 ≤ (inner ℝ (solOpL2 (hU := hU) f) f : ℝ) := by
  rw [solOpL2_inner]
  exact real_inner_self_nonneg

/-- **`S` is compact** (for bounded `U`) - composition of the compact inclusion (G3d)
with the continuous solution operator. -/
theorem isCompactOperator_solOpL2 {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hUbdd : Bornology.IsBounded U) :
    IsCompactOperator (solOpL2 (d := d) (U := U) (hU := hU)) :=
  (isCompactOperator_toL2CLM hUbdd).comp_clm (solOp (hU := hU))

/-! ## G2: test classes in `H¹₀`, density of the range, injectivity of `S` -/

/-- The `Lp_locU` class of a continuous compactly supported function. -/
noncomputable def ccClass {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk g hgc.aestronglyMeasurable, fun C _hC hCU =>
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr
      ((hgc.memLp_of_hasCompactSupport hgs).mono_measure Measure.restrict_le_self)⟩

lemma ccClass_coe {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    (((ccClass (U := U) hgc hgs : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] g := AEEqFun.coeFn_mk _ _

lemma ccClass_memLp {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) {p : ℝ≥0∞} :
    MemLp (((ccClass (U := U) hgc hgs : Lp_locU d 1 U) :
      (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) :=
  (memLp_congr_ae (ccClass_coe hgc hgs)).mpr
    ((hgc.memLp_of_hasCompactSupport hgs).mono_measure Measure.restrict_le_self)

/-- A test-function class lies in `W^{1,2}(U)` (weak derivative = classical, G3b-ibp). -/
lemma ccClass_mem_WkpU {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    ccClass (U := U) hφ.2.2.continuous hφ.1 ∈ WkpU d 1 2 U hU := by
  refine ⟨ccClass_memLp hφ.2.2.continuous hφ.1, ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have h1 : nv = 1 := by
    have h2 : nv ≤ 1 := hn
    omega
  subst h1
  have hDCc := FderivCcinfty s hφ
  have hIs : IsWeakMultiDerivU U s (ccClass (U := U) hφ.2.2.continuous hφ.1)
      (ccClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ s
      (ccClass_coe hφ.2.2.continuous hφ.1) (ccClass_coe hDCc.2.2.continuous hDCc.1)
  refine ⟨⟨ccClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU s (ccClass (U := U) hφ.2.2.continuous hφ.1)
    ⟨ccClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩
    (ccClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  exact (memLp_congr_ae huniq).mpr (ccClass_memLp hDCc.2.2.continuous hDCc.1)

/-- A test function as an `H¹₀(U)` element. -/
noncomputable def Cc_inftyU.toH1U0 {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) : H1U0 d U hU :=
  ⟨⟨ccClass (U := U) hφ.2.2.continuous hφ.1, ccClass_mem_WkpU hφ⟩,
    subset_closure ⟨φ, hφ, AEEqFun.coeFn_mk _ _⟩⟩

/-- **G2 (density)**: an `L²(U)` function orthogonal to the `L²`-projection of every
`H¹₀(U)` element vanishes - du Bois-Reymond through the test-function classes.  This says
exactly that `ι(H¹₀)` is dense in `L²(U)`. -/
theorem eq_zero_of_inner_toL2_eq_zero {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U))
    (h : ∀ v : H1U0 d U hU, inner ℝ f (H1U0.toL2CLM v) = (0:ℝ)) : f = 0 := by
  have hfloc : ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ)) ∈ Lp_locU d 2 U := fun C _hC hCU =>
    (Lp.memLp f).mono_measure (Measure.restrict_mono hCU le_rfl)
  have hfli : LocallyIntegrableOn
      (⇑(f : (Fin d → ℝ) →ₘ[μU d U] ℝ)) U volume :=
    LplocLocallyIntegU d 2 (by norm_num) U hU hfloc
  have h0li : LocallyIntegrableOn
      (⇑((0 : (Fin d → ℝ) →ₘ[μU d U] ℝ))) U volume :=
    LplocLocallyIntegU d 2 (by norm_num) U hU (Submodule.zero_mem _)
  have hae : (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) =ᵐ[μU d U]
      (0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by
    refine IsOpen.ae_eq_of_integral_contDiff_smul_eq (hU := hU) (hf := hfli)
      (hg := h0li) ?_
    intro ψ hψ
    -- the zero side vanishes
    have hz : ∫ x, ψ x • ((0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x ∂volume
        = 0 := by
      have hz0 : ∀ᵐ x ∂volume, x ∈ U →
          ((0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x = 0 :=
        (ae_restrict_iff' hU.measurableSet).mp AEEqFun.coeFn_zero
      have hai : (fun x => ψ x •
          ((0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) x)
          =ᵐ[volume] 0 := by
        filter_upwards [hz0] with x hx
        by_cases hxU : x ∈ U
        · simp [hx hxU]
        · have hψ0 : ψ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem => hxU (hψ.2.1 hmem)
          simp [hψ0]
      rw [integral_congr_ae hai]
      simp
    rw [hz]
    -- the pairing with the test class
    have hpair := h (Cc_inftyU.toH1U0 (hU := hU) hψ)
    rw [L2.inner_def] at hpair
    have hcoe : ⇑(H1U0.toL2CLM (Cc_inftyU.toH1U0 (hU := hU) hψ)) =ᵐ[μU d U] ψ := by
      have h1 : ⇑(WkpU.toLp (Cc_inftyU.toH1U0 (hU := hU) hψ).val) =ᵐ[μU d U]
          ⇑((Cc_inftyU.toH1U0 (hU := hU) hψ).val.val.val) := (WkpU.memLp _).coeFn_toLp
      exact h1.trans (AEEqFun.coeFn_mk _ _)
    calc ∫ x, ψ x • (⇑(f : (Fin d → ℝ) →ₘ[μU d U] ℝ)) x ∂volume
        = ∫ x, ψ x • (⇑(f : (Fin d → ℝ) →ₘ[μU d U] ℝ)) x ∂μU d U :=
          (integral_muU_eq_volume_of_Cc hU hψ _).symm
      _ = 0 := by
          rw [← hpair]
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with t ht
          rw [RCLike.inner_apply, RCLike.conj_to_real, ht, smul_eq_mul]
  refine Lp.ext ?_
  refine hae.trans ?_
  exact AEEqFun.coeFn_zero.trans (Lp.coeFn_zero ℝ 2 (μU d U)).symm

/-- **G2 (injectivity)**: `S f = 0 → f = 0`.  `⟪S f, f⟫ = ‖R f‖²` forces `R f = 0`, so
`f` is orthogonal to the dense subspace `ι(H¹₀)`. -/
theorem solOpL2_injective {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (hf : solOpL2 (hU := hU) f = 0) : f = 0 := by
  have h1 : (inner ℝ (solOp (hU := hU) f) (solOp (hU := hU) f) : ℝ) = 0 := by
    rw [← solOpL2_inner, hf, inner_zero_left]
  have h2 : solOp (hU := hU) f = 0 := inner_self_eq_zero.mp h1
  refine eq_zero_of_inner_toL2_eq_zero (hU := hU) f fun v => ?_
  rw [← solOp_inner f v, h2, inner_zero_left]


