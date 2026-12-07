import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus

/-!
# Affine pullback of Sobolev functions; density of smooth functions in `H¹` of convex sets

* the pullback `u ↦ u ∘ A : W^{k,p}(U) → W^{k,p}(A⁻¹U)` along a diagonal affine map
  `A x = x₀ + (rᵢ xᵢ)ᵢ`, `rᵢ > 0`, with `Dˢ(u ∘ A) = (∏ⱼ r_{sⱼ}) (Dˢu) ∘ A`
  (`Sobolev.Affine.pullback`, `Sobolev.Affine.weakDeriv_pullback_ae'`), completing the
  `Sobolev.Affine` layer (`affMap`, `map_affMap_muU`, `iteratedFDeriv_comp_affMap`) of
  `Library/Domains/SmoothDomains.lean`;
* the `L²` continuity of dilations and homotheties
  (`Sobolev.ConvexDilation.tendsto_eLpNorm_comp_smul_sub`,
  `Sobolev.ConvexDilation.tendsto_eLpNorm_comp_homothety_sub_of_subset`) and the convex geometry
  `(1 − λ) z₀ + λ closure U ⊆ U` (`Sobolev.ConvexDilation.homothety_closure_mem_of_convex`);
* globally smooth functions are dense in `H¹` of a bounded convex open set
  (`dense_smooth_of_convex`).

Adapted from `PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean` and
`PDE/FunctionSpaces/SobolevSpace/SmoothDensityConvex.lean`.
-/

namespace Library

/-! ## L75: Affine pullback of `W^{k,p}(U)`, `L²` continuity of dilations, density of smooth functions in `H¹` of convex sets -/

section
open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev.Affine

variable {d : ℕ+}


/-- `affInv x₀ r` is of differentiability order `n`. -/
theorem contDiff_affInv (x₀ r : Fin d → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (affInv x₀ r) :=
  (affLin _).contDiff.comp (contDiff_id.sub contDiff_const)

/-- `A⁻¹` maps `V = A⁻¹(U)` back onto `U`: `(A⁻¹)⁻¹(V) = U`. -/
theorem preimage_affInv {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) {U V : Set (Fin d → ℝ)}
    (hVeq : affMap x₀ r ⁻¹' U = V) : affInv x₀ r ⁻¹' V = U := by
  rw [← hVeq]
  ext y
  simp [affMap_affInv hr]

/-- If `∀ i, 0 < r i`, then `ENNReal.ofReal (∏ i, r i)⁻¹` is nonzero. -/
theorem ofReal_prod_inv_ne_zero {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    ENNReal.ofReal (∏ i, r i)⁻¹ ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact inv_pos.mpr (prod_pos_of_pos hr)

/-! ## Transport of a.e. statements, measurability, `L^p` norms and integrals -/

variable {x₀ r : Fin d → ℝ} {U V : Set (Fin d → ℝ)}

/-- Assume `∀ i, 0 < r i`, `U` is measurable, `affMap x₀ r ⁻¹' U = V`, and `g` is almost
everywhere strongly measurable with respect to `μU d U`. Then `g` is almost everywhere strongly
measurable with respect to `Measure.map (affMap x₀ r) (μU d V)`. -/
theorem aestronglyMeasurable_map (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    AEStronglyMeasurable g (Measure.map (affMap x₀ r) (μU d V)) := by
  rw [map_affMap_muU x₀ hr hU hVeq]
  exact hg.smul_measure _

/-- Assume `∀ i, 0 < r i`, `U` is measurable, `affMap x₀ r ⁻¹' U = V`, and `g` is almost
everywhere strongly measurable with respect to `μU d U`. Then `g ∘ affMap x₀ r` is almost
everywhere strongly measurable with respect to `μU d V`. -/
theorem aestronglyMeasurable_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    AEStronglyMeasurable (g ∘ affMap x₀ r) (μU d V) :=
  (aestronglyMeasurable_map hr hU hVeq hg).comp_aemeasurable
    (measurable_affMap x₀ r).aemeasurable

/-- **`L^p` scaling**: `‖g ∘ A‖_{L^p(V)} = (∏ᵢ rᵢ)^{-1/p} ‖g‖_{L^p(U)}`. -/
theorem eLpNorm_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U))
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ affMap x₀ r) p (μU d V)
      = ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / p).toReal * eLpNorm g p (μU d U) := by
  rw [← eLpNorm_map_measure (aestronglyMeasurable_map hr hU hVeq hg)
    (measurable_affMap x₀ r).aemeasurable, map_affMap_muU x₀ hr hU hVeq,
    eLpNorm_smul_measure_of_ne_zero (ofReal_prod_inv_ne_zero hr), smul_eq_mul]

/-- Assume `∀ i, 0 < r i`, `U` is measurable, `affMap x₀ r ⁻¹' U = V`, and `g` belongs to $L^{p}$
with respect to `μU d U`. Then `g ∘ affMap x₀ r` belongs to $L^{p}$ with respect to `μU d V`. -/
theorem memLp_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} {p : ℝ≥0∞} (hg : MemLp g p (μU d U)) :
    MemLp (g ∘ affMap x₀ r) p (μU d V) := by
  have hg' : MemLp g p (Measure.map (affMap x₀ r) (μU d V)) := by
    rw [map_affMap_muU x₀ hr hU hVeq]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact hg'.comp_of_map (measurable_affMap x₀ r).aemeasurable

/-- **Change of variables**: `∫_V g(Ax) dx = (∏ᵢ rᵢ)⁻¹ ∫_U g(y) dy`. -/
theorem integral_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    ∫ x, g (affMap x₀ r x) ∂(μU d V) = (∏ i, r i)⁻¹ * ∫ y, g y ∂(μU d U) := by
  rw [← integral_map (measurable_affMap x₀ r).aemeasurable (aestronglyMeasurable_map hr hU hVeq hg),
    map_affMap_muU x₀ hr hU hVeq, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (prod_pos_of_pos hr).le)]


/-! ## Pullback of `L¹_loc` classes -/

/-- The pullback `f ∘ A ∈ L¹_loc(V)` of `f ∈ L¹_loc(U)`, `V = A⁻¹(U)`. -/
noncomputable def pullbackClass (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) (f : Lp_locU d 1 U) : Lp_locU d 1 V :=
  ⟨AEEqFun.mk ((f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r)
      (aestronglyMeasurable_comp_affMap hr hU.measurableSet hVeq
        (f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable), by
    intro C hC hCV
    have hAC : IsCompact (affMap x₀ r '' C) := hC.image (continuous_affMap x₀ r)
    have hACU : affMap x₀ r '' C ⊆ U := by
      rw [image_subset_iff, hVeq]; exact hCV
    have hpre : affMap x₀ r ⁻¹' (affMap x₀ r '' C) = C :=
      preimage_image_eq C (injective_affMap fun i => (hr i).ne')
    have h1 : MemLp ((f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r) 1 (μU d C) :=
      memLp_comp_affMap hr hAC.isClosed.measurableSet hpre (f.2 _ hAC hACU)
    refine (memLp_congr_ae ?_).mpr h1
    exact ae_mono (Measure.restrict_mono hCV le_rfl) (AEEqFun.coeFn_mk _ _)⟩

/-- Assume `∀ i, 0 < r i`, `U` is open, and `affMap x₀ r ⁻¹' U = V`. Then `((pullbackClass hr hU
hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)` agrees with `(f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r`
almost everywhere with respect to `μU d V`. -/
theorem pullbackClass_coe (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) (f : Lp_locU d 1 U) :
    ((pullbackClass hr hU hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] (f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r :=
  AEEqFun.coeFn_mk _ _

/-! ## Test functions pull back to test functions
Reuse rationale: ported reference infrastructure (affine invariance of `W^{k,p}`, `PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean`) needed for the density of smooth functions in `H¹` of convex sets; stays in Contrib unless promotion finds independent use. -/

/-- Assume `∀ i, 0 < r i`, `affMap x₀ r ⁻¹' U = V`, and `ψ ∈ Cc_inftyU d V`. Then `ψ ∘ affInv x₀
r` belongs to `Cc_inftyU d U`. -/
theorem comp_affInv_mem_Cc_inftyU (hr : ∀ i, 0 < r i) (hVeq : affMap x₀ r ⁻¹' U = V)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d V) : ψ ∘ affInv x₀ r ∈ Cc_inftyU d U := by
  have hr' : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
  refine ⟨hψ.1.comp_homeomorph (affHomeo x₀ hr').symm, ?_, hψ.2.2.comp (contDiff_affInv x₀ r)⟩
  intro y hy
  have hy' : y ∈ (affHomeo x₀ hr').symm ⁻¹' tsupport ψ := by
    rw [tsupport, Homeomorph.preimage_closure, ← Function.support_comp_eq_preimage]
    exact hy
  rw [← preimage_affInv hr' hVeq]
  exact hψ.2.1 hy'

/-! ## Weak derivatives pull back -/

/-- **Weak derivatives commute with affine pullback**: if `Df = D^s f` weakly on `U`, then
`(∏ⱼ r_{sⱼ}) Df ∘ A = D^s (f ∘ A)` weakly on `V = A⁻¹(U)`. -/
theorem isWeakMultiDerivU_pullbackClass (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {n : ℕ} (s : Fin n → Fin d)
    {f Df : Lp_locU d 1 U} (h : IsWeakMultiDerivU U s f Df) :
    IsWeakMultiDerivU V s (pullbackClass hr hU hVeq f)
      ((∏ j, r (s j)) • pullbackClass hr hU hVeq Df) := by
  intro ψ hψ
  have hr' : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
  set c : ℝ := ∏ j, r (s j) with hc
  set φ : (Fin d → ℝ) → ℝ := ψ ∘ affInv x₀ r with hφdef
  have hφ : φ ∈ Cc_inftyU d U := comp_affInv_mem_Cc_inftyU hr hVeq hψ
  have hψeq : ψ = φ ∘ affMap x₀ r := by
    funext x; simp only [hφdef, Function.comp_apply, affInv_affMap hr']
  have hD : ∀ x, iteratedFDeriv ℝ n ψ x (unitSeq s)
      = c • iteratedFDeriv ℝ n φ (affMap x₀ r x) (unitSeq s) := by
    intro x
    conv_lhs => rw [hψeq]
    exact iteratedFDeriv_comp_affMap (hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)) x s
  have hφc : Continuous fun y => iteratedFDeriv ℝ n φ y (unitSeq s) :=
    (FderivCcinfty s hφ).2.2.continuous
  have hm1 : AEStronglyMeasurable
      (fun y => (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n φ y (unitSeq s)) (μU d U) :=
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable.smul hφc.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun y => φ y • (Df : (Fin d → ℝ) → ℝ) y) (μU d U) :=
    hφ.2.2.continuous.aestronglyMeasurable.smul
      (Df : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable
  have hL : ∫ x, ((pullbackClass hr hU hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) x •
        iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d V)
      = c * ((∏ i, r i)⁻¹ * ∫ y, (f : (Fin d → ℝ) → ℝ) y •
          iteratedFDeriv ℝ n φ y (unitSeq s) ∂(μU d U)) := by
    rw [← integral_comp_affMap hr hU.measurableSet hVeq hm1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [pullbackClass_coe hr hU hVeq f] with x hx
    rw [hx, hD x]
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have hsm : (((c • pullbackClass hr hU hVeq Df : Lp_locU d 1 V) : (Fin d → ℝ) →ₘ[μU d V] ℝ) :
        (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] c • ((pullbackClass hr hU hVeq Df : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) :=
    AEEqFun.coeFn_smul c _
  have hR : ∫ x, ψ x • (((c • pullbackClass hr hU hVeq Df : Lp_locU d 1 V) :
        (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ) x ∂(μU d V)
      = c * ((∏ i, r i)⁻¹ * ∫ y, φ y • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U)) := by
    rw [← integral_comp_affMap hr hU.measurableSet hVeq hm2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hsm, pullbackClass_coe hr hU hVeq Df] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2]
    simp only [hφdef, Function.comp_apply, affInv_affMap hr', smul_eq_mul]
    ring
  rw [hL, hR, h φ hφ]
  simp only [smul_eq_mul]
  ring

/-! ## The pullback on `W^{k,p}` -/

/-- **Affine pullback** `u ↦ u ∘ A : W^{k,p}(U) → W^{k,p}(V)`, `V = A⁻¹(U)`. -/
noncomputable def pullback (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) {k : ℕ} {p : ℝ≥0∞} (u : WkpU d k p U hU) :
    WkpU d k p V hV :=
  ⟨pullbackClass hr hU hVeq u.val, by
    refine ⟨?_, fun n hn s => ?_⟩
    · exact (memLp_congr_ae (pullbackClass_coe hr hU hVeq u.val)).mpr
        (memLp_comp_affMap hr hU.measurableSet hVeq (WkpU.memLp u))
    · have hIs := isWeakMultiDerivU_pullbackClass hr hU hVeq s
        (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
      refine ⟨⟨_, hIs⟩, ?_⟩
      have huniq := WeakmultiderivU_unique hV s (pullbackClass hr hU hVeq u.val) ⟨_, hIs⟩ _ hIs
      refine (memLp_congr_ae huniq).mpr ?_
      have hsm : ((((∏ j, r (s j)) • pullbackClass hr hU hVeq
            (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
            (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
          =ᵐ[μU d V] (∏ j, r (s j)) • ((pullbackClass hr hU hVeq
            (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
            (Fin d → ℝ) → ℝ) :=
        AEEqFun.coeFn_smul _ _
      refine (memLp_congr_ae hsm).mpr ?_
      exact ((memLp_congr_ae (pullbackClass_coe hr hU hVeq _)).mpr
        (memLp_comp_affMap hr hU.measurableSet hVeq (WkpU.weakDeriv_memLp u n hn s))).const_smul _⟩

variable {k : ℕ} {p : ℝ≥0∞}

/-- `D^s(u ∘ A) = (∏ⱼ r_{sⱼ}) (D^s u) ∘ A` a.e. -/
theorem weakDeriv_pullback_ae (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    (WkpU.weakDeriv (pullback hr hU hV hVeq u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] (∏ j, r (s j)) •
        ((WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r) := by
  have hIs := isWeakMultiDerivU_pullbackClass hr hU hVeq s
    (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
  have huniq := WeakmultiderivU_unique hV s (pullbackClass hr hU hVeq u.val)
    (WkpU.hasWeakDeriv (pullback hr hU hV hVeq u) n hn s) _ hIs
  have hsm : ((((∏ j, r (s j)) • pullbackClass hr hU hVeq
        (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
        (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] (∏ j, r (s j)) • ((pullbackClass hr hU hVeq
        (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
        (Fin d → ℝ) → ℝ) :=
    AEEqFun.coeFn_smul _ _
  have h4 := (pullbackClass_coe hr hU hVeq
    (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s))).const_smul (∏ j, r (s j))
  exact (huniq.trans hsm).trans h4


end Sobolev.Affine

end

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal ContDiff

namespace Sobolev.ConvexDilation

variable {d : ℕ+}

/-! ### Uniform convergence `g(λx) → g(x)` for continuous compactly supported `g` -/

/-! ### `L²` continuity of dilations and homotheties -/

/-! ### The homothety approximant -/

variable {V : Set (Fin d → ℝ)}


end Sobolev.ConvexDilation

end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {d : ℕ+}

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ+}

end

end Library

namespace Library

/-! ### Anisotropic diagonal dilations `x ↦ affLin r x` with nonzero factors on plain functions -/

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev.Affine

variable {d : ℕ+} {F : Type*} [NormedAddCommGroup F]

variable [NormedSpace ℝ F]

end Sobolev.Affine

end

end Library
