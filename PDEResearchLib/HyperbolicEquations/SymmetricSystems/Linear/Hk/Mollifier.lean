import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Friedrichs
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Multiplier
import PDEResearchLib.Toolkit.Calculus.Cutoffs.EuclideanBallSmoothCutoff
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Mollification and cutoff on unweighted `Hᵏ`

On `Hk n m k` (unweighted `Hᵏ(ℝⁿ; ℂᵐ)`):

* `moll k ε` — convolution `ρ_ε ⋆[lsmul ℝ ℝ, volume] u` with the mollifier
  `ρ_ε = (PDEResLib.bumpOfRadius (Sp n) ε).normed volume` of radius `ε > 0`: norm `≤ 1`,
  self-adjoint, maps test functions to test functions, `moll k ε u → u` as `ε → 0⁺`, and gains a
  derivative (`exists_moll_up`); its `L²` representative is `ρ_ε ⋆ u`;
* `cutoffFn R = χ(x / R)`-type cutoffs (`= 1` on `‖x‖ ≤ R`, `= 0` on `‖x‖ ≥ 2R`,
  `‖Dʲ χ_R‖ ≤ Cⱼ R^{−j}`), and `cutMul k R` — multiplication by `χ_R` on `Hᵏ`
  (`PDEResLib.WeightedWkpSpace.smulCLM`): uniformly bounded for `R ≥ 1` and `cutMul k R u → u` as
  `R → ∞`.

Mollifiers commute with derivatives and, being even with total mass `1`, are self-adjoint
contractions on every `Hᵏ` (Young's inequality on each derivative). Operators bounded on test
functions are extended by continuity (`WeightedWkpSpace.extendOfTestFunction`). Reused: the
mollification framework `Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification` and Mathlib's
convolution calculus.
-/

open MeasureTheory Filter Topology TopologicalSpace Distributions PDEResLib
  PDEResLib.WeightedWkpSpace
open ContinuousLinearMap (lsmul)
open PDEResLib (bumpOfRadius)
open scoped InnerProductSpace ContDiff Convolution

noncomputable section

namespace HyperbolicEquations

/-- The tuple `(e_{i 0}, …, e_{i (r-1)})` of coordinate vectors. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single (i l) (1 : ℝ)

variable {n m : ℕ}

namespace HkMollAux

/-! ### Unweighted norms and inner products of test functions -/

/-- The squared Sobolev norm of a test function is the sum of the integrals of the squared norms
of its coordinate derivatives through order `k`. -/
theorem norm_ofTest_sq_eq (k : ℕ) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ‖(ofTestFunction U : Hk n m k)‖ ^ 2 = ∑ j ∈ Finset.range (k + 1), ∑ i : Fin j → Fin n,
      ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]‖ ^ 2 := by
  rw [norm_sq_ofTestFunction_eq_hkNormSq, hkNormSq]
  simp only [ContinuousWeight.one_apply, one_mul]

/-- The Sobolev inner product of two test functions is the sum of the integrated inner products of
their corresponding coordinate derivatives through order `k`. -/
theorem inner_ofTest_eq (k : ℕ) (U V : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪(ofTestFunction U : Hk n m k), ofTestFunction V⟫_ℂ =
      ∑ j ∈ Finset.range (k + 1), ∑ i : Fin j → Fin n,
        ∫ x, ⟪iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i],
          iteratedFDeriv ℝ j (V : Sp n → St m) x 𝐞[i]⟫_ℂ := by
  rw [inner_ofTestFunction_eq_hkInner, hkInner]
  simp only [ContinuousWeight.one_apply, Complex.ofReal_one, one_mul]

/-- If `j ≤ k`, then `∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]‖ ^ 2` is bounded above by
the squared norm of `(ofTestFunction U : Hk n m k)`. -/
theorem integral_sq_le_norm_sq {k j : ℕ} (hj : j ≤ k) (i : Fin j → Fin n)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]‖ ^ 2 ≤
      ‖(ofTestFunction U : Hk n m k)‖ ^ 2 := by
  rw [norm_ofTest_sq_eq]
  have hnn : ∀ j' (i' : Fin j' → Fin n),
      0 ≤ ∫ x, ‖iteratedFDeriv ℝ j' (U : Sp n → St m) x 𝐞[i']‖ ^ 2 :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  calc ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]‖ ^ 2
      ≤ ∑ i' : Fin j → Fin n, ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i']‖ ^ 2 :=
        Finset.single_le_sum (s := Finset.univ) (f := fun i' : Fin j → Fin n =>
          ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i']‖ ^ 2)
          (fun i' _ => hnn j i') (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun j : ℕ =>
          ∑ i' : Fin j → Fin n, ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i']‖ ^ 2)
          (fun j' _ => Finset.sum_nonneg fun i' _ => hnn j' i') (Finset.mem_range.2 (by omega))

/-- The number of terms `Σ_{j ≤ k} nʲ` in the `Hᵏ` norm. -/
def nTerms (n k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), ∑ _i : Fin j → Fin n, (1 : ℝ)

/-- `nTerms n k` is nonnegative. -/
theorem nTerms_nonneg (n k : ℕ) : 0 ≤ nTerms n k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

/-- A termwise bound `∫ ‖∂ᵢF‖² ≤ C ‖U‖²_{Hᵏ}` (`|i| ≤ k'`) bounds `‖F‖_{H^{k'}}`. -/
theorem norm_ofTest_le_of_forall {k k' : ℕ} {F U : 𝓓((⊤ : Opens (Sp n)), St m)} {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ j, j ≤ k' → ∀ i : Fin j → Fin n,
      ∫ x, ‖iteratedFDeriv ℝ j (F : Sp n → St m) x 𝐞[i]‖ ^ 2 ≤
        C * ‖(ofTestFunction U : Hk n m k)‖ ^ 2) :
    ‖(ofTestFunction F : Hk n m k')‖ ≤
      Real.sqrt (nTerms n k' * C) * ‖(ofTestFunction U : Hk n m k)‖ := by
  have h2 : ‖(ofTestFunction F : Hk n m k')‖ ^ 2 ≤
      nTerms n k' * C * ‖(ofTestFunction U : Hk n m k)‖ ^ 2 := by
    rw [norm_ofTest_sq_eq, nTerms, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_mul]
    exact h j (by have := Finset.mem_range.1 hj; omega) i
  have h0 := nTerms_nonneg n k'
  rw [← Real.sqrt_sq (norm_nonneg (ofTestFunction F : Hk n m k')),
    ← Real.sqrt_sq (norm_nonneg (ofTestFunction U : Hk n m k)), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h2

/-! ### Operators defined on test functions -/

/-- A linear map on test functions, bounded `Hᵏ → H^{k'}`. -/
def IsBdd (k k' : ℕ) (T : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m)) :
    Prop :=
  ∃ C, ∀ U, ‖(ofTestFunction (T U) : Hk n m k')‖ ≤ C * ‖(ofTestFunction U : Hk n m k)‖

/-- The extension of `T` to `Hᵏ → H^{k'}`. -/
def testOp (k k' : ℕ) (T : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m)) :
    Hk n m k →L[ℂ] Hk n m k' :=
  extendOfTestFunction ℂ
    (testFunctionToWeightedWkpSpace ℂ volume (ContinuousWeight.one ⊤) 2 k' (St m) ∘ₗ T)

/-- If `IsBdd k k' T`, then `testOp k k' T (ofTestFunction U)` equals `ofTestFunction (T U)`. -/
theorem testOp_ofTest {k k' : ℕ} (T : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m))
    (h : IsBdd k k' T) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    testOp k k' T (ofTestFunction U) = ofTestFunction (T U) :=
  extendOfTestFunction_ofTestFunction ENNReal.ofNat_ne_top
    (by obtain ⟨C, hC⟩ := h; exact ⟨C, hC⟩) U

/-- If `0 ≤ C` and `∀ U, ‖(ofTestFunction (T U) : Hk n m k')‖ ≤ C * ‖(ofTestFunction U : Hk n m
k)‖`, then the norm of `testOp k k' T` is bounded above by `C`. -/
theorem norm_testOp_le {k k' : ℕ}
    (T : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ U, ‖(ofTestFunction (T U) : Hk n m k')‖ ≤ C * ‖(ofTestFunction U : Hk n m k)‖) :
    ‖testOp k k' T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun u =>
    norm_extendOfTestFunction_apply_le ENNReal.ofNat_ne_top hb u

/-- Pointwise convergence on a dense range plus a uniform bound gives pointwise convergence. -/
theorem tendsto_of_denseRange {E β ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ι} {T : ι → E →L[ℂ] E} {C : ℝ} (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) {f : β → E}
    (hf : DenseRange f) (h : ∀ b, Tendsto (fun i => T i (f b)) l (𝓝 (f b))) (x : E) :
    Tendsto (fun i => T i x) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set η := δ / (2 * (|C| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨b, hb⟩ := hf.exists_dist_lt x hη0
  filter_upwards [hT, Metric.tendsto_nhds.1 (h b) (δ / 2) (by positivity)] with i hi hib
  have h2 : dist (T i x) (T i (f b)) ≤ |C| * η := by
    rw [dist_eq_norm, ← map_sub]
    refine ((T i).le_opNorm _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul (hi.trans (le_abs_self C)) hb.le dist_nonneg (abs_nonneg C)
  have h3 : dist (f b) x < η := by rw [dist_comm]; exact hb
  have h4 : (|C| + 1) * η = δ / 2 := by
    rw [hη]; field_simp
  linarith [dist_triangle4 (T i x) (T i (f b)) (f b) x]

/-! ### Convolution against a real kernel -/

variable {κ : Sp n → ℝ}

/-- Convolution against a real kernel commutes with complex scalars. -/
theorem convolution_lsmul_complex_smul (c : ℂ) (f : Sp n → St m) :
    κ ⋆[lsmul ℝ ℝ, volume] (c • f) = c • (κ ⋆[lsmul ℝ ℝ, volume] f) := by
  funext x
  simp only [convolution_def, Pi.smul_apply, ContinuousLinearMap.lsmul_apply]
  rw [← integral_smul]
  congr 1
  funext y
  exact smul_comm _ _ _

/-- Convolution with a smooth compactly supported kernel, on test functions. -/
def convT (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) :
    𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) where
  toFun U := ⟨κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m),
    hκc.contDiff_convolution_left _ (n := ⊤) hκ U.continuous.locallyIntegrable,
    hκc.convolution _ U.hasCompactSupport, by simp⟩
  map_add' U V := TestFunction.ext fun x => congrFun ((hκc.convolutionExists_left _ hκ.continuous
    U.continuous.locallyIntegrable).distrib_add
      (hκc.convolutionExists_left _ hκ.continuous V.continuous.locallyIntegrable)) x
  map_smul' c U := TestFunction.ext fun x =>
    congrFun (convolution_lsmul_complex_smul c (U : Sp n → St m)) x

/-- If `κ` is smooth and `κ` has compact support, then `(convT hκ hκc U : Sp n → St m)` equals `κ
⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)`. -/
@[simp]
theorem coe_convT (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    (convT hκ hκc U : Sp n → St m) = κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m) :=
  rfl

/-- The derivatives fall on the function: `∂ᵢ(κ ⋆ U) = κ ⋆ ∂ᵢU`. -/
theorem iteratedFDeriv_convolution_apply (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) {j : ℕ}
    (i : Fin j → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)) (x : Sp n) :
    iteratedFDeriv ℝ j (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x 𝐞[i] =
      (κ ⋆[lsmul ℝ ℝ, volume] fun y => iteratedFDeriv ℝ j (U : Sp n → St m) y 𝐞[i]) x := by
  have hκl : LocallyIntegrable κ volume := hκ.continuous.locallyIntegrable
  induction j generalizing x with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ j ih =>
    rw [← Fin.cons_self_tail i]
    have hf : ContDiff ℝ ∞ fun y => iteratedFDeriv ℝ j (U : Sp n → St m) y 𝐞[Fin.tail i] :=
      contDiff_iteratedFDeriv_apply U.contDiff j _
    have hfc : HasCompactSupport fun y => iteratedFDeriv ℝ j (U : Sp n → St m) y 𝐞[Fin.tail i] :=
      hasCompactSupport_iteratedFDeriv_apply U.hasCompactSupport j _
    have hcv : ContDiff ℝ ∞ (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) :=
      hκc.contDiff_convolution_left _ (n := ⊤) hκ U.continuous.locallyIntegrable
    rw [iteratedFDeriv_cons_apply ((hcv.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)) x), pd]
    rw [show (fun y => iteratedFDeriv ℝ j (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) y
        𝐞[Fin.tail i]) = κ ⋆[lsmul ℝ ℝ, volume]
          fun y => iteratedFDeriv ℝ j (U : Sp n → St m) y 𝐞[Fin.tail i] from funext (ih _),
      (hfc.hasFDerivAt_convolution_right _ hκl (hf.of_le (by simp)) x).fderiv,
      convolution_precompR_apply _ hκl (hfc.fderiv ℝ) (hf.continuous_fderiv (by simp))]
    congr 1
    funext y
    rw [iteratedFDeriv_cons_apply ((U.contDiff.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)) y)]
    rfl

/-- If `κ` is smooth and `κ` has compact support, then `iteratedFDeriv ℝ (j + 1) (κ ⋆[lsmul ℝ ℝ,
volume] (U : Sp n → St m)) x 𝐞[(Fin.cons a i : Fin (j + 1) → Fin n)]` equals `((fun z => fderiv ℝ
κ z (EuclideanSpace.single a 1)) ⋆[lsmul ℝ ℝ, volume] fun y => iteratedFDeriv ℝ j (U : Sp n → St
m) y 𝐞[i]) x`. -/
theorem iteratedFDeriv_cons_convolution_apply (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (a : Fin n) {j : ℕ} (i : Fin j → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)) (x : Sp n) :
    iteratedFDeriv ℝ (j + 1) (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x
        𝐞[(Fin.cons a i : Fin (j + 1) → Fin n)] =
      ((fun z => fderiv ℝ κ z (EuclideanSpace.single a 1)) ⋆[lsmul ℝ ℝ, volume]
        fun y => iteratedFDeriv ℝ j (U : Sp n → St m) y 𝐞[i]) x := by
  have hcv : ContDiff ℝ ∞ (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) :=
    hκc.contDiff_convolution_left _ (n := ⊤) hκ U.continuous.locallyIntegrable
  rw [iteratedFDeriv_cons_apply ((hcv.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)) x), pd,
    show (fun y => iteratedFDeriv ℝ j (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) y 𝐞[i]) =
      κ ⋆[lsmul ℝ ℝ, volume] fun y => iteratedFDeriv ℝ j (U : Sp n → St m) y 𝐞[i] from
      funext (iteratedFDeriv_convolution_apply hκ hκc i U),
    PDEResLib.fderiv_convolution_lsmul_apply_of_hasCompactSupport (hκ.of_le (by simp)) hκc
      (continuous_iteratedFDeriv_apply (contDiff_infty.1 U.contDiff j) _).locallyIntegrable]

/-- Assume `κ` is continuous, `κ` has compact support, `g` is continuous, and `g` has compact
support. Then `∫ x, ‖(κ ⋆[lsmul ℝ ℝ, volume] g) x‖ ^ 2` is bounded above by `(∫ z, |κ z|) ^ 2 * ∫
x, ‖g x‖ ^ 2`. -/
theorem integral_sq_convolution_le (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    {g : Sp n → St m} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, ‖(κ ⋆[lsmul ℝ ℝ, volume] g) x‖ ^ 2 ≤ (∫ z, |κ z|) ^ 2 * ∫ x, ‖g x‖ ^ 2 := by
  have hm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hcm : MemLp (κ ⋆[lsmul ℝ ℝ, volume] g) 2 volume :=
    (hκc.continuous_convolution_left _ hκ hg.locallyIntegrable).memLp_of_hasCompactSupport
      (hκc.convolution _ hgc)
  have hA : 0 ≤ ∫ x, ‖(κ ⋆[lsmul ℝ ℝ, volume] g) x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hI : 0 ≤ ∫ z, |κ z| := integral_nonneg fun _ => abs_nonneg _
  have h := PDEResLib.eLpNorm_convolution_lsmul_le hκ.aestronglyMeasurable hm.1 one_le_two
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hκ.integrable_of_hasCompactSupport hκc)] at h
  simp only [Real.norm_eq_abs] at h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hcm,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hm] at h2
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at this

/-- Symmetry of convolution with an even kernel. -/
theorem integral_inner_convolution_comm (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (heven : ∀ z, κ (-z) = κ z) {f g : Sp n → St m} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, ⟪(κ ⋆[lsmul ℝ ℝ, volume] f) x, g x⟫_ℂ = ∫ x, ⟪f x, (κ ⋆[lsmul ℝ ℝ, volume] g) x⟫_ℂ := by
  have hsm : ∀ (r : ℝ) (a b : St m), ⟪r • a, b⟫_ℂ = ⟪a, r • b⟫_ℂ := fun r a b => by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_real_left, inner_smul_real_right]
  set G : Sp n → Sp n → ℂ := fun x y => ⟪f y, κ (x - y) • g x⟫_ℂ with hGdef
  have hG : Integrable (Function.uncurry G) ((volume : Measure (Sp n)).prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hf.comp continuous_snd).inner
        (((hκ.comp (continuous_fst.sub continuous_snd))).smul (hg.comp continuous_fst))
    · refine HasCompactSupport.intro (hgc.isCompact.prod hfc.isCompact) ?_
      rintro ⟨x, y⟩ hp
      simp only [Set.mem_prod, not_and_or] at hp
      rcases hp with h | h
      · simp [Function.uncurry, hGdef, image_eq_zero_of_notMem_tsupport h]
      · simp [Function.uncurry, hGdef, image_eq_zero_of_notMem_tsupport h]
  have hL : ∀ x, ⟪(κ ⋆[lsmul ℝ ℝ, volume] f) x, g x⟫_ℂ = ∫ y, G x y := fun x => by
    rw [← inner_conj_symm, (hκc.convolutionExists_left _ hκ hf.locallyIntegrable
      x).inner_convolution_lsmul_eq_integral_comp_sub, ← integral_conj]
    congr 1
    funext y
    rw [inner_conj_symm]
  have hR : ∀ x, ⟪f x, (κ ⋆[lsmul ℝ ℝ, volume] g) x⟫_ℂ = ∫ y, G y x := fun x => by
    rw [(hκc.convolutionExists_left _ hκ hg.locallyIntegrable
      x).inner_convolution_lsmul_eq_integral_comp_sub]
    congr 1
    funext y
    rw [hGdef, ← neg_sub y x, heven, hsm]
  simp only [hL, hR]
  exact integral_integral_swap hG

/-! ### The mollifier -/

/-- Mollification on test functions. -/
def mollT {ε : ℝ} (_hε : 0 < ε) :
    𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) :=
  convT (κ := (bumpOfRadius (Sp n) ε).normed volume)
    ((bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤))
    (bumpOfRadius (Sp n) ε).hasCompactSupport_normed

/-- If `0 < ε`, then `((mollT hε U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m)` equals
`(bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)`. -/
theorem mollT_coe {ε : ℝ} (hε : 0 < ε) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ((mollT hε U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) =
      (bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m) := rfl

/-- If `0 < ε`, then `∫ x, ‖iteratedFDeriv ℝ j ((mollT hε U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n
→ St m) x 𝐞[i]‖ ^ 2` is bounded above by `∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]‖ ^ 2`.
-/
theorem integral_sq_iteratedFDeriv_mollT_le {ε : ℝ} (hε : 0 < ε) {j : ℕ} (i : Fin j → Fin n)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, ‖iteratedFDeriv ℝ j ((mollT hε U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) x
        𝐞[i]‖ ^ 2 ≤ ∫ x, ‖iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]‖ ^ 2 := by
  rw [mollT_coe]
  set φ := bumpOfRadius (Sp n) ε
  simp_rw [iteratedFDeriv_convolution_apply (φ.contDiff_normed (n := ⊤))
    φ.hasCompactSupport_normed]
  refine (integral_sq_convolution_le φ.continuous_normed φ.hasCompactSupport_normed
    (continuous_iteratedFDeriv_apply (contDiff_infty.1 U.contDiff j) _)
    (hasCompactSupport_iteratedFDeriv_apply U.hasCompactSupport j _)).trans ?_
  simp_rw [abs_of_nonneg (φ.nonneg_normed _)]
  rw [φ.integral_normed, one_pow, one_mul]

/-- If `0 < ε`, then the norm of `(ofTestFunction (mollT hε U) : Hk n m k)` is bounded above by `1
* ‖(ofTestFunction U : Hk n m k)‖`. -/
theorem norm_mollT_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ‖(ofTestFunction (mollT hε U) : Hk n m k)‖ ≤ 1 * ‖(ofTestFunction U : Hk n m k)‖ := by
  rw [one_mul]
  have h : ‖(ofTestFunction (mollT hε U) : Hk n m k)‖ ^ 2 ≤
      ‖(ofTestFunction U : Hk n m k)‖ ^ 2 := by
    rw [norm_ofTest_sq_eq, norm_ofTest_sq_eq]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      integral_sq_iteratedFDeriv_mollT_le hε i U
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The mollifier acts boundedly on the Sobolev space at fixed integer order. -/
theorem isBdd_mollT (k : ℕ) {ε : ℝ} (hε : 0 < ε) : IsBdd (n := n) (m := m) k k (mollT hε) :=
  ⟨1, norm_mollT_le k hε⟩

end HkMollAux

open HkMollAux

/-- Mollification on `Hᵏ`. -/
def moll (k : ℕ) (ε : ℝ) : Hk n m k →L[ℂ] Hk n m k :=
  if hε : 0 < ε then testOp k k (mollT hε) else ContinuousLinearMap.id ℂ _

/-- If `0 < ε`, then `(moll k ε : Hk n m k →L[ℂ] Hk n m k)` equals `testOp k k (mollT hε)`. -/
theorem HkMollAux.moll_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (moll k ε : Hk n m k →L[ℂ] Hk n m k) = testOp k k (mollT hε) :=
  dif_pos hε

/-- If `0 < ε`, then there exists `V : 𝓓((⊤ : Opens (Sp n)), St m)` such that `(V : Sp n → St m)`
equals `(bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)` and `moll k
ε (ofTestFunction U : Hk n m k)` equals `ofTestFunction V`. -/
theorem moll_ofTest (k : ℕ) {ε : ℝ} (hε : 0 < ε) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∃ V : 𝓓((⊤ : Opens (Sp n)), St m), (V : Sp n → St m) =
        (bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m) ∧
      moll k ε (ofTestFunction U : Hk n m k) = ofTestFunction V :=
  ⟨mollT hε U, rfl, by rw [moll_eq k hε, testOp_ofTest _ (isBdd_mollT k hε)]⟩

/-- If `0 < ε`, then the norm of `(moll k ε : Hk n m k →L[ℂ] Hk n m k)` is bounded above by `1`.
-/
theorem norm_moll_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ‖(moll k ε : Hk n m k →L[ℂ] Hk n m k)‖ ≤ 1 := by
  rw [moll_eq k hε]
  exact norm_testOp_le _ zero_le_one (norm_mollT_le k hε)

/-- If `0 < ε`, then `⟪moll k ε u, v⟫_ℂ` equals `⟪u, moll k ε v⟫_ℂ`. -/
theorem inner_moll (k : ℕ) {ε : ℝ} (hε : 0 < ε) (u v : Hk n m k) :
    ⟪moll k ε u, v⟫_ℂ = ⟪u, moll k ε v⟫_ℂ := by
  rw [moll_eq k hε]
  have hd := denseRange_ofTestFunction_hk (n := n) (m := m) k
  refine hd.induction_on u (isClosed_eq
    ((testOp k k (mollT hε)).continuous.inner (𝕜 := ℂ) (continuous_const (y := v)))
    (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := testOp k k (mollT hε) v)))) fun U => ?_
  refine hd.induction_on v (isClosed_eq
    ((continuous_const (y := (testOp k k (mollT hε)) (ofTestFunction U))).inner (𝕜 := ℂ) continuous_id)
    ((continuous_const (y := ofTestFunction U)).inner (𝕜 := ℂ) (testOp k k (mollT hε)).continuous)) fun V => ?_
  rw [testOp_ofTest _ (isBdd_mollT k hε), testOp_ofTest _ (isBdd_mollT k hε), inner_ofTest_eq,
    inner_ofTest_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mollT_coe, mollT_coe]
  set φ := bumpOfRadius (Sp n) ε
  simp_rw [iteratedFDeriv_convolution_apply (φ.contDiff_normed (n := ⊤))
    φ.hasCompactSupport_normed]
  exact integral_inner_convolution_comm φ.continuous_normed φ.hasCompactSupport_normed
    (φ.normed_neg) (continuous_iteratedFDeriv_apply (contDiff_infty.1 U.contDiff j) _)
    (hasCompactSupport_iteratedFDeriv_apply U.hasCompactSupport j _)
    (continuous_iteratedFDeriv_apply (contDiff_infty.1 V.contDiff j) _)
    (hasCompactSupport_iteratedFDeriv_apply V.hasCompactSupport j _)

/-- If `g` is continuous and `g` has compact support, then `(fun ε => ∫ x, ‖((bumpOfRadius (Sp n)
ε).normed volume ⋆[lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2)` converges to `0` along `𝓝[>] 0`. -/
theorem HkMollAux.tendsto_integral_sq_convolution_sub {g : Sp n → St m} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun ε => ∫ x, ‖((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] g) x
      - g x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 := PDEResLib.tendsto_eLpNorm_normed_convolution_sub (μ := (volume : Measure (Sp n)))
    (p := 2)
    (PDEResLib.tendsto_bumpOfRadius_rOut (Sp n)) one_le_two ENNReal.ofNat_ne_top
    (hg.memLp_of_hasCompactSupport hgc)
  have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).pow 2
  rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h2
  refine h2.congr' (Eventually.of_forall fun ε => ?_)
  set φ := bumpOfRadius (Sp n) ε
  have hm : MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g - g) 2 volume :=
    ((φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
      hg.locallyIntegrable).sub hg).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport_normed.convolution _ hgc).sub hgc)
  simp only [Function.comp_apply]
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hm,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

/-- The map `fun ε => moll k ε u` converges to `u` along `𝓝[>] 0`. -/
theorem tendsto_moll (k : ℕ) (u : Hk n m k) :
    Tendsto (fun ε => moll k ε u) (𝓝[>] 0) (𝓝 u) := by
  refine tendsto_of_denseRange (C := 1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => norm_moll_le k hε)
    (denseRange_ofTestFunction ENNReal.ofNat_ne_top) (fun U => ?_) u
  have hS := tendsto_finsetSum (Finset.range (k + 1)) fun j _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin n)) fun i _ =>
      tendsto_integral_sq_convolution_sub
        (continuous_iteratedFDeriv_apply (contDiff_infty.1 U.contDiff j) 𝐞[i])
        (hasCompactSupport_iteratedFDeriv_apply U.hasCompactSupport j 𝐞[i])
  simp only [Finset.sum_const_zero] at hS
  have hS' := ((Real.continuous_sqrt.tendsto 0).comp hS)
  rw [Real.sqrt_zero] at hS'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hS'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [moll_eq k hε', testOp_ofTest _ (isBdd_mollT k hε'),
    show (ofTestFunction (mollT hε' U) : Hk n m k) - ofTestFunction U =
      ofTestFunction (mollT hε' U - U) from
      (map_sub (testFunctionToWeightedWkpSpace ℂ volume (ContinuousWeight.one ⊤) 2 k (St m))
        _ _).symm]
  refine Eq.trans ?_ ((congrArg Real.sqrt (norm_ofTest_sq_eq k (mollT hε' U - U))).symm.trans
    (Real.sqrt_sq (norm_nonneg _)))
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only
  rw [FunLike.coe_sub,
    iteratedFDeriv_sub_apply (contDiff_infty.1 (mollT hε' U).contDiff j).contDiffAt
    (contDiff_infty.1 U.contDiff j).contDiffAt, sub_apply,
    mollT_coe, iteratedFDeriv_convolution_apply ((bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤))
      (bumpOfRadius (Sp n) ε).hasCompactSupport_normed]

/-- Mollification gives a bounded map from Sobolev order `k` to order `k + 1` at fixed positive
scale. -/
theorem HkMollAux.isBdd_mollT_up (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsBdd (n := n) (m := m) k (k + 1) (mollT hε) := by
  set ρ := (bumpOfRadius (Sp n) ε).normed volume
  have hρ : ContDiff ℝ ∞ ρ := (bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤)
  have hρc : HasCompactSupport ρ := (bumpOfRadius (Sp n) ε).hasCompactSupport_normed
  set A := ∑ a : Fin n, ∫ z, |fderiv ℝ ρ z (EuclideanSpace.single a 1)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  refine ⟨Real.sqrt (nTerms n (k + 1) * (1 + A) ^ 2),
    fun U => norm_ofTest_le_of_forall (by positivity) fun j hj i => ?_⟩
  rcases j with _ | j
  · refine (integral_sq_iteratedFDeriv_mollT_le hε i U).trans ?_
    refine (integral_sq_le_norm_sq (Nat.zero_le k) i U).trans ?_
    have : 1 ≤ (1 + A) ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  · rw [← Fin.cons_self_tail i, mollT_coe]
    simp_rw [iteratedFDeriv_cons_convolution_apply
      (κ := (bumpOfRadius (Sp n) ε).normed volume) hρ hρc]
    have hκ : Continuous fun z => fderiv ℝ ρ z (EuclideanSpace.single (i 0) 1) :=
      (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (integral_sq_convolution_le hκ (hρc.fderiv_apply (𝕜 := ℝ) _)
      (continuous_iteratedFDeriv_apply (contDiff_infty.1 U.contDiff j) _)
      (hasCompactSupport_iteratedFDeriv_apply U.hasCompactSupport j _)).trans ?_
    have hAa : ∫ z, |fderiv ℝ ρ z (EuclideanSpace.single (i 0) 1)| ≤ 1 + A := by
      have := Finset.single_le_sum
        (f := fun a : Fin n => ∫ z, |fderiv ℝ ρ z (EuclideanSpace.single a 1)|)
        (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ (i 0))
      linarith
    exact mul_le_mul (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hAa 2)
      (integral_sq_le_norm_sq (by omega) _ U) (integral_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)

/-- If `0 < ε`, then there exists `M : Hk n m k →L[ℂ] Hk n m (k + 1)` such that for every `u`,
`inclusion ℂ (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ : Opens (Sp n))) 2 (St m)
(Nat.le_succ k) (M u)` equals `moll k ε u`. -/
theorem exists_moll_up (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Hk n m k →L[ℂ] Hk n m (k + 1), ∀ u,
      inclusion ℂ (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ : Opens (Sp n))) 2 (St m)
        (Nat.le_succ k) (M u) = moll k ε u := by
  refine ⟨testOp k (k + 1) (mollT hε), fun u => ?_⟩
  have h1 : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      inclusion ℂ (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ : Opens (Sp n))) 2 (St m)
        (Nat.le_succ k) (testOp k (k + 1) (mollT hε) (ofTestFunction U)) =
        moll k ε (ofTestFunction U) := fun U => by
    rw [testOp_ofTest _ (isBdd_mollT_up k hε), moll_eq k hε, testOp_ofTest _ (isBdd_mollT k hε)]
    rfl
  have hc := ext_ofTestFunction (𝕜 := ℂ) ENNReal.ofNat_ne_top
    (A := (inclusion ℂ (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ : Opens (Sp n))) 2
      (St m) (Nat.le_succ k)).comp (testOp k (k + 1) (mollT hε))) (B := moll k ε) h1
  exact congrFun (congrArg DFunLike.coe hc) u

/-- If `0 < ε`, then `(bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (g : Sp n → St
m)` belongs to $L^2$ with respect to `volume`. -/
theorem HkMollAux.memLp_convolution_mollifier {ε : ℝ} (_hε : 0 < ε) (g : L2 n m) :
    MemLp ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (g : Sp n → St m)) 2
      volume :=
  ⟨((bumpOfRadius (Sp n) ε).hasCompactSupport_normed.continuous_convolution_left _
      (bumpOfRadius (Sp n) ε).continuous_normed
      ((Lp.memLp g).locallyIntegrable one_le_two)).aestronglyMeasurable,
    (PDEResLib.eLpNorm_normed_convolution_le _ one_le_two
      (Lp.aestronglyMeasurable g)).trans_lt (Lp.memLp g).2⟩

/-- Mollification on `L²`. -/
def HkMollAux.convL2 {ε : ℝ} (hε : 0 < ε) : L2 n m →L[ℂ] L2 n m :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_convolution_mollifier hε g).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
        rw [convolution_congr _ EventuallyEq.rfl (Lp.coeFn_add f g),
          ((bumpOfRadius (Sp n) ε).hasCompactSupport_normed.convolutionExists_left _
            (bumpOfRadius (Sp n) ε).continuous_normed
            ((Lp.memLp f).locallyIntegrable one_le_two) x).distrib_add
          ((bumpOfRadius (Sp n) ε).hasCompactSupport_normed.convolutionExists_left _
            (bumpOfRadius (Sp n) ε).continuous_normed
            ((Lp.memLp g).locallyIntegrable one_le_two) x)]
        rfl
      map_smul' := fun c g => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
        rw [convolution_congr _ EventuallyEq.rfl (Lp.coeFn_smul c g),
          convolution_lsmul_complex_smul]
        rfl } 1 fun g => by
    rw [one_mul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
      (PDEResLib.eLpNorm_normed_convolution_le _ one_le_two
        (Lp.aestronglyMeasurable g))

/-- If `0 < ε`, then `convL2 hε g` equals `(memLp_convolution_mollifier hε g).toLp _`. -/
theorem HkMollAux.convL2_apply {ε : ℝ} (hε : 0 < ε) (g : L2 n m) :
    convL2 hε g = (memLp_convolution_mollifier hε g).toLp _ := rfl

/-- If `0 < ε`, then `(toL2one k (moll k ε u) : Sp n → St m)` agrees with `(bumpOfRadius (Sp n)
ε).normed volume ⋆[lsmul ℝ ℝ, volume] (toL2one k u : Sp n → St m)` almost everywhere with respect
to `volume`. -/
theorem toL2one_moll (k : ℕ) {ε : ℝ} (hε : 0 < ε) (u : Hk n m k) :
    (toL2one k (moll k ε u) : Sp n → St m) =ᵐ[volume]
      (bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (toL2one k u : Sp n → St m) := by
  have h1 : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      toL2one k (moll k ε (ofTestFunction U)) =
        convL2 hε (toL2one k (ofTestFunction U : Hk n m k)) := by
    intro U
    rw [moll_eq k hε, testOp_ofTest _ (isBdd_mollT k hε), toL2one_ofTestFunction,
      toL2one_ofTestFunction, convL2_apply]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    rw [mollT_coe]
    exact congrFun (convolution_congr _ EventuallyEq.rfl
      (IsTest.memLp (U := (U : Sp n → St m)) (isTest_testFunction U)).coeFn_toLp).symm x
  have key : (toL2one k).comp (moll k ε) = (convL2 hε).comp (toL2one (n := n) (m := m) k) :=
    ext_ofTestFunction ENNReal.ofNat_ne_top h1
  rw [show toL2one k (moll k ε u) = convL2 hε (toL2one k u) from
    congrFun (congrArg DFunLike.coe key) u, convL2_apply]
  exact MemLp.coeFn_toLp _

/-- The cutoff `χ_R`. -/
def cutoffFn (R : ℝ) (x : Sp n) : ℝ := EuclideanBallCutoff.cutoff (0 : Sp n) (2 * R) x

/-- `cutoffFn (n := n) R` is smooth. -/
theorem contDiff_cutoffFn (R : ℝ) : ContDiff ℝ ∞ (cutoffFn (n := n) R) :=
  EuclideanBallCutoff.contDiff_cutoff 0 (2 * R)

/-- If `0 < R`, then `cutoffFn (n := n) R` has compact support. -/
theorem hasCompactSupport_cutoffFn {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffFn (n := n) R) :=
  EuclideanBallCutoff.hasCompactSupport_cutoff (by positivity)

/-- If `0 < R` and `‖x‖ ≤ R`, then `cutoffFn R x` equals one. -/
theorem cutoffFn_eq_one {R : ℝ} (hR : 0 < R) {x : Sp n} (hx : ‖x‖ ≤ R) : cutoffFn R x = 1 :=
  EuclideanBallCutoff.cutoff_eq_one (by positivity)
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)

/-- If `0 < R` and `3 * R ≤ ‖x‖`, then `cutoffFn R x` vanishes. -/
theorem cutoffFn_eq_zero {R : ℝ} (hR : 0 < R) {x : Sp n} (hx : 3 * R ≤ ‖x‖) :
    cutoffFn R x = 0 :=
  EuclideanBallCutoff.cutoff_eq_zero (by positivity) (by rw [sub_zero]; linarith)

/-- Scaling: `χ_R(x) = χ_1(x / R)`. -/
theorem HkMollAux.cutoffFn_scale {R : ℝ} (hR : R ≠ 0) (x : Sp n) :
    cutoffFn R x = cutoffFn 1 (R⁻¹ • x) := by
  simp only [cutoffFn, EuclideanBallCutoff.cutoff, EuclideanBallCutoff.arg, sub_zero]
  congr 3
  rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow (|R|⁻¹), inv_pow, sq_abs]
  field_simp

/-- The derivative of order $j$ of a cutoff at radius $R>0$ is bounded uniformly in space by
$C_j/R^j$, with $C_j$ independent of $R$. -/
theorem HkMollAux.exists_iteratedFDeriv_cutoffFn_bound :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (j : ℕ) (R : ℝ), 0 < R → ∀ x : Sp n,
      ‖iteratedFDeriv ℝ j (cutoffFn (n := n) R) x‖ ≤ C j / R ^ j := by
  have h1 : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (cutoffFn (n := n) 1) x‖ ≤ C := fun j =>
    ((contDiff_infty.1 (contDiff_cutoffFn 1) j).continuous_iteratedFDeriv
      le_rfl).bounded_above_of_compact_support
        ((hasCompactSupport_cutoffFn one_pos).iteratedFDeriv j)
  choose C hC using h1
  refine ⟨fun j => |C j|, fun j => abs_nonneg _, fun j R hR x => ?_⟩
  set L : Sp n →L[ℝ] Sp n := R⁻¹ • ContinuousLinearMap.id ℝ (Sp n)
  have hfun : cutoffFn (n := n) R = cutoffFn 1 ∘ L :=
    funext fun x => HkMollAux.cutoffFn_scale hR.ne' x
  rw [hfun, L.iteratedFDeriv_comp_right (contDiff_infty.1 (contDiff_cutoffFn 1) j) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ R⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) ContinuousLinearMap.norm_id_le
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul ((hC j _).trans (le_abs_self _)) (pow_le_pow_left₀ (norm_nonneg _) hL j)
    (by positivity) (abs_nonneg _)

/-- There exists `C : ℕ → ℝ` such that for every `(j : ℕ) (R : ℝ)`, if `1` is bounded above by
`R`, then for every `x : Sp n`, the norm of `iteratedFDeriv ℝ j (cutoffFn (n := n) R) x` is
bounded above by `C j / R ^ j`. -/
theorem exists_norm_iteratedFDeriv_cutoffFn_le :
    ∃ C : ℕ → ℝ, ∀ (j : ℕ) (R : ℝ), 1 ≤ R → ∀ x : Sp n,
      ‖iteratedFDeriv ℝ j (cutoffFn (n := n) R) x‖ ≤ C j / R ^ j := by
  obtain ⟨C, -, hC⟩ := HkMollAux.exists_iteratedFDeriv_cutoffFn_bound (n := n)
  exact ⟨C, fun j R hR => hC j R (zero_lt_one.trans_le hR)⟩

namespace HkMollAux

/-- The derivative bounds `Σ_{a ≤ k} C_a / R^a` of `χ_R` used to define `cutMul`. -/
def cutoffBound (n k : ℕ) (R : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), (exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose a / R ^ a

/-- If `0 < R`, then for every `a ≤ k`, for every `x ∈ (⊤ : Opens (Sp n))`, the norm of
`iteratedFDeriv ℝ a (cutoffFn (n := n) R) x` is bounded above by `cutoffBound n k R`. -/
theorem norm_iteratedFDeriv_cutoffFn_le_cutoffBound (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ a ≤ k, ∀ x ∈ (⊤ : Opens (Sp n)),
      ‖iteratedFDeriv ℝ a (cutoffFn (n := n) R) x‖ ≤ cutoffBound n k R := by
  obtain ⟨hC0, hC⟩ := (exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose_spec
  intro a ha x _
  refine (hC a R hR x).trans ?_
  exact Finset.single_le_sum
    (f := fun a => (exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose a / R ^ a)
    (fun a _ => div_nonneg (hC0 a) (pow_nonneg hR.le a)) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))

/-- If `1 ≤ R`, then `cutoffBound n k R` is bounded above by `∑ a ∈ Finset.range (k + 1),
(exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose a`. -/
theorem cutoffBound_le (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    cutoffBound n k R ≤ ∑ a ∈ Finset.range (k + 1),
      (exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose a := by
  obtain ⟨hC0, -⟩ := (exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose_spec
  exact Finset.sum_le_sum fun a _ => div_le_self (hC0 a) (one_le_pow₀ hR)

end HkMollAux

/-- Multiplication by `χ_R` on `Hᵏ`. -/
def cutMul (k : ℕ) (R : ℝ) : Hk n m k →L[ℂ] Hk n m k :=
  if hR : 0 < R then
    smulCLM ℂ volume (ContinuousWeight.one ⊤) 2 k (St m)
      (contDiff_infty.1 (contDiff_cutoffFn R) k).contDiffOn
      (norm_iteratedFDeriv_cutoffFn_le_cutoffBound k hR)
  else 0

/-- If `0 < R`, then `cutMul k R (ofTestFunction U : Hk n m k)` equals `ofTestFunction (smulTest
(cutoffFn R) (contDiff_cutoffFn R) U)`. -/
theorem cutMul_ofTest (k : ℕ) {R : ℝ} (hR : 0 < R) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    cutMul k R (ofTestFunction U : Hk n m k) =
      ofTestFunction (smulTest (cutoffFn R) (contDiff_cutoffFn R) U) := by
  rw [cutMul, dif_pos hR]
  refine ext (Lp.ext ?_)
  filter_upwards [coeFn_smulCLM (𝕜 := ℂ) (contDiff_infty.1 (contDiff_cutoffFn R) k).contDiffOn
    (norm_iteratedFDeriv_cutoffFn_le_cutoffBound k hR) (ofTestFunction U : Hk n m k),
    coeFn_ofTestFunction (μ := (volume : Measure (Sp n)))
      (w := ContinuousWeight.one (⊤ : Opens (Sp n))) (p := 2) (k := k) U,
    coeFn_ofTestFunction (μ := (volume : Measure (Sp n)))
      (w := ContinuousWeight.one (⊤ : Opens (Sp n))) (p := 2) (k := k)
      (smulTest (cutoffFn R) (contDiff_cutoffFn R) U)] with x h1 h2 h3
  rw [← coeFn_def, h1, ← coeFn_def, h3, h2, coe_smulTest]

/-- There exists `C : ℝ` such that for every `R : ℝ`, if `1` is bounded above by `R`, then the
norm of `(cutMul k R : Hk n m k →L[ℂ] Hk n m k)` is bounded above by `C`. -/
theorem exists_norm_cutMul_le (k : ℕ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ‖(cutMul k R : Hk n m k →L[ℂ] Hk n m k)‖ ≤ C := by
  set K := ∑ j ∈ Finset.range (k + 1), 2 ^ j * √((Module.finrank ℝ (Sp n) : ℝ) ^ j)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  set M := ∑ a ∈ Finset.range (k + 1), (exists_iteratedFDeriv_cutoffFn_bound (n := n)).choose a
  refine ⟨K * max M 0, fun R hR => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  rw [cutMul, dif_pos hR0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (norm_smulCLM_apply_le _ _ u).trans ?_
  gcongr
  exact cutoffBound_le k hR

/-- The map `fun R => cutMul k R u` converges to `u` at infinity. -/
theorem tendsto_cutMul (k : ℕ) (u : Hk n m k) :
    Tendsto (fun R => cutMul k R u) atTop (𝓝 u) := by
  obtain ⟨C, hC⟩ := exists_norm_cutMul_le (n := n) (m := m) k
  refine tendsto_of_denseRange (Filter.eventually_atTop.2 ⟨1, hC⟩)
    (denseRange_ofTestFunction ENNReal.ofNat_ne_top) (fun U => ?_) u
  obtain ⟨r, hr⟩ := U.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max r 1)] with R hR
  have hR0 : 0 < R := zero_lt_one.trans_le ((le_max_right r 1).trans hR)
  rw [cutMul_ofTest k hR0]
  congr 1
  refine TestFunction.ext fun x => ?_
  change (U : Sp n → St m) x = cutoffFn R x • (U : Sp n → St m) x
  by_cases hx : x ∈ tsupport (U : Sp n → St m)
  · have hxr := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxr
    rw [cutoffFn_eq_one hR0 (hxr.trans ((le_max_left r 1).trans hR)), one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]

end HyperbolicEquations

end
