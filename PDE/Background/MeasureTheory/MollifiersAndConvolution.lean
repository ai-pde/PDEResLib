import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.Connected.LocallyPathConnected
import PDE.FunctionSpaces.SobolevSpace.WeakDerivative

/-!
# Mollifiers and convolution (`pde_latex/PDE/Background/MeasureTheory/MollifiersAndConvolution.tex`)

Mollification `u^ε(x) = ∫_U η_ε(x − y) u(y) dy` of a locally integrable function on an open set
`U ⊆ ℝᵈ`, built on Mathlib's `ContDiffBump` (normalised bumps) and `convolution`.

Main results:
* `Mollifier.mollify_eq_convolution` — inside `U` the mollification is a genuine convolution with a
  compactly cut-off copy of `u`;
* `Mollifier.hasFDerivAt_mollify`, `Mollifier.fderiv_mollify_apply` — `u^ε` is differentiable with
  `D u^ε(x) v = ∫_U u(y) Dη_ε(x − y) v dy` (the mollifier is the smooth factor);
* `Mollifier.fderiv_mollify_eq_zero_of_weakDeriv_zero` — if all first weak derivatives of `u`
  vanish, so does `D u^ε` deep inside `U` (mollification commutes with weak derivatives);
* `Mollifier.ae_tendsto_mollify` — `u^ε → u` a.e. in `U` as `ε → 0` (Lebesgue differentiation);
* `Mollifier.ae_eq_const_of_weakDeriv_zero` — on a connected open set a locally integrable function
  with zero weak gradient is a.e. constant.
-/

open MeasureTheory Metric Filter Topology Set
open scoped Convolution

namespace Mollifier

variable {d : ℕ+}

local notation "X" => (Fin d → ℝ)

/-- The standard family of bumps `η_ε` with inner radius `ε/2` and outer radius `ε`. -/
noncomputable def stdBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : X) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

/-- The `n`-th bump of the standard sequence, `ε = 1/(n+1)`. -/
noncomputable def stdBumpSeq (n : ℕ) : ContDiffBump (0 : X) :=
  stdBump (1 / ((n : ℝ) + 1)) (by positivity)

theorem stdBumpSeq_rOut (n : ℕ) : (stdBumpSeq (d := d) n).rOut = 1 / ((n : ℝ) + 1) := rfl

theorem stdBumpSeq_rIn (n : ℕ) : (stdBumpSeq (d := d) n).rIn = 1 / ((n : ℝ) + 1) / 2 := rfl

theorem tendsto_stdBumpSeq_rOut : Tendsto (fun n => (stdBumpSeq (d := d) n).rOut) atTop (𝓝 0) := by
  simp only [stdBumpSeq_rOut]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Mollification on `U`** with the normalised bump `φ`: `u^φ(x) = ∫_U u(y) η(x − y) dy`. -/
noncomputable def mollify (φ : ContDiffBump (0 : X)) (u : X → ℝ) (U : Set X) (x : X) : ℝ :=
  ∫ y in U, u y * φ.normed volume (x - y)

/-- Inside `U` the mollification is the convolution of `η` with the cut-off `1_K u`. -/
theorem mollify_eq_convolution (φ : ContDiffBump (0 : X)) (u : X → ℝ) {U K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) {x : X} (hx : closedBall x φ.rOut ⊆ K) :
    mollify φ u U x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator u) x := by
  simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  -- RHS = ∫ t, φ.normed volume (x - t) * K.indicator u t
  -- LHS = ∫ t in U, u t * φ.normed volume (x - t)
  -- Key: φ.normed volume (x - t) ≠ 0 ⟹ t ∈ K
  have hsupp : ∀ t, φ.normed volume (x - t) ≠ 0 → t ∈ K := by
    intro t ht
    have : x - t ∈ Function.support (φ.normed volume) := Function.mem_support.mpr ht
    rw [φ.support_normed_eq] at this
    simp only [mem_ball, dist_zero_right] at this
    apply hx
    simp only [mem_closedBall, dist_comm]
    rw [dist_eq_norm]
    linarith [this]
  rw [show (∫ t, φ.normed volume (x - t) * K.indicator u t) =
        ∫ t, K.indicator (fun t => φ.normed volume (x - t) * u t) t from by
    congr 1; ext t; simp only [indicator]; split_ifs with h <;> [rfl; ring]]
  rw [integral_indicator hK.measurableSet]
  rw [show (∫ t in U, u t * φ.normed volume (x - t)) =
        ∫ t in U, φ.normed volume (x - t) * u t from by
    congr 1; ext t; ring]
  have hvan : ∀ t, t ∉ K → φ.normed volume (x - t) * u t = 0 := by
    intro t ht; simp [show φ.normed volume (x - t) = 0 from by
      by_contra h; exact ht (hsupp t h)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hvan t (fun h => ht (hKU h)))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan]

/-- Inside `U` the mollification is also the convolution of the cut-off `1_K u` with `η`. -/
theorem mollify_eq_convolution' (φ : ContDiffBump (0 : X)) (u : X → ℝ) {U K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) {x : X} (hx : closedBall x φ.rOut ⊆ K) :
    mollify φ u U x =
      (K.indicator u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x := by
  rw [mollify_eq_convolution φ u hK hKU hx]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  congr 1; ext t; ring

/-- **Differentiability of the mollification.** At a point `x₀` with `closedBall x₀ (2 rOut) ⊆ U`,
`u^φ` is differentiable and its derivative is the convolution with `Dη`. -/
theorem hasFDerivAt_mollify (φ : ContDiffBump (0 : X)) {u : X → ℝ} {U : Set X}
    (hu : LocallyIntegrableOn u U volume) {x₀ : X} (hx : closedBall x₀ (2 * φ.rOut) ⊆ U) :
    HasFDerivAt (mollify φ u U)
      (((closedBall x₀ (2 * φ.rOut)).indicator u
        ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR X, volume] fderiv ℝ (φ.normed volume)) x₀) x₀ := by
  set K := closedBall x₀ (2 * φ.rOut)
  set g := K.indicator u
  -- g is integrable hence locally integrable
  have hg_int : IntegrableOn u K volume :=
    hu.integrableOn_compact_subset hx (isCompact_closedBall _ _)
  have hg_li : LocallyIntegrable g (volume : Measure X) :=
    (hg_int.integrable_indicator measurableSet_closedBall).locallyIntegrable
  -- Mathlib gives HasFDerivAt for the convolution g ⋆ η
  have hcg : HasCompactSupport (φ.normed (volume : Measure X)) := φ.hasCompactSupport_normed
  have hconv := hcg.hasFDerivAt_convolution_right
    (μ := (volume : Measure X)) (ContinuousLinearMap.lsmul ℝ ℝ) hg_li φ.contDiff_normed x₀
  -- hconv : HasFDerivAt (g ⋆[lsmul, vol] η) ((g ⋆[precompR, vol] fderiv η) x₀) x₀
  -- mollify φ u U agrees with (g ⋆ η) in a neighborhood of x₀
  have hmem : ball x₀ φ.rOut ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ φ.rOut_pos
  have heq : ∀ x ∈ ball x₀ φ.rOut, mollify φ u U x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x := by
    intro x hxb
    apply mollify_eq_convolution' φ u (isCompact_closedBall _ _) hx
    intro y hy
    simp only [mem_closedBall] at hy ⊢
    have hxb' : dist x x₀ < φ.rOut := mem_ball.mp hxb
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ ≤ φ.rOut + φ.rOut := by linarith [hxb'.le]
      _ = 2 * φ.rOut := by ring
  exact hconv.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem (fun x hx => heq x hx))

/-- `D u^φ(x₀) v = ∫_U u(y) Dη(x₀ − y) v dy`. -/
theorem fderiv_mollify_apply (φ : ContDiffBump (0 : X)) {u : X → ℝ} {U : Set X}
    (hu : LocallyIntegrableOn u U volume) {x₀ : X} (hx : closedBall x₀ (2 * φ.rOut) ⊆ U) (v : X) :
    fderiv ℝ (mollify φ u U) x₀ v = ∫ y in U, u y * fderiv ℝ (φ.normed volume) (x₀ - y) v := by
  set K := closedBall x₀ (2 * φ.rOut)
  set g := K.indicator u
  have hfderiv := hasFDerivAt_mollify φ hu hx
  rw [hfderiv.fderiv]
  -- Now evaluate the convolution at v
  -- Use convolution_precompR_apply
  have hg_int : IntegrableOn u K volume :=
    hu.integrableOn_compact_subset hx (isCompact_closedBall _ _)
  have hg_li : LocallyIntegrable g volume :=
    (hg_int.integrable_indicator measurableSet_closedBall).locallyIntegrable
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hg_li
    (φ.hasCompactSupport_normed.fderiv ℝ) (φ.contDiff_normed.continuous_fderiv one_ne_zero) x₀ v]
  -- Now: (g ⋆[lsmul ℝ ℝ, vol] (fun a => fderiv ℝ (φ.normed vol) a v)) x₀
  --     = ∫ t, g t * fderiv ℝ (φ.normed vol) (x₀ - t) v
  simp only [convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul, g]
  -- RHS: ∫ y in U, u y * fderiv ℝ (φ.normed volume) (x₀ - y) v
  -- LHS: ∫ t, K.indicator u (x₀ - t) * fderiv ℝ (φ.normed volume) t v
  -- Need to transform LHS to RHS
  -- Change variable: let y = x₀ - t, then t = x₀ - y
  rw [← integral_sub_left_eq_self _ volume x₀]
  simp only [sub_sub_cancel]
  -- Now: ∫ t, K.indicator u t * fderiv ℝ (φ.normed volume) (x₀ - t) v
  -- = ∫ t, (if t ∈ K then u t else 0) * fderiv ℝ ... (x₀ - t) v
  -- Need to show this = ∫ t in U, u t * fderiv ℝ ... (x₀ - t) v
  -- Both integrands vanish outside K ⊆ U: indicator gives 0 outside K, and
  -- fderiv ℝ (φ.normed volume) (x₀ - t) = 0 for t ∉ K since x₀ - t ∉ tsupport
  have hfv : ∀ t, t ∉ K → u t * fderiv ℝ (φ.normed volume) (x₀ - t) v = 0 := by
    intro t ht
    have hout : x₀ - t ∉ tsupport (φ.normed volume) := by
      rw [φ.tsupport_normed_eq, mem_closedBall, dist_zero_right, not_le]
      have : 2 * φ.rOut < ‖t - x₀‖ := by
        rw [show K = closedBall x₀ (2 * φ.rOut) from rfl] at ht
        rwa [mem_closedBall, dist_eq_norm, not_le] at ht
      linarith [norm_sub_rev t x₀, φ.rOut_pos]
    rw [fderiv_of_notMem_tsupport ℝ hout, zero_apply, mul_zero]
  rw [show (∫ t, K.indicator u t * fderiv ℝ (φ.normed volume) (x₀ - t) v) =
        ∫ t, K.indicator (fun t => u t * fderiv ℝ (φ.normed volume) (x₀ - t) v) t from by
    congr 1; ext t; simp only [indicator]; split_ifs <;> [rfl; ring]]
  rw [integral_indicator measurableSet_closedBall,
      setIntegral_eq_integral_of_forall_compl_eq_zero hfv,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => hfv t (fun h => ht (hx h)))]

set_option maxHeartbeats 400000 in
/-- The translated, reflected bump `y ↦ η(x₀ − y)` is a test function on `U` when
`closedBall x₀ rOut ⊆ U`. -/
theorem reflected_bump_mem_Cc_inftyU (φ : ContDiffBump (0 : X)) {U : Set X} {x₀ : X}
    (hx : closedBall x₀ φ.rOut ⊆ U) :
    (fun y => φ.normed volume (x₀ - y)) ∈ Cc_inftyU d U := by
  refine ⟨?_, ?_, ?_⟩
  · -- HasCompactSupport
    have : (fun y => φ.normed volume (x₀ - y)) = φ.normed volume ∘ (Homeomorph.subLeft x₀) := by
      ext y; simp [Homeomorph.subLeft]
    rw [this]
    exact φ.hasCompactSupport_normed.comp_homeomorph _
  · -- tsupport ⊆ U
    intro y hy
    apply hx
    -- tsupport of the composition lies in the preimage of tsupport of φ.normed
    have hsub : tsupport (fun y => φ.normed volume (x₀ - y)) ⊆
        (fun y => x₀ - y) ⁻¹' tsupport (φ.normed volume) := by
      apply closure_minimal
      · intro y hy
        show x₀ - y ∈ tsupport (φ.normed volume)
        exact subset_tsupport _ (Function.mem_support.mpr (Function.mem_support.mp hy))
      · exact (isClosed_tsupport _).preimage (continuous_const.sub continuous_id)
    have hmem := hsub hy
    rw [mem_preimage, φ.tsupport_normed_eq] at hmem
    -- hmem : x₀ - y ∈ closedBall 0 φ.rOut, i.e. ‖x₀ - y‖ ≤ φ.rOut
    simp only [mem_closedBall, dist_zero_right] at hmem
    simp only [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hmem
  · -- ContDiff
    exact φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)

/-- `D_y [η(x₀ − y)] v = − Dη(x₀ − y) v`. -/
theorem fderiv_reflected_bump (φ : ContDiffBump (0 : X)) (x₀ y v : X) :
    fderiv ℝ (fun y => φ.normed volume (x₀ - y)) y v = -(fderiv ℝ (φ.normed volume) (x₀ - y) v) := by
  have hsub : HasFDerivAt (fun y => x₀ - y) (-ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).const_sub x₀
  have hdiff : DifferentiableAt ℝ (φ.normed volume) (x₀ - y) :=
    (φ.contDiff_normed.differentiable one_ne_zero).differentiableAt
  have hcomp : HasFDerivAt (fun y => φ.normed volume (x₀ - y))
      (fderiv ℝ (φ.normed volume) (x₀ - y) ∘L (-ContinuousLinearMap.id ℝ X)) y :=
    hdiff.hasFDerivAt.comp y hsub
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- **Mollification commutes with (zero) weak derivatives**: if all first-order weak derivatives of
`f ∈ L¹_loc(U)` vanish, then `D f^φ(x₀) = 0` whenever `closedBall x₀ (2 rOut) ⊆ U`. -/
theorem fderiv_mollify_eq_zero_of_weakDeriv_zero (φ : ContDiffBump (0 : X)) {U : Set X}
    (hU : IsOpen U) (f : Lp_locU d 1 U)
    (hf : ∀ i : Fin d, IsWeakMultiDerivU U (fun _ : Fin 1 => i) f 0)
    {x₀ : X} (hx : closedBall x₀ (2 * φ.rOut) ⊆ U) :
    fderiv ℝ (mollify φ (f : X → ℝ) U) x₀ = 0 := by
  -- Local integrability from Lp_locU
  have hu : LocallyIntegrableOn (f : X → ℝ) U volume := by
    intro x hx'
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx'
    exact ⟨closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by positivity)),
      memLp_one_iff_integrable.mp (f.prop _ (isCompact_closedBall _ _)
        (fun y hy => hrU (Metric.closedBall_subset_ball (by linarith) hy)))⟩
  -- Test function: reflected bump
  set ψ : X → ℝ := fun y => φ.normed volume (x₀ - y) with hψ_def
  have hψ_test : ψ ∈ Cc_inftyU d U :=
    reflected_bump_mem_Cc_inftyU φ
      ((Metric.closedBall_subset_closedBall (by linarith [φ.rOut_pos])).trans hx)
  -- Show fderiv is zero by testing on each standard basis vector
  suffices h_basis : ∀ i : Fin d, fderiv ℝ (mollify φ (↑f) U) x₀ (Pi.single i (1 : ℝ)) = 0 by
    ext v
    simp only [zero_apply]
    conv_lhs => rw [show v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) from by
      ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        Finset.mem_univ]]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h_basis i, smul_zero]
  -- For each basis direction eᵢ
  intro i
  rw [fderiv_mollify_apply φ hu hx (Pi.single i 1)]
  -- Goal: ∫ y in U, ↑f y * fderiv ℝ (φ.normed volume) (x₀ - y) (Pi.single i 1) = 0
  -- Use fderiv_reflected_bump to negate
  simp_rw [show ∀ y, fderiv ℝ (φ.normed volume) (x₀ - y) (Pi.single i 1) =
      -(fderiv ℝ ψ y (Pi.single i 1)) from fun y => by
    have := fderiv_reflected_bump φ x₀ y (Pi.single i 1)
    linarith]
  simp_rw [mul_neg, integral_neg, neg_eq_zero]
  -- Goal: ∫ y in U, ↑f y * fderiv ℝ ψ y (Pi.single i 1) = 0
  -- Use weak derivative condition: hf i ψ hψ_test
  have h_wd := hf i ψ hψ_test
  -- Simplify iteratedFDeriv to fderiv, unitSeq, smul to mul
  simp only [iteratedFDeriv_one_apply, unitSeq, smul_eq_mul] at h_wd
  -- h_wd : ∫ ↑↑f x * fderiv ψ x (Pi.single i 1) ∂μU = (-1)^1 * ∫ ψ x * ↑↑0 x ∂μU
  -- Show the RHS integral is 0 (since ↑↑0 is a.e. zero)
  have h_zero_int : ∫ x, ψ x * ((0 : Lp_locU d 1 U) : X → ℝ) x ∂ μU d U = 0 := by
    apply integral_eq_zero_of_ae
    have h0ae : (((0 : Lp_locU d 1 U) : (X →ₘ[μU d U] ℝ)) : X → ℝ) =ᵐ[μU d U] 0 :=
      AEEqFun.coeFn_zero
    filter_upwards [h0ae] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, mul_zero]
  -- Combine: ∫ ... ∂ μU = 0 (where μU d U = volume.restrict U)
  have h1 : ∫ x, (f : X → ℝ) x * (fderiv ℝ ψ x) (Pi.single i 1) ∂ μU d U = 0 := by linarith
  exact h1

/-- On an open preconnected `V` all of whose points have `closedBall z (2 rOut) ⊆ U`, the
mollification of a function with zero weak gradient is constant. -/
theorem mollify_eq_of_weakDeriv_zero (φ : ContDiffBump (0 : X)) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVU : ∀ z ∈ V, closedBall z (2 * φ.rOut) ⊆ U) (f : Lp_locU d 1 U)
    (hf : ∀ i : Fin d, IsWeakMultiDerivU U (fun _ : Fin 1 => i) f 0)
    {x y : X} (hx : x ∈ V) (hy : y ∈ V) :
    mollify φ (f : X → ℝ) U x = mollify φ (f : X → ℝ) U y := by
  -- Local integrability of f on U
  have hu : LocallyIntegrableOn (f : X → ℝ) U volume := by
    intro z hz'
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz'
    exact ⟨closedBall z (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z (by positivity)),
      memLp_one_iff_integrable.mp (f.prop _ (isCompact_closedBall _ _)
        (fun w hw => hrU (Metric.closedBall_subset_ball (by linarith) hw)))⟩
  exact IsOpen.is_const_of_fderiv_eq_zero hV hVc
    (fun z hz => (hasFDerivAt_mollify φ hu (hVU z hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => fderiv_mollify_eq_zero_of_weakDeriv_zero φ hU f hf (hVU z hz))
    hx hy

/-- In a connected open set any two points lie in a common open preconnected subset that stays a
positive distance from the complement (a thickened path). -/
theorem exists_open_preconnected_of_isConnected {U : Set X} (hU : IsOpen U) (hUc : IsConnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ (V : Set X) (δ : ℝ), IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧ y ∈ V ∧ 0 < δ ∧
      ∀ z ∈ V, closedBall z δ ⊆ U := by
  -- Step 1: Connected open ⟹ path-connected (ℝᵈ is locally path-connected)
  have hpc : IsPathConnected U := hU.isConnected_iff_isPathConnected.mp hUc
  -- Step 2: Get a path from x to y in U
  set γ := (hpc.joinedIn x hx y hy).somePath with hγ_def
  have hγ_mem : ∀ t, γ t ∈ U := (hpc.joinedIn x hx y hy).somePath_mem
  -- Step 3: Path image is compact ⊆ U
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hKU : range γ ⊆ U := range_subset_iff.mpr hγ_mem
  -- Step 4: Positive distance from compact path image to complement of U
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  -- Step 5: V = thickening (δ₀/2) (range γ), δ = δ₀/2
  set δ := δ₀ / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith
  set V := Metric.thickening δ (range γ) with hV_def
  refine ⟨V, δ, isOpen_thickening, ?_, ?_, ?_, hδ_pos, ?_⟩
  · -- V is preconnected: use isPreconnected_of_forall with basepoint x
    have hK_pc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have hK_sub : range γ ⊆ V := self_subset_thickening hδ_pos _
    apply isPreconnected_of_forall x
    intro z hz
    rw [Metric.mem_thickening_iff] at hz
    obtain ⟨s, hs, hzs⟩ := hz
    -- S_z = range γ ∪ ball s δ is preconnected, ⊆ V, contains x and z
    refine ⟨range γ ∪ ball s δ, ?_, mem_union_left _ ?_, mem_union_right _ (mem_ball.mpr hzs), ?_⟩
    · -- range γ ∪ ball s δ ⊆ V
      apply union_subset hK_sub
      intro w hw
      rw [Metric.mem_thickening_iff]
      exact ⟨s, hs, mem_ball.mp hw⟩
    · -- x ∈ range γ
      exact ⟨⟨0, unitInterval.zero_mem⟩, γ.source⟩
    · -- preconnected
      exact hK_pc.union' ⟨s, hs, mem_ball_self hδ_pos⟩ (convex_ball s δ).isPreconnected
  · -- x ∈ V
    exact self_subset_thickening hδ_pos _ ⟨⟨0, unitInterval.zero_mem⟩, γ.source⟩
  · -- y ∈ V
    exact self_subset_thickening hδ_pos _ ⟨⟨1, unitInterval.one_mem⟩, γ.target⟩
  · -- ∀ z ∈ V, closedBall z δ ⊆ U
    intro z hz w hw
    apply hthick
    -- w ∈ cthickening δ₀ (range γ): show via thickening δ₀ ⊆ cthickening δ₀
    apply thickening_subset_cthickening δ₀ (range γ)
    rw [Metric.mem_thickening_iff]
    rw [Metric.mem_thickening_iff] at hz
    obtain ⟨s, hs, hzs⟩ := hz
    exact ⟨s, hs, calc dist w s ≤ dist w z + dist z s := dist_triangle w z s
      _ < δ + δ := by linarith [mem_closedBall.mp hw]
      _ = δ₀ := by ring⟩

/-- **A.e. convergence of mollifications** (Lebesgue differentiation): for `u ∈ L¹_loc(U)`,
`u^{η_n}(x) → u(x)` for a.e. `x ∈ U` along the standard bump sequence. -/
theorem ae_tendsto_mollify {u : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U volume) :
    ∀ᵐ x ∂volume, x ∈ U → Tendsto (fun n => mollify (stdBumpSeq n) u U x) atTop (𝓝 (u x)) := by
  -- Ratio bound for stdBumpSeq: rOut ≤ 2 * rIn
  have hratio : ∀ᶠ n in atTop, (stdBumpSeq (d := d) n).rOut ≤ 2 * (stdBumpSeq (d := d) n).rIn := by
    apply Filter.Eventually.of_forall; intro n
    simp only [stdBumpSeq_rOut, stdBumpSeq_rIn]; ring_nf; rfl
  -- Countable exhaustion: suffices to show a.e. convergence on each "good" set
  suffices hkey : ∀ m : ℕ, ∀ᵐ x ∂volume,
      (x ∈ ball (0 : X) (m : ℝ) ∧ closedBall x (1 / ((m : ℝ) + 1)) ⊆ U) →
      Tendsto (fun n => mollify (stdBumpSeq n) u U x) atTop (𝓝 (u x)) by
    have hae := ae_all_iff.mpr hkey
    filter_upwards [hae] with x hx hxU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (1 / r))
    apply hx m ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (le_max_left _ _) hm), ?_⟩
    intro y hy
    apply hrU; rw [mem_closedBall] at hy; rw [mem_ball]
    have h1 : 1 / ((m : ℝ) + 1) < r := by
      have h2 := lt_of_le_of_lt (le_max_right ‖x‖ (1 / r)) hm
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      calc 1 = 1 / r * r := by rw [div_mul_cancel₀ 1 (ne_of_gt hr)]
        _ < (m : ℝ) * r := by nlinarith
        _ ≤ r * ((m : ℝ) + 1) := by nlinarith
    linarith
  -- Prove the key lemma for each m
  intro m
  set rm := 1 / ((m : ℝ) + 1) with hrm_def
  have hrm_pos : 0 < rm := by positivity
  -- Define S = {y | ball y (rm/2) ⊆ U} — a closed set
  set S : Set X := {y | ball y (rm / 2) ⊆ U} with hS_def
  have hS_closed : IsClosed S := by
    have : S = ⋂ z ∈ Uᶜ, {y : X | rm / 2 ≤ dist z y} := by
      ext y; simp only [S, mem_setOf_eq, mem_iInter, mem_compl_iff]
      constructor
      · intro h z hz; exact not_lt.mp (fun hlt => hz (h (mem_ball.mpr hlt)))
      · intro h z hz; by_contra hzU; exact absurd (h z hzU) (not_le.mpr (mem_ball.mp hz))
    rw [this]
    exact isClosed_biInter fun z _ =>
      isClosed_le continuous_const (continuous_const.dist continuous_id)
  -- Compact set K = closedBall 0 (m+1) ∩ S, a compact subset of U
  set K : Set X := closedBall 0 ((m : ℝ) + 1) ∩ S with hK_def
  have hK_compact : IsCompact K := (isCompact_closedBall _ _).inter_right hS_closed
  have hKU : K ⊆ U := fun y ⟨_, hy⟩ => hy (mem_ball_self (by positivity : 0 < rm / 2))
  -- K.indicator u is integrable hence locally integrable
  have hK_int : IntegrableOn u K volume := hu.integrableOn_compact_subset hKU hK_compact
  have hg_li : LocallyIntegrable (K.indicator u) volume :=
    ((integrable_indicator_iff hK_compact.measurableSet).mpr hK_int).locallyIntegrable
  -- A.e. convergence of convolution with K.indicator u
  have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := stdBumpSeq (d := d)) (l := atTop) (K := 2)
    tendsto_stdBumpSeq_rOut hratio hg_li
  -- Transfer to mollification
  filter_upwards [hae_conv] with x hconv hx_good
  obtain ⟨hxm, hx_cb⟩ := hx_good
  -- Show x ∈ K
  have hxK : x ∈ K := by
    refine ⟨mem_closedBall.mpr ?_, fun z hz => ?_⟩
    · simp only [dist_zero_right]
      exact le_of_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hxm) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1))
    · have : dist z x < rm / 2 := mem_ball.mp hz
      exact hx_cb (mem_closedBall.mpr (by linarith))
  -- K.indicator u x = u x since x ∈ K
  rw [indicator_of_mem hxK] at hconv
  -- Eventually mollify = convolution (for n large)
  have h_eq : (fun n => mollify (stdBumpSeq n) u U x) =ᶠ[atTop]
      (fun n => ((stdBumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        K.indicator u) x) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ici (2 * m + 1), Ici_mem_atTop _, fun n hn => ?_⟩
    rw [mem_Ici] at hn
    have hrOut : (stdBumpSeq (d := d) n).rOut ≤ rm / 2 := by
      rw [stdBumpSeq_rOut, hrm_def, div_div]
      have h_le : ((m : ℝ) + 1) * 2 ≤ (n : ℝ) + 1 := by
        have := Nat.cast_le (α := ℝ).mpr hn; push_cast at this ⊢; linarith
      exact one_div_le_one_div_of_le (by positivity) h_le
    have hrm_le : rm ≤ 1 := by
      rw [hrm_def]; exact (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
    exact mollify_eq_convolution (stdBumpSeq n) u hK_compact hKU (fun y hy => by
      have hdy : dist y x ≤ (stdBumpSeq n).rOut := mem_closedBall.mp hy
      have hnx : ‖x‖ < (m : ℝ) := mem_ball_zero_iff.mp hxm
      refine ⟨mem_closedBall.mpr ?_, fun z hz => ?_⟩
      · simp only [dist_zero_right]
        have hni : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
        rw [dist_eq_norm] at hdy
        linarith [hrOut, hnx, hrm_le]
      · have hdz : dist z y < rm / 2 := mem_ball.mp hz
        apply hx_cb; rw [mem_closedBall]
        have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
        linarith [hrOut])
  -- Combine: convergence of convolution implies convergence of mollification
  exact Filter.Tendsto.congr' h_eq.symm hconv

/-- **Zero weak gradient ⇒ a.e. constant** on a connected open set. -/
theorem ae_eq_const_of_weakDeriv_zero {U : Set X} (hU : IsOpen U) (hUc : IsConnected U)
    (f : Lp_locU d 1 U) (hf : ∀ i : Fin d, IsWeakMultiDerivU U (fun _ : Fin 1 => i) f 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(μU d U), (f : X → ℝ) x = c := by
  -- Local integrability of f on U
  have hu : LocallyIntegrableOn (f : X → ℝ) U volume := by
    intro z hz'
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz'
    exact ⟨closedBall z (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z (by positivity)),
      memLp_one_iff_integrable.mp (f.prop _ (isCompact_closedBall _ _)
        (fun w hw => hrU (Metric.closedBall_subset_ball (by linarith) hw)))⟩
  -- A.e. convergence of mollification: u^{η_n}(x) → u(x) for a.e. x ∈ U
  have hae := ae_tendsto_mollify hU hu
  -- Pick a base point z₀ ∈ U from the a.e. convergence set
  have ⟨z₀, hz₀U, hz₀good⟩ : ∃ z₀ ∈ U,
      Tendsto (fun n => mollify (stdBumpSeq n) (f : X → ℝ) U z₀) atTop (𝓝 ((f : X → ℝ) z₀)) := by
    by_contra hall; push Not at hall
    have h1 : volume U ≤ volume {x | ¬(x ∈ U → Tendsto (fun n => mollify (stdBumpSeq n)
        (f : X → ℝ) U x) atTop (𝓝 ((f : X → ℝ) x)))} :=
      measure_mono fun x hxU => show ¬(x ∈ U → _) from fun h => hall x hxU (h hxU)
    rw [ae_iff.mp hae] at h1
    exact absurd (hU.measure_pos volume hUc.nonempty) (not_lt.mpr h1)
  -- The constant is f(z₀)
  refine ⟨(f : X → ℝ) z₀, ?_⟩
  -- Unfold μU to volume.restrict U and reduce to pointwise statement
  show ∀ᵐ x ∂(volume.restrict U), (f : X → ℝ) x = (f : X → ℝ) z₀
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hae] with x hx hxU
  -- hx : x ∈ U → Tendsto (mollify (stdBumpSeq ·) f U x) atTop (𝓝 (f x))
  -- Get open preconnected V containing x and z₀ with safety margin δ
  obtain ⟨V, δ, hVo, hVpc, hxV, hz₀V, hδ, hVcb⟩ :=
    exists_open_preconnected_of_isConnected hU hUc hxU hz₀U
  -- Eventually 2 * rOut ≤ δ (since rOut → 0)
  have h_ev : ∀ᶠ n in atTop, 2 * (stdBumpSeq (d := d) n).rOut ≤ δ := by
    have := (tendsto_stdBumpSeq_rOut (d := d)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))
    filter_upwards [this] with n hn
    linarith [show (stdBumpSeq (d := d) n).rOut < δ / 2 from hn]
  -- Eventually mollify(x) = mollify(z₀) (constant on V)
  have h_eq : (fun n => mollify (stdBumpSeq n) (f : X → ℝ) U x) =ᶠ[atTop]
      (fun n => mollify (stdBumpSeq n) (f : X → ℝ) U z₀) := by
    filter_upwards [h_ev] with n hn
    exact mollify_eq_of_weakDeriv_zero (stdBumpSeq n) hU hVo hVpc
      (fun z hzV => (closedBall_subset_closedBall hn).trans (hVcb z hzV)) f hf hxV hz₀V
  -- Conclude by uniqueness of limits in a T₂ space
  exact tendsto_nhds_unique (hx hxU) (Tendsto.congr' h_eq.symm hz₀good)

end Mollifier
