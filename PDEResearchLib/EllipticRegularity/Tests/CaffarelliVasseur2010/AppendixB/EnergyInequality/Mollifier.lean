import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelWeak
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.YoungInequality
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.StandardMollifier
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Appendix B, energy bound: `L²` convolution tools and the mollifier

* `lintegral_sq_eq_eLpNorm`, `integral_sq_eq_eLpNorm` — `∫ f² = ‖f‖₂²`;
* `memLp_conv` — Young's inequality `‖u ∗ k‖₂ ≤ ‖u‖₂ ‖k‖₁` in the form `x ↦ ∫ u(y) k(x − y) dy`;
* `moll ε` — the mollifier `ρ_ε(z) = ε^{−N} η(z/ε)` (Evans's standard mollifier `η`), with
  `ρ_ε ≤ S₀ ε^{−N}`, `‖∇ρ_ε‖ ≤ S₁ ε^{−N−1}` (`exists_moll_bounds`);
* `integral_fderiv_sub_eq_zero` — `∫ ∇ρ(x − y) dy = 0`;
* `exists_secondDiff_L1` — `∫ |2ρ(z) − ρ(z + h) − ρ(z − h)| dz ≤ C min(|h|², 1)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal Convolution

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### `L²` norms -/

/-- `∫⁻ f² = ‖f‖₂²`. -/
theorem lintegral_sq_eq_eLpNorm (f : E → ℝ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) = eLpNorm f 2 volume ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure E)) (f := f) (p := 2)
    (by norm_num)
  have e : ∀ x, ‖f x‖ₑ ^ ((2 : NNReal) : ℝ) = ENNReal.ofReal (f x ^ 2) := fun x => by
    rw [← ofReal_norm, NNReal.coe_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num), Real.norm_eq_abs]
    norm_num
  simp only [e] at h
  rw [← h]
  norm_num

/-- `∫ f² = ‖f‖₂²` for `f ∈ L²`. -/
theorem integral_sq_eq_eLpNorm {f : E → ℝ} (hf : MemLp f 2 volume) :
    ∫ x, f x ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    (hf.1.pow 2), lintegral_sq_eq_eLpNorm, ENNReal.toReal_pow]

/-- `∫ f² ≤ c²` when `‖f‖₂ ≤ c`. -/
theorem integral_sq_le_of_eLpNorm_le {f : E → ℝ} (hf : MemLp f 2 volume) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm f 2 volume ≤ ENNReal.ofReal c) : ∫ x, f x ^ 2 ≤ c ^ 2 := by
  rw [integral_sq_eq_eLpNorm hf]
  have := ENNReal.toReal_le_of_le_ofReal hc h
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg this 2

/-- The product of two `L²` functions is integrable. -/
theorem integrable_mul_of_memLp_two {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) :=
  hf.integrable_mul hg

/-- `x ↦ ∫ u(y) k(x − y) dy` is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_conv {u k : E → ℝ} (hu : AEStronglyMeasurable u volume)
    (hk : AEStronglyMeasurable k volume) :
    AEStronglyMeasurable (fun x => ∫ y, u y * k (x - y)) volume := by
  have h := (hu.convolution_integrand (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (ν := volume) hk).integral_prod_right'
  simpa using h

/-- **Young's inequality** `‖u ∗ k‖₂ ≤ ‖u‖₂ ‖k‖₁`. -/
theorem memLp_conv {u k : E → ℝ} (hu : MemLp u 2 volume) (hk : Integrable k) :
    MemLp (fun x => ∫ y, u y * k (x - y)) 2 volume ∧
      eLpNorm (fun x => ∫ y, u y * k (x - y)) 2 volume ≤
        eLpNorm u 2 volume * eLpNorm k 1 volume := by
  have hY := YoungConvolution.eLpNorm_convolution_le (μ := (volume : Measure E)) (k := u) (f := k)
    hu.1 hk.1 (p := 1) (r := 2) (q := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one] at hY
  have e : u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k = fun x => ∫ y, u y * k (x - y) := by
    ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [e] at hY
  refine ⟨⟨aestronglyMeasurable_conv hu.1 hk.1, hY.trans_lt (ENNReal.mul_lt_top hu.2 ?_)⟩, hY⟩
  exact (memLp_one_iff_integrable.2 hk).2

/-! ### The mollifier -/

/-- Evans's standard mollifier on `ℝᴺ`. -/
def stdMoll : E → ℝ := StandardMollifier.std (volume : Measure E)

/-- The mollifier `ρ_ε(z) = ε^{−N} η(z/ε)`. -/
def moll (ε : ℝ) : E → ℝ := fun z => (ε ^ N)⁻¹ * stdMoll (ε⁻¹ • z)

theorem moll_apply (ε : ℝ) (z : E) : moll ε z = (ε ^ N)⁻¹ * stdMoll (ε⁻¹ • z) := rfl

theorem contDiff_moll (ε : ℝ) : ContDiff ℝ ∞ (moll (N := N) ε) :=
  contDiff_const.mul ((StandardMollifier.contDiff_std _).comp (contDiff_const_smul ε⁻¹))

/-- `tsupport ρ_ε ⊆ closedBall 0 ε`. -/
theorem tsupport_moll {ε : ℝ} (hε : 0 < ε) : tsupport (moll (N := N) ε) ⊆ closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  have hz' : (ε ^ N)⁻¹ * stdMoll (ε⁻¹ • z) ≠ 0 := hz
  have h := StandardMollifier.support_std_subset (volume : Measure E) (right_ne_zero_of_mul hz')
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
    inv_mul_le_iff₀ hε, mul_one] at h
  exact mem_closedBall_zero_iff.2 h

theorem hasCompactSupport_moll {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (moll (N := N) ε) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_moll hε)

theorem moll_nonneg {ε : ℝ} (hε : 0 < ε) (z : E) : 0 ≤ moll ε z :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le _)) (StandardMollifier.std_nonneg _ _)

theorem integral_moll {ε : ℝ} (hε : 0 < ε) : ∫ z, moll (N := N) ε z = 1 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) (stdMoll (N := N)) hε.le
  rw [finrank_euclideanSpace_fin] at h
  simp only [moll]
  rw [integral_const_mul, h, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε N).ne',
    one_mul]
  exact StandardMollifier.integral_std _

/-- `‖∇(η(c·))(z)‖ ≤ c ‖∇η(cz)‖`-type bound for the rescaled mollifier. -/
theorem norm_fderiv_moll_le {ε : ℝ} (hε : 0 < ε) {S₁ : ℝ}
    (hS₁ : ∀ z, ‖fderiv ℝ (stdMoll (N := N)) z‖ ≤ S₁) (z : E) :
    ‖fderiv ℝ (moll ε) z‖ ≤ S₁ / ε ^ (N + 1) := by
  have hd : Differentiable ℝ (stdMoll (N := N)) :=
    (StandardMollifier.contDiff_std _).differentiable (by simp)
  have h1 : HasFDerivAt (fun z : E => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have h2 : HasFDerivAt (fun z : E => (ε ^ N)⁻¹ * stdMoll (ε⁻¹ • z)) _ z :=
    ((hd (ε⁻¹ • z)).hasFDerivAt.comp z h1).const_mul (ε ^ N)⁻¹
  have hfun : moll (N := N) ε = fun z => (ε ^ N)⁻¹ * stdMoll (ε⁻¹ • z) := funext (moll_apply ε)
  rw [hfun, h2.fderiv]
  have hS0 : 0 ≤ S₁ := (norm_nonneg _).trans (hS₁ 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, map_smul, norm_mul, norm_inv,
    Real.norm_eq_abs, abs_of_pos (pow_pos hε N), abs_of_pos hε]
  calc (ε ^ N)⁻¹ * (ε⁻¹ * |(fderiv ℝ stdMoll (ε⁻¹ • z)) v|)
      ≤ (ε ^ N)⁻¹ * (ε⁻¹ * (S₁ * ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ stdMoll _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hS₁ _)
          (norm_nonneg _))
    _ = S₁ / ε ^ (N + 1) * ‖v‖ := by rw [pow_succ]; field_simp

/-- **Scaling bounds**: `ρ_ε ≤ S₀ ε^{−N}` and `‖∇ρ_ε‖ ≤ S₁ ε^{−N−1}`. -/
theorem exists_moll_bounds : ∃ S₀ S₁ : ℝ, 0 ≤ S₀ ∧ 0 ≤ S₁ ∧ ∀ ε, 0 < ε → ∀ z : E,
    moll ε z ≤ S₀ / ε ^ N ∧ ‖fderiv ℝ (moll ε) z‖ ≤ S₁ / ε ^ (N + 1) := by
  have hc := StandardMollifier.contDiff_std (volume : Measure E)
  have hcs := StandardMollifier.hasCompactSupport_std (volume : Measure E)
  obtain ⟨S₀, hS₀, hb⟩ := testFn_bound hc hcs
  obtain ⟨S₁, hS₁, hb1⟩ := testFn_fderiv_bound hc hcs
  refine ⟨S₀, S₁, hS₀, hS₁, fun ε hε z => ⟨?_, norm_fderiv_moll_le hε hb1 z⟩⟩
  rw [moll_apply, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb _)) (inv_nonneg.2 (pow_pos hε N).le)

/-- `ρ_ε(z) ≠ 0 → |z| ≤ ε`. -/
theorem norm_le_of_moll_ne_zero {ε : ℝ} (hε : 0 < ε) {z : E} (hz : moll ε z ≠ 0) : ‖z‖ ≤ ε := by
  simpa using tsupport_moll hε (subset_tsupport _ hz)

/-- `∇ρ_ε(z) ≠ 0 → |z| ≤ ε`. -/
theorem norm_le_of_fderiv_moll_ne_zero {ε : ℝ} (hε : 0 < ε) {z : E}
    (hz : fderiv ℝ (moll ε) z ≠ 0) : ‖z‖ ≤ ε := by
  simpa using tsupport_moll hε (support_fderiv_subset ℝ hz)

/-! ### Integrals of the kernel -/

/-- `∫ ∇ρ(x − y) v dy = 0` for a compactly supported `C¹` kernel. -/
theorem integral_fderiv_sub_eq_zero {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (x v : E) : ∫ y, fderiv ℝ ρ (x - y) v = 0 := by
  have hconst : (fun _ : E => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ =
      fun _ => ∫ z, ρ z := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, one_mul]
    exact integral_sub_left_eq_self ρ volume x
  have h1 : LocallyIntegrable (fun _ : E => (1 : ℝ)) volume := locallyIntegrable_const 1
  have hd := hρc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) h1
    (hρ.of_le (by simp)) x
  rw [hconst] at hd
  have h0 := congrArg (· v) (hd.unique (hasFDerivAt_const _ x))
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) h1 (hρc.fderiv ℝ)
    (hρ.continuous_fderiv (by simp)) x v, convolution_def] at h0
  simpa using h0

/-- **Second differences in `L¹`**: `∫ |2ρ(z) − ρ(z+h) − ρ(z−h)| dz ≤ C min(|h|², 1)`. -/
theorem exists_secondDiff_L1 {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    ∃ C, 0 ≤ C ∧ ∀ h : E,
      ∫ z, |2 * ρ z - ρ (z + h) - ρ (z - h)| ≤ C * min (‖h‖ ^ 2) 1 := by
  obtain ⟨A, hA0, hA⟩ := exists_secondDiff_bound hρ hρc
  obtain ⟨R, hR⟩ := hρc.isCompact.isBounded.subset_closedBall (0 : E)
  have hρi : Integrable ρ := testFn_integrable hρ hρc
  set V := (volume (closedBall (0 : E) (|R| + 1))).toReal
  set C := max (4 * ∫ z, |ρ z|) (A * V)
  refine ⟨C, le_max_of_le_right (mul_nonneg hA0 ENNReal.toReal_nonneg), fun h => ?_⟩
  have hc := hρ.continuous
  have hint : Integrable (fun z => |2 * ρ z - ρ (z + h) - ρ (z - h)|) :=
    (((hρi.const_mul 2).sub (hρi.comp_add_right h)).sub (hρi.comp_sub_right h)).abs
  rcases le_total 1 ‖h‖ with h1 | h1
  · -- large `h`: the triangle inequality
    have hm : min (‖h‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith)
    rw [hm, mul_one]
    refine le_trans ?_ (le_max_left _ _)
    calc ∫ z, |2 * ρ z - ρ (z + h) - ρ (z - h)|
        ≤ ∫ z, (2 * |ρ z| + |ρ (z + h)| + |ρ (z - h)|) := by
          refine integral_mono hint ?_ fun z => ?_
          · exact ((hρi.abs.const_mul 2).add (hρi.comp_add_right h).abs).add
              (hρi.comp_sub_right h).abs
          · have := abs_sub (2 * ρ z - ρ (z + h)) (ρ (z - h))
            have := abs_sub (2 * ρ z) (ρ (z + h))
            rw [abs_mul, abs_two] at *; linarith
      _ = 4 * ∫ z, |ρ z| := by
          rw [integral_add (f := fun z => 2 * |ρ z| + |ρ (z + h)|) (g := fun z => |ρ (z - h)|)
            ((hρi.abs.const_mul 2).add (hρi.comp_add_right h).abs)
            (hρi.comp_sub_right h).abs, integral_add (f := fun z => 2 * |ρ z|)
            (g := fun z => |ρ (z + h)|) (hρi.abs.const_mul 2)
            (hρi.comp_add_right h).abs, integral_const_mul,
            integral_add_right_eq_self (fun z => |ρ z|) h,
            integral_sub_right_eq_self (fun z => |ρ z|) h]
          ring
  · -- small `h`: the Taylor bound on the support
    have hm : min (‖h‖ ^ 2) 1 = ‖h‖ ^ 2 := min_eq_left (by nlinarith [norm_nonneg h])
    rw [hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hsupp : ∀ z, |2 * ρ z - ρ (z + h) - ρ (z - h)| ≤
        (closedBall (0 : E) (|R| + 1)).indicator (fun _ => A * ‖h‖ ^ 2) z := by
      intro z
      by_cases hz : z ∈ closedBall (0 : E) (|R| + 1)
      · rw [indicator_of_mem hz]; exact (hA z h).1
      · rw [indicator_of_notMem hz]
        have hz' : |R| + 1 < ‖z‖ := by simpa using hz
        have e : ∀ u : E, |R| < ‖u‖ → ρ u = 0 := fun u hu => by
          by_contra hne
          have := hR (subset_tsupport _ hne)
          simp only [mem_closedBall, dist_zero_right] at this
          linarith [le_abs_self R]
        have h1' : ‖z + h‖ ≥ ‖z‖ - ‖h‖ := by
          have := norm_sub_norm_le z (-h); simp at this; linarith [norm_add_le z h,
            norm_sub_norm_le z (-h)]
        have h2' : ‖z - h‖ ≥ ‖z‖ - ‖h‖ := by linarith [norm_sub_norm_le z h]
        rw [e z (by linarith), e (z + h) (by linarith), e (z - h) (by linarith)]
        simp
    calc ∫ z, |2 * ρ z - ρ (z + h) - ρ (z - h)|
        ≤ ∫ z, (closedBall (0 : E) (|R| + 1)).indicator (fun _ => A * ‖h‖ ^ 2) z :=
          integral_mono hint ((integrableOn_const (C := A * ‖h‖ ^ 2)
            measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall) hsupp
      _ = A * V * ‖h‖ ^ 2 := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            measureReal_def]
          ring
