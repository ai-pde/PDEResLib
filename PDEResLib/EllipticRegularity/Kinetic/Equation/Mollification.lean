import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import PDEResLib.EllipticRegularity.Kinetic.Equation.Subsolutions

/-!
# Mollification on the Galilean group

The mean `∫ ρ(ζ) f(ζ ∘ z) dζ = ∫ ρ(w ∘ z⁻¹) f(w) dw` of the left translates of `f`. The second form
shows that it is smooth in `z`, and that an invariant derivative in `z` is minus the same invariant
derivative of the kernel in `w`. So the mollification commutes with `∂ₜ + v · ∇ₓ` and with `∇ᵥ`
without a commutator.

## Main definitions

* `mollify ρ f`: the mollification.

## Main results

* `contDiff_mollify`, `fderiv_mollify`: smoothness, and the invariant derivatives.
* `transport_mollify`, `vDiv_mollify`: the transport derivative and the velocity divergence.
* `eLpNorm_mollify_sub_le`: the error in `Lᵖ` is at most the largest error of a translation.
* `tendsto_eLpNorm_mollify_sub`, `tendsto_eLpNorm_mollify_indicator_sub`: convergence in `Lᵖ`,
  globally and on compact sets.
* `tendsto_eLpNorm_comp_kmul_sub`: left translations are continuous in `Lᵖ`.
* `mollify_mem`: the mollification stays in closed convex sets.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : Phase d → ℝ}
  {N V : Set (Phase d)} {f : Phase d → E}

/-- The mollification `∫ ρ(w ∘ z⁻¹) f(w) dw` of `f` by left translations. -/
def mollify (ρ : Phase d → ℝ) (f : Phase d → E) (z : Phase d) : E :=
  ∫ w, ρ (kmul w (kinv z)) • f w

/-- Every neighbourhood of a point contains the support of a smooth probability density. -/
theorem exists_isTest_integral_eq_one {z : Phase d} (hN : N ∈ 𝓝 z) :
    ∃ ρ, IsTest N ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ ∫ ζ, ρ ζ = 1 := by
  obtain ⟨r, hr, hN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  let b : ContDiffBump z := ⟨r / 2, r, by positivity, by linarith⟩
  exact ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed,
    b.tsupport_normed_eq.trans_subset hN⟩, b.nonneg_normed, b.integral_normed⟩

/-- Smooth probability densities whose supports shrink to the origin, and move a compact set `K`
only inside an open set `V`. -/
theorem exists_seq_isTest {K : Set (Phase d)} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (N : ℕ → Set (Phase d)) (ρ : ℕ → Phase d → ℝ), (∀ n, IsTest (N n) (ρ n)) ∧
      (∀ n ζ, 0 ≤ ρ n ζ) ∧ (∀ n, ∫ ζ, ρ n ζ = 1) ∧ Tendsto N atTop (𝓝 0).smallSets ∧
      ∀ n, ∀ z ∈ K, ∀ ζ ∈ N n, kmul ζ z ∈ V := by
  have hN : {ζ | ∀ z ∈ K, kmul ζ z ∈ V} ∈ 𝓝 0 :=
    hK.eventually_forall_of_forall_eventually fun z hz ↦
      (contDiff_kmul.continuous.tendsto (0, z)).eventually (hV.mem_nhds (by simpa using hKV hz))
  obtain ⟨N, hN, hN'⟩ := ((𝓝 0).basis_sets.restrict_subset hN).exists_antitone_subbasis
  choose ρ hρ h0 h1 using fun n ↦ exists_isTest_integral_eq_one (hN n).1
  exact ⟨N, ρ, hρ, h0, h1, hN'.tendsto_smallSets, fun n z hz ζ hζ ↦ (hN n).2 hζ z hz⟩

/-- The mollification is the mean `∫ ρ(ζ) f(ζ ∘ z) dζ` of the left translates. -/
theorem mollify_eq_integral (ρ : Phase d → ℝ) (f : Phase d → E) (z : Phase d) :
    mollify ρ f z = ∫ ζ, ρ ζ • f (kmul ζ z) := by
  have hc : Continuous fun ζ ↦ kmul ζ z :=
    contDiff_kmul.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Function.Injective fun ζ ↦ kmul ζ z := fun a b h ↦ by
    simpa [kmul_assoc] using congrArg (kmul · (kinv z)) h
  rw [mollify, ← (measurePreserving_kmul_right z).integral_comp (hc.measurableEmbedding hi)]
  simp [kmul_assoc]

/-- The kernel `w ↦ ρ(w ∘ z⁻¹)` is a test function in `V` if `supp ρ ∘ z ⊆ V`. -/
theorem IsTest.comp_kmul_kinv (hρ : IsTest N ρ) {z : Phase d} (hz : ∀ ζ ∈ N, kmul ζ z ∈ V) :
    IsTest V fun w ↦ ρ (kmul w (kinv z)) := by
  have hT : IsCompact ((fun ζ ↦ kmul ζ z) '' tsupport ρ) := hρ.hasCompactSupport.isCompact.image
    (contDiff_kmul.continuous.comp (continuous_id.prodMk continuous_const))
  have h0 (w) (hw : w ∉ (fun ζ ↦ kmul ζ z) '' tsupport ρ) : ρ (kmul w (kinv z)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hw ⟨_, h, by simp [kmul_assoc]⟩
  refine ⟨hρ.contDiff.comp (contDiff_kmul.comp (contDiff_id.prodMk contDiff_const)),
    .intro hT h0, (closure_minimal (fun w hw ↦ ?_) hT.isClosed).trans ?_⟩
  · exact not_imp_comm.1 (h0 w) hw
  · exact image_subset_iff.2 fun ζ hζ ↦ hz ζ (hρ.tsupport_subset hζ)

/-- The two invariant derivatives of `ρ(w ∘ z⁻¹)`, in `z` and in `w`, are opposite. -/
theorem fderiv_comp_kmul_kinv (hρ : Differentiable ℝ ρ) (z w q : Phase d) :
    fderiv ℝ (fun z ↦ ρ (kmul w (kinv z))) z (q.1, q.2.1 + q.1 • z.2.2, q.2.2) =
      -fderiv ℝ (fun w ↦ ρ (kmul w (kinv z))) w (q.1, q.2.1 + q.1 • w.2.2, q.2.2) := by
  have hs (z : Phase d) : HasFDerivAt (fun z : Phase d ↦ z.2) (.snd ℝ _ _) z := hasFDerivAt_snd
  have hk : HasFDerivAt (kinv : Phase d → Phase d) _ z := hasFDerivAt_fst.fun_neg.prodMk
    (((hs z).fst.fun_neg.fun_add (hasFDerivAt_fst.fun_smul (hs z).snd)).prodMk (hs z).snd.fun_neg)
  have h1 : HasFDerivAt (fun z ↦ ρ (kmul w (kinv z))) _ z :=
    (hρ _).hasFDerivAt.comp z ((hasFDerivAt_kmul w _).comp z hk)
  have h2 : HasFDerivAt (fun w ↦ ρ (kmul w (kinv z))) _ w := (hρ _).hasFDerivAt.comp w
    ((hasFDerivAt_fst.add_const _).prodMk ((((hs w).fst.add_const _).fun_add
      ((hs w).snd.fun_const_smul _)).prodMk ((hs w).snd.add_const _)))
  simp only [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ← map_neg]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [kinv]
  module

/-- The kernel, as a family of functions for a convolution with a parameter, is supported in a
fixed compact set for bounded `z`. -/
private theorem exists_isCompact_kernel_eq_zero (hρ : HasCompactSupport ρ) (R : ℝ) :
    ∃ k : Set (Phase d), IsCompact k ∧
      ∀ z x, z ∈ Metric.ball 0 R → x ∉ k → ρ (kmul (-x) (kinv z)) = 0 := by
  refine ⟨(fun q : Phase d × Phase d ↦ -kmul q.1 q.2) '' (tsupport ρ ×ˢ Metric.closedBall 0 R),
    (hρ.isCompact.prod (isCompact_closedBall 0 R)).image contDiff_kmul.continuous.neg,
    fun z x hz hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      hx ⟨(_, z), ⟨h, Metric.ball_subset_closedBall hz⟩, by
        change -kmul (kmul (-x) (kinv z)) z = x
        simp [-Prod.neg_mk, kmul_assoc]⟩⟩

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_mollify (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f) : ContDiff ℝ ∞ (mollify ρ f) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  obtain ⟨k, hk, h0⟩ := exists_isCompact_kernel_eq_zero hρc (‖z‖ + 1)
  have h := contDiffOn_convolution_right_with_param_comp (μ := volume) (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ).flip (v := fun _ ↦ (0 : Phase d)) contDiffOn_const
    Metric.isOpen_ball hk h0 hf (hρ.comp (contDiff_kmul.comp
      (contDiff_snd.neg.prodMk (contDiff_kinv.comp contDiff_fst)))).contDiffOn
  simp only [convolution, zero_sub, neg_neg] at h
  exact h.contDiffAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The derivative of the mollification falls on the kernel. -/
theorem fderiv_mollify_apply (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f) (z q : Phase d) :
    fderiv ℝ (mollify ρ f) z q = ∫ w, fderiv ℝ (fun z ↦ ρ (kmul w (kinv z))) z q • f w := by
  obtain ⟨k, hk, h0⟩ := exists_isCompact_kernel_eq_zero hρc (‖z‖ + 1)
  let g : Phase d → Phase d → ℝ := fun z x ↦ ρ (kmul (-x) (kinv z))
  have hg : ContDiff ℝ ∞ ↿g := hρ.comp (contDiff_kmul.comp
    (contDiff_snd.neg.prodMk (contDiff_kinv.comp contDiff_fst)))
  have hz : z ∈ Metric.ball 0 (‖z‖ + 1) := by simp
  have hs : HasCompactSupport fun x ↦ fderiv ℝ ↿g (z, x) := .intro hk fun x hx ↦ by
    have h : ↿g =ᶠ[𝓝 (z, x)] 0 := by
      filter_upwards [(Metric.isOpen_ball.prod hk.isClosed.isOpen_compl).mem_nhds ⟨hz, hx⟩]
        with y hy using h0 _ _ hy.1 hy.2
    simp [h.fderiv_eq]
  have h := (hasFDerivAt_convolution_right_with_param (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ).flip Metric.isOpen_ball hk h0 hf
    (hg.of_le (by simp)).contDiffOn (z, 0) hz).comp z (hasFDerivAt_prodMk_left z 0)
  have hi := hs.convolutionExists_right (μ := volume)
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.precompR (Phase d × Phase d)) hf
    ((hg.continuous_fderiv (by simp)).comp (by fun_prop)) 0
  simp only [convolution, zero_sub, neg_neg, Function.comp_def] at h
  rw [HasFDerivAt.fderiv (f := mollify ρ f) h, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply (by simpa [ConvolutionExistsAt] using hi)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have h' := (hg.differentiable (by simp) (z, -w)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z _)
  have he : ↿g ∘ (fun z ↦ (z, -w)) = fun z ↦ ρ (kmul w (kinv z)) := by
    funext z; exact congrArg (fun w ↦ ρ (kmul w _)) (neg_neg w)
  simp [← he, h'.fderiv]
  rfl

/-- An invariant derivative of the mollification is minus the integral of `f` against the same
derivative of the kernel. -/
theorem fderiv_mollify (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f) (z q : Phase d) :
    fderiv ℝ (mollify ρ f) z (q.1, q.2.1 + q.1 • z.2.2, q.2.2) =
      -∫ w, fderiv ℝ (fun w ↦ ρ (kmul w (kinv z))) w (q.1, q.2.1 + q.1 • w.2.2, q.2.2) • f w := by
  simp_rw [fderiv_mollify_apply hρ hρc hf, fderiv_comp_kmul_kinv (hρ.differentiable (by simp)),
    neg_smul, integral_neg]

/-- The transport derivative of the mollification. -/
theorem transport_mollify {f : Phase d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f) (z : Phase d) :
    transport (mollify ρ f) z = -∫ w, f w * transport (fun w ↦ ρ (kmul w (kinv z))) w := by
  simpa [transport, mul_comm] using fderiv_mollify hρ hρc hf z (1, 0, 0)

/-- The pairing of a field with the velocity gradient in coordinates. -/
theorem inner_vGrad_eq_sum (v : EuclideanSpace ℝ (Fin d)) (φ : Phase d → ℝ) (z : Phase d) :
    inner ℝ v (vGrad φ z) = ∑ i, fderiv ℝ φ z (0, 0, EuclideanSpace.single i 1) * v i := by
  simp [← inner_vGrad, PiLp.inner_apply]

/-- A derivative of a test function times a locally integrable function is integrable. -/
theorem IsTest.integrable_fderiv_smul (hρ : IsTest N ρ) (hf : LocallyIntegrable f)
    {X : Phase d → Phase d} (hX : Continuous X) : Integrable fun w ↦ fderiv ℝ ρ w (X w) • f w :=
  hf.integrable_smul_left_of_hasCompactSupport
    ((hρ.contDiff.continuous_fderiv (by simp)).clm_apply hX)
    ((hρ.hasCompactSupport.fderiv ℝ).mono fun w hw h ↦ hw (by simp [h]))

section Divergence

variable {S : Phase d → EuclideanSpace ℝ (Fin d)}

/-- One term of the pairing of a field with the velocity gradient of a test function. -/
private theorem IsTest.integrable_fderiv_mul (hρ : IsTest N ρ) (hS : LocallyIntegrable S)
    (i : Fin d) : Integrable fun w ↦ fderiv ℝ ρ w (0, 0, EuclideanSpace.single i 1) * S w i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hρ.integrable_fderiv_smul hS continuous_const)

/-- The pairing of a field with the velocity gradient of a test function is integrable. -/
theorem IsTest.integrable_inner_vGrad (hρ : IsTest N ρ) (hS : LocallyIntegrable S) :
    Integrable fun w ↦ inner ℝ (S w) (vGrad ρ w) := by
  simp_rw [inner_vGrad_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ hρ.integrable_fderiv_mul hS i

/-- The velocity divergence of the mollification. -/
theorem vDiv_mollify (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hS : LocallyIntegrable S)
    (z : Phase d) :
    vDiv (mollify ρ S) z = -∫ w, inner ℝ (S w) (vGrad (fun w ↦ ρ (kmul w (kinv z))) w) := by
  have hk := (IsTest.mk hρ hρc (subset_univ _)).comp_kmul_kinv (z := z) fun _ _ ↦ mem_univ _
  simp_rw [inner_vGrad_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ hk.integrable_fderiv_mul hS i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := fderiv_mollify hρ hρc hS z (0, 0, .single i 1)
  simp only [zero_smul, add_zero] at h
  rw [h, PiLp.neg_apply]
  exact congrArg Neg.neg ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (hk.integrable_fderiv_smul hS continuous_const)).symm

end Divergence

/-! ### Convergence and bounds -/

omit [NormedSpace ℝ E] in
/-- **Left translations are continuous in `Lᵖ`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_comp_kmul_sub {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p volume) :
    Tendsto (fun ζ ↦ eLpNorm (fun z ↦ f (kmul ζ z) - f z) p volume) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let T (ζ : Phase d) : C(Phase d, Phase d) :=
    ⟨kmul ζ, contDiff_kmul.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hT (ζ) : MeasurePreserving (T ζ) volume volume := measurePreserving_kmul_left ζ
  have h := (tendsto_const_nhds (x := hf.toLp f)).compMeasurePreservingLp
    ((ContinuousMap.continuous_of_continuous_uncurry T contDiff_kmul.continuous).tendsto 0)
    hT (hT 0) hp'
  simp_rw [Lp.toLp_compMeasurePreserving hf, Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at h
  simpa [T, Function.comp_def, Pi.sub_def] using h

/-- The integrand of the mollification is integrable. -/
theorem integrable_smul_comp_kmul (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hf : Integrable f) (z : Phase d) : Integrable fun ζ ↦ ρ ζ • f (kmul ζ z) := by
  obtain ⟨C, hC⟩ := hρ.bounded_above_of_compact_support hρc
  exact ((measurePreserving_kmul_right z).integrable_comp_of_integrable hf).bdd_smul C
    hρ.aestronglyMeasurable (.of_forall hC)

/-- **The error of the mollification** in `Lᵖ` is at most the largest error of a translation by
an element of the support of the kernel. -/
theorem eLpNorm_mollify_sub_le [CompleteSpace E] (hρ : IsTest N ρ) (h0 : ∀ ζ, 0 ≤ ρ ζ)
    (h1 : ∫ ζ, ρ ζ = 1) (hf : Integrable f) {p δ : ℝ≥0∞} (hp : 1 ≤ p)
    (hδ : ∀ ζ ∈ N, eLpNorm (fun z ↦ f (kmul ζ z) - f z) p volume ≤ δ) :
    eLpNorm (mollify ρ f - f) p volume ≤ δ := by
  have hc := hρ.contDiff.continuous
  have hi := hc.integrable_of_hasCompactSupport hρ.hasCompactSupport (μ := volume)
  have he (z) : (mollify ρ f - f) z = ∫ ζ, ρ ζ • (f (kmul ζ z) - f z) := by
    simp_rw [smul_sub]
    rw [integral_sub (integrable_smul_comp_kmul hc hρ.hasCompactSupport hf z) (hi.smul_const _),
      integral_smul_const, h1, one_smul, Pi.sub_apply, mollify_eq_integral]
  have hm : QuasiMeasurePreserving (fun q : Phase d × Phase d ↦ kmul q.2 q.1)
      (volume.prod volume) volume :=
    .prod_of_left (contDiff_kmul.continuous.comp continuous_swap).aemeasurable
      (.of_forall fun ζ ↦ (measurePreserving_kmul_left ζ).quasiMeasurePreserving)
  rw [funext he]
  refine (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable
    (f := fun q : Phase d × Phase d ↦ ρ q.2 • (f (kmul q.2 q.1) - f q.1))
    (hc.aestronglyMeasurable.comp_snd.smul
      ((hf.1.comp_quasiMeasurePreserving hm).sub hf.1.comp_fst)) hp).trans ?_
  calc _ ≤ ∫⁻ ζ, ‖ρ ζ‖ₑ * δ := lintegral_mono fun ζ ↦ by
        refine (eLpNorm_const_smul_le (c := ρ ζ)).trans ?_
        by_cases hζ : ζ ∈ N
        · gcongr; exact hδ ζ hζ
        · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hζ (hρ.tsupport_subset h)]
    _ = δ := by
        rw [lintegral_mul_const _ hc.measurable.eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
        simp [Real.norm_of_nonneg (h0 _), h1]

/-- **Mollifications converge in `Lᵖ`**, `1 ≤ p < ∞`, when the supports of the kernels shrink to the
origin. -/
theorem tendsto_eLpNorm_mollify_sub [CompleteSpace E] {ι : Type*} {l : Filter ι}
    {N : ι → Set (Phase d)} {ρ : ι → Phase d → ℝ} (hρ : ∀ i, IsTest (N i) (ρ i))
    (h0 : ∀ i ζ, 0 ≤ ρ i ζ) (h1 : ∀ i, ∫ ζ, ρ i ζ = 1) (hN : Tendsto N l (𝓝 0).smallSets)
    (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hfp : MemLp f p volume) :
    Tendsto (fun i ↦ eLpNorm (mollify (ρ i) f - f) p volume) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  filter_upwards [hN.eventually (ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_comp_kmul_sub hp hp' hfp) ε hε).smallSets] with i hi
  exact eLpNorm_mollify_sub_le (hρ i) (h0 i) (h1 i) hf hp hi

omit [NormedSpace ℝ E] in
/-- A function in `Lᵖ` of a compact set is integrable after extension by zero. -/
theorem integrable_indicator_of_memLp {L : Set (Phase d)} (hL : IsCompact L) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict L)) : Integrable (L.indicator f) :=
  have : IsFiniteMeasure (volume.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
  (integrable_indicator_iff hL.measurableSet).2 (hf.integrable hp)

/-- **Local convergence of mollifications**: for `f ∈ Lᵖ(L)` the mollifications of the extension by
zero converge in `Lᵖ(K)`, `K ⊆ L`. -/
theorem tendsto_eLpNorm_mollify_indicator_sub [CompleteSpace E] {ι : Type*} {l : Filter ι}
    {N : ι → Set (Phase d)} {ρ : ι → Phase d → ℝ} (hρ : ∀ i, IsTest (N i) (ρ i))
    (h0 : ∀ i ζ, 0 ≤ ρ i ζ) (h1 : ∀ i, ∫ ζ, ρ i ζ = 1) (hN : Tendsto N l (𝓝 0).smallSets)
    {K L : Set (Phase d)} (hK : MeasurableSet K) (hL : IsCompact L) (hKL : K ⊆ L) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hf : MemLp f p (volume.restrict L)) :
    Tendsto (fun i ↦ eLpNorm (mollify (ρ i) (L.indicator f) - f) p (volume.restrict K)) l
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_mollify_sub hρ h0 h1 hN (integrable_indicator_of_memLp hL hp hf) hp hp'
      ((memLp_indicator_iff_restrict hL.measurableSet.nullMeasurableSet).2 hf))
    (fun _ ↦ zero_le) fun i ↦ ?_
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hK] with z hz
  simp [hKL hz]

/-- **The mollification stays in closed convex sets.** -/
theorem mollify_mem [CompleteSpace E] (hρ : IsTest N ρ) (h0 : ∀ ζ, 0 ≤ ρ ζ) (h1 : ∫ ζ, ρ ζ = 1)
    (hf : Integrable f) {I : Set E} (hI : IsClosed I) (hIc : Convex ℝ I)
    (hfI : ∀ᵐ z, z ∈ V → f z ∈ I) {z : Phase d} (hz : ∀ ζ ∈ N, kmul ζ z ∈ V) :
    mollify ρ f z ∈ I := by
  have hm : Measurable fun ζ ↦ ENNReal.ofReal (ρ ζ) :=
    hρ.contDiff.continuous.measurable.ennreal_ofReal
  have hi := integrable_smul_comp_kmul hρ.contDiff.continuous hρ.hasCompactSupport hf z
  have : IsProbabilityMeasure (volume.withDensity fun ζ ↦ ENNReal.ofReal (ρ ζ)) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hρ.contDiff.continuous.integrable_of_hasCompactSupport hρ.hasCompactSupport)
      (.of_forall h0), h1, ENNReal.ofReal_one]⟩
  have he := integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ by simp)
    (μ := volume) fun ζ ↦ f (kmul ζ z)
  simp only [ENNReal.toReal_ofReal (h0 _)] at he
  rw [mollify_eq_integral, ← he]
  refine hIc.integral_mem hI ((ae_withDensity_iff hm).2 ?_) ?_
  · filter_upwards [(measurePreserving_kmul_right z).quasiMeasurePreserving.ae hfI] with ζ h hζ
    exact h (hz ζ (hρ.tsupport_subset (subset_tsupport _ fun h ↦ hζ (by simp [h]))))
  · rw [integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ ↦ by simp)]
    simpa only [ENNReal.toReal_ofReal (h0 _)] using hi

end EllipticRegularity.Kinetic
