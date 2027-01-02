import PDEResLib.EllipticRegularity.Kinetic.Equation.Approximation
import PDEResLib.EllipticRegularity.Kinetic.Equation.Limits

/-!
# The chain rule for kinetic subsolutions

If `f` is a subsolution with values in `I` and `Φ' ≥ 0` on `I`, then `Φ(f)` is a subsolution with
velocity gradient `Φ'(f) H`, flux `Φ'(f) S` and source `Φ'(f) g - Φ''(f) S · H`.

## Main results

* `IsKineticSub.comp`: the chain rule.
-/

open MeasureTheory Set Filter Topology PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U : Set (Phase d)} {f g : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}

/-- The chain rule for smooth subsolutions. -/
private theorem integral_comp_le {φ F G Φ : _ → ℝ} {S : Phase d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsTest univ φ) (h0 : ∀ z, 0 ≤ φ z) (hF : ContDiff ℝ ∞ F) (hS : ContDiff ℝ ∞ S)
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ 2 Φ) (hΦ0 : ∀ z ∈ tsupport φ, 0 ≤ deriv Φ (F z))
    (hle : ∀ z ∈ tsupport φ, transport F z ≤ vDiv S z + G z) :
    ∫ z, (-(Φ (F z) * transport φ z) + inner ℝ (deriv Φ (F z) • S z) (vGrad φ z)) ≤
      ∫ z, (deriv Φ (F z) * G z - deriv (deriv Φ) (F z) * inner ℝ (S z) (vGrad F z)) * φ z := by
  have hφ1 := hφ.contDiff.of_le (m := 1) (by simp)
  have hF1 := hF.of_le (m := 1) (by simp)
  have hS1 := hS.of_le (m := 1) (by simp)
  have hΦ1 : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv (n := 1).1 hΦ).2.2
  have hc : ContDiff ℝ 1 fun z ↦ φ z * deriv Φ (F z) := hφ1.mul (hΦ1.comp hF1)
  have dφ := hφ1.differentiable one_ne_zero
  have dF := hF1.differentiable one_ne_zero
  have h1 := (congrArg (integral volume) (funext fun z ↦ transport_mul_comp (dφ z)
    (hΦ.differentiable two_ne_zero) (dF z))).symm.trans (integral_transport_eq_zero
      (hφ1.mul ((hΦ.of_le one_le_two).comp hF1)) hφ.hasCompactSupport.mul_right)
  have h2 := (congrArg (integral volume) (funext fun z ↦ (vDiv_smul
    (hc.differentiable one_ne_zero z)
    (hS1.differentiable one_ne_zero z)).trans (congrArg (fun w ↦ _ + inner ℝ (S z) w)
      (vGrad_mul_comp (dφ z) (hΦ1.differentiable one_ne_zero) (dF z))))).symm.trans
        (integral_vDiv_eq_zero (hc.smul hS1) hφ.hasCompactSupport.mul_right.smul_right)
  have cφ := hφ.contDiff
  have c0 := hΦ.continuous
  have c1 := hΦ1.continuous
  have c2 := hΦ1.continuous_deriv le_rfl
  have cF := hF.continuous
  have cS := hS.continuous
  have cG := hG.continuous
  have int {u : Phase d → ℝ} (hu : Continuous u) (h : ∀ z ∉ tsupport φ, u z = 0) : Integrable u :=
    hu.integrable_of_hasCompactSupport (.intro hφ.hasCompactSupport.isCompact h)
  have z0 {z : Phase d} (hz : z ∉ tsupport φ) :=
    And.intro (image_eq_zero_of_notMem_tsupport hz)
      (And.intro (transport_of_notMem_tsupport hz) (vGrad_of_notMem_tsupport hz))
  have h3 := (integral_sub (int (by fun_prop) fun z hz ↦ by simp [z0 hz])
    (int (by fun_prop) fun z hz ↦ by simp [z0 hz])).trans (sub_eq_zero.2 (h1.trans h2.symm))
  rw [← sub_nonneg, ← integral_sub (int (by fun_prop) fun z hz ↦ by simp [z0 hz])
    (int (by fun_prop) fun z hz ↦ by simp [z0 hz]), ← h3]
  refine integral_mono (int (by fun_prop) fun z hz ↦ by simp [z0 hz])
    (int (by fun_prop) fun z hz ↦ by simp [z0 hz]) fun z ↦ ?_
  by_cases hz : z ∈ tsupport φ
  · simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (hle z hz) (mul_nonneg (h0 z) (hΦ0 z hz))]
  · simp [z0 hz]

/-- `Φ(f)` is a subsolution near a compact set for a smooth subsolution `f`. -/
private theorem isKineticSub_comp_of_contDiff {V : Set (Phase d)} {F G : Phase d → ℝ} {Φ : ℝ → ℝ}
    {S : Phase d → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ ∞ F) (hS : ContDiff ℝ ∞ S)
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ 2 Φ) (hΦ0 : ∀ z ∈ V, 0 ≤ deriv Φ (F z))
    (hle : ∀ z ∈ V, transport F z ≤ vDiv S z + G z) :
    IsKineticSub V (fun z ↦ Φ (F z)) (fun z ↦ deriv Φ (F z) • vGrad F z)
      (fun z ↦ deriv Φ (F z) • S z)
      (fun z ↦ deriv Φ (F z) * G z - deriv (deriv Φ) (F z) * inner ℝ (S z) (vGrad F z)) := by
  have hΦ1 : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv (n := 1).1 hΦ).2.2
  have c0 := hΦ.continuous
  have c1 := hΦ1.continuous
  have c2 := hΦ1.continuous_deriv le_rfl
  have cF := hF.continuous
  have cS := hS.continuous
  have cG := hG.continuous
  refine ⟨fun K _ hK ↦ ?_, fun K _ hK ↦ ?_, fun K _ hK ↦ ?_, fun K _ hK ↦ ?_, fun φ hφ w ↦ ?_,
    fun φ hφ h0 ↦ integral_comp_le (hφ.mono (subset_univ _)) h0 hF hS hG hΦ
      (fun z hz ↦ hΦ0 z (hφ.tsupport_subset hz)) fun z hz ↦ hle z (hφ.tsupport_subset hz)⟩
  any_goals exact memLp_restrict_of_continuousOn hK (by fun_prop)
  · exact ContinuousOn.integrableOn_compact hK (by fun_prop)
  · have dφ := (hφ.contDiff.of_le (m := 1) (by simp))
    have h1 := integral_inner_vGrad_eq_zero (dφ.mul ((hΦ.of_le one_le_two).comp
      (hF.of_le (m := 1) (by simp)))) hφ.hasCompactSupport.mul_right w
    have cφ := hφ.contDiff
    have int {u : Phase d → ℝ} (hu : Continuous u) (h : ∀ z ∉ tsupport φ, u z = 0) :
        Integrable u := hu.integrable_of_hasCompactSupport (.intro hφ.hasCompactSupport.isCompact h)
    rw [← add_eq_zero_iff_eq_neg, ← integral_add
      (int (by fun_prop) fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz])
      (int (by fun_prop) fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]), ← h1]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [show vGrad (fun x ↦ φ x * (Φ ∘ F) x) z = _ from vGrad_mul_comp
      (dφ.differentiable one_ne_zero z) (hΦ.differentiable two_ne_zero)
      (hF.differentiable (by simp) z)]
    simp only [inner_add_left, real_inner_smul_left]
    ring

/-- Smooth functions with `(∂ₜ + v·∇ₓ) F ≤ ∇ᵥ·S + G` on `V` are weak subsolutions. -/
theorem isKineticSub_of_contDiff {V : Set (Phase d)} {F G : Phase d → ℝ}
    {S : Phase d → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ ∞ F) (hS : ContDiff ℝ ∞ S)
    (hG : ContDiff ℝ ∞ G) (hle : ∀ z ∈ V, transport F z ≤ vDiv S z + G z) :
    IsKineticSub V F (vGrad F) S G := by
  simpa using isKineticSub_comp_of_contDiff (Φ := id) hF hS hG contDiff_id (by simp) hle

/-- `uₙ - ⟪aₙ, bₙ⟫` converges in `L¹` if `uₙ` does, and `aₙ`, `bₙ` converge in `L²`. -/
private theorem tendsto_eLpNorm_sub_inner {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : ℕ → α → ℝ} {u₀ : α → ℝ} {a b : ℕ → α → V}
    {a₀ b₀ : α → V} (ha : MemLp a₀ 2 μ) (hb : MemLp b₀ 2 μ)
    (ma : ∀ n, AEStronglyMeasurable (a n) μ) (mb : ∀ n, AEStronglyMeasurable (b n) μ)
    (tu : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) 1 μ) atTop (𝓝 0))
    (ta : Tendsto (fun n ↦ eLpNorm (fun x ↦ a n x - a₀ x) 2 μ) atTop (𝓝 0))
    (tb : Tendsto (fun n ↦ eLpNorm (fun x ↦ b n x - b₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (u n x - inner ℝ (a n x) (b n x)) -
      (u₀ x - inner ℝ (a₀ x) (b₀ x))) 1 μ) atTop (𝓝 0) := by
  have h := (-(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)).tendsto_eLpNorm_bilin_sub le_rfl ha hb
    (.of_forall ma) (.of_forall mb) ta tb
  refine (tendsto_eLpNorm_add_sub_add tu h).congr fun n ↦
    congrArg (eLpNorm · 1 μ) (funext fun x ↦ ?_)
  simp only [neg_apply, sub_eq_add_neg]
  rfl

/-- Bounded continuous functions of an almost everywhere convergent sequence, times an `Lᵖ`
convergent sequence, converge in `Lᵖ`. -/
private theorem tendsto_eLpNorm_comp_smul_sub {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {c : ℝ → ℝ}
    (hc : Continuous c) {B : ℝ} (hB : ∀ s, |c s| ≤ B) {F : ℕ → α → ℝ} {f : α → ℝ}
    (mF : ∀ n, AEStronglyMeasurable (F n) μ) (hF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    {a : ℕ → α → V} {a₀ : α → V} (ma : ∀ n, AEStronglyMeasurable (a n) μ) (ha : MemLp a₀ p μ)
    (ta : Tendsto (fun n ↦ eLpNorm (fun x ↦ a n x - a₀ x) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ c (F n x) • a n x - c (f x) • a₀ x) p μ) atTop (𝓝 0) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).tendsto_eLpNorm_bilin_sub_of_ae_tendsto hp hp'
    (fun n ↦ hc.comp_aestronglyMeasurable (mF n)) ma ha (fun _ _ ↦ hB _)
    (hF.mono fun _ hx ↦ (hc.tendsto _).comp hx) ta

/-- A bounded multiple of an `Lᵖ` function is in `Lᵖ`. -/
private theorem memLp_smul_of_bound {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} {c : α → ℝ} {a : α → V} {B : ℝ}
    (hc : AEStronglyMeasurable c μ) (hB : ∀ x, |c x| ≤ B) (ha : MemLp a p μ) :
    MemLp (fun x ↦ c x • a x) p μ :=
  ha.of_le_mul (c := B) (hc.smul ha.aestronglyMeasurable) <| .of_forall fun x ↦ by
    rw [norm_smul]; gcongr; exact hB x

/-- A bound of the derivative is a Lipschitz constant. -/
private theorem abs_sub_le_of_abs_deriv_le {Φ : ℝ → ℝ} {B : ℝ} (hΦ : Differentiable ℝ Φ)
    (hB : ∀ s, |deriv Φ s| ≤ B) (s t : ℝ) : ‖Φ s - Φ t‖ ≤ B * ‖s - t‖ :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hΦ x) (fun x _ ↦ hB x) (mem_univ _)
    (mem_univ _)

/-- The approximation of `Φ(f)` on a compact set by `Φ` of smooth subsolutions. -/
private theorem IsKineticSub.exists_approx_comp (h : IsKineticSub U f H S g) (hU : IsOpen U)
    {I : Set ℝ} (hI : IsClosed I) (hIc : Convex ℝ I) (hfI : ∀ᵐ z ∂volume.restrict U, f z ∈ I)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {B : ℝ} (hB : ∀ s, |deriv Φ s| ≤ B)
    (hB' : ∀ s, |deriv (deriv Φ) s| ≤ B) (hΦ0 : ∀ s ∈ I, 0 ≤ deriv Φ s) {K : Set (Phase d)}
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ (F G : ℕ → Phase d → ℝ) (H' S' : ℕ → Phase d → EuclideanSpace ℝ (Fin d)),
      (∀ n, IsKineticSub K (F n) (H' n) (S' n) (G n)) ∧
      Tendsto (fun n ↦ eLpNorm (F n - fun z ↦ Φ (f z)) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (H' n - fun z ↦ deriv Φ (f z) • H z) 2 (volume.restrict K)) atTop
        (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (S' n - fun z ↦ deriv Φ (f z) • S z) 2 (volume.restrict K)) atTop
        (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (G n - fun z ↦ deriv Φ (f z) * g z -
        deriv (deriv Φ) (f z) * inner ℝ (S z) (H z)) 1 (volume.restrict K)) atTop (𝓝 0) := by
  have hΦ1 : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv (n := 1).1 hΦ).2.2
  have c1 := hΦ1.continuous
  have c2 := hΦ1.continuous_deriv le_rfl
  obtain ⟨F, S', G, cF, cS, cG, hFI, hle, tF, tH, tS, tG⟩ := h.exists_approx hU hK hKU hI hIc hfI
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero tF).exists_seq_tendsto_ae
  have t := hns.tendsto_atTop
  have mF (n : ℕ) := (cF n).continuous.aestronglyMeasurable (μ := volume.restrict K)
  have mS (n : ℕ) := (cS n).continuous.aestronglyMeasurable (μ := volume.restrict K)
  have mH (n : ℕ) := (continuous_vGrad (cF n)).aestronglyMeasurable (μ := volume.restrict K)
  have mG (n : ℕ) := (cG n).continuous.aestronglyMeasurable (μ := volume.restrict K)
  have mf := (h.memLp K hKU hK).aestronglyMeasurable
  refine ⟨_, _, _, _, fun n ↦ isKineticSub_comp_of_contDiff (cF (ns n)) (cS (ns n)) (cG (ns n)) hΦ
    (fun z hz ↦ hΦ0 _ (hFI _ z hz)) (hle (ns n)), ?_, ?_, ?_, ?_⟩
  · exact tendsto_eLpNorm_zero_of_ae_le_mul B (fun n ↦
      (hΦ.continuous.comp_aestronglyMeasurable (mF _)).sub (hΦ.continuous.comp_aestronglyMeasurable
        mf)) (fun n ↦ .of_forall fun z ↦
          abs_sub_le_of_abs_deriv_le (hΦ.differentiable two_ne_zero) hB _ _) (tF.comp t)
  · exact tendsto_eLpNorm_comp_smul_sub one_le_two (by simp) c1 hB (fun n ↦ mF _) hae (fun n ↦ mH _)
      (h.memLp_grad K hKU hK) (tH.comp t)
  · exact tendsto_eLpNorm_comp_smul_sub one_le_two (by simp) c1 hB (fun n ↦ mF _) hae (fun n ↦ mS _)
      (h.memLp_flux K hKU hK) (tS.comp t)
  · have h1 := tendsto_eLpNorm_comp_smul_sub le_rfl (by simp) c1 hB (fun n ↦ mF (ns n)) hae
      (fun n ↦ mG _) (memLp_one_iff_integrable.2 (h.integrableOn K hKU hK)) (tG.comp t)
    have h2 := tendsto_eLpNorm_comp_smul_sub one_le_two (by simp) c2 hB' (fun n ↦ mF (ns n)) hae
      (fun n ↦ mS _) (h.memLp_flux K hKU hK) (tS.comp t)
    have h3 := tendsto_eLpNorm_sub_inner (memLp_smul_of_bound (c2.comp_aestronglyMeasurable mf)
      (fun _ ↦ hB' _) (h.memLp_flux K hKU hK)) (h.memLp_grad K hKU hK)
      (fun n ↦ (c2.comp_aestronglyMeasurable (mF (ns n))).smul (mS _)) (fun n ↦ mH _) h1 h2
      (tH.comp t)
    simp only [Pi.smul_apply', real_inner_smul_left, smul_eq_mul] at h3
    exact h3

/-- **The chain rule for subsolutions.** -/
theorem IsKineticSub.comp (h : IsKineticSub U f H S g) (hU : IsOpen U) {I : Set ℝ}
    (hI : IsClosed I) (hIc : Convex ℝ I) (hfI : ∀ᵐ z ∂volume.restrict U, f z ∈ I) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {B : ℝ} (hB : ∀ s, |deriv Φ s| ≤ B) (hB' : ∀ s, |deriv (deriv Φ) s| ≤ B)
    (hΦ0 : ∀ s ∈ I, 0 ≤ deriv Φ s) :
    IsKineticSub U (fun z ↦ Φ (f z)) (fun z ↦ deriv Φ (f z) • H z) (fun z ↦ deriv Φ (f z) • S z)
      (fun z ↦ deriv Φ (f z) * g z - deriv (deriv Φ) (f z) * inner ℝ (S z) (H z)) := by
  have hΦ1 : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv (n := 1).1 hΦ).2.2
  have c1 := hΦ1.continuous
  have c2 := hΦ1.continuous_deriv le_rfl
  have m {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :=
    (h.memLp K hK hKc).aestronglyMeasurable
  have mg {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :=
    memLp_smul_of_bound (c1.comp_aestronglyMeasurable (m hK hKc)) (fun _ ↦ hB _)
      (memLp_one_iff_integrable.2 (h.integrableOn K hK hKc))
  have mS {K : Set (Phase d)} (hK : K ⊆ U) (hKc : IsCompact K) :=
    memLp_smul_of_bound (c2.comp_aestronglyMeasurable (m hK hKc)) (fun _ ↦ hB' _)
      (h.memLp_flux K hK hKc)
  have hL := abs_sub_le_of_abs_deriv_le (hΦ.differentiable two_ne_zero) hB
  refine .of_tendsto (fun K hK hKc ↦ ?_)
    (fun K hK hKc ↦ memLp_smul_of_bound (c1.comp_aestronglyMeasurable (m hK hKc)) (fun _ ↦ hB _)
      (h.memLp_grad K hK hKc))
    (fun K hK hKc ↦ memLp_smul_of_bound (c1.comp_aestronglyMeasurable (m hK hKc)) (fun _ ↦ hB _)
      (h.memLp_flux K hK hKc))
    (fun K hK hKc ↦ (memLp_one_iff_integrable.1 (mg hK hKc)).sub (by
      simpa only [real_inner_smul_left] using
        integrable_inner_of_memLp (mS hK hKc) (h.memLp_grad K hK hKc))) fun K hK hKc ↦ ?_
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    refine (((h.memLp K hK hKc).norm.const_mul B).add (memLp_const |Φ 0|)).mono'
      (hΦ.continuous.comp_aestronglyMeasurable (m hK hKc)) (.of_forall fun z ↦ ?_)
    simpa using (norm_le_norm_sub_add (Φ (f z)) (Φ 0)).trans (add_le_add_left (hL _ _) _)
  · obtain ⟨F, G, H', S', hs⟩ := h.exists_approx_comp hU hI hIc hfI hΦ hB hB' hΦ0 hK hKc
    exact ⟨K, F, G, H', S', Subset.rfl, hs⟩

end EllipticRegularity.Kinetic
