import PDEResLib.EllipticRegularity.Kinetic.Equation.ChainRule
import PDEResLib.EllipticRegularity.Kinetic.Equation.Cutoff

/-!
# The energy estimate for kinetic subsolutions

For a nonnegative subsolution the square is a subsolution, and the term `-2 S · H` of its source
controls the velocity gradient `H`. The square has an unbounded derivative, so the chain rule is
applied to `2 (√(1 + δ s²) - 1) / δ`, and `δ → 0`.

## Main results

* `exists_energy_le`: `∫ η² ‖H‖² ≤ C ∫ (f² (‖∇ᵥ η‖² + |η (∂ₜ + v · ∇ₓ) η| + η²) + η² G²)`.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The function `2 (√(1 + δ s²) - 1) / δ`, which increases to `s²` as `δ → 0`. -/
private def sqApprox (δ s : ℝ) : ℝ := 2 / δ * (√(1 + δ * s ^ 2) - 1)

/-- The first two derivatives of `sqApprox`. -/
private theorem deriv_sqApprox {δ : ℝ} (hδ : 0 < δ) :
    deriv (sqApprox δ) = (fun s ↦ 2 * s / √(1 + δ * s ^ 2)) ∧
      deriv (deriv (sqApprox δ)) = fun s ↦ 2 / √(1 + δ * s ^ 2) ^ 3 := by
  have h0 (s : ℝ) : 0 < 1 + δ * s ^ 2 := by positivity
  have h (s : ℝ) : HasDerivAt (fun s ↦ √(1 + δ * s ^ 2)) (δ * s / √(1 + δ * s ^ 2)) s := by
    refine ((((hasDerivAt_pow 2 s).const_mul δ).const_add 1).sqrt (h0 s).ne').congr_deriv ?_
    field_simp
    simp [mul_comm]
  have h1 : deriv (sqApprox δ) = fun s ↦ 2 * s / √(1 + δ * s ^ 2) := funext fun s ↦
    ((((h s).sub_const 1).const_mul (2 / δ)).congr_deriv (by field_simp)).deriv
  refine ⟨h1, h1 ▸ funext fun s ↦ ((((hasDerivAt_id s).const_mul 2).div (h s)
    (Real.sqrt_pos.2 (h0 s)).ne').congr_deriv ?_).deriv⟩
  have h2 := Real.sq_sqrt (h0 s).le
  have hs := Real.sqrt_pos.2 (h0 s)
  simp only [id]
  field_simp
  rw [h2]
  ring

/-- Bounds of `sqApprox` and its derivatives. -/
private theorem sqApprox_bounds {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (sqApprox δ) ∧ (∀ s, |deriv (sqApprox δ) s| ≤ 2 / √δ + 2) ∧
      (∀ s, 0 ≤ deriv (deriv (sqApprox δ)) s ∧ deriv (deriv (sqApprox δ)) s ≤ 2) ∧
      (∀ s, 0 ≤ s → 0 ≤ deriv (sqApprox δ) s ∧ deriv (sqApprox δ) s ≤ 2 * s) ∧
      ∀ s, 0 ≤ sqApprox δ s ∧ sqApprox δ s ≤ s ^ 2 := by
  have h0 (s : ℝ) : 0 < 1 + δ * s ^ 2 := by positivity
  have h1 (s : ℝ) : 1 ≤ √(1 + δ * s ^ 2) := Real.one_le_sqrt.2 (by nlinarith [h0 s, sq_nonneg s])
  rw [(deriv_sqApprox hδ).2, (deriv_sqApprox hδ).1]
  refine ⟨contDiff_const.mul (((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt
    fun s ↦ (h0 s).ne').sub contDiff_const), fun s ↦ ?_, fun s ↦ ⟨by positivity, ?_⟩,
    fun s hs ↦ ⟨by positivity, div_le_self (by positivity) (h1 s)⟩, fun s ↦ ⟨?_, ?_⟩⟩
  · have hd := Real.sqrt_pos.2 hδ
    have h2 : |s| * √δ ≤ √(1 + δ * s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg s)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_div, abs_mul, abs_two, abs_of_pos (Real.sqrt_pos.2 (h0 s)),
      div_le_iff₀ (Real.sqrt_pos.2 (h0 s))]
    calc 2 * |s| = 2 / √δ * (|s| * √δ) := by field_simp
      _ ≤ 2 / √δ * √(1 + δ * s ^ 2) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · exact div_le_self zero_le_two (one_le_pow₀ (h1 s))
  · exact mul_nonneg (by positivity) (sub_nonneg.2 (h1 s))
  · have h2 := Real.sq_sqrt (h0 s).le
    rw [sqApprox, div_mul_eq_mul_div, div_le_iff₀ hδ]
    nlinarith [sq_nonneg (√(1 + δ * s ^ 2) - 1)]

/-- The integrand on the right side of the energy inequality. -/
private def energyTerm (f g θ : Phase d → ℝ) (S : Phase d → EuclideanSpace ℝ (Fin d))
    (z : Phase d) : ℝ :=
  f z ^ 2 * |transport θ z| + 2 * (f z * ‖S z‖ * ‖vGrad θ z‖) + 2 * (f z * g z * θ z)

/-- The terms of the energy inequality are integrable. -/
private theorem IsKineticSub.integrable_energyTerm {U : Set (Phase d)} {f g θ : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g)
    (hg2 : MemLp g 2 (volume.restrict (tsupport θ))) (hθ : IsTest U θ) :
    Integrable (energyTerm f g θ S) := by
  have hK := hθ.hasCompactSupport.isCompact
  have cθ := hθ.contDiff
  have mf := h.memLp _ hθ.tsupport_subset hK
  exact ((integrable_mul_of_integrableOn_support hK mf.integrable_sq
    (c := fun z ↦ |transport θ z|) (by fun_prop) fun z hz ↦ by
      simp [transport_of_notMem_tsupport hz]).add ((integrable_mul_of_integrableOn_support hK
    (mf.integrable_mul (h.memLp_flux _ hθ.tsupport_subset hK).norm) (c := fun z ↦ ‖vGrad θ z‖)
    (by fun_prop) fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz]).const_mul 2)).add
    ((integrable_mul_of_integrableOn_support hK (mf.integrable_mul hg2) cθ.continuous
      fun z ↦ image_eq_zero_of_notMem_tsupport).const_mul 2)

/-- The energy inequality for the approximations of the square. -/
private theorem IsKineticSub.integral_deriv_sqApprox_le {U : Set (Phase d)} {f g θ : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hU : IsOpen U)
    (hf : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z) (hg : ∀ᵐ z ∂volume.restrict U, 0 ≤ g z)
    (hg2 : MemLp g 2 (volume.restrict (tsupport θ))) (hθ : IsTest U θ) (h0 : ∀ z, 0 ≤ θ z) {δ : ℝ}
    (hδ : 0 < δ) :
    Integrable (fun z ↦ deriv (deriv (sqApprox δ)) (f z) * inner ℝ (S z) (H z) * θ z) ∧
      ∫ z, deriv (deriv (sqApprox δ)) (f z) * inner ℝ (S z) (H z) * θ z ≤
        ∫ z, energyTerm f g θ S z := by
  have hK := hθ.hasCompactSupport.isCompact
  have hKU := hθ.tsupport_subset
  have cθ := hθ.contDiff
  have e0 {z : Phase d} (hz : z ∉ tsupport θ) := And.intro (image_eq_zero_of_notMem_tsupport hz)
    (And.intro (vGrad_of_notMem_tsupport hz) (transport_of_notMem_tsupport hz))
  obtain ⟨k1, k2, k3, k4, k5⟩ := sqApprox_bounds hδ
  have hB (s : ℝ) : |deriv (deriv (sqApprox δ)) s| ≤ 2 / √δ + 2 := by
    rw [abs_of_nonneg (k3 s).1]
    exact (k3 s).2.trans (le_add_of_nonneg_left (by positivity))
  have hc := h.comp hU isClosed_Ici (convex_Ici 0) hf k1 k2 hB fun s hs ↦ (k4 s hs).1
  have c2 : Continuous (deriv (deriv (sqApprox δ))) :=
    ((contDiff_succ_iff_deriv (n := 1).1 k1).2.2).continuous_deriv le_rfl
  have iA : Integrable fun z ↦ -(sqApprox δ (f z) * transport θ z) +
      inner ℝ (deriv (sqApprox δ) (f z) • S z) (vGrad θ z) :=
    (integrable_mul_of_support hK (hc.memLp _ hKU hK) (continuous_transport cθ)
      fun z hz ↦ (e0 hz).2.2).neg.add (integrable_inner_of_support hK (hc.memLp_flux _ hKU hK)
        (continuous_vGrad cθ) fun z hz ↦ (e0 hz).2.1)
  have iB := integrable_mul_of_integrableOn_support hK (hc.integrableOn _ hKU hK) cθ.continuous
    fun z hz ↦ (e0 hz).1
  have iC := integrable_mul_of_integrableOn_support hK ((integrable_inner_of_memLp
    (h.memLp_flux _ hKU hK) (h.memLp_grad _ hKU hK)).bdd_mul (c2.comp_aestronglyMeasurable
      (h.memLp _ hKU hK).aestronglyMeasurable) (.of_forall fun z ↦ hB (f z))) cθ.continuous
    fun z hz ↦ (e0 hz).1
  refine ⟨iC, (le_add_of_nonneg_right (sub_nonneg.2 (hc.le θ hθ h0))).trans ?_⟩
  rw [← integral_sub iB iA]
  refine (integral_add iC (iB.sub iA)).symm.trans_le (integral_mono_ae (iC.add (iB.sub iA))
    (h.integrable_energyTerm hg2 hθ) ?_)
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hf,
    (ae_restrict_iff' hU.measurableSet).1 hg] with z hf hg
  by_cases hz : z ∈ tsupport θ
  · have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (S z) (vGrad θ z))
    have h3 := mul_le_mul_of_nonneg_left h1 (k4 _ (hf (hKU hz))).1
    have h4 := mul_le_mul_of_nonneg_right (k4 _ (hf (hKU hz))).2
      (mul_nonneg (norm_nonneg (S z)) (norm_nonneg (vGrad θ z)))
    have h5 := mul_le_mul_of_nonneg_right (k4 _ (hf (hKU hz))).2
      (mul_nonneg (hg (hKU hz)) (h0 z))
    have h6 := mul_le_mul_of_nonneg_left (le_abs_self (transport θ z)) (k5 (f z)).1
    have h7 := mul_le_mul_of_nonneg_right (k5 (f z)).2 (abs_nonneg (transport θ z))
    simp only [Pi.sub_apply, energyTerm, real_inner_smul_left]
    linarith
  · simp [energyTerm, e0 hz]

/-- **The energy inequality** for nonnegative subsolutions, tested with `θ ≥ 0`. -/
private theorem IsKineticSub.integral_inner_le {U : Set (Phase d)} {f g θ : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (hU : IsOpen U)
    (hf : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z) (hg : ∀ᵐ z ∂volume.restrict U, 0 ≤ g z)
    (hg2 : MemLp g 2 (volume.restrict (tsupport θ))) (hθ : IsTest U θ) (h0 : ∀ z, 0 ≤ θ z) :
    2 * ∫ z, inner ℝ (S z) (H z) * θ z ≤ ∫ z, energyTerm f g θ S z := by
  have hK := hθ.hasCompactSupport.isCompact
  have iC := integrable_mul_of_integrableOn_support hK (integrable_inner_of_memLp
    (h.memLp_flux _ hθ.tsupport_subset hK) (h.memLp_grad _ hθ.tsupport_subset hK))
      hθ.contDiff.continuous fun z ↦ image_eq_zero_of_notMem_tsupport
  have hδ (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hs (n : ℕ) := h.integral_deriv_sqApprox_le hU hf hg hg2 hθ h0 (hδ n)
  have ht (s : ℝ) : Tendsto (fun n : ℕ ↦ deriv (deriv (sqApprox (1 / ((n : ℝ) + 1)))) s) atTop
      (𝓝 2) := by
    simp only [(deriv_sqApprox (hδ _)).2]
    have h0 : √(1 + 0 * s ^ 2) ^ 3 ≠ 0 := by simp
    have hc : ContinuousAt (fun δ : ℝ ↦ 2 / √(1 + δ * s ^ 2) ^ 3) 0 :=
      continuousAt_const.div (by fun_prop : ContinuousAt (fun δ : ℝ ↦ √(1 + δ * s ^ 2) ^ 3) 0) h0
    simpa [Function.comp_def] using
      hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [← integral_const_mul]
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun z ↦ 2 * ‖inner ℝ (S z) (H z) * θ z‖) (fun n ↦ (hs n).1.aestronglyMeasurable)
    (iC.norm.const_mul 2) (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)) fun n ↦ (hs n).2
  · rw [mul_assoc, norm_mul, Real.norm_of_nonneg ((sqApprox_bounds (hδ n)).2.2.1 _).1]
    exact mul_le_mul_of_nonneg_right ((sqApprox_bounds (hδ n)).2.2.1 _).2 (norm_nonneg _)
  · simpa only [mul_assoc] using (ht (f z)).mul_const (inner ℝ (S z) (H z) * θ z)

/-- The terms of the energy inequality with the cutoff `η²` are absorbed by Young's inequality. -/
private theorem energyTerm_sq_le {lam Lam f G η T h s n : ℝ} (hlam : 0 < lam) (hf : 0 ≤ f)
    (hn : 0 ≤ n) (hs : s ≤ Lam * h) :
    f ^ 2 * |2 * (η * T)| + 2 * (f * s * (2 * |η| * n)) + 2 * (f * (Lam * h + G) * (η * η)) ≤
      lam * (h ^ 2 * (η * η)) + (2 + 8 * (Lam ^ 2 / lam)) *
        (f ^ 2 * (n ^ 2 + |η * T| + η ^ 2) + η ^ 2 * G ^ 2) := by
  have h1 : 4 * Lam * (|η| * h) * (f * n) ≤
      lam / 2 * (|η| * h) ^ 2 + 8 * (Lam ^ 2 / lam) * (f * n) ^ 2 := by
    rw [← sub_nonneg]
    convert (by positivity : 0 ≤ (lam * (|η| * h) - 4 * Lam * (f * n)) ^ 2 / (2 * lam)) using 1
    field_simp
    ring
  have h2 : 2 * Lam * (|η| * h) * (f * |η|) ≤
      lam / 2 * (|η| * h) ^ 2 + 2 * (Lam ^ 2 / lam) * (f * |η|) ^ 2 := by
    rw [← sub_nonneg]
    convert (by positivity : 0 ≤ (lam * (|η| * h) - 2 * Lam * (f * |η|)) ^ 2 / (2 * lam)) using 1
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * f * |η| * n)
  have h4 : 0 ≤ Lam ^ 2 / lam * (f ^ 2 * (6 * |η| ^ 2 + 8 * |η * T|) + 8 * (|η| ^ 2 * G ^ 2)) := by
    positivity
  have h5 := mul_nonneg (sq_nonneg |η|) (sq_nonneg (f - G))
  have h6 : 0 ≤ 2 * (f * n) ^ 2 + (f * |η|) ^ 2 + (|η| * G) ^ 2 := by positivity
  rw [abs_mul 2, abs_two, ← abs_mul_abs_self η, ← sq_abs η]
  linarith

/-- The lower bound of the flux in integrated form. -/
private theorem IsEllipticSub.mul_integral_sq_le {U : Set (Phase d)} {lam Lam : ℝ}
    {f G η : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}
    (h : IsEllipticSub U lam Lam f H S G) (hU : IsOpen U) (hη : IsTest U η) :
    lam * ∫ z, ‖H z‖ ^ 2 * (η z * η z) ≤ ∫ z, inner ℝ (S z) (H z) * (η z * η z) := by
  have hK := hη.hasCompactSupport.isCompact
  have hKU := hη.tsupport_subset
  have cη := (hη.contDiff.mul hη.contDiff).continuous
  rw [← integral_const_mul lam]
  refine integral_mono_ae ((integrable_mul_of_integrableOn_support hK
    (h.sub.memLp_grad _ hKU hK).norm.integrable_sq cη fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]).const_mul _)
    (integrable_mul_of_integrableOn_support hK (integrable_inner_of_memLp
      (h.sub.memLp_flux _ hKU hK) (h.sub.memLp_grad _ hKU hK)) cη fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport hz]) ?_
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 h.flux.lower] with z hz
  by_cases hη0 : z ∈ tsupport η
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hz (hKU hη0)) (mul_self_nonneg (η z))
  · simp [image_eq_zero_of_notMem_tsupport hη0]

/-- The right side of the energy inequality with the cutoff `η²`. -/
private theorem IsEllipticSub.integral_energyTerm_le {U : Set (Phase d)} {lam Lam : ℝ}
    {f G η : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)} (hlam : 0 < lam)
    (h : IsEllipticSub U lam Lam f H S G) (hU : IsOpen U) (hf : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z)
    (hG : MemLp G 2 (volume.restrict (tsupport η))) (hη : IsTest U η) :
    ∫ z, energyTerm f (fun z ↦ Lam * ‖H z‖ + G z) (fun z ↦ η z * η z) S z ≤
      lam * (∫ z, ‖H z‖ ^ 2 * (η z * η z)) + (2 + 8 * (Lam ^ 2 / lam)) * ∫ z, (f z ^ 2 *
        (‖vGrad η z‖ ^ 2 + |η z * transport η z| + η z ^ 2) + η z ^ 2 * G z ^ 2) := by
  have hK := hη.hasCompactSupport.isCompact
  have hKU := hη.tsupport_subset
  have cη := hη.contDiff
  have dη := cη.differentiable (by simp)
  have iE := integrable_mul_of_integrableOn_support hK
    (h.sub.memLp_grad _ hKU hK).norm.integrable_sq (cη.mul cη).continuous fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have iW := (integrable_mul_of_integrableOn_support hK (h.sub.memLp _ hKU hK).integrable_sq
    (c := fun z ↦ ‖vGrad η z‖ ^ 2 + |η z * transport η z| + η z ^ 2) (by fun_prop) fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz, vGrad_of_notMem_tsupport hz]).add
    (integrable_mul_of_integrableOn_support hK hG.integrable_sq (cη.pow 2).continuous fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz])
  simp only [mul_comm (η _ ^ 2) (G _ ^ 2)]
  rw [← integral_const_mul, ← integral_const_mul]
  refine (integral_mono_ae (h.sub.integrable_energyTerm ((((h.sub.memLp_grad _ hKU
    hK).norm.const_mul Lam).add hG).mono_measure (Measure.restrict_mono tsupport_mul_subset_left
      le_rfl)) (hη.mul hη)) ((iE.const_mul lam).add (iW.const_mul _)) ?_).trans_eq
    (integral_add (iE.const_mul lam) (iW.const_mul _))
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hf,
    (ae_restrict_iff' hU.measurableSet).1 h.flux.upper] with z hf hz
  by_cases hη0 : z ∈ tsupport η
  · have h1 := energyTerm_sq_le (G := G z) (η := η z) (T := transport η z) hlam (hf (hKU hη0))
      (norm_nonneg (vGrad η z)) (hz (hKU hη0))
    have e : vGrad (fun z ↦ η z * η z) z = (2 * η z) • vGrad η z := by
      rw [vGrad_mul (dη z) (dη z), ← add_smul, two_mul]
    simpa [energyTerm, transport_mul (dη z) (dη z), e, norm_smul, two_mul, mul_comm] using h1
  · simp [energyTerm, image_eq_zero_of_notMem_tsupport hη0, vGrad_mul (dη z) (dη z),
      transport_mul (dη z) (dη z), vGrad_of_notMem_tsupport hη0]

/-- **The energy estimate** for nonnegative subsolutions. -/
theorem exists_energy_le {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (Phase d)) (f G η : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)), IsOpen U → IsEllipticSub U lam Lam f H S G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ f z) → (∀ z, 0 ≤ G z) →
      (∀ K ⊆ U, IsCompact K → MemLp G 2 (volume.restrict K)) → IsTest U η →
      ∫ z, η z ^ 2 * ‖H z‖ ^ 2 ≤ C * ∫ z, (f z ^ 2 * (‖vGrad η z‖ ^ 2 + |η z * transport η z| +
        η z ^ 2) + η z ^ 2 * G z ^ 2) := by
  refine ⟨(2 + 8 * (Lam ^ 2 / lam)) / lam, by positivity, fun U f G η H S hU h hf hG0 hG hη ↦ ?_⟩
  have hK := hη.hasCompactSupport.isCompact
  have hKU := hη.tsupport_subset
  have h1 := h.sub.integral_inner_le hU hf (h.flux.upper.mono fun z hz ↦
    add_nonneg ((norm_nonneg _).trans hz) (hG0 z)) ((((h.sub.memLp_grad _ hKU hK).norm.const_mul
      Lam).add (hG _ hKU hK)).mono_measure (Measure.restrict_mono tsupport_mul_subset_left le_rfl))
    (hη.mul hη) fun z ↦ mul_self_nonneg (η z)
  have h2 := h.mul_integral_sq_le hU hη
  have h3 := h.integral_energyTerm_le hlam hU hf (hG _ hKU hK) hη
  have e : ∫ z, η z ^ 2 * ‖H z‖ ^ 2 = ∫ z, ‖H z‖ ^ 2 * (η z * η z) := by simp only [sq, mul_comm]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith

end EllipticRegularity.Kinetic
