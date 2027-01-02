import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Subsolutions

/-!
# The chain rule for subsolutions with jumps

The subsolution inequality for `f` is tested with the adjoint mollification of `β'(fₙ) χ`, where
`fₙ` is the mollification of `f` on the Galilean group. The mollification commutes with
`∂ₜ + v · ∇ₓ`, so the transport term is exactly `-∫ β(fₙ) (∂ₜ + v · ∇ₓ) χ`. The test functions
converge in the energy norm, and only the continuity of the jump form in the second argument is
used.

## Main results

* `integral_mollify_mul`: the adjoint of the mollification.
* `transport_mollify_eq_mollify`: the mollification commutes with the transport derivative.
* `IsJumpSub.integral_comp_add_jumpForm_le`: the chain rule.
-/

open MeasureTheory Set Filter Topology Metric Function PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U V N : Set (Phase d)} {ρ φ f g : Phase d → ℝ}

/-- **Smooth cutoffs** that are equal to one near a compact set. -/
theorem exists_isTest_eq_one {k : Set (Phase d)} (hk : IsCompact k) (hU : IsOpen U) (hkU : k ⊆ U) :
    ∃ (L : Set (Phase d)) (χ : Phase d → ℝ), IsCompact L ∧ k ⊆ interior L ∧ L ⊆ U ∧ IsTest U χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∀ z ∈ L, χ z = 1 := by
  obtain ⟨L, hL, hkL, hLU⟩ := exists_compact_between hk hU hkU
  obtain ⟨L', hL', hLL', hLU'⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ, h1, h2, h3, h4⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hL.isClosed hLL'
  have hs : tsupport χ ⊆ L' := closure_minimal (h3.trans_subset interior_subset) hL'.isClosed
  exact ⟨L, χ, hL, hkL, hLU, ⟨h1, hL'.of_isClosed_subset (isClosed_tsupport χ) hs, hs.trans hLU'⟩,
    fun z ↦ h2 (mem_range_self z), fun z ↦ (h4 z).1⟩

/-- The inverse preserves the Lebesgue measure. -/
theorem measurePreserving_kinv : MeasurePreserving (kinv : Phase d → Phase d) volume volume := by
  convert measurePreserving_kdiff_left (0 : Phase d) using 1
  funext ζ
  rw [kdiff_eq_kmul, kmul_zero]

/-- The inverse of `z ∘ w⁻¹` is `w ∘ z⁻¹`. -/
theorem kinv_kmul_kinv (z w : Phase d) : kinv (kmul z (kinv w)) = kmul w (kinv z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [kinv, kmul] <;> module

/-- The inverse is an involution. -/
theorem kinv_kinv (z : Phase d) : kinv (kinv z) = z := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [kinv] <;> module

/-- The inverse as a homeomorphism. -/
def kinvHomeomorph : Phase d ≃ₜ Phase d :=
  ⟨⟨kinv, kinv, kinv_kinv, kinv_kinv⟩, by fun_prop, by fun_prop⟩

/-- The reflected kernel is a test function. -/
theorem IsTest.comp_kinv (hρ : IsTest N ρ) : IsTest (kinv ⁻¹' N) fun ζ ↦ ρ (kinv ζ) :=
  ⟨hρ.contDiff.comp contDiff_kinv, hρ.hasCompactSupport.comp_homeomorph kinvHomeomorph,
    (tsupport_comp_subset_preimage ρ kinvHomeomorph.continuous).trans
      (preimage_mono hρ.tsupport_subset)⟩

/-- The transport derivative of a test function is a test function. -/
theorem IsTest.transport (hφ : IsTest U φ) : IsTest U (transport φ) := by
  have h : tsupport (Kinetic.transport φ) ⊆ tsupport φ :=
    closure_minimal (fun _ ↦ not_imp_comm.1 transport_of_notMem_tsupport) (isClosed_tsupport φ)
  exact ⟨contDiff_transport hφ.contDiff, hφ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) h, h.trans hφ.tsupport_subset⟩

/-- The inverse does not change integrals. -/
theorem integral_comp_kinv (φ : Phase d → ℝ) : ∫ ζ, φ (kinv ζ) = ∫ ζ, φ ζ :=
  measurePreserving_kinv.integral_comp kinvHomeomorph.measurableEmbedding φ

/-- The preimages under the inverse of sets that shrink to the origin shrink to the origin. -/
theorem tendsto_preimage_kinv {N : ℕ → Set (Phase d)} (hN : Tendsto N atTop (𝓝 0).smallSets) :
    Tendsto (fun n ↦ kinv ⁻¹' N n) atTop (𝓝 0).smallSets := by
  refine ((𝓝 (0 : Phase d)).basis_sets.smallSets.tendsto_right_iff).2 fun V hV ↦ ?_
  have h0 : Tendsto (kinv : Phase d → Phase d) (𝓝 0) (𝓝 0) :=
    contDiff_kinv.continuous.tendsto' _ _ (by simp [kinv])
  filter_upwards [hN.eventually (eventually_smallSets_subset.2 (h0 hV))] with n hn ζ hζ
  exact kinv_kinv ζ ▸ hn hζ

/-- **The adjoint of the mollification** is the mollification with the reflected kernel. -/
theorem integral_mollify_mul (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hf : Integrable f)
    (hg : Integrable g) :
    ∫ z, mollify ρ f z * g z = ∫ w, f w * mollify (fun ζ ↦ ρ (kinv ζ)) g w := by
  obtain ⟨C, hC⟩ := hρ.bounded_above_of_compact_support hρc
  have hi : Integrable (uncurry fun z w ↦ ρ (kmul w (kinv z)) * f w * g z)
      (volume.prod volume) := by
    refine ((hg.mul_prod hf).bdd_mul (c := C) (f := fun q : Phase d × Phase d ↦
      ρ (kmul q.2 (kinv q.1))) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ hC _)).congr (.of_forall fun q ↦ ?_)
    simp only [uncurry]
    ring
  simp only [mollify, smul_eq_mul, ← integral_mul_const, ← integral_const_mul, kinv_kmul_kinv]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun w ↦ integral_congr_ae (.of_forall fun z ↦ ?_))
  ring

/-- **The mollification commutes with the transport derivative** of test functions. -/
theorem transport_mollify_eq_mollify (hρ : IsTest N ρ) (hφ : IsTest U φ) (z : Phase d) :
    transport (mollify ρ φ) z = mollify ρ (transport φ) z := by
  rw [transport_mollify hρ.contDiff hρ.hasCompactSupport
    (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport).locallyIntegrable,
    integral_mul_transport_eq (hφ.contDiff.of_le (by simp))
      (hρ.comp_kmul_kinv (V := univ) fun _ _ ↦ mem_univ _), neg_neg]
  simp only [mollify, smul_eq_mul, mul_comm]

/-- The adjoint mollification of a test function is a test function. -/
theorem IsTest.mollify_comp_kinv (hρ : IsTest N ρ) (hφ : IsTest U φ)
    (hV : ∀ z ∈ tsupport φ, ∀ ζ ∈ N, kmul ζ z ∈ V) :
    IsTest V (mollify (fun ζ ↦ ρ (kinv ζ)) φ) := by
  have hT : IsCompact ((fun q : Phase d × Phase d ↦ kmul q.1 q.2) '' tsupport ρ ×ˢ tsupport φ) :=
    (hρ.hasCompactSupport.isCompact.prod hφ.hasCompactSupport).image contDiff_kmul.continuous
  have h0 (w) (hw : w ∉ (fun q : Phase d × Phase d ↦ kmul q.1 q.2) '' tsupport ρ ×ˢ tsupport φ) :
      mollify (fun ζ ↦ ρ (kinv ζ)) φ w = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    replace h1 : ρ (kinv (kmul z (kinv w))) ≠ 0 := h1
    rw [kinv_kmul_kinv] at h1
    exact hw ⟨(_, z), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩,
      (kmul_assoc _ _ _).trans (by rw [kinv_kmul, kmul_zero])⟩
  refine ⟨contDiff_mollify hρ.comp_kinv.contDiff hρ.comp_kinv.hasCompactSupport
    (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport).locallyIntegrable,
    .intro hT h0, (closure_minimal (fun w hw ↦ not_imp_comm.1 (h0 w) hw) hT.isClosed).trans ?_⟩
  exact image_subset_iff.2 fun q hq ↦ hV _ hq.2 _ (hρ.tsupport_subset hq.1)

/-- Products of smooth functions and test functions are test functions. -/
theorem IsTest.contDiff_mul {U : Set (Phase d)} {w η : Phase d → ℝ} (hη : IsTest U η)
    (hw : ContDiff ℝ ∞ w) : IsTest U fun z ↦ w z * η z :=
  ⟨hw.mul hη.contDiff, hη.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans hη.tsupport_subset⟩

/-- The transport derivative depends only on the values near the point. -/
theorem transport_congr {z : Phase d} (h : f =ᶠ[𝓝 z] g) : transport f z = transport g z := by
  simp only [transport, h.fderiv_eq]

/-- The transport derivative in the chain rule for smooth functions. -/
theorem integral_mul_transport_deriv_comp {u χ : Phase d → ℝ} (hu : ContDiff ℝ ∞ u) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hχ : IsTest U χ) :
    IsTest U (fun z ↦ deriv β (u z) * χ z) ∧
      ∫ z, u z * transport (fun z ↦ deriv β (u z) * χ z) z = ∫ z, β (u z) * transport χ z := by
  have ht : IsTest U fun z ↦ deriv β (u z) * χ z :=
    ⟨((contDiff_infty_iff_deriv.1 hβ).2.comp hu).mul hχ.contDiff, hχ.hasCompactSupport.mul_left,
      tsupport_mul_subset_right.trans hχ.tsupport_subset⟩
  refine ⟨ht, ?_⟩
  rw [integral_mul_transport_eq (hu.of_le (by simp)) ht,
    integral_mul_transport_eq (u := fun z ↦ β (u z)) ((hβ.comp hu).of_le (by simp)) hχ]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun z ↦ ?_))
  simp only [transport_comp_real (hβ.differentiable (by simp) _) (hu.differentiable (by simp) z)]
  ring

namespace Nonlocal

variable {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} {h F χ : Phase d → ℝ}
  {u : ℕ → Phase d → ℝ} {M : ℝ}

/-- Products with a factor in `[0, 1]` satisfy the same bounds. -/
theorem abs_mul_le_of_mem {a b ε : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : |b| ≤ ε) : |a * b| ≤ ε := by
  rw [abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hb

/-- Products with a function that vanishes outside `k` depend only on the values in `k`. -/
theorem mul_eq_mul_of_support {X : Type*} {k : Set X} {u v g : X → ℝ} (hg : ∀ z ∉ k, g z = 0)
    (h : ∀ z ∈ k, u z = v z) (z : X) : u z * g z = v z * g z := by
  by_cases hz : z ∈ k
  · rw [h z hz]
  · simp [hg z hz]

/-- A `C¹` function agrees on a bounded interval with a Lipschitz function. -/
private theorem exists_lipschitzWith_eq {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (M : ℝ) :
    ∃ L b, LipschitzWith L b ∧ ∀ r, |r| ≤ M → b r = β r := by
  obtain ⟨L, hL⟩ := hβ.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-M) M)
    isCompact_Icc
  obtain ⟨b, hb, e⟩ := hL.extend_real
  exact ⟨L, b, hb, fun r hr ↦ (e (abs_le.1 hr)).symm⟩

/-- `β(f) χ` is an energy test for a `C¹` function `β`. -/
theorem HasLocalVelocityEnergy.isEnergyTest_comp_mul (hs : 0 < s) (hs1 : s < 1)
    (hf : HasLocalVelocityEnergy s U f) (hU : IsOpen U) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hχ : IsTest U χ) : IsEnergyTest s U fun z ↦ β (f z) * χ z := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  obtain ⟨L, b, hb, e⟩ := exists_lipschitzWith_eq hβ M
  refine ⟨((velocityNorm_congr_ae (hM.mono fun z hz ↦ ?_)).symm.trans_ne
    ((hf.comp hs hs1 hU hb).isEnergyTest_mul hχ).velocityNorm_ne_top),
    hχ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans hχ.tsupport_subset⟩
  simp only [e _ hz, mul_comm]

/-- Compositions with a `C¹` function converge locally in the energy norm. -/
theorem tendsto_velocityNorm_comp_mul_sub (hs : 0 < s) (hs1 : s < 1) (hF : velocityNorm s F ≠ ⊤)
    (hu : ∀ n, velocityNorm s (u n) ≠ ⊤) (hM : ∀ᵐ z, |F z| ≤ M) (huM : ∀ n z, |u n z| ≤ M)
    (h : Tendsto (fun n ↦ velocityNorm s (u n - F)) atTop (𝓝 0)) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hχ : IsTest U χ) :
    Tendsto (fun n ↦ velocityNorm s ((fun z ↦ β (u n z) * χ z) - fun z ↦ β (F z) * χ z)) atTop
      (𝓝 0) := by
  obtain ⟨L, b, hb, e⟩ := exists_lipschitzWith_eq hβ M
  obtain ⟨C, hC⟩ := exists_velocityNorm_mul_le hs hs1 (hχ.contDiff.of_le (by simp))
    hχ.hasCompactSupport
  have h1 := tendsto_velocityNorm_comp (β := fun _ r ↦ b r - b 0) (b := fun r ↦ b r - b 0)
    (fun _ ↦ .of_dist_le_mul fun x y ↦ by simpa using hb.dist_le_mul x y) (by simp)
    (fun _ ↦ tendsto_const_nhds) hF hu h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.coe_ne_top (r := C))))
    (fun _ ↦ zero_le) fun n ↦ (velocityNorm_congr_ae (hM.mono fun z hz ↦ ?_)).trans_le (hC _)
  simp only [Pi.sub_apply, e _ hz, e _ (huM n z)]
  ring

/-- Integrals against a locally square integrable function converge, if the supports are in a fixed
set. -/
theorem tendsto_integral_mul_of_velocityNorm {v : Phase d → ℝ} {k : Set (Phase d)}
    (hv : MemLp v 2 (volume.restrict k)) (hF : velocityNorm s F ≠ ⊤)
    (hu : ∀ n, velocityNorm s (u n) ≠ ⊤) (hFk : ∀ z ∉ k, F z = 0) (huk : ∀ n, ∀ z ∉ k, u n z = 0)
    (h : Tendsto (fun n ↦ velocityNorm s (u n - F)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, v z * u n z) atTop (𝓝 (∫ z, v z * F z)) := by
  have e {a : Phase d → ℝ} (ha : ∀ z ∉ k, a z = 0) : ∫ z in k, v z * a z = ∫ z, v z * a z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [ha z hz]
  rw [← e hFk]
  simp only [← fun n ↦ e (huk n)]
  exact L2Convergence.tendsto_integral_mul (fun _ ↦ hv)
    (fun n ↦ (memLp_of_velocityNorm_ne_top (hu n)).restrict k) hv
    ((memLp_of_velocityNorm_ne_top hF).restrict k) (by simp)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun _ ↦
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans le_self_add)

/-- Mollifications of a convergent sequence converge in the energy norm. -/
theorem tendsto_velocityNorm_mollify_sub_of_tendsto {N : ℕ → Set (Phase d)} {ρ : ℕ → Phase d → ℝ}
    (hρ : ∀ n, IsTest (N n) (ρ n)) (h0 : ∀ n ζ, 0 ≤ ρ n ζ) (h1 : ∀ n, ∫ ζ, ρ n ζ = 1)
    (hN : Tendsto N atTop (𝓝 0).smallSets) (hF : Integrable F) (hFs : velocityNorm s F ≠ ⊤)
    (hu : ∀ n, Integrable (u n)) (h : Tendsto (fun n ↦ velocityNorm s (u n - F)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ velocityNorm s (mollify (ρ n) (u n) - F)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.add (tendsto_velocityNorm_mollify_sub hρ h0 h1 hN hF hFs))
    (fun _ ↦ zero_le) fun n ↦ ?_
  have e : mollify (ρ n) (u n) - F = mollify (ρ n) (u n - F) + (mollify (ρ n) F - F) := by
    funext z
    have hi {a : Phase d → ℝ} (ha : Integrable a) :=
      integrable_smul_comp_kmul (hρ n).contDiff.continuous (hρ n).hasCompactSupport ha z
    simp only [Pi.add_apply, Pi.sub_apply, mollify_eq_integral, smul_sub,
      integral_sub (hi (hu n)) (hi hF)]
    ring
  rw [e]
  exact velocityNorm_add_le.trans (add_le_add_left
    (velocityNorm_mollify_le (hρ n) (h0 n) (h1 n) ((hu n).sub hF)) _)

/-- **The mollified inequality**: the weak inequality is tested with the adjoint mollification of
`β'(fₙ) χ`, where `fₙ` is the mollification of a function that is equal to `f` on `V`. -/
private theorem IsJumpSub.integral_comp_mollify_add_le (hf : IsJumpSub s K U f h) (hVU : V ⊆ U)
    (hF : Integrable F) (hFf : ∀ z ∈ V, F z = f z) (hρ : IsTest N ρ) (hρ0 : ∀ ζ, 0 ≤ ρ ζ)
    (hχ : IsTest U χ) (h0 : ∀ z, 0 ≤ χ z) (hN : ∀ z ∈ tsupport χ, ∀ ζ ∈ N, kmul ζ z ∈ V)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ z ∈ tsupport χ, 0 ≤ deriv β (mollify ρ F z)) :
    IsTest V (mollify (fun ζ ↦ ρ (kinv ζ)) fun z ↦ deriv β (mollify ρ F z) * χ z) ∧
      -(∫ z, β (mollify ρ F z) * transport χ z) +
          jumpForm K f (mollify (fun ζ ↦ ρ (kinv ζ)) fun z ↦ deriv β (mollify ρ F z) * χ z) ≤
        ∫ z, h z * mollify (fun ζ ↦ ρ (kinv ζ)) (fun z ↦ deriv β (mollify ρ F z) * χ z) z := by
  obtain ⟨ha, e⟩ := integral_mul_transport_deriv_comp (contDiff_mollify hρ.contDiff
    hρ.hasCompactSupport hF.locallyIntegrable) hβ hχ
  set a := fun z ↦ deriv β (mollify ρ F z) * χ z
  have hΨ := hρ.mollify_comp_kinv ha fun z hz ↦ hN z (tsupport_mul_subset_right hz)
  have ha0 (z) : 0 ≤ a z := by
    by_cases hz : z ∈ tsupport χ
    · exact mul_nonneg (hβ0 z hz) (h0 z)
    · simp [a, image_eq_zero_of_notMem_tsupport hz]
  have hT : Integrable (transport a) := (continuous_transport ha.contDiff
    |>.integrable_of_hasCompactSupport (.intro ha.hasCompactSupport fun _ ↦
      transport_of_notMem_tsupport))
  refine ⟨hΨ, ?_⟩
  rw [← e, integral_mollify_mul hρ.contDiff.continuous hρ.hasCompactSupport hF hT]
  convert hf.le _ (hΨ.mono hVU) fun z ↦ integral_nonneg fun w ↦ mul_nonneg (hρ0 _) (ha0 w)
    using 4
  funext z
  rw [← transport_mollify_eq_mollify hρ.comp_kinv ha]
  by_cases hz : z ∈ V
  · rw [hFf z hz]
  · simp [transport_of_notMem_tsupport fun h ↦ hz (hΨ.tsupport_subset h)]

/-- **The approximation of `f` near a compact set** `k`: the mollifications of `F`, which is equal
to `f` near `k`, have values in every closed interval that contains the values of `f`, and their
compositions with smooth functions converge in the energy norm. -/
private theorem HasLocalVelocityEnergy.exists_seq_mollify (hs : 0 < s) (hs1 : s < 1)
    (hf : HasLocalVelocityEnergy s U f) (hU : IsOpen U) {k : Set (Phase d)} (hk : IsCompact k)
    (hkU : k ⊆ U) {I : Set ℝ} (hI : IsClosed I) (hIc : Convex ℝ I) (hfI : ∀ᵐ z, f z ∈ I) :
    ∃ (L : Set (Phase d)) (F : Phase d → ℝ) (N : ℕ → Set (Phase d)) (ρ : ℕ → Phase d → ℝ),
      IsCompact L ∧ k ⊆ L ∧ L ⊆ U ∧ Integrable F ∧ (∀ z ∈ L, F z = f z) ∧
      (∀ n, IsTest (N n) (ρ n)) ∧ (∀ n ζ, 0 ≤ ρ n ζ) ∧ (∀ n, ∫ ζ, ρ n ζ = 1) ∧
      Tendsto N atTop (𝓝 0).smallSets ∧
      (∀ n, ∀ z ∈ k, ∀ ζ ∈ N n, kmul ζ z ∈ interior L) ∧ (∀ n, ∀ z ∈ k, mollify (ρ n) F z ∈ I) ∧
      ∀ β : ℝ → ℝ, ContDiff ℝ 1 β → ∀ χ, IsTest U χ → tsupport χ ⊆ k → Tendsto (fun n ↦
        velocityNorm s ((fun z ↦ β (mollify (ρ n) F z) * χ z) - fun z ↦ β (f z) * χ z)) atTop
          (𝓝 0) := by
  obtain ⟨L, η, hL, hkL, hLU, hη, hη1, hηL⟩ := exists_isTest_eq_one hk hU hkU
  obtain ⟨N, ρ, hρ, hρ0, hρ1, hN, hNL⟩ := exists_seq_isTest hk isOpen_interior hkL
  obtain ⟨M, hM⟩ := hf.exists_bound
  let F := fun z ↦ η z * f z
  have tF : IsEnergyTest s U F := hf.isEnergyTest_mul hη
  have hFs := tF.velocityNorm_ne_top
  have hFf (z) (hz : z ∈ L) : F z = f z := by simp [F, hηL z hz]
  have hFM : ∀ᵐ z, |F z| ≤ M := hM.mono fun z hz ↦ abs_mul_le_of_mem (hη1 z) hz
  refine ⟨L, F, N, ρ, hL, hkL.trans interior_subset, hLU, tF.integrable, hFf, hρ, hρ0, hρ1, hN,
    hNL, fun n z hz ↦
    mollify_mem (hρ n) (hρ0 n) (hρ1 n) tF.integrable hI hIc (hfI.mono fun z hz hL ↦
      hFf z (interior_subset hL) ▸ hz) (hNL n z hz), fun β hβ χ hχ hχk ↦ ?_⟩
  have e : (fun z ↦ β (f z) * χ z) = fun z ↦ β (F z) * χ z := funext <| mul_eq_mul_of_support
    (fun _ ↦ image_eq_zero_of_notMem_tsupport) fun z hz ↦ by
      rw [hFf z (interior_subset (hkL (hχk hz)))]
  rw [e]
  exact tendsto_velocityNorm_comp_mul_sub hs hs1 hFs (fun n ↦ ((velocityNorm_mollify_le (hρ n)
    (hρ0 n) (hρ1 n) tF.integrable).trans_lt hFs.lt_top).ne) hFM (fun n z ↦ abs_le.2 (mollify_mem
      (V := univ) (hρ n) (hρ0 n) (hρ1 n) tF.integrable isClosed_Icc (convex_Icc (-M) M)
        (hFM.mono fun z hz _ ↦ abs_le.1 hz) fun _ _ ↦ mem_univ _))
    (tendsto_velocityNorm_mollify_sub hρ hρ0 hρ1 hN tF.integrable hFs) hβ hχ

/-- **The chain rule**: the weak inequality may be tested with `β'(f) χ` if `β' ≥ 0` on an interval
that contains the values of `f`. -/
theorem IsJumpSub.integral_comp_add_jumpForm_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {I : Set ℝ} (hI : IsClosed I)
    (hIc : Convex ℝ I) (hfI : ∀ᵐ z, f z ∈ I) (hβI : ∀ r ∈ I, 0 ≤ deriv β r) {χ : Phase d → ℝ}
    (hχ : IsTest U χ) (h0 : ∀ z, 0 ≤ χ z) :
    -(∫ z, β (f z) * transport χ z) + jumpForm K f (fun z ↦ deriv β (f z) * χ z) ≤
      ∫ z, h z * (deriv β (f z) * χ z) := by
  have hk := hχ.hasCompactSupport.isCompact
  obtain ⟨L, F, N, ρ, hL, hkL, hLU, hF, hFf, hρ, hρ0, hρ1, hN, hNL, hFI, hlim⟩ :=
    hf.energy.exists_seq_mollify hs hs1 hU hk hχ.tsupport_subset hI hIc hfI
  have key (n) := hf.integral_comp_mollify_add_le (interior_subset.trans hLU) hF
    (fun z hz ↦ hFf z (interior_subset hz)) (hρ n) (hρ0 n) hχ h0 (hNL n) hβ
      fun z hz ↦ hβI _ (hFI n z hz)
  have hu (n) := contDiff_mollify (hρ n).contDiff (hρ n).hasCompactSupport hF.locallyIntegrable
  have hβ1 := (contDiff_infty_iff_deriv.1 hβ).2
  have en {ψ : Phase d → ℝ} (hψ : IsTest U ψ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) :=
    hf.energy.isEnergyTest_comp_mul hs hs1 hU (hγ.of_le (by simp)) hψ
  have tn {ψ : Phase d → ℝ} (hψ : IsTest U ψ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (n : ℕ) :=
    (hψ.contDiff_mul (hγ.comp (hu n))).isEnergyTest hs hs1
  have hT := hχ.transport
  have hΨ := tendsto_velocityNorm_mollify_sub_of_tendsto (fun n ↦ (hρ n).comp_kinv)
    (fun n ζ ↦ hρ0 n _) (fun n ↦ (integral_comp_kinv _).trans (hρ1 n))
    (tendsto_preimage_kinv hN) (en hχ hβ1).integrable (en hχ hβ1).velocityNorm_ne_top
    (fun n ↦ (tn hχ hβ1 n).integrable) (hlim _ (hβ1.of_le (by simp)) χ hχ subset_rfl)
  have tΨ (n) := ((key n).1.mono (interior_subset.trans hLU)).isEnergyTest hs hs1
  have l1 := tendsto_integral_mul_of_velocityNorm (v := fun _ ↦ 1) (k := tsupport χ)
    (memLp_restrict_of_continuousOn hk continuousOn_const) (en hT hβ).velocityNorm_ne_top
    (fun n ↦ (tn hT hβ n).velocityNorm_ne_top)
    (fun z hz ↦ by simp [transport_of_notMem_tsupport hz])
    (fun n z hz ↦ by simp [transport_of_notMem_tsupport hz]) (hlim _ (hβ.of_le (by simp)) _ hT
      (closure_minimal (fun z ↦ not_imp_comm.1 transport_of_notMem_tsupport) hk.isClosed))
  have l2 := tendsto_jumpForm_right hs hs1 hLam hK hU hUR hf.energy hL hLU tΨ (en hχ hβ1)
    (fun n ↦ (key n).1.tsupport_subset.trans interior_subset) hΨ
  have l3 := tendsto_integral_mul_of_velocityNorm (hf.memLp_source L hLU hL)
    (en hχ hβ1).velocityNorm_ne_top (fun n ↦ (tΨ n).velocityNorm_ne_top) (fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hkL h)])
    (fun n z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      hz (interior_subset ((key n).1.tsupport_subset h))) hΨ
  simp only [one_mul] at l1
  exact le_of_tendsto_of_tendsto' (l1.neg.add l2) l3 fun n ↦ (key n).2

end Nonlocal

end EllipticRegularity.Kinetic
