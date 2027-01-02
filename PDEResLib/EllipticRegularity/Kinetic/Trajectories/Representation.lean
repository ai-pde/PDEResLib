import PDEResLib.EllipticRegularity.Kinetic.Equation.Approximation
import PDEResLib.EllipticRegularity.Kinetic.Trajectories.SmoothRepresentation

/-!
# The trajectory inequality

Averaging along the trajectories, and integrating by parts in their parameters to remove the
divergence, bounds a subsolution at `z` by an average at an earlier time and by averages of `∇ᵥ f`,
of the flux and of the source, with bounded weights.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The trajectory inequality for smooth subsolutions.** -/
theorem exists_le_integral_trajectory_of_contDiff
    {ψ : (𝔼 d) × (𝔼 d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ m, 0 ≤ ψ m) (hψ1 : ∫ m, ψ m = 1) {M : ℝ} (hψM : tsupport ψ ⊆ closedBall 0 M) (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F G : Phase d → ℝ) (S : Phase d → (𝔼 d)),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ S → ContDiff ℝ ∞ G → ∀ (R : ℝ) (z : Phase d), 0 < R → R ≤ R₀ →
      (∀ σ ∈ Ioc 0 R, ∀ m ∈ closedBall 0 M, transport F (kmul z (trajectory σ m)) ≤
        vDiv S (kmul z (trajectory σ m)) + G (kmul z (trajectory σ m))) →
      F z ≤ (∫ m, ψ m * F (kmul z (trajectory R m))) +
        C * ∫ c, (‖vGrad F (kmul z c)‖ + ‖S (kmul z c)‖ + |G (kmul z c)|)
          ∂trajectoryMeasure d R M := by
  obtain ⟨C, hC0, hC⟩ := exists_zero_le_integral_trajectory hψ hψ0 hψ1 hψM R₀
  refine ⟨C, hC0, fun F G S hF hS hG R z hR hR₀ h ↦ ?_⟩
  have hz : ContDiff ℝ ∞ (kmul z) := contDiff_kmul.comp (contDiff_prodMk_right z)
  have := hC _ _ _ (hF.comp hz) (hS.comp hz) (hG.comp hz) R hR hR₀
  simp only [Function.comp_def, transport_comp_kmul (hF.differentiable (by simp)),
    vGrad_comp_kmul (hF.differentiable (by simp)), vDiv_comp_kmul (hS.differentiable (by simp)),
    kmul_zero] at this
  exact this h

/-! ### Weak subsolutions -/

/-- Right translations of a set `V` by points that lead to `K` distribute the mass of a measure over
`K` at most with the constant density `ν univ`. -/
private theorem map_kmul_prod_le {V K : Set (Phase d)} (hV : MeasurableSet V) (hK : MeasurableSet K)
    {ν : Measure (Phase d)} [SFinite ν] (h : ∀ z ∈ V, ∀ᵐ c ∂ν, kmul z c ∈ K) :
    ((volume.restrict V).prod ν).map (fun q ↦ kmul q.1 q.2) ≤ ν univ • volume.restrict K := by
  have hm : Measurable fun q : Phase d × Phase d ↦ kmul q.1 q.2 := isKernel_kmul.measurable
  have hmem : ∀ᵐ c ∂((volume.restrict V).prod ν).map (fun q ↦ kmul q.1 q.2), c ∈ K :=
    (ae_map_iff hm.aemeasurable hK).2 ((Measure.ae_prod_iff_ae_ae (hm hK)).2
      ((ae_restrict_mem hV).mono h))
  rw [← Measure.restrict_eq_self_of_ae_mem hmem, ← Measure.restrict_smul]
  refine Measure.restrict_mono_measure (Measure.le_iff.2 fun s hs ↦ ?_) K
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), smul_apply, smul_eq_mul,
    mul_comm, ← lintegral_const]
  exact lintegral_mono fun c ↦ (Measure.restrict_apply_le _ _).trans_eq
    ((measurePreserving_kmul_right c).measure_preimage hs.nullMeasurableSet)

/-- Right translations from `V` into `K` by almost all points pull null sets back to null sets. -/
private theorem quasiMeasurePreserving_kmul {V K : Set (Phase d)} (hV : MeasurableSet V)
    (hK : MeasurableSet K) {ν : Measure (Phase d)} [SFinite ν]
    (h : ∀ z ∈ V, ∀ᵐ c ∂ν, kmul z c ∈ K) : QuasiMeasurePreserving (fun q ↦ kmul q.1 q.2)
      ((volume.restrict V).prod ν) (volume.restrict K) :=
  ⟨isKernel_kmul.measurable.aemeasurable,
    Measure.absolutelyContinuous_of_le_smul (map_kmul_prod_le hV hK h)⟩

/-- If functions converge to zero in `L¹(K)`, their averages along right translations from `V` into
`K` come arbitrarily close to zero at almost every point of `V`. -/
theorem ae_iInf_lintegral_kmul_eq_zero {V K : Set (Phase d)} (hV : MeasurableSet V)
    (hK : MeasurableSet K) {ν : Measure (Phase d)} [IsFiniteMeasure ν]
    (h : ∀ z ∈ V, ∀ᵐ c ∂ν, kmul z c ∈ K) {u : ℕ → Phase d → ℝ≥0∞}
    (hu : ∀ n, AEMeasurable (u n) (volume.restrict K))
    (hu0 : Tendsto (fun n ↦ ∫⁻ z in K, u n z) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume.restrict V, ⨅ n, ∫⁻ c, u n (kmul z c) ∂ν = 0 := by
  have hm : Measurable fun q : Phase d × Phase d ↦ kmul q.1 q.2 := isKernel_kmul.measurable
  have hle := map_kmul_prod_le hV hK h
  have hmap (n : ℕ) := (hu n).mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  have hcomp (n : ℕ) := (hmap n).comp_measurable hm
  refine (lintegral_eq_zero_iff' (.iInf fun n ↦ (hcomp n).lintegral_prod_right')).1
    (le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n ↦ ν univ * ∫⁻ z in K, u n z) ?_
      fun n ↦ ?_) bot_le)
  · simpa using ENNReal.Tendsto.const_mul hu0 (.inr (measure_ne_top ν univ))
  · calc _ ≤ ∫⁻ z in V, ∫⁻ c, u n (kmul z c) ∂ν := lintegral_mono fun z ↦ iInf_le _ n
      _ = ∫⁻ c, u n c ∂((volume.restrict V).prod ν).map fun q ↦ kmul q.1 q.2 := by
          rw [lintegral_map' (hmap n) hm.aemeasurable]
          exact (lintegral_prod _ (hcomp n)).symm
      _ ≤ _ := (lintegral_mono' hle le_rfl).trans_eq (lintegral_smul_measure _ _)

/-- On a space of finite measure, convergence in `L²` implies convergence in `L¹`. -/
private theorem tendsto_lintegral_eNorm_of_eLpNorm_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → E}
    (hh : ∀ n, AEStronglyMeasurable (h n) μ)
    (h0 : Tendsto (fun n ↦ eLpNorm (h n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ z, ‖h n z‖ₑ ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n ↦ eLpNorm (h n) 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) ?_
    (fun _ ↦ bot_le) fun n ↦ ?_
  · simpa using ENNReal.Tendsto.mul_const h0 (.inr (by finiteness))
  · rw [← eLpNorm_one_eq_lintegral_eNorm (hh n)]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two (hh n)

/-- A difference to a mean changes at most by the change of the value and the mean change. -/
private theorem ofReal_sub_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : Integrable b μ) (x y : ℝ) :
    ENNReal.ofReal (x - ∫ c, a c ∂μ) ≤
      ENNReal.ofReal (y - ∫ c, b c ∂μ) + (‖y - x‖ₑ + ∫⁻ c, ‖b c - a c‖ₑ ∂μ) := by
  by_cases hab : ∫⁻ c, ‖b c - a c‖ₑ ∂μ = ⊤
  · simp [hab]
  have hi : Integrable (fun c ↦ b c - a c) μ :=
    ⟨hb.aestronglyMeasurable.sub ha, lt_top_iff_ne_top.2 hab⟩
  have hai : Integrable a μ := (hb.sub hi).congr (.of_forall fun c ↦ sub_sub_cancel _ _)
  have : x - ∫ c, a c ∂μ = (y - ∫ c, b c ∂μ) + (-(y - x) + ∫ c, (b c - a c) ∂μ) := by
    rw [integral_sub hb hai]
    ring
  rw [this]
  exact ENNReal.ofReal_add_le.trans (add_le_add_right (ENNReal.ofReal_add_le.trans (add_le_add
    ((Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
    ((Real.ofReal_le_eNorm _).trans (eNorm_integral_le_lintegral_eNorm _)))) _)

/-- The distribution of the end points at time `-R⁴` of the trajectories with the density `ψ` of the
parameters. -/
def endMeasure (ψ : (𝔼 d) × (𝔼 d) → ℝ) (R : ℝ) :
    Measure (Phase d) :=
  (volume.withDensity fun m ↦ ENNReal.ofReal (ψ m)).map (trajectory R)

/-- The distribution of the trajectories is finite. -/
instance (R M : ℝ) : IsFiniteMeasure (trajectoryMeasure d R M) := by
  have h : volume (Ioc 0 R ×ˢ closedBall (0 : (𝔼 d) × 𝔼 d) M) ≠ ⊤ :=
    ((isBounded_Ioc 0 R).prod isBounded_closedBall).measure_lt_top.ne
  have := isFiniteMeasure_restrict.2 h
  exact Measure.isFiniteMeasure_map _ _

/-- Integrals over the end points are weighted integrals over the parameters. -/
theorem integral_endMeasure {ψ : (𝔼 d) × (𝔼 d) → ℝ}
    (hψ : Measurable ψ) (hψ0 : ∀ m, 0 ≤ ψ m) {R : ℝ} {a : Phase d → ℝ}
    (ha : AEStronglyMeasurable a (endMeasure ψ R)) :
    ∫ c, a c ∂endMeasure ψ R = ∫ m, ψ m * a (trajectory R m) := by
  rw [endMeasure, integral_map (continuous_trajectory R).measurable.aemeasurable ha,
    integral_withDensity_eq_integral_toReal_smul hψ.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (hψ0 _)]

/-- A set that contains the trajectories has full measure for the distributions of the starting
point, of the trajectories and of the end points. -/
private theorem ae_mem_trajectory {ψ : (𝔼 d) × (𝔼 d) → ℝ} {M R : ℝ} (hψ : Measurable ψ)
    (hψM : tsupport ψ ⊆ closedBall 0 M) (hR : 0 < R) (hM : 0 ≤ M)
    {A : Set (Phase d)} (hA : MeasurableSet A)
    (h : ∀ σ ∈ Icc 0 R, ∀ m ∈ closedBall 0 M, trajectory σ m ∈ A) :
    ∀ᵐ c ∂(.dirac 0 + (trajectoryMeasure d R M + endMeasure ψ R)), c ∈ A := by
  have ht := (contDiff_trajectory (d := d)).continuous.measurable
  refine ae_add_measure_iff.2 ⟨(ae_dirac_iff hA).2 ?_, ae_add_measure_iff.2
    ⟨(ae_map_iff ht.aemeasurable hA).2 ?_,
      (ae_map_iff (continuous_trajectory R).measurable.aemeasurable hA).2 ?_⟩⟩
  · simpa [trajectory, ← Prod.zero_eq_mk] using h 0 ⟨le_rfl, hR.le⟩ 0 (mem_closedBall_self hM)
  · exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall)).mono
      fun q hq ↦ h _ (Ioc_subset_Icc_self hq.1) _ hq.2
  · refine (ae_withDensity_iff hψ.ennreal_ofReal).2 (.of_forall fun m hm ↦ ?_)
    exact h R ⟨hR.le, le_rfl⟩ m (hψM (subset_tsupport ψ fun h0 ↦ hm (by simp [h0])))

/-- The distribution of the end points is finite. -/
theorem isFiniteMeasure_endMeasure {ψ : (𝔼 d) × (𝔼 d) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (R : ℝ) : IsFiniteMeasure (endMeasure ψ R) :=
  have := isFiniteMeasure_withDensity_ofReal
    (hψ.integrable_of_hasCompactSupport (μ := volume) hψc).hasFiniteIntegral
  Measure.isFiniteMeasure_map _ _

/-- Continuous functions are integrable over the end points. -/
theorem integrable_endMeasure {ψ : (𝔼 d) × (𝔼 d) → ℝ}
    (hψ : Continuous ψ) (hψ0 : ∀ m, 0 ≤ ψ m) (hψc : HasCompactSupport ψ) {F : Phase d → ℝ}
    (hF : Continuous F) (R : ℝ) : Integrable F (endMeasure ψ R) := by
  have ht := continuous_trajectory (d := d) R
  rw [endMeasure, integrable_map_measure hF.aestronglyMeasurable ht.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hψ.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hψ0 _)]
  exact (hψ.smul (hF.comp ht)).integrable_of_hasCompactSupport hψc.smul_right

/-- The approximations of a subsolution converge in `L¹(K)`, with the velocity gradients, the fluxes
and the sources. -/
theorem IsKineticSub.exists_tendsto_lintegral {U : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → (𝔼 d)} (h : IsKineticSub U f H S g) (hU : IsOpen U)
    {K : Set (Phase d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (F G : ℕ → Phase d → ℝ) (S' : ℕ → Phase d → (𝔼 d)),
      (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ n, ContDiff ℝ ∞ (S' n)) ∧ (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ n, ∀ z ∈ K, transport (F n) z ≤ vDiv (S' n) z + G n z) ∧
      (∀ n, AEMeasurable (fun z ↦ ‖vGrad (F n) z - H z‖ₑ + ‖S' n z - S z‖ₑ + ‖G n z - g z‖ₑ)
        (volume.restrict K)) ∧
      Tendsto (fun n ↦ ∫⁻ z in K, (‖F n z - f z‖ₑ +
        (‖vGrad (F n) z - H z‖ₑ + ‖S' n z - S z‖ₑ + ‖G n z - g z‖ₑ))) atTop (𝓝 0) := by
  obtain ⟨F, S', G, hF, hS, hG, -, hle, h1, h2, h3, h4⟩ :=
    h.exists_approx hU hK hKU isClosed_univ convex_univ (by simp)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have e1 (n : ℕ) := (hF n).continuous.aestronglyMeasurable.sub
    (h.memLp K hKU hK).aestronglyMeasurable
  have e2 (n : ℕ) := (contDiff_vGrad (hF n)).continuous.aestronglyMeasurable.sub
    (h.memLp_grad K hKU hK).aestronglyMeasurable
  have e3 (n : ℕ) := (hS n).continuous.aestronglyMeasurable.sub
    (h.memLp_flux K hKU hK).aestronglyMeasurable
  have e4 (n : ℕ) := (hG n).continuous.aestronglyMeasurable.sub
    (h.integrableOn K hKU hK).aestronglyMeasurable
  refine ⟨F, G, S', hF, hS, hG, hle, fun n ↦ ((e2 n).eNorm.add (e3 n).eNorm).add (e4 n).eNorm, ?_⟩
  have := (tendsto_lintegral_eNorm_of_eLpNorm_two e1 h1).add
    (((tendsto_lintegral_eNorm_of_eLpNorm_two e2 h2).add
      (tendsto_lintegral_eNorm_of_eLpNorm_two e3 h3)).add
        (h4.congr fun n ↦ eLpNorm_one_eq_lintegral_eNorm (e4 n)))
  simp only [add_zero] at this
  exact this.congr fun n ↦ .symm <| (lintegral_add_left' (e1 n).eNorm _).trans <| congrArg _ <|
    (lintegral_add_left' ((e2 n).eNorm.add (e3 n).eNorm) _).trans <| congrArg (· + _) <|
      lintegral_add_left' (e2 n).eNorm _

/-- The mean size of functions is bounded by the mean size of approximated functions and the mean
error. -/
private theorem ofReal_integral_add_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {P Q H S : α → E} {G g : α → ℝ}
    (hD : AEMeasurable (fun c ↦ ‖P c - H c‖ₑ + ‖Q c - S c‖ₑ + ‖G c - g c‖ₑ) μ) :
    ENNReal.ofReal (∫ c, (‖P c‖ + ‖Q c‖ + |G c|) ∂μ) ≤ ∫⁻ c, (‖H c‖ₑ + ‖S c‖ₑ + ‖g c‖ₑ) ∂μ +
      ∫⁻ c, (‖P c - H c‖ₑ + ‖Q c - S c‖ₑ + ‖G c - g c‖ₑ) ∂μ := by
  rw [← lintegral_add_right' _ hD]
  refine ((Real.ofReal_le_eNorm _).trans (eNorm_integral_le_lintegral_eNorm _)).trans
    (lintegral_mono fun c ↦ ?_)
  calc _ ≤ ‖P c‖ₑ + ‖Q c‖ₑ + ‖G c‖ₑ := by
        simpa using eNorm_add₃_le (a := ‖P c‖) (b := ‖Q c‖) (c := |G c|)
    _ ≤ (‖H c‖ₑ + ‖P c - H c‖ₑ) + (‖S c‖ₑ + ‖Q c - S c‖ₑ) + (‖g c‖ₑ + ‖G c - g c‖ₑ) := by
        gcongr <;> exact (congrArg _ (add_sub_cancel _ _)).symm.trans_le (eNorm_add_le _ _)
    _ = _ := by ring

/-- The trajectory inequality for a function `F` implies the one for `f` up to the average of the
errors. -/
private theorem ofReal_sub_integral_trajectory_le
    {ψ : (𝔼 d) × (𝔼 d) → ℝ} (hψ : Measurable ψ)
    (hψ0 : ∀ m, 0 ≤ ψ m) {C M R : ℝ} (hC : 0 ≤ C) {f g F G : Phase d → ℝ}
    {H S P Q : Phase d → (𝔼 d)} (hf : AEStronglyMeasurable f (endMeasure ψ R))
    (hF : Integrable F (endMeasure ψ R))
    (hD : AEMeasurable (fun c ↦ ‖P c - H c‖ₑ + ‖Q c - S c‖ₑ + ‖G c - g c‖ₑ)
      (trajectoryMeasure d R M))
    (h : F 0 ≤ (∫ m, ψ m * F (trajectory R m)) +
      C * ∫ c, (‖P c‖ + ‖Q c‖ + |G c|) ∂trajectoryMeasure d R M) :
    ENNReal.ofReal (f 0 - ∫ m, ψ m * f (trajectory R m)) ≤
      ENNReal.ofReal C * ∫⁻ c, (‖H c‖ₑ + ‖S c‖ₑ + ‖g c‖ₑ) ∂trajectoryMeasure d R M +
      (ENNReal.ofReal C + 1) * ∫⁻ c, (‖F c - f c‖ₑ + (‖P c - H c‖ₑ + ‖Q c - S c‖ₑ + ‖G c - g c‖ₑ))
        ∂(.dirac 0 + (trajectoryMeasure d R M + endMeasure ψ R)) := by
  rw [← integral_endMeasure hψ hψ0 hf]
  rw [← integral_endMeasure hψ hψ0 hF.aestronglyMeasurable] at h
  have h1 := (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2 h)).trans_eq (ENNReal.ofReal_mul hC)
  refine (ofReal_sub_integral_le hf hF (f 0) (F 0)).trans ((add_le_add_left
    (h1.trans (mul_le_mul_right (ofReal_integral_add_le hD) _)) _).trans ?_)
  rw [mul_add, add_assoc, add_mul, one_mul]
  simp only [lintegral_add_measure, lintegral_dirac]
  gcongr
  · exact le_add_self.trans' (le_add_right (lintegral_mono fun c ↦ le_add_self))
  · exact le_self_add
  · exact le_add_self.trans' (lintegral_mono fun c ↦ le_self_add)

/-- **The trajectory inequality for weak subsolutions**, for almost every starting point `z ∈ V`
if the trajectories from `V` stay in a compact subset of `U`. -/
theorem exists_ae_le_trajectory {ψ : (𝔼 d) × (𝔼 d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ m, 0 ≤ ψ m) (hψ1 : ∫ m, ψ m = 1) {M : ℝ}
    (hψM : tsupport ψ ⊆ closedBall 0 M) (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V K : Set (Phase d)) (f g : Phase d → ℝ)
      (H S : Phase d → (𝔼 d)), IsOpen U → MeasurableSet V → IsCompact K → K ⊆ U →
      IsKineticSub U f H S g →
      (∀ z ∈ V, ∀ σ ∈ Icc 0 R₀, ∀ m ∈ closedBall 0 M, kmul z (trajectory σ m) ∈ K) →
      ∀ R, 0 < R → R ≤ R₀ → ∀ᵐ z ∂volume.restrict V,
        ENNReal.ofReal (f z - ∫ m, ψ m * f (kmul z (trajectory R m))) ≤ ENNReal.ofReal C *
          ∫⁻ c, (‖H (kmul z c)‖ₑ + ‖S (kmul z c)‖ₑ + ‖g (kmul z c)‖ₑ)
            ∂trajectoryMeasure d R M := by
  obtain ⟨C, hC0, hC⟩ := exists_le_integral_trajectory_of_contDiff hψ hψ0 hψ1 hψM R₀
  refine ⟨C, hC0, fun U V K f g H S hU hV hK hKU h hVK R hR hR₀ ↦ ?_⟩
  have hM : 0 ≤ M := by
    by_contra! hM
    rw [closedBall_eq_empty.2 hM, subset_empty_iff, tsupport_eq_empty_iff] at hψM
    simp [hψM] at hψ1
  have hψc := (isCompact_closedBall 0 M).of_isClosed_subset (isClosed_tsupport ψ) hψM
  have := isFiniteMeasure_endMeasure hψ.continuous hψc R
  obtain ⟨F, G, S', hF, hS, hG, hle, hD, hlim⟩ := h.exists_tendsto_lintegral hU hK hKU
  have hmem (z : Phase d) (hz : z ∈ V) := ae_mem_trajectory hψ.continuous.measurable hψM hR hM
    (hK.measurableSet.preimage (isKernel_kmul.left z).measurable)
      fun σ hσ ↦ hVK z hz σ ⟨hσ.1, hσ.2.trans hR₀⟩
  have hq := quasiMeasurePreserving_kmul hV hK.measurableSet hmem
  have hfm := (h.memLp K hKU hK).aestronglyMeasurable
  filter_upwards [ae_iInf_lintegral_kmul_eq_zero hV hK.measurableSet hmem (fun n ↦
      ((hF n).continuous.aestronglyMeasurable.sub hfm).eNorm.add (hD n)) hlim, ae_restrict_mem hV,
    (hfm.comp_quasiMeasurePreserving hq).prodMk_left,
    ae_all_iff.2 fun n ↦ ((hD n).aestronglyMeasurable.comp_quasiMeasurePreserving hq).prodMk_left]
    with z hz hzV hfz hDz
  have hzc := (contDiff_kmul.comp (contDiff_prodMk_right z)).continuous
  have hn (n : ℕ) := ofReal_sub_integral_trajectory_le (f := fun c ↦ f (kmul z c))
    (g := fun c ↦ g (kmul z c)) (H := fun c ↦ H (kmul z c)) (S := fun c ↦ S (kmul z c))
    hψ.continuous.measurable hψ0 hC0
    (hfz.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_left le_rfl)))
    (integrable_endMeasure hψ.continuous hψ0 hψc ((hF n).continuous.comp hzc) R)
    ((hDz n).aemeasurable.mono_measure
      ((Measure.le_add_right le_rfl).trans (Measure.le_add_left le_rfl))) (by
      simpa using hC (F n) (G n) (S' n) (hF n) (hS n) (hG n) R z hR hR₀ fun σ hσ m hm ↦
        hle n _ (hVK z hzV σ ⟨hσ.1.le, hσ.2.trans hR₀⟩ m hm))
  simp only [kmul_zero] at hn
  refine (le_iInf hn).trans_eq ?_
  rw [← ENNReal.add_iInf, ← ENNReal.mul_iInf_of_ne (by simp) (by finiteness)]
  exact (congrArg (_ + _ * ·) hz).trans (by simp)

end EllipticRegularity.Kinetic
