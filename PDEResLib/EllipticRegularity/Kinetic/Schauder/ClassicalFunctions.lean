import PDEResLib.EllipticRegularity.Kinetic.Equation.Mollification
import PDEResLib.EllipticRegularity.Kinetic.Schauder.InteriorBounds

/-!
# Functions with continuous kinetic derivatives of order two

The Schauder estimates apply to functions `f` for which `(∂ₜ + v·∇ₓ) f`, `∇ᵥ f` and `∇ᵥ² f` exist
and are continuous. Averages over left translations, which commute with the operator, approximate
them by smooth functions. The translations only use earlier times.

## Main definitions

* `leftMean ρ g`: the average over left translations.

## Main results

* `IsKineticC2On.comp_map`, `IsKineticC2On.sub`: composition with a Galilean scaling, differences.
* `kolmogorovOp_leftMean`: the operator commutes with the averages.
* `IsKineticC2On.exists_contDiff_approx`: approximation by smooth functions.
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {f : Phase d → ℝ}
  {U : Set (Phase d)}

/-- The Kolmogorov operator of a function of the class is continuous. -/
theorem IsKineticC2On.continuousOn_kolmogorovOp (hf : IsKineticC2On f U) :
    ContinuousOn (kolmogorovOp A f) U :=
  hf.continuousOn_flowDeriv.sub (continuousOn_finsetSum _ fun _ _ ↦
    (hf.continuousOn_vFDeriv_two.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- Restriction to a smaller set. -/
theorem IsKineticC2On.mono {V : Set (Phase d)} (hf : IsKineticC2On f U) (h : V ⊆ U) :
    IsKineticC2On f V where
  differentiableAt_flow z hz := hf.differentiableAt_flow z (h hz)
  differentiableAt_v z hz := hf.differentiableAt_v z (h hz)
  differentiableAt_vFDeriv z hz := hf.differentiableAt_vFDeriv z (h hz)
  continuousOn := hf.continuousOn.mono h
  continuousOn_flowDeriv := hf.continuousOn_flowDeriv.mono h
  continuousOn_vFDeriv := hf.continuousOn_vFDeriv.mono h
  continuousOn_vFDeriv_two := hf.continuousOn_vFDeriv_two.mono h

/-- Functions which agree near a point agree near it as functions of the velocity. -/
private theorem eventuallyEq_velocity {F : Type*} {f g : Phase d → F} {z : Phase d}
    (h : f =ᶠ[𝓝 z] g) :
    (fun w ↦ f (z.1, z.2.1, w)) =ᶠ[𝓝 z.2.2] fun w ↦ g (z.1, z.2.1, w) :=
  have hc : ContinuousAt (fun w ↦ ((z.1, z.2.1, w) : Phase d)) z.2.2 := by fun_prop
  hc.eventually h

/-- The differential in the velocity only depends on the values near the point. -/
theorem vFDeriv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Phase d → F}
    {z : Phase d} (h : f =ᶠ[𝓝 z] g) : vFDeriv f z = vFDeriv g z :=
  (eventuallyEq_velocity h).fderiv_eq

/-- The differential in the velocity of a difference. -/
theorem vFDeriv_fun_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Phase d → F}
    {z : Phase d} (hf : DifferentiableAt ℝ (fun w ↦ f (z.1, z.2.1, w)) z.2.2)
    (hg : DifferentiableAt ℝ (fun w ↦ g (z.1, z.2.1, w)) z.2.2) :
    vFDeriv (fun y ↦ f y - g y) z = vFDeriv f z - vFDeriv g z :=
  fderiv_fun_sub hf hg

/-- **Differences** of functions of the kinetic class. -/
theorem IsKineticC2On.sub {g : Phase d → ℝ} (hf : IsKineticC2On f U) (hg : IsKineticC2On g U)
    (hU : IsOpen U) : IsKineticC2On (fun y ↦ f y - g y) U ∧
      ∀ z ∈ U, kolmogorovOp A (fun y ↦ f y - g y) z = kolmogorovOp A f z - kolmogorovOp A g z := by
  have h1 : ∀ z ∈ U, flowDeriv (fun y ↦ f y - g y) z = flowDeriv f z - flowDeriv g z :=
    fun z hz ↦ deriv_fun_sub (hf.differentiableAt_flow z hz) (hg.differentiableAt_flow z hz)
  have h2 : ∀ z ∈ U, vFDeriv (fun y ↦ f y - g y) z = vFDeriv f z - vFDeriv g z :=
    fun z hz ↦ vFDeriv_fun_sub (hf.differentiableAt_v z hz) (hg.differentiableAt_v z hz)
  have h2' : ∀ z ∈ U, vFDeriv (fun y ↦ f y - g y) =ᶠ[𝓝 z] fun y ↦ vFDeriv f y - vFDeriv g y :=
    fun z hz ↦ (hU.eventually_mem hz).mono h2
  have h3 : ∀ z ∈ U, vFDeriv (vFDeriv (fun y ↦ f y - g y)) z =
      vFDeriv (vFDeriv f) z - vFDeriv (vFDeriv g) z := fun z hz ↦ (vFDeriv_congr (h2' z hz)).trans
    (vFDeriv_fun_sub (hf.differentiableAt_vFDeriv z hz) (hg.differentiableAt_vFDeriv z hz))
  refine ⟨⟨fun z hz ↦ (hf.differentiableAt_flow z hz).sub (hg.differentiableAt_flow z hz),
    fun z hz ↦ (hf.differentiableAt_v z hz).sub (hg.differentiableAt_v z hz),
    fun z hz ↦ ((hf.differentiableAt_vFDeriv z hz).sub
      (hg.differentiableAt_vFDeriv z hz)).congr_of_eventuallyEq (eventuallyEq_velocity (h2' z hz)),
    hf.continuousOn.sub hg.continuousOn,
    (hf.continuousOn_flowDeriv.sub hg.continuousOn_flowDeriv).congr h1,
    (hf.continuousOn_vFDeriv.sub hg.continuousOn_vFDeriv).congr h2,
    (hf.continuousOn_vFDeriv_two.sub hg.continuousOn_vFDeriv_two).congr h3⟩, fun z hz ↦ ?_⟩
  rw [kolmogorovOp, h1 z hz, h3 z hz, hessianTrace_sub, kolmogorovOp, kolmogorovOp]
  ring

/-- Differentiability in the velocity after a Galilean scaling. -/
private theorem differentiableAt_v_comp_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Phase d → F} {z y : Phase d} {r : ℝ}
    (h : DifferentiableAt ℝ (fun w ↦ g (((kinetic d).map z r y).1, ((kinetic d).map z r y).2.1, w))
      ((kinetic d).map z r y).2.2) :
    DifferentiableAt ℝ (fun w ↦ g ((kinetic d).map z r (y.1, y.2.1, w))) y.2.2 :=
  DifferentiableAt.comp y.2.2 (f := fun w ↦ z.2.2 + r • w)
    (g := fun w ↦ g (((kinetic d).map z r y).1, ((kinetic d).map z r y).2.1, w)) h (by fun_prop)

/-- **Galilean scalings** preserve the kinetic class. -/
theorem IsKineticC2On.comp_map (hf : IsKineticC2On f U) (z : Phase d) (r : ℝ) :
    IsKineticC2On (f ∘ (kinetic d).map z r) ((kinetic d).map z r ⁻¹' U) := by
  have hc := (contDiff_kinetic_map z r).continuous.continuousOn (s := (kinetic d).map z r ⁻¹' U)
  have hm := mapsTo_preimage ((kinetic d).map z r) U
  refine ⟨fun y hy ↦ ?_, fun y hy ↦
    differentiableAt_v_comp_map (hf.differentiableAt_v _ hy), fun y hy ↦ ?_,
    hf.continuousOn.comp hc hm,
    (continuousOn_const.mul (hf.continuousOn_flowDeriv.comp hc hm)).congr fun y _ ↦
      flowDeriv_comp_map f z r y,
    ((hf.continuousOn_vFDeriv.comp hc hm).const_smul r).congr fun y _ ↦ vFDeriv_comp_map f z r y,
    ((hf.continuousOn_vFDeriv_two.comp hc hm).const_smul (r ^ 2)).congr fun y _ ↦
      vFDeriv_vFDeriv_comp_map f z r y⟩
  · simp only [Function.comp_apply, kinetic_map_freeFlow]
    exact DifferentiableAt.comp (0 : ℝ) (f := fun s ↦ r ^ 2 * s)
      (g := fun s ↦ f (freeFlow ((kinetic d).map z r y) s))
        (by simpa using hf.differentiableAt_flow _ hy) (by fun_prop)
  · simp only [vFDeriv_comp_map]
    exact (differentiableAt_v_comp_map (hf.differentiableAt_vFDeriv _ hy)).const_smul r

/-! ### Means of left translates -/

section Means

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ρ : Phase d → ℝ}

/-- The mean `∫ ρ(ζ) g(ζ ∘ z) dζ` of the left translates of a function on `U`, where only the
translates in `U` occur. -/
def leftMean (ρ : Phase d → ℝ) (g : Phase d → F) (z : Phase d) : F := ∫ ζ, ρ ζ • g (kmul ζ z)

/-- The mean is an integral over the support of the weight. -/
private theorem leftMean_eq (ρ : Phase d → ℝ) (g : Phase d → F) (z : Phase d) :
    leftMean ρ g z = ∫ ζ in tsupport ρ, ρ ζ • g (kmul ζ z) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ by
    rw [image_eq_zero_of_notMem_tsupport hζ, zero_smul]).symm

/-- The points whose translates by the support of the weight lie in an open set form an open set. -/
theorem isOpen_forall_kmul_mem {K : Set (Phase d)} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {z | ∀ ζ ∈ K, kmul ζ z ∈ U} :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦ hK.eventually_forall_of_forall_eventually fun ζ hζ ↦
    (contDiff_kmul.continuous.comp continuous_swap).continuousAt.eventually
      (hU.mem_nhds (hz ζ hζ))

/-- **Differentiation of a mean of left translates** along a curve or surface `T`. -/
private theorem hasFDerivAt_leftMean (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hU : IsOpen U) {g : Phase d → F} {g' : Phase d → X →L[ℝ] F} (hg : ContinuousOn g U)
    (hg' : ContinuousOn g' U) {T : X → Phase d} (hT : Continuous T) {x₀ : X}
    (hz : ∀ ζ ∈ tsupport ρ, kmul ζ (T x₀) ∈ U)
    (hd : ∀ ζ x, kmul ζ (T x) ∈ U → HasFDerivAt (fun x ↦ g (kmul ζ (T x))) (g' (kmul ζ (T x))) x) :
    HasFDerivAt (fun x ↦ leftMean ρ g (T x)) (leftMean ρ g' (T x₀)) x₀ := by
  have hm : Continuous fun q : X × Phase d ↦ kmul q.2 (T q.1) :=
    contDiff_kmul.continuous.comp (continuous_snd.prodMk (hT.comp continuous_fst))
  set V := T ⁻¹' {z | ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U}
  have hV : IsOpen V := (isOpen_forall_kmul_mem hρc hU).preimage hT
  have hmaps : MapsTo (fun q : X × Phase d ↦ kmul q.2 (T q.1)) (V ×ˢ tsupport ρ) U :=
    fun q hq ↦ hq.1 _ hq.2
  have hρ2 : ContinuousOn (fun q : X × Phase d ↦ ρ q.2) (V ×ˢ tsupport ρ) :=
    (hρ.comp continuous_snd).continuousOn
  have hd' : ∀ x ∈ V, ∀ ζ ∈ tsupport ρ, HasFDerivAt (fun x ↦ ρ ζ • g (kmul ζ (T x)))
      (ρ ζ • g' (kmul ζ (T x))) x := fun x hx ζ hζ ↦ (hd ζ x (hx ζ hζ)).const_smul _
  simp only [leftMean_eq]
  refine (hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
    (F := fun x ζ ↦ ρ ζ • g (kmul ζ (T x))) (hV.mem_nhds hz) hρc
    (isClosed_tsupport ρ).measurableSet hρc.measure_ne_top subset_rfl
    (hρ2.smul (hg.comp hm.continuousOn hmaps))
    (fun ζ hζ x hx ↦ (hd' x hx ζ hζ).differentiableAt.differentiableWithinAt)
    ((hρ2.smul (hg'.comp hm.continuousOn hmaps)).congr fun q hq ↦
      (hd' q.1 hq.1 q.2 hq.2).fderiv)).congr_fderiv ?_
  exact setIntegral_congr_fun (isClosed_tsupport ρ).measurableSet fun ζ hζ ↦ (hd' x₀ hz ζ hζ).fderiv

/-- The function under the integral in a mean is integrable. -/
private theorem integrableOn_leftMean (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    {g : Phase d → F} (hg : ContinuousOn g U) {z : Phase d} (hz : ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U) :
    IntegrableOn (fun ζ ↦ ρ ζ • g (kmul ζ z)) (tsupport ρ) :=
  (hρ.continuousOn.smul (hg.comp (contDiff_kmul.continuous.comp
    (by fun_prop : Continuous fun ζ ↦ (ζ, z))).continuousOn hz)).integrableOn_compact hρc

/-- **Means of left translates commute with the differential in the velocity.** -/
theorem vFDeriv_leftMean (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hU : IsOpen U)
    {g : Phase d → F} (hd : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ g (z.1, z.2.1, w)) z.2.2)
    (hg : ContinuousOn g U) (hg' : ContinuousOn (vFDeriv g) U) {z : Phase d}
    (hz : ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U) :
    vFDeriv (leftMean ρ g) z = leftMean ρ (vFDeriv g) z := by
  refine (hasFDerivAt_leftMean hρ hρc hU hg hg' (T := fun w ↦ (z.1, z.2.1, w)) (x₀ := z.2.2)
    (by fun_prop) hz fun ζ w hw ↦ ?_).fderiv
  exact (hd _ hw).hasFDerivAt.comp w ((hasFDerivAt_id w).const_add ζ.2.2)

/-- The derivative along the free flow at other times. -/
theorem IsKineticC2On.hasDerivAt_freeFlow (hf : IsKineticC2On f U) {z : Phase d} {s : ℝ}
    (hz : freeFlow z s ∈ U) :
    HasDerivAt (fun s ↦ f (freeFlow z s)) (flowDeriv f (freeFlow z s)) s := by
  have h1 := (hf.differentiableAt_flow _ hz).hasDerivAt
  rw [← sub_self s] at h1
  have e (r : ℝ) : freeFlow (freeFlow z s) (r - s) = freeFlow z r := by
    simp [freeFlow, sub_smul, add_assoc]
  have h2 := h1.comp_sub_const s s
  simp only [e, sub_self] at h2
  exact h2

/-- **Means of left translates commute with the derivative along the free flow.** -/
theorem flowDeriv_leftMean (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hU : IsOpen U)
    (hf : IsKineticC2On f U) {z : Phase d} (hz : ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U) :
    flowDeriv (leftMean ρ f) z = leftMean ρ (flowDeriv f) z := by
  have hc := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn
    hf.continuousOn_flowDeriv
  have e : ∀ ζ s, kmul ζ (freeFlow z s) = freeFlow (kmul ζ z) s := fun ζ s ↦ by
    simpa [kinetic, kmul] using kinetic_map_freeFlow ζ 1 z s
  have h := (hasFDerivAt_leftMean hρ hρc hU hf.continuousOn hc (T := freeFlow z) (x₀ := 0)
    (continuous_freeFlow z) (by simpa using hz) fun ζ s hs ↦ by
      simp only [e] at hs ⊢
      exact (hf.hasDerivAt_freeFlow hs).hasFDerivAt).hasDerivAt.deriv
  refine h.trans ?_
  rw [freeFlow_zero, leftMean_eq, leftMean_eq,
    ContinuousLinearMap.integral_apply (integrableOn_leftMean hρ hρc hc hz)]
  simp

/-- Means of left translates commute with the second differential in the velocity. -/
theorem vFDeriv_vFDeriv_leftMean (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hU : IsOpen U)
    (hf : IsKineticC2On f U) {z : Phase d} (hz : ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U) :
    vFDeriv (vFDeriv (leftMean ρ f)) z = leftMean ρ (vFDeriv (vFDeriv f)) z := by
  rw [← vFDeriv_leftMean hρ hρc hU hf.differentiableAt_vFDeriv hf.continuousOn_vFDeriv
    hf.continuousOn_vFDeriv_two hz]
  refine vFDeriv_congr ?_
  filter_upwards [(isOpen_forall_kmul_mem hρc hU).mem_nhds hz] with y hy
  exact vFDeriv_leftMean hρ hρc hU hf.differentiableAt_v hf.continuousOn hf.continuousOn_vFDeriv hy

/-- The trace as a continuous linear map. -/
private def traceCLM (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (A (stdOrthonormalBasis ℝ _ i))).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (stdOrthonormalBasis ℝ _ i))

/-- The value of the trace. -/
private theorem traceCLM_apply
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    traceCLM A B = hessianTrace A B := by
  simp [traceCLM, hessianTrace]

/-- **Means of left translates commute with the Kolmogorov operator.** -/
theorem kolmogorovOp_leftMean (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hU : IsOpen U)
    (hf : IsKineticC2On f U) {z : Phase d} (hz : ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U) :
    kolmogorovOp A (leftMean ρ f) z = leftMean ρ (kolmogorovOp A f) z := by
  have i1 := integrableOn_leftMean hρ hρc hf.continuousOn_flowDeriv hz
  have i2 := integrableOn_leftMean hρ hρc hf.continuousOn_vFDeriv_two hz
  have h2 : hessianTrace A (leftMean ρ (vFDeriv (vFDeriv f)) z) =
      ∫ ζ in tsupport ρ, traceCLM A (ρ ζ • vFDeriv (vFDeriv f) (kmul ζ z)) := by
    rw [leftMean_eq]
    exact (traceCLM_apply _).symm.trans ((traceCLM A).integral_comp_comm i2).symm
  rw [kolmogorovOp, vFDeriv_vFDeriv_leftMean hρ hρc hU hf hz, h2,
    flowDeriv_leftMean hρ hρc hU hf hz, leftMean_eq, leftMean_eq,
    ← integral_sub i1 ((traceCLM A).integrable_comp i2)]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [map_smul, ← smul_sub, traceCLM_apply]
  rfl

/-- **Means with a probability density** stay close to a number `c` if the translates do. -/
theorem abs_leftMean_sub_le (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (h0 : ∀ ζ, 0 ≤ ρ ζ)
    (h1 : ∫ ζ, ρ ζ = 1) (hf : ContinuousOn f U) {z : Phase d} (hz : ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U)
    {c ε : ℝ} (hc : ∀ ζ ∈ tsupport ρ, |f (kmul ζ z) - c| ≤ ε) : |leftMean ρ f z - c| ≤ ε := by
  have hi : IntegrableOn ρ (tsupport ρ) := hρ.continuousOn.integrableOn_compact hρc
  have e : ∀ a : ℝ, ∫ ζ in tsupport ρ, ρ ζ * a = a := fun a ↦ by
    rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun ζ hζ ↦ image_eq_zero_of_notMem_tsupport hζ, h1, one_mul]
  rw [leftMean_eq, ← e c, ← integral_sub (integrableOn_leftMean hρ hρc hf hz) (hi.mul_const c),
    ← e ε, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const ε) ?_
  filter_upwards [ae_restrict_mem (isClosed_tsupport ρ).measurableSet] with ζ hζ
  rw [smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 ζ)]
  exact mul_le_mul_of_nonneg_left (hc ζ hζ) (h0 ζ)

end Means

/-- The Kolmogorov operator only depends on the values near the point. -/
theorem kolmogorovOp_congr {g : Phase d → ℝ} {z : Phase d} (h : f =ᶠ[𝓝 z] g) :
    kolmogorovOp A f z = kolmogorovOp A g z := by
  have h1 : flowDeriv f z = flowDeriv g z :=
    Filter.EventuallyEq.deriv_eq (((continuous_freeFlow z).tendsto' 0 z (freeFlow_zero z)) h)
  rw [kolmogorovOp, kolmogorovOp, h1,
    vFDeriv_congr (h.eventuallyEq_nhds.mono fun _ h ↦ vFDeriv_congr h)]

/-- Small left translations of a compact set stay in an open set and change a continuous function
little. -/
private theorem setOf_abs_sub_lt_mem_nhds (hf : ContinuousOn f U) (hU : IsOpen U)
    {K : Set (Phase d)} (hK : IsCompact K) (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η) :
    {ζ | ∀ z ∈ K, kmul ζ z ∈ U ∧ |f (kmul ζ z) - f z| < η} ∈ 𝓝 0 := by
  refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
  have hN := hU.mem_nhds (hKU hz)
  have hm : Tendsto (fun q : Phase d × Phase d ↦ kmul q.1 q.2) (𝓝 (0, z)) (𝓝 z) :=
    contDiff_kmul.continuous.tendsto' _ _ (by simp [kmul])
  have hc := (hf.continuousAt hN).tendsto
  refine (hm.eventually hN).and (((hc.comp hm).sub (hc.comp
    (continuous_snd.tendsto (0, z)))).abs.eventually_lt_const ?_)
  simpa using hη

/-- **Approximation by smooth functions from earlier times.** Let `K ⊆ U ∩ O` be compact and let
`|L f| ≤ ε` at the points of `U ∩ O` with the times `t ≤ T`, where the times in `K` are at most `T`.
Then there are smooth functions `w` arbitrarily close to `f` on `K` with `|L w| ≤ ε` on `K`. -/
theorem IsKineticC2On.exists_contDiff_approx (hf : IsKineticC2On f U) (hU : IsOpen U)
    {K O : Set (Phase d)} (hK : IsCompact K) (hO : IsOpen O) (hKU : K ⊆ U) (hKO : K ⊆ O) {T ε η : ℝ}
    (hη : 0 < η) (hT : ∀ z ∈ K, z.1 ≤ T)
    (hε : ∀ y ∈ U, y ∈ O → y.1 ≤ T → |kolmogorovOp A f y| ≤ ε) :
    ∃ w : Phase d → ℝ, ContDiff ℝ ∞ w ∧ ∀ z ∈ K, |w z - f z| ≤ η ∧ |kolmogorovOp A w z| ≤ ε := by
  have hV := setOf_abs_sub_lt_mem_nhds (hf.continuousOn.mono inter_subset_left) (hU.inter hO) hK
    (subset_inter hKU hKO) hη
  -- a translation to earlier times
  obtain ⟨ζ₀, hζ₀, hζ₀'⟩ := mem_closure_iff_nhds.1 ((closure_setOf_fst_lt (d := d) 0).ge
    (le_refl (0 : ℝ))) _ (interior_mem_nhds.2 hV)
  obtain ⟨ρ, hρ, h0, h1⟩ := exists_isTest_integral_eq_one ((isOpen_interior.inter
    (isOpen_Iio.preimage continuous_fst)).mem_nhds ⟨hζ₀, hζ₀'⟩)
  have hρc := hρ.hasCompactSupport
  have hN : ∀ z ∈ K, ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U ∩ O ∧ |f (kmul ζ z) - f z| < η :=
    fun z hz ζ hζ ↦ interior_subset (hρ.tsupport_subset hζ).1 z hz
  have hρK : ∀ z ∈ K, ∀ ζ ∈ tsupport ρ, kmul ζ z ∈ U := fun z hz ζ hζ ↦ (hN z hz ζ hζ).1.1
  obtain ⟨M, hM, hKM, hMU⟩ := exists_compact_between ((hρc.isCompact.prod hK).image
    contDiff_kmul.continuous) hU (image_subset_iff.2 fun q hq ↦ hρK _ hq.2 _ hq.1)
  refine ⟨mollify ρ (M.indicator f), contDiff_mollify hρ.contDiff hρc
    ((hf.continuousOn.mono hMU).integrableOn_compact hM
      |>.integrable_indicator hM.measurableSet).locallyIntegrable, fun z hz ↦ ?_⟩
  have e : mollify ρ (M.indicator f) =ᶠ[𝓝 z] leftMean ρ f := by
    filter_upwards [(isOpen_forall_kmul_mem hρc isOpen_interior).mem_nhds
      fun ζ hζ ↦ hKM ⟨(ζ, z), ⟨hζ, hz⟩, rfl⟩] with y hy
    rw [mollify_eq_integral, ← leftMean, leftMean_eq, leftMean_eq]
    exact setIntegral_congr_fun (isClosed_tsupport ρ).measurableSet fun ζ hζ ↦ by
      simp only [indicator_of_mem (interior_subset (hy ζ hζ))]
  refine ⟨?_, ?_⟩
  · rw [e.eq_of_nhds]
    exact abs_leftMean_sub_le hρ.contDiff.continuous hρc h0 h1 hf.continuousOn (hρK z hz)
      fun ζ hζ ↦ (hN z hz ζ hζ).2.le
  · rw [kolmogorovOp_congr e, kolmogorovOp_leftMean hρ.contDiff.continuous hρc hU hf (hρK z hz)]
    simpa using abs_leftMean_sub_le hρ.contDiff.continuous hρc h0 h1 hf.continuousOn_kolmogorovOp
      (hρK z hz) (c := 0) fun ζ hζ ↦ (sub_zero (kolmogorovOp A f _)).symm ▸ hε _
        (hρK z hz ζ hζ) (hN z hz ζ hζ).1.2
      ((add_le_of_nonpos_left (hρ.tsupport_subset hζ).2.le).trans (hT z hz))

end EllipticRegularity.Kinetic
