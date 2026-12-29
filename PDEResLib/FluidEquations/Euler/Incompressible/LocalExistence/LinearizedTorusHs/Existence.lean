import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Solenoidal
import PDEResLib.Galerkin.Hyperbolic.FirstOrder.Pointwise
import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.LinearizedTorusHs.Transport

/-!
# Linearized incompressible Euler on `𝕋ᵈ` in `Hˢ`: existence

Copied from `Galerkin/Tests/Problem104/Existence.lean`; declarations renamed.

For `d ≥ 2`, `s > d/2 + 1`, a real divergence-free drift `v : ℝ → Hˢ_σ` (strongly measurable,
`‖v(t)‖_{Hˢ} ≤ K`), a forcing `f ∈ L²(0,T; Hˢ_σ)` and data `u₀ ∈ Hˢ_σ`, consider

  `∂ₜu + ℙ((v·∇)u) = f`,  `div u = 0`,  `u(0) = u₀`

(equivalently `∂ₜu + (v·∇)u + ∇p = f`; `ℙ` is the Leray projector).

**Theorem** (`linEuler_existence`). There is `u ∈ L²(0,T; Hˢ_σ)` with
`u(t) = u₀ − ∫₀ᵗ (ℙ((v·∇)u) − f)` in `H^{s−1}` for a.e. `t ∈ (0,T]` (`IsLinEulerSolution`), and
`‖u(t)‖²_{Hˢ} ≤ e^{(2CK+1)T} (‖u₀‖² + ∫₀ᵀ ‖f‖²)` a.e., `C = transportEnergyConst d hs`.

Proof:
* the Gelfand triple `H^{s+1}_σ ⊂ Hˢ_σ` (`solenoidalTriple`) and an abstract Galerkin basis
  (`exists_solenoidalBasis`: separable and infinite-dimensional for `d ≥ 2`);
* the form `b(t; h, w) = Re ⟨(v(t)·∇)h, w⟩_{Hˢ}` (`linEulerForm`) is a `HyperbolicForm`
  (`hyperbolicForm_linEuler`): `|b| ≤ C K ‖h‖_{Hˢ} ‖w‖_{H^{s+1}}` (product estimate in `H^{s−1}`)
  and
  `b(t; w, w) ≥ −C K ‖w‖²_{Hˢ}` (Kato–Ponce commutator + cancellation,
  `re_inner_transport_ge`);
* the abstract theorem `exists_pointwiseSolution_hyperbolic` gives a solution with the primitive
  identity in `V'` and the `L^∞(0,T; Hˢ)` energy bound;
* pointwise ⇒ strong (`isLinEulerSolution_of_pointwise`): evaluating the primitive identity at every
  `w ∈ H^{s+1}_σ` (one null set of times for all `w`), `Re⟨ℙF, w⟩ = Re⟨F, w⟩` for divergence-free
  `w`, and `eq_zero_of_re_pair`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal)

section LinEulerForm

variable {d : Type*} [Fintype d] {s : ℝ}

variable (d) in
/-- The Gelfand triple `H^{s+1}_σ ⊂ Hˢ_σ`. -/
noncomputable def solenoidalTriple (s : ℝ) : GelfandTriple (Solenoidal d (s + 1)) (Solenoidal d s)
    :=
  ⟨TorusSobolev.Solenoidal.inclusion (by linarith), TorusSobolev.Solenoidal.inclusion_injective _,
      TorusSobolev.Solenoidal.denseRange_inclusion _⟩

/-- If `2 ≤ Fintype.card d`, then `Basis (solenoidalTriple d s)` is nonempty. -/
theorem exists_solenoidalBasis (hd : 2 ≤ Fintype.card d) : Nonempty (Basis (solenoidalTriple d s))
    :=
  exists_basis _ (TorusSobolev.Solenoidal.not_finiteDimensional hd)

/-- The drift `h ↦ (v·∇)h : Hˢ_σ → H^{s−1}`. -/
noncomputable def drift (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v : Solenoidal d s) :
    Solenoidal d s →L[ℝ] VectorField d (s - 1) :=
  (((transport (r := s - 1) (by linarith) (by linarith) (v : VectorField d s)).restrictScalars
      ℝ).comp
    ((VectorField.inclusion (t := s - 1 + 1) (s := s) (by linarith)).restrictScalars ℝ)).comp
    (solenoidal d s).subtypeL

/-- The form `b(t; h, w) = Re ⟨(v(t)·∇)h, w⟩_{Hˢ}` on `Hˢ_σ × H^{s+1}_σ`. -/
noncomputable def linEulerForm (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v : ℝ → Solenoidal d s)
    (t : ℝ) : Solenoidal d s →L[ℝ] Solenoidal d (s + 1) →L[ℝ] ℝ :=
  (rpair (d := d) (s := s)).bilinearComp (drift hs (v t)) (solenoidal d (s + 1)).subtypeL

/-- The drift is the transport operator on the underlying vector fields, with one derivative lost.
-/
theorem drift_apply (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v h : Solenoidal d s) :
    drift hs v h = transport (r := s - 1) (by linarith) (by linarith) (v : VectorField d s)
      (VectorField.inclusion (t := s - 1 + 1) (by linarith) (h : VectorField d s)) := rfl

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then the norm of `drift hs v h` is bounded above by
`transportConst d (s - 1) * ‖v‖ * ‖h‖`. -/
theorem norm_drift_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v h : Solenoidal d s) :
    ‖drift hs v h‖ ≤ transportConst d (s - 1) * ‖v‖ * ‖h‖ := by
  rw [drift_apply]
  refine (norm_transport_le _ _ _ _).trans ?_
  have := transportConst_nonneg (d := d) (s - 1)
  gcongr
  · exact le_rfl
  · exact norm_inclusion_le _ _

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `linEulerForm hs v t h w` equals `(pair (drift hs
(v t) h) (w : VectorField d (s + 1))).re`. -/
theorem linEulerForm_apply (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v : ℝ → Solenoidal d s) (t : ℝ)
    (h : Solenoidal d s) (w : Solenoidal d (s + 1)) :
    linEulerForm hs v t h w = (pair (drift hs (v t) h) (w : VectorField d (s + 1))).re := by
  rw [linEulerForm, ContinuousLinearMap.bilinearComp_apply]
  exact rpair_apply _ _

/-- The transport form is a `HyperbolicForm` on `H^{s+1}_σ ⊂ Hˢ_σ`. -/
theorem hyperbolicForm_linEuler (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {v : ℝ → Solenoidal d s}
    (hv : StronglyMeasurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) :
    HyperbolicForm (solenoidalTriple d s) (linEulerForm hs v) (transportConst d (s - 1) * K)
      (transportEnergyConst d hs * K) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hC0 := transportEnergyConst_nonneg (d := d) hs
  have hC := fun (v : VectorField d s) (hv : IsReal v) (hdiv : IsDivFree v)
      (w : VectorField d (s + 1)) ↦
    re_inner_transport_ge hs hv hdiv w
  generalize transportEnergyConst d hs = C at hC0 hC ⊢
  refine ⟨fun h w ↦ ?_, fun t h w ↦ ?_, fun t w ↦ ?_⟩
  · -- measurability
    have hc : Continuous fun x : Solenoidal d s ↦ rpair (drift hs x h) (w : VectorField d (s + 1))
        := by
      simp only [drift_apply]
      fun_prop
    have he : (fun t ↦ linEulerForm hs v t h w)
        = (fun x : Solenoidal d s ↦ rpair (drift hs x h) (w : VectorField d (s + 1))) ∘ v := by
      funext t
      simp only [Function.comp_apply, linEulerForm_apply, rpair_apply]
    rw [he]
    exact (hc.comp_stronglyMeasurable hv).measurable
  · -- bound
    rw [linEulerForm_apply]
    calc |(pair (drift hs (v t) h) (w : VectorField d (s + 1))).re|
        ≤ ‖pair (drift hs (v t) h) (w : VectorField d (s + 1))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖drift hs (v t) h‖ * ‖(w : VectorField d (s + 1))‖ := norm_pair_le _ _
      _ ≤ (transportConst d (s - 1) * ‖v t‖ * ‖h‖) * ‖w‖ := by
          exact mul_le_mul_of_nonneg_right (norm_drift_le hs _ _) (norm_nonneg _)
      _ ≤ transportConst d (s - 1) * K * ‖h‖ * ‖w‖ := by
          have := transportConst_nonneg (d := d) (s - 1)
          gcongr
          exact hK t
  · -- lower bound
    have hvt := mem_solenoidal.mp (v t).property
    have key : drift hs (v t) ((solenoidalTriple d s).ι w)
        = VectorField.inclusion (t := s - 1) (by linarith)
            (transport (r := s) (by linarith) le_rfl (v t : VectorField d s)
                (w : VectorField d (s + 1))) := by
      rw [incl_transport (by linarith) (by linarith)]
      change transport _ _ _ (VectorField.inclusion _ (VectorField.inclusion _ _)) = _
      rw [VectorField.inclusion_inclusion]
      rfl
    rw [linEulerForm_apply, key, pair_inclusion_left]
    have h1 := hC _ hvt.1 hvt.2 (w : VectorField d (s + 1))
    have h2 : ‖(solenoidalTriple d s).ι w‖ = ‖(VectorField.inclusion (t := s)
        (by linarith) (w : VectorField d (s + 1)))‖ := rfl
    rw [h2]
    refine le_trans ?_ h1
    have := hK t
    have : 0 ≤ ‖(VectorField.inclusion (t := s) (by linarith) (w : VectorField d (s + 1)))‖ ^ 2 :=
        by positivity
    have : C * ‖(v t : VectorField d s)‖ ≤ C * K := mul_le_mul_of_nonneg_left (hK t) hC0
    nlinarith

end LinEulerForm

section LinEulerTheorem

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- The right-hand side `ℙ((v·∇)u) − f` in `H^{s−1}`. -/
noncomputable def linEulerRhs (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v f u : ℝ → Solenoidal d s)
    (t : ℝ) : VectorField d (s - 1) :=
  leray (drift hs (v t) (u t)) - VectorField.inclusion (t := s - 1) (by linarith)
      (f t : VectorField d s)

/-- `u ∈ L²(0,T; Hˢ_σ)` solves `∂ₜu + ℙ((v·∇)u) = f`, `u(0) = u₀` in the strong sense:
`u(t) = u₀ − ∫₀ᵗ (ℙ((v·∇)u) − f)` in `H^{s−1}` for a.e. `t ∈ (0,T]`. -/
def IsLinEulerSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v f : ℝ → Solenoidal d s)
    (u₀ : Solenoidal d s) (T : ℝ) (u : ℝ → Solenoidal d s) : Prop :=
  MemLp u 2 (volume.restrict (Ioc 0 T)) ∧ IntegrableOn (linEulerRhs hs v f u) (Ioc 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (u t : VectorField d s)
        = VectorField.inclusion (t := s - 1)
            (by linarith) (u₀ : VectorField d s) - ∫ τ in (0 : ℝ)..t, linEulerRhs hs v f u τ

omit [DecidableEq d] in
/-- `⟪x, ι w⟫_{Hˢ} = Re pair(VectorField.inclusion x, w)`. -/
theorem inner_eq_rpair_linEuler (x : Solenoidal d s) (w : Solenoidal d (s + 1)) :
    ⟪x, (solenoidalTriple d s).ι w⟫ = rpair (VectorField.inclusion (t := s - 1) (by linarith)
        (x : VectorField d s))
      (w : VectorField d (s + 1)) := by
  rw [rpair_apply, pair_inclusion_left, ← real_inner_eq]
  rfl

/-- `Re pair(ℙ F, w) = Re pair(F, w)` for divergence-free `w`. -/
theorem rpair_leray (F : VectorField d (s - 1)) {w : VectorField d (s + 1)} (hw : IsDivFree w) :
    rpair (leray F) w = rpair F w := by
  set L : VectorField d (s - 1) →L[ℝ] ℝ :=
    (rpair.flip w).comp ((leray (d := d) (s := s - 1)).restrictScalars ℝ) - rpair.flip w with hL
  have hLapp : ∀ G, L G = rpair (leray G) w - rpair G w := fun G ↦ rfl
  have h0 : ∀ N, L (proj N F) = 0 := by
    intro N
    obtain ⟨G, hG⟩ := exists_proj_eq_inclusion N F (show s - 1 ≤ s by linarith)
    rw [hLapp, ← hG, leray_incl, rpair_apply, rpair_apply, pair_inclusion_left, pair_inclusion_left,
      inner_leray_left, leray_incl, leray_of_isDivFree hw, sub_self]
  have hlim : Tendsto (fun N ↦ L (proj N F)) atTop (𝓝 (L F)) :=
    (L.continuous.tendsto F).comp (tendsto_proj F)
  have : L F = 0 := tendsto_nhds_unique hlim (by simp only [h0]; exact tendsto_const_nhds)
  rw [hLapp] at this
  linarith

omit [DecidableEq d] in
/-- The interval integral of a function with values in `solenoidal` lies in `solenoidal`. -/
theorem intervalIntegral_mem_sigma {r a b : ℝ} {g : ℝ → VectorField d r}
    (hg : ∀ τ, g τ ∈ solenoidal d r) : ∫ τ in a..b, g τ ∈ solenoidal d r := by
  by_cases hgi : IntervalIntegrable g volume a b
  · set P := (solenoidal d r).starProjection
    have h0 : (ContinuousLinearMap.id ℝ (VectorField d r) - P) (∫ τ in a..b, g τ) = 0 := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hgi]
      have : ∀ τ, (ContinuousLinearMap.id ℝ (VectorField d r) - P) (g τ) = 0 := fun τ ↦ by
        rw [sub_apply, ContinuousLinearMap.id_apply,
          Submodule.starProjection_eq_self_iff.2 (hg τ), sub_self]
      simp only [this, intervalIntegral.integral_zero]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
    exact Submodule.starProjection_eq_self_iff.1 h0.symm
  · rw [intervalIntegral.integral_undef hgi]
    exact zero_mem _

/-- **Pointwise ⇒ strong**: a pointwise solution of the abstract problem (primitive identity in
`V' = (H^{s+1}_σ)'`) is a strong solution in `H^{s−1}`. -/
theorem isLinEulerSolution_of_pointwise (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {T : ℝ}
    {v : ℝ → Solenoidal d s} (hv : AEStronglyMeasurable v (volume.restrict (Set.Ioc 0 T))) {K : ℝ}
    (hK : ∀ t, ‖v t‖ ≤ K)
    {f : ℝ → Solenoidal d s} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) (u₀ : Solenoidal d s)
    {u : ℝ → Solenoidal d s}
    (hu : IsPointwiseSolutionHyperbolic (solenoidalTriple d s) (linEulerForm hs v) f u₀ T u) :
    IsLinEulerSolution hs v f u₀ T u := by
  obtain ⟨hu, hz2, -, hprim⟩ := hu
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hui : Integrable u (volume.restrict (Ioc 0 T)) := hu.integrable one_le_two
  have hfi : Integrable f (volume.restrict (Ioc 0 T)) := hf.integrable one_le_two
  have hzi := hz2.integrable one_le_two
  -- the VectorField.inclusion `Hˢ_σ → H^{s−1}`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Solenoidal d s →L[ℝ] VectorField d (s - 1),
      ∀ x, Φ x = VectorField.inclusion (t := s - 1) (by linarith) (x : VectorField d s) :=
    ⟨((VectorField.inclusion (d := d) (t := s - 1) (s := s) (by linarith)).restrictScalars ℝ).comp
      (solenoidal d s).subtypeL, fun _ ↦ rfl⟩
  have hΦσ : ∀ x, Φ x ∈ solenoidal d (s - 1) := fun x ↦ by
    rw [hΦ]; exact (TorusSobolev.Solenoidal.inclusion (t := s - 1) (by linarith) x).property
  -- (i) integrability of the right-hand side
  have hRm : AEStronglyMeasurable (linEulerRhs hs v f u) (volume.restrict (Ioc 0 T)) := by
    have hc : Continuous fun p : Solenoidal d s × Solenoidal d s × Solenoidal d s ↦
        leray (drift hs p.1 p.2.1) - VectorField.inclusion (t := s - 1) (by linarith)
            (p.2.2 : VectorField d s) := by
      simp only [drift_apply]
      fun_prop
    have he : linEulerRhs hs v f u = (fun p : Solenoidal d s × Solenoidal d s × Solenoidal d s ↦
        leray (drift hs p.1 p.2.1) - VectorField.inclusion (t := s - 1) (by linarith)
            (p.2.2 : VectorField d s)) ∘
          fun t ↦ (v t, u t, f t) := by
      funext t
      simp only [linEulerRhs, Function.comp_apply]
    rw [he]
    exact hc.comp_aestronglyMeasurable
      (hv.prodMk (hu.aestronglyMeasurable.prodMk hf.aestronglyMeasurable))
  have hRi : IntegrableOn (linEulerRhs hs v f u) (Ioc 0 T) := by
    refine Integrable.mono' ((hui.norm.const_mul (transportConst d (s - 1) * K)).add hfi.norm) hRm
      (.of_forall fun t ↦ ?_)
    have := transportConst_nonneg (d := d) (s - 1)
    calc ‖linEulerRhs hs v f u t‖
        ≤ ‖leray (drift hs (v t) (u t))‖ + ‖VectorField.inclusion (t := s - 1) (by linarith)
            (f t : VectorField d s)‖ :=
          norm_sub_le _ _
      _ ≤ transportConst d (s - 1) * ‖v t‖ * ‖u t‖ + ‖f t‖ :=
          add_le_add ((norm_leray_le _).trans (norm_drift_le hs _ _)) (norm_inclusion_le _ _)
      _ ≤ transportConst d (s - 1) * K * ‖u t‖ + ‖f t‖ := by
          gcongr
          exact hK t
  have hRσ : ∀ τ, linEulerRhs hs v f u τ ∈ solenoidal d (s - 1) := by
    intro τ
    have hvτ := mem_solenoidal.mp (v τ).property
    have huτ := mem_solenoidal.mp (u τ).property
    have hfτ := mem_solenoidal.mp (f τ).property
    refine sub_mem (leray_mem_sigma ?_) ⟨hfτ.1.inclusion, hfτ.2.inclusion⟩
    rw [drift_apply]
    exact IsReal.transport _ _ hvτ.1 huτ.1.inclusion
  -- (ii) evaluate the primitive identity at every `w ∈ H^{s+1}_σ`
  refine ⟨hu, hRi, ?_⟩
  filter_upwards [hprim, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have hIoc : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htI.2
  have hRt : IntervalIntegrable (linEulerRhs hs v f u) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hRi.mono_set hIoc)
  have hzt : IntervalIntegrable (fun τ ↦ (solenoidalTriple d s).j (f τ) - linEulerForm hs v τ
      (u τ))
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (IntegrableOn.mono_set hzi hIoc)
  set z := Φ (u t) - Φ u₀ + ∫ τ in (0 : ℝ)..t, linEulerRhs hs v f u τ with hz_def
  have hzσ : z ∈ solenoidal d (s - 1) :=
    add_mem (sub_mem (hΦσ _) (hΦσ _)) (intervalIntegral_mem_sigma hRσ)
  have hz : z = 0 := eq_zero_of_re_pair hzσ fun w hw ↦ by
    set L : VectorField d (s - 1) →L[ℝ] ℝ := rpair.flip w with hL
    have hLapp : ∀ F, L F = rpair F w := fun F ↦ rfl
    have hgL : ∀ x : Solenoidal d s, (solenoidalTriple d s).j x ⟨w,
        hw⟩ = L (Φ x) := fun x ↦ by
      rw [GelfandTriple.j_apply, hLapp, hΦ, inner_eq_rpair_linEuler]
    have hw' : IsDivFree w := (mem_solenoidal.mp hw).2
    have hpt : ∀ τ, ((solenoidalTriple d s).j (f τ) - linEulerForm hs v τ (u τ)) ⟨w, hw⟩
        = -L (linEulerRhs hs v f u τ) := fun τ ↦ by
      rw [sub_apply, hgL, linEulerForm_apply, ← rpair_apply, hLapp, hLapp, linEulerRhs, map_sub,
        sub_apply, rpair_leray _ hw', hΦ]
      ring
    have h1 := congrArg (fun φ : StrongDual ℝ (Solenoidal d (s + 1)) ↦ φ ⟨w, hw⟩) ht
    simp only [add_apply] at h1
    have hev := (ContinuousLinearMap.apply ℝ ℝ (⟨w,
        hw⟩ : Solenoidal d (s + 1))).intervalIntegral_comp_comm hzt
    simp only [ContinuousLinearMap.apply_apply] at hev
    rw [← hev] at h1
    simp only [hpt, hgL, intervalIntegral.integral_neg] at h1
    rw [L.intervalIntegral_comp_comm hRt] at h1
    rw [← rpair_apply, ← hLapp, hz_def, map_add, map_sub, h1]
    ring
  have : Φ (u t) = Φ u₀ - ∫ τ in (0 : ℝ)..t, linEulerRhs hs v f u τ := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hz, hz_def]
    abel
  rwa [hΦ, hΦ] at this

/-- **Linearized incompressible Euler, existence.** -/
theorem linEuler_existence (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {T : ℝ} (hT : 0 < T) {v : ℝ → Solenoidal d s} (hv : StronglyMeasurable v) {K : ℝ}
    (hK : ∀ t, ‖v t‖ ≤ K) {f : ℝ → Solenoidal d s} (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₀ : Solenoidal d s) :
    ∃ u, IsLinEulerSolution hs v f u₀ T u ∧ ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖u t‖ ^ 2 ≤ Real.exp ((2 * (transportEnergyConst d hs * K) + 1) * T)
        * (‖u₀‖ ^ 2 + ∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2) := by
  obtain ⟨B⟩ := exists_solenoidalBasis (s := s) hd
  have hb := hyperbolicForm_linEuler hs hv hK
  obtain ⟨u, hu, hbd⟩ := exists_pointwiseSolution_hyperbolic (solenoidalTriple d s) B hb hT hf u₀
  have hγ : |transportEnergyConst d hs * K| = transportEnergyConst d hs * K :=
    abs_of_nonneg (mul_nonneg (transportEnergyConst_nonneg hs) ((norm_nonneg _).trans (hK 0)))
  rw [hγ] at hbd
  exact ⟨u, isLinEulerSolution_of_pointwise hs hv.aestronglyMeasurable hK hf u₀ hu, hbd⟩

end LinEulerTheorem

end FluidEquations.IncompressibleTorus
