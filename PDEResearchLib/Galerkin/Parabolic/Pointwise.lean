import PDEResearchLib.Galerkin.Parabolic.Existence
import PDEResearchLib.Galerkin.Parabolic.Uniqueness

/-!
# Abstract Galerkin theory: parabolic problems in the pointwise-in-time formulation

The formulation of Evans §7.1.2: `u ∈ L²(0,T; V)`, `u' ∈ L²(0,T; V')` (weak time derivative of
`jι ∘ u`, `PDEResLib.HasWeakLineDeriv` on `(0, T)`),
`⟨u'(t), v⟩ + a(t; u(t), v) = ⟨f(t), v⟩` for every `v ∈ V` and a.e. `t`, and `uc(0) = u₀` for the
continuous `H`-valued representative `uc` of `u` (Lions–Magenes).

* `IsPointwiseSolution` — this solution concept;
* `isWeakSolution_of_pointwise`, `isPointwiseSolution_of_weak` — it is equivalent to
  the integrated formulation `IsWeakSolution` (for `u ∈ L²(0,T; V)`);
* `exists_unique_pointwiseSolution` — existence and uniqueness (from `exists_weakSolution`, the
  Lions–Magenes theorem `GelfandTriple.MemW.exists_continuousOn_norm_sq_eq`,
  `IsWeakSolution.initial` and `weakSolution_unique`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution of `u' + A(t)u = f`, `u(0) = u₀` in the pointwise-in-time sense of Evans §7.1.2. -/
def IsPointwiseSolution (G : GelfandTriple V H) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (f : ℝ → StrongDual ℝ V) (u₀ : H) (T : ℝ) (u : ℝ → V) : Prop :=
  MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
  (∃ u' : ℝ → StrongDual ℝ V, MemLp u' 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
    PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.jι (u t)) 1 u' ∧
    ∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), u' t v + a t (u t) v = f t v) ∧
  ∃ uc : ℝ → H, ContinuousOn uc (Icc 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = G.ι (u t)) ∧ uc 0 = u₀

variable {G : GelfandTriple V H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M θ γ : ℝ} {T : ℝ}
  {f : ℝ → StrongDual ℝ V} {u₀ : H}

/-- A pointwise parabolic solution satisfies the time-tested weak formulation. -/
theorem isWeakSolution_of_pointwise (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u : ℝ → V}
    (h : IsPointwiseSolution G a f u₀ T u) : IsWeakSolution G a f u₀ T u := by
  obtain ⟨hu, ⟨u', hu'L, hd, heq⟩, uc, hc, hae, h0⟩ := h
  intro v φ ⟨hφ, hφT⟩
  have hfI := (hf.integrable one_le_two).apply_continuousLinearMap v
  have haI := integrable_form_apply_const G hu ha v
  have hφc : ContinuousOn φ (uIcc 0 T) := hφ.continuous.continuousOn
  have hu'v := (hu'L.integrable one_le_two).apply_continuousLinearMap v
  have hdv : PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t => ⟪G.ι (u t), G.ι v⟫) 1 (fun t => u' t v) :=
    (PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.1 hd).2.2 v
  have key := PDEResLib.integral_deriv_mul_of_weakDeriv hT hu'v hdv
    (gc := fun t => ⟪uc t, G.ι v⟫) (hc.inner continuousOn_const)
    (by filter_upwards [hae] with t ht; simp [ht]) hφ (hφT T le_rfl)
  have h2 : ∫ t in (0 : ℝ)..T, φ t * u' t v
      = (∫ t in (0 : ℝ)..T, φ t * f t v) - ∫ t in (0 : ℝ)..T, φ t * a t (u t) v := by
    rw [← intervalIntegral.integral_sub
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hfI).continuousOn_mul hφc)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 haI).continuousOn_mul hφc)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 (heq v)] with t ht htI
    rw [uIoc_of_le hT.le] at htI
    rw [← ht htI]
    ring
  simp only [key, h0, h2]
  ring

/-- A square-integrable weak solution of the parabolic problem satisfies the pointwise
formulation. -/
theorem isPointwiseSolution_of_weak (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T))) (h : IsWeakSolution G a f u₀ T u) :
    IsPointwiseSolution G a f u₀ T u := by
  classical
  set w : ℝ → StrongDual ℝ V := fun t => f t - a t (u t) with hw
  have hd := h.hasWeakLineDeriv_inner G hu ha hf
  have hwv : ∀ v, Integrable (fun t => w t v) (volume.restrict (Ioc (0 : ℝ) T)) := fun v =>
    ((hf.integrable one_le_two).apply_continuousLinearMap v).sub
      (integrable_form_apply_const G hu ha v)
  -- `w` need not be strongly measurable (`V` may be non-separable): we restrict it to a separable
  -- closed subspace `V₁ ∋ ι†ι u(t)`, which does not change it weakly a.e.
  obtain ⟨S, hS, hSu⟩ := hu.aestronglyMeasurable.isSeparable_ae_range
  set A : V →L[ℝ] V := (ContinuousLinearMap.adjoint G.ι).comp G.ι
  set V₁ : Submodule ℝ V := (Submodule.span ℝ (A '' S)).topologicalClosure
  haveI : TopologicalSpace.SeparableSpace V₁ := by
    have : TopologicalSpace.IsSeparable (V₁ : Set V) := by
      rw [Submodule.topologicalClosure_coe]; exact (hS.image A.continuous).span.closure
    exact this.separableSpace
  set P := V₁.starProjection
  have hperp : ∀ v, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), w t (v - P v) = 0 := by
    intro v
    have h0 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), ⟪G.ι (u t), G.ι (v - P v)⟫ = 0 := by
      filter_upwards [hSu] with t ht
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact Submodule.inner_right_of_mem_orthogonal (K := V₁)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u t, ht, rfl⟩))
        (V₁.sub_starProjection_mem_orthogonal v)
    have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.mono_set (hwv (v - P v)) Ioo_subset_Ioc_self).locallyIntegrableOn
      fun φ hφ hφc hφs => by
        have h1 : ∫ t in (0 : ℝ)..T, deriv φ t * ⟪G.ι (u t), G.ι (v - P v)⟫ =
            -∫ t in (0 : ℝ)..T, φ t * w t (v - P v) :=
          (PDEResLib.hasWeakLineDeriv_Ioo_iff.1 (hd (v - P v))).2.2 φ hφ hφc hφs
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          integral_eq_zero_of_ae (by
            filter_upwards [h0] with t ht; rw [ht, mul_zero, Pi.zero_apply])] at h1
        have h2 : ∫ t, φ t • w t (v - P v) = ∫ t in Ioc 0 T, φ t * w t (v - P v) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
            simp [image_eq_zero_of_notMem_tsupport fun h' =>
              ht (Ioo_subset_Ioc_self (hφs h'))]).symm
        rw [h2]
        linarith
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 hz
  set u' : ℝ → StrongDual ℝ V := fun t => (w t).comp P with hu'
  have hu'v : ∀ v, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), u' t v = w t v := fun v => by
    filter_upwards [hperp v] with t ht
    rw [map_sub] at ht
    simp only [hu', ContinuousLinearMap.comp_apply]
    linarith
  -- Pettis in the separable `V₁`
  have hq : AEStronglyMeasurable
      (fun t => V₁.orthogonalProjectionOnto ((InnerProductSpace.toDual ℝ V).symm (w t)))
      (volume.restrict (Ioc (0 : ℝ) T)) := by
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V₁
    set K : ℕ → Submodule ℝ V₁ := fun n => Submodule.span ℝ (Set.range fun k : Fin n => d k)
    haveI : ∀ n, FiniteDimensional ℝ (K n) := fun n =>
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    refine UniquenessAux.aestronglyMeasurable_of_inner K
      (fun n m hnm => Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Fin.castLE hnm k, rfl⟩))
      ?_ fun y => (hwv y).aestronglyMeasurable.congr (Eventually.of_forall fun t => by
        simp [InnerProductSpace.toDual_symm_apply])
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.1 (hd.mono Submodule.subset_span)]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
  have hu'm : AEStronglyMeasurable u' (volume.restrict (Ioc (0 : ℝ) T)) := by
    refine (Continuous.comp_aestronglyMeasurable
      ((InnerProductSpace.toDual ℝ V).continuous.comp V₁.subtypeL.continuous) hq).congr
      (Eventually.of_forall fun t => ?_)
    ext x
    simp only [hu', P, Function.comp_apply, Submodule.subtypeL_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply]
    rw [← Submodule.starProjection_apply, Submodule.inner_starProjection_left_eq_right,
      InnerProductSpace.toDual_symm_apply]
  have hu'L : MemLp u' 2 (volume.restrict (Ioc (0 : ℝ) T)) := by
    refine (hf.norm.add (hu.norm.const_mul (max M 0))).of_le hu'm (Eventually.of_forall fun t => ?_)
    have hat : ‖a t (u t)‖ ≤ max M 0 * ‖u t‖ := (a t (u t)).opNorm_le_bound (by positivity)
      fun y => (ha.bound t (u t) y).trans (by gcongr; exact le_max_left _ _)
    calc ‖u' t‖ ≤ ‖w t‖ * ‖P‖ := (w t).opNorm_comp_le P
      _ ≤ ‖w t‖ := mul_le_of_le_one_right (norm_nonneg _) V₁.starProjection_norm_le
      _ ≤ ‖f t‖ + max M 0 * ‖u t‖ := (norm_sub_le _ _).trans (by gcongr)
      _ ≤ _ := le_abs_self _
  have hd' : PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.jι (u t)) 1 u' :=
    PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.2
      ⟨(IntegrableOn.mono_set (G.jι.integrable_comp (hu.integrable one_le_two))
        Ioo_subset_Ioc_self).locallyIntegrableOn, (IntegrableOn.mono_set
          (hu'L.integrable one_le_two) Ioo_subset_Ioc_self).locallyIntegrableOn,
        fun v => (hd v).congr_ae (Eventually.of_forall fun t => rfl) (by
          change _ =ᵐ[volume.restrict (Ioo 0 T)] _
          rw [restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [hu'v v] with t ht
          exact ht.symm)⟩
  obtain ⟨uc, hc, hae, -⟩ := (show G.MemW 0 T 2 2 u u' from
    ⟨by rw [restrict_Ioo_eq_restrict_Ioc]; exact hu,
      by rw [restrict_Ioo_eq_restrict_Ioc]; exact hu'L,
      hd'⟩).exists_continuousOn_norm_sq_eq hT
  rw [restrict_Ioo_eq_restrict_Ioc] at hae
  refine ⟨hu, ⟨u', hu'L, hd', fun v => ?_⟩, uc, hc, hae, h.initial G hT hu ha hf hc hae⟩
  filter_upwards [hu'v v] with t ht
  simp [ht, hw]

/-- **Existence and uniqueness for parabolic problems (Evans §7.1.2 formulation).** -/
theorem exists_unique_pointwiseSolution (G : GelfandTriple V H) (B : Basis G)
    (ha : ParabolicForm G a M θ γ) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) :
    (∃ u, IsPointwiseSolution G a f u₀ T u) ∧
      ∀ u₁ u₂, IsPointwiseSolution G a f u₀ T u₁ → IsPointwiseSolution G a f u₀ T u₂ →
        u₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] u₂ := by
  obtain ⟨u, hu, hw⟩ := exists_weakSolution G B ha hT hf u₀
  exact ⟨⟨u, isPointwiseSolution_of_weak hT ha hf hu hw⟩, fun u₁ u₂ h₁ h₂ =>
    weakSolution_unique G B hT ha hf h₁.1 h₂.1 (isWeakSolution_of_pointwise hT ha hf h₁)
      (isWeakSolution_of_pointwise hT ha hf h₂)⟩

end AbstractGalerkin
