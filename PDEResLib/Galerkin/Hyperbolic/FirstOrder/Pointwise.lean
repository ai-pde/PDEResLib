import PDEResLib.Galerkin.Hyperbolic.FirstOrder.Existence
import PDEResLib.Galerkin.Hyperbolic.SecondOrder.Pointwise

/-!
# First-order hyperbolic problems: the pointwise-in-time formulation

For `u' + B(t)u = f`, `u(0) = u₀`, with `B(t)u = b(t; u, ·) ∈ V'` and `ιᵀ = G.j : H → V'`
(`h ↦ ⟪h, ι·⟫`, `PDEResLib.GelfandTriple.j`), the formulation:

* `u ∈ L²(0,T; H)`;
* `u' = ιᵀf − B(t)u ∈ L²(0,T; V')` (weak time derivative of `ιᵀu`, `PDEResLib.HasWeakLineDeriv` on
  `(0, T)`);
* the **primitive identity** in `V'`: `ιᵀu(t) = ιᵀu₀ + ∫₀ᵗ (ιᵀf − B(τ)u(τ)) dτ` for a.e.
  `t ∈ (0,T]`. Evaluated at `v ∈ V` it reads
  `⟪u(t), ιv⟫ = ⟪u₀, ιv⟫ + ∫₀ᵗ (⟪f, ιv⟫ − b(τ; u, v))` for **all** `v` off **one** null set of
  times; it contains the initial condition.

* `IsPointwiseSolutionHyperbolic` — this solution concept;
* `isPointwiseSolutionHyperbolic_of_weak` — weak solutions in `L²(0,T; H)` are pointwise solutions;
* `exists_pointwiseSolution_hyperbolic` — existence, with the energy bound
  `‖u(t)‖²_H ≤ e^{(2|γ|+1)T} (‖u₀‖² + ∫₀ᵀ ‖f‖²)` a.e.

Uses the scalar lemma `PDEResLib.integral_deriv_mul_of_weakDeriv` of `WeakDerivative.lean` and the
`V'`-valued primitive representation
`HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution of `u' + B(t)u = f`, `u(0) = u₀` in the pointwise-in-time sense: `u ∈ L²(0,T; H)`,
`u' = ιᵀf − B(t)u ∈ L²(0,T; V')`, and `ιᵀu(t) = ιᵀu₀ + ∫₀ᵗ (ιᵀf − B(τ)u(τ))` for a.e. `t`. -/
def IsPointwiseSolutionHyperbolic (G : GelfandTriple V H) (b : ℝ → H →L[ℝ] V →L[ℝ] ℝ)
    (f : ℝ → H) (u₀ : H) (T : ℝ) (u : ℝ → H) : Prop :=
  MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
  MemLp (fun t => G.j (f t) - b t (u t)) 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
  PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.j (u t)) 1
    (fun t => G.j (f t) - b t (u t)) ∧
  ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
    G.j (u t) = G.j u₀ + ∫ τ in (0 : ℝ)..t, (G.j (f τ) - b τ (u τ))

variable {G : GelfandTriple V H} {b : ℝ → H →L[ℝ] V →L[ℝ] ℝ} {M γ T : ℝ} {f : ℝ → H} {u₀ : H}

/-- Weak solutions in `L²(0,T; H)` are pointwise solutions. -/
theorem isPointwiseSolutionHyperbolic_of_weak (B : Basis G) (hb : HyperbolicForm G b M γ)
    (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T))) (h : IsWeakSolutionHyperbolic G b f u₀ T u) :
    IsPointwiseSolutionHyperbolic G b f u₀ T u := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  set r := (InnerProductSpace.toDual ℝ V).symm
  -- `B(t)u = b(t; u, ·) ∈ L²(0,T; V')`: Pettis in `V` along `span (wₖ)ₖ<n`
  have hBm : AEStronglyMeasurable (fun t => b t (u t)) μ := by
    let K : ℕ → Submodule ℝ V := fun n => Submodule.span ℝ (Set.range fun i : Fin n => B.w i)
    haveI : ∀ n, FiniteDimensional ℝ (K n) := fun n =>
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hmono : Monotone K := fun n n' hnn' => Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE hnn' i, rfl⟩)
    have hdense : ⊤ ≤ (⨆ n, K n).topologicalClosure := by
      rw [← B.dense]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
    have hg := UniquenessAux.aestronglyMeasurable_of_inner (μ := μ) K hmono hdense
      (g := fun t => r (b t (u t))) fun v => by
        simpa [r, InnerProductSpace.toDual_symm_apply] using hb.aestronglyMeasurable_apply B hu.aestronglyMeasurable v
    simpa [r] using (InnerProductSpace.toDual ℝ V).continuous.comp_aestronglyMeasurable hg
  have hBu : MemLp (fun t => b t (u t)) 2 μ :=
    hu.of_le_mul (c := |M|) hBm (ae_of_all _ fun t => (b t (u t)).opNorm_le_bound (by positivity)
      fun x => by rw [Real.norm_eq_abs]; exact hb.abs_apply_le t _ _)
  -- `z = ιᵀf − B(t)u ∈ L²(0,T; V')`
  set z : ℝ → StrongDual ℝ V := fun t => G.j (f t) - b t (u t) with hz_def
  have hz : MemLp z 2 μ := (G.j.comp_memLp' hf).sub hBu
  have hzv : ∀ v, IntegrableOn (fun t => z t v) (Ioc 0 T) := fun v =>
    (hz.integrable one_le_two).apply_continuousLinearMap v
  have hgv : ∀ v, IntegrableOn (fun t => ⟪u t, G.ι v⟫) (Ioc 0 T) := fun v =>
    (hu.integrable one_le_two).inner_const _
  have hII : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioc 0 T) → ∀ {φ : ℝ → ℝ}, Continuous φ →
      IntervalIntegrable (fun t => φ t * g t) volume 0 T := fun hg _ hφ =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hg).continuousOn_mul hφ.continuousOn
  have hsplit : ∀ v φ, Continuous φ → ∫ t in (0 : ℝ)..T, φ t * z t v =
      (∫ t in (0 : ℝ)..T, φ t * ⟪f t, G.ι v⟫) - ∫ t in (0 : ℝ)..T, φ t * b t (u t) v := by
    intro v φ hφ
    rw [← intervalIntegral.integral_sub (hII ((hf.integrable one_le_two).inner_const _) hφ)
      (hII (hb.integrable_apply B hu v) hφ)]
    congr 1; funext t; simp [z]; ring
  -- the scalar weak derivatives `⟪u, ιv⟫' = ⟨z, v⟩`
  have hd' : ∀ v ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, deriv ψ t * ⟪u t, G.ι v⟫ = -∫ t in (0 : ℝ)..T, ψ t * z t v := by
    intro v ψ hψ hc hs
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hs h).1
    have hW := h v ψ ⟨hψ.of_le (by exact_mod_cast le_top), fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (hs h).2 (not_lt.2 ht)⟩
    rw [hψ0, zero_mul, add_zero] at hW
    rw [hsplit v ψ hψ.continuous]
    linarith
  have hd : ∀ v, PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t => ⟪u t, G.ι v⟫) 1 (fun t => z t v) := fun v =>
    PDEResLib.hasWeakLineDeriv_Ioo_of_integrableOn (hgv v) (hzv v) (hd' v)
  have hu' : MemLp (fun t => G.j (u t)) 2 μ := G.j.comp_memLp' hu
  have hdual : PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.j (u t)) 1 z :=
    PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.2
      ⟨(IntegrableOn.mono_set (hu'.integrable one_le_two) Ioo_subset_Ioc_self).locallyIntegrableOn,
        (IntegrableOn.mono_set (hz.integrable one_le_two) Ioo_subset_Ioc_self).locallyIntegrableOn,
        hd⟩
  -- the primitive identity in `V'`
  obtain ⟨ℓ, hℓP⟩ := hdual.exists_ae_eq_add_intervalIntegral_of_integrableOn hT
    (IntegrableOn.mono_set (hz.integrable one_le_two) Ioo_subset_Ioc_self)
  have hP : ∀ᵐ t ∂μ, G.j (u t) = ℓ + ∫ τ in (0 : ℝ)..t, z τ := by
    have h' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), G.j (u t) = ℓ + ∫ τ in (0 : ℝ)..t, z τ :=
      hℓP
    rwa [restrict_Ioo_eq_restrict_Ioc] at h'
  -- the constant: `ℓ = ιᵀu₀`, testing with a cut-off `ψ`, `ψ(0) = 1`, `ψ = 0` on `[T, ∞)`
  have hℓ : ℓ = G.j u₀ := by
    ext v
    have hae : ∀ᵐ t ∂μ, ℓ v + ∫ τ in (0 : ℝ)..t, z τ v = ⟪u t, G.ι v⟫ := by
      filter_upwards [hP, ae_restrict_mem measurableSet_Ioc] with t ht htI
      have hzI : IntervalIntegrable z volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2
          (IntegrableOn.mono_set (hz.integrable one_le_two) (Ioc_subset_Ioc_right htI.2))
      have he : (∫ τ in (0 : ℝ)..t, z τ) v = ∫ τ in (0 : ℝ)..t, z τ v :=
        ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hzI).symm
      rw [← G.j_apply, ht, add_apply, he]
    have hgc : ContinuousOn (fun t => ℓ v + ∫ τ in (0 : ℝ)..t, z τ v) (Icc 0 T) := by
      have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
        (b := T) (f := fun τ => z τ v) (by
          rw [uIcc_of_le hT.le]; exact (hzv v).congr_set_ae Ioc_ae_eq_Icc.symm)
      rw [uIcc_of_le hT.le] at hp
      exact continuousOn_const.add hp
    let ψ : ContDiffBump (0 : ℝ) := ⟨T / 3, T / 2, by positivity, by linarith⟩
    have hψT : ∀ t, T ≤ t → ψ t = 0 := fun t ht => ψ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact (by linarith : T / 2 ≤ t).trans (le_abs_self t))
    have hψ0 : ψ 0 = 1 := ψ.one_of_mem_closedBall (by simp [ψ.rIn_pos.le])
    have hψ1 : ContDiff ℝ 1 ψ := ψ.contDiff
    have e := PDEResLib.integral_deriv_mul_of_weakDeriv hT (hzv v) (hd v) hgc hae hψ1 (hψT T le_rfl)
    have hW := h v ψ ⟨hψ1, hψT⟩
    rw [e, hsplit v ψ hψ1.continuous, hψ0] at hW
    simp only [intervalIntegral.integral_same, add_zero, one_mul] at hW
    rw [G.j_apply]
    linarith
  refine ⟨hu, hz, hdual, ?_⟩
  filter_upwards [hP] with t ht
  rw [ht, hℓ]

/-- **Existence for first-order hyperbolic problems (pointwise-in-time formulation)**, with the
`L^∞(0,T; H)` energy bound. -/
theorem exists_pointwiseSolution_hyperbolic (G : GelfandTriple V H) (B : Basis G)
    (hb : HyperbolicForm G b M γ) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (u₀ : H) :
    ∃ u : ℝ → H, IsPointwiseSolutionHyperbolic G b f u₀ T u ∧
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
        ‖u t‖ ^ 2 ≤ Real.exp ((2 * |γ| + 1) * T) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) := by
  obtain ⟨u, hu, hbd, hw⟩ := exists_weakSolution_hyperbolic G B hb hT hf u₀
  exact ⟨u, isPointwiseSolutionHyperbolic_of_weak B hb hT hf hu hw, hbd⟩

end AbstractGalerkin
