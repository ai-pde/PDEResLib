import PDEResLib.Galerkin.Abstract.Hyperbolic.SecondOrder.Existence
import PDEResLib.Galerkin.Abstract.Parabolic.Uniqueness

/-!
# Second-order hyperbolic problems: the pointwise-in-time formulation and `u''` regularity

The formulation of Evans §7.2.2: `u ∈ L²(0,T; V)`, `u' ∈ L²(0,T; H)`, `u'' ∈ L²(0,T; V')` (weak
time derivatives of `ι ∘ u` in `H` and of `j ∘ u'` in `V'`, `PDEResLib.HasWeakLineDeriv` on
`(0, T)`), `⟨u''(t), v⟩ + a(t; u(t), v) = ⟪f(t), ιv⟫` for every `v ∈ V` and a.e. `t`, and the
initial traces `uc(0) = ιu₀` (continuous `H`-representative of `u`) and `wc(0) = u₁` (continuous
`V'`-representative of `u'`, with `H ↪ V'` by `j = GelfandTriple.j`, `h ↦ ⟪h, ι·⟫`).

* `IsPointwiseSolutionSecondOrder` — the solution concept;
* `isPointwise_of_weakSolution` — weak solutions with a weak velocity in `L²(0,T; H)` are
  pointwise solutions: `u'' = ιᵀf − A(t)u ∈ L²(0,T; V')`, and both initial traces hold;
* `exists_pointwiseSolution_secondOrder` — existence in this class (from the abstract
  `exists_weakSolution_secondOrder`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution of `u'' + A(t)u = f`, `u(0) = u₀`, `u'(0) = u₁` in the sense of Evans §7.2.2. -/
def IsPointwiseSolutionSecondOrder (G : GelfandTriple V H) (a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (f : ℝ → H) (u₀ : V) (u₁ : H) (T : ℝ) (u : ℝ → V) : Prop :=
  MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
  ∃ (w : ℝ → H) (z : ℝ → StrongDual ℝ V), MemLp w 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
    MemLp z 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
    PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.ι (u t)) 1 w ∧
    PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.j (w t)) 1 z ∧
    (∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      z t v + (a₀ t (u t) v + a₁ t (u t) v) = ⟪f t, G.ι v⟫) ∧
    (∃ uc : ℝ → H, ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = G.ι (u t)) ∧ uc 0 = G.ι u₀) ∧
    (∃ wc : ℝ → StrongDual ℝ V, ContinuousOn wc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), wc t = G.j (w t)) ∧ wc 0 = G.j u₁)

variable {G : GelfandTriple V H} {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} {T : ℝ}
  {f : ℝ → H} {u₀ : V} {u₁ : H}

/-- Weak solutions with a weak velocity in `L²(0,T; H)` are pointwise solutions (`u''` regularity
and the initial traces). -/
theorem isPointwise_of_weakSolution (B : Basis G) (ha : SecondOrderForm G a₀ a₁ M K θ γ)
    (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u : ℝ → V} {w : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hw : MemLp w 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hv : PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.ι (u t)) 1 w)
    (h : IsWeakSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u) :
    IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  -- `A(t) = a₀ t + a₁ t`: bound and measurability (as in `exists_weakSolution_secondOrder`)
  obtain ⟨Mc, hMc, hA⟩ : ∃ Mc, 0 ≤ Mc ∧ ∀ t u v, |(a₀ t + a₁ t) u v| ≤ Mc * ‖u‖ * ‖v‖ :=
    ⟨|M| + |M| * ‖G.ι‖, by positivity, fun t u v => by
      rw [add_apply, add_apply]
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ |M| * ‖u‖ * ‖v‖ + |M| * ‖u‖ * (‖G.ι‖ * ‖v‖) := add_le_add
            ((ha.bound₀ t u v).trans (by gcongr; exact le_abs_self M))
            ((ha.bound₁ t u v).trans (by gcongr; exacts [le_abs_self M, G.ι.le_opNorm v]))
        _ = _ := by ring⟩
  have ha₀m : ∀ x v, Measurable fun t => a₀ t x v := fun x v =>
    (LipschitzWith.of_dist_le' (K := |K| * ‖x‖ * ‖v‖) fun t s => by
      rw [Real.dist_eq, Real.dist_eq]
      exact (ha.lipschitz₀ s t x v).trans ((by gcongr; exact le_abs_self K :
        K * |t - s| * ‖x‖ * ‖v‖ ≤ |K| * |t - s| * ‖x‖ * ‖v‖).trans_eq
          (by ring))).continuous.measurable
  have hAm : ∀ v, StronglyMeasurable fun t => (a₀ t + a₁ t).flip v := fun v => by
    have hh := B.stronglyMeasurable_of_inner
      (h := fun t => (InnerProductSpace.toDual ℝ V).symm ((a₀ t + a₁ t).flip v)) fun x => by
        convert (ha₀m x v).add (ha.meas₁ x v) using 1
        funext t; simp [InnerProductSpace.toDual_symm_apply, inner_add_left]
    simpa using (InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable hh
  -- `z = ιᵀf − A(t)u ∈ L²(0,T; V')`
  have hum := hu.aestronglyMeasurable
  have hAu : MemLp (fun t => (a₀ t + a₁ t) (u t)) 2 μ := by
    refine hu.of_le_mul (c := Mc) ?_ (ae_of_all _ fun t => ?_)
    · have hh := B.stronglyMeasurable_of_inner
        (h := fun t => (InnerProductSpace.toDual ℝ V).symm ((a₀ t + a₁ t) (hum.mk u t))) fun x => by
          convert (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hAm x).prodMk hum.stronglyMeasurable_mk)).measurable using 1
          funext t; simp [InnerProductSpace.toDual_symm_apply, inner_add_left]
      refine ((InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable
        hh).aestronglyMeasurable.congr ?_
      filter_upwards [hum.ae_eq_mk] with t ht
      simp [ht]
    · exact ((a₀ t + a₁ t) (u t)).opNorm_le_bound (by positivity) fun x => by
        rw [Real.norm_eq_abs]; exact hA t _ _
  set z : ℝ → StrongDual ℝ V := fun t => G.j (f t) - (a₀ t + a₁ t) (u t)
  have hz : MemLp z 2 μ := (G.j.comp_memLp' hf).sub hAu
  have hzv : ∀ v, IntegrableOn (fun t => z t v) (Ioc 0 T) := fun v =>
    (hz.integrable one_le_two).apply_continuousLinearMap v
  have hwv : ∀ v, IntegrableOn (fun t => ⟪w t, G.ι v⟫) (Ioc 0 T) := fun v =>
    (hw.integrable one_le_two).inner_const _
  have hII : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioc 0 T) → ∀ {φ : ℝ → ℝ}, Continuous φ →
      IntervalIntegrable (fun t => φ t * g t) volume 0 T := fun hg _ hφ =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hg).continuousOn_mul hφ.continuousOn
  have hsplit : ∀ v φ, Continuous φ → ∫ t in (0 : ℝ)..T, φ t * ⟪f t, G.ι v⟫ =
      (∫ t in (0 : ℝ)..T, φ t * z t v) +
        ∫ t in (0 : ℝ)..T, φ t * (a₀ t (u t) v + a₁ t (u t) v) := by
    intro v φ hφ
    rw [← intervalIntegral.integral_add (hII (hzv v) hφ)
      (hII (((hAu.integrable one_le_two).apply_continuousLinearMap v).congr
        (ae_of_all _ fun t => by simp) : Integrable (fun t => a₀ t (u t) v + a₁ t (u t) v) μ) hφ)]
    congr 1; funext t; simp [z]; ring
  -- the scalar weak derivatives `(ιu, ιv)' = (w, ιv)` and `(w, ιv)' = ⟨z, v⟩`
  have hd1 : ∀ v, PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t => ⟪G.ι (u t), G.ι v⟫) 1 (fun t => ⟪w t, G.ι v⟫) :=
    (PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.1
      (G.hasWeakLineDeriv_iff_j.1 hv).2.2).2.2
  -- the identity `∫ ψ' ⟪w, ιv⟫ = -∫ ψ ⟨z, v⟩`, which makes `⟨z, v⟩` the weak derivative
  have hd2' : ∀ v ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, deriv ψ t * ⟪w t, G.ι v⟫ = -∫ t in (0 : ℝ)..T, ψ t * z t v := by
    intro v ψ hψ hc hs
    have hψ' : tsupport (deriv ψ) ⊆ Ioo 0 T := tsupport_deriv_subset.trans hs
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hs h).1
    have hψ'0 : deriv ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hψ' h).1
    have hW := h v ψ ⟨contDiff_infty.1 hψ 2, fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (hs h).2 (not_lt.2 ht)⟩
    rw [hψ0, hψ'0, hsplit v ψ hψ.continuous, (PDEResLib.hasWeakLineDeriv_Ioo_iff.1 (hd1 v)).2.2 (deriv ψ)
      (contDiff_infty_iff_deriv.1 hψ).2 hc.deriv hψ'] at hW
    linarith
  have hd2 : ∀ v, PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t => ⟪w t, G.ι v⟫) 1 (fun t => z t v) := fun v =>
    PDEResLib.hasWeakLineDeriv_Ioo_of_integrableOn (hwv v) (hzv v) (hd2' v)
  have hw' : MemLp (fun t => G.j (w t)) 2 μ := G.j.comp_memLp' hw
  have hdual : PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.j (w t)) 1 z :=
    PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.2
      ⟨(IntegrableOn.mono_set (hw'.integrable one_le_two) Ioo_subset_Ioc_self).locallyIntegrableOn,
        (IntegrableOn.mono_set (hz.integrable one_le_two) Ioo_subset_Ioc_self).locallyIntegrableOn,
        hd2⟩
  -- continuous representatives
  obtain ⟨uc, huc, hucae, -⟩ := (show G.MemW 0 T 2 2 u (fun t => G.j (w t)) from
    ⟨by rw [restrict_Ioo_eq_restrict_Ioc]; exact hu,
      by rw [restrict_Ioo_eq_restrict_Ioc]; exact hw',
      hv.continuousLinearMap_comp G.j⟩).exists_continuousOn_norm_sq_eq hT
  rw [restrict_Ioo_eq_restrict_Ioc] at hucae
  have hzI : IntegrableOn z (Ioc 0 T) := hz.integrable one_le_two
  obtain ⟨c, hc⟩ :=
    hdual.exists_ae_eq_add_intervalIntegral_of_integrableOn hT (hzI.mono_set Ioo_subset_Ioc_self)
  set wc : ℝ → StrongDual ℝ V := fun t => c + ∫ τ in (0 : ℝ)..t, z τ
  have hwc : ContinuousOn wc (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
      (b := T) (f := z) (by rw [uIcc_of_le hT.le]; exact hzI.congr_set_ae Ioc_ae_eq_Icc.symm)
    rw [uIcc_of_le hT.le] at hp
    exact continuousOn_const.add hp
  have hwcae : ∀ᵐ t ∂μ, wc t = G.j (w t) := by
    have h' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), wc t = G.j (w t) := by
      filter_upwards [hc] with t ht; exact ht.symm
    rwa [restrict_Ioo_eq_restrict_Ioc] at h'
  -- initial values: the boundary terms of two integrations by parts
  have hinit : ∀ v φ, IsTimeTest₂ T φ →
      φ 0 * (wc 0 v - ⟪u₁, G.ι v⟫) - deriv φ 0 * (⟪uc 0, G.ι v⟫ - ⟪G.ι u₀, G.ι v⟫) = 0 := by
    intro v φ hφ
    have hφ1 : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).1 hφ.1).2.2
    have hT0 : deriv φ T = 0 := by
      have hz0 : ∀ t, T < t → deriv φ t = 0 := fun t ht => by
        have : φ =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds ht] with s hs using hφ.2 s (le_of_lt hs)
        rw [this.deriv_eq]; simp
      exact tendsto_nhds_unique ((hφ1.continuous.tendsto T).mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht using (hz0 t ht).symm) :
          Tendsto (deriv φ) (𝓝[>] T) _)
    have e1 := PDEResLib.integral_deriv_mul_of_weakDeriv hT (hwv v) (hd1 v)
      (gc := fun t => ⟪uc t, G.ι v⟫) (huc.inner continuousOn_const)
      (by filter_upwards [hucae] with t ht; rw [ht]) hφ1 hT0
    have e2 := PDEResLib.integral_deriv_mul_of_weakDeriv hT (hzv v) (hd2 v)
      (gc := fun t => wc t v) (hwc.clm_apply continuousOn_const)
      (by filter_upwards [hwcae] with t ht; rw [ht]; rfl) (hφ.1.of_le one_le_two) (hφ.2 T le_rfl)
    have hW := h v φ hφ
    rw [e1, e2, hsplit v φ hφ.1.continuous] at hW
    linarith
  let b : ContDiffBump (0 : ℝ) := ⟨T / 3, T / 2, by positivity, by linarith⟩
  have hbT : ∀ t, T ≤ t → b t = 0 := fun t ht => b.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; exact (by linarith : T / 2 ≤ t).trans (le_abs_self t))
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
  have hbd : deriv b 0 = 0 := by
    have : (b : ℝ → ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds 0 b.rIn_pos] with t ht
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
    rw [this.deriv_eq]; simp
  have h1 := fun v => hinit v b ⟨b.contDiff, hbT⟩
  have h2 := fun v => hinit v (fun t => t * b t) ⟨contDiff_id.mul b.contDiff, fun t ht => by
    simp [hbT t ht]⟩
  simp only [hb0, hbd, one_mul, zero_mul, sub_zero] at h1
  have hd' : deriv (fun t => t * b t) 0 = 1 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul
      ((b.contDiff (n := 1)).differentiable one_ne_zero 0).hasDerivAt).deriv
    exact this.trans (by simp [hb0])
  simp only [zero_mul, hd', one_mul, zero_sub] at h2
  refine ⟨hu, w, z, hw, hz, hv, hdual, fun v => ae_of_all _ fun t => by simp [z],
    ⟨uc, huc, hucae, ?_⟩,
    ⟨wc, hwc, hwcae, ContinuousLinearMap.ext fun v => by simpa [sub_eq_zero] using h1 v⟩⟩
  have hx : ∀ v, ⟪uc 0 - G.ι u₀, G.ι v⟫ = 0 := fun v => by rw [inner_sub_left]; linarith [h2 v]
  have heq := G.denseRange.equalizer (g := fun h => ⟪uc 0 - G.ι u₀, h⟫) (h := fun _ => (0 : ℝ))
    (continuous_const.inner continuous_id) continuous_const (funext hx)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (congrFun heq _))

/-- **Existence for second-order hyperbolic problems (Evans §7.2.2 formulation).** -/
theorem exists_pointwiseSolution_secondOrder (G : GelfandTriple V H) (B : Basis G)
    (ha : SecondOrderForm G a₀ a₁ M K θ γ) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : V) (u₁ : H) :
    ∃ u, IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u := by
  obtain ⟨u, w, hu, hw, hv, h⟩ := exists_weakSolution_secondOrder G B ha hT hf u₀ u₁
  exact ⟨u, isPointwise_of_weakSolution B ha hT hf hu hw hv h⟩

end AbstractGalerkin
