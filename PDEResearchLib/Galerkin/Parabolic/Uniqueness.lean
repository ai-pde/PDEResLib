import PDEResearchLib.Galerkin.Parabolic.Existence
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.WeakDerivative
import PDEResearchLib.Galerkin.BasisExistence
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.LionsMagenes

/-!
# Abstract Galerkin theory, V: initial trace and uniqueness

In a Gelfand triple `V ⊂ H ⊂ V'` (`PDEResLib.GelfandTriple`, `V` a Hilbert space):

* `IsWeakSolution.hasWeakLineDeriv_inner`: for a weak solution and every `v ∈ V`, the scalar
  function `⟪ιu, ιv⟫` has the weak time derivative `f(v) − a(t; u, v)`;
* `IsWeakSolution.initial`: the continuous representative of a weak solution starts at `u₀`;
* `weakSolution_unique`: weak solutions in `L²(0,T; V)` of the parabolic problem are unique.

Continuity in `H` and the energy identity `‖ũ(t)‖² = ‖ũ(s)‖² + 2 ∫ₛᵗ ⟨u', u⟩` are the
Lions–Magenes theorem of the time-dependent layer
(`PDEResLib.GelfandTriple.MemW.exists_continuousOn_norm_sq_eq`, `p = q = 2`).
`IsWeakSolution.initial` integrates the scalar coefficients by parts against a smooth cut-off;
`weakSolution_unique` combines the energy identity, the Gårding inequality and
`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace Interval

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (G : GelfandTriple V H) {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M θ γ : ℝ} {T : ℝ}
  {f : ℝ → StrongDual ℝ V} {u₀ : H}

/-- `t ↦ a(t)(u t)(v)` is integrable on `(0,T]` (Carathéodory measurability, `|a| ≤ M‖u‖‖v‖`). -/
theorem integrable_form_apply {u : ℝ → V} (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (ha : ParabolicForm G a M θ γ) {v : ℝ → V} (hv : MemLp v 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    Integrable (fun t => a t (u t) (v t)) (volume.restrict (Ioc (0 : ℝ) T)) := by
  refine ((hu.norm.integrable_mul hv.norm).const_mul M).mono'
    (UniquenessAux.aestronglyMeasurable_apply_apply a ha.meas hu.aestronglyMeasurable
      hv.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  calc |a t (u t) (v t)| ≤ M * ‖u t‖ * ‖v t‖ := ha.bound t (u t) (v t)
    _ = M * (‖u t‖ * ‖v t‖) := by ring

/-- Testing the parabolic form on a square-integrable energy-space path and a fixed vector gives
an integrable time function. -/
theorem integrable_form_apply_const {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (ha : ParabolicForm G a M θ γ) (v : V) :
    Integrable (fun t => a t (u t) v) (volume.restrict (Ioc (0 : ℝ) T)) := by
  refine ((hu.integrable one_le_two).norm.mul_const (M * ‖v‖)).mono'
    (UniquenessAux.aestronglyMeasurable_apply_apply a ha.meas hu.aestronglyMeasurable
      aestronglyMeasurable_const) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  calc |a t (u t) v| ≤ M * ‖u t‖ * ‖v‖ := ha.bound t (u t) v
    _ = ‖u t‖ * (M * ‖v‖) := by ring

/-- For a weak solution `u` and every `v ∈ V`, `t ↦ f(t)(v) − a(t; u, v)` is the weak time
derivative of `t ↦ ⟪ιu, ιv⟫` on `(0, T)`. -/
theorem IsWeakSolution.hasWeakLineDeriv_inner {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T))) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (h : IsWeakSolution G a f u₀ T u) (v : V) :
    PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => ⟪G.ι (u t), G.ι v⟫) 1
      (fun t => f t v - a t (u t) v) := by
  refine PDEResLib.hasWeakLineDeriv_Ioo_of_integrableOn
    ((G.ι.integrable_comp (hu.integrable one_le_two)).inner_const (G.ι v))
    (((hf.integrable one_le_two).apply_continuousLinearMap v).sub
      (integrable_form_apply_const G hu ha v)) fun φ hφ' hφc hφs => ?_
  have hφ : ContDiff ℝ 1 φ := hφ'.of_le (by exact_mod_cast le_top)
  rcases le_or_gt T 0 with hT | hT
  · have hφ0 : φ = fun _ => 0 := by
      funext t
      by_contra hne
      have := hφs (subset_tsupport φ hne)
      exact absurd (this.1.trans this.2) (not_lt.2 hT)
    subst hφ0
    simp
  · have htest : IsTimeTest T φ := ⟨hφ, fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (hφs h).2 (not_lt.2 ht)⟩
    have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => absurd (hφs h).1 (lt_irrefl 0)
    have hw := h v φ htest
    rw [h0, zero_mul, add_zero] at hw
    have hφc' : ContinuousOn φ (uIcc 0 T) := hφ.continuous.continuousOn
    have hfI : IntervalIntegrable (fun t => f t v) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
        ((hf.integrable one_le_two).apply_continuousLinearMap v)
    have haI : IntervalIntegrable (fun t => a t (u t) v) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
        (integrable_form_apply_const G hu ha v)
    have h1 : ∫ t in (0:ℝ)..T, φ t * (f t v - a t (u t) v)
        = (∫ t in (0:ℝ)..T, φ t * f t v) - ∫ t in (0:ℝ)..T, φ t * a t (u t) v := by
      rw [← intervalIntegral.integral_sub (hfI.continuousOn_mul hφc') (haI.continuousOn_mul hφc')]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [h1]
    linarith

/-- The continuous representative of a weak solution starts at `u₀`. -/
theorem IsWeakSolution.initial (hT : 0 < T) {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T))) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (h : IsWeakSolution G a f u₀ T u)
    {ũ : ℝ → H} (hc : ContinuousOn ũ (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), ũ t = G.ι (u t)) : ũ 0 = u₀ := by
  have hμ : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hu1 : Integrable u (volume.restrict (Icc (0 : ℝ) T)) := by
    rw [← hμ]; exact hu.integrable one_le_two
  have hae' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ũ t = G.ι (u t) := by rw [← hμ]; exact hae
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hzero : ∀ v : V, ⟪ũ 0 - u₀, G.ι v⟫ = 0 := by
    intro v
    set g : ℝ → ℝ := fun t => f t v - a t (u t) v with hg
    have hgI : IntegrableOn g (Icc 0 T) := by
      rw [IntegrableOn, ← hμ]
      exact ((hf.integrable one_le_two).apply_continuousLinearMap v).sub
        (integrable_form_apply_const G hu ha v)
    obtain ⟨α, hα⟩ := (h.hasWeakLineDeriv_inner G hu ha hf
      v).exists_ae_eq_add_intervalIntegral_of_integrableOn hT (hgI.mono_set Ioo_subset_Icc_self)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hα
    set C : ℝ → ℝ := fun t => α + ∫ τ in (0:ℝ)..t, g τ with hC
    have hgII : IntervalIntegrable g volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hgI
    have hCac : AbsolutelyContinuousOnInterval C 0 T :=
      (AbsolutelyContinuousOnInterval.const α 0 T).add
        (hgII.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hCcont : ContinuousOn C (Icc 0 T) := by
      have := hCac.continuousOn; rwa [uIcc_of_le hT.le] at this
    have heq : EqOn (fun t => ⟪ũ t, G.ι v⟫) C (Icc 0 T) :=
      Measure.eqOn_Icc_of_ae_eq volume hT.ne (by
        filter_upwards [hae', hα] with t h1 h2
        simp only [h1, h2, hC, hg]) (hc.inner continuousOn_const) hCcont
    have hC0 : ⟪ũ 0, G.ι v⟫ = α := by
      have := heq h0T
      simpa [hC] using this
    -- the test function `φ(t) = ψ(1 − 2t/T)`, `φ(0) = 1`, `φ = 0` on `[T, ∞)`
    set φ : ℝ → ℝ := fun t => Real.smoothTransition (1 - 2 * t / T) with hφdef
    have hφcd : ContDiff ℝ 1 φ :=
      (Real.smoothTransition.contDiff (n := 1)).comp
        (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const T))
    have hφT : ∀ t, T ≤ t → φ t = 0 := by
      intro t ht
      refine Real.smoothTransition.zero_of_nonpos ?_
      have : 2 ≤ 2 * t / T := by rw [le_div_iff₀ hT]; linarith
      linarith
    have hφ0 : φ 0 = 1 := by simp [hφdef]
    have hw := h v φ ⟨hφcd, hφT⟩
    have hφac : AbsolutelyContinuousOnInterval φ 0 T :=
      hφcd.contDiffOn.absolutelyContinuousOnInterval
    have hibp := hCac.integral_mul_deriv_eq_deriv_mul hφac
    have h1 : ∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (u t), G.ι v⟫
        = ∫ t in (0:ℝ)..T, C t * deriv φ t := by
      refine intervalIntegral.integral_congr_ae ?_
      have := (ae_restrict_iff' measurableSet_Icc).1 hα
      filter_upwards [this] with t ht htI
      rw [uIoc_of_le hT.le] at htI
      rw [ht (Ioc_subset_Icc_self htI)]
      ring
    have h2 : ∫ t in (0:ℝ)..T, deriv C t * φ t = ∫ t in (0:ℝ)..T, φ t * g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hgII.ae_hasDerivAt_integral] with t ht htI
      have hd' := ((ht (uIoc_subset_uIcc htI) 0 left_mem_uIcc).const_add α).deriv
      rw [show deriv C t = g t from hd']
      ring
    have hφc' : ContinuousOn φ (uIcc 0 T) := hφcd.continuous.continuousOn
    have hfI : IntervalIntegrable (fun t => f t v) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
        ((hf.integrable one_le_two).apply_continuousLinearMap v)
    have haI : IntervalIntegrable (fun t => a t (u t) v) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
        (integrable_form_apply_const G hu ha v)
    have h3 : ∫ t in (0:ℝ)..T, φ t * g t
        = (∫ t in (0:ℝ)..T, φ t * f t v) - ∫ t in (0:ℝ)..T, φ t * a t (u t) v := by
      rw [← intervalIntegral.integral_sub (hfI.continuousOn_mul hφc') (haI.continuousOn_mul hφc')]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hg]
      ring
    have hCT : C 0 = α := by simp [hC]
    rw [hφT T le_rfl, hφ0, hCT, h2, h3] at hibp
    rw [h1, hibp, hφ0] at hw
    rw [inner_sub_left, hC0]
    linarith
  have := G.denseRange.induction_on (p := fun x => ⟪ũ 0 - u₀, x⟫ = 0) (ũ 0 - u₀)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hzero
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- **Uniqueness of weak solutions** of the parabolic problem.

The Galerkin basis `B` is only used to make `V` exhaustible by finite-dimensional subspaces, so
that the weakly measurable `t ↦ a(t)(u₁ t − u₂ t) ∈ V'` is strongly measurable (Pettis,
`UniquenessAux.aestronglyMeasurable_of_inner`) and the Lions–Magenes theorem
`GelfandTriple.MemW.exists_continuousOn_norm_sq_eq` applies. -/
theorem weakSolution_unique (B : Basis G) (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u₁ u₂ : ℝ → V}
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (h₁ : IsWeakSolution G a f u₀ T u₁) (h₂ : IsWeakSolution G a f u₀ T u₂) :
    u₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] u₂ := by
  classical
  -- `hf` is not needed: the difference of two solutions solves the problem with `f = 0`
  have _ := hf
  have hμ : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  set W : ℝ → V := fun t => u₁ t - u₂ t with hWdef
  have hW : MemLp W 2 (volume.restrict (Ioc (0 : ℝ) T)) := hu₁.sub hu₂
  -- `W` is a weak solution with `f = 0`, `u₀ = 0`
  have hWsol : IsWeakSolution G a 0 0 T W := by
    intro v φ hφ
    have e1 := h₁ v φ hφ
    have e2 := h₂ v φ hφ
    have hφc : ContinuousOn φ (uIcc 0 T) := hφ.1.continuous.continuousOn
    have hφ'c : ContinuousOn (deriv φ) (uIcc 0 T) :=
      (hφ.1.continuous_deriv le_rfl).continuousOn
    have hcI : ∀ u : ℝ → V, MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) →
        IntervalIntegrable (fun t => ⟪G.ι (u t), G.ι v⟫) volume 0 T := fun u hu =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
        ((G.ι.integrable_comp (hu.integrable one_le_two)).inner_const _)
    have haI : ∀ u : ℝ → V, MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) →
        IntervalIntegrable (fun t => a t (u t) v) volume 0 T := fun u hu =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
        (integrable_form_apply_const G hu ha v)
    have i1 : ∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (W t), G.ι v⟫
        = (∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (u₁ t), G.ι v⟫)
          - ∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (u₂ t), G.ι v⟫ := by
      rw [← intervalIntegral.integral_sub ((hcI u₁ hu₁).continuousOn_mul hφ'c)
        ((hcI u₂ hu₂).continuousOn_mul hφ'c)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hWdef, map_sub, inner_sub_left]
      ring
    have i2 : ∫ t in (0:ℝ)..T, φ t * a t (W t) v
        = (∫ t in (0:ℝ)..T, φ t * a t (u₁ t) v) - ∫ t in (0:ℝ)..T, φ t * a t (u₂ t) v := by
      rw [← intervalIntegral.integral_sub ((haI u₁ hu₁).continuousOn_mul hφc)
        ((haI u₂ hu₂).continuousOn_mul hφc)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hWdef, map_sub, sub_apply]
      ring
    have hz : ∫ t in (0:ℝ)..T, φ t * (0 : ℝ → StrongDual ℝ V) t v = 0 := by
      simp
    rw [hz, inner_zero_left, mul_zero, add_zero, i1, i2]
    linarith
  have hz0 : MemLp (0 : ℝ → StrongDual ℝ V) 2 (volume.restrict (Ioc (0 : ℝ) T)) :=
    memLp_const (0 : StrongDual ℝ V)
  -- strong measurability of `t ↦ −a(t)(W t)` via the basis (Pettis)
  set K : ℕ → Submodule ℝ V := fun n => Submodule.span ℝ (Set.range fun k : Fin n => B.w k)
    with hK
  haveI : ∀ n, FiniteDimensional ℝ (K n) := fun n =>
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hmono : Monotone K := fun n m hnm => Submodule.span_mono (by
    rintro _ ⟨k, rfl⟩
    exact ⟨Fin.castLE hnm k, rfl⟩)
  have hdense : ⊤ ≤ (⨆ n, K n).topologicalClosure := by
    rw [← B.dense]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
  set F : ℝ → StrongDual ℝ V := fun t => (0 : ℝ → StrongDual ℝ V) t - a t (W t) with hFdef
  have hFm : AEStronglyMeasurable F (volume.restrict (Ioc (0 : ℝ) T)) := by
    have hg : AEStronglyMeasurable (fun t => (InnerProductSpace.toDual ℝ V).symm (F t))
        (volume.restrict (Ioc (0 : ℝ) T)) := by
      refine UniquenessAux.aestronglyMeasurable_of_inner K hmono hdense fun v => ?_
      simp only [InnerProductSpace.toDual_symm_apply, hFdef, Pi.zero_apply, zero_sub, neg_apply]
      exact (UniquenessAux.aestronglyMeasurable_apply_apply a ha.meas hW.aestronglyMeasurable
        aestronglyMeasurable_const).neg
    refine ((InnerProductSpace.toDual ℝ V).continuous.comp_aestronglyMeasurable hg).congr
      (Eventually.of_forall fun t => ?_)
    simp only [LinearIsometryEquiv.apply_symm_apply]
  have hF : MemLp F 2 (volume.restrict (Ioc (0 : ℝ) T)) := by
    refine hW.of_le_mul (c := max M 0) hFm (Eventually.of_forall fun t => ?_)
    simp only [hFdef, Pi.zero_apply, zero_sub, norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [Real.norm_eq_abs]
    calc |a t (W t) y| ≤ M * ‖W t‖ * ‖y‖ := ha.bound t (W t) y
      _ ≤ max M 0 * ‖W t‖ * ‖y‖ := by gcongr; exact le_max_left _ _
  -- `W ∈ L²(0,T; V)` with `W' = F ∈ L²(0,T; V')`, tested against every `v ∈ V`
  have hWF : G.MemW 0 T 2 2 W F := by
    refine ⟨by rw [restrict_Ioo_eq_restrict_Ioc]; exact hW,
      by rw [restrict_Ioo_eq_restrict_Ioc]; exact hF,
      PDEResLib.TimeDependent.hasWeakLineDeriv_iff_forall_apply.2 ⟨?_, ?_, fun v => ?_⟩⟩
    · exact (IntegrableOn.mono_set (G.jι.integrable_comp (hW.integrable one_le_two))
        Ioo_subset_Ioc_self).locallyIntegrableOn
    · exact (IntegrableOn.mono_set (hF.integrable one_le_two)
        Ioo_subset_Ioc_self).locallyIntegrableOn
    · simpa [hFdef] using hWsol.hasWeakLineDeriv_inner G hW ha hz0 v
  obtain ⟨wt, hwc, hwae', hwE⟩ :=
    hWF.exists_continuousOn_norm_sq_eq hT
  have hwae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), wt t = G.ι (W t) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact hwae'
  have hw0 : wt 0 = 0 := hWsol.initial G hT hW ha hz0 hwc hwae
  -- the energy `η(t) = −2∫₀ᵗ a(W, W) = ‖wt(t)‖²`
  set e : ℝ → ℝ := fun τ => a τ (W τ) (W τ) with he
  have heI : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (integrable_form_apply G hW ha hW)
  set η : ℝ → ℝ := fun t => -2 * ∫ τ in (0:ℝ)..t, e τ with hη
  have hηE : ∀ t ∈ Icc (0 : ℝ) T, ‖wt t‖ ^ 2 = η t := by
    intro t ht
    rw [hwE 0 h0T t ht, hw0, norm_zero]
    simp only [hFdef, Pi.zero_apply, zero_sub, neg_apply, intervalIntegral.integral_neg, hη, he]
    ring
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    (heI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul (-2)
  set K' : ℝ := 2 * max γ 0 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hwae' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), wt t = G.ι (W t) := by
    rw [← hμ]; exact hwae
  have hineq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), deriv η t ≤ K' * η t + 0 := by
    have hder := (ae_restrict_iff' measurableSet_Icc).2
      (heI.ae_hasDerivAt_integral.mono fun t ht htI => ht (by rwa [uIcc_of_le hT.le]))
    filter_upwards [hder, hwae', ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht3
    have hd' : deriv η t = -2 * e t := ((ht1 0 left_mem_uIcc).const_mul (-2)).deriv
    rw [hd', ← hηE t ht3, ht2, add_zero]
    have hg := ha.garding t (W t)
    have hθ := ha.θ_pos
    have h1 : -2 * e t ≤ 2 * γ * ‖G.ι (W t)‖ ^ 2 := by
      simp only [he]; nlinarith [sq_nonneg ‖W t‖]
    have h2 : 2 * γ * ‖G.ι (W t)‖ ^ 2 ≤ K' * ‖G.ι (W t)‖ ^ 2 := by
      rw [hK']; gcongr; exact le_max_left _ _
    linarith
  have hgr := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral (φ := fun _ => (0 : ℝ))
      (δ := 0) hT.le hK'0 hηac
    intervalIntegrable_const hineq (fun _ _ => le_rfl) (by simp [hη]) le_rfl
  have hwz : ∀ t ∈ Icc (0 : ℝ) T, wt t = 0 := by
    intro t ht
    have h1 := hgr t ht
    simp only [intervalIntegral.integral_zero, add_zero, mul_zero] at h1
    rw [← hηE t ht] at h1
    have h2 : ‖wt t‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    simpa using h2
  filter_upwards [hwae, ae_restrict_mem measurableSet_Ioc] with t h1 h2
  have h3 : G.ι (W t) = G.ι 0 := by rw [← h1, hwz t (Ioc_subset_Icc_self h2), map_zero]
  exact sub_eq_zero.1 (G.injective h3)

/-- **Uniqueness for separable `V`**: the Galerkin basis needed by `weakSolution_unique` exists by
Gram–Schmidt (`exists_basis`) when `V` is separable and infinite-dimensional. -/
theorem weakSolution_unique_of_separable [TopologicalSpace.SeparableSpace V]
    (hV : ¬ FiniteDimensional ℝ V) (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u₁ u₂ : ℝ → V}
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (h₁ : IsWeakSolution G a f u₀ T u₁) (h₂ : IsWeakSolution G a f u₀ T u₂) :
    u₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] u₂ := by
  obtain ⟨B⟩ := exists_basis G hV
  exact weakSolution_unique G B hT ha hf hu₁ hu₂ h₁ h₂

/-- **Uniqueness for separable `H`**: `V` is then separable and (for infinite-dimensional `H`)
infinite-dimensional, so a Galerkin basis exists and `weakSolution_unique` applies. -/
theorem weakSolution_unique_of_separable_H [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℝ H) (hT : 0 < T) (ha : ParabolicForm G a M θ γ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u₁ u₂ : ℝ → V}
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (h₁ : IsWeakSolution G a f u₀ T u₁) (h₂ : IsWeakSolution G a f u₀ T u₂) :
    u₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] u₂ := by
  haveI := G.separableSpace_of_separable
  exact weakSolution_unique_of_separable G (G.not_finiteDimensional hH) hT ha hf hu₁ hu₂ h₁ h₂

end AbstractGalerkin
