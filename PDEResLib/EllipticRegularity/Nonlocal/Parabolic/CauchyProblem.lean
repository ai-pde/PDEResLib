import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.LongRange
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.MaximumPrinciple
import PDEResLib.Galerkin.Parabolic.IntegratedEquation
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.SolutionOperator

/-!
# The Cauchy–Dirichlet problem for parabolic nonlocal equations

Let `Ω` be a bounded open set. The problem `∂ₜu + L_{K(t)} u = f` in `(0, T) × Ω`, `u = g` outside
`Ω`, `u(0) = u₀` in `Ω`, with measurable kernels which need not be symmetric, has a unique weak
solution.

## Main definitions

* `dirichletTriple`: the Gelfand triple `{v ∈ H^s(ℝᵈ) | v = 0 outside Ω} ⊂ L²(Ω)`.
* `IsParabolicNonlocalDirichletSol s T Ω K f g u₀ u`: weak solutions of the problem.

## Main results

* `exists_isParabolicNonlocalDirichletSol`: **existence** for `f ∈ L²((0, T) × Ω)`, `u₀ ∈ L²(Ω)`
  and exterior data of parabolic energy near `Ω` with `∂ₜg ∈ L²((0, T) × Ω)`.
* `IsParabolicNonlocalDirichletSol.ae_le`, `IsParabolicNonlocalDirichletSol.ae_eq`: **comparison**
  and **uniqueness**.
* `IsParabolicNonlocalDirichletSol.isParabolicNonlocalSol`: solutions of the problem are weak
  solutions in the sense of `IsParabolicNonlocalSol`, so that the regularity theory applies.
* `exists_hasParabolicEnergy_of_source`: solvability for sources with values in the dual of the
  energy space.

## Implementation notes

The difference `w = u − g` is found by the Galerkin method in the energy space
(`ParabolicForm.exists_integrated_solution`), with the functional
`v ↦ ∫ (f − ∂ₜg) v − E_{K(t)}(g(t), v)` as the source. The path `w`, which is continuous in `L²(Ω)`,
has a representative which is measurable in both variables and has the right values at every time
(`TimeDependent.exists_stronglyMeasurable_forall_ae_eq`).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A T : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
  {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g h u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Elements of the energy space are square integrable on `Ω`. -/
theorem memLp_dirichletSubmodule (hs : s ∈ Ioo (0 : ℝ) 1) (v : dirichletSubmodule s Ω) :
    MemLp ((v : GlobalEnergySpace d s) : E → ℝ) 2 (volume.restrict Ω) :=
  (hasGlobalEnergy_coe hs _).memLp.restrict _

/-- The embedding of the energy space of the Dirichlet problem in `L²(Ω)`. -/
def dirichletToL2 (hs : s ∈ Ioo (0 : ℝ) 1) (Ω : Set E) :
    dirichletSubmodule s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_dirichletSubmodule hs v).toLp _
      map_add' := fun v w ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (coeFn_add_globalEnergySpace _ _))
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (coeFn_smul_globalEnergySpace c _)) }
    1 fun v ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      change ‖(memLp_dirichletSubmodule hs v).toLp _‖ ^ 2 ≤ _
      rw [Lp.norm_toLp, toReal_eLpNorm_sq_eq_integral (memLp_dirichletSubmodule hs v)]
      refine (setIntegral_le_integral (hasGlobalEnergy_coe hs _).memLp.integrable_sq
        (.of_forall fun x ↦ sq_nonneg _)).trans ?_
      exact integral_sq_le_norm_sq hs _

/-- The embedding in `L²(Ω)` is the restriction. -/
theorem coeFn_dirichletToL2 (hs : s ∈ Ioo (0 : ℝ) 1) (v : dirichletSubmodule s Ω) :
    dirichletToL2 hs Ω v =ᵐ[volume.restrict Ω] ((v : GlobalEnergySpace d s) : E → ℝ) :=
  (memLp_dirichletSubmodule hs v).coeFn_toLp

/-- `⟪f, v⟫ = ∫ f φ` for `f ∈ L²(Ω)` and representatives `φ` of elements `v` of the energy
space. -/
theorem inner_dirichletToL2 (hs : s ∈ Ioo (0 : ℝ) 1) {F : Lp ℝ 2 (volume.restrict Ω)}
    {w φ : E → ℝ} (hF : F =ᵐ[volume.restrict Ω] w) (hφ0 : ∀ x ∉ Ω, φ x = 0)
    {v : dirichletSubmodule s Ω} (hv : ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ) :
    inner ℝ F (dirichletToL2 hs Ω v) = ∫ x, w x * φ x := by
  have h0 : ∀ x ∉ Ω, w x * φ x = 0 := fun x hx ↦ by rw [hφ0 x hx, mul_zero]
  rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine integral_congr_ae ?_
  filter_upwards [hF, coeFn_dirichletToL2 hs v, ae_restrict_of_ae hv] with x h1 h2 h3
  rw [h1, h2, h3]
  simp [mul_comm]

/-- The embedding in `L²(Ω)` is injective. -/
theorem injective_dirichletToL2 (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : MeasurableSet Ω) :
    Function.Injective (dirichletToL2 hs Ω) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h2 := coeFn_dirichletToL2 hs v
  rw [hv] at h2
  refine Subtype.ext (eq_zero_of_ae_eq_zero hs _ ?_)
  filter_upwards [(mem_dirichletSubmodule_iff hΩ).1 v.2,
    (ae_restrict_iff' hΩ).1 (h2.symm.trans (Lp.coeFn_zero _ _ _))] with x h4 h5
  by_cases hx : x ∈ Ω
  · exact h5 hx
  · exact h4 hx

/-- Constants are of local energy. -/
theorem hasLocalEnergy_const (hs : 0 < s) (Ω : Set E) (c : ℝ) :
    HasLocalEnergy s Ω fun _ : E ↦ c where
  weighted := integrableWeighted_const (by positivity) c
  memLp C _ hC := by
    have : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.2 hC.measure_lt_top.ne
    exact memLp_const _
  energy C _ _ := by simp [fracDiffENorm]

/-- Smooth functions with compact support in `Ω` are test functions of the Dirichlet problem. -/
theorem _root_.ContDiff.isDirichletTest (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : IsOpen Ω) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    IsDirichletTest s Ω φ := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  have h1 : HasLocalEnergy s Ω fun _ : E ↦ (1 : ℝ) := hasLocalEnergy_const hs.1 Ω 1
  simpa only [mul_one] using
    (h1.isNonlocalTest_mul hs.1 hs.2 hΩ hL hφc hφΩ).isDirichletTest

/-- The energy space of the Dirichlet problem is dense in `L²(Ω)`. -/
theorem denseRange_dirichletToL2 (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : IsOpen Ω) :
    DenseRange (dirichletToL2 hs Ω) := by
  have h : (LinearMap.range (dirichletToL2 hs Ω).toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro F hF
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_memLp_restrict (Ω := ⟨Ω, hΩ⟩) (Lp.memLp F) one_le_two) fun φ hφ hφc
      hφΩ ↦ ?_
    have hφ0 : ∀ x ∉ Ω, φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφΩ h)
    obtain ⟨v, hv⟩ := ((hφ.of_le (by simp)).isDirichletTest hs hΩ hφc hφΩ).exists_coe_ae_eq hs
      hΩ.measurableSet
    have h1 := (Submodule.mem_orthogonal _ _).1 hF _ (LinearMap.mem_range_self _ v)
    rw [real_inner_comm] at h1
    simp only [smul_eq_mul, mul_comm (φ _)]
    rw [← inner_dirichletToL2 hs (F := F) EventuallyEq.rfl hφ0 hv]
    exact h1
  have h2 := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  rwa [LinearMap.coe_range] at h2

/-- **The Gelfand triple** of the Dirichlet problem: `{v ∈ H^s(ℝᵈ) | v = 0 outside Ω} ⊂ L²(Ω)`. -/
def dirichletTriple (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : IsOpen Ω) :
    GelfandTriple (dirichletSubmodule s Ω) (Lp ℝ 2 (volume.restrict Ω)) where
  ι := dirichletToL2 hs Ω
  injective := injective_dirichletToL2 hs hΩ.measurableSet
  denseRange := denseRange_dirichletToL2 hs hΩ

/-- Replacing the exceptional members of a family of kernels. -/
theorem IsParabolicNonlocalKernel.exists_forall (hK : IsParabolicNonlocalKernel s lam Lam A K) :
    ∃ K' : ℝ → E → E → ℝ, (Measurable fun p : ℝ × E × E ↦ K' p.1 p.2.1 p.2.2) ∧
      (∀ t, IsNonlocalKernel s lam Lam A (K' t)) ∧ ∀ᵐ t, K' t = K t := by
  classical
  obtain ⟨t₀, ht₀⟩ := hK.kernel.exists
  set Z := toMeasurable volume {t | ¬ IsNonlocalKernel s lam Lam A (K t)} with hZ
  have hZ0 : volume Z = 0 := by rw [hZ, measure_toMeasurable]; exact hK.kernel
  refine ⟨fun t ↦ if t ∈ Z then K t₀ else K t, ?_, fun t ↦ ?_, ?_⟩
  · have h1 : Measurable fun p : ℝ × E × E ↦ if p.1 ∈ Z then K t₀ p.2.1 p.2.2 else
        K p.1 p.2.1 p.2.2 :=
      Measurable.ite (measurable_fst (measurableSet_toMeasurable _ _))
        (hK.measurable.comp (measurable_const.prodMk measurable_snd)) hK.measurable
    convert h1 using 2 with p
    split_ifs with h <;> simp only [h, ite_true, ite_false]
  · dsimp only
    split_ifs with ht
    · exact ht₀
    · by_contra h
      exact ht (subset_toMeasurable _ _ h)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with t ht
    exact ite_eq_right ht

/-- The square of the norm in `L²` as an integral. -/
theorem norm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : Lp ℝ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, F x ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm_sq_eq_integral (Lp.memLp F)]

/-- The energy depends only on the a.e. class. -/
theorem gagliardoSq_congr_ae {φ ψ : E → ℝ} (h : φ =ᵐ[volume] ψ) :
    gagliardoSq s φ = gagliardoSq s ψ := by
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with z h1 h2
  rw [h1, h2]

/-- **Paths in the energy space are functions of parabolic energy**: a path in
`L²(0, T; H^s)` with zero exterior values, which is continuous in `L²(Ω)`, has a representative of
parabolic energy on the whole space. -/
theorem exists_hasParabolicEnergy_of_path (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : IsOpen Ω) (hT : 0 < T)
    {u : ℝ → dirichletSubmodule s Ω} (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    {uc : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hc : ContinuousOn uc (Icc 0 T))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), uc t = dirichletToL2 hs Ω (u t)) :
    ∃ w : ℝ → E → ℝ, HasParabolicEnergy s (Icc 0 T) univ w ∧ (∀ t, ∀ x ∉ Ω, w t x = 0) ∧
      (∀ t ∈ Icc 0 T, uc t =ᵐ[volume.restrict Ω] w t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ((u t : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] w t := by
  have hΩm := hΩ.measurableSet
  have hc' : Continuous fun t ↦ uc (projIcc 0 T hT.le t) :=
    hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun t ↦ (projIcc 0 T _ t).2
  obtain ⟨W, hW, hWt⟩ := TimeDependent.exists_stronglyMeasurable_forall_ae_eq hc'.stronglyMeasurable
  set w : ℝ → E → ℝ := fun t ↦ Ω.indicator fun x ↦ W (t, x) with hw
  have hw0 : ∀ t, ∀ x ∉ Ω, w t x = 0 := fun t x hx ↦ indicator_of_notMem hx _
  have hwm : Measurable (Function.uncurry w) := by
    have : Function.uncurry w = (Prod.snd ⁻¹' Ω).indicator W := by
      funext p
      rfl
    rw [this]
    exact hW.measurable.indicator (measurable_snd hΩm)
  have hwc : ∀ t ∈ Icc 0 T, uc t =ᵐ[volume.restrict Ω] w t := by
    intro t ht
    have h1 := hWt t
    rw [projIcc_of_mem hT.le ht] at h1
    filter_upwards [h1, ae_restrict_mem hΩm] with x hx hxΩ
    rw [hx]
    exact (indicator_of_mem hxΩ fun x ↦ W (t, x)).symm
  have hwu : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ((u t : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] w t := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t h1 ht
    have h2 := hwc t ht
    rw [h1] at h2
    filter_upwards [(mem_dirichletSubmodule_iff hΩm).1 (u t).2,
      (ae_restrict_iff' hΩm).1 ((coeFn_dirichletToL2 hs (u t)).symm.trans h2)] with x h3 h4
    by_cases hx : x ∈ Ω
    · exact h4 hx
    · rw [h3 hx, hw0 t x hx]
  have hwL : ∀ t ∈ Icc 0 T, MemLp (w t) 2 volume := by
    intro t ht
    have h1 := (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 ((Lp.memLp (uc t)).ae_eq (hwc
      t ht))
    refine h1.ae_eq (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hw0 t x hx]
  have hdist : ∀ t ∈ Icc 0 T, ∀ τ ∈ Icc 0 T,
      ∫ x, (w τ x - w t x) ^ 2 = ‖uc τ - uc t‖ ^ 2 := by
    intro t ht τ hτ
    rw [norm_sq_eq_integral_sq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      fun x hx ↦ by rw [hw0 t x hx, hw0 τ x hx, sub_zero, zero_pow two_ne_zero]]
    refine integral_congr_ae ?_
    filter_upwards [hwc t ht, hwc τ hτ, Lp.coeFn_sub (uc τ) (uc t)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  have hn : Integrable (fun t ↦ ‖u t‖ ^ 2) (volume.restrict (Icc 0 T)) := hu.norm.integrable_sq
  have hsub {a b : ℝ} (hab : Icc a b ⊆ Icc 0 T) :
      volume.restrict (Icc a b) ≤ volume.restrict (Icc 0 T) := Measure.restrict_mono hab le_rfl
  refine ⟨w, ⟨hwm, fun C _ _ t ht ↦ (hwL t ht).restrict C, fun C _ _ t ht ↦ ?_,
    fun C _ _ a b hab ↦ ?_, fun a b hab ↦ ?_⟩, hw0, hwc, hwu⟩
  · have h1 : Tendsto (fun τ ↦ ‖uc τ - uc t‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
      have := ((hc t ht).sub_const (uc t)).norm.pow 2
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun τ ↦ integral_nonneg fun x ↦ sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [← hdist t ht τ hτ]
    exact setIntegral_le_integral ((hwL τ hτ).sub (hwL t ht)).integrable_sq
      (.of_forall fun x ↦ sq_nonneg _)
  · set G : ℝ × E × E → ℝ := fun p ↦
      (w p.1 p.2.1 - w p.1 p.2.2) ^ 2 * ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s)) with hG
    have hGm : Measurable G := by
      have h1 : Measurable fun p : ℝ × E × E ↦ w p.1 p.2.1 :=
        hwm.comp (measurable_fst.prodMk measurable_snd.fst)
      have h2 : Measurable fun p : ℝ × E × E ↦ w p.1 p.2.2 :=
        hwm.comp (measurable_fst.prodMk measurable_snd.snd)
      exact ((h1.sub h2).pow_const 2).mul (by fun_prop)
    have hGi : Integrable G ((volume.restrict (Icc 0 T)).prod (volume.prod volume)) := by
      refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨?_, hn.mono'
        hGm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
      · filter_upwards [hwu] with t ht
        exact ((hasGlobalEnergy_coe hs _).congr_ae ht).integrable_sq_sub
      · filter_upwards [hwu] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
        have h1 : ∫ z, ‖G (t, z)‖ ∂(volume.prod volume) = gagliardoSq s (w t) := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          exact Real.norm_of_nonneg (by positivity)
        rw [h1, ← gagliardoSq_congr_ae ht]
        exact gagliardoSq_le_norm_sq hs _
    refine hGi.mono_measure (Measure.prod_mono (hsub hab) ?_)
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  · have hs0 := hs.1
    have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by
      simpa only [one_mul] using (integrableWeighted_const (d := d)
        (show 0 < 2 * s by positivity) 1).integrable
    have h1 : Integrable (fun p : ℝ × E ↦ w p.1 p.2 ^ 2)
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have hm : Measurable fun p : ℝ × E ↦ w p.1 p.2 ^ 2 := hwm.pow_const 2
      refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, hn.mono'
        hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hwL t ht).integrable_sq
      · filter_upwards [hwu] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
        have h1 : ∫ x, ‖w t x ^ 2‖ =
            ∫ x, ((u t : GlobalEnergySpace d s) : E → ℝ) x ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [ht] with x hx
          rw [hx, Real.norm_of_nonneg (sq_nonneg _)]
        rw [h1]
        exact integral_sq_le_norm_sq hs _
    have h2 : Integrable (fun p : ℝ × E ↦ (1 : ℝ) * (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)))
        ((volume.restrict (Icc 0 T)).prod volume) :=
      Integrable.mul_prod (f := fun _ : ℝ ↦ (1 : ℝ)) (integrable_const 1) hwt
    refine Integrable.mono_measure ?_ (Measure.prod_mono (hsub hab) le_rfl)
    refine (h1.add h2).mono' ((hwm.mul (by fun_prop)).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    have h3 : (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg p.2])
        (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h4 : 0 ≤ (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)) := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h4, Pi.add_apply, one_mul, ← sq_abs]
    nlinarith [sq_nonneg (|w p.1 p.2| - (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s))),
      sq_nonneg (|w p.1 p.2|)]

/-- The restriction of a bounded bilinear form to a subspace. -/
def _root_.Submodule.restrictForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) : S →L[ℝ] S →L[ℝ] ℝ :=
  B.bilinearComp S.subtypeL S.subtypeL

/-- **Boundedness and Gårding's inequality** for the family of forms of a parabolic nonlocal
equation, on the Gelfand triple of the Dirichlet problem. -/
theorem parabolicForm_nonlocalFormCLM (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : IsOpen Ω)
    (hKm : Measurable fun p : ℝ × E × E ↦ K p.1 p.2.1 p.2.2)
    (hK : ∀ t, IsNonlocalKernel s lam Lam A (K t)) :
    AbstractGalerkin.ParabolicForm (V := dirichletSubmodule s Ω) (dirichletTriple hs hΩ)
      (fun t ↦ (dirichletSubmodule s Ω).restrictForm (nonlocalFormCLM hs (hK t)))
      (2 * (|Lam| + 1 + A)) (lam / 8) (lam / 4 + A / lam) where
  meas u v := by
    have h (v : GlobalEnergySpace d s) : Measurable (Function.uncurry fun (_ : ℝ) ↦ (v : E → ℝ)) :=
      (Lp.stronglyMeasurable _).measurable.comp measurable_snd
    exact (stronglyMeasurable_nonlocalForm hKm (h u) (h v)).measurable
  bound t u v := (nonlocalFormₗ hs (hK t)).abs_le_two_mul_of_abs_le_add_sq
    (abs_nonlocalFormₗ_le hs (hK t)) u v
  garding t v := by
    have h1 := norm_sq_le_nonlocalFormCLM hs (hK t) v
    have h2 : ‖dirichletToLp s Ω v‖ ^ 2 = ‖dirichletToL2 hs Ω v‖ ^ 2 := by
      rw [norm_dirichletToLp_sq hs, norm_sq_eq_integral_sq]
      have h3 := (mem_dirichletSubmodule_iff hΩ.measurableSet).1 v.2
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ω)]
      · refine integral_congr_ae ?_
        filter_upwards [coeFn_dirichletToL2 hs v] with x hx
        rw [hx]
      · filter_upwards [h3] with x hx hxΩ
        rw [hx hxΩ, zero_pow two_ne_zero]
    rw [h2] at h1
    exact sub_le_iff_le_add.2 h1
  θ_pos := by have := (hK 0).lam_pos; positivity

/-- **Solutions in the energy space** of the Cauchy–Dirichlet problem, for a source with values in
the dual space, square integrable in time. -/
theorem exists_hasParabolicEnergy_of_source (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (hT : 0 < T) (hK : IsParabolicNonlocalKernel s lam Lam A K)
    {F : ℝ → dirichletSubmodule s Ω →L[ℝ] ℝ} (hFm : ∀ v, Measurable fun t ↦ F t v)
    {m : ℝ → ℝ} (hm : MemLp m 2 (volume.restrict (Icc 0 T)))
    (hFb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v, |F t v| ≤ m t * ‖v‖)
    (u₀ : Lp ℝ 2 (volume.restrict Ω)) :
    ∃ w : ℝ → E → ℝ, HasParabolicEnergy s (Icc 0 T) univ w ∧ (∀ t, ∀ x ∉ Ω, w t x = 0) ∧
      w 0 =ᵐ[volume.restrict Ω] u₀ ∧ ∀ a b, a ≤ b → Icc a b ⊆ Icc 0 T → ∀ (φ : E → ℝ)
        (v : dirichletSubmodule s Ω), (∀ x ∉ Ω, φ x = 0) →
          ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ →
          IntervalIntegrable (fun t ↦ F t v) volume a b ∧
          IntervalIntegrable (fun t ↦ nonlocalForm (K t) (w t) φ) volume a b ∧
          (∫ x, w b x * φ x) - (∫ x, w a x * φ x) + (∫ t in a..b, nonlocalForm (K t) (w t) φ) =
            ∫ t in a..b, F t v := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (GlobalEnergySpace d s) := WspSpace.instSecondCountableTopology
  obtain ⟨K', hK'm, hK', hKK'⟩ := hK.exists_forall
  obtain ⟨u, uc, hu, hc, hae, h0, heq⟩ :=
    (parabolicForm_nonlocalFormCLM hs hΩ hK'm hK').exists_integrated_solution
      (not_finiteDimensional_Lp_restrict hΩ hne) hT hFm hm hFb u₀
  obtain ⟨w, hw, hw0, hwc, hwu⟩ := exists_hasParabolicEnergy_of_path hs hΩ hT hu hc hae
  refine ⟨w, hw, hw0, by rw [← h0]; exact (hwc 0 (left_mem_Icc.2 hT.le)).symm,
    fun a b hab hI φ v hφ0 hv ↦ ?_⟩
  have haT : a ∈ Icc 0 T := hI (left_mem_Icc.2 hab)
  have hbT : b ∈ Icc 0 T := hI (right_mem_Icc.2 hab)
  obtain ⟨h1, h2, h3⟩ := heq a haT b hbT v
  have hform : ∀ᵐ t ∂volume.restrict (uIoc a b),
      (dirichletSubmodule s Ω).restrictForm (nonlocalFormCLM hs (hK' t)) (u t) v =
        nonlocalForm (K t) (w t) φ := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans hI) le_rfl) hwu,
      ae_restrict_of_ae hKK'] with t h4 h5
    rw [← h5, ← nonlocalForm_congr_ae_right hv, ← nonlocalForm_congr_ae_left h4]
    rfl
  refine ⟨h1, h2.congr_ae hform, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hform, ← h3,
    ← inner_dirichletToL2 hs (hwc a haT) hφ0 hv, ← inner_dirichletToL2 hs (hwc b hbT) hφ0 hv]
  rfl

/-- **The uniform bound of the exterior data**: `|E_K(g, φ)| ≤ C (√e(g) + ∫|g|w + 1) N` if
`[φ]² ≤ N²` and `∫ φ² ≤ N²`, with `C` independent of the kernel. -/
theorem exists_abs_nonlocalForm_le_mul (hs : 0 < s) (Lam A : ℝ) {C C' : Set E} (hC : IsCompact C)
    (hC' : IsCompact C') (hCC' : C ⊆ interior C') :
    ∃ B : ℝ, 0 < B ∧ ∀ (lam : ℝ) (Ω : Set E) (K : E → E → ℝ) (u φ : E → ℝ),
      IsNonlocalKernel s lam Lam A K → IsOpen Ω → C' ⊆ Ω → HasLocalEnergy s Ω u →
      IsNonlocalTest s Ω φ → (∀ x ∉ C, φ x = 0) → ∀ N : ℝ, 0 < N → gagliardoSq s φ ≤ N ^ 2 →
        ∫ x, φ x ^ 2 ≤ N ^ 2 → |nonlocalForm K u φ| ≤
          B * (3 * √(localEnergySq s C' u) + 2 + weightedIntegral s u) * N := by
  obtain ⟨B, hB, h⟩ := exists_abs_nonlocalForm_le_young hs Lam A hC hC' hCC'
  refine ⟨B, hB, fun lam Ω K u φ hK hΩ hC'Ω hu hφ h0 N hN h1 h2 ↦ ?_⟩
  set e := √(localEnergySq s C' u) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he2 : e ^ 2 = localEnergySq s C' u := Real.sq_sqrt (localEnergySq_nonneg _ _ _)
  have hW : 0 ≤ weightedIntegral s u := integral_nonneg fun y ↦ by positivity
  have hδ : 0 < N / (1 + e) := by positivity
  refine (h lam Ω K u φ hK hΩ hC'Ω hu hφ h0 _ hδ).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  have h3 : N / (1 + e) * localEnergySq s C' u ≤ e * N := by
    rw [← he2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg he0 hN.le]
  have h4 : (N / (1 + e))⁻¹ * (gagliardoSq s φ + ∫ x, φ x ^ 2) ≤ 2 * (1 + e) * N := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.2 hδ.le)).trans (le_of_eq ?_)
    field_simp
    ring
  have h5 : √(∫ x, φ x ^ 2) ≤ N := by
    rw [← Real.sqrt_sq hN.le]
    exact Real.sqrt_le_sqrt h2
  have h6 := mul_le_mul_of_nonneg_left h5 hW
  linarith

/-- **The uniform bound of the data** of the Dirichlet problem on the energy space. -/
theorem exists_abs_dirichletData_le_mul (hs : s ∈ Ioo (0 : ℝ) 1) (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (Lam A : ℝ) {D : Set E} (hD : IsCompact D)
    (hΩD : closure Ω ⊆ interior D) :
    ∃ B : ℝ, 0 < B ∧ ∀ (lam : ℝ) (Ω' : Set E) (K : E → E → ℝ) (h g : E → ℝ),
      IsNonlocalKernel s lam Lam A K → IsOpen Ω' → D ⊆ Ω' → HasLocalEnergy s Ω' g →
      MemLp h 2 (volume.restrict Ω) → ∀ (v : dirichletSubmodule s Ω) (φ : E → ℝ),
        ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ →
        |(∫ x in Ω, h x * φ x) - nonlocalForm K g φ| ≤
          ((eLpNorm h 2 (volume.restrict Ω)).toReal +
            B * (3 * √(localEnergySq s D g) + 2 + weightedIntegral s g)) * ‖v‖ := by
  obtain ⟨B, hB, hbd⟩ := exists_abs_nonlocalForm_le_mul (d := d) hs.1 Lam A
    hΩb.isCompact_closure hD hΩD
  refine ⟨B, hB, fun lam Ω' K h g hK hΩ' hDΩ hg hh v φ' hv' ↦ ?_⟩
  obtain ⟨hvφ, hφ⟩ := isDirichletTest_indicator hs hΩm v
  set φ := Ω.indicator ((v : GlobalEnergySpace d s) : E → ℝ) with hφdef
  have hφφ' : φ' =ᵐ[volume] φ := hv'.symm.trans hvφ
  have e1 : ∫ x in Ω, h x * φ' x = ∫ x in Ω, h x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hφφ'] with x hx
    rw [hx]
  rw [e1, nonlocalForm_congr_ae_right hφφ', norm_dirichletSubmodule]
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : φ =ᵐ[volume] 0 := hvφ.symm.trans (Lp.coeFn_zero _ _ _ |> ae_restrict_coe_top.1)
    rw [nonlocalForm_congr_ae_right h0, integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_of_ae h0] with x hx
      rw [hx, Pi.zero_apply, mul_zero])]
    simp [nonlocalForm, nonlocalIntegrand]
  have hN : 0 < ‖(v : GlobalEnergySpace d s)‖ := norm_pos_iff.2 fun h ↦ hv (Subtype.ext h)
  have h1 : gagliardoSq s φ ≤ ‖(v : GlobalEnergySpace d s)‖ ^ 2 := by
    rw [← gagliardoSq_congr_ae hvφ]
    exact gagliardoSq_le_norm_sq hs _
  have h2 : ∫ x, φ x ^ 2 ≤ ‖(v : GlobalEnergySpace d s)‖ ^ 2 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_sq_le_norm_sq hs _)
    filter_upwards [hvφ] with x hx
    rw [hx]
  have h3 := hbd lam Ω' K g φ hK hΩ' hDΩ hg
    (hφ.isNonlocalTest hΩb ((hΩD.trans interior_subset).trans hDΩ))
    (fun x hx ↦ hφ.zero x fun h ↦ hx (subset_closure h)) _ hN h1 h2
  have h4 : |∫ x in Ω, h x * φ x| ≤ (eLpNorm h 2 (volume.restrict Ω)).toReal *
      ‖(v : GlobalEnergySpace d s)‖ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hφ.zero x hx, mul_zero]]
    refine abs_integral_mul_le_of_support hh hφ.memLp.aestronglyMeasurable hφ.zero hN.le ?_
    rw [← ENNReal.ofReal_toReal hφ.memLp.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ hN.le)
    rw [toReal_eLpNorm_sq_eq_integral hφ.memLp]
    exact h2
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add h4 h3)

/-- The bound of the data is square integrable in time. -/
theorem HasParabolicEnergy.memLp_dataBound (hg : HasParabolicEnergy s (Icc 0 T) Ω' g)
    (hgw : MemLp (fun t ↦ weightedIntegral s (g t)) 2 (volume.restrict (Icc 0 T)))
    (hh : MemLp (Function.uncurry h) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    {D : Set E} (hD : IsCompact D) (hDΩ : D ⊆ Ω') (B : ℝ) :
    MemLp (fun t ↦ (eLpNorm (h t) 2 (volume.restrict Ω)).toReal +
      B * (3 * √(localEnergySq s D (g t)) + 2 + weightedIntegral s (g t))) 2
      (volume.restrict (Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have h1 : MemLp (fun t ↦ (eLpNorm (h t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Icc 0 T)) := by
    refine (TimeDependent.memLp_sectionLp ENNReal.ofNat_ne_top hh).norm.ae_eq ?_
    filter_upwards [TimeDependent.ae_memLp_prodMk_left ENNReal.ofNat_ne_top hh] with t ht
    rw [TimeDependent.sectionLp_of_memLp ht, Lp.norm_toLp]
    rfl
  have h2 : MemLp (fun t ↦ √(localEnergySq s D (g t))) 2 (volume.restrict (Icc 0 T)) := by
    have h3 := hg.integrableOn_localEnergySq (a := 0) (b := T) hDΩ hD subset_rfl
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable h3.aestronglyMeasurable)).2 ?_
    refine h3.congr (.of_forall fun t ↦ ?_)
    exact (Real.sq_sqrt (localEnergySq_nonneg _ _ _)).symm
  exact h1.add ((((h2.const_mul 3).add (memLp_const 2)).add hgw).const_mul B)

/-- **The data of the Cauchy–Dirichlet problem** as a family of functionals on the energy space:
weakly measurable and bounded by a square integrable function of time. -/
theorem exists_parabolicDirichletFunctional (hs : s ∈ Ioo (0 : ℝ) 1) (hΩb : Bornology.IsBounded Ω)
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hg : HasParabolicEnergy s (Icc 0 T) Ω' g)
    (hgw : MemLp (fun t ↦ weightedIntegral s (g t)) 2 (volume.restrict (Icc 0 T)))
    (hhm : Measurable (Function.uncurry h))
    (hh : MemLp (Function.uncurry h) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω))) :
    ∃ (F : ℝ → dirichletSubmodule s Ω →L[ℝ] ℝ) (m : ℝ → ℝ), (∀ v, Measurable fun t ↦ F t v) ∧
      MemLp m 2 (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v, |F t v| ≤ m t * ‖v‖) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ (v : dirichletSubmodule s Ω) (φ : E → ℝ),
        ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ →
          F t v = (∫ x in Ω, h t x * φ x) - nonlocalForm (K t) (g t) φ := by
  classical
  have hΩm := hΩ.measurableSet
  obtain ⟨D, hD, hΩD, hDΩ⟩ := exists_compact_between hΩb.isCompact_closure hΩ' hcl
  obtain ⟨D', hD', hDD', hD'Ω⟩ := exists_compact_between hD hΩ' hDΩ
  have hcl' : closure Ω ⊆ interior D' := (hΩD.trans interior_subset).trans hDD'
  obtain ⟨B, hB, hbd⟩ := exists_abs_dirichletData_le_mul (d := d) hs hΩb hΩm Lam A hD hΩD
  set P : ℝ → Prop := fun t ↦ IsNonlocalKernel s lam Lam A (K t) ∧
    HasLocalEnergy s (interior D') (g t) ∧ MemLp (h t) 2 (volume.restrict Ω) with hP
  have hPae : ∀ᵐ t ∂volume.restrict (Icc 0 T), P t := by
    filter_upwards [ae_restrict_of_ae hK.kernel, hg.ae_hasLocalEnergy hD'Ω hD' subset_rfl,
      TimeDependent.ae_memLp_prodMk_left ENNReal.ofNat_ne_top hh] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set Z := toMeasurable (volume.restrict (Icc 0 T)) {t | ¬ P t} with hZ
  have hZ0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ Z := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hZ, measure_toMeasurable]
    exact hPae
  have hZP : ∀ t ∉ Z, P t := fun t ht ↦ by
    by_contra h
    exact ht (subset_toMeasurable _ _ h)
  have hex (t : ℝ) (ht : t ∉ Z) := exists_dirichletFunctional hs hΩb hΩm isOpen_interior hcl'
    (hZP t ht).1 (hZP t ht).2.1 (hZP t ht).2.2
  set F : ℝ → dirichletSubmodule s Ω →L[ℝ] ℝ := fun t ↦
    if ht : t ∉ Z then (hex t ht).choose else 0 with hF
  have hFs (t : ℝ) (ht : t ∉ Z) (v : dirichletSubmodule s Ω) (φ : E → ℝ)
      (hv : ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ) :
      F t v = (∫ x in Ω, h t x * φ x) - nonlocalForm (K t) (g t) φ := by
    have h1 : F t = (hex t ht).choose := dite_eq_left ht
    rw [h1]
    exact (hex t ht).choose_spec v φ hv
  refine ⟨F, fun t ↦ (eLpNorm (h t) 2 (volume.restrict Ω)).toReal +
    B * (3 * √(localEnergySq s D (g t)) + 2 + weightedIntegral s (g t)), fun v ↦ ?_, ?_, ?_, ?_⟩
  · have hvm : Measurable ((v : GlobalEnergySpace d s) : E → ℝ) :=
      (Lp.stronglyMeasurable _).measurable
    have h1 : Measurable fun t ↦ (∫ x in Ω, h t x * (v : GlobalEnergySpace d s) x) -
        nonlocalForm (K t) (g t) (v : GlobalEnergySpace d s) := by
      refine Measurable.sub ?_ ?_
      · exact ((hhm.mul (hvm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
          (f := fun p : ℝ × E ↦ h p.1 p.2 * (v : GlobalEnergySpace d s) p.2)).measurable
      · exact (stronglyMeasurable_nonlocalForm hK.measurable hg.measurable
          (φ := fun _ ↦ ((v : GlobalEnergySpace d s) : E → ℝ))
          (hvm.comp measurable_snd)).measurable
    have h2 : (fun t ↦ F t v) = Zᶜ.indicator fun t ↦
        (∫ x in Ω, h t x * (v : GlobalEnergySpace d s) x) -
          nonlocalForm (K t) (g t) (v : GlobalEnergySpace d s) := by
      funext t
      by_cases ht : t ∈ Z
      · have h3 : F t = 0 := dite_eq_right (not_not.2 ht)
        rw [indicator_of_notMem (not_not.2 ht), h3]
        rfl
      · rw [indicator_of_mem ht, hFs t ht v _ EventuallyEq.rfl]
    rw [h2]
    exact h1.indicator (measurableSet_toMeasurable _ _).compl
  · exact hg.memLp_dataBound hgw hh hD hDΩ B
  · filter_upwards [hZ0] with t ht v
    obtain ⟨hKt, hgt, hht⟩ := hZP t ht
    rw [hFs t ht v _ EventuallyEq.rfl]
    exact hbd lam (interior D') (K t) (h t) (g t) hKt isOpen_interior hDD' hgt hht v _
      EventuallyEq.rfl
  · filter_upwards [hZ0] with t ht v φ hv
    exact hFs t ht v φ hv

/-- **Weak solutions of the Cauchy–Dirichlet problem** `∂ₜu + L_{K(t)} u = f` in `(0, T) × Ω`,
`u = g` outside `Ω`, `u(0) = u₀` in `Ω`: the difference `u − g` is a path in the energy space, and
the equation holds for all test functions in the energy space. -/
structure IsParabolicNonlocalDirichletSol (s T : ℝ) (Ω : Set E) (K : ℝ → E → E → ℝ)
    (f g : ℝ → E → ℝ) (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop where
  /-- The difference `u − g` is of parabolic energy on the whole space. -/
  energy : HasParabolicEnergy s (Icc 0 T) univ fun t x ↦ u t x - g t x
  /-- The exterior condition. -/
  exterior : ∀ t, ∀ x ∉ Ω, u t x = g t x
  /-- The initial condition. -/
  initial : u 0 =ᵐ[volume.restrict Ω] u₀
  /-- The equation. -/
  equation : ∀ a b, a ≤ b → Icc a b ⊆ Icc 0 T → ∀ φ, IsDirichletTest s Ω φ →
    (∫ x, u b x * φ x) - (∫ x, u a x * φ x) + (∫ t in a..b, nonlocalForm (K t) (u t) φ) =
      ∫ t in a..b, ∫ x, f t x * φ x

/-- Solutions of the Cauchy–Dirichlet problem are of parabolic energy where the data is. -/
theorem IsParabolicNonlocalDirichletSol.hasParabolicEnergy {u₀ : E → ℝ}
    (hu : IsParabolicNonlocalDirichletSol s T Ω K f g u₀ u)
    (hg : HasParabolicEnergy s (Icc 0 T) Ω' g) : HasParabolicEnergy s (Icc 0 T) Ω' u := by
  simpa only [sub_add_cancel] using (hu.energy.mono subset_rfl (subset_univ _)).add hg

/-- **Solutions of the Cauchy–Dirichlet problem are weak solutions** in `Ω`. -/
theorem IsParabolicNonlocalDirichletSol.isParabolicNonlocalSol {u₀ : E → ℝ}
    (hu : IsParabolicNonlocalDirichletSol s T Ω K f g u₀ u)
    (hg : HasParabolicEnergy s (Icc 0 T) Ω' g) (hΩ : Ω ⊆ Ω') :
    IsParabolicNonlocalSol s (Icc 0 T) Ω K f u :=
  ⟨(hu.hasParabolicEnergy hg).mono subset_rfl hΩ,
    fun a b hab hI φ hφ ↦ hu.equation a b hab hI φ hφ.isDirichletTest⟩

/-- The pairing of a square integrable function with a test function is integrable in time. -/
theorem integrableOn_integral_mul_test
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    {φ : E → ℝ} (hφ : IsDirichletTest s Ω φ) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), Integrable fun x ↦ f t x * φ x) ∧
      IntegrableOn (fun t ↦ ∫ x, f t x * φ x) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have h1 := hf.integrable_mul ((hφ.memLp.restrict Ω).comp_snd (volume.restrict (Icc 0 T)))
  have h0 (t : ℝ) : ∀ x ∉ Ω, f t x * φ x = 0 := fun x hx ↦ by rw [hφ.zero x hx, mul_zero]
  constructor
  · filter_upwards [h1.prod_right_ae] with t ht
    exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra h
      exact hx (h0 t x h)).1 ht
  · refine h1.integral_prod_left.congr (.of_forall fun t ↦ ?_)
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (h0 t)

/-- **Comparison for the Cauchy–Dirichlet problem**: `f₁ ≤ f₂` in `(0, T) × Ω`, `g₁ ≤ g₂` outside
`Ω`, and `u₁(0) ≤ u₂(0)` in `Ω` imply `u₁ ≤ u₂`. -/
theorem IsParabolicNonlocalDirichletSol.ae_le (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hT : 0 ≤ T) (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    {f₁ f₂ g₁ g₂ u₁ u₂ : ℝ → E → ℝ} {v₁ v₂ : E → ℝ}
    (hg₁ : HasParabolicEnergy s (Icc 0 T) Ω' g₁) (hg₂ : HasParabolicEnergy s (Icc 0 T) Ω' g₂)
    (hf₁ : MemLp (Function.uncurry f₁) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    (hf₂ : MemLp (Function.uncurry f₂) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    (h₁ : IsParabolicNonlocalDirichletSol s T Ω K f₁ g₁ v₁ u₁)
    (h₂ : IsParabolicNonlocalDirichletSol s T Ω K f₂ g₂ v₂ u₂)
    (hf : ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod (volume.restrict Ω), f₁ p.1 p.2 ≤ f₂ p.1 p.2)
    (hg : ∀ t ∈ Icc 0 T, ∀ x ∉ Ω, g₁ t x ≤ g₂ t x) (hv : v₁ ≤ᵐ[volume.restrict Ω] v₂) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x : E, u₁ t x ≤ u₂ t x := by
  have hu₁ := h₁.hasParabolicEnergy hg₁
  have hu₂ := h₂.hasParabolicEnergy hg₂
  have hw : HasParabolicEnergy s (Icc 0 T) Ω' fun t x ↦ u₁ t x - u₂ t x := by
    simpa only [sub_eq_add_neg] using hu₁.add hu₂.neg
  obtain ⟨D, hD, hΩD, hDΩ⟩ := exists_compact_between hΩ.isCompact_closure hΩ' hcl
  have hmain := hw.ae_nonpos hd hs.1 hs.2 hK hΩ hΩ' hcl (fun t ht x hx ↦ by
    rw [h₁.exterior t x hx, h₂.exterior t x hx]
    exact sub_nonpos.2 (hg t ht x hx)) (by
    filter_upwards [(ae_restrict_iff' hΩm).1 h₁.initial, (ae_restrict_iff' hΩm).1 h₂.initial,
      (ae_restrict_iff' hΩm).1 hv] with x h3 h4 h5
    by_cases hx : x ∈ Ω
    · rw [h3 hx, h4 hx]
      exact sub_nonpos.2 (h5 hx)
    · rw [h₁.exterior 0 x hx, h₂.exterior 0 x hx]
      exact sub_nonpos.2 (hg 0 (left_mem_Icc.2 hT) x hx)) ?_
  · exact fun t ht ↦ (hmain t ht).mono fun x hx ↦ sub_nonpos.1 hx
  intro a b hab hI φ hφ hφ0
  have hφ' := hφ.isNonlocalTest hΩ hcl
  have hle : volume.restrict (Icc a b) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono hI le_rfl
  have hsplit {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ x, (u₁ t x - u₂ t x) * φ x =
      (∫ x, u₁ t x * φ x) - ∫ x, u₂ t x * φ x := by
    simp only [sub_mul]
    exact integral_sub (hu₁.integrable_mul hφ' ht) (hu₂.integrable_mul hφ' ht)
  have hform {w : ℝ → E → ℝ} (hw : HasParabolicEnergy s (Icc 0 T) Ω' w) :
      IntervalIntegrable (fun t ↦ nonlocalForm (K t) (w t) φ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (hw.integrableOn_nonlocalForm hs.1 hK hΩ' hφ' hI)
  have hadd : (∫ t in a..b, nonlocalForm (K t) (fun x ↦ u₁ t x - u₂ t x) φ) =
      (∫ t in a..b, nonlocalForm (K t) (u₁ t) φ) - ∫ t in a..b, nonlocalForm (K t) (u₂ t) φ := by
    rw [← intervalIntegral.integral_sub (hform hu₁) (hform hu₂)]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hK.kernel, hw.ae_hasLocalEnergy hDΩ hD hI,
      hu₂.ae_hasLocalEnergy hDΩ hD hI] with t hKt h3 h4
    have h5 := h3.nonlocalForm_add_left hs.1 hKt h4 isOpen_interior (hφ.isNonlocalTest hΩ hΩD)
    have h6 : (fun x ↦ u₁ t x - u₂ t x) + u₂ t = u₁ t := by
      funext x
      simp only [Pi.add_apply, sub_add_cancel]
    rw [h6] at h5
    linarith
  obtain ⟨i1, j1⟩ := integrableOn_integral_mul_test hf₁ hφ
  obtain ⟨i2, j2⟩ := integrableOn_integral_mul_test hf₂ hφ
  have hrhs : (∫ t in a..b, ∫ x, f₁ t x * φ x) ≤ ∫ t in a..b, ∫ x, f₂ t x * φ x := by
    refine intervalIntegral.integral_mono_ae_restrict hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (j1.mono_set hI))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (j2.mono_set hI)) ?_
    filter_upwards [ae_mono hle i1, ae_mono hle i2, ae_mono hle (Measure.ae_ae_of_ae_prod hf)]
      with t h3 h4 h5
    refine integral_mono_ae h3 h4 ?_
    filter_upwards [(ae_restrict_iff' hΩm).1 h5] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact mul_le_mul_of_nonneg_right (hx hxΩ) (hφ0 x)
    · simp only [hφ.zero x hxΩ, mul_zero, le_refl]
  have e1 := h₁.equation a b hab hI φ hφ
  have e2 := h₂.equation a b hab hI φ hφ
  rw [hsplit (hI (left_mem_Icc.2 hab)), hsplit (hI (right_mem_Icc.2 hab)), hadd]
  linarith

/-- **Uniqueness for the Cauchy–Dirichlet problem**. -/
theorem IsParabolicNonlocalDirichletSol.ae_eq (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hT : 0 ≤ T) (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω') {u₁ u₂ : ℝ → E → ℝ}
    {u₀ : E → ℝ} (hg : HasParabolicEnergy s (Icc 0 T) Ω' g)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    (h₁ : IsParabolicNonlocalDirichletSol s T Ω K f g u₀ u₁)
    (h₂ : IsParabolicNonlocalDirichletSol s T Ω K f g u₀ u₂) :
    ∀ t ∈ Icc 0 T, u₁ t =ᵐ[volume] u₂ t := by
  intro t ht
  filter_upwards [h₁.ae_le hd hs hT hK hΩ hΩm hΩ' hcl hg hg hf hf h₂ (.of_forall fun _ ↦ le_rfl)
      (fun _ _ _ _ ↦ le_rfl) .rfl t ht,
    h₂.ae_le hd hs hT hK hΩ hΩm hΩ' hcl hg hg hf hf h₁ (.of_forall fun _ ↦ le_rfl)
      (fun _ _ _ _ ↦ le_rfl) .rfl t ht] with x h3 h4
  exact le_antisymm h3 h4

/-- The form vanishes if the second argument does. -/
theorem nonlocalForm_zero_right (K : E → E → ℝ) (u : E → ℝ) :
    nonlocalForm K u (fun _ ↦ 0) = 0 := by
  simp [nonlocalForm, nonlocalIntegrand]

/-- **Existence for the Cauchy–Dirichlet problem**: let `Ω` be bounded and open, `Ω'` an open set
containing the closure of `Ω`, and let the exterior data `g` be of parabolic energy on
`[0, T] × Ω'`, with `∫ |g(t, y)| (1 + |y|)^{−d−2s} dy` square integrable in time and with
`∂ₜg = g' ∈ L²((0, T) × Ω)`. For every `f ∈ L²((0, T) × Ω)` and `u₀ ∈ L²(Ω)` there is a weak
solution. -/
theorem exists_isParabolicNonlocalDirichletSol (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1) (hT : 0 < T)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω') (hg : HasParabolicEnergy s (Icc 0 T) Ω' g)
    (hgw : MemLp (fun t ↦ weightedIntegral s (g t)) 2 (volume.restrict (Icc 0 T)))
    {g' : ℝ → E → ℝ}
    (hg'2 : MemLp (Function.uncurry g') 2
      ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    (hg' : ∀ a b, a ≤ b → Icc a b ⊆ Icc 0 T → ∀ φ, IsDirichletTest s Ω φ →
      (∫ x, g b x * φ x) - (∫ x, g a x * φ x) = ∫ t in a..b, ∫ x, g' t x * φ x)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω)))
    {u₀ : E → ℝ} (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) :
    ∃ u : ℝ → E → ℝ, IsParabolicNonlocalDirichletSol s T Ω K f g u₀ u := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · refine ⟨g, ?_, fun _ _ _ ↦ rfl, by simp [EventuallyEq], fun a b _ _ φ hφ ↦ ?_⟩
    · simpa only [sub_self] using hasParabolicEnergy_time hs.1 (Icc 0 T) univ (P := fun _ ↦ 0)
        continuous_const
    · have h0 : φ = fun _ ↦ 0 := funext fun x ↦ hφ.zero x (notMem_empty x)
      simp only [h0, nonlocalForm_zero_right, mul_zero, integral_zero,
        intervalIntegral.integral_zero, sub_zero, add_zero]
  have hdiff := hf.sub hg'2
  set h₀ : ℝ × E → ℝ := hdiff.aestronglyMeasurable.mk _ with hh₀
  have hae : Function.uncurry f - Function.uncurry g' =ᵐ[(volume.restrict (Icc 0 T)).prod
    (volume.restrict Ω)] h₀ := hdiff.aestronglyMeasurable.ae_eq_mk
  have hh₀m : Measurable (Function.uncurry fun t x ↦ h₀ (t, x)) :=
    hdiff.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  obtain ⟨F, m, hFm, hm, hFb, hF⟩ := exists_parabolicDirichletFunctional (h := fun t x ↦ h₀ (t, x))
    hs hΩb hΩ hΩ' hcl hK hg hgw hh₀m (hdiff.ae_eq hae)
  have hg0 : MemLp (g 0) 2 (volume.restrict Ω) :=
    (hg.memLp _ hcl hΩb.isCompact_closure 0 (left_mem_Icc.2 hT.le)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  obtain ⟨w, hw, hw0, hwi, heq⟩ := exists_hasParabolicEnergy_of_source hd hs hΩ hne hT hK hFm hm hFb
    ((hu₀.sub hg0).toLp _)
  have hw' := hw.mono (Ω' := Ω') subset_rfl (subset_univ _)
  obtain ⟨D, hD, hΩD, hDΩ⟩ := exists_compact_between hΩb.isCompact_closure hΩ' hcl
  refine ⟨fun t x ↦ w t x + g t x, by simpa only [add_sub_cancel_right] using hw,
    fun t x hx ↦ by rw [hw0 t x hx, zero_add], ?_, fun a b hab hI φ hφ ↦ ?_⟩
  · filter_upwards [hwi, (hu₀.sub hg0).coeFn_toLp] with x h1 h2
    rw [h1, h2, Pi.sub_apply, sub_add_cancel]
  have hφ' := hφ.isNonlocalTest hΩb hcl
  obtain ⟨v, hv⟩ := hφ.exists_coe_ae_eq hs hΩ.measurableSet
  obtain ⟨h1, h2, h3⟩ := heq a b hab hI φ v hφ.zero hv
  have hle : volume.restrict (Icc a b) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono hI le_rfl
  have hsplit {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ x, (w t x + g t x) * φ x =
      (∫ x, w t x * φ x) + ∫ x, g t x * φ x := by
    simp only [add_mul]
    exact integral_add (hw'.integrable_mul hφ' ht) (hg.integrable_mul hφ' ht)
  have hgi : IntervalIntegrable (fun t ↦ nonlocalForm (K t) (g t) φ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (hg.integrableOn_nonlocalForm hs.1 hK hΩ' hφ' hI)
  have hadd : (∫ t in a..b, nonlocalForm (K t) (fun x ↦ w t x + g t x) φ) =
      (∫ t in a..b, nonlocalForm (K t) (w t) φ) + ∫ t in a..b, nonlocalForm (K t) (g t) φ := by
    rw [← intervalIntegral.integral_add h2 hgi]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hK.kernel, hw'.ae_hasLocalEnergy hDΩ hD hI,
      hg.ae_hasLocalEnergy hDΩ hD hI] with t hKt h3 h4
    exact h3.nonlocalForm_add_left hs.1 hKt h4 isOpen_interior (hφ.isNonlocalTest hΩb hΩD)
  obtain ⟨i1, j1⟩ := integrableOn_integral_mul_test hf hφ
  obtain ⟨i2, j2⟩ := integrableOn_integral_mul_test hg'2 hφ
  have k1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (j1.mono_set hI)
  have k2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (j2.mono_set hI)
  have hFe : (∫ t in a..b, F t v) = (∫ t in a..b, ∫ x, f t x * φ x) -
      (∫ t in a..b, ∫ x, g' t x * φ x) - ∫ t in a..b, nonlocalForm (K t) (g t) φ := by
    rw [← intervalIntegral.integral_sub k1 k2, ← intervalIntegral.integral_sub (k1.sub k2) hgi]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_mono hle hF, ae_mono hle i1, ae_mono hle i2,
      ae_mono hle (Measure.ae_ae_of_ae_prod hae)] with t h4 h5 h6 h7
    rw [h4 v φ hv, ← integral_sub h5 h6]
    congr 1
    rw [setIntegral_congr_ae₀ hΩ.measurableSet.nullMeasurableSet
      ((ae_restrict_iff' hΩ.measurableSet).1 (h7.mono fun x hx ↦
        show h₀ (t, x) * φ x = f t x * φ x - g' t x * φ x by
          rw [← hx, ← sub_mul]; rfl))]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [hφ.zero x hx, mul_zero, mul_zero, sub_zero]
  have h4 := hg' a b hab hI φ hφ
  rw [hsplit (hI (left_mem_Icc.2 hab)), hsplit (hI (right_mem_Icc.2 hab)), hadd]
  linarith

end EllipticRegularity
