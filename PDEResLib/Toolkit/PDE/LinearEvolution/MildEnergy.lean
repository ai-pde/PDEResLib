import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Mild solutions of dissipative evolution equations are weak solutions with an energy identity

Let `S` be a contraction semigroup on a complex Hilbert space `H` with generator `A`, and let
`D : H →ₗ.[ℂ] K` be a closed operator into a Hilbert space `K` that measures the dissipation of
`A`: `D(A) ⊆ D(D)` and `re ⟪A x, x⟫ = -‖D x‖²` (`C0Semigroup.HasDissipation`). This is the
setting of a Gårding-form problem `∂ₜ u = A u + F` whose operator generates a `C₀`-semigroup
(for example `A = -D†D + B` with `B` skew), written in semigroup form.

For forcing `F ∈ L¹(0, T; H)` the mild (Duhamel) solution `u = ∫₀ᵗ S(t − r) F(r) dr` then
satisfies:

* `D u ∈ L²(0, T; K)` with `‖D u‖_{L²} ≤ ‖F‖_{L¹}` and the **energy identity**
  `‖u(T)‖²/2 + ∫₀ᵀ ‖D u‖² = ∫₀ᵀ re ⟪F, u⟫`;
* the **weak equation**: for every test `φ ∈ H` whose pairing with `A` is represented as
  `⟪φ, A x⟫ = -⟪ψ, D x⟫ - ⟪χ, x⟫` on `D(A)`,
  `⟪φ, u(T)⟫ = ∫₀ᵀ (-⟪ψ, D u⟫ - ⟪χ, u⟫ + ⟪φ, F⟫)`.

The proof is the classical one for smooth forcing (`C0Semigroup.mild_classical`) followed by
density of Schwartz functions in `L¹(0, T; H)` and closedness of `D`.

The exponential weight `e^{λt} u` is the mild solution with forcing `e^{λt}(F + λ u)`
(`C0Semigroup.exp_smul_mild`), which gives the weighted bound
`‖e^{λt} D u‖²_{L²} ≤ ∫ ‖e^{λt} F‖²/2 + (λ + 1/2) ‖e^{λt} u‖²`
(`C0Semigroup.HasDissipation.exists_weighted_dissipation`).

## Main results

* `C0Semigroup.HasDissipation.exists_mild_dissipation`;
* `C0Semigroup.exp_smul_mild`;
* `C0Semigroup.HasDissipation.exists_weighted_dissipation`.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace SchwartzMap

noncomputable section

namespace C0Semigroup

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `D` measures the dissipation of the generator of `S`: `D(A) ⊆ D(D)`,
`re ⟪A x, x⟫ = -‖D x‖²` on `D(A)`, and `D` is closed. -/
structure HasDissipation (S : C0Semigroup ℂ H) (D : H →ₗ.[ℂ] K) : Prop where
  /-- The domain of the generator lies in the domain of `D`. -/
  domain_le : S.generator.domain ≤ D.domain
  /-- The dissipation identity `re ⟪A x, x⟫ = -‖D x‖²`. -/
  re_inner_generator : ∀ x : S.generator.domain,
    RCLike.re ⟪S.generator x, (x : H)⟫_ℂ = -‖D ⟨x, domain_le x.property⟩‖ ^ 2
  /-- The operator `D` is closed. -/
  isClosed : D.IsClosed

namespace HasDissipation

variable {S : C0Semigroup ℂ H} {D : H →ₗ.[ℂ] K} (hD : HasDissipation S D)
include hD

/-! ### Smooth forcing -/

omit [CompleteSpace K] in
/-- The energy identity in differential form for smooth forcing and data in the domain. -/
private theorem hasDerivAt_energy (x : S.generator.domain) {F : ℝ → H} (hF : ContDiff ℝ 1 F)
    {t : ℝ} (ht : 0 < t) :
    ∃ hu : S.mild x F t ∈ S.generator.domain,
      HasDerivAt (fun r ↦ ‖S.mild x F r‖ ^ 2 / 2)
        (-‖D ⟨_, hD.domain_le hu⟩‖ ^ 2 + RCLike.re ⟪F t, S.mild x F t⟫_ℂ) t := by
  obtain ⟨hU, hDeriv⟩ := S.mild_classical x hF ht.le
  have hd := hDeriv.hasDerivAt (Ici_mem_nhds ht)
  let := InnerProductSpace.rclikeToReal ℂ H
  have hE := hd.norm_sq.div_const 2
  have hR := hD.re_inner_generator ⟨_, hU⟩
  refine ⟨hU, hE.congr_deriv ?_⟩
  rw [real_inner_comm, real_inner_eq_re_inner ℂ, inner_add_left, _root_.map_add, hR]
  ring

omit [CompleteSpace K] in
/-- The energy identity in integrated form for smooth forcing and data in the domain. -/
private theorem integrated_energy (x : S.generator.domain) {F : ℝ → H} (hF : ContDiff ℝ 1 F)
    {T : ℝ} (hT : 0 < T) :
    ∃ d : ℝ → ℝ, IntegrableOn d (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, ∃ hu : S.mild x F t ∈ S.generator.domain,
        d t = ‖D ⟨_, hD.domain_le hu⟩‖ ^ 2) ∧
      ‖S.mild x F T‖ ^ 2 / 2 + (∫ t in (0 : ℝ)..T, d t) =
        ‖(x : H)‖ ^ 2 / 2 + ∫ t in (0 : ℝ)..T, RCLike.re ⟪F t, S.mild x F t⟫_ℂ := by
  classical
  let u := S.mild x F
  let P (t : ℝ) := RCLike.re ⟪F t, u t⟫_ℂ
  let N (t : ℝ) := ‖u t‖ ^ 2 / 2
  let E (t : ℝ) := (∫ r in (0 : ℝ)..t, P r) - N t
  let d (t : ℝ) :=
    if hu : u t ∈ S.generator.domain then ‖D ⟨_, hD.domain_le hu⟩‖ ^ 2 else 0
  have hu : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn x
  have hP : ContinuousOn P (Icc 0 T) :=
    RCLike.continuous_re.comp_continuousOn (hF.continuous.continuousOn.inner hu)
  have hPi : IntervalIntegrable P volume 0 T := hP.intervalIntegrable_of_Icc hT.le
  have hPc : ContinuousOn (fun t ↦ ∫ r in (0 : ℝ)..t, P r) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval' hPi (left_mem_uIcc (a := 0) (b := T))
  have hEc : ContinuousOn E (Icc 0 T) := hPc.sub (hu.norm.pow 2 |>.div_const 2)
  have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E (d t) t := by
    intro t ht
    obtain ⟨hut, hNd⟩ := hD.hasDerivAt_energy x hF ht.1
    have hPcont : ContinuousAt P t := hP.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hPt : IntervalIntegrable P volume 0 t :=
      hPi.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le, ht.2.le⟩))
    have hPd := intervalIntegral.integral_hasDerivAt_right hPt
      ((hP.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hPcont
    have hh := hPd.sub hNd
    refine hh.congr_deriv ?_
    rw [show d t = ‖D ⟨_, hD.domain_le hut⟩‖ ^ 2 from dite_eq_left hut]
    ring
  have hdn (t : ℝ) : 0 ≤ d t := by unfold d; split <;> positivity
  have hdi := intervalIntegral.integrableOn_deriv_of_nonneg hEc hEd (fun t _ ↦ hdn t)
  have hInt : IntervalIntegrable d volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hdi
  refine ⟨d, hdi.mono_set Ioo_subset_Ioc_self, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨hut, _⟩ := S.mild_classical x hF ht.1.le
    exact ⟨hut, dite_eq_left hut⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hEc hEd hInt
  have hu0 : u 0 = (x : H) := by simp [u, C0Semigroup.mild]
  change (∫ t in (0 : ℝ)..T, d t) = (∫ t in (0 : ℝ)..T, P t) - N T -
    ((∫ t in (0 : ℝ)..(0 : ℝ), P t) - ‖u 0‖ ^ 2 / 2) at hFTC
  rw [hu0, intervalIntegral.integral_same] at hFTC
  change N T + (∫ t in (0 : ℝ)..T, d t) = ‖(x : H)‖ ^ 2 / 2 + ∫ t in (0 : ℝ)..T, P t
  linarith

/-- `D` on the graph of the generator, a contraction for the graph norm. -/
private def graphDissipation : S.generator.graph →L[ℂ] K := by
  let A := S.generator
  let q (z : A.graph) : A.domain := ⟨z.val.1, LinearPMap.mem_domain_of_mem_graph z.property⟩
  let i : A.graph →ₗ[ℂ] D.domain :=
    { toFun := fun z ↦ ⟨(q z : H), hD.domain_le (q z).property⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  apply (D.toFun.comp i).mkContinuous 1
  intro z
  have hA : A (q z) = z.val.2 := by
    obtain ⟨w, h₁, h₂⟩ := (LinearPMap.mem_graph_iff A).1 z.property
    exact (congrArg A (Subtype.ext h₁.symm)).trans h₂
  let b := ‖D (i z)‖
  have he : b ^ 2 = -RCLike.re ⟪z.val.2, z.val.1⟫_ℂ := by
    have hr := hD.re_inner_generator (q z)
    rw [hA] at hr
    change RCLike.re ⟪z.val.2, z.val.1⟫_ℂ = -b ^ 2 at hr
    linarith
  have hb : b ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [he]
    refine ((neg_le_abs _).trans (RCLike.abs_re_le_norm _)).trans
      ((norm_inner_le_norm _ _).trans ?_)
    change ‖z.val.2‖ * ‖z.val.1‖ ≤ max ‖z.val.1‖ ‖z.val.2‖ ^ 2
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_right _ _))
  exact (one_mul ‖z‖).symm ▸ le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hb

omit [CompleteSpace K] in
/-- For smooth forcing, `D u` is square integrable in time and the energy identity holds. -/
private theorem exists_memLp_smooth (x : S.generator.domain) {F : ℝ → H}
    (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T) :
    ∃ g : ℝ → K, MemLp g 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 T, ∃ hu : S.mild x F t ∈ S.generator.domain,
        g t = D ⟨_, hD.domain_le hu⟩) ∧
      ‖S.mild x F T‖ ^ 2 / 2 + (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) =
        ‖(x : H)‖ ^ 2 / 2 + ∫ t in (0 : ℝ)..T, RCLike.re ⟪F t, S.mild x F t⟫_ℂ := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let A := S.generator
  let u := S.mild x F
  let y (t : ℝ) := (u t, deriv u t - F t)
  let I := Ioo (0 : ℝ) T
  have hy (t : ℝ) (ht : t ∈ I) : y t ∈ A.graph := by
    obtain ⟨hu, hderiv⟩ := S.mild_classical x hF ht.1.le
    have hd := (hderiv.hasDerivAt (Ici_mem_nhds ht.1)).deriv
    change (u t, deriv u t - F t) ∈ A.graph
    rw [hd, add_sub_cancel_right]
    exact A.mem_graph ⟨_, hu⟩
  let z (t : ℝ) : A.graph := if h : t ∈ I then ⟨y t, hy t h⟩ else 0
  have hz : AEStronglyMeasurable z ν := by
    apply Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
    refine (((S.continuousOn_mild hF.continuous.continuousOn x).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).prodMk
      ((aestronglyMeasurable_deriv u ν).sub hF.continuous.aestronglyMeasurable) |>.congr ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      change y t = (z t : H × H)
      rw [show z t = ⟨y t, hy t ht⟩ from dite_eq_left ht]
  let L := hD.graphDissipation
  let g (t : ℝ) := L (z t)
  have hg : ∀ t ∈ I, ∃ hu : u t ∈ A.domain, g t = D ⟨_, hD.domain_le hu⟩ := by
    intro t ht
    refine ⟨LinearPMap.mem_domain_of_mem_graph (hy t ht), ?_⟩
    change L (z t) = _
    rw [show z t = ⟨y t, hy t ht⟩ from dite_eq_left ht]
    rfl
  obtain ⟨d, hd, hDd, hE⟩ := hD.integrated_energy x hF hT
  have hEq : d =ᵐ[ν] fun t ↦ ‖g t‖ ^ 2 := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    obtain ⟨_, he⟩ := hDd t ht
    obtain ⟨_, hg'⟩ := hg t ht
    change d t = ‖g t‖ ^ 2
    rw [he, hg']
  refine ⟨g, (memLp_two_iff_integrable_sq_norm (L.continuous.comp_aestronglyMeasurable hz)).2
    (hd.congr hEq), hg, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hE ⊢
  rw [← integral_congr_ae hEq]
  exact hE

omit [CompleteSpace K] in
/-- The equation tested against `φ`, in integrated form, for smooth forcing. -/
private theorem tested_primitive_smooth (x : S.generator.domain) {F : ℝ → H}
    (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T) {g : ℝ → K}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hgr : ∀ t ∈ Ioo 0 T, (S.mild x F t, g t) ∈ D.graph) {φ χ : H} {ψ : K}
    (hφ : ∀ y : S.generator.domain,
      ⟪φ, S.generator y⟫_ℂ = -⟪ψ, D ⟨y, hD.domain_le y.property⟩⟫_ℂ - ⟪χ, (y : H)⟫_ℂ) :
    ⟪φ, S.mild x F T⟫_ℂ = ⟪φ, (x : H)⟫_ℂ +
      ∫ t in (0 : ℝ)..T, -⟪ψ, g t⟫_ℂ - ⟪χ, S.mild x F t⟫_ℂ + ⟪φ, F t⟫_ℂ := by
  let u := S.mild x F
  let U (t : ℝ) := ⟪φ, u t⟫_ℂ
  let Dd (t : ℝ) := -⟪ψ, g t⟫_ℂ - ⟪χ, u t⟫_ℂ + ⟪φ, F t⟫_ℂ
  have hu : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn x
  have hU : ContinuousOn U (Icc 0 T) := continuousOn_const.inner hu
  have hDer : ∀ t ∈ Ioo 0 T, HasDerivAt U (Dd t) t := by
    intro t ht
    obtain ⟨hx, hDeriv⟩ := S.mild_classical x hF ht.1.le
    have hd := hDeriv.hasDerivAt (Ici_mem_nhds ht.1)
    let M := (innerSL ℂ φ).restrictScalars ℝ
    refine (M.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    obtain ⟨u', hu', hg'⟩ := (LinearPMap.mem_graph_iff _).1 (hgr t ht)
    have he : u' = ⟨u t, hD.domain_le hx⟩ := Subtype.ext hu'
    have hEq : g t = D ⟨u t, hD.domain_le hx⟩ := hg'.symm.trans (congrArg _ he)
    change ⟪φ, S.generator ⟨u t, hx⟩ + F t⟫_ℂ = Dd t
    rw [inner_add_right, hφ ⟨u t, hx⟩]
    simp only [Dd, hEq, u]
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hgI : Integrable g μ := hg.integrable (by norm_num)
  have hI₁ : IntegrableOn (fun t ↦ ⟪ψ, g t⟫_ℂ) (Ioo 0 T) :=
    ((innerSL ℂ ψ).restrictScalars ℝ).integrable_comp hgI
  have hc₂ : ContinuousOn (fun t ↦ ⟪χ, u t⟫_ℂ) (Icc 0 T) := continuousOn_const.inner hu
  have hI₂ : IntegrableOn (fun t ↦ ⟪χ, u t⟫_ℂ) (Ioo 0 T) :=
    hc₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc₃ : ContinuousOn (fun t ↦ ⟪φ, F t⟫_ℂ) (Icc 0 T) :=
    continuousOn_const.inner hF.continuous.continuousOn
  have hI₃ : IntegrableOn (fun t ↦ ⟪φ, F t⟫_ℂ) (Ioo 0 T) :=
    hc₃.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI : IntervalIntegrable Dd volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 ((hI₁.neg.sub hI₂).add hI₃)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hU hDer hI
  have hu₀ : u 0 = (x : H) := by simp [u, C0Semigroup.mild]
  have hU₀ : U 0 = ⟪φ, (x : H)⟫_ℂ := congrArg (fun v ↦ ⟪φ, v⟫_ℂ) hu₀
  change U T = ⟪φ, (x : H)⟫_ℂ + ∫ t in (0 : ℝ)..T, Dd t
  rw [← hU₀, hFTC]
  abel

end HasDissipation

/-! ### Integrable forcing -/

section Forcing

variable (S : C0Semigroup ℂ H)

/-- The integrand of the Duhamel term is integrable for integrable forcing. -/
private theorem intervalIntegrable_forcing (hS : S.IsBound 1 0)
    {T t : ℝ} {F : ℝ → H} (hF : IntegrableOn F (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r ↦ S (t - r) (F r)) volume 0 t := by
  let S₀ (q : ℝ) := (S (max q 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × H ↦ S₀ p.1 p.2 := by
    refine S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) ?_
    exact fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (q : ℝ) : ‖S₀ q‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max q 0) (le_max_right q 0)
  have hFC : IntegrableOn F (Icc 0 T) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hInt := Duhamel.TimeDependent.intervalIntegrable_forcing_integrand S₀ hSc hS₀ hFC ht
  refine hInt.congr fun r hr ↦ ?_
  have hr' : r ∈ Icc 0 t := by simpa only [uIcc_of_le ht.1] using uIoc_subset_uIcc hr
  change S (max (t - r) 0) (F r) = _
  rw [max_eq_left (sub_nonneg.mpr hr'.2)]

omit [CompleteSpace H] in
/-- The Duhamel term is bounded by the `L¹` norm of the forcing. -/
private theorem norm_mild_zero_le (hS : S.IsBound 1 0)
    {T t : ℝ} {F : ℝ → H} (hF : IntegrableOn F (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    ‖S.mild 0 F t‖ ≤ ∫ r in Ioo 0 T, ‖F r‖ := by
  have hFt := hF.mono_set (Ioo_subset_Ioo_right ht.2)
  rw [C0Semigroup.mild, _root_.map_zero, zero_add, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_of_norm_le hFt.norm ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    have h : ‖S (t - r)‖ ≤ 1 := by
      simpa using hS (t - r) (sub_nonneg.mpr hr.2.le)
    exact ((S (t - r)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg (F r))).trans_eq (one_mul _))
  · exact setIntegral_mono_set hF.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall (Ioo_subset_Ioo_right ht.2))

/-- The Duhamel term is compatible with differences of the forcing. -/
private theorem mild_zero_sub (hS : S.IsBound 1 0)
    {T t : ℝ} {F G : ℝ → H} (hF : IntegrableOn F (Ioo 0 T)) (hG : IntegrableOn G (Ioo 0 T))
    (ht : t ∈ Icc 0 T) :
    S.mild 0 (fun r ↦ F r - G r) t = S.mild 0 F t - S.mild 0 G t := by
  simp only [C0Semigroup.mild, _root_.map_zero, zero_add, _root_.map_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_forcing S hS hF ht)
    (intervalIntegrable_forcing S hS hG ht)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The `L¹` distance of two functions is the distance of their classes. -/
private theorem integral_norm_sub_eq {μ : Measure ℝ} {F G : ℝ → H}
    (hF : Integrable F μ) (hG : Integrable G μ) :
    (∫ r, ‖F r - G r‖ ∂μ) = ‖hF.toL1 F - hG.toL1 G‖ := by
  have hsub : Integrable (fun r ↦ F r - G r) μ := hF.sub hG
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    integral_norm_eq_lintegral_eNorm hsub.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  have h := (Lp.coeFn_sub (hF.toL1 F) (hG.toL1 G)).trans
    (hF.coeFn_toL1.sub hG.coeFn_toL1)
  exact h.symm.mono fun _ he ↦ congrArg eNorm he

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The norm of the class in `L¹` is the integral of the norm. -/
private theorem norm_toL1_eq {μ : Measure ℝ} {F : ℝ → H} (hF : Integrable F μ) :
    ‖hF.toL1 F‖ = ∫ r, ‖F r‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_congr_ae hF.coeFn_toL1,
    eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hF.aestronglyMeasurable]

/-- Uniform convergence passes to the integrals against a continuous linear functional. -/
private theorem tendsto_integral_clm_of_uniform_diff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (L : E →L[ℂ] ℂ) {u : ℝ → E} {U : ℕ → ℝ → E}
    (hu : Integrable u μ) (hU : ∀ j, Integrable (U j) μ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ j, ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j) :
    Tendsto (fun j ↦ ∫ t, L (U j t) ∂μ) atTop (𝓝 (∫ t, L (u t) ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun j ↦ (μ Set.univ).toReal * (‖L‖ * b j))
    (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
  · rw [← integral_sub (L.integrable_comp (hU j)) (L.integrable_comp hu)]
    refine (norm_integral_le_of_norm_le (integrable_const (‖L‖ * b j)) ?_).trans_eq ?_
    · exact (hd j).mono fun t ht ↦ by
        rw [← _root_.map_sub]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    · rw [integral_const]
      rfl
  · simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hb)

/-- Convergence in `L²` passes to the integrals against a continuous linear functional. -/
private theorem tendsto_integral_clm_of_lpTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure ℝ}
    [IsFiniteMeasure μ] (C : E →L[ℂ] ℂ) {v : Lp E 2 μ} {vSeq : ℕ → Lp E 2 μ}
    (hv : Tendsto vSeq atTop (𝓝 v)) {f : ℕ → ℝ → E}
    (hf : ∀ j, (vSeq j : ℝ → E) =ᵐ[μ] f j) :
    Tendsto (fun j ↦ ∫ t, C (f j t) ∂μ) atTop (𝓝 (∫ t, C (v t) ∂μ)) := by
  let c : Lp ℂ 2 μ := (memLp_const (μ := μ) (1 : ℂ)).toLp (fun _ ↦ 1)
  let J : Lp E 2 μ →L[ℂ] E := (ContinuousLinearMap.lsmul ℂ (E := E) ℂ).lpPairing μ 2 2 c
  have hJ (g : Lp E 2 μ) : J g = ∫ t, g t ∂μ := by
    rw [show J g = _ from ContinuousLinearMap.lpPairing_eq_integral ..]
    have hc : (c : ℝ → ℂ) =ᵐ[μ] fun _ ↦ 1 := (memLp_const (μ := μ) (1 : ℂ)).coeFn_toLp
    exact integral_congr_ae (hc.mono fun t ht ↦ by
      change c t • g t = g t
      rw [ht, one_smul])
  have hC (g : Lp E 2 μ) : (C.comp J) g = ∫ t, C (g t) ∂μ := by
    rw [ContinuousLinearMap.comp_apply, hJ, C.integral_comp_comm
      ((Lp.memLp g).integrable (by norm_num))]
  have h := ((C.comp J).continuous.tendsto v).comp hv
  rw [hC] at h
  refine h.congr fun j ↦ ?_
  rw [Function.comp_apply, hC]
  exact integral_congr_ae ((hf j).mono fun _ he ↦ congrArg C he)

/-- Convergence in `L¹` passes to the integrals against a continuous linear functional. -/
private theorem tendsto_integral_clm_of_lpOne {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure ℝ}
    (C : E →L[ℂ] ℂ) {v : Lp E 1 μ} {vSeq : ℕ → Lp E 1 μ}
    (hv : Tendsto vSeq atTop (𝓝 v)) {f : ℕ → ℝ → E} {g : ℝ → E}
    (hf : ∀ j, (vSeq j : ℝ → E) =ᵐ[μ] f j) (hg : (v : ℝ → E) =ᵐ[μ] g) :
    Tendsto (fun j ↦ ∫ t, C (f j t) ∂μ) atTop (𝓝 (∫ t, C (g t) ∂μ)) := by
  let J := MeasureTheory.L1.integralCLM' (α := ℝ) (E := E) (μ := μ) ℂ
  have hC (p : Lp E 1 μ) : (C.comp J) p = ∫ t, C (p t) ∂μ := by
    rw [ContinuousLinearMap.comp_apply, show J p = ∫ t, p t ∂μ by
      calc
        J p = MeasureTheory.L1.integral p := (MeasureTheory.L1.integral_eq' (𝕜 := ℂ) p).symm
        _ = _ := MeasureTheory.L1.integral_eq_integral p,
      C.integral_comp_comm (memLp_one_iff_integrable.1 (Lp.memLp p))]
  have h := ((C.comp J).continuous.tendsto v).comp hv
  rw [hC, integral_congr_ae (hg.mono fun _ he ↦ congrArg C he)] at h
  refine h.congr fun j ↦ ?_
  rw [Function.comp_apply, hC]
  exact integral_congr_ae ((hf j).mono fun _ he ↦ congrArg C he)

omit [CompleteSpace H] in
/-- The power `re ⟪F, u⟫` is integrable for integrable `F` and bounded `u`. -/
private theorem integrable_power {μ : Measure ℝ} {F u : ℝ → H}
    (hF : Integrable F μ) (hu : AEStronglyMeasurable u μ)
    {A : ℝ} (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ A) :
    Integrable (fun t ↦ RCLike.re ⟪F t, u t⟫_ℂ) μ := by
  refine (hF.norm.mul_const A).mono' (hF.aestronglyMeasurable.inner hu).re ?_
  exact hb.mono fun t ht ↦ (RCLike.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))

omit [CompleteSpace H] in
/-- The integrals of the power converge when the forcings converge in `L¹` and the solutions
uniformly. -/
private theorem tendsto_integral_power {μ : Measure ℝ} {F u : ℝ → H}
    {Fm U : ℕ → ℝ → H} (hF : Integrable F μ) (hFm : ∀ j, Integrable (Fm j) μ)
    (hu : AEStronglyMeasurable u μ) (hU : ∀ j, AEStronglyMeasurable (U j) μ)
    {A : ℝ} {B b : ℕ → ℝ} (hA : ∀ᵐ t ∂μ, ‖u t‖ ≤ A)
    (hB : ∀ j, ∀ᵐ t ∂μ, ‖U j t‖ ≤ B j)
    (hUsub : ∀ j, ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j)
    (hb : Tendsto b atTop (𝓝 0))
    (hFm' : Tendsto (fun j ↦ (hFm j).toL1 (Fm j)) atTop (𝓝 (hF.toL1 F))) :
    Tendsto (fun j ↦ ∫ t, RCLike.re ⟪Fm j t, U j t⟫_ℂ ∂μ) atTop
      (𝓝 (∫ t, RCLike.re ⟪F t, u t⟫_ℂ ∂μ)) := by
  let N (j : ℕ) := ‖(hFm j).toL1 (Fm j)‖
  let d (j : ℕ) := dist ((hFm j).toL1 (Fm j)) (hF.toL1 F)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, dist_self] using hFm'.dist (tendsto_const_nhds (x := hF.toL1 F))
  have hN : Tendsto N atTop (𝓝 ‖hF.toL1 F‖) := hFm'.norm
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun j ↦ N j * b j + d j * A)
    (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
  · have hP := integrable_power (hFm j) (hU j) (hB j)
    have hQ := integrable_power hF hu hA
    rw [← integral_sub hP hQ]
    have hmajor := ((hFm j).norm.mul_const (b j)).add
      (((hFm j).sub hF).norm.mul_const A)
    refine (norm_integral_le_of_norm_le hmajor ?_).trans_eq ?_
    · filter_upwards [hUsub j, hA] with t ht ht'
      have he : ⟪Fm j t, U j t⟫_ℂ - ⟪F t, u t⟫_ℂ =
          ⟪Fm j t, U j t - u t⟫_ℂ + ⟪Fm j t - F t, u t⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left]
        ring
      change |(⟪Fm j t, U j t⟫_ℂ).re - (⟪F t, u t⟫_ℂ).re| ≤ _
      rw [← Complex.sub_re, he, Complex.add_re]
      exact (abs_add_le _ _).trans (add_le_add
        ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ht (norm_nonneg _))))
        ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ht' (norm_nonneg _)))))
    · change (∫ t, ‖Fm j t‖ * b j + ‖(Fm j - F) t‖ * A ∂μ) = _
      rw [integral_add ((hFm j).norm.mul_const _) (((hFm j).sub hF).norm.mul_const _),
        integral_mul_const, integral_mul_const]
      dsimp only [d, N]
      rw [norm_toL1_eq (hFm j), dist_eq_norm]
      simp only [Pi.sub_apply, integral_norm_sub_eq (hFm j) hF]
  · simpa only [mul_zero, zero_mul, add_zero] using (hN.mul hb).add (hd.mul tendsto_const_nhds)

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
/-- Smooth approximation of an integrable forcing on `(0, T)` in `L¹`. -/
private theorem exists_smooth_approx [NormedSpace ℂ H] {T : ℝ} {F : ℝ → H}
    (hF : IntegrableOn F (Ioo 0 T) volume) :
    ∃ (Fm : ℕ → 𝓢(ℝ, H)) (hm : ∀ j, IntegrableOn (Fm j) (Ioo 0 T) volume),
      Tendsto (fun j ↦ (hm j).toL1 (Fm j)) atTop (𝓝 (hF.toL1 F)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let Smooth (F : 𝓢(ℝ, H)) := (SchwartzMap.toLpCLM ℝ H 1 μ) F
  have hDense : DenseRange Smooth := SchwartzMap.denseRange_toLpCLM ENNReal.one_ne_top
  obtain ⟨Z, hZ, hZF⟩ := mem_closure_iff_seq_limit.1 (hDense (hF.toL1 F))
  choose Fm hFm using hZ
  have hm (j : ℕ) : IntegrableOn (Fm j) (Ioo 0 T) :=
    memLp_one_iff_integrable.1 ((Fm j).memLp 1 one_ne_zero μ)
  refine ⟨Fm, hm, ?_⟩
  convert hZF using 1
  funext j
  rw [← hFm j]
  change _ = (Fm j).toLp 1 μ
  rw [SchwartzMap.toLp_of_ne_zero _ one_ne_zero]
  rfl

/-- If the forcings converge in `L¹`, the Duhamel terms converge uniformly on `[0, T]`. -/
private theorem tendsto_mild_of_approx (hS : S.IsBound 1 0) {T : ℝ} {F : ℝ → H}
    (hF : IntegrableOn F (Ioo 0 T) volume) {Fm : ℕ → ℝ → H}
    (hm : ∀ j, IntegrableOn (Fm j) (Ioo 0 T) volume)
    (hFa : Tendsto (fun j ↦ (hm j).toL1 (Fm j)) atTop (𝓝 (hF.toL1 F))) :
    (∀ j, ∀ t ∈ Icc 0 T, ‖S.mild 0 (Fm j) t - S.mild 0 F t‖ ≤
      dist ((hm j).toL1 (Fm j)) (hF.toL1 F)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun j ↦ S.mild 0 (Fm j) t) atTop (𝓝 (S.mild 0 F t)) := by
  have hD (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖S.mild 0 (Fm j) t - S.mild 0 F t‖ ≤ dist ((hm j).toL1 (Fm j)) (hF.toL1 F) := by
    rw [dist_eq_norm, ← mild_zero_sub S hS (hm j) hF ht, ← integral_norm_sub_eq (hm j) hF]
    exact norm_mild_zero_le S hS ((hm j).sub hF) ht
  have hb : Tendsto (fun j ↦ dist ((hm j).toL1 (Fm j)) (hF.toL1 F)) atTop (𝓝 0) := by
    simpa only [dist_self] using hFa.dist (tendsto_const_nhds (x := hF.toL1 F))
  exact ⟨hD, fun t ht ↦ tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hD j t ht) hb)⟩

end Forcing

namespace HasDissipation

variable {S : C0Semigroup ℂ H} {D : H →ₗ.[ℂ] K}

/-- **Mild solutions are weak solutions with the energy identity.** For a contraction semigroup
whose generator has the dissipation `‖D x‖²` and forcing `F ∈ L¹(0, T; H)`, the mild solution
`u` with zero datum has `D u ∈ L²(0, T; K)`, `‖D u‖ ≤ ‖F‖_{L¹}`,
`‖u(T)‖²/2 + ‖D u‖² = ∫₀ᵀ re ⟪F, u⟫`, and satisfies the weak equation against every test
`φ` with `⟪φ, A x⟫ = -⟪ψ, D x⟫ - ⟪χ, x⟫` on `D(A)`. -/
theorem exists_mild_dissipation (hD : HasDissipation S D) (hS : S.IsBound 1 0) {F : ℝ → H}
    {T : ℝ} (hT : 0 < T) (hF : IntegrableOn F (Ioo 0 T)) :
    ∃ g : Lp K 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (S.mild 0 F t, g t) ∈ D.graph) ∧
      (‖g‖ ≤ ∫ t in Ioo 0 T, ‖F t‖) ∧
      (‖S.mild 0 F T‖ ^ 2 / 2 + ‖g‖ ^ 2 =
        ∫ t in Ioo 0 T, RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ) ∧
      ∀ φ χ : H, ∀ ψ : K, (∀ y : S.generator.domain,
          ⟪φ, S.generator y⟫_ℂ = -⟪ψ, D ⟨y, hD.domain_le y.property⟩⟫_ℂ - ⟪χ, (y : H)⟫_ℂ) →
        ⟪φ, S.mild 0 F T⟫_ℂ =
          ∫ t in (0 : ℝ)..T, -⟪ψ, g t⟫_ℂ - ⟪χ, S.mild 0 F t⟫_ℂ + ⟪φ, F t⟫_ℂ := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨Fm, hm, hFa⟩ := exists_smooth_approx hF
  have hSmooth (P : 𝓢(ℝ, H)) :=
    hD.exists_memLp_smooth (0 : S.generator.domain) (P.smooth 1) hT
  choose g hg using hSmooth
  let G (P : 𝓢(ℝ, H)) : Lp K 2 μ := (hg P).1.toLp (g P)
  have hGraph (P : 𝓢(ℝ, H)) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (S.mild 0 P t, g P t) ∈ D.graph := by
    obtain ⟨hu, he⟩ := (hg P).2.1 t ht
    rw [he]
    exact D.mem_graph ⟨_, hD.domain_le hu⟩
  have hBound (P : 𝓢(ℝ, H)) : ‖G P‖ ≤ ∫ t in Ioo 0 T, ‖P t‖ := by
    have hPi : IntegrableOn P (Ioo 0 T) := memLp_one_iff_integrable.1 (P.memLp 1 one_ne_zero μ)
    let A := ∫ t in Ioo 0 T, ‖P t‖
    have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
    have hM (t : ℝ) (ht : t ∈ Ioo 0 T) : ‖S.mild 0 P t‖ ≤ A :=
      norm_mild_zero_le S hS hPi ⟨ht.1.le, ht.2.le⟩
    have hR := (hg P).2.2
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hR
    have hu : AEStronglyMeasurable (S.mild 0 P) μ :=
      ((S.continuousOn_mild (τ := T) P.continuous.continuousOn (0 : H)).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hle : ∀ᵐ t ∂μ, ‖RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ‖ ≤ A * ‖P t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    have hIP : Integrable (fun t ↦ RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ) μ :=
      (hPi.norm.const_mul A).mono' ((P.continuous.aestronglyMeasurable.inner hu).re) hle
    have hb : (∫ t in Ioo 0 T, RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ) ≤ A ^ 2 := by
      refine (integral_mono_ae hIP (hPi.norm.const_mul A)
        (hle.mono fun _ h ↦ (le_abs_self _).trans h)).trans_eq ?_
      rw [integral_const_mul, pow_two]
    have hgSq : ‖G P‖ ^ 2 = ∫ t in Ioo 0 T, ‖g P t‖ ^ 2 := by
      rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp _)]
      exact integral_congr_ae ((hg P).1.coeFn_toLp.mono fun _ he ↦
        congrArg (fun z : K ↦ ‖z‖ ^ 2) he)
    apply le_of_pow_le_pow_left₀ two_ne_zero hA
    rw [hgSq]
    have hzero : ‖((0 : S.generator.domain) : H)‖ ^ 2 / 2 = 0 := by simp
    rw [hzero, zero_add] at hR
    change ‖S.mild 0 P T‖ ^ 2 / 2 + (∫ t in Ioo 0 T, ‖g P t‖ ^ 2) =
      ∫ t in Ioo 0 T, RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ at hR
    linarith [sq_nonneg ‖S.mild 0 P T‖]
  have hSub (P Q : 𝓢(ℝ, H)) : G (P - Q) = G P - G Q := by
    apply Lp.ext
    have hPi : IntegrableOn P (Ioo 0 T) := memLp_one_iff_integrable.1 (P.memLp 1 one_ne_zero μ)
    have hQi : IntegrableOn Q (Ioo 0 T) := memLp_one_iff_integrable.1 (Q.memLp 1 one_ne_zero μ)
    filter_upwards [(hg (P - Q)).1.coeFn_toLp, (hg P).1.coeFn_toLp, (hg Q).1.coeFn_toLp,
      Lp.coeFn_sub (G P) (G Q), ae_restrict_mem measurableSet_Ioo] with t ht hp hq hz ht'
    change (G (P - Q)) t = _
    rw [ht, hz, Pi.sub_apply, hp, hq]
    have h1 := D.graph.sub_mem (hGraph P t ht') (hGraph Q t ht')
    have h2 := hGraph (P - Q) t ht'
    have hs : S.mild 0 (P - Q : 𝓢(ℝ, H)) t = S.mild 0 P t - S.mild 0 Q t :=
      mild_zero_sub S hS hPi hQi ⟨ht'.1.le, ht'.2.le⟩
    obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff _).1 h1
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 h2
    have hxy : x = y := Subtype.ext (hx.trans (hs.symm.trans hy.symm))
    exact hy'.symm.trans (hxy ▸ hx')
  have hd (j l : ℕ) : dist (G (Fm j)) (G (Fm l)) ≤
      dist ((hm j).toL1 (Fm j)) ((hm l).toL1 (Fm l)) := by
    rw [dist_eq_norm, dist_eq_norm, ← hSub, ← integral_norm_sub_eq (hm j) (hm l)]
    exact hBound (Fm j - Fm l)
  have hGC : CauchySeq (fun j ↦ G (Fm j)) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hFa.cauchySeq ε hε
    exact ⟨N, fun j hj ↦ (hd j N).trans_lt (hN j hj)⟩
  obtain ⟨gLimit, hgLimit⟩ := cauchySeq_tendsto_of_complete hGC
  obtain ⟨σ, hσ, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hgLimit).exists_seq_tendsto_ae
  have hgpoint : ∀ᵐ t ∂μ, Tendsto (fun j ↦ g (Fm (σ j)) t) atTop (𝓝 (gLimit t)) := by
    filter_upwards [hpoint, ae_all_iff.2 (fun j ↦ (hg (Fm (σ j))).1.coeFn_toLp)]
      with t ht he
    exact ht.congr fun j ↦ he j
  obtain ⟨hUdiff, hUpoint⟩ := tendsto_mild_of_approx S hS hF hm hFa
  let u := S.mild 0 F
  let U (j : ℕ) := S.mild 0 (Fm j)
  have hU (j : ℕ) : AEStronglyMeasurable (U j) μ :=
    ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : H)).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hu : AEStronglyMeasurable u μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hU
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hUpoint t ⟨ht.1.le, ht.2.le⟩)
  let b (j : ℕ) := dist ((hm j).toL1 (Fm j)) (hF.toL1 F)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, dist_self] using hFa.dist (tendsto_const_nhds (x := hF.toL1 F))
  have hdu (j : ℕ) : ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hUdiff j t ⟨ht.1.le, ht.2.le⟩
  have hbound {Y : ℝ → H} (hY : IntegrableOn Y (Ioo 0 T)) :
      ∀ᵐ t ∂μ, ‖S.mild 0 Y t‖ ≤ ∫ t in Ioo 0 T, ‖Y t‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      norm_mild_zero_le S hS hY ⟨ht.1.le, ht.2.le⟩
  refine ⟨gLimit, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgpoint, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact hD.isClosed.mem_of_tendsto
      (((hUpoint t ⟨ht'.1.le, ht'.2.le⟩).comp hσ.tendsto_atTop).prodMk_nhds ht)
      (Eventually.of_forall fun j ↦ hGraph (Fm (σ j)) t ht')
  · rw [← norm_toL1_eq hF]
    refine le_of_tendsto_of_tendsto hgLimit.norm hFa.norm (Eventually.of_forall fun j ↦ ?_)
    exact (hBound (Fm j)).trans_eq (norm_toL1_eq (hm j)).symm
  · have hR := tendsto_integral_power hF hm hu hU (hbound hF)
      (fun j ↦ hbound (hm j)) hdu hb hFa
    have hL := (((hUpoint T ⟨hT.le, le_rfl⟩).norm.pow 2).div_const 2).add (hgLimit.norm.pow 2)
    refine tendsto_nhds_unique hL (hR.congr fun j ↦ ?_)
    have he := (hg (Fm j)).2.2
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      ZeroMemClass.coe_zero, norm_zero, zero_pow two_ne_zero, zero_div, zero_add] at he
    have hL2 : ‖G (Fm j)‖ ^ 2 = ∫ t in Ioo 0 T, ‖g (Fm j) t‖ ^ 2 := by
      rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp _)]
      exact integral_congr_ae ((hg (Fm j)).1.coeFn_toLp.mono fun _ ht ↦
        congrArg (fun z : K ↦ ‖z‖ ^ 2) ht)
    change _ = ‖U j T‖ ^ 2 / 2 + ‖G (Fm j)‖ ^ 2
    rw [hL2]
    exact he.symm
  · intro φ χ ψ hφ
    let M := innerSL ℂ φ
    let L := innerSL ℂ χ
    let C := innerSL ℂ ψ
    have huI : Integrable u μ :=
      (integrable_const (∫ t in Ioo 0 T, ‖F t‖)).mono' hu (hbound hF)
    have hUI (j : ℕ) : Integrable (U j) μ :=
      ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : H)).integrableOn_Icc
        ).mono_set Ioo_subset_Icc_self
    have hLu := tendsto_integral_clm_of_uniform_diff L huI hUI hb hdu
    have hCg := tendsto_integral_clm_of_lpTwo C hgLimit (fun j ↦ (hg (Fm j)).1.coeFn_toLp)
    have hMF := tendsto_integral_clm_of_lpOne M hFa
      (fun j ↦ (hm j).coeFn_toL1) hF.coeFn_toL1
    have hLHS := (M.continuous.tendsto _).comp (hUpoint T ⟨hT.le, le_rfl⟩)
    have hRHS := (hCg.neg.sub hLu).add hMF
    have hIdentity (j : ℕ) : M (U j T) =
        -(∫ t, C (g (Fm j) t) ∂μ) - (∫ t, L (U j t) ∂μ) + ∫ t, M (Fm j t) ∂μ := by
      have he := hD.tested_primitive_smooth (0 : S.generator.domain) ((Fm j).smooth 1) hT
        (hg (Fm j)).1 (hGraph (Fm j)) hφ
      change M (U j T) = M 0 + ∫ t in (0 : ℝ)..T,
        -C (g (Fm j) t) - L (U j t) + M (Fm j t) at he
      have hCj : Integrable (fun t ↦ -C (g (Fm j) t)) μ :=
        (C.integrable_comp ((hg (Fm j)).1.integrable (by norm_num))).neg
      have hLj : Integrable (fun t ↦ L (U j t)) μ := L.integrable_comp (hUI j)
      have hFj : Integrable (fun t ↦ M (Fm j t)) μ := M.integrable_comp (hm j)
      rw [_root_.map_zero, zero_add, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo] at he
      change _ = ∫ t, (-C (g (Fm j) t) - L (U j t) + M (Fm j t)) ∂μ at he
      rw [integral_add (f := fun t ↦ -C (g (Fm j) t) - L (U j t)) (g := fun t ↦ M (Fm j t))
          (hCj.sub hLj) hFj,
        integral_sub (f := fun t ↦ -C (g (Fm j) t)) (g := fun t ↦ L (U j t)) hCj hLj,
        integral_neg] at he
      exact he
    have hEq := tendsto_nhds_unique hLHS (hRHS.congr fun j ↦ (hIdentity j).symm)
    have hCI : Integrable (fun t ↦ -C (gLimit t)) μ :=
      (C.integrable_comp ((Lp.memLp gLimit).integrable (by norm_num))).neg
    have hLI : Integrable (fun t ↦ L (u t)) μ := L.integrable_comp huI
    have hMI : Integrable (fun t ↦ M (F t)) μ := M.integrable_comp hF
    change M (u T) = ∫ t in (0 : ℝ)..T, -C (gLimit t) - L (u t) + M (F t)
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    change _ = ∫ t, (-C (gLimit t) - L (u t) + M (F t)) ∂μ
    rw [integral_add (f := fun t ↦ -C (gLimit t) - L (u t)) (g := fun t ↦ M (F t))
        (hCI.sub hLI) hMI,
      integral_sub (f := fun t ↦ -C (gLimit t)) (g := fun t ↦ L (u t)) hCI hLI, integral_neg]
    exact hEq

end HasDissipation

/-! ### Exponential time weights -/

section Weight

variable (S : C0Semigroup ℂ H)

/-- Multiplying a Duhamel term by `exp (λ t)` gives the Duhamel term of a modified forcing. -/
private theorem exp_smul_mild_smooth (lam : ℝ)
    {F : ℝ → H} (hF : ContDiff ℝ 1 F) {T : ℝ} :
    ∀ t ∈ Icc 0 T, Real.exp (lam * t) • S.mild 0 F t =
      S.mild 0 (fun r ↦ Real.exp (lam * r) • (F r + lam • S.mild 0 F r)) t := by
  let w (r : ℝ) := Real.exp (lam * r)
  let u := S.mild 0 F
  let U (r : ℝ) := w r • u r
  let G (r : ℝ) := w r • (F r + lam • u r)
  have hu : ∀ t ≥ 0, u t ∈ S.generator.domain := fun t ht ↦
    (S.mild_classical (0 : S.generator.domain) hF ht).1
  have hDom (t : ℝ) (ht : t ∈ Icc 0 T) : U t ∈ S.generator.domain :=
    S.generator.domain.smul_mem (w t : ℂ) (hu t ht.1)
  have huc : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn 0
  have hGc : ContinuousOn G (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hF.continuous.continuousOn.add (huc.const_smul lam))
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt U (S.generator ⟨U t, hDom t ht⟩ + G t) (Icc 0 T) t := by
    have hW : HasDerivAt w (lam * w t) t := by
      simpa only [w, id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
    have hUc := (S.mild_classical (0 : S.generator.domain) hF ht.1).2
    have hDer := hW.hasDerivWithinAt.smul (hUc.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    refine hDer.congr_deriv ?_
    have he : (⟨U t, hDom t ht⟩ : S.generator.domain) = (w t : ℂ) • ⟨u t, hu t ht.1⟩ :=
      Subtype.ext rfl
    have he' : S.generator ⟨U t, hDom t ht⟩ = w t • S.generator ⟨u t, hu t ht.1⟩ := by
      have hmap := S.generator.toFun.map_smul (w t : ℂ) ⟨u t, hu t ht.1⟩
      change S.generator.toFun ⟨U t, hDom t ht⟩ =
        (w t : ℂ) • S.generator.toFun ⟨u t, hu t ht.1⟩
      exact (congrArg S.generator.toFun he).trans hmap
    change w t • (S.generator ⟨u t, hu t ht.1⟩ + F t) + (lam * w t) • u t =
      S.generator ⟨U t, hDom t ht⟩ + w t • (F t + lam • u t)
    rw [he', smul_add, smul_add, smul_smul, mul_comm (w t) lam]
    abel
  have hzero : U 0 = 0 := by simp [U, u, C0Semigroup.mild]
  have hh := S.eq_mild_of_classical hGc hDom hD
  rw [hzero] at hh
  exact hh

/-- The exponentially weighted mild solution `e^{λt} u` is the mild solution with forcing
`e^{λt} (F + λ u)`. -/
theorem exp_smul_mild (hS : S.IsBound 1 0) (lam : ℝ)
    {F : ℝ → H} {T : ℝ} (hF : IntegrableOn F (Ioo 0 T)) :
    ∀ t ∈ Icc 0 T, Real.exp (lam * t) • S.mild 0 F t =
      S.mild 0 (fun r ↦ Real.exp (lam * r) • (F r + lam • S.mild 0 F r)) t := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨Fm, hm, hFa⟩ := exists_smooth_approx hF
  let b (j : ℕ) := dist ((hm j).toL1 (Fm j)) (hF.toL1 F)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, dist_self] using hFa.dist (tendsto_const_nhds (x := hF.toL1 F))
  obtain ⟨hD, hUt⟩ := tendsto_mild_of_approx S hS hF hm hFa
  let u := S.mild 0 F
  let U (j : ℕ) := S.mild 0 (Fm j)
  have hUm (j : ℕ) : AEStronglyMeasurable (U j) μ :=
    ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : H)).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hum : AEStronglyMeasurable u μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hUm
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hUt t ⟨ht.1.le, ht.2.le⟩)
  let w (r : ℝ) := Real.exp (lam * r)
  let C := Real.exp (|lam| * T)
  have hw (r : ℝ) (hr : r ∈ Icc 0 T) : ‖w r‖ ≤ C := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (calc
      lam * r ≤ |lam| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr.1
      _ ≤ |lam| * T := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _))
  let R (h z : ℝ → H) (r : ℝ) := w r • (h r + lam • z r)
  have hR {h z : ℝ → H} (hh : Integrable h μ) (hz : AEStronglyMeasurable z μ)
      {A : ℝ} (hA : ∀ᵐ r ∂μ, ‖z r‖ ≤ A) : Integrable (R h z) μ := by
    have hz' : Integrable z μ := (integrable_const A).mono' hz hA
    change Integrable (w • (h + lam • z)) μ
    apply (hh.add (hz'.smul lam)).bdd_smul C
    · fun_prop
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hw r (Ioo_subset_Icc_self hr)
  have hRu : Integrable (R F u) μ := hR hF hum
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      norm_mild_zero_le S hS hF (Ioo_subset_Icc_self hr))
  have hRU (j : ℕ) : Integrable (R (Fm j) (U j)) μ := hR (hm j) (hUm j)
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      norm_mild_zero_le S hS (hm j) (Ioo_subset_Icc_self hr))
  intro t ht
  have hV (j : ℕ) : ‖S.mild 0 (R (Fm j) (U j)) t - S.mild 0 (R F u) t‖ ≤
      C * (b j + |lam| * b j * (μ univ).toReal) := by
    rw [← mild_zero_sub S hS (hRU j) hRu ht]
    refine (norm_mild_zero_le S hS ((hRU j).sub hRu) ht).trans ?_
    have hmaj := (((hm j).sub hF).norm.add (integrable_const (|lam| * b j))).const_mul C
    refine (integral_mono_ae ((hRU j).sub hRu).norm hmaj ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      change ‖R (Fm j) (U j) r - R F u r‖ ≤ C * (‖(Fm j - F) r‖ + |lam| * b j)
      have he : (Fm j r + lam • U j r) - (F r + lam • u r) =
          (Fm j r - F r) + lam • (U j r - u r) := by rw [smul_sub]; abel
      dsimp only [R]
      rw [← smul_sub, he, norm_smul]
      refine mul_le_mul (hw r (Ioo_subset_Icc_self hr)) ((norm_add_le _ _).trans ?_)
        (norm_nonneg _) (Real.exp_pos _).le
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (hD j r (Ioo_subset_Icc_self hr)) (abs_nonneg _))
    · change (∫ r, C * (‖(Fm j - F) r‖ + |lam| * b j) ∂μ) = _
      dsimp only [b]
      rw [integral_const_mul, integral_add ((hm j).sub hF).norm (integrable_const _),
        integral_const, dist_eq_norm]
      simp only [Pi.sub_apply, integral_norm_sub_eq (hm j) hF, smul_eq_mul]
      rw [show (volume.restrict (Ioo 0 T)).real univ = (μ univ).toReal from rfl]
      ring
  have hv : Tendsto (fun j ↦ S.mild 0 (R (Fm j) (U j)) t) atTop
      (𝓝 (S.mild 0 (R F u) t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hV ?_
    simpa only [mul_zero, zero_mul, add_zero] using
      tendsto_const_nhds.mul (hb.add ((tendsto_const_nhds.mul hb).mul tendsto_const_nhds))
  have hL := tendsto_const_nhds (x := w t) |>.smul (hUt t ht)
  refine tendsto_nhds_unique hL (hv.congr fun j ↦ ?_)
  exact (exp_smul_mild_smooth S lam ((Fm j).smooth 1) t ht).symm

end Weight

/-- **Weighted dissipation bound.** With `x = e^{λt} u` and `y = e^{λt} F`, `λ ≥ 0`:
`‖e^{λt} D u‖²_{L²(0,T;K)} ≤ ∫₀ᵀ ‖y‖²/2 + (λ + 1/2) ‖x‖²`. The bound is independent of `T`
and of the semigroup. -/
theorem HasDissipation.exists_weighted_dissipation {S : C0Semigroup ℂ H} {D : H →ₗ.[ℂ] K}
    (hD : HasDissipation S D) (hS : S.IsBound 1 0) {F : ℝ → H} {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 ≤ lam) (hF : IntegrableOn F (Ioo 0 T))
    (hF₂ : MemLp (fun t ↦ Real.exp (lam * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp (fun t ↦ Real.exp (lam * t) • S.mild 0 F t) 2
        (volume.restrict (Ioo 0 T))) :
    let x (t : ℝ) := Real.exp (lam * t) • S.mild 0 F t
    let y (t : ℝ) := Real.exp (lam * t) • F t
    ∃ d : Lp K 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (x t, d t) ∈ D.graph) ∧
      ‖d‖ ^ 2 ≤ ∫ t in Ioo 0 T, ‖y t‖ ^ 2 / 2 + (lam + 1 / 2) * ‖x t‖ ^ 2 := by
  intro x y
  let μ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let G (t : ℝ) := Real.exp (lam * t) • (F t + lam • S.mild 0 F t)
  have hG (t : ℝ) : G t = y t + lam • x t := by
    change Real.exp (lam * t) • (F t + lam • S.mild 0 F t) =
      Real.exp (lam * t) • F t + lam • (Real.exp (lam * t) • S.mild 0 F t)
    rw [smul_add, smul_comm (Real.exp (lam * t)) lam]
  have hx : MemLp x 2 μ := hu₂
  have hy : MemLp y 2 μ := hF₂
  have hG₂ : MemLp G 2 μ := (hy.add (hx.const_smul lam)).ae_eq (ae_of_all _ fun t ↦ (hG t).symm)
  have hGi : IntegrableOn G (Ioo 0 T) := hG₂.integrable (by norm_num)
  obtain ⟨d, hd, _, hE, _⟩ := hD.exists_mild_dissipation hS hT hGi
  have h_eq (t : ℝ) (ht : t ∈ Icc 0 T) : x t = S.mild 0 G t := S.exp_smul_mild hS lam hF t ht
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    rw [h_eq t (Ioo_subset_Icc_self ht')]
    exact ht
  · have hg : (fun t ↦ RCLike.re ⟪G t, S.mild 0 G t⟫_ℂ) =ᵐ[μ]
        fun t ↦ RCLike.re ⟪G t, x t⟫_ℂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [h_eq t (Ioo_subset_Icc_self ht)]
    rw [integral_congr_ae hg] at hE
    have hProd := hG₂.norm.integrable_mul hx.norm
    have hI : Integrable (fun t ↦ RCLike.re ⟪G t, x t⟫_ℂ) μ :=
      hProd.mono' (hG₂.aestronglyMeasurable.inner hx.aestronglyMeasurable).re
        (ae_of_all _ fun _ ↦ (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hXX := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    have hYY := (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).1 hy
    refine (le_add_of_nonneg_left (by positivity : 0 ≤ ‖S.mild 0 G T‖ ^ 2 / 2)).trans
      (hE.le.trans (integral_mono_ae hI ((hYY.div_const 2).add
        (hXX.const_mul (lam + 1 / 2))) (ae_of_all _ fun t ↦ ?_)))
    calc
      RCLike.re ⟪G t, x t⟫_ℂ ≤ ‖G t‖ * ‖x t‖ :=
        (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      _ ≤ (‖y t‖ + lam * ‖x t‖) * ‖x t‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [hG]
        exact (norm_add_le _ _).trans_eq
          (congrArg (‖y t‖ + ·) ((norm_smul lam (x t)).trans (by
            rw [Real.norm_of_nonneg hlam])))
      _ ≤ _ := by nlinarith [sq_nonneg (‖y t‖ - ‖x t‖)]

end C0Semigroup
