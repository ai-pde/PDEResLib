import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.HypocoercivityModes
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous

/-! # Gaussian energy identity for a smooth forced spatial mode -/

open Set MeasureTheory
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3

/-- If `S.generator = modeOperator K n` and `u ∈ S.generator.domain`, then `S.generator ⟨u, hU⟩`
equals `modeOperator K n ⟨u, hGen ▸ hU⟩`. -/
private theorem generator_apply_modeOperator {K : CollisionKernel 3} {n : Fin 3 → ℤ}
    (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    {u : V} (hU : u ∈ S.generator.domain) :
    S.generator ⟨u, hU⟩ = modeOperator K n ⟨u, hGen ▸ hU⟩ := by
  have hm : (u, S.generator ⟨u, hU⟩) ∈ S.generator.graph :=
    LinearPMap.mem_graph S.generator ⟨_, hU⟩
  rw [congrArg LinearPMap.graph hGen] at hm
  obtain ⟨v, hv, he⟩ := (LinearPMap.mem_graph_iff (modeOperator K n)).1 hm
  have hev : v = ⟨u, hGen ▸ hU⟩ := Subtype.ext hv
  exact he.symm.trans (congrArg (modeOperator K n) hev)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian mode energy identity underlying (E2), with the collision
dissipation on the generator domain and a smooth time-dependent forcing. -/
theorem hasDerivAt_modeMild_energy {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (x : S.generator.domain) {F : ℝ → V} (hF : ContDiff ℝ 1 F) {t : ℝ} (ht : 0 < t) :
    ∃ hu : S.mild x F t ∈ (modeOperator K n).domain,
      HasDerivAt (fun r => ‖S.mild x F r‖ ^ 2 / 2)
        (-‖coreCollisionDifferenceOp K (modeOperatorFormElem ⟨_, hu⟩)‖ ^ 2 +
          RCLike.re ⟪F t, S.mild x F t⟫_ℂ) t := by
  obtain ⟨hU, hDeriv⟩ := S.mild_classical x hF ht.le
  have hu : S.mild x F t ∈ (modeOperator K n).domain := hGen ▸ hU
  have hD := hDeriv.hasDerivAt (Ici_mem_nhds ht)
  rw [generator_apply_modeOperator S hGen hU] at hD
  letI := InnerProductSpace.rclikeToReal ℂ V
  have hE := hD.norm_sq.div_const 2
  have hR := re_inner_modeOperator_self hK hs₀ hs hγ ha haπ hc hkin hang n ⟨_, hu⟩
  refine ⟨hu, hE.congr_deriv ?_⟩
  rw [real_inner_comm, real_inner_eq_re_inner ℂ, inner_add_left, map_add, hR]
  ring

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth mild solutions satisfy the Gaussian mode equation tested against a Schwartz
velocity factor. Only membership in the collision form domain is used for the test. -/
theorem hasDerivAt_modeMild_inner {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (x : S.generator.domain) {F : ℝ → V} (hF : ContDiff ℝ 1 F)
    (φ : schwartzCore 3) {t : ℝ} (ht : 0 < t) :
    ∃ hu : S.mild x F t ∈ (modeOperator K n).domain,
      HasDerivAt (fun r => ⟪(φ : V), S.mild x F r⟫_ℂ)
        (-⟪coreCollision hK hs hγ hkin φ,
            coreCollisionDifferenceOp K (modeOperatorFormElem ⟨_, hu⟩)⟫_ℂ -
          ⟪(coreTransport n φ : V), S.mild x F t⟫_ℂ + ⟪(φ : V), F t⟫_ℂ) t := by
  obtain ⟨hU, hDeriv⟩ := S.mild_classical x hF ht.le
  have hu : S.mild x F t ∈ (modeOperator K n).domain := hGen ▸ hU
  have hD := hDeriv.hasDerivAt (Ici_mem_nhds ht)
  rw [generator_apply_modeOperator S hGen hU] at hD
  let L := (innerSL ℂ (φ : V)).restrictScalars ℝ
  refine ⟨hu, (L.hasFDerivAt.comp_hasDerivAt t hD).congr_deriv ?_⟩
  change ⟪(φ : V), modeOperator K n ⟨S.mild x F t, hu⟩ + F t⟫_ℂ = _
  rw [inner_add_right, inner_modeOperator_core hK hs hγ hkin n ⟨_, hu⟩ φ]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The forced mode identity integrated in time for smooth forcing. The
nonnegative dissipation is integrable by the fundamental theorem of calculus. -/
theorem integrated_modeMild_energy {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (x : S.generator.domain) {F : ℝ → V} (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T) :
    ∃ d : ℝ → ℝ, IntegrableOn d (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, ∃ hu : S.mild x F t ∈ (modeOperator K n).domain,
        d t = ‖coreCollisionDifferenceOp K (modeOperatorFormElem ⟨_, hu⟩)‖ ^ 2) ∧
      ‖S.mild x F T‖ ^ 2 / 2 + (∫ t in (0 : ℝ)..T, d t) =
        ‖(x : V)‖ ^ 2 / 2 + ∫ t in (0 : ℝ)..T, RCLike.re ⟪F t, S.mild x F t⟫_ℂ := by
  classical
  let u := S.mild x F
  let P (t : ℝ) := RCLike.re ⟪F t, u t⟫_ℂ
  let N (t : ℝ) := ‖u t‖ ^ 2 / 2
  let E (t : ℝ) := (∫ r in (0 : ℝ)..t, P r) - N t
  let d (t : ℝ) :=
    if hu : u t ∈ (modeOperator K n).domain then
      ‖coreCollisionDifferenceOp K (modeOperatorFormElem ⟨_, hu⟩)‖ ^ 2
    else 0
  have hu : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn x
  have hP : ContinuousOn P (Icc 0 T) :=
    RCLike.continuous_re.comp_continuousOn (hF.continuous.continuousOn.inner hu)
  have hPi : IntervalIntegrable P volume 0 T := hP.intervalIntegrable_of_Icc hT.le
  have hPc : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, P r) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval' hPi (left_mem_uIcc (a := 0) (b := T))
  have hEc : ContinuousOn E (Icc 0 T) := hPc.sub (hu.norm.pow 2 |>.div_const 2)
  have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E (d t) t := by
    intro t ht
    obtain ⟨hut, hNd⟩ := hasDerivAt_modeMild_energy hK hs₀ hs hγ ha haπ hc hkin hang
      n S hGen x hF ht.1
    have hPcont : ContinuousAt P t := hP.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hPt : IntervalIntegrable P volume 0 t :=
      hPi.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le, ht.2.le⟩))
    have hPd := intervalIntegral.integral_hasDerivAt_right hPt
      ((hP.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hPcont
    unfold E
    have hh := hPd.sub hNd
    change HasDerivAt _ (P t - (-‖coreCollisionDifferenceOp K
      (modeOperatorFormElem ⟨u t, hut⟩)‖ ^ 2 + P t)) t at hh
    refine hh.congr_deriv ?_
    rw [show d t = ‖coreCollisionDifferenceOp K
      (modeOperatorFormElem ⟨u t, hut⟩)‖ ^ 2 from dif_pos hut]
    ring
  have hdn (t : ℝ) : 0 ≤ d t := by unfold d; split <;> positivity
  have hdi := intervalIntegral.integrableOn_deriv_of_nonneg hEc hEd (fun t _ => hdn t)
  have hInt : IntervalIntegrable d volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hdi
  refine ⟨d, hdi.mono_set Ioo_subset_Ioc_self, ?_, ?_⟩
  · intro t ht
    obtain ⟨hut, _⟩ := S.mild_classical x hF ht.1.le
    exact ⟨hGen ▸ hut, dif_pos (hGen ▸ hut)⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hEc hEd hInt
  have hu0 : u 0 = (x : V) := by simp [u, C0Semigroup.mild]
  change (∫ t in (0 : ℝ)..T, d t) = (∫ t in (0 : ℝ)..T, P t) - N T -
    ((∫ t in (0 : ℝ)..(0 : ℝ), P t) - ‖u 0‖ ^ 2 / 2) at hFTC
  rw [hu0, intervalIntegral.integral_same] at hFTC
  change N T + (∫ t in (0 : ℝ)..T, d t) = ‖(x : V)‖ ^ 2 / 2 + ∫ t in (0 : ℝ)..T, P t
  linarith

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The collision-form map on the graph of the single-mode operator. -/
private def modeGraphToCollisionForm {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) :
    (modeOperator K n).graph →L[ℂ] Lp ℂ 2 K.collisionMeasure := by
  let A := modeOperator K n
  let q (z : A.graph) : A.domain := ⟨z.val.1, LinearPMap.mem_domain_of_mem_graph z.property⟩
  let i : A.graph →ₗ[ℂ] (coreCollisionDifferenceOp K).domain :=
    { toFun := fun z => modeOperatorFormElem (q z)
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  apply ((coreCollisionDifferenceOp K).toFun.comp i).mkContinuous 1
  intro z
  have hA : A (q z) = z.val.2 := by
    obtain ⟨w, h₁, h₂⟩ := (LinearPMap.mem_graph_iff A).1 z.property
    exact (congrArg A (Subtype.ext h₁.symm)).trans h₂
  let b := ‖coreCollisionDifferenceOp K (i z)‖
  have he : b ^ 2 = -RCLike.re ⟪z.val.2, z.val.1⟫_ℂ := by
    have hr := re_inner_modeOperator_self hK hs₀ hs hγ ha haπ hc hkin hang n (q z)
    rw [show modeOperator K n (q z) = z.val.2 from hA] at hr
    change b ^ 2 = -RCLike.re ⟪z.val.2, (q z : V)⟫_ℂ
    change RCLike.re ⟪z.val.2, (q z : V)⟫_ℂ = -b ^ 2 at hr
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

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The collision difference of each smooth forced mode belongs to the
Bochner (L^2) space in time. -/
theorem exists_modeMild_collisionDifference_memLp {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (x : S.generator.domain) {F : ℝ → V} (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T) :
    ∃ g : ℝ → Lp ℂ 2 K.collisionMeasure, MemLp g 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Ioo 0 T, ∃ hu : S.mild x F t ∈ (modeOperator K n).domain,
        g t = coreCollisionDifferenceOp K (modeOperatorFormElem ⟨_, hu⟩)) ∧
      ‖S.mild x F T‖ ^ 2 / 2 + (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) =
        ‖(x : V)‖ ^ 2 / 2 + ∫ t in (0 : ℝ)..T, RCLike.re ⟪F t, S.mild x F t⟫_ℂ := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let A := modeOperator K n
  let u := S.mild x F
  let y (t : ℝ) := (u t, deriv u t - F t)
  let I := Ioo (0 : ℝ) T
  have hy (t : ℝ) (ht : t ∈ I) : y t ∈ A.graph := by
    obtain ⟨hu, hderiv⟩ := S.mild_classical x hF ht.1.le
    have hd := (hderiv.hasDerivAt (Ici_mem_nhds ht.1)).deriv
    rw [generator_apply_modeOperator S hGen hu] at hd
    have hu' : u t ∈ A.domain := by
      change u t ∈ (modeOperator K n).domain
      rw [← hGen]
      exact hu
    change (u t, deriv u t - F t) ∈ A.graph
    rw [hd, add_sub_cancel_right]
    exact A.mem_graph ⟨_, hu'⟩
  let z (t : ℝ) : A.graph := if h : t ∈ I then ⟨y t, hy t h⟩ else 0
  have hz : AEStronglyMeasurable z ν := by
    apply Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
    refine (((S.continuousOn_mild hF.continuous.continuousOn x).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).prodMk
      ((aestronglyMeasurable_deriv u ν).sub hF.continuous.aestronglyMeasurable) |>.congr ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
      change y t = (z t : V × V)
      rw [show z t = ⟨y t, hy t ht⟩ from dif_pos ht]
  let L := modeGraphToCollisionForm hK hs₀ hs hγ ha haπ hc hkin hang n
  let g (t : ℝ) := L (z t)
  have hg : ∀ t ∈ I, ∃ hu : u t ∈ A.domain,
      g t = coreCollisionDifferenceOp K (modeOperatorFormElem ⟨_, hu⟩) := by
    intro t ht
    refine ⟨LinearPMap.mem_domain_of_mem_graph (hy t ht), ?_⟩
    change L (z t) = _
    rw [show z t = ⟨y t, hy t ht⟩ from dif_pos ht]
    rfl
  obtain ⟨d, hd, hD, hE⟩ := integrated_modeMild_energy hK hs₀ hs hγ ha haπ hc hkin hang
    n S hGen x hF hT
  have hEq : d =ᵐ[ν] fun t => ‖g t‖ ^ 2 := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    obtain ⟨_, he⟩ := hD t ht
    obtain ⟨_, hg'⟩ := hg t ht
    change d t = ‖g t‖ ^ 2
    rw [he, hg']
  refine ⟨g, (memLp_two_iff_integrable_sq_norm (L.continuous.comp_aestronglyMeasurable hz)).2
    (hd.congr hEq), hg, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hE ⊢
  rw [← integral_congr_ae hEq]
  exact hE

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth forced mode equation integrated against a Schwartz velocity
test, with its collision term evaluated on the closed form domain. -/
theorem modeMild_tested_primitive {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (x : S.generator.domain) {F : ℝ → V} (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T)
    {g : ℝ → Lp ℂ 2 K.collisionMeasure} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hgr : ∀ t ∈ Ioo 0 T, (S.mild x F t, g t) ∈ (coreCollisionDifferenceOp K).graph)
    (φ : schwartzCore 3) :
    ⟪(φ : V), S.mild x F T⟫_ℂ = ⟪(φ : V), (x : V)⟫_ℂ +
      ∫ t in (0 : ℝ)..T, -⟪coreCollision hK hs hγ hkin φ, g t⟫_ℂ -
        ⟪(coreTransport n φ : V), S.mild x F t⟫_ℂ + ⟪(φ : V), F t⟫_ℂ := by
  let u := S.mild x F
  let U (t : ℝ) := ⟪(φ : V), u t⟫_ℂ
  let D (t : ℝ) := -⟪coreCollision hK hs hγ hkin φ, g t⟫_ℂ -
    ⟪(coreTransport n φ : V), u t⟫_ℂ + ⟪(φ : V), F t⟫_ℂ
  have hu : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn x
  have hU : ContinuousOn U (Icc 0 T) := continuousOn_const.inner hu
  have hD : ∀ t ∈ Ioo 0 T, HasDerivAt U (D t) t := by
    intro t ht
    obtain ⟨hx, hDx⟩ := hasDerivAt_modeMild_inner hK hs hγ hkin n S hGen x hF φ ht.1
    obtain ⟨u', hu', hg'⟩ := (LinearPMap.mem_graph_iff _).1 (hgr t ht)
    have he : u' = modeOperatorFormElem (K := K) (n := n) ⟨u t, hx⟩ := Subtype.ext hu'
    have hEq : g t = coreCollisionDifferenceOp K (modeOperatorFormElem ⟨u t, hx⟩) :=
      hg'.symm.trans (congrArg _ he)
    exact hDx.congr_deriv (by simp only [D, hEq, u])
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [μ, Real.volume_Ioo])
  have hgI : Integrable g μ := hg.integrable (by norm_num)
  have hI₁ : IntegrableOn (fun t => ⟪coreCollision hK hs hγ hkin φ, g t⟫_ℂ) (Ioo 0 T) :=
    ((innerSL ℂ (coreCollision hK hs hγ hkin φ)).restrictScalars ℝ).integrable_comp hgI
  have hI₂ : IntegrableOn (fun t => ⟪(coreTransport n φ : V), u t⟫_ℂ) (Ioo 0 T) :=
    (continuousOn_const.inner hu).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI₃ : IntegrableOn (fun t => ⟪(φ : V), F t⟫_ℂ) (Ioo 0 T) :=
    (continuousOn_const.inner hF.continuous.continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hI : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 ((hI₁.neg.sub hI₂).add hI₃)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hU hD hI
  have hu₀ : u 0 = (x : V) := by simp [u, C0Semigroup.mild]
  have hU₀ : U 0 = ⟪(φ : V), (x : V)⟫_ℂ := congrArg (fun v => ⟪(φ : V), v⟫_ℂ) hu₀
  change U T = ⟪(φ : V), (x : V)⟫_ℂ + ∫ t in (0 : ℝ)..T, D t
  rw [← hU₀, hFTC]
  abel

end KineticTheory.Boltzmann.AMSY
