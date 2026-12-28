import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.ClosedRiesz
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Perturbation.Bounded
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# One-step spectral enlargement for closed operators

The bounded part of the large-space operator takes values in the small space.
This is the one-step case of Gualdani–Mischler–Mouhot, Theorem 2.1 and Remark 2.2(1).
-/

noncomputable section

open Set Filter Topology ContinuousLinearMap

namespace Spectral

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A partial operator extends another along a continuous linear map if the map
preserves the domain and intertwines the two actions there. -/
def IsExtensionAlong (L : X →ₗ.[ℂ] X) (l : E →ₗ.[ℂ] E) (i : E →L[ℂ] X) : Prop :=
  ∀ x : l.domain, ∃ hx : i x ∈ L.domain, L ⟨i x, hx⟩ = i (l x)

/-- Resolvents intertwine wherever both operators have a resolvent. -/
theorem IsExtensionAlong.resolvent_comp {L : X →ₗ.[ℂ] X} {l : E →ₗ.[ℂ] E}
    {i : E →L[ℂ] X} (h : IsExtensionAlong L l i) {z : ℂ}
    (hL : z ∈ resolventSet L) (hl : z ∈ resolventSet l) :
    (resolvent L z).comp i = i.comp (resolvent l z) := by
  ext y
  obtain ⟨hx, he⟩ := h ⟨resolvent l z y, resolvent_mem_domain hl y⟩
  have hsub := congrArg i (smul_sub_apply_resolvent hl y)
  simp only [map_sub, map_smul] at hsub
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hsub, ← he]
  exact resolvent_smul_sub hL ⟨_, hx⟩

/-- Eigenvectors of the small operator embed as eigenvectors of its extension. -/
theorem IsExtensionAlong.hasEigenvalue {L : X →ₗ.[ℂ] X} {l : E →ₗ.[ℂ] E}
    {i : E →L[ℂ] X} (h : IsExtensionAlong L l i) (hi : Function.Injective i)
    {z : ℂ} (hz : HasEigenvalue l z) : HasEigenvalue L z := by
  obtain ⟨x, hx, he⟩ := hz
  obtain ⟨hx', he'⟩ := h x
  refine ⟨⟨i x, hx'⟩, fun hz ↦ hx (hi (hz.trans i.map_zero.symm)), ?_⟩
  rw [he', he, map_smul]

variable (B : X →ₗ.[ℂ] X) (l : E →ₗ.[ℂ] E)
  (i : E →L[ℂ] X) (A : X →L[ℂ] E)

/-- The one-step right inverse for the shifted operator `z − (B + i ∘ A)`. -/
def enlargementResolvent (z : ℂ) : X →L[ℂ] X :=
  resolvent B z + i.comp ((resolvent l z).comp (A.comp (resolvent B z)))

/-- The one-step factorization gives a right inverse whenever the two
constituent resolvents exist. The resolvent convention is `(z − L)⁻¹`. -/
theorem enlargementResolvent_rightInverse
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    {z : ℂ} (hB : z ∈ resolventSet B) (hl : z ∈ resolventSet l) (y : X) :
    ∃ hx : enlargementResolvent B l i A z y ∈ B.domain,
      z • enlargementResolvent B l i A z y -
        C0Semigroup.addBounded B (i.comp A) ⟨_, hx⟩ = y := by
  let L := C0Semigroup.addBounded B (i.comp A)
  let u : L.domain := ⟨resolvent B z y, resolvent_mem_domain hB y⟩
  let f := A u
  let v : l.domain := ⟨resolvent l z f, resolvent_mem_domain hl f⟩
  obtain ⟨hv, he⟩ := h v
  let w : L.domain := ⟨i v, hv⟩
  have huw : enlargementResolvent B l i A z y = (u : X) + w := rfl
  have hmem : enlargementResolvent B l i A z y ∈ L.domain := huw ▸ (u + w).property
  refine ⟨hmem, ?_⟩
  have hs : (⟨enlargementResolvent B l i A z y, hmem⟩ : L.domain) = u + w :=
    Subtype.ext huw
  change z • enlargementResolvent B l i A z y - L ⟨_, hmem⟩ = y
  rw [hs, huw, smul_add, show L (u + w) = L u + L w from L.toFun.map_add u w]
  have hu : z • (u : X) - L u = y - i f := by
    change z • (u : X) - (B u + i f) = y - i f
    rw [← sub_sub]
    exact congrArg (fun q ↦ q - i f) (smul_sub_apply_resolvent hB y)
  have hw : z • (w : X) - L w = i f := by
    change L w = i (l v) at he
    change z • i v - L w = i f
    rw [he, ← map_smul, ← map_sub]
    exact congrArg i (smul_sub_apply_resolvent hl f)
  rw [add_sub_add_comm, hu, hw, sub_add_cancel]

/-- The norm-smallness condition gives a resolvent for the enlarged operator. -/
private theorem hasResolventAt_enlargement_of_norm_lt
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    {z : ℂ} (hB : z ∈ resolventSet B) (hl : z ∈ resolventSet l)
    (hn : ‖(i.comp A).comp (resolvent B z)‖ < 1) :
    HasResolventAt (C0Semigroup.addBounded B (i.comp A)) z
      (enlargementResolvent B l i A z) := by
  let L := C0Semigroup.addBounded B (i.comp A)
  have hR := enlargementResolvent_rightInverse B l i A h hB hl
  have hinj : Function.Injective (fun x : L.domain ↦ z • (x : X) - L x) := by
    let Y : L.domain →ₗ[ℂ] X := z • L.domain.subtype - L.toFun
    change Function.Injective Y
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : z • (x : X) - B ⟨x, x.property⟩ = i (A x) := by
      change z • (x : X) - (B ⟨x, x.property⟩ + i (A x)) = 0 at hx
      exact sub_eq_zero.mp (by simpa only [← sub_sub] using hx)
    have he : resolvent B z (i (A x)) = x := by
      rw [← hx']
      exact resolvent_smul_sub hB ⟨x, x.property⟩
    let T := (i.comp A).comp (resolvent B z)
    have hfix : T (i (A x)) = i (A x) := by simp [T, he]
    have hle := T.le_opNorm (i (A x))
    rw [hfix] at hle
    have hzero : i (A x) = 0 := by
      by_contra hne
      have hp := norm_pos_iff.mpr hne
      exact (not_lt_of_ge hle) (by simpa using mul_lt_mul_of_pos_right hn hp)
    apply Subtype.ext
    simpa [hzero] using he.symm
  refine ⟨hR, fun x ↦ ?_⟩
  obtain ⟨hm, he⟩ := hR (z • (x : X) - L x)
  exact congrArg Subtype.val (hinj (show
    (fun x : L.domain ↦ z • (x : X) - L x) ⟨_, hm⟩ =
      (fun x : L.domain ↦ z • (x : X) - L x) x from he))

variable [CompleteSpace E] [CompleteSpace X]

/-- If `Ω ⊆ resolventSet B` and `Ω ⊆ resolventSet l`, then `enlargementResolvent B l i A` is
differentiable on `Ω`. -/
private theorem differentiableOn_enlargementResolvent {Ω : Set ℂ}
    (hB : Ω ⊆ resolventSet B) (hl : Ω ⊆ resolventSet l) :
    DifferentiableOn ℂ (enlargementResolvent B l i A) Ω := by
  have hdB := ((analyticOnNhd_resolvent B).mono hB).differentiableOn
  have hdl := ((analyticOnNhd_resolvent l).mono hl).differentiableOn
  have hi : DifferentiableOn ℂ (fun _ : ℂ ↦ i) Ω := differentiableOn_const i
  have hA : DifferentiableOn ℂ (fun _ : ℂ ↦ A) Ω := differentiableOn_const A
  exact hdB.add (hi.clm_comp (hdl.clm_comp (hA.clm_comp hdB)))

/-- On a connected open set of common constituent resolvent points, the
one-step formula is the full resolvent if the perturbation is small at one
point. This is the resolvent part of Gualdani–Mischler–Mouhot, Theorem 2.1,
in the one-step case. -/
theorem hasResolventAt_enlargement
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hB : Ω ⊆ resolventSet B) (hl : Ω ⊆ resolventSet l)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hn : ‖(i.comp A).comp (resolvent B z₀)‖ < 1)
    {z : ℂ} (hz : z ∈ Ω) :
    HasResolventAt (C0Semigroup.addBounded B (i.comp A)) z
      (enlargementResolvent B l i A z) := by
  let L := C0Semigroup.addBounded B (i.comp A)
  have h₀ : z₀ ∈ resolventSet L :=
    ⟨_, hasResolventAt_enlargement_of_norm_lt B l i A h (hB hz₀) (hl hz₀) hn⟩
  refine ⟨enlargementResolvent_rightInverse B l i A h (hB hz) (hl hz), fun x ↦ ?_⟩
  let F (w : ℂ) := enlargementResolvent B l i A w (w • (x : X) - L x)
  have hF : AnalyticOnNhd ℂ F Ω := by
    apply DifferentiableOn.analyticOnNhd _ ho
    have hw : DifferentiableOn ℂ (fun w : ℂ ↦ w) Ω := differentiableOn_id
    have hd := (hw.smul_const (x : X)).sub (differentiableOn_const (c := L x))
    exact (differentiableOn_enlargementResolvent B l i A hB hl).clm_apply hd
  have he : F =ᶠ[𝓝 z₀] fun _ ↦ (x : X) := by
    filter_upwards [(isOpen_resolventSet L).mem_nhds h₀, ho.mem_nhds hz₀] with w hwL hw
    obtain ⟨hm, he⟩ := enlargementResolvent_rightInverse B l i A h (hB hw) (hl hw)
      (w • (x : X) - L x)
    exact (resolvent_smul_sub hwL ⟨_, hm⟩).symm.trans
      ((congrArg (resolvent L w) he).trans (resolvent_smul_sub hwL x))
  exact hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz₀ he hz

/-- `{z : ℂ | a < z.re} \ s` is preconnected. -/
private theorem isPreconnected_halfPlane_diff {a : ℝ} {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected ({z : ℂ | a < z.re} \ s) := by
  let f (z : ℂ) : ℂ := ⟨a + Real.exp z.re, z.im⟩
  have hf : Function.Injective f := by
    intro z w h
    have he := congrArg Complex.im h
    apply Complex.ext
    · exact Real.exp_injective (add_left_cancel (congrArg Complex.re h))
    · exact he
  have hfcont : Continuous f := by
    have he (z : ℂ) : f z =
        ((a + Real.exp z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [f, -Complex.ofReal_exp]
    rw [show f = _ from funext he]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add (Real.continuous_exp.comp Complex.continuous_re))).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
  have hr : (1 : Cardinal) < Module.rank ℝ ℂ := by
    exact Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  have himage : f '' (f ⁻¹' s)ᶜ = {z : ℂ | a < z.re} \ s := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨lt_add_of_pos_right _ (Real.exp_pos _), hw⟩
    · rintro ⟨hz, hzs⟩
      have hp : 0 < z.re - a := sub_pos.mpr hz
      let w : ℂ := ⟨Real.log (z.re - a), z.im⟩
      have he : f w = z := by
        apply Complex.ext
        · change a + Real.exp (Real.log (z.re - a)) = z.re
          rw [Real.exp_log hp, add_sub_cancel]
        · rfl
      exact ⟨w, fun h ↦ hzs (he ▸ h), he⟩
  rw [← himage]
  exact ((hs.preimage hf).isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected.image
    f hfcont.continuousOn

/-- Spectral localization in a right half-plane for a bounded part that
maps directly into the reference space. The small-space eigenvalues in
the half-plane are preserved and the resolvent has the one-step formula
at every other point. Only a real ray is needed for the small-norm
initialization in the proof of Gualdani–Mischler–Mouhot, Theorem 2.1. -/
theorem spectrum_inter_halfPlane_addBounded
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    (hi : Function.Injective i) {a : ℝ} {s : Set ℂ} (hs : s.Countable)
    (hLoc : spectrum l ∩ {z : ℂ | a < z.re} = s)
    (hEig : ∀ z ∈ s, HasEigenvalue l z)
    (hB : {z : ℂ | a < z.re} ⊆ resolventSet B)
    (hlim : Tendsto (fun t : ℝ ↦ ‖(i.comp A).comp (resolvent B t)‖) atTop (𝓝 0)) :
    spectrum (C0Semigroup.addBounded B (i.comp A)) ∩ {z : ℂ | a < z.re} = s ∧
      ∀ z : ℂ, a < z.re → z ∉ s →
        HasResolventAt (C0Semigroup.addBounded B (i.comp A)) z
          (enlargementResolvent B l i A z) := by
  let Ω := {z : ℂ | a < z.re} \ s
  have hΩeq : Ω = {z : ℂ | a < z.re} ∩ resolventSet l := by
    ext z
    simp only [Ω, ← hLoc, Set.mem_sdiff, mem_inter_iff, spectrum, mem_compl_iff]
    tauto
  have hΩ : IsOpen Ω := hΩeq ▸
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_resolventSet l)
  have hc : IsPreconnected Ω := isPreconnected_halfPlane_diff hs
  have hl : Ω ⊆ resolventSet l := fun z hz ↦ by
    by_contra hbad
    exact hz.2 (hLoc ▸ ⟨hbad, hz.1⟩)
  have hsmall := (tendsto_order.1 hlim).2 1 zero_lt_one
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_gt_atTop a).and hsmall)
  let g (t : ℝ) : ℂ := ((M + Real.exp t : ℝ) : ℂ)
  have hg : Function.Injective g := fun _ _ he ↦
    Real.exp_injective (add_left_cancel (Complex.ofReal_injective he))
  have hgu : ∃ t : ℝ, g t ∉ s := by
    by_contra! hall
    have he : g ⁻¹' s = univ := Set.eq_univ_of_forall hall
    exact Set.not_countable_univ (he ▸ hs.preimage hg)
  obtain ⟨t, ht⟩ := hgu
  obtain ⟨ht₀, hn⟩ := hM (M + Real.exp t) (le_add_of_nonneg_right (Real.exp_pos t).le)
  have htg : g t ∈ Ω := ⟨ht₀, ht⟩
  have hR (z : ℂ) (hz : z ∈ Ω) :=
    hasResolventAt_enlargement B l i A h hΩ hc (fun _ hw ↦ hB hw.1) hl htg hn hz
  refine ⟨Set.Subset.antisymm ?_ ?_, fun z hz hzs ↦ hR z ⟨hz, hzs⟩⟩
  · intro z hz
    by_contra hzs
    exact hz.1 ⟨_, hR z ⟨hz.2, hzs⟩⟩
  · intro z hz
    exact ⟨(h.hasEigenvalue hi (hEig z hz)).mem_spectrum, (hLoc.symm ▸ hz).2⟩

/-- Riesz projections intertwine along an extension on a common
resolvent contour. -/
theorem IsExtensionAlong.rieszProjClosed_comp
    {L : X →ₗ.[ℂ] X} {l : E →ₗ.[ℂ] E} {i : E →L[ℂ] X}
    (h : IsExtensionAlong L l i) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hL : Metric.sphere c r ⊆ resolventSet L)
    (hl : Metric.sphere c r ⊆ resolventSet l) :
    (rieszProjClosed L c r).comp i = i.comp (rieszProjClosed l c r) := by
  let pre := (compL ℂ E X X).flip i
  let post := compL ℂ E E X i
  have hLc := ((analyticOnNhd_resolvent L).continuousOn).mono hL
  have hlc := ((analyticOnNhd_resolvent l).continuousOn).mono hl
  change pre (_ • circleIntegral (resolvent L) c r) =
    post (_ • circleIntegral (resolvent l) c r)
  rw [map_smul, map_smul, ← AnalyticFredholmAux.circleIntegral_clm pre
    (hLc.circleIntegrable hr),
    ← AnalyticFredholmAux.circleIntegral_clm post (hlc.circleIntegrable hr)]
  congr 1
  apply circleIntegral.integral_congr hr
  exact fun z hz ↦ h.resolvent_comp (hL hz) (hl hz)

/-- Under the one-step resolvent formula on a circle, the large-space
spectral projector has range equal to the image of the small one.
The closed disk must lie in the dissipative resolvent set.
This is the Riesz-subspace conclusion of the enlargement theory. -/
theorem range_rieszProjClosed_eq_image_of_enlargement
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    (hi : Function.Injective i) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall c r ⊆ resolventSet B)
    (hl : Metric.sphere c r ⊆ resolventSet l)
    (hR : ∀ z ∈ Metric.sphere c r,
      HasResolventAt (C0Semigroup.addBounded B (i.comp A)) z
        (enlargementResolvent B l i A z)) :
    Set.range (rieszProjClosed (C0Semigroup.addBounded B (i.comp A)) c r) =
      i '' Set.range (rieszProjClosed l c r) := by
  let L := C0Semigroup.addBounded B (i.comp A)
  let P := rieszProjClosed L c r
  let p := rieszProjClosed l c r
  let F (z : ℂ) : X →L[ℂ] E := (resolvent l z).comp (A.comp (resolvent B z))
  have hL : Metric.sphere c r ⊆ resolventSet L := fun z hz ↦ ⟨_, hR z hz⟩
  have hBs := Metric.sphere_subset_closedBall.trans hB
  have hBc := ((analyticOnNhd_resolvent B).continuousOn).mono hBs
  have hlc := ((analyticOnNhd_resolvent l).continuousOn).mono hl
  have hAc : ContinuousOn (fun _ : ℂ ↦ A) (Metric.sphere c r) := continuousOn_const
  have hFc : ContinuousOn F (Metric.sphere c r) :=
    hlc.clm_comp (hAc.clm_comp hBc)
  have hF := hFc.circleIntegrable hr.le
  have hBzero := (((analyticOnNhd_resolvent B).differentiableOn).diffContOnCl_ball
    hB).circleIntegral_eq_zero hr.le
  have hfactor : ∃ J : X →L[ℂ] E, P = i.comp J := by
    let d : ℂ := (2 * Real.pi * Complex.I)⁻¹
    let J := d • circleIntegral F c r
    have he : (∮ z in C(c, r), resolvent L z) =
        (∮ z in C(c, r), resolvent B z + (compL ℂ X E X i) (F z)) := by
      apply circleIntegral.integral_congr hr.le
      exact fun z hz ↦ (hR z hz).resolvent_eq
    refine ⟨J, ?_⟩
    change d • circleIntegral (resolvent L) c r = _
    have hI : CircleIntegrable (fun z ↦ compL ℂ X E X i (F z)) c r :=
      ((compL ℂ X E X i).continuous.comp_continuousOn hFc).circleIntegrable hr.le
    have hadd := circleIntegral.integral_add (hBc.circleIntegrable hr.le) hI
    change (∮ z in C(c, r), resolvent B z + compL ℂ X E X i (F z)) = _ at hadd
    rw [he, hadd, hBzero, zero_add, AnalyticFredholmAux.circleIntegral_clm _ hF]
    exact ((compL ℂ X E X i).map_smul d _).symm
  have hcomp : P.comp i = i.comp p := by
    exact h.rieszProjClosed_comp hr.le hL hl
  obtain ⟨J, hJ⟩ := hfactor
  have hp (y : E) : P (i y) = i (p y) := DFunLike.congr_fun hcomp y
  have hid : P * P = P := rieszProjClosed_mul_self hr hL
  change Set.range P = i '' Set.range p
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hv : P v = i (J v) := DFunLike.congr_fun hJ v
    have he : p (J v) = J v := hi (by
      rw [← hp, ← hv]
      exact DFunLike.congr_fun hid v)
    exact ⟨J v, ⟨J v, he⟩, hv.symm⟩
  · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
    exact ⟨i v, hp v⟩

/-- Finite-dimensional reference Riesz subspaces stay finite-dimensional
in the larger space. -/
theorem finiteDimensional_range_rieszProjClosed_of_enlargement
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    (hi : Function.Injective i) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall c r ⊆ resolventSet B)
    (hl : Metric.sphere c r ⊆ resolventSet l)
    (hR : ∀ z ∈ Metric.sphere c r,
      HasResolventAt (C0Semigroup.addBounded B (i.comp A)) z
        (enlargementResolvent B l i A z))
    [FiniteDimensional ℂ (LinearMap.range (rieszProjClosed l c r).toLinearMap)] :
    FiniteDimensional ℂ (LinearMap.range
      (rieszProjClosed (C0Semigroup.addBounded B (i.comp A)) c r).toLinearMap) := by
  have he := range_rieszProjClosed_eq_image_of_enlargement B l i A h hi hr hB hl hR
  have hsub : LinearMap.range (rieszProjClosed
      (C0Semigroup.addBounded B (i.comp A)) c r).toLinearMap =
        (LinearMap.range (rieszProjClosed l c r).toLinearMap).map i.toLinearMap :=
    SetLike.coe_injective he
  rw [hsub]
  infer_instance

/-- Every eigenvector inside a common spectral contour comes from the
reference space under a one-step enlargement. -/
theorem eigenvector_lift_of_enlargement
    (h : IsExtensionAlong (C0Semigroup.addBounded B (i.comp A)) l i)
    (hi : Function.Injective i) {c μ : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall c r ⊆ resolventSet B)
    (hl : Metric.sphere c r ⊆ resolventSet l)
    (hR : ∀ z ∈ Metric.sphere c r,
      HasResolventAt (C0Semigroup.addBounded B (i.comp A)) z
        (enlargementResolvent B l i A z))
    (hμ : μ ∈ Metric.ball c r)
    (x : (C0Semigroup.addBounded B (i.comp A)).domain)
    (hx : C0Semigroup.addBounded B (i.comp A) x = μ • (x : X)) :
    ∃ y : l.domain, i y = x ∧ l y = μ • (y : E) := by
  let L := C0Semigroup.addBounded B (i.comp A)
  have hL : Metric.sphere c r ⊆ resolventSet L := fun z hz ↦ ⟨_, hR z hz⟩
  have hxP := rieszProjClosed_apply_eq_self_of_eigen hr.le hL hμ x hx
  have hxran : (x : X) ∈ Set.range (rieszProjClosed L c r) := ⟨x, hxP⟩
  rw [range_rieszProjClosed_eq_image_of_enlargement B l i A h hi hr hB hl hR] at hxran
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hxran
  let y : l.domain := ⟨rieszProjClosed l c r v, rieszProjClosed_mem_domain hr hl v⟩
  obtain ⟨hy, he⟩ := h y
  refine ⟨y, hv, hi ?_⟩
  have hsub : (⟨i y, hy⟩ : L.domain) = x := Subtype.ext hv
  rw [map_smul, ← he, hsub, hx, hv]

end Spectral
