import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedForwardForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedForwardCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedTimeTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousWeakTests

/-! # The dual derivative of the projected viscous equation -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- The weighted jet space `WeightedJet 1 m (k + 3 * m)`. -/
local notation "V[" m "," k "]" => WeightedJet 1 m (k + 3 * m)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "U[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

open scoped PhaseReal

open scoped ProjectedSpace

/-- Restriction of a continuous real functional by precomposition with `P`. -/
private def restrictDual {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) :
    (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E F ℝ).flip P

/-- The transport, collision, source, and viscous terms of the evolution equation restricted to
the test space. -/
private def evolutionRHS {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : E →L[ℝ] F) (Tr D : F →L[ℝ] (F →L[ℝ] ℝ))
    (B : Y →L[ℝ] F →L[ℝ] (F →L[ℝ] ℝ)) (S₀ : Y →L[ℝ] (F →L[ℝ] ℝ))
    (μ : Y) (κ : ℝ) (g : Y) (u : E) : E →L[ℝ] ℝ :=
  restrictDual P (Tr (P u) + B (g + μ) (P u) + S₀ g - (2 * κ) • D (P u))

/-- Assume `0 ≤ M`, `g` belongs to $L^2$ with respect to `ν`, `∀ᵐ t ∂ν, ‖g t‖ ≤ M`, and `u`
belongs to $L^2$ with respect to `ν`. Then the map `fun t => evolutionRHS P Tr D B S₀ μ κ (g t) (u
t)` belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_evolutionRHS {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (P : E →L[ℝ] F) (Tr D : F →L[ℝ] (F →L[ℝ] ℝ))
    (B : Y →L[ℝ] F →L[ℝ] (F →L[ℝ] ℝ)) (S₀ : Y →L[ℝ] (F →L[ℝ] ℝ))
    (μ : Y) (κ : ℝ) {g : ℝ → Y} {u : ℝ → E} {M : ℝ} (hM : 0 ≤ M)
    (hg : MemLp g 2 ν) (hgf : ∀ᵐ t ∂ν, ‖g t‖ ≤ M) (hu : MemLp u 2 ν) :
    MemLp (fun t => evolutionRHS P Tr D B S₀ μ κ (g t) (u t)) 2 ν := by
  have hμ : MemLp (fun _ : ℝ => μ) 2 ν := memLp_const μ
  have hbound : ∀ᵐ t ∂ν, ‖g t + μ‖ ≤ M + ‖μ‖ :=
    hgf.mono fun t ht => (norm_add_le _ _).trans (add_le_add ht le_rfl)
  have hf := P.comp_memLp' hu
  have hc := memLp_projected_collision_time B (hg.add hμ).1 hbound
    (add_nonneg hM (norm_nonneg _)) hf
  exact (restrictDual P).comp_memLp' ((((Tr.comp_memLp' hf).add hc).add
    (S₀.comp_memLp' hg)).sub (((2 * κ) • D).comp_memLp' hf))

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The continuous right-hand side of the frozen Galerkin equation (7.4). -/
def projectedEvolutionRHS {K : CollisionKernel 3} {m₀ : ℝ≥0} {k : ℝ} (A : Finset Λ)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (κ lam : ℝ)
    (Q : ProjectedVelocityCollision K m₀ k) (g : J[m₀, k]) (u : U[m₀, k, A]) :
    U[m₀, k, A] →L[ℝ] ℝ := by
  let P := projectedViscousVal m₀ k A
  let Tr := projectedTransport (m₀ := m₀) (k := k) A hr
  let D := projectedViscosity (m₀ := m₀) (k := k) A lam
  let B := projectedCollisionSum (m₀ := m₀) (k := k) A Q.form
  let S₀ := projectedSource A Q
  exact evolutionRHS (E := U[m₀, k, A]) (F := V[m₀, k]) (Y := J[m₀, k])
    P Tr D B S₀ (maxwellianState 0 m₀ k) κ g u

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assume `1 ≤ 2 * (3 * (m₀ : ℝ))`, `0 ≤ M`, `g` belongs to $L^2$ with respect to `ν`, `∀ᵐ t ∂ν,
‖g t‖ ≤ M`, and `u` belongs to $L^2$ with respect to `ν`. Then the map `fun t =>
projectedEvolutionRHS A hr κ lam Q (g t) (u t)` belongs to $L^2$ with respect to `ν`. -/
theorem memLp_projectedEvolutionRHS {K : CollisionKernel 3} {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset Λ) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (κ lam : ℝ)
    (Q : ProjectedVelocityCollision K m₀ k) {ν : Measure ℝ} [IsFiniteMeasure ν]
    {g : ℝ → J[m₀, k]} {u : ℝ → U[m₀, k, A]} {M : ℝ} (hM : 0 ≤ M)
    (hg : MemLp g 2 ν) (hgM : ∀ᵐ t ∂ν, ‖g t‖ ≤ M) (hu : MemLp u 2 ν) :
    MemLp (fun t => projectedEvolutionRHS A hr κ lam Q (g t) (u t)) 2 ν := by
  have h := memLp_evolutionRHS (E := U[m₀, k, A]) (F := V[m₀, k]) (Y := J[m₀, k])
    (projectedViscousVal m₀ k A) (projectedTransport (m₀ := m₀) (k := k) A hr)
    (projectedViscosity (m₀ := m₀) (k := k) A lam)
    (projectedCollisionSum (m₀ := m₀) (k := k) A Q.form) (projectedSource A Q)
    (maxwellianState 0 m₀ k) κ hM hg hgM hu
  exact h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected weak residual and the frozen Maxwellian source give
the dual derivative on every finite Schwartz velocity test. -/
theorem projectedEvolutionRHS_eq_moments {K : CollisionKernel 3}
    {s γ κ lam k : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (g : J[m₀, k]) (hg : g.IsReal) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (u v : U[m₀, k, A]) (ψ : Λ → S), HasSchwartzTopCoeffs v.val.val ψ →
      projectedEvolutionRHS A hr κ lam Q g u v =
        ∑ n ∈ A, ((frozenSpatialResidual K κ lam g (I u.val.val) n
          (weightedAdjointModeTest m₀ k n (ψ n))).re +
          (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n)) g.perturbation
            (fun _ => stdMaxwellian 3)).re) := by
  intro I u v ψ hv
  let f := u.val.val
  let h := v.val.val
  have ht := projectedTransport_eq_moments (m₀ := m₀) (k := k) A hr f h ψ hv
  have hc := projectedFrozenCollision_eq_moments_of_viscous hK hfwd hk hkin hs₀ hs hγ hγ₁
    hw A hA Q g hg u h ψ hv
  have hm := projectedMaxwellianSource_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin
    A hA₀ hw Q g h ψ hg hv
  have hv' := projectedViscosity_eq_moments (m₀ := m₀) (k := k) A lam f h ψ hv
  change projectedTransport (m₀ := m₀) (k := k) A hr f h +
    projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f h +
    projectedCollisionSum A Q.form g (maxwellianState 1 m₀ (k + 3 * m₀)) h -
    (2 * κ) * projectedViscosity (m₀ := m₀) (k := k) A lam f h = _
  rw [ht, hc, hm, hv']
  simp only [frozenSpatialResidual, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- If `P` is injective, then `(projectedEnergyGelfand P hP).j ((projectedEnergyRange
P).orthogonalProjectionOnto F) x` equals `⟪P x, F⟫_ℝ`. -/
private theorem projectedEnergyGelfand_j_projected {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : E →L[ℝ] H) (hP : Function.Injective P) (F : H) (x : E) :
    (projectedEnergyGelfand P hP).j ((projectedEnergyRange P).orthogonalProjectionOnto F) x =
      ⟪P x, F⟫_ℝ := by
  rw [GelfandTriple.j_apply, real_inner_comm]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

/-- If `P` is injective, then `(projectedEnergyGelfand P hP).jι u x` equals `⟪P x, P u⟫_ℝ`. -/
private theorem projectedEnergyGelfand_jι {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : E →L[ℝ] H) (hP : Function.Injective P) (u x : E) :
    (projectedEnergyGelfand P hP).jι u x = ⟪P x, P u⟫_ℝ :=
  (GelfandTriple.jι_apply _ _ _).trans (real_inner_comm _ _)

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- A projected transposition solution has a dual time derivative and
attains the projected datum in the (6.3) energy pivot. -/
theorem projected_solution_memW {K : CollisionKernel 3}
    {s γ T κ lam M k : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (f₀ : J[m₀, k]) (hT : 0 < T) (hM : 0 ≤ M)
    {g : ℝ → J[m₀, k]} {u : ℝ → U[m₀, k, A]}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hgr : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).IsReal ∧ ‖g t‖ ≤ M) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let f (t : ℝ) := I (u t).val.val
    let P := projectedEnergyInjection m₀ k A
    let G := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
    let w (t : ℝ) := projectedEvolutionRHS A hr κ lam Q (g t) (u t)
    (∀ n ∈ A, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (f t) n φ (η t) (deriv η t)) =
        η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
          (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) →
    G.MemW 0 T 2 2 u w ∧
      ‖G.continuousRep 0 T u 0‖ ^ 2 ≤ f₀.energy := by
  intro I f P G w heq
  letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let H := projectedEnergyRange P
  haveI : H.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace H
  let F₀ := weightedEnergyToRange 0 m₀ k f₀
  let u₀ : H := H.orthogonalProjectionOnto F₀
  have hw₂ : MemLp w 2 ν := memLp_projectedEvolutionRHS A hr κ lam Q hM hg
    (hgr.mono fun _ h => h.2) hu
  have hf : MemLp f 2 ν := I.comp_memLp' ((projectedViscousVal m₀ k A).comp_memLp' hu)
  let ιtest : ProjectedSchwartzTest m₀ k A → U[m₀, k, A] := Subtype.val
  have htest := denseRange_projectedSchwartzTest m₀ k A hA
  have hweak (x : ProjectedSchwartzTest m₀ k A)
      (η : 𝓢(ℝ, ℝ)) (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T) :
      (∫ t in Ioo 0 T, deriv η t * G.jι (u t) (ιtest x)) +
        (∫ t in Ioo 0 T, η t * w t (ιtest x)) = -η 0 * G.j u₀ (ιtest x) := by
    let v := ιtest x
    have hx : ∃ ψ : Λ → S, HasSchwartzTopCoeffs v.val.val ψ ∧ ∀ n ∉ A, ψ n = 0 := x.property
    obtain ⟨ψ, hψ, hψ₀⟩ := hx
    let z := I v.val.val
    let tₙ (n : Λ) := weightedAdjointModeTest m₀ k n (ψ n)
    have hψI : HasSchwartzTopCoeffs z ψ :=
      hasSchwartzTopCoeffs_inclusion (by norm_num) (le_add_of_nonneg_right (by positivity)) hψ
    have hj (y : J[m₀, k]) :
        ⟪P v, weightedEnergyToRange 0 m₀ k y⟫_ℝ =
          ∑ n ∈ A, (y.moment n (tₙ n)).re :=
      weightedEnergyToRange_inner_eq_moments A z y ψ hψI hψ₀
    have hPinj : Function.Injective P := projectedEnergyInjection_injective m₀ k A
    have hinit : ∑ n ∈ A, (f₀.moment n (tₙ n)).re = G.j u₀ v :=
      (hj f₀).symm.trans (projectedEnergyGelfand_j_projected P hPinj F₀ v).symm
    have hpivot (t : ℝ) : ∑ n ∈ A, ((f t).moment n (tₙ n)).re = G.jι (u t) v :=
      (hj (f t)).symm.trans (projectedEnergyGelfand_jι P hPinj (u t) v).symm
    let e (t : ℝ) := deriv η t * G.jι (u t) v
    let y (t : ℝ) := η t * w t v
    let r (n : Λ) (t : ℝ) := separatedAdjointResidual K κ lam (g t) (f t) n (tₙ n)
      (η t) (deriv η t)
    let q (n : Λ) (t : ℝ) := η t * (collisionMoment K n (tₙ n) (g t).perturbation
      (fun _ => stdMaxwellian 3)).re
    have ht (n : Λ) := integrable_separatedAdjointResidual (κ := κ) (lam := lam)
      hK hk hs hγ.le hγ₁ hkin (hw.trans_le (commonWeight_le m₀ k none))
      g f n (tₙ n) η hg hf
    let L := ContinuousLinearMap.apply ℝ ℝ v
    have hηb : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
    have hηb' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
      (memLp_top_of_bound (SchwartzMap.derivCLM ℝ ℝ η).continuous.aestronglyMeasurable
        (SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ η)) (ae_of_all _
        (SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ η)))).ae_eq
          (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
    have he : Integrable e ν := (((L.comp G.jι).comp_memLp' hu).integrable
      (by norm_num)).mul_of_top_right hηb'
    have hy : Integrable y ν := ((L.comp_memLp' hw₂).integrable
      (by norm_num)).mul_of_top_right hηb
    refine time_tests_of_sum_residual A he hy (fun n _ => (ht n).1) (fun n _ => (ht n).2)
      hinit (fun n hn => heq n hn (tₙ n) η hη hηT) ?_
    filter_upwards [hgr] with t ht
    have hn := projectedEvolutionRHS_eq_moments (κ := κ) (lam := lam) hK hfwd hk hkin
      hs₀ hs hγ hγ₁ hw A hA hA₀ hr Q (g t) ht.1 (u t) v ψ hψ
    change (∑ n ∈ A, r n t) = -(e t + y t) + ∑ n ∈ A, q n t
    change w t v = _ at hn
    rw [show e t = deriv η t * ∑ n ∈ A, ((f t).moment n (tₙ n)).re by rw [hpivot],
      show y t = η t * w t v from rfl, hn]
    simp only [r, q, tₙ, separatedAdjointResidual, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  obtain ⟨hW, hTrace⟩ := memW_and_trace_of_separated_tests G hT u₀ hu hw₂ ιtest htest hweak
  refine ⟨hW, ?_⟩
  rw [hTrace, ← norm_sq_weightedEnergyToRange f₀]
  have hN : ‖u₀‖ ≤ ‖F₀‖ := Submodule.norm_orthogonalProjectionOnto_apply_le H F₀
  exact pow_le_pow_left₀ (norm_nonneg u₀) hN 2

end KineticTheory.Boltzmann.AMSY
