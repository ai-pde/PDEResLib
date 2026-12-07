import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointSourceModes
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import Mathlib.MeasureTheory.Function.Holder

/-! # The initial trace and the Maxwellian source in the data functional -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- Sum linear velocity tests after grouping the adjoint tests by their spatial mode. -/
theorem sum_weightedAdjointMode_linear {ι : Type*} {m₀ : ℝ≥0} {k t : ℝ}
    (L : Λ → S →ₗ[ℝ] ℂ) (D : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S) :
    (∑ j ∈ D.image n, L j (weightedAdjointModeTest m₀ k j (adjointTimeCoeffs D n η φ t j))) =
      ∑ i ∈ D, (η i t : ℂ) * L (n i) (weightedAdjointModeTest m₀ k (n i) (φ i)) := by
  calc
    _ = ∑ j ∈ D.image n, ∑ i ∈ D with n i = j,
        (η i t : ℂ) * L j (weightedAdjointModeTest m₀ k j (φ i)) := by
      apply Finset.sum_congr rfl
      intro j _
      change L j (weightedAdjointModeTestₗ m₀ k j (∑ i ∈ D with n i = j, η i t • φ i)) = _
      simp only [map_sum, map_smul, weightedAdjointModeTestₗ_apply, Complex.real_smul]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem n hi)]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

/-- The collision source at mode `n` as a real-linear functional on Schwartz velocity tests. -/
private def sourceOnSchwartz {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g : WeightedJet 0 m₀ k) (n : Λ) :
    S →ₗ[ℝ] ℂ :=
  (collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n
    (g.component none) (maxwellianPhase _)).restrictScalars ℝ

/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `s < 1`, `0 ≤ γ`, `γ ≤ 1`, `∀ r ≥
0, K.kin r = r ^ γ`, and `9 / 2 < derivativeWeight m₀ k none`. Then `sourceOnSchwartz hK hk hs hγ
hγ₁ hkin hw g n φ` equals `collisionMoment K n φ g.perturbation (fun _ => stdMaxwellian 3)`. -/
private theorem sourceOnSchwartz_apply {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g : WeightedJet 0 m₀ k) (n : Λ) (φ : S) :
    sourceOnSchwartz hK hk hs hγ hγ₁ hkin hw g n φ =
      collisionMoment K n φ g.perturbation (fun _ => stdMaxwellian 3) :=
  collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ hγ₁ hkin hw (g.component none) n φ

/-- The source moment of a finite real test, with the Fourier frequencies
grouped as in the pointwise source bound. -/
def AdjointTestSpace.sourceMoment {K : CollisionKernel 3} {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) (g : WeightedJet 0 m₀ k) (t : ℝ) : ℝ :=
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  (∑ j ∈ F.indices.image n, collisionMoment K j
    (weightedAdjointModeTest m₀ k j (adjointTimeCoeffs F.indices n F.scalarTime φ t j))
    g.perturbation (fun _ => stdMaxwellian 3)).re

/-- The initial moment of a finite real test. -/
def AdjointTestSpace.initialMoment {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) (f₀ : WeightedJet 0 m₀ k) : ℝ :=
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  (∑ j ∈ F.indices.image n, f₀.moment j
    (weightedAdjointModeTest m₀ k j (adjointTimeCoeffs F.indices n F.scalarTime φ 0 j))).re

/-- The source moment of a finite adjoint test is the sum of the real separated source moments
over its support. -/
theorem AdjointTestSpace.sourceMoment_eq_sum {K : CollisionKernel 3}
    {s γ T k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (F : AdjointTestSpace T) (g : WeightedJet 0 m₀ k) (t : ℝ) :
    F.sourceMoment (K := K) g t = ∑ i ∈ F.support, (2 * F i) * i.time t *
      (collisionMoment K i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)
        g.perturbation (fun _ => stdMaxwellian 3)).re := by
  unfold AdjointTestSpace.sourceMoment
  simp_rw [← sourceOnSchwartz_apply hK hk hs hγ hγ₁ hkin hw g]
  rw [sum_weightedAdjointMode_linear, Complex.re_sum, AdjointTestSpace.indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [AdjointSeparatedTest.reflectedMode, AdjointSeparatedTest.reflectedVelocity,
    Bool.false_eq_true, ite_false, if_true, sourceOnSchwartz_apply,
    weightedAdjointModeTest_neg_conj,
    collisionMoment_neg_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.conj_re, AdjointTestSpace.scalarTime]
  ring

/-- The phase moment of a finite real adjoint test at an arbitrary time. -/
def AdjointTestSpace.fieldMoment {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) (f : WeightedJet 0 m₀ k) (t : ℝ) : ℝ :=
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  (∑ j ∈ F.indices.image n, f.moment j
    (weightedAdjointModeTest m₀ k j (adjointTimeCoeffs F.indices n F.scalarTime φ t j))).re

/-- If `f₀.IsReal`, then `F.fieldMoment f₀ t` expands as the sum `∑ i ∈ F.support, (2 * F i) *
i.time t * (f₀.moment i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re`. -/
theorem AdjointTestSpace.fieldMoment_eq_sum {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal) (t : ℝ) :
    F.fieldMoment f₀ t = ∑ i ∈ F.support, (2 * F i) * i.time t *
      (f₀.moment i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re := by
  unfold AdjointTestSpace.fieldMoment
  let L (j : Λ) : S →ₗ[ℝ] ℂ :=
    let c := phaseFourierCoeff 0 (derivativeWeight m₀ k none) j (f₀.component none)
    c.toDistribution.toLinearMap.restrictScalars ℝ
  have hL (j : Λ) (φ : S) : L j φ = f₀.moment j φ := rfl
  simp_rw [← hL]
  rw [sum_weightedAdjointMode_linear, Complex.re_sum, AdjointTestSpace.indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [AdjointSeparatedTest.reflectedMode, AdjointSeparatedTest.reflectedVelocity,
    Bool.false_eq_true, ite_false, if_true, hL, weightedAdjointModeTest_neg_conj,
    WeightedJet.moment_neg_conj hf₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.conj_re, AdjointTestSpace.scalarTime]
  ring

/-- If `f₀.IsReal`, then `F.initialMoment f₀` expands as the sum `∑ i ∈ F.support, (2 * F i) *
i.time 0 * (f₀.moment i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re`. -/
theorem AdjointTestSpace.initialMoment_eq_sum {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal) :
    F.initialMoment f₀ = ∑ i ∈ F.support, (2 * F i) * i.time 0 *
      (f₀.moment i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re := by
  exact F.fieldMoment_eq_sum f₀ hf₀ 0

/-- The absolute value of `(⟪f.component none, g.component none⟫_ℂ + ∑ ij : Second, ⟪f.component
(some (.inr ij)), g.component (some (.inr ij))⟫_ℂ).re` is bounded above by `√f.energy *
√g.energy`. -/
private theorem abs_re_energy_inner_le {s k : ℝ} {m₀ : ℝ≥0} (f g : WeightedJet s m₀ k) :
    |(⟪f.component none, g.component none⟫_ℂ +
      ∑ ij : Second, ⟪f.component (some (.inr ij)), g.component (some (.inr ij))⟫_ℂ).re| ≤
      √f.energy * √g.energy := by
  let j (i : Option Second) : SpatialDerivative := i.map Sum.inr
  let a (i : Option Second) := ‖f.component (j i)‖
  let b (i : Option Second) := ‖g.component (j i)‖
  let q (i : Option Second) := ⟪f.component (j i), g.component (j i)⟫_ℂ
  have hq : (∑ i : Option Second, q i) = ⟪f.component none, g.component none⟫_ℂ +
      ∑ ij : Second, ⟪f.component (some (.inr ij)), g.component (some (.inr ij))⟫_ℂ := by
    rw [Fintype.sum_option]; rfl
  have ha : ∑ i : Option Second, a i ^ 2 = f.energy := by rw [Fintype.sum_option]; rfl
  have hb : ∑ i : Option Second, b i ^ 2 = g.energy := by rw [Fintype.sum_option]; rfl
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Option Second)) a b
  rw [ha, hb] at hc
  rw [← hq]
  exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => norm_inner_le_norm (f.component (j i))
      (g.component (j i))).trans hc))

/-- The absolute value of `F.initialMoment f₀` is bounded above by `√(F.realized 0 m₀ k 0).energy
* √f₀.energy`. -/
theorem AdjointTestSpace.abs_initialMoment_le {T k : ℝ} {m₀ : ℝ≥0}
    (F : AdjointTestSpace T) (f₀ : WeightedJet 0 m₀ k) :
    |F.initialMoment f₀| ≤ √(F.realized 0 m₀ k 0).energy * √f₀.energy := by
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  let D := F.indices.image n
  let P := adjointTimeCoeffs F.indices n F.scalarTime φ 0
  let h := F.realized 0 m₀ k 0
  have hP : ∀ j ∉ D, P j = 0 := adjointTimeCoeffs_eq_zero F.indices n F.scalarTime φ 0
  have hM := h.inner_energy_eq_sum_moment f₀ D P
    (phaseFourierCoeff_adjointTimeTestJet 0 m₀ k F.indices n F.scalarTime φ 0) hP
  change |(∑ j ∈ D, f₀.moment j (weightedAdjointModeTest m₀ k j (P j))).re| ≤ _
  rw [← hM]
  exact abs_re_energy_inner_le h f₀


set_option synthInstance.maxHeartbeats 150000 in
/-- The tested single-mode collision source against the Maxwellian is integrable on the open time
interval. -/
private theorem integrableOn_source_mode {K : CollisionKernel 3} {s γ T k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g : ℝ → WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun t => η t * (collisionMoment K n φ (g t).perturbation
      (fun _ => stdMaxwellian 3)).re) (Ioo 0 T) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  let J := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  let A := Complex.reCLM.comp L
  have hgi : Integrable (fun t => J (g t)) ν :=
    (WeightedJet.memLp_top_component hg).integrable (by norm_num)
  have hi := A.integrable_comp hgi
  have he (t : ℝ) : A (J (g t)) =
      (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re :=
    congrArg Complex.re (hL ((g t).component none)).2
  simp_rw [he] at hi
  exact hi.bdd_mul η.continuous.aestronglyMeasurable
    (ae_of_all _ fun t => SchwartzMap.norm_le_seminorm ℝ η t)

/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `s < 1`, `0 ≤ γ`, `γ ≤ 1`, `∀ r ≥
0, K.kin r = r ^ γ`, `9 / 2 < derivativeWeight m₀ k none`, and `g` belongs to $L^2$ with respect
to `volume.restrict (Ioo 0 T)`. Then `fun t => F.sourceMoment (K := K) (g t) t` is integrable on
`Ioo 0 T`. -/
theorem AdjointTestSpace.integrableOn_sourceMoment {K : CollisionKernel 3}
    {s γ T k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g : ℝ → WeightedJet 0 m₀ k) (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (F : AdjointTestSpace T) :
    IntegrableOn (fun t => F.sourceMoment (K := K) (g t) t) (Ioo 0 T) := by
  simp_rw [F.sourceMoment_eq_sum hK hk hs hγ hγ₁ hkin hw]
  refine integrable_finsetSum _ fun i _ => ?_
  have h := integrableOn_source_mode hK hk hs hγ hγ₁ hkin hw g hg i.mode
    (weightedAdjointModeTest m₀ k i.mode i.velocity) i.time
  simpa only [mul_assoc] using h.const_mul (2 * F i)

/-- Time integration of a finite adjoint source moment commutes with the sum over the support of
the test. -/
private theorem integral_sourceMoment_eq_sum {K : CollisionKernel 3}
    {s γ T k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g : ℝ → WeightedJet 0 m₀ k) (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (F : AdjointTestSpace T) :
    (∫ t in Ioo 0 T, F.sourceMoment (K := K) (g t) t) = ∑ i ∈ F.support, (2 * F i) *
      (∫ t in Ioo 0 T, i.time t *
        (collisionMoment K i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)
          (g t).perturbation (fun _ => stdMaxwellian 3)).re) := by
  simp_rw [F.sourceMoment_eq_sum hK hk hs hγ hγ₁ hkin hw, mul_assoc]
  rw [integral_finsetSum _]
  · simp only [integral_const_mul]
  · intro i _
    exact ((integrableOn_source_mode hK hk hs hγ hγ₁ hkin hw g hg i.mode
      (weightedAdjointModeTest m₀ k i.mode i.velocity) i.time).const_mul (F i)).const_mul 2

/-- The linear data functional in the real transposition argument. -/
def adjointDataFunctional (K : CollisionKernel 3) {T k : ℝ} {m₀ : ℝ≥0}
    (f₀ : WeightedJet 0 m₀ k) (g : ℝ → WeightedJet 0 m₀ k) : AdjointTestSpace T →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i : AdjointSeparatedTest T =>
    2 * (i.time 0 * (f₀.moment i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re +
      ∫ t in Ioo 0 T, i.time t * (collisionMoment K i.mode
        (weightedAdjointModeTest m₀ k i.mode i.velocity) (g t).perturbation
        (fun _ => stdMaxwellian 3)).re)

/-- The adjoint data functional splits into its initial moment and its time-integrated source
moment. -/
theorem adjointDataFunctional_eq {K : CollisionKernel 3}
    {s γ T k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal)
    (g : ℝ → WeightedJet 0 m₀ k) (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (F : AdjointTestSpace T) :
    adjointDataFunctional K f₀ g F =
      F.initialMoment f₀ + ∫ t in Ioo 0 T, F.sourceMoment (K := K) (g t) t := by
  rw [F.initialMoment_eq_sum f₀ hf₀, integral_sourceMoment_eq_sum hK hk hs hγ hγ₁ hkin hw g hg]
  rw [adjointDataFunctional, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul]; ring


/-- Assume `f` belongs to $L^2$ with respect to `ν`, `g` belongs to $L^2$ with respect to `ν`, `∀
x, 0 ≤ f x`, and `∀ x, 0 ≤ g x`. Then `(∫ x, f x * g x ∂ν)` is bounded above by `(eLpNorm f 2
ν).toReal * √(∫ x, g x ^ 2 ∂ν)`. -/
private theorem integral_real_product_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂ν) ≤
      (eLpNorm f 2 ν).toReal * √(∫ x, g x ^ 2 ∂ν) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) ν)
    (by simpa using hg : MemLp g (ENNReal.ofReal 2) ν)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf]
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- A pointwise product bound controls the integrated source by the product of the two time $L^2$
norms. -/
private theorem integral_source_profile_bound {ν : Measure ℝ} {f g p : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hp : Integrable p ν)
    (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    (h : ∀ᵐ t ∂ν, |p t| ≤ A * (f t * g t)) :
    |∫ t, p t ∂ν| ≤ (A * (eLpNorm f 2 ν).toReal) * √(∫ t, g t ^ 2 ∂ν) := by
  have hfg : Integrable (fun t => f t * g t) ν := hf.integrable_mul hg
  calc
    _ ≤ ∫ t, |p t| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ t, A * (f t * g t) ∂ν := integral_mono_ae hp.abs (hfg.const_mul A) h
    _ = A * ∫ t, f t * g t ∂ν := integral_const_mul _ _
    _ ≤ A * ((eLpNorm f 2 ν).toReal * √(∫ t, g t ^ 2 ∂ν)) :=
      mul_le_mul_of_nonneg_left (integral_real_product_le hf hg hf₀ hg₀) hA
    _ = _ := (mul_assoc _ _ _).symm

/-- There exists `C : ℝ` such that `C` is nonnegative and for every `u : E`, the norm of `J u` is
bounded above by `C * ‖u‖`. -/
private theorem exists_norm_le_map {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    (J : E →L[ℂ] F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, ‖J u‖ ≤ C * ‖u‖ :=
  ⟨‖J‖, norm_nonneg J, J.le_opNorm⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ 1` and `k + γ / 2 ≤ k + 3 * (m₀ : ℝ)`, then there exists `C : ℝ` such that `C` is
nonnegative and for every `u : WeightedJet 1 m₀ (k + 3 * m₀)`, the norm of `WeightedJet.inclusion
hs hw u` is bounded above by `C * ‖u‖`. -/
private theorem exists_adjoint_viscous_inclusion_le {s k γ : ℝ} {m₀ : ℝ≥0} (hs : s ≤ 1)
    (hw : k + γ / 2 ≤ k + 3 * (m₀ : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeightedJet 1 m₀ (k + 3 * m₀),
      ‖WeightedJet.inclusion hs hw u‖ ≤ C * ‖u‖ := by
  let J : WeightedJet 1 m₀ (k + 3 * m₀) →L[ℂ] WeightedJet s m₀ (k + γ / 2) :=
    WeightedJet.inclusion hs hw
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeightedJet 1 m₀ (k + 3 * m₀), ‖J u‖ ≤ C * ‖u‖
  exact exists_norm_le_map J

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The integrated adjoint source is bounded by a constant times the time $L^2$ norm of the
realized test. -/
theorem exists_adjoint_source_integral_le {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hm₀ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧ (G t).IsReal) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : AdjointTestSpace T,
      |∫ t in Ioo 0 T, F.sourceMoment (K := K) (g t) t| ≤
        M * √(∫ t in Ioo 0 T, ‖(F.realized 1 m₀ (k + 3 * m₀) t).val‖ ^ 2) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hshift : k + γ / 2 ≤ k + 3 * (m₀ : ℝ) := by linarith
  obtain ⟨C, hC, hNorm⟩ := exists_adjoint_viscous_inclusion_le (m₀ := m₀) hs.le hshift
  obtain ⟨A, hA, hsrc⟩ := exists_adjoint_source_modes_le (m₀ := m₀)
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  let M := (A * C) * (eLpNorm G 2 ν).toReal
  refine ⟨M, mul_nonneg (mul_nonneg hA hC) ENNReal.toReal_nonneg, fun F => ?_⟩
  let u (t : ℝ) := F.realized 1 m₀ (k + 3 * m₀) t
  let U (t : ℝ) := F.realized s m₀ (k + γ / 2) t
  have hU (t : ℝ) : ‖U t‖ ≤ C * ‖u t‖ := by
    have he : _ = U t := F.inclusion_realized hs.le hshift t
    exact (congrArg norm he.symm).le.trans (hNorm (u t))
  have hUp : MemLp u 2 ν := by
    rw [show ν = volume.restrict (Icc 0 T) from restrict_Ioo_eq_restrict_Icc]
    exact memLp_restrict_of_continuousOn isCompact_Icc
      (F.continuous_realized 1 m₀ (k + 3 * m₀)).continuousOn
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [commonWeight_le m₀ k none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hi := F.integrableOn_sourceMoment hK hk hs hγ.le hγ₁ hkin hr g hgp
  have hbd : ∀ᵐ t ∂ν, |F.sourceMoment (K := K) (g t) t| ≤
      (A * C) * (‖G t‖ * ‖u t‖) := by
    filter_upwards [hg] with t ⟨ht, hGt⟩
    have hp := hasSchwartzTopCoeffs_adjointTimeTest s m₀ (k + γ / 2)
      F.indices n F.scalarTime φ t
    have hb := hsrc (g t) (G t) (U t) ht hGt (F.indices.image n)
      (adjointTimeCoeffs F.indices n F.scalarTime φ t) hp
    refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
    exact (mul_le_mul_of_nonneg_left (hU t)
      (mul_nonneg hA (norm_nonneg (G t)))).trans_eq (by ring)
  have hb := integral_source_profile_bound (mul_nonneg hA hC) hGp.norm hUp.norm hi
    (fun t => norm_nonneg (G t)) (fun t => norm_nonneg (u t)) hbd
  rw [eLpNorm_norm] at hb
  change |∫ t in Ioo 0 T, F.sourceMoment (K := K) (g t) t| ≤
    M * √(∫ t in Ioo 0 T, ‖u t‖ ^ 2)
  exact hb


end KineticTheory.Boltzmann.AMSY
