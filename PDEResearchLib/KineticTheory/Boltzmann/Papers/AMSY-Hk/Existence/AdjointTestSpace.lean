import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidualSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The real linear test space for the viscous transposition argument -/

open MeasureTheory Set Filter PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- One separated test in the initial-value formulation in §7. -/
structure AdjointSeparatedTest (T : ℝ) where
  /-- The spatial Fourier frequency of the separated test. -/
  mode : Λ
  /-- The Schwartz velocity factor of the separated test. -/
  velocity : S
  /-- The real Schwartz time factor of the separated test. -/
  time : 𝓢(ℝ, ℝ)
  /-- `time` has compact support. -/
  compact : HasCompactSupport time
  /-- The topological support of `time` is contained in `Iio T`. -/
  tsupport_subset : tsupport time ⊆ Iio T

/-- The real vector space spanned by the real combinations of the
separated tests and their conjugate reflected tests. -/
abbrev AdjointTestSpace (T : ℝ) := AdjointSeparatedTest T →₀ ℝ

/-- The original test frequency or its negative, as selected by the reflection flag. -/
def AdjointSeparatedTest.reflectedMode {T : ℝ} (i : AdjointSeparatedTest T) (b : Bool) : Λ :=
  if b then -i.mode else i.mode

/-- The original Schwartz velocity test or its complex conjugate, as selected by the reflection
flag. -/
def AdjointSeparatedTest.reflectedVelocity {T : ℝ} (i : AdjointSeparatedTest T) (b : Bool) : S :=
  if b then SchwartzMap.conjCLM i.velocity else i.velocity

/-- The support indices of the test together with both choices of reflection. -/
def AdjointTestSpace.indices {T : ℝ} (F : AdjointTestSpace T) :
    Finset (AdjointSeparatedTest T × Bool) :=
  F.support ×ˢ Finset.univ

/-- The time factor of a separated test multiplied by its coefficient in `F`. -/
def AdjointTestSpace.scalarTime {T : ℝ} (F : AdjointTestSpace T)
    (i : AdjointSeparatedTest T × Bool) (t : ℝ) : ℝ :=
  F i.1 * i.1.time t

set_option synthInstance.maxHeartbeats 150000 in
/-- The smooth field corresponding to a finite real test, at any of the
velocity orders and weights used in the adjoint estimate. -/
def AdjointTestSpace.realized {T : ℝ} (F : AdjointTestSpace T) (s : ℝ) (m₀ : ℝ≥0)
    (k : ℝ) (t : ℝ) : WeightedJet s m₀ k :=
  adjointTimeTestJet s m₀ k F.indices
    (fun i => i.1.reflectedMode i.2) F.scalarTime (fun i => i.1.reflectedVelocity i.2) t

/-- A finite sum of real jets is real. -/
private theorem isReal_finsetSum {ι : Type*} {s k : ℝ} {m₀ : ℝ≥0}
    (A : Finset ι) (f : ι → WeightedJet s m₀ k) (hf : ∀ i ∈ A, (f i).IsReal) :
    (∑ i ∈ A, f i).IsReal := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using WeightedJet.isReal_zero s m₀ k
  | insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- `r • (v + w)` equals `r • w + r • v`. -/
private theorem smul_add_reversed {R E : Type*} [AddCommMonoid E] [DistribSMul R E]
    (r : R) (v w : E) : r • (v + w) = r • w + r • v :=
  (smul_add r v w).trans (add_comm _ _)

set_option synthInstance.maxHeartbeats 150000 in
/-- Pairing a mode with its conjugate reflection and scaling by a real coefficient gives a real
jet. -/
private theorem isReal_smul_mode_pair {s k : ℝ} {m₀ : ℝ≥0}
    (v w : WeightedJet s m₀ k) (h : (v + w).IsReal) (r : ℝ) :
    (((r : ℂ) • w) + ((r : ℂ) • v)).IsReal :=
  smul_add_reversed (r : ℂ) v w ▸ h.real_smul r

set_option synthInstance.maxHeartbeats 150000 in
/-- The jet realized by a finite sum of real separated adjoint tests is real. -/
theorem AdjointTestSpace.realized_isReal {T : ℝ} (F : AdjointTestSpace T)
    (s : ℝ) (m₀ : ℝ≥0) (k t : ℝ) : (F.realized s m₀ k t).IsReal := by
  unfold AdjointTestSpace.realized adjointTimeTestJet AdjointTestSpace.indices
  rw [Finset.sum_product]
  apply isReal_finsetSum
  intro i _
  rw [Fintype.sum_bool]
  let v : WeightedJet s m₀ k := WeightedJet.singleSpatialMode i.mode
    (WeightedBesselPotentialSpace.ofSchwartz i.velocity)
  let w : WeightedJet s m₀ k := WeightedJet.singleSpatialMode (-i.mode)
    (WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM i.velocity))
  change ((((F i * i.time t : ℝ) : ℂ) • w) + (((F i * i.time t : ℝ) : ℂ) • v)).IsReal
  exact isReal_smul_mode_pair v w (WeightedJet.isReal_add_conjugate_mode i.mode i.velocity) _

/-- `F.scalarTime i` is continuously differentiable. -/
theorem AdjointTestSpace.scalarTime_contDiff {T : ℝ} (F : AdjointTestSpace T)
    (i : AdjointSeparatedTest T × Bool) : ContDiff ℝ 1 (F.scalarTime i) :=
  contDiff_const.mul (i.1.time.smooth 1)

/-- `F.scalarTime i T` vanishes. -/
theorem AdjointTestSpace.scalarTime_terminal {T : ℝ} (F : AdjointTestSpace T)
    (i : AdjointSeparatedTest T × Bool) : F.scalarTime i T = 0 := by
  have hT : T ∉ tsupport i.1.time := fun h => (lt_irrefl T) (i.1.tsupport_subset h)
  simp only [AdjointTestSpace.scalarTime, image_eq_zero_of_notMem_tsupport hT, mul_zero]

/-- If `∀ i ∈ A, Continuous (c i)`, then `(fun t => ∑ i ∈ A, c i t • u i)` is continuous. -/
private theorem continuous_finsetSum_smul {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : Finset ι) (c : ι → ℝ → ℂ) (u : ι → E)
    (hc : ∀ i ∈ A, Continuous (c i)) :
    Continuous (fun t => ∑ i ∈ A, c i t • u i) :=
  continuous_finsetSum A fun i hi => (hc i hi).smul continuous_const

set_option synthInstance.maxHeartbeats 150000 in
/-- `F.realized s m₀ k` is continuous. -/
theorem AdjointTestSpace.continuous_realized {T : ℝ} (F : AdjointTestSpace T)
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Continuous (F.realized s m₀ k) := by
  let u (i : AdjointSeparatedTest T × Bool) : WeightedJet s m₀ k :=
    WeightedJet.singleSpatialMode (i.1.reflectedMode i.2)
      (WeightedBesselPotentialSpace.ofSchwartz (i.1.reflectedVelocity i.2))
  let c (i : AdjointSeparatedTest T × Bool) (t : ℝ) : ℂ := F.scalarTime i t
  have hc (i : AdjointSeparatedTest T × Bool) : Continuous (c i) :=
    Complex.continuous_ofReal.comp (F.scalarTime_contDiff i).continuous
  exact continuous_finsetSum_smul F.indices c u (fun i _ => hc i)

/-- The derivative of `F.scalarTime i` at `t` equals `F i.1 * deriv i.1.time t`. -/
private theorem deriv_adjoint_scalarTime {T : ℝ} (F : AdjointTestSpace T)
    (i : AdjointSeparatedTest T × Bool) (t : ℝ) :
    deriv (F.scalarTime i) t = F i.1 * deriv i.1.time t := by
  let η : ℝ → ℝ := i.1.time
  change deriv (fun τ => F i.1 * η τ) t = F i.1 * deriv η t
  exact deriv_const_mul (d := η) (F i.1) (i.1.time.differentiable t)

set_option synthInstance.maxHeartbeats 150000 in
/-- Summing the reflected terms of a finite adjoint test recovers the sum of the real separated
residuals. -/
private theorem AdjointTestSpace.sum_reflected_residual {K : CollisionKernel 3} {T κ lam k : ℝ}
    {m₀ : ℝ≥0} (F : AdjointTestSpace T) (g f : WeightedJet 0 m₀ k) (hf : f.IsReal) (t : ℝ) :
    (∑ i ∈ F.indices,
      separatedAdjointResidual K κ lam g f (i.1.reflectedMode i.2)
        (weightedAdjointModeTest m₀ k (i.1.reflectedMode i.2)
          (i.1.reflectedVelocity i.2)) (F.scalarTime i t) (deriv (F.scalarTime i) t)) =
      ∑ i ∈ F.support, (2 * F i) * separatedAdjointResidual K κ lam g f i.mode
        (weightedAdjointModeTest m₀ k i.mode i.velocity) (i.time t) (deriv i.time t) := by
  rw [AdjointTestSpace.indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [AdjointSeparatedTest.reflectedMode, AdjointSeparatedTest.reflectedVelocity,
    Bool.false_eq_true, ite_false, if_true, deriv_adjoint_scalarTime, AdjointTestSpace.scalarTime,
    weightedAdjointModeTest_neg_conj]
  rw [separatedAdjointResidual_neg_conj _ _ _ _ _ hf]
  unfold separatedAdjointResidual
  ring

/-- `(⇑(∑ i ∈ D, A i)) =ᵐ[ν] fun t => ∑ i` belongs to `D, A i t`. -/
private theorem coeFn_finsetSum_lp {ι H X : Type*} [NormedAddCommGroup H] [MeasurableSpace X]
    {ν : Measure X} (D : Finset ι) (A : ι → Lp H 2 ν) :
    (⇑(∑ i ∈ D, A i)) =ᵐ[ν] fun t => ∑ i ∈ D, A i t := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero H 2 ν).trans (ae_of_all _ fun _ => (Finset.sum_empty).symm)
  | insert i D hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (A i) (∑ j ∈ D, A j), ih] with t ht hD
    rw [ht, Pi.add_apply, hD, Finset.sum_insert hi]

/-- `(⇑(Finsupp.linearCombination ℝ A F)) =ᵐ[ν] fun t => ∑ i` belongs to `F.support, F i • A i t`.
-/
private theorem coeFn_linearCombination_lp {ι H X : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace X] {ν : Measure X} (A : ι → Lp H 2 ν)
    (F : ι →₀ ℝ) :
    (⇑(Finsupp.linearCombination ℝ A F)) =ᵐ[ν] fun t => ∑ i ∈ F.support, F i • A i t := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have h (i : ι) : (⇑(F i • A i)) =ᵐ[ν] fun t => F i • A i t :=
    Lp.coeFn_smul (F i) (A i)
  have hA : ∀ᵐ t ∂ν, ∀ i ∈ F.support, (F i • A i) t = F i • A i t := by
    exact (ae_ball_iff F.support.finite_toSet.countable).2 fun i _ => h i
  filter_upwards [coeFn_finsetSum_lp F.support (fun i => F i • A i), hA] with t ht hf
  exact ht.trans (Finset.sum_congr rfl hf)

/-- If `∀ i, ∃ R : ℝ → H, MemLp R 2 μ ∧ ∀ t u, ⟪R t, u⟫_ℝ = a i t u`, then there exists `L : (ι →₀
ℝ) →ₗ[ℝ] Lp H 2 μ` such that for every `F`, for almost every `t` with respect to `μ`, for every `u
: H`, `⟪L F t, u⟫_ℝ` expands as the sum `∑ i ∈ F.support, (2 * F i) * a i t u`. -/
theorem exists_l2_linearCombination_real_representation
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure ℝ} {a : ι → ℝ → H → ℝ}
    (hR : ∀ i, ∃ R : ℝ → H, MemLp R 2 μ ∧ ∀ t u, ⟪R t, u⟫_ℝ = a i t u) :
    ∃ L : (ι →₀ ℝ) →ₗ[ℝ] Lp H 2 μ, ∀ F, ∀ᵐ t ∂μ, ∀ u : H,
      ⟪L F t, u⟫_ℝ = ∑ i ∈ F.support, (2 * F i) * a i t u := by
  choose R hR₀ hRe using hR
  let A (i : ι) : Lp H 2 μ := (2 : ℝ) • (hR₀ i).toLp (R i)
  refine ⟨Finsupp.linearCombination ℝ A, fun F => ?_⟩
  have hA (i : ι) : (⇑(A i)) =ᵐ[μ] fun t => (2 : ℝ) • R i t := by
    change (⇑((2 : ℝ) • (hR₀ i).toLp (R i))) =ᵐ[μ] _
    exact (Lp.coeFn_smul (2 : ℝ) ((hR₀ i).toLp (R i))).trans
      ((hR₀ i).coeFn_toLp.fun_comp ((2 : ℝ) • ·))
  have hAf : ∀ᵐ t ∂μ, ∀ i ∈ F.support, A i t = (2 : ℝ) • R i t :=
    (ae_ball_iff F.support.finite_toSet.countable).2 fun i _ => hA i
  filter_upwards [coeFn_linearCombination_lp A F, hAf] with t ht hAt u
  rw [ht, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hAt i hi, smul_smul, real_inner_smul_left, hRe i t u, mul_comm (F i) 2]

/-- The real weighted jet space `WeightedJet.realSubmodule 1 m (w + 3 * m)`. -/
local notation "RJet(" m ", " w ")" => WeightedJet.realSubmodule 1 m (w + 3 * m)

/-- Pointwise action of a linear test image on a finite sum of separated tests. -/
def AdjointTestSpace.Represents {T : ℝ} {μ : Measure ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : AdjointTestSpace T →ₗ[ℝ] Lp H 2 μ)
    (a : AdjointSeparatedTest T → ℝ → H → ℝ) : Prop :=
  ∀ F : AdjointTestSpace T, ∀ᵐ t ∂μ, ∀ u : H,
    ⟪L F t, u⟫_ℝ = ∑ i ∈ F.support, (2 * F i) * a i t u

/-- The adjoint functional admits a linear image in the viscous time space. -/
def AdjointTestSpace.HasImage {T : ℝ} {μ : Measure ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : AdjointSeparatedTest T → ℝ → H → ℝ) : Prop :=
  ∃ L : AdjointTestSpace T →ₗ[ℝ] Lp H 2 μ, AdjointTestSpace.Represents L a

set_option synthInstance.maxHeartbeats 150000 in
/-- Separated adjoint functional in the viscous Hilbert space. -/
def adjointGeneratorResidual {K : CollisionKernel 3} {k T : ℝ} {m₀ : ℝ≥0}
    (κ lam : ℝ) (g : ℝ → WeightedJet 0 m₀ k) (i : AdjointSeparatedTest T)
    (t : ℝ) (u : RJet(m₀, k)) : ℝ :=
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  separatedAdjointResidual K κ lam (g t) (I u.val) i.mode
    (weightedAdjointModeTest m₀ k i.mode i.velocity) (i.time t) (deriv i.time t)

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Choose Riesz representatives on the generators and extend linearly
to the finite real smooth tests. -/
theorem exists_adjoint_testSpace_image {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    {g : ℝ → WeightedJet 0 m₀ k} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    @AdjointTestSpace.HasImage T (volume.restrict (Ioo 0 T)) RJet(m₀, k)
      (RJet(m₀, k)).normedAddCommGroup
      (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
      (adjointGeneratorResidual (K := K) (T := T) κ lam g) := by
  let ν := volume.restrict (Ioo 0 T)
  have hR (i : AdjointSeparatedTest T) : ∃ R : ℝ → RJet(m₀, k), MemLp R 2 ν ∧ ∀ t u,
      ⟪R t, u⟫_ℝ = adjointGeneratorResidual (K := K) κ lam g i t u :=
    exists_real_viscous_residual hK hk hs hγ hγ₁ hkin hw i.mode
      (weightedAdjointModeTest m₀ k i.mode i.velocity) i.time hg
  exact @exists_l2_linearCombination_real_representation (AdjointSeparatedTest T) RJet(m₀, k)
    (RJet(m₀, k)).normedAddCommGroup
    (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)) ν _ hR

set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ r` and `k ≤ l`, then `WeightedJet.inclusion hs hk (F.realized r m₀ l t)` equals
`F.realized s m₀ k t`. -/
theorem AdjointTestSpace.inclusion_realized {T : ℝ} (F : AdjointTestSpace T)
    {s r k l : ℝ} {m₀ : ℝ≥0} (hs : s ≤ r) (hk : k ≤ l) (t : ℝ) :
    WeightedJet.inclusion hs hk (F.realized r m₀ l t) = F.realized s m₀ k t := by
  apply WeightedJet.component_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedJet.toDistribution_coeff_inclusion]
  dsimp only
  unfold AdjointTestSpace.realized
  rw [phaseFourierCoeff_adjointTimeTestJet, phaseFourierCoeff_adjointTimeTestJet,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

set_option synthInstance.maxHeartbeats 150000 in
/-- The real smooth test in the viscous Hilbert space. -/
def AdjointTestSpace.realizedViscous {T : ℝ} (F : AdjointTestSpace T)
    (m₀ : ℝ≥0) (k t : ℝ) : RJet(m₀, k) :=
  ⟨F.realized 1 m₀ (k + 3 * m₀) t, F.realized_isReal _ _ _ _⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- The grouped Fourier residual is the finite sum of separated
evaluations on the same real test in the viscous space. -/
theorem AdjointTestSpace.adjointResidualEnergy_eq_generatorSum {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g : ℝ → WeightedJet 0 m₀ k) (F : AdjointTestSpace T) (t : ℝ) :
    let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
    let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
    adjointTimeResidualEnergy K κ lam (g t) (F.realized 0 m₀ k t) (F.indices.image n)
      (adjointTimeCoeffs F.indices n F.scalarTime φ t)
      (adjointTimeCoeffs F.indices n (fun i τ => deriv (F.scalarTime i) τ) φ t) =
    ∑ i ∈ F.support, (2 * F i) *
      adjointGeneratorResidual (K := K) κ lam g i t (F.realizedViscous m₀ k t) := by
  intro n φ
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hI : I (F.realizedViscous m₀ k t).val = F.realized 0 m₀ k t :=
    F.inclusion_realized (by norm_num) (le_add_of_nonneg_right (by positivity)) t
  simp only [adjointGeneratorResidual]
  change _ = ∑ i ∈ F.support, (2 * F i) * separatedAdjointResidual K κ lam (g t)
    (I (F.realizedViscous m₀ k t).val) i.mode
      (weightedAdjointModeTest m₀ k i.mode i.velocity) (i.time t) (deriv i.time t)
  rw [hI, adjointTimeResidualEnergy_eq_sum hK hk hs hγ hγ₁ hkin hw]
  exact F.sum_reflected_residual (g t) (F.realized 0 m₀ k t) (F.realized_isReal 0 m₀ k t) t

set_option synthInstance.maxHeartbeats 150000 in
/-- The diagonal evaluation used in (7.9) is the viscous Hilbert pairing
with the linear image of the same finite real test. -/
theorem AdjointTestSpace.adjointResidualEnergy_eq_inner {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g : ℝ → WeightedJet 0 m₀ k) (F : AdjointTestSpace T) :
    let μ := volume.restrict (Icc (0 : ℝ) T)
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
    let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
    let u := F.realizedViscous m₀ k
    ∀ R : ℝ → RJet(m₀, k),
      (∀ᵐ t ∂μ, ⟪R t, u t⟫_ℝ = ∑ i ∈ F.support, (2 * F i) *
        separatedAdjointResidual K κ lam (g t) (I (u t).val) i.mode
          (weightedAdjointModeTest m₀ k i.mode i.velocity) (i.time t) (deriv i.time t)) →
      ∀ᵐ t ∂μ, adjointTimeResidualEnergy K κ lam (g t) (F.realized 0 m₀ k t) (F.indices.image n)
        (adjointTimeCoeffs F.indices n F.scalarTime φ t)
        (adjointTimeCoeffs F.indices n (fun i τ => deriv (F.scalarTime i) τ) φ t) =
        ⟪R t, u t⟫_ℝ := by
  intro μ I n φ u R hR
  filter_upwards [hR] with t ht
  rw [ht]
  exact F.adjointResidualEnergy_eq_generatorSum hK hk hs hγ hγ₁ hkin hw g t

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `WeightedJet.realSubmodule s m₀ k`. -/
local instance (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (WeightedJet.realSubmodule s m₀ k) :=
  WeightedJet.realSubmoduleInnerProductSpace s m₀ k

/-- Assume `0 ≤ E`, `0 ≤ D`, `0 ≤ κ`, and `E + 2 * κ * D ≤ b`. Then `E` is bounded above by `b`
and `κ * D` is bounded above by `b`. -/
private theorem split_adjoint_energy_bound {E D κ b : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hκ : 0 ≤ κ) (h : E + 2 * κ * D ≤ b) : E ≤ b ∧ κ * D ≤ b := by
  have hd := mul_nonneg hκ hD
  constructor <;> linarith

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The adjoint residual controls both the initial energy and the time-integrated viscous energy
of the realized test. -/
theorem AdjointTestSpace.energy_le_residual {K : CollisionKernel 3}
    {s γ k T κ lam δ A₀ C : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hA₀ : 0 ≤ A₀)
    (hT : 0 ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (hNorm : ∀ f : WeightedJet 1 m₀ (k + 3 * m₀), ‖f‖ ^ 2 ≤ C * f.energy)
    (F : AdjointTestSpace T) (R : ℝ → RJet(m₀, k))
    (hR : MemLp R 2 (volume.restrict (Ioo 0 T)))
    (hL : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ⟪R t, F.realizedViscous m₀ k t⟫_ℝ = ∑ i ∈ F.support, (2 * F i) *
        adjointGeneratorResidual (K := K) κ lam g i t (F.realizedViscous m₀ k t)) :
    let a (t : ℝ) := (2 * A₀) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
    let M := ((2 * Real.exp (∫ τ in 0..T, a τ)) ^ 2 / (8 * κ)) * C
    let b := M * (eLpNorm R 2 (volume.restrict (Ioo 0 T))).toReal ^ 2
    (F.realized 0 m₀ k 0).energy ≤ b ∧
      κ * (∫ τ in 0..T, (F.realized 1 m₀ (k + 3 * m₀) τ).energy) ≤ b := by
  intro a M b
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  let u := F.realizedViscous m₀ k
  have huv (t : ℝ) : ‖u t‖ ^ 2 ≤ C * (F.realized 1 m₀ (k + 3 * m₀) t).energy := hNorm _
  have hrel := F.adjointResidualEnergy_eq_inner hK hk hs hγ hγ₁ hkin hw g R hL
  have hb := @adjointTime_hilbert_estimate K (AdjointSeparatedTest T × Bool) RJet(m₀, k)
    (RJet(m₀, k)).normedAddCommGroup
    (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
    s γ k T κ lam δ A₀ C m₀ hcoll hA₀ hT hκ hC hLam g G hgp hGp hg
    F.indices n F.scalarTime φ (fun i _ => F.scalarTime_contDiff i)
    (fun i _ => F.scalarTime_terminal i)
    u R hR (fun t => F.realized_isReal s m₀ (k + γ / 2) t)
    (fun t _ => huv t) hrel 0 ⟨le_rfl, hT⟩
  exact split_adjoint_energy_bound (adjoint_energy_nonneg _) (intervalIntegral.integral_nonneg hT
    fun t _ => adjoint_energy_nonneg (F.realized 1 m₀ (k + 3 * m₀) t)) hκ.le hb

end KineticTheory.Boltzmann.AMSY
