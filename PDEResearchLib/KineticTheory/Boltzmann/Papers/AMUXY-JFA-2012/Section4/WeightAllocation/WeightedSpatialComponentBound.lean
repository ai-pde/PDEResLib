import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityProfileAllocation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialProducts

/-! # Derivative budgets in the weighted collision estimate

This file proves the single-term form of Proposition 4.6 in [AMUXY12] on the smooth core: for
`N ≥ 6`, `ℓ ≥ N`, multi-indices `a = (α₁, β₁)`, `b = (α₂, β₂)` with `|a| + |b| ≤ N`, and a test
weight `0 ≤ p ≤ ρ(ℓ - |β₂|)`,

  `|∫_x (T(∂^a f, ∂^b g, ∂^{β₃} μ^{1/2}), ⟨v⟩^p h) dx|`
  `  ≤ C (‖u‖ D(v)^{1/2} + D(u)^{1/2} ‖v‖) ‖h‖_{X⁰}`,

where `u`, `v` are the graph elements of `f`, `g` and `D` is the graph dissipation. As in the paper,
the proof distinguishes the order `|a|` of the first input: for `|a| ≤ 1` the first input is
bounded and Lipschitz in `v` uniformly in `x` (Sobolev embedding with three spare derivatives); for
`|a| = 2, 3` mixed allocations are used; for `|a| ≥ 4` the second input has at least two spare
derivatives and carries the `L^∞_x` bound.

## Main definitions

* `graphDissipation u`: `D(u)^{1/2}`.
* `IsSmoothGraphRepresentative u f`: the weighted components of `u` are the classical weighted
  derivatives `⟨v⟩^p ∂^a f`.

## Main results

* `IsPowerLawNonCutoff.exists_smoothDissipationProfile_le`, `smoothL2Profile_le`: the `L²_x` norms
  of the slice profiles of `⟨v⟩^p ∂^a f` are bounded by `D(u)^{1/2}` and `‖u‖`.
* `IsPowerLawNonCutoff.exists_weightedPhaseComponent_le`: the estimate displayed above.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "ν" => (volume : Measure V)
local notation "L₂" => fun (F : V → ℝ≥0∞) => eLpNorm F 2 ν
local notation "J" => velocityDissipationProfile
/-- The square root of the sum of the weighted collision energies:
`D(u)^{1/2} = (∑ ∫ |||⟨v⟩^{ρ(ℓ-|β|)} ∂^α_β u(x, ·)|||² dx)^{1/2}`. -/
def graphDissipation {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (u : MixedDerivativeGraph K n ρ ℓ) : ℝ≥0∞ :=
  phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ)

/-- The graph dissipation of an element of the dissipation space is finite. -/
theorem graphDissipation_ne_top {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (u : MixedDerivativeGraph K n ρ ℓ) : graphDissipation u ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) u.finite_dissipation

/-- The slice profile `x ↦ |||⟨v⟩^p ∂^a f(x, ·)|||`. -/
private def weightedProfile (K : CollisionKernel 3) (f : Phase → ℝ) (a : A) (p : ℝ) :=
  J K (phaseBracketMul p (smoothPhaseDerivatives f a))

/-- The graph components in the range of the given reduced weight: for every graph index `a` and
every weight `p`, the component `⟨v⟩^p ∂^a u` equals `⟨v⟩^p ∂^a f` almost everywhere. -/
def IsSmoothGraphRepresentative {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (u : MixedDerivativeGraph K n ρ ℓ) (f : Phase → ℝ) : Prop :=
  ∀ a : I (derivativeOrders n n), ∀ p : ℝ,
    mixedWeightedComponent u.toEnergy a.val p =ᵐ[volume]
      phaseBracketMul p (smoothPhaseDerivatives f a.val)

/-- Total derivative order controls both bounds in the mixed phase index: `|a| ≤ n` implies that
`a` is an index of `derivativeOrders n n`. -/
theorem phaseBudget_mem {n : ℕ} {a : A} (ha : (∑ i, a i) ≤ n) :
    a ∈ (derivativeOrders n n).indices := by
  refine ⟨ha, le_trans ?_ ha⟩
  rw [Fintype.sum_sum_type]
  exact Nat.le_add_left _ _

/-- For `ρ ≥ 0` and `ℓ ≥ n` every graph weight `ρ(ℓ - |β|)` is nonnegative. -/
theorem weightBudget_nonneg {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : I (derivativeOrders n n)) :
    0 ≤ ρ * polynomialWeightExponent ℓ a.val := by
  have h : (velocityOrder a.val : ℝ) ≤ n := by exact_mod_cast a.property.2
  exact mul_nonneg hρ (sub_nonneg.mpr (h.trans hℓ))

/-- A reduced weighted velocity profile is bounded by the graph dissipation:
`‖|||⟨v⟩^p ∂^a f(x, ·)|||‖_{L²_x} ≤ C D(u)^{1/2}` for `p ≤ ρ(ℓ - |β|)`. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_smoothDissipationProfile_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (a : I (derivativeOrders n n))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a.val) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : MixedDerivativeGraph K n ρ ℓ) {f : Phase → ℝ},
      ContDiff ℝ ∞ f → IsSmoothGraphRepresentative u f →
      L₂ (weightedProfile K f a.val p) ≤ C * graphDissipation u := by
  obtain ⟨C, hC, h⟩ := hK.exists_mixedWeightedComponent_dissipation_le a hp
  refine ⟨C ^ (1 / 2 : ℝ), by finiteness, fun u {f} hf he => ?_⟩
  have h₁ := (mixedWeightedComponent_memLp_le u.toEnergy a hp).1
  have h₂ := (contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives hf a.val)).continuous
  have hr := velocityDissipationProfile_congr_ae K h₁ h₂.measurable (he a p)
  change eLpNorm (J K (phaseBracketMul p (smoothPhaseDerivatives f a.val))) 2 volume ≤ _
  rw [← eLpNorm_congr_ae hr, eLpNorm_velocityDissipationProfile,
    graphDissipation, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (h u) (by norm_num)

/-- A reduced weighted velocity profile is bounded by the graph energy:
`‖‖⟨v⟩^p ∂^a f(x, ·)‖_{L²_v}‖_{L²_x} ≤ ‖u‖`. -/
theorem smoothL2Profile_le {K : CollisionKernel 3}
    {n : ℕ} {ρ ℓ p : ℝ} (a : I (derivativeOrders n n))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a.val)
    (u : MixedDerivativeGraph K n ρ ℓ) {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (he : IsSmoothGraphRepresentative u f) :
    L₂ (velocityL2Profile (phaseBracketMul p (smoothPhaseDerivatives f a.val))) ≤ ‖u.toEnergy‖ₑ
      := by
  change eLpNorm _ 2 ν ≤ _
  rw [eLpNorm_velocityL2Profile
    (contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives hf a.val)).continuous.measurable]
  exact enorm_phaseBracketMul_smoothPhaseDerivatives_le u f a (he a p) hp

/-- The weight `⟨v⟩^0` is the identity. -/
private theorem bracketMul_zero (f : Phase → ℝ) : phaseBracketMul 0 f = f := by
  funext z
  simp only [phaseBracketMul, Real.rpow_zero, one_mul]

/-- With three spare derivatives, the `L²_x` norm of the velocity Lipschitz profile of `∂^a f` is
bounded by a fixed multiple of `‖u‖`. -/
private theorem smoothLipL2Profile_le {K : CollisionKernel 3}
    {n : ℕ} {ρ ℓ : ℝ} {a : A} (ha : (∑ i, a i) + 3 ≤ n)
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (u : MixedDerivativeGraph K n ρ ℓ) {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (he : IsSmoothGraphRepresentative u f) :
    L₂ (velocityLipProfileBound (smoothPhaseDerivatives f a)) ≤
      (16 * (Fintype.card (I (derivativeOrders 3 3)) : ℕ)) * ‖u.toEnergy‖ₑ := by
  change eLpNorm _ 2 ν ≤ _
  refine (eLpNorm_mono_enorm (g := fun x => 16 * phaseCoreSliceSum 3 f a x)
    (fun x => ?_)).trans ?_
  · simpa only [enorm_eq_self] using velocityLipProfileBound_le_coreSliceSum hf a x
  · have h := eLpNorm_phaseCoreSliceSum_le ha hρ hℓ u hf fun j => he j 0
    rw [eLpNorm_const_mul_ennreal (by norm_num : (16 : ℝ≥0∞) ≠ ⊤) _
      (by norm_num) (by norm_num), mul_assoc]
    exact mul_le_mul' le_rfl h

/-- A pointwise majorant by `phaseCoreSliceSum` inherits an almost-everywhere bound by `‖u‖`. -/
private theorem smoothCoreSlice_ae_le {K : CollisionKernel 3}
    {n r : ℕ} {ρ ℓ : ℝ} {f : Phase → ℝ} {a : A} {C M : ℝ≥0∞}
    (u : MixedDerivativeGraph K n ρ ℓ)
    {P : Phase → ℝ≥0∞} (hP : ∀ z, P z ≤ M * phaseCoreSliceSum r f a z.1)
    (hC : ∀ᵐ x ∂ν, phaseCoreSliceSum r f a x ≤ C * ‖u.toEnergy‖ₑ) :
    ∀ᵐ x ∂ν, P (x, 0) ≤ (M * C) * ‖u.toEnergy‖ₑ :=
  hC.mono fun x hx => (hP (x, 0)).trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl hx)

/-- The low-order first input uses the Lipschitz slice estimate: for `|a| ≤ 1` the slices of
`∂^a f` are bounded and Lipschitz uniformly in `x`, with constants controlled by `‖u‖`. -/
private theorem exists_weightedPhaseComponent_low_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (hn : 6 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hlow : (∑ i, a i) ≤ 1) (hp₀ : 0 ≤ p) (hp : p ≤ ρ * polynomialWeightExponent ℓ b) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      ‖phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
        (smoothPhaseDerivatives g b) (phaseBracketMul p h)‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * graphDissipation v + graphDissipation u * ‖v.toEnergy‖ₑ) *
          L₂ (J K h) := by
  let a₀ : ℕ := ∑ i, a i
  let b₀ : ℕ := ∑ i, b i
  have hab₀ : a₀ + b₀ ≤ n := hab
  let ib : I (derivativeOrders n n) := ⟨b, phaseBudget_mem (by change b₀ ≤ n; omega)⟩
  obtain ⟨C, hC, hT⟩ := hK.exists_weightedPhaseTerm_le hsoft p hp₀ E
  obtain ⟨B, hB, hDg⟩ := hK.exists_smoothDissipationProfile_le ib hp
  have hhT {f g h : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hh : ContDiff ℝ ∞ h) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
      (hhc : HasCompactSupport h) {M₁ M₂ M₃ : ℝ≥0∞}
      (hM₁ : M₁ ≠ ⊤) (hM₂ : M₂ ≠ ⊤) (hM₃ : M₃ ≠ ⊤) :=
    hT (contDiff_smoothPhaseDerivatives hf a) (contDiff_smoothPhaseDerivatives hg b) hh
      (hasCompactSupport_smoothPhaseDerivatives hfc a)
      (hasCompactSupport_smoothPhaseDerivatives hgc b) hhc hM₁ hM₂ hM₃
  have hBudget : a₀ + 3 + 2 ≤ n := by omega
  obtain ⟨M, hM, hS⟩ := hK.exists_phaseCoreSliceSum_ae_le hsoft (a := a) (r := 3) hBudget hρ hℓ
  refine ⟨2 * C * (16 * M) * B, by finiteness, fun u v {f g h} hf hg hh hfc hgc hhc huf hvg => ?_⟩
  have hU := hS u hf hfc (fun j => huf j 0)
  have hLip := smoothCoreSlice_ae_le u
    (P := fun z => velocityLipProfileBound (smoothPhaseDerivatives f a) z.1)
    (M := 16) (fun z => velocityLipProfileBound_le_coreSliceSum hf a z.1) hU
  have ht := (hhT hf hg hh hfc hgc hhc
    (M₁ := (16 * M) * ‖u.toEnergy‖ₑ) (M₂ := 0) (M₃ := 0)
    (by finiteness) (by simp) (by simp)).1 hLip
  refine ht.trans ((mul_le_mul' (mul_le_mul' le_rfl (hDg v hg hvg)) le_rfl).trans ?_)
  rw [show 2 * C * (16 * M * ‖u.toEnergy‖ₑ) * (B * graphDissipation v) =
    2 * C * (16 * M) * B * (‖u.toEnergy‖ₑ * graphDissipation v) by ac_rfl]
  exact mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl

/-- The high-order first input places the higher spatial slice regularity on the second input:
for `|a| ≥ 4` we have `|b| ≤ N - 4`, so the profiles of `∂^b g` are bounded uniformly in `x`. -/
private theorem exists_weightedPhaseComponent_high_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (_hn : 6 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hhigh : 4 ≤ (∑ i, a i)) (hp₀ : 0 ≤ p) (hp : p ≤ ρ * polynomialWeightExponent ℓ b)
    (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      ‖phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
        (smoothPhaseDerivatives g b) (phaseBracketMul p h)‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * graphDissipation v + graphDissipation u * ‖v.toEnergy‖ₑ) *
          L₂ (J K h) := by
  let a₀ : ℕ := ∑ i, a i
  let b₀ : ℕ := ∑ i, b i
  have hab₀ : a₀ + b₀ ≤ n := hab
  let ia : I (derivativeOrders n n) := ⟨a, phaseBudget_mem (by change a₀ ≤ n; omega)⟩
  let ib : I (derivativeOrders n n) := ⟨b, phaseBudget_mem (by change b₀ ≤ n; omega)⟩
  have ha := weightBudget_nonneg hρ hℓ ia
  obtain ⟨C, hC, hT⟩ := hK.exists_weightedPhaseTerm_le hsoft p hp₀ E
  obtain ⟨A₀, hA₀, hDf⟩ := hK.exists_smoothDissipationProfile_le ia ha
  have hhT {f g h : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hh : ContDiff ℝ ∞ h) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
      (hhc : HasCompactSupport h) {M₁ M₂ M₃ : ℝ≥0∞}
      (hM₁ : M₁ ≠ ⊤) (hM₂ : M₂ ≠ ⊤) (hM₃ : M₃ ≠ ⊤) :=
    hT (contDiff_smoothPhaseDerivatives hf a) (contDiff_smoothPhaseDerivatives hg b) hh
      (hasCompactSupport_smoothPhaseDerivatives hfc a)
      (hasCompactSupport_smoothPhaseDerivatives hgc b) hhc hM₁ hM₂ hM₃
  have hBudgetG : b₀ + 2 ≤ n := by omega
  obtain ⟨M, hM, hSg⟩ := hK.exists_smoothWeightedSlice_le hsoft (a := b) hBudgetG hp
  have hBudget₁ : b₀ + 1 + 2 ≤ n := by omega
  obtain ⟨R, hR, hSR⟩ := hK.exists_phaseCoreSliceSum_ae_le hsoft
    (a := b) (r := 1) hBudget₁ hρ hℓ
  have hBudget₂ : b₀ + 2 + 2 ≤ n := by omega
  obtain ⟨S, hS, hSS⟩ := hK.exists_phaseCoreSliceSum_ae_le hsoft
    (a := b) (r := 2) hBudget₂ hρ hℓ
  let R₀ := 4 * R + M + 4 * S
  refine ⟨2 * C * (M + R₀ * A₀), by unfold R₀; finiteness,
    fun u v {f g h} hf hg hh hfc hgc hhc huf hvg => ?_⟩
  have hG := hSg v (hvg ib p) hg hgc
  have hR₁ := smoothCoreSlice_ae_le v
    (P := fun z => velocityH1ProfileBound (smoothPhaseDerivatives g b) z.1)
    (M := 4) (fun z => velocityH1ProfileBound_le_coreSliceSum hg b z.1)
    (hSR v hg hgc (fun j => hvg j 0))
  have hR₂ := smoothCoreSlice_ae_le v
    (P := fun z => velocityH2ProfileBound (smoothPhaseDerivatives g b) z.1)
    (M := 4) (fun z => velocityH2ProfileBound_le_coreSliceSum hg b z.1)
    (hSS v hg hgc (fun j => hvg j 0))
  have hR₁' := hR₁.mono fun x hx => hx.trans
    (mul_le_mul' (le_self_add.trans le_self_add : 4 * R ≤ R₀) le_rfl)
  have hR₂' : ∀ᵐ x ∂ν, velocityL2Profile (phaseBracketMul p (smoothPhaseDerivatives g b)) x +
      velocityH2ProfileBound (smoothPhaseDerivatives g b) x ≤ R₀ * ‖v.toEnergy‖ₑ := by
    filter_upwards [hG, hR₂] with x hx hx'
    refine (add_le_add hx.1 hx').trans ?_
    rw [← add_mul]
    exact mul_le_mul' (by unfold R₀; rw [add_assoc]; exact le_add_self) le_rfl
  have hN₁ := smoothL2Profile_le ia ha u hf huf
  rw [bracketMul_zero] at hN₁
  have hD₁ := hDf u hf huf
  rw [weightedProfile, bracketMul_zero] at hD₁
  have ht := (hhT hf hg hh hfc hgc hhc (M₁ := 0) (M₂ := M * graphDissipation v)
    (M₃ := R₀ * ‖v.toEnergy‖ₑ) (by simp) (ENNReal.mul_ne_top hM (graphDissipation_ne_top v))
    (by unfold R₀; finiteness)).2.2.2 (hG.mono fun _ hx => hx.2) hR₁' hR₂'
  refine ht.trans ((mul_le_mul' (mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' le_rfl hN₁) (mul_le_mul' le_rfl hD₁))) le_rfl).trans ?_)
  have he : M * graphDissipation v * ‖u.toEnergy‖ₑ +
      R₀ * ‖v.toEnergy‖ₑ * (A₀ * graphDissipation u) =
      M * (‖u.toEnergy‖ₑ * graphDissipation v) +
        (R₀ * A₀) * (graphDissipation u * ‖v.toEnergy‖ₑ) := by ac_rfl
  rw [he, mul_assoc (2 * C) (M + R₀ * A₀)]
  exact mul_le_mul' (mul_le_mul' le_rfl
    ((add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)).trans_eq
      (mul_add _ _ _).symm)) le_rfl

/-- Single-term form of Proposition 4.6 in the soft-potential range.
The test carries only collision dissipation. The cases `|a| ≤ 1`, `|a| = 2`, `|a| = 3` and
`|a| ≥ 4` are treated separately. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseComponent_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (hn : 6 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hp₀ : 0 ≤ p) (hp : p ≤ ρ * polynomialWeightExponent ℓ b) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      ‖phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
        (smoothPhaseDerivatives g b) (phaseBracketMul p h)‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * graphDissipation v + graphDissipation u * ‖v.toEnergy‖ₑ) *
          L₂ (J K h) := by
  let a₀ : ℕ := ∑ i, a i
  let b₀ : ℕ := ∑ i, b i
  have hab₀ : a₀ + b₀ ≤ n := hab
  let ia : I (derivativeOrders n n) := ⟨a, phaseBudget_mem (by change a₀ ≤ n; omega)⟩
  let ib : I (derivativeOrders n n) := ⟨b, phaseBudget_mem (by change b₀ ≤ n; omega)⟩
  have ha := weightBudget_nonneg hρ hℓ ia
  obtain ⟨C, hC, hT⟩ := hK.exists_weightedPhaseTerm_le hsoft p hp₀ E
  obtain ⟨B, hB, hDg⟩ := hK.exists_smoothDissipationProfile_le ib hp
  obtain ⟨A₀, hA₀, hDf⟩ := hK.exists_smoothDissipationProfile_le ia ha
  have hhT {f g h : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hh : ContDiff ℝ ∞ h) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
      (hhc : HasCompactSupport h) {M₁ M₂ M₃ : ℝ≥0∞}
      (hM₁ : M₁ ≠ ⊤) (hM₂ : M₂ ≠ ⊤) (hM₃ : M₃ ≠ ⊤) :=
    hT (contDiff_smoothPhaseDerivatives hf a) (contDiff_smoothPhaseDerivatives hg b) hh
      (hasCompactSupport_smoothPhaseDerivatives hfc a)
      (hasCompactSupport_smoothPhaseDerivatives hgc b) hhc hM₁ hM₂ hM₃
  let J₀ : ℝ≥0∞ := 16 * (Fintype.card (I (derivativeOrders 3 3)) : ℕ)
  have hJ₀ : J₀ ≠ ⊤ := by unfold J₀; finiteness
  -- Case split on the order of the first input.
  by_cases hlow : a₀ ≤ 1
  · exact exists_weightedPhaseComponent_low_le hK hsoft hn hρ hℓ hab hlow hp₀ hp E
  · have hBudgetG : b₀ + 2 ≤ n := by omega
    obtain ⟨M, hM, hSg⟩ := hK.exists_smoothWeightedSlice_le hsoft (a := b) hBudgetG hp
    by_cases htwo : a₀ = 2
    · have hBudget : a₀ + 2 + 2 ≤ n := by omega
      obtain ⟨L, hL, hSf⟩ := hK.exists_phaseCoreSliceSum_ae_le hsoft (a := a) (r := 2) hBudget hρ hℓ
      refine ⟨C * (4 * L * B + M * J₀), by finiteness,
        fun u v {f g h} hf hg hh hfc hgc hhc huf hvg => ?_⟩
      have hF := smoothCoreSlice_ae_le u
        (P := fun z => velocityH2ProfileBound (smoothPhaseDerivatives f a) z.1)
        (M := 4) (fun z => velocityH2ProfileBound_le_coreSliceSum hf a z.1)
        (hSf u hf hfc (fun j => huf j 0))
      have hG := (hSg v (hvg ib p) hg hgc).mono fun x hx => hx.2
      have hLip := smoothLipL2Profile_le (show (∑ i, a i) + 3 ≤ n by change a₀ + 3 ≤ n; omega)
        hρ hℓ u hf huf
      have ht := (hhT hf hg hh hfc hgc hhc
        (M₁ := 4 * L * ‖u.toEnergy‖ₑ) (M₂ := M * graphDissipation v)
        (M₃ := 0) (by finiteness)
        (ENNReal.mul_ne_top hM (graphDissipation_ne_top v)) (by simp)).2.1 hF hG
      refine ht.trans (mul_le_mul' (mul_le_mul' le_rfl
        (add_le_add (mul_le_mul' le_rfl (hDg v hg hvg)) (mul_le_mul' le_rfl hLip))) le_rfl
          |>.trans ?_)
      have he : 4 * L * ‖u.toEnergy‖ₑ * (B * graphDissipation v) +
        M * graphDissipation v * (J₀ * ‖u.toEnergy‖ₑ) =
        (4 * L * B + M * J₀) * (‖u.toEnergy‖ₑ * graphDissipation v) := by rw [add_mul]; ac_rfl
      rw [he, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl
    · have hBudget₁ : b₀ + 1 + 2 ≤ n := by omega
      obtain ⟨R, hR, hSR⟩ := hK.exists_phaseCoreSliceSum_ae_le hsoft
        (a := b) (r := 1) hBudget₁ hρ hℓ
      by_cases hthree : a₀ = 3
      · refine ⟨C * (M * (1 + J₀) + 4 * R * A₀), by finiteness,
          fun u v {f g h} hf hg hh hfc hgc hhc huf hvg => ?_⟩
        have hG := (hSg v (hvg ib p) hg hgc).mono fun x hx => hx.2
        have hR₁ := smoothCoreSlice_ae_le v
          (P := fun z => velocityH1ProfileBound (smoothPhaseDerivatives g b) z.1)
          (M := 4) (fun z => velocityH1ProfileBound_le_coreSliceSum hg b z.1)
          (hSR v hg hgc (fun j => hvg j 0))
        have hN₁ := smoothL2Profile_le ia ha u hf huf
        rw [bracketMul_zero] at hN₁
        have hD₁ := hDf u hf huf
        rw [weightedProfile, bracketMul_zero] at hD₁
        have hLip := smoothLipL2Profile_le (show (∑ i, a i) + 3 ≤ n by change a₀ + 3 ≤ n; omega)
          hρ hℓ u hf huf
        have ht := (hhT hf hg hh hfc hgc hhc (M₁ := 0) (M₂ := M * graphDissipation v)
          (M₃ := 4 * R * ‖v.toEnergy‖ₑ) (by simp) (ENNReal.mul_ne_top hM (graphDissipation_ne_top
            v))
          (by finiteness)).2.2.1 hG hR₁
        refine ht.trans ((mul_le_mul' (mul_le_mul' le_rfl (add_le_add
          (mul_le_mul' le_rfl (add_le_add hN₁ hLip)) (mul_le_mul' le_rfl hD₁))) le_rfl).trans ?_)
        have he : M * graphDissipation v * (‖u.toEnergy‖ₑ + J₀ * ‖u.toEnergy‖ₑ) +
            4 * R * ‖v.toEnergy‖ₑ * (A₀ * graphDissipation u) =
            (M * (1 + J₀)) * (‖u.toEnergy‖ₑ * graphDissipation v) +
              (4 * R * A₀) * (graphDissipation u * ‖v.toEnergy‖ₑ) := by
          simp only [add_mul, mul_add]
          ac_rfl
        rw [he, mul_assoc C (M * (1 + J₀) + 4 * R * A₀)]
        refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
        rw [mul_add (M * (1 + J₀) + 4 * R * A₀)]
        exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
      · exact exists_weightedPhaseComponent_high_le hK hsoft hn hρ hℓ hab
          (by change 4 ≤ a₀; omega) hp₀ hp E

end KineticTheory.Boltzmann.AMUXY.JFA
