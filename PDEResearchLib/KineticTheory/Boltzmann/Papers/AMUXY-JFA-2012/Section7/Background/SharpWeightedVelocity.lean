import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpLocalCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.MaxwellianCommutatorBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.SoftTrilinear

/-! # The velocity estimate used in Proposition 4.7

This file proves the velocity-space core of Proposition 4.7 (p. 981). A single Leibniz term is the
background pairing `(T(f, g, ∂^E μ^{1/2}), ⟨v⟩^p h)` with `p ≥ 0`. Writing `G = ⟨v⟩^p g`, it is the
differentiated Theorem 1.2 (`SharpBackground.lean`) applied to `(f, G)` plus the weight commutator
of Remark 3.14 (p. 967). The commutator is controlled by the sharp local estimate
(`SharpLocalCommutator.lean`) near `v = v_*` and by the Section 4 far bounds.

## Main results

* `globalVelocityInputRoot`: the input side
  `‖f‖_{L²_β} |||g||| + |||f||| ‖g‖_{L²_β} + min{‖f‖ ‖g‖_{L²_β}, ‖f‖_{L²_β} ‖g‖}`, `β = γ + 2s`.
* `IsPowerLawNonCutoff.exists_weightedBackgroundPairing_le_lowerWeight`: the bound by
  `globalVelocityInputRoot f G · |||h|||`, keeping the lower velocity weight.
* `IsPowerLawNonCutoff.exists_weightedBackgroundPairing_le_global`: the simplified form
  `(‖f‖ |||G||| + |||f||| ‖G‖) |||h|||`, using `‖·‖_{L²_{s+γ/2}} ≤ ‖·‖` and `≤ |||·|||` from (4.5).
* `IsPowerLawNonCutoff.exists_weightedBackgroundPairing_le_mixedDissipation`: the two alternatives
  needed when one input lies in the Gaussian span (terms `K₁₁₂`, `K₁₂₁` of (6.13)).

## Proof outline

`exists_backgroundWeightCommutator_le_lowerWeight` splits the commutator into a far part
(`exists_enorm_far_cutoff_background_commutator_le`, from Section 4) and a near part
(`exists_enorm_near_cutoff_background_commutator_le_sharp`). It uses
`exists_maxwellianDerivative_commutator_bounds` for the background `∂^E μ^{1/2}`. Adding the
differentiated Theorem 1.2 for `(f, ⟨v⟩^p g)` gives the lower-weight bound. The simplified bounds
then use `‖·‖_{L²_{s+γ/2}} ≤ ‖·‖` and `≲ |||·|||` (`exists_velocityWeightRoot_le_collisionRoot`).
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "W" => weightedSchwartzCLM
local notation "L" => fun f : V → ℝ => eLpNorm f 2 volume
local notation "D" =>
  fun (K : CollisionKernel 3) (f : V → ℝ) => nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
local notation "B" => fun (p : ℝ) (g : V → ℝ) => weightedVelocityEnergy p g ^ (1 / 2 : ℝ)

/-! ### Weighted velocity norms -/

/-- The weighted velocity norm `‖g‖_{L²_p}` is monotone in the exponent `p`, since `⟨v⟩ ≥ 1`. -/
private theorem AMUXY.JFA.velocityWeightRoot_mono
    (g : V → ℝ) {p q : ℝ} (h : p ≤ q) : B p g ≤ B q g := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono
  intro v
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (bracket_rpow_mono h) (sq_nonneg _))

/-- `‖⟨v⟩^p u‖_{L²_q} = ‖u‖_{L²_{q+2p}}`, in the squared-exponent convention of
`weightedVelocityEnergy`. -/
private theorem AMUXY.JFA.velocityWeightRoot_apply
    (p q : ℝ) (u : S) : B q (W p u) = B (q + 2 * p) u := by
  change weightedVelocityEnergy q (W p u) ^ (1 / 2 : ℝ) =
    weightedVelocityEnergy (q + 2 * p) u ^ (1 / 2 : ℝ)
  congr 1
  unfold weightedVelocityEnergy
  apply lintegral_congr
  intro v
  rw [weightedSchwartzCLM_apply, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le,
    ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
  norm_num
  rw [mul_comm p 2]

/-- With exponent zero the weighted velocity norm is the plain `L²` norm. -/
private theorem AMUXY.JFA.velocityWeightRoot_zero (u : S) : B 0 u = L u := by
  change weightedVelocityEnergy 0 u ^ (1 / 2 : ℝ) = eLpNorm u 2 volume
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div]
  simp only [Real.rpow_zero, one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The second inequality of (4.5) (p. 976): `‖u‖_{L²_{s+γ/2}} ≤ C |||u|||`, from Proposition 2.2.
-/
private theorem AMUXY.JFA.exists_velocityWeightRoot_le_collisionRoot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : S, B (γ + 2 * s) u ≤ C * D K u := by
  obtain ⟨C, hC, h⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨C ^ (1 / 2 : ℝ), by finiteness, fun u => ?_⟩
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))] using
    ENNReal.rpow_le_rpow (h u.continuous.measurable) (by norm_num : 0 ≤ (1 / 2 : ℝ))

/-! ### The weight commutator of Remark 3.14 -/

/-- Bound for the weight commutator of Remark 3.14 with a differentiated background. Both choices
for the lower-weight factor in the minimum are retained in the far commutator. The near part
supplies the lower weight on both inputs by Gaussian localization. -/
private theorem AMUXY.JFA.exists_backgroundWeightCommutator_le_lowerWeight
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (p : ℝ) (hp : 0 ≤ p) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      let β := γ + 2 * s
      let G := W p g
      ‖backgroundWeightCommutator K p (maxwellianDerivative E) f g h‖ₑ ≤
        C * (B β f * B β G + min (L f * B β G) (B β f * L G)) * D K h := by
  let β := γ + 2 * s
  let a := 2 * (p - s)
  let m := maxwellianDerivative E
  obtain ⟨A₀, B₀, hA₀, hB₀, hAmp, hDiff⟩ := exists_maxwellianDerivative_commutator_bounds E
  let V₀ : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hV₀ : MeasurableSet V₀ := measurableSet_lt measurable_const (by fun_prop)
  have hV₀c : V₀ᶜ = {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1} := by ext x; simp [V₀]
  have hI {ε : ℝ} (hε : 0 < ε) (f g h : S) :=
    (hK.testedCollisionT_cutoff_commutator_eq hε p m f g h).1
  obtain ⟨A, hA, hfar⟩ := hK.exists_enorm_far_cutoff_background_commutator_le p hp m
    m.continuous.measurable (ρ := 1 / 4) (by norm_num) hA₀ hB₀ hAmp hDiff
    (fun {ε} hε f g h => (hI hε f g h).integrableOn (s := V₀))
  obtain ⟨C, hC, hnear⟩ := hK.exists_enorm_near_cutoff_background_commutator_le_sharp
    hβ p hp E β (β + 2 * p)
  obtain ⟨F, hF, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨A + C, ENNReal.add_ne_top.mpr ⟨hA, hC⟩, fun f g h => ?_⟩
  let G := W p g
  let Q := B β f * B β G + min (L f * B β G) (B β f * L G)
  have hhE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  have hg₁ : B (a + β) g ≤ B β G := by
    rw [velocityWeightRoot_apply]
    exact velocityWeightRoot_mono g (by dsimp [a]; linarith [hK.s_pos])
  have hg₂ : B a g ≤ L G := by
    rw [← velocityWeightRoot_zero G, velocityWeightRoot_apply]
    exact velocityWeightRoot_mono g (by dsimp [a]; linarith [hK.s_pos])
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x, backgroundWeightGain p m f g h x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        (A + C) * Q * D K h := by
    let μ := (K.angularTruncation ε).collisionMeasure
    let I := backgroundWeightGain p m f g h
    have hNear : ‖∫ x in V₀ᶜ, I x ∂μ‖ₑ ≤ C * Q * D K h := by
      rw [hV₀c]
      have he : ‖∫ x in {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1}, I x ∂μ‖ₑ ≤
          C * B β f * B (β + 2 * p) g * D K h := hnear hε f g h
      rw [← velocityWeightRoot_apply p β g] at he
      rw [mul_assoc C (B β f) (B β G)] at he
      exact he.trans (mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl)
    have hFar : ‖∫ x in V₀, I x ∂μ‖ₑ ≤ A * Q * D K h := by
      have he := hfar hε f g h hhE
      rw [velocityWeightRoot_zero] at he
      exact he.trans (mul_le_mul' (mul_le_mul' le_rfl (add_le_add
        (mul_le_mul' le_rfl hg₁)
        (min_le_min (mul_le_mul' le_rfl hg₁) (mul_le_mul' le_rfl hg₂)))) le_rfl)
    rw [← integral_add_compl hV₀ (hI hε f g h)]
    exact (enorm_add_le _ _).trans ((add_le_add hFar hNear).trans_eq (by simp only [add_mul]))
  have ht := continuous_enorm.continuousAt.tendsto.comp (hK.tendsto_backgroundWeightGain E p f g h)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto ht (hε.mono hcut)

/-! ### The weighted velocity estimate for one Leibniz term -/

/-- Square-root form of the input bound of Theorem 1.2, with the alternatives for the lower velocity
weight kept for the macroscopic splitting in Section 6.2. -/
def AMUXY.JFA.globalVelocityInputRoot (K : CollisionKernel 3) (β : ℝ) (f g : V → ℝ) : ℝ≥0∞ :=
  B β f * D K g + D K f * B β g + min (L f * B β g) (B β f * L g)

/-- The square root of `globalInputSquare` is at most `2 · globalVelocityInputRoot`, by
subadditivity of the square root. -/
private theorem AMUXY.JFA.globalInputSquare_root_le {K : CollisionKernel 3} (β : ℝ) (f g : S) :
    globalInputSquare K β f g ^ (1 / 2 : ℝ) ≤
      ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 * globalVelocityInputRoot K β f g := by
  let A : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / 2 : ℝ)
  let a := weightedVelocityEnergy β f * nonIsotropicEnergy K g
  let b := weightedVelocityEnergy β g * nonIsotropicEnergy K f
  let c := min (weightedVelocityEnergy 0 f * weightedVelocityEnergy β g)
    (weightedVelocityEnergy β f * weightedVelocityEnergy 0 g)
  have hA₁ : 1 ≤ A := ENNReal.one_le_rpow (by norm_num) (by norm_num)
  have hadd (x y : ℝ≥0∞) : (x + y) ^ (1 / 2 : ℝ) ≤ A * (x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) :=
    ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (by norm_num)
  have hABC : (a + b + c) ^ (1 / 2 : ℝ) ≤ (A * A) *
      (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) + c ^ (1 / 2 : ℝ)) := by
    refine (hadd (a + b) c).trans ?_
    rw [mul_assoc A]
    apply mul_le_mul' le_rfl
    rw [mul_add]
    exact add_le_add (hadd a b) (le_mul_of_one_le_left' hA₁)
  change (a + b + c) ^ (1 / 2 : ℝ) ≤ A ^ 2 * _
  refine hABC.trans_eq ?_
  rw [pow_two]
  congr 1
  simp only [a, b, c, (ENNReal.monotone_rpow_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))).map_min,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), velocityWeightRoot_zero,
    globalVelocityInputRoot, mul_comm (B β g)]

/-- The weighted velocity estimate with the lower input weight of Proposition 4.7 retained for the
global energy estimate: `‖·‖ ≤ C · globalVelocityInputRoot(f, ⟨v⟩^p g) · |||h|||`. It writes
`(T(f, g), ⟨v⟩^p h) = (T(f, ⟨v⟩^p g), h)` plus the weight commutator. The first term is the
differentiated Theorem 1.2 (`exists_enorm_backgroundCollisionPairing_le_global`), and the second is
bounded by `exists_backgroundWeightCommutator_le_lowerWeight`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedBackgroundPairing_le_lowerWeight
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (p : ℝ) (hp : 0 ≤ p) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f g (W p h)‖ₑ ≤
        C * globalVelocityInputRoot K (γ + 2 * s) f (W p g) * D K h := by
  obtain ⟨A, hA, hPair⟩ := hK.exists_enorm_backgroundCollisionPairing_le_global hβ E
  obtain ⟨C, hC, hComm⟩ := exists_backgroundWeightCommutator_le_lowerWeight hK hβ p hp E
  obtain ⟨N, hN, hNorm⟩ := exists_velocityWeightRoot_le_collisionRoot hK
  let B₀ := ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2
  refine ⟨A * B₀ + C * (1 + N), by dsimp only [B₀]; finiteness, fun f g h => ?_⟩
  let m := maxwellianDerivative E
  let β := γ + 2 * s
  let G := W p g
  let Q := globalVelocityInputRoot K β f G
  rw [show backgroundCollisionPairing K m f g (W p h) =
    backgroundCollisionPairing K m f G h + backgroundWeightCommutator K p m f g h by
      unfold backgroundWeightCommutator G
      ring]
  have h₁ : ‖backgroundCollisionPairing K m f G h‖ₑ ≤ (A * B₀) * Q * D K h := by
    rw [mul_assoc A B₀ Q]
    exact (hPair f G h).trans
      (mul_le_mul' (mul_le_mul' le_rfl (globalInputSquare_root_le β f G)) le_rfl)
  have h₂ : B β f * B β G + min (L f * B β G) (B β f * L G) ≤ (1 + N) * Q := by
    have hx : B β f * D K G ≤ Q := le_self_add.trans le_self_add
    have hy : min (L f * B β G) (B β f * L G) ≤ Q := le_add_self
    rw [add_mul, one_mul]
    exact (add_le_add (mul_le_mul' le_rfl (hNorm G)) hy).trans
      (by rw [add_comm Q, ← mul_assoc, mul_comm (B β f) N, mul_assoc]; gcongr)
  have h₃ : ‖backgroundWeightCommutator K p m f g h‖ₑ ≤ (C * (1 + N)) * Q * D K h := by
    rw [mul_assoc C]
    exact (hComm f g h).trans (mul_le_mul' (mul_le_mul' le_rfl h₂) le_rfl)
  exact (enorm_add_le _ _).trans
    ((add_le_add h₁ h₃).trans_eq (by simp only [add_mul, Q, β, G]))

/-- The velocity bound for a single Leibniz term of Proposition 4.7. All collision norms are placed
at their original velocity weight: `‖·‖ ≤ C (‖f‖ |||⟨v⟩^p g||| + |||f||| ‖⟨v⟩^p g‖) |||h|||`. It
simplifies `exists_weightedBackgroundPairing_le_lowerWeight` with (4.5). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedBackgroundPairing_le_global
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (p : ℝ) (hp : 0 ≤ p) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f g (W p h)‖ₑ ≤
        C * (L f * D K (W p g) + D K f * L (W p g)) * D K h := by
  obtain ⟨A, hA, hPair⟩ := hK.exists_weightedBackgroundPairing_le_lowerWeight hβ p hp E
  obtain ⟨N, hN, hNorm⟩ := exists_velocityWeightRoot_le_collisionRoot hK
  refine ⟨A * (1 + N), by finiteness, fun f g h => ?_⟩
  let β := γ + 2 * s
  let G := W p g
  have h₀ (u : S) : B β u ≤ L u :=
    (velocityWeightRoot_mono u (show β ≤ 0 from hsoft)).trans_eq (velocityWeightRoot_zero u)
  have hQ : globalVelocityInputRoot K β f G ≤ (1 + N) * (L f * D K G + D K f * L G) := by
    unfold globalVelocityInputRoot
    have hM := (min_le_right (L f * B β G) (B β f * L G)).trans (mul_le_mul' (hNorm f) le_rfl)
    rw [add_mul, one_mul]
    refine (add_le_add (add_le_add (mul_le_mul' (h₀ f) le_rfl) (mul_le_mul' le_rfl (h₀ G)))
      hM).trans ?_
    rw [mul_assoc N]
    exact add_le_add le_rfl (mul_le_mul' le_rfl le_add_self)
  rw [mul_assoc A]
  exact (hPair f g h).trans (mul_le_mul' (mul_le_mul' le_rfl hQ) le_rfl)

/-- Either input may carry the ordinary energy factor. This version charges the other input entirely
to collision dissipation, as needed when one input lies in the Gaussian span. It simplifies
`exists_weightedBackgroundPairing_le_lowerWeight` with `exists_velocityWeightRoot_le_collisionRoot`,
keeping one of the two choices in the minimum each time. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedBackgroundPairing_le_mixedDissipation
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (p : ℝ) (hp : 0 ≤ p) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      let G := W p g
      let q := ‖backgroundCollisionPairing K (maxwellianDerivative E) f g (W p h)‖ₑ
      q ≤ C * (L f * D K G + D K f * D K G) * D K h ∧
      q ≤ C * (D K f * L G + D K f * D K G) * D K h := by
  obtain ⟨A, hA, hPair⟩ := hK.exists_weightedBackgroundPairing_le_lowerWeight hβ p hp E
  obtain ⟨N, hN, hNorm⟩ := exists_velocityWeightRoot_le_collisionRoot hK
  refine ⟨A * (2 * N), by finiteness, fun f g h => ?_⟩
  let β := γ + 2 * s
  let G := W p g
  let X := D K f * D K G
  let Y := L f * D K G
  let Y₂ := D K f * L G
  have hM₁ : L f * B β G ≤ N * Y :=
    (mul_le_mul' le_rfl (hNorm G)).trans_eq (by dsimp only [Y]; ac_rfl)
  have hM₂ : B β f * L G ≤ N * Y₂ :=
    (mul_le_mul' (hNorm f) le_rfl).trans_eq (mul_assoc _ _ _)
  have hMain : B β f * D K G + D K f * B β G ≤ (2 * N) * X := by
    refine (add_le_add (mul_le_mul' (hNorm f) le_rfl) (mul_le_mul' le_rfl (hNorm G))).trans_eq ?_
    rw [show N * D K f * D K G = N * X from (mul_assoc _ _ _),
      show D K f * (N * D K G) = N * X from by dsimp only [X]; ac_rfl,
      ← two_mul, mul_assoc]
  have hQ {Q : ℝ≥0∞} (hQ : min (L f * B β G) (B β f * L G) ≤ N * Q) :
      globalVelocityInputRoot K β f G ≤ (2 * N) * (Q + X) := by
    rw [globalVelocityInputRoot, mul_add, add_comm ((2 * N) * Q)]
    exact add_le_add hMain (hQ.trans
      (mul_le_mul' (le_mul_of_one_le_left' (by norm_num)) le_rfl))
  have h (Q : ℝ≥0∞) (hq : globalVelocityInputRoot K β f G ≤ (2 * N) * (Q + X)) :
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f g (W p h)‖ₑ ≤
        (A * (2 * N)) * (Q + X) * D K h :=
    (hPair f g h).trans ((mul_le_mul' (mul_le_mul' le_rfl hq) le_rfl).trans_eq
      (congrArg (fun c : ℝ≥0∞ => c * D K h) (mul_assoc A (2 * N) (Q + X)).symm))
  exact ⟨h Y (hQ ((min_le_left _ _).trans hM₁)), h Y₂ (hQ ((min_le_right _ _).trans hM₂))⟩

end KineticTheory.Boltzmann
