import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.WeightedVelocityBranches
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.VelocityGaussianMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.SliceSobolevNorms

/-! # Phase profiles for the weighted Leibniz terms in Proposition 4.6

For one Leibniz term of Proposition 4.6 in [AMUXY12] at a fixed position `x`, the weighted pairing
`(T(f, g, ∂^{β₃} μ^{1/2}), ⟨v⟩^ℓ h)` is split into the commutator `A₁ = ([⟨v⟩^ℓ, T] g, h)` and
`A₂ = (T(f, ⟨v⟩^ℓ g, ∂^{β₃} μ^{1/2}), h)`. This file expresses the velocity bounds of both terms,
in each of their alternatives, through the slice profiles of `SliceSobolevNorms`: the slice norms
`‖·(x, ·)‖_{L²_v}`, `|||·(x, ·)|||` and the finite Sobolev majorants.

## Main definitions

* `AMUXY.JFA.phaseBracketMul ℓ g`: the phase field `(x, v) ↦ ⟨v⟩^ℓ g(x, v)`.

## Main results

* `IsPowerLawNonCutoff.exists_phaseWeightCommutator_enorm_le`: two bounds for `A₁`, one by the
  `H²` profile of `f` and one by `‖f(x, ·)‖ |||⟨v⟩^ℓ g(x, ·)||| + |||f(x, ·)||| (H¹ profile of g)`.
* `IsPowerLawNonCutoff.exists_phaseCollisionWeightedInput_enorm_le`: two bounds for `A₂`, one by
  the Lipschitz profile of `f`, the other with two velocity derivatives on `g`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B[" r ", " f "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (f : S)) :
    BesselPotentialSpace V ℂ r 2)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "W" => weightedSchwartzCLM
local notation "J" => velocityDissipationProfile
local notation "N" => velocityL2Profile

/-- Multiplication of a phase field by a bracket weight in velocity: `(x, v) ↦ ⟨v⟩^ℓ g(x, v)`. -/
def AMUXY.JFA.phaseBracketMul (ℓ : ℝ) (g : Phase → ℝ) : Phase → ℝ :=
  fun z => bracket z.2 ^ ℓ * g z

/-- The weighted field of a smooth field is smooth. -/
theorem AMUXY.JFA.contDiff_phaseBracketMul (ℓ : ℝ) {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (phaseBracketMul ℓ g) :=
  ((contDiff_bracket_rpow ℓ).comp contDiff_snd).mul hg

/-- The weighted field of a compactly supported field is compactly supported. -/
theorem AMUXY.JFA.hasCompactSupport_phaseBracketMul
    (ℓ : ℝ) {g : Phase → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (phaseBracketMul ℓ g) :=
  hg.mul_left

/-- `‖μ^{1/40} f‖_{L^∞} ≤ C ‖f‖_{H²}`, by the velocity Sobolev embedding. -/
private theorem AMUXY.JFA.exists_eLpNorm_gaussianLocalized_top_le_besselTwo :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S,
      eLpNorm (U f : V → ℝ) ⊤ volume ≤ C * ‖B[2, f]‖ₑ := by
  obtain ⟨A, hA, hA'⟩ := exists_velocityBesselTwo_sup_le
  obtain ⟨B₀, hB₀, hB'⟩ := exists_enorm_gaussianLocalized_weightedSchwartz_le
    0 2 (1 / 40) (by norm_num)
  refine ⟨A * B₀, ENNReal.mul_ne_top hA hB₀, fun f => ?_⟩
  have he : W 0 f = f := by ext v; simp only [weightedSchwartzCLM_apply, Real.rpow_zero, one_mul]
  have h := hB' f
  rw [he] at h
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun v => ?_)
  exact (hA' (U f) v).trans ((mul_le_mul' le_rfl h).trans_eq (mul_assoc _ _ _).symm)

/-- The two alternatives for the integrated weight-commutator term,
expressed through the available velocity slice norms. At each `x`, with `Q` the commutator of the
slices, `Q ≤ C · H²(f) · |||⟨v⟩^ℓ g||| · |||h|||` and
`Q ≤ C (‖f‖ |||⟨v⟩^ℓ g||| + |||f||| · H¹(g)) |||h|||`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseWeightCommutator_enorm_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : Phase → ℝ}
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
      (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) (x : V),
      let Q := ‖backgroundWeightCommutator K ℓ (maxwellianDerivative E)
        (smoothVelocitySlice f hf hfc x) (smoothVelocitySlice g hg hgc x)
        (smoothVelocitySlice h hh hhc x)‖ₑ
      Q ≤ C * velocityH2ProfileBound f x * J K (phaseBracketMul ℓ g) x * J K h x ∧
      Q ≤ C * (N f x * J K (phaseBracketMul ℓ g) x +
        J K f x * velocityH1ProfileBound g x) * J K h x := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_weightedVelocity_commutator_branches hsoft ℓ hℓ E
  obtain ⟨C, hC, hC'⟩ := exists_eLpNorm_gaussianLocalized_top_le_besselTwo
  obtain ⟨D, hD, hD'⟩ := exists_eLpNorm_gaussianLocalized_gradient_le (1 / 40) (by norm_num)
  let B₀ := 1 + C + D
  refine ⟨A * B₀, by unfold B₀; finiteness, fun {f g h} hf hg hh hfc hgc hhc x => ?_⟩
  intro Q
  let F := smoothVelocitySlice _ hf hfc x
  let G := smoothVelocitySlice _ hg hgc x
  let H := smoothVelocitySlice _ hh hhc x
  have hFg : eLpNorm (F : V → ℝ) 2 volume = N f x := rfl
  have hGg : (W ℓ G : V → ℝ) = fun v => phaseBracketMul ℓ g (x, v) := by
    funext v
    rw [weightedSchwartzCLM_apply]
    rfl
  have h₁ := (hA' F G H).1
  have h₂ := (hA' F G H).2
  have hLow : eLpNorm (F : V → ℝ) 2 volume + eLpNorm (U F : V → ℝ) ⊤ volume ≤
      B₀ * velocityH2ProfileBound f x := by
    have hN : eLpNorm (F : V → ℝ) 2 volume ≤ velocityH2ProfileBound f x := by
      rw [hFg]
      exact le_self_add
    refine (add_le_add hN ((hC' F).trans
      (mul_le_mul' le_rfl (enorm_smoothVelocitySlice_H2_le hf hfc x)))).trans ?_
    simp only [B₀, add_mul, one_mul]
    exact le_self_add
  have hHigh : eLpNorm (fderiv ℝ (U G)) 2 volume + eLpNorm (U G : V → ℝ) 2 volume ≤
      B₀ * velocityH1ProfileBound g x := by
    refine (hD' G).trans ?_
    simp only [G, sliceLineDeriv_eq hg hgc]
    change D * velocityH1ProfileBound g x ≤ _
    exact mul_le_mul' (show D ≤ B₀ from le_add_self) le_rfl
  rw [hGg] at h₁ h₂
  exact ⟨h₁.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hLow) le_rfl) le_rfl).trans_eq
      (by ac_rfl)),
    h₂.trans (by
      change _ ≤ A * B₀ * (N f x * J K (phaseBracketMul ℓ g) x +
        J K f x * velocityH1ProfileBound g x) * J K h x
      rw [mul_assoc A B₀]
      refine mul_le_mul' (mul_le_mul' le_rfl ((add_le_add ?_ ?_).trans_eq
        (mul_add B₀ _ _).symm)) le_rfl
      · exact le_mul_of_one_le_left' (show 1 ≤ B₀ from le_self_add.trans le_self_add)
      · exact (mul_le_mul' le_rfl hHigh).trans_eq (by ac_rfl))⟩

/-- The A2 collision term has a Lipschitz-first and a two-derivative-second
bound, expressed in terms of the smooth phase components: at each `x`,
`Q ≤ C · Lip(f) · |||⟨v⟩^ℓ g||| · |||h|||` and
`Q ≤ C (‖f‖ |||⟨v⟩^ℓ g||| + |||f||| (‖⟨v⟩^ℓ g‖ + H²(g))) |||h|||`, all at the slices at `x`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseCollisionWeightedInput_enorm_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (ℓ : ℝ) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : Phase → ℝ}
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
      (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) (x : V),
      let Q := ‖backgroundCollisionPairing K (maxwellianDerivative E)
        (smoothVelocitySlice f hf hfc x) (W ℓ (smoothVelocitySlice g hg hgc x))
        (smoothVelocitySlice h hh hhc x)‖ₑ
      Q ≤ C * velocityLipProfileBound f x * J K (phaseBracketMul ℓ g) x * J K h x ∧
      Q ≤ C * (N f x * J K (phaseBracketMul ℓ g) x +
        J K f x * (N (phaseBracketMul ℓ g) x + velocityH2ProfileBound g x)) * J K h x := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_weightedVelocity_lipschitz_branch ℓ E
  obtain ⟨B₀, hB₀, hB'⟩ := hK.exists_backgroundPairing_le_damped_sobolevTwo hsoft E
  obtain ⟨C, hC, hC'⟩ := exists_enorm_gaussianLocalized_weightedSchwartz_le
    ℓ 2 (1 / 40) (by norm_num)
  obtain ⟨D, hD, hD'⟩ := exists_enorm_gaussianLocalized_weightedSchwartz_le
    ℓ 2 (1 / 60) (by norm_num)
  let B₁ := 1 + C + D
  refine ⟨A + B₀ * B₁, by unfold B₁; finiteness, fun {f g h} hf hg hh hfc hgc hhc x => ?_⟩
  intro Q
  let F := smoothVelocitySlice _ hf hfc x
  let G := smoothVelocitySlice _ hg hgc x
  let H := smoothVelocitySlice _ hh hhc x
  have hGg : (W ℓ G : V → ℝ) = fun v => phaseBracketMul ℓ g (x, v) := by
    funext v
    rw [weightedSchwartzCLM_apply]
    rfl
  have h₁ := hA' F G H
  have h₂ := hB' F (W ℓ G) H
  rw [hGg] at h₁ h₂
  dsimp only [Q]
  rw [hGg]
  constructor
  · exact h₁.trans (mul_le_mul' (mul_le_mul'
      (mul_le_mul' le_self_add (enorm_smoothVelocitySlice_Lip_le hf hfc x)) le_rfl) le_rfl)
  · let j := J K (phaseBracketMul ℓ g) x
    let n := N (phaseBracketMul ℓ g) x
    let r := velocityH2ProfileBound g x
    have hC₂ := (hC' G).trans (mul_le_mul' le_rfl (enorm_smoothVelocitySlice_H2_le hg hgc x))
    have hD₂ := (hD' G).trans (mul_le_mul' le_rfl (enorm_smoothVelocitySlice_H2_le hg hgc x))
    have hR : n + C * r + D * r ≤ B₁ * (n + r) := by
      calc
        _ = n + (C + D) * r := by rw [add_mul, add_assoc]
        _ ≤ B₁ * n + B₁ * r := add_le_add
          (le_mul_of_one_le_left' (show 1 ≤ B₁ from le_self_add.trans le_self_add))
          (mul_le_mul' (show C + D ≤ B₁ by unfold B₁; rw [add_assoc]; exact le_add_self) le_rfl)
        _ = _ := (mul_add _ _ _).symm
    have hLocal := (add_le_add (add_le_add (le_rfl : n ≤ n) hC₂) hD₂).trans hR
    have hF : eLpNorm (F : V → ℝ) 2 volume = N f x := rfl
    have hG₀ : eLpNorm (fun v => phaseBracketMul ℓ g (x, v)) 2 volume = n := rfl
    have hJF : nonIsotropicEnergy K F ^ (1 / 2 : ℝ) = J K f x := rfl
    have hJH : nonIsotropicEnergy K H ^ (1 / 2 : ℝ) = J K h x := rfl
    rw [hF, hG₀, hJF, hJH] at h₂
    refine h₂.trans ((mul_le_mul' (mul_le_mul' le_rfl
      (add_le_add le_rfl (mul_le_mul' le_rfl hLocal))) le_rfl).trans ?_)
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)
    change B₀ * (N f x * j + J K f x * (B₁ * (n + r))) * J K h x ≤
      B₀ * B₁ * (N f x * j + J K f x * (n + r)) * J K h x
    rw [mul_assoc B₀ B₁]
    refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
    rw [show J K f x * (B₁ * (n + r)) = B₁ * (J K f x * (n + r)) by ac_rfl,
      mul_add B₁ (N f x * j)]
    exact add_le_add
      (le_mul_of_one_le_left' (show 1 ≤ B₁ from le_self_add.trans le_self_add)) le_rfl

end KineticTheory.Boltzmann
