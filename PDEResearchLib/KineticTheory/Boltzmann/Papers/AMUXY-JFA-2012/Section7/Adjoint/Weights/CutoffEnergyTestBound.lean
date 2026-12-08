import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.FixedCutoffFields
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.CutoffRiesz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.LinearRieszLift

/-! # Uniform regularized test bounds for the cutoff energy pairing

The uniform bound needed in `Adjoint/Riesz/CollisionRieszAgreement.lean`. For fixed smooth inputs
(`FixedCutoffField`), consider the cutoff pairing with one term `∂^a(⟨v⟩^{2p(a)} ∂^a φ)` of the
energy-test adjoint. Expand it by the cutoff Leibniz formula (`cutoffPhaseLeibnizTerms_eq_tested`).
Each term has the form `P(∂ f, ∂ g, ⟨v⟩^{p(a)} ∂^a φ)` and is bounded by `C · phaseComponentNorm` of
`⟨v⟩^{p(a)} ∂^a φ` (`exists_fixedCutoffField_weightedTest`). That norm is in turn controlled by the
regularized test norm of `φ`, through the inclusion `j` into the dissipation graph.

## Main result

* `IsPowerLawNonCutoff.exists_cutoffEnergyTestComponent_bound`: the bound, uniform in the angular
  cutoff `ε` and the relative-speed bound `R`.

## Implementation notes

The regularized test norm controls `⟨v⟩^{p(a)} ∂^a φ` in the collision graph through any continuous
inclusion `j` of the regularized test space into the dissipation graph whose energy part is the
standard inclusion. The constant of the theorem depends on `‖j‖`.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => smoothPhaseDerivatives
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)

/-- The collision component norm of one stored component is at most twice the graph norm. -/
private theorem AMUXY.JFA.phaseComponentNorm_le_graph {K : CollisionKernel 3} {N M : ℕ} {p : A → ℝ}
    (u : W K N M p) (a : Ix (derivativeOrders N M)) :
    phaseComponentNorm K (u.toEnergy.components a) ≤ 2 * ‖u‖ₑ := by
  have hE : ‖u.toEnergy.components a‖ ≤ ‖u‖ :=
    (PiLp.norm_apply_le _ _).trans u.norm_toEnergy_le
  have hD : ‖u.coordinates.snd a‖ ≤ ‖u‖ :=
    (PiLp.norm_apply_le _ _).trans (WithLp.norm_snd_le _ u.coordinates)
  have he : ⇑(u.coordinates.snd a) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector (u.toEnergy.components a) := u.ofGraph.property a
  rw [phaseComponentNorm, ← Lp.enorm_def, ← eLpNorm_congr_ae he,
    ← Lp.enorm_def, two_mul]
  simp only [← ofReal_norm]
  exact add_le_add (ENNReal.ofReal_le_ofReal hE) (ENNReal.ofReal_le_ofReal hD)

/-- For a test `φ`, the collision component norm of `⟨v⟩^{p(a)} ∂^a φ` is at most `2 ‖j‖` times the
regularized test norm of `φ`. -/
private theorem AMUXY.JFA.phaseComponentNorm_le_regularized
    {K : CollisionKernel 3} {N M : ℕ} {p : A → ℝ}
    (j : RegularizedTestSpace N M p →L[ℝ] W K N M p)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N M p)
    (a : Ix (derivativeOrders N M)) (φ : S) :
    phaseComponentNorm K (phaseBracketMul (p a.val) (D φ a.val)) ≤
      (2 * ENNReal.ofReal ‖j‖) * ‖smoothEnergyLinear (derivativeOrders (N + 1) (M + 1))
        (fun b => p b + 1) φ‖ₑ := by
  let v := smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun b => p b + 1) φ
  have he : (j v).toEnergy = smoothEnergyLinear (derivativeOrders N M) p φ := by
    have hv : (j v).toEnergy = regularizedToEnergy N M p v := congrFun (congrArg DFunLike.coe hj) v
    rw [hv]
    apply PhaseSobolevSpace.ext_ae
    exact ((regularizedToEnergy_representative v).trans (smoothEnergyLinear_spec _ _ φ).1).trans
      (smoothEnergyLinear_spec _ _ φ).1.symm
  have hφ := (smoothEnergyLinear_spec (derivativeOrders N M) p φ).2 a
  rw [← he] at hφ
  have hN : phaseComponentNorm K (phaseBracketMul (p a.val) (D φ a.val)) =
      phaseComponentNorm K ((j v).toEnergy.components a) := by
    unfold phaseComponentNorm
    rw [eLpNorm_congr_ae hφ.symm, eLpNorm_congr_ae (phaseCollisionVector_congr_ae K hφ.symm)]
  rw [hN, mul_assoc]
  refine (phaseComponentNorm_le_graph (j v) a).trans (mul_le_mul' le_rfl ?_)
  change ‖j v‖ₑ ≤ ENNReal.ofReal ‖j‖ * ‖v‖ₑ
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (j.le_opNorm v)

/-- A finite sum of terms bounded by `C x · B` is bounded by `(∑ C x) · B`. -/
private theorem AMUXY.JFA.enorm_list_sum_le_bound {α : Type*} (l : List α)
    (F : α → ℝ) (C : α → ℝ≥0∞) (B : ℝ≥0∞) (h : ∀ x ∈ l, ‖F x‖ₑ ≤ C x * B) :
    ‖(l.map F).sum‖ₑ ≤ (l.map C).sum * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine (enorm_add_le _ _).trans (add_le_add (h _ (List.mem_cons_self ..)) (ih ?_))
    exact fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- A differentiated cutoff pairing costs the regularized test norm of `φ`. The constant is uniform
in the angular and relative-speed bounds. The proof writes `a` as a word of coordinate directions
(`exists_phaseWordIndex_eq`), expands the cutoff pairing by `cutoffPhaseLeibnizTerms_eq_tested`, and
bounds each Leibniz term by `exists_fixedCutoffField_weightedTest` and
`phaseComponentNorm_le_regularized`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_cutoffEnergyTestComponent_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (f g : FixedCutoffField) (hc : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    {N M : ℕ} {p : A → ℝ}
    (j : RegularizedTestSpace N M p →L[ℝ] W K N M p)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N M p)
    (a : Ix (derivativeOrders N M)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε > 0, ∀ R : ℝ, ∀ φ : S,
      ‖phaseBackgroundPairing (relativeSpeedRestriction (K.angularTruncation ε) R)
        (maxwellianDerivative []) f.field g.field (D (phaseBracketMul (2 * p a.val)
          (D φ a.val)) a.val)‖ₑ ≤ C * ‖smoothEnergyLinear
            (derivativeOrders (N + 1) (M + 1)) (fun b => p b + 1) φ‖ₑ := by
  obtain ⟨k, hk₀⟩ := exists_phaseWordIndex_eq a.val
  let l := phaseLeibnizTerms k ⟨0, 0, []⟩
  choose C hC hBounds using fun t : PhaseLeibnizTerm =>
    hK.exists_fixedCutoffField_weightedTest hsoft f g hc t.first t.second t.maxwellian (p a.val)
  have hSum : (l.map C).sum ≠ ⊤ := by
    induction l with
    | nil => simp
    | cons t l ih => exact ENNReal.add_ne_top.mpr ⟨hC t, ih⟩
  refine ⟨(l.map C).sum * (2 * ENNReal.ofReal ‖j‖), by finiteness, fun ε hε R φ => ?_⟩
  let J := relativeSpeedRestriction (K.angularTruncation ε) R
  let u := smoothCollisionCoreWeight (p a.val) (smoothCollisionCoreDerivative a.val φ)
  let h := smoothCollisionCoreWeight (p a.val) u
  have hJ : J.collisionMeasure ≤ K.collisionMeasure := by
    rw [relativeSpeedRestriction_collisionMeasure]
    exact Measure.restrict_le_self.trans (collisionMeasure_angularTruncation_le K ε)
  let F (t : PhaseLeibnizTerm) := phaseBackgroundPairing J
    (maxwellianDerivative t.maxwellian) (D f.field t.first) (D g.field t.second) h
  have hF (t : PhaseLeibnizTerm) : ‖F t‖ₑ ≤ C t * phaseComponentNorm K u :=
    (hBounds t u).2 J hJ
  have hL := hK.cutoffPhaseLeibnizTerms_eq_tested (R := R) hk hkin hε k f.smooth g.smooth
    f.schwartzSlices g.schwartzSlices h
  change (l.map F).sum = _ at hL
  have hW : (h : Phase → ℝ) = phaseBracketMul (2 * p a.val) (D φ a.val) := by
    funext z
    change bracket z.2 ^ p a.val * (bracket z.2 ^ p a.val * D φ a.val z) =
      bracket z.2 ^ (2 * p a.val) * D φ a.val z
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), two_mul]
  rw [hk₀, hW] at hL
  have hE := enorm_list_sum_le_bound l F C (phaseComponentNorm K u) (fun t _ => hF t)
  rw [hL, enorm_mul, ← ofReal_norm, norm_pow, norm_neg, norm_one, one_pow, ENNReal.ofReal_one,
    one_mul] at hE
  rw [mul_assoc]
  exact hE.trans (mul_le_mul' le_rfl (phaseComponentNorm_le_regularized j hj a φ))

end KineticTheory.Boltzmann
