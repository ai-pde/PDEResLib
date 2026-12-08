import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.CollisionMomentComponents

/-!
# Two macroscopic inputs in the quadratic moment estimate (6.6)

The term `H(11)` in the proof of (6.6) (p. 994) is a linear combination of `A² H(φ_k, φ_m)` with
`φ_k, φ_m ∈ N`. Its spatial derivatives are bounded by Lemma 6.1:
`‖∂^α H(11)‖ ≲ ‖∂^α A²‖ ≲ ‖∇_x A‖_{H^{N−1}} ‖A‖_{H^{N−1}}`. This file expands the collision moment
of two macroscopic fields in the Gaussian basis and applies Lemma 6.1.

## Main results

* `testedSpatialComponents`: a velocity moment of two chosen spatial derivatives.
* `IsPowerLawNonCutoff.exists_eLpNorm_testedSpatialComponents_macro_le`: the bound for two
  macroscopic inputs.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "I" => HydroIdx 3
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- A fixed velocity moment of two chosen derivatives. -/
def AMUXY.JFA.testedSpatialComponents {K : CollisionKernel 3} {N : ℕ}
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) (u v : W K N) (a b : Ix (derivativeOrders N 0)) (x : V) : ℝ :=
  B (spatialVelocitySection u (macroSpatialIndex a) x)
    (spatialVelocitySection v (macroSpatialIndex b) x)

/-- Expansion of a bilinear form on two finite syntheses. -/
private theorem AMUXY.JFA.testedGaussianSynthesis {K : CollisionKernel 3}
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) (q : I → D K) (r z : I → ℝ) :
    B (∑ i, r i • q i) (∑ j, z j • q j) =
      ∑ ij : I × I, B (q ij.1) (q ij.2) * (r ij.1 * z ij.2) := by
  rw [Fintype.sum_prod_type]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ac_rfl

/-- For two macroscopic inputs, the tested moment is almost everywhere the finite sum of products of
coefficient derivatives with the moments of the basis profiles. -/
private theorem AMUXY.JFA.testedSpatialComponents_macro_ae {K : CollisionKernel 3} {s γ : ℝ} {N : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (B : D K →L[ℝ] D K →L[ℝ] ℝ) (u : W K N)
    (a b : Ix (derivativeOrders N 0)) :
    let q (i : I) := hK.schwartzToVelocityDissipation (macroBasisSchwartz i)
    let r (i : I) := spatialMacroCoefficient u i (macroSpatialIndex a)
    let z (i : I) := spatialMacroCoefficient u i (macroSpatialIndex b)
    testedSpatialComponents B (spatialMacroPart hK u) (spatialMacroPart hK u) a b =ᵐ[volume]
      ∑ ij : I × I, (B (q ij.1) (q ij.2)) • (r ij.1 * z ij.2) := by
  intro q r z
  unfold testedSpatialComponents
  rw [spatialVelocitySection_eq_component, spatialVelocitySection_eq_component]
  filter_upwards [ae_velocitySlice_spatialMacroPart hK u a, ae_velocitySlice_spatialMacroPart hK
    u b]
    with x hx hy
  let U := velocitySlice K ((spatialMacroPart hK u).toEnergy.components a) x
  let V' := velocitySlice K ((spatialMacroPart hK u).toEnergy.components b) x
  have h₁ : U = ∑ i, r i x • q i := hx
  have h₂ : V' = ∑ i, z i x • q i := hy
  have h₃ := (congrArg₂ (fun f g : D K => B f g) h₁ h₂).trans
    (testedGaussianSynthesis B q (fun i => r i x) (fun i => z i x))
  change B U V' = _
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using h₃

/-- The two macroscopic inputs require only the ordinary energy and the
positive-order macroscopic coefficients. This is Lemma 6.1 applied to
the finite Gaussian expansion of the collision moment. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_eLpNorm_testedSpatialComponents_macro_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (hN : 3 ≤ N)
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a b : Ix (derivativeOrders N 0)),
      (∑ j, (a.val + b.val) j) ≤ N →
      let Q := testedSpatialComponents B (spatialMacroPart hK u) (spatialMacroPart hK u) a b
      MemLp Q 2 volume ∧ eLpNorm Q 2 volume ≤
        C * (‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u) := by
  obtain ⟨C, hC, hProd⟩ := exists_spatialMacroCoefficient_product_le (K := K) hN
  let q (i : I) := hK.schwartzToVelocityDissipation (macroBasisSchwartz i)
  let c (ij : I × I) := B (q ij.1) (q ij.2)
  refine ⟨(∑ ij, ‖c ij‖ₑ) * C, ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ =>
    enorm_ne_top) hC,
    fun u a b hab => ?_⟩
  intro Q
  let r (i : I) := spatialMacroCoefficient u i (macroSpatialIndex a)
  let z (i : I) := spatialMacroCoefficient u i (macroSpatialIndex b)
  let F (ij : I × I) := c ij • (r ij.1 * z ij.2)
  have he : Q =ᵐ[volume] ∑ ij, F ij := testedSpatialComponents_macro_ae hK B u a b
  have hOrd : MultiIndex.order (macroSpatialIndex a) + MultiIndex.order (macroSpatialIndex b)
    ≤ N := by
    rw [order_macroSpatialIndex, order_macroSpatialIndex, ← Finset.sum_add_distrib]
    exact hab
  have h₁ (ij : I × I) : eLpNorm (r ij.1 * z ij.2) 2 volume ≤
      C * (‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u) := by
    exact (hProd u _ _ _ _ hOrd).trans_eq (mul_assoc _ _ _)
  have hR (i : I) : MemLp (r i) 2 volume :=
    memLp_spatialMomentDerivative u _ ((order_macroSpatialIndex a).trans_le a.property.1)
  have hZ (i : I) : MemLp (z i) 2 volume :=
    memLp_spatialMomentDerivative u _ ((order_macroSpatialIndex b).trans_le b.property.1)
  have hF (ij : I × I) : MemLp (F ij) 2 volume := by
    have h₂ : MemLp (r ij.1 * z ij.2) 2 volume :=
      ⟨(hR ij.1).1.mul (hZ ij.2).1, lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top enorm_ne_top
          (spatialMacroCoefficientGradient_ne_top u))) (h₁ ij))⟩
    exact h₂.const_smul _
  have hSum : MemLp (∑ ij, F ij) 2 volume := memLp_finsetSum' _ fun ij _ => hF ij
  refine ⟨hSum.ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  calc
    _ ≤ ∑ ij, eLpNorm (F ij) 2 volume :=
      eLpNorm_sum_le (fun ij _ => (hF ij).1) one_le_two
    _ ≤ ∑ ij, ‖c ij‖ₑ * (C * (‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u)) :=
      Finset.sum_le_sum fun ij _ => eLpNorm_const_smul_le.trans (mul_le_mul' le_rfl (h₁ ij))
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

end KineticTheory.Boltzmann
