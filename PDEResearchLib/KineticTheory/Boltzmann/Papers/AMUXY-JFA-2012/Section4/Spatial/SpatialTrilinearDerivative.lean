import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialComponents

/-!
# Spatial derivative bound for the nonlinear collision form

Proposition 4.3 of the paper (p. 976), for spatial derivatives only. Since `Γ` acts only in
velocity, the Leibniz rule in `x` reads `∂^α_x Γ(f, g) = ∑_{α₁+α₂=α} C Γ(∂^{α₁}_x f, ∂^{α₂}_x g)`
(p. 975). Each term is estimated by Theorem 1.2 at almost every position, then in `x` by the Sobolev
embedding `H^{3/2+ε}_x ⊂ L^∞_x` or Lemma 4.2, according to whether `|α₁| ≤ N − 2` or `|α₂| ≤ 1`,
exactly as in the paper.

## Main results

* `phaseLeibnizCoefficient`: the product of coordinate binomial coefficients.
* `spatialCollisionDerivativePairing`: the tested spatial derivative of `Γ(f, g)`, written as the
  finite Leibniz expansion on the weak derivative components.
* `spatialLeibniz_lowOrder`: one of the two indices leaves room for the embedding when `N ≥ 3`.
* `IsPowerLawNonCutoff.exists_spatialCollisionPairing_components_le`: the bound for one term.
* `IsPowerLawNonCutoff.exists_spatialCollisionDerivativePairing_le`: Proposition 4.3.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "S" => SpatialDissipationSpace

/-- The product of coordinate binomial coefficients in the spatial Leibniz rule. -/
def AMUXY.JFA.phaseLeibnizCoefficient (a b : Idx) : ℕ :=
  ∏ i, (a i).choose (b i)

/-- The pairing of the spatial derivative of the collision form with a test field,
written as the finite Leibniz expansion on neighboring weak graph components. -/
def AMUXY.JFA.spatialCollisionDerivativePairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (f g : S K N) (a : I (derivativeOrders N 0)) (h : Phase → ℝ) : ℝ :=
  ∑ b ∈ Finset.Iic a.val, (phaseLeibnizCoefficient a.val b : ℝ) *
    spatialCollisionPairing hK hγ (spatialComponents f.toEnergy b)
      (spatialComponents g.toEnergy (a.val - b)) h

/-- At least one of two spatial indices whose sum has order at most (N)
leaves two derivatives for the Sobolev embedding when (N ≥ 3). -/
private theorem AMUXY.JFA.spatialLeibniz_lowOrder {N : ℕ} (hN : 3 ≤ N)
    (a b : I (derivativeOrders N 0)) (hab : (∑ i, (a.val + b.val) i) ≤ N) :
    (∑ i, a.val i) + 2 ≤ N ∨ (∑ i, b.val i) + 2 ≤ N := by
  simp only [Pi.add_apply, Finset.sum_add_distrib] at hab
  omega

/-- The estimate for each Leibniz term, with full energy and dissipation norms on its inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialCollisionPairing_components_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ f g : S K N,
      ∀ a b : I (derivativeOrders N 0), (∑ i, (a.val + b.val) i) ≤ N →
      ∀ {h : Phase → ℝ}, Measurable h → MemLp h 2 volume →
      sliceDissipation K h ≠ ⊤ →
      (∫⁻ x : V, ‖spatialCollisionIntegrand hK hγ (spatialComponents f.toEnergy a.val)
          (spatialComponents g.toEnergy b.val) h x‖ₑ) ≤ C *
        (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
          phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ) *
        sliceDissipation K h ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := hK.exists_spatialCollisionIntegrand_bound hsoft hγ
  obtain ⟨M, hM, hEmb⟩ := hK.exists_velocitySlice_spatialComponents_le hsoft
  refine ⟨C * M, ENNReal.mul_ne_top hC hM, fun {N} hN f g a b hab {q} hq hq₂ hqD => ?_⟩
  let u := ![spatialComponents f.toEnergy a.val, spatialComponents g.toEnergy b.val, q]
  have hm (i : Fin 3) : Measurable (u i) := by
    fin_cases i
    · exact measurable_spatialComponents f.toEnergy a.val
    · exact measurable_spatialComponents g.toEnergy b.val
    · exact hq
  have h₂ (i : Fin 3) : MemLp (u i) 2 volume := by
    fin_cases i
    · exact memLp_spatialComponents f.toEnergy a
    · exact memLp_spatialComponents g.toEnergy b
    · exact hq₂
  have hf := sliceDissipation_spatialComponents_le f a
  have hg := sliceDissipation_spatialComponents_le g b
  have hD (i : Fin 3) : sliceDissipation K (u i) ≠ ⊤ := by
    fin_cases i
    · exact ne_top_of_le_ne_top f.finite_dissipation hf
    · exact ne_top_of_le_ne_top g.finite_dissipation hg
    · exact hqD
  have hf' := ENNReal.rpow_le_rpow hf (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hg' := ENNReal.rpow_le_rpow hg (by norm_num : 0 ≤ (1 / 2 : ℝ))
  change (∫⁻ x : V, ‖spatialCollisionIntegrand hK hγ (u 0) (u 1) (u 2) x‖ₑ) ≤ _
  rcases spatialLeibniz_lowOrder hN a b hab with ha | hb
  · have h := h u hm h₂ hD 0 1 (Or.inl ⟨rfl, rfl⟩)
      (ENNReal.mul_ne_top hM enorm_ne_top)
      (ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg (by norm_num) f.finite_dissipation))
      (hEmb f a ha)
    rw [show u 2 = q from rfl] at h
    have h₁ := mul_le_mul_right hg' (M * ‖f.toEnergy‖ₑ)
    have h₂' := mul_le_mul_right (eLpNorm_spatialComponents_le g.toEnergy b)
      (M * phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ))
    refine h.trans ((mul_le_mul_left (mul_le_mul_right (add_le_add h₁ h₂') C) _).trans_eq ?_)
    ring
  · have h := h u hm h₂ hD 1 0 (Or.inr ⟨rfl, rfl⟩)
      (ENNReal.mul_ne_top hM enorm_ne_top)
      (ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg (by norm_num) g.finite_dissipation))
      (hEmb g b hb)
    rw [show u 2 = q from rfl] at h
    have h₁ := mul_le_mul_right hf' (M * ‖g.toEnergy‖ₑ)
    have h₂' := mul_le_mul_right (eLpNorm_spatialComponents_le f.toEnergy a)
      (M * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ))
    refine h.trans ((mul_le_mul_left (mul_le_mul_right (add_le_add h₁ h₂') C) _).trans_eq ?_)
    ring

/-- Proposition 4.3 on the evolution's spatial derivative graph.
The test factor uses only its integrated collision energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialCollisionDerivativePairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S K N, ∀ a : I (derivativeOrders N 0),
      ∀ {h : Phase → ℝ}, Measurable h → MemLp h 2 volume → sliceDissipation K h ≠ ⊤ →
      ‖spatialCollisionDerivativePairing hK hγ f g a h‖ₑ ≤ C *
        (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
          phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ) *
        sliceDissipation K h ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := hK.exists_spatialCollisionPairing_components_le hsoft hγ
  let B (a : I (derivativeOrders N 0)) : ℝ≥0∞ :=
    ∑ b ∈ Finset.Iic a.val, (phaseLeibnizCoefficient a.val b : ℝ≥0∞)
  have hB : (∑ a, B a) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun b _ => ?_
    exact ENNReal.natCast_ne_top _
  refine ⟨(∑ a, B a) * C, ENNReal.mul_ne_top hB hC, fun f g a q hq hq₂ hqD => ?_⟩
  let E := ‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
    phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ
  let T := sliceDissipation K q ^ (1 / 2 : ℝ)
  unfold spatialCollisionDerivativePairing
  refine (enorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ Finset.Iic a.val, (phaseLeibnizCoefficient a.val b : ℝ≥0∞) * (C * E * T) := by
      refine Finset.sum_le_sum fun b hb => ?_
      let i : I (derivativeOrders N 0) :=
        ⟨b, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp hb) a.property⟩
      let j : I (derivativeOrders N 0) :=
        ⟨a.val - b, (derivativeOrders N 0).downward_closed (tsub_le_self) a.property⟩
      have he : i.val + j.val = a.val := by
        funext k
        exact Nat.add_sub_of_le (Finset.mem_Iic.mp hb k)
      have horder : (∑ k, (i.val + j.val) k) ≤ N := by rw [he]; exact a.property.1
      rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      have he' := enorm_integral_le_lintegral_enorm (μ := (volume : Measure V))
        (spatialCollisionIntegrand hK hγ (spatialComponents f.toEnergy i.val)
          (spatialComponents g.toEnergy j.val) q)
      exact mul_le_mul_right (he'.trans (h hN f g i j horder hq hq₂ hqD)) _
    _ = B a * C * E * T := by
      rw [← Finset.sum_mul]
      unfold B
      ac_rfl
    _ ≤ _ := by
      exact mul_le_mul_left (mul_le_mul_left
        (mul_le_mul_left (Finset.single_le_sum (f := B) (fun _ _ => bot_le) (Finset.mem_univ a)) C)
        E) T

end KineticTheory.Boltzmann
