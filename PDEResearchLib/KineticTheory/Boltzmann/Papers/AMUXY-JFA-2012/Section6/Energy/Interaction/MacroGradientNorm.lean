import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroPolynomialFlux
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroMomentBounds

/-!
# Comparing the positive-order coefficient norms

The dissipation `D_N` of Section 6.1 contains `‖∇_x A‖²_{H^{N−1}}`, the squared norms of all
derivatives of positive order `≤ N` of the macroscopic coefficients `A = (a, b, c)`. The interaction
estimate produces instead the first gradients of the derivatives of order `< N` of the coefficients
of the macroscopic polynomial. This file shows that the two are comparable: every positive-order
index is a first-order step from an index of order `< N`, and the normalized coefficients are
bounded combinations of the polynomial coefficients.

## Main results

* `InteractionIndex`, `spatialMacroGradientSq`: the indices and the squared gradient sum.
* `exists_spatialMacroCoefficientGradient_sq_le`: the coefficient norm of the microscopic energy
  inequality is bounded by the gradient sum.
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "I" => HydroIdx 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => Fin 3 → ℕ
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- Spatial indices whose first derivatives occur in the interaction
estimate. -/
abbrev InteractionIndex (N : ℕ) := ↥(spatialOrders (N - 1))

/-- Interaction indices have order `< N`. -/
theorem interactionIndex_lt {N : ℕ} (hN : 0 < N) (a : InteractionIndex N) :
    order a.val < N := by
  have he := mem_ofOrderLE.mp a.property
  omega

/-- The sum of the squared physical coefficient gradients controlled
by the three interaction rows. -/
def spatialMacroGradientSq {N : ℕ} (hN : 0 < N) (u : H N) : ℝ :=
  ∑ a : InteractionIndex N, ∑ i : I, ∑ j : Fin 3,
    ‖spatialMacroPolynomialGradient (interactionIndex_lt hN a) u i j‖ ^ 2

/-- Every nonzero spatial multi-index of order `≤ N` is `α + eⱼ` for an interaction index `α`. -/
private theorem positiveOrder_predecessor {N : ℕ} {b : A}
    (hb : order b ≤ N) (hb₀ : b ≠ 0) :
    ∃ a : InteractionIndex N, ∃ j : Fin 3, b = a.val + Pi.single j 1 := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < b j := by
    by_contra! h
    exact hb₀ (funext fun j => Nat.eq_zero_of_le_zero (h j))
  let a : A := b - Pi.single j 1
  have ha : a + Pi.single j 1 = b := by
    apply tsub_add_cancel_of_le
    intro k
    by_cases hk : k = j
    · subst k
      simpa only [Pi.single_eq_same] using (Nat.one_le_iff_ne_zero.mpr hj.ne')
    · simp [hk]
  have ha' : order a + 1 = order b := by
    classical
    rw [← ha]
    simp [order, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
  exact ⟨⟨a, mem_ofOrderLE.mpr (by omega)⟩, j, ha.symm⟩

/-- Each gradient of a polynomial coefficient is bounded by the square root of the gradient sum. -/
private theorem norm_spatialMacroPolynomialGradient_le_sqrt {N : ℕ} (hN : 0 < N)
    (u : H N) (a : InteractionIndex N) (i : I) (j : Fin 3) :
    ‖spatialMacroPolynomialGradient (interactionIndex_lt hN a) u i j‖ ≤
      Real.sqrt (spatialMacroGradientSq hN u) := by
  let F (b : InteractionIndex N) (k : I) (l : Fin 3) :=
    ‖spatialMacroPolynomialGradient (interactionIndex_lt hN b) u k l‖ ^ 2
  have h : F a i j ≤ spatialMacroGradientSq hN u :=
    (Finset.single_le_sum (f := F a i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun k => ∑ l, F a k l)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun b => ∑ k, ∑ l, F b k l)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ a)))
  exact (Real.le_sqrt (norm_nonneg _) (by exact (sq_nonneg _).trans h)).mpr h

/-- If all macroscopic polynomial coefficients are bounded by `D`, the normalized moments of the
macroscopic basis are bounded by `(4 + √6) D`. -/
private theorem norm_normalized_coefficients_le {N : ℕ} (u : H N)
    (a : Ix (derivativeOrders N 0)) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i : I, ‖spatialMacroPolynomialCLM a i u‖ ≤ D) (i : I) :
    ‖spatialEnergyMomentCLM (macroBasisSchwartz i) a u‖ ≤ (4 + Real.sqrt 6) * D := by
  let c := Real.sqrt 6
  let p (i : I) := spatialMacroPolynomialCLM a i u
  let f (i : I) := spatialEnergyMomentCLM (macroBasisSchwartz i) a u
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have he : f .energy = c • p .energy := by
    change f .energy = c • (c⁻¹ • f .energy)
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  cases i with
  | mass =>
    have hm : f .mass = p .mass + (3 : ℝ) • p .energy := by
      change f .mass = (f .mass - (3 / c) • f .energy) + (3 : ℝ) • (c⁻¹ • f .energy)
      rw [smul_smul, ← div_eq_mul_inv, sub_add_cancel]
    change ‖f .mass‖ ≤ _
    rw [hm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have h₁ := h .mass
    have h₂ := h .energy
    change ‖p .mass‖ ≤ D at h₁
    change ‖p .energy‖ ≤ D at h₂
    nlinarith [Real.sqrt_nonneg 6, mul_nonneg hD (Real.sqrt_nonneg 6)]
  | mom j =>
    exact (h (.mom j)).trans (by nlinarith [Real.sqrt_nonneg 6, mul_nonneg hD (Real.sqrt_nonneg 6)])
  | energy =>
    change ‖f .energy‖ ≤ _
    rw [he, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 6)]
    exact (mul_le_mul_of_nonneg_left (h .energy) (Real.sqrt_nonneg 6)).trans (by
      nlinarith)

/-- The coefficient norm used in the microscopic energy inequality
is bounded by the sum of gradients from the interaction rows. -/
theorem exists_spatialMacroCoefficientGradient_sq_le {K : CollisionKernel 3} {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K N,
      (spatialMacroCoefficientGradient u).toReal ^ 2 ≤ C * spatialMacroGradientSq hN u.toEnergy
        := by
  let C : ℝ := Fintype.card I * (spatialPositiveOrders N).card * (4 + Real.sqrt 6)
  refine ⟨C ^ 2, sq_nonneg _, fun u => ?_⟩
  let D := spatialMacroGradientSq hN u.toEnergy
  have hD : 0 ≤ D := by unfold D spatialMacroGradientSq; positivity
  have hBound (i : I) (b : ↥(spatialPositiveOrders N)) :
      (eLpNorm (spatialMacroCoefficient u i b.val) 2 volume).toReal ≤
        (4 + Real.sqrt 6) * Real.sqrt D := by
    have hb := Finset.mem_erase.mp b.property
    have hOrd := mem_ofOrderLE.mp hb.2
    obtain ⟨a, j, he⟩ := positiveOrder_predecessor hOrd hb.1
    rw [spatialMacroCoefficient, ← eLpNorm_congr_ae
      (spatialMomentCLM_apply_ae u (macroBasisSchwartz i) hOrd), ← Lp.enorm_def, toReal_enorm]
    let l : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex b.val, momentSpatialIndex_mem hOrd⟩
    have h (k : I) : ‖spatialMacroPolynomialCLM l k u.toEnergy‖ ≤ Real.sqrt D := by
      have hOrd' : order (a.val + Pi.single j 1) ≤ N := he ▸ hOrd
      let k' : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex (a.val + Pi.single j 1),
        momentSpatialIndex_mem hOrd'⟩
      have hl : l.val = momentSpatialIndex (a.val + Pi.single j 1) := congrArg momentSpatialIndex he
      exact (congrArg (fun d : Ix (derivativeOrders N 0) => ‖spatialMacroPolynomialCLM d k
        u.toEnergy‖)
        (Subtype.ext (show l.val = k'.val from hl))).trans_le
          (norm_spatialMacroPolynomialGradient_le_sqrt hN u.toEnergy a k j)
    exact norm_normalized_coefficients_le u.toEnergy l (Real.sqrt_nonneg _) h i
  have h : (spatialMacroCoefficientGradient u).toReal ≤ C * Real.sqrt D := by
    unfold spatialMacroCoefficientGradient spatialDerivativeSum
    rw [ENNReal.toReal_sum]
    · calc
        _ ≤ ∑ i : I, ∑ _ : ↥(spatialPositiveOrders N), (4 + Real.sqrt 6) * Real.sqrt D := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_coe_sort, ENNReal.toReal_sum]
          · exact Finset.sum_le_sum fun b _ => hBound i b
          · intro b _
            exact (memLp_spatialMomentDerivative u (macroBasisSchwartz i)
              (mem_ofOrderLE.mp (Finset.mem_of_mem_erase b.property))).eLpNorm_ne_top
        _ = _ := by simp [C]; ring
    · intro i _
      exact ENNReal.sum_ne_top.mpr fun b hb => (memLp_spatialMomentDerivative u
        (macroBasisSchwartz i)
        (mem_ofOrderLE.mp (Finset.mem_of_mem_erase hb))).eLpNorm_ne_top
  have hSq := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
  rwa [mul_pow, Real.sq_sqrt hD] at hSq

end KineticTheory.Boltzmann.AMUXY.JFA
