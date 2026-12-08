import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MomentDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.ProjectionNorm

/-!
# The macroscopic coefficient norms in (6.6) and (6.11)

The estimates (6.6) and (6.11) involve `‖A‖_{H^N}` and `‖∇_x A‖_{H^{N−1}}` for the coefficients
`A = (a, b, c)` of `P g`. This file defines the corresponding sums of `L²_x` norms of the normalized
coefficients, bounds the energy sum by the spatial energy, proves the product bound behind Lemma 6.1
in the form used by the quadratic moment and the microscopic energy, and the continuity and time
integrability of the gradient sum.

## Main results

* `spatialMacroCoefficient`, `spatialMacroCoefficientEnergy`, `spatialMacroCoefficientGradient`.
* `exists_spatialMacroCoefficientEnergy_le`: `‖A‖_{H^N} ≲ ‖g‖_{H^N_x L²_v}`.
* `exists_spatialMacroCoefficient_product_le`: the energy times gradient bound for products.
* `continuous_spatialMacroCoefficientGradient_toReal`,
  `memLp_spatialMacroCoefficientGradient_toReal`.
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "A" => Fin 3 → ℕ
local notation "I" => HydroIdx 3

/-- Normalized spatial macroscopic coefficients. -/
def spatialMacroCoefficient {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (i : I) (a : A) : V → ℝ :=
  spatialMomentDerivative u (macroBasisSchwartz i) a

/-- Sum of the spatial L² norms of the normalized coefficients through order (N-1). -/
def spatialMacroCoefficientEnergy {K : CollisionKernel 3} {N : ℕ} (u : W K N) : ℝ≥0∞ :=
  ∑ i : I, spatialDerivativeSum (spatialOrders (N - 1)) (spatialMacroCoefficient u i)

/-- Sum of the spatial L² norms of the positive-order macroscopic coefficients. -/
def spatialMacroCoefficientGradient {K : CollisionKernel 3} {N : ℕ} (u : W K N) : ℝ≥0∞ :=
  ∑ i : I, spatialDerivativeSum (spatialPositiveOrders N) (spatialMacroCoefficient u i)

/-- The coefficient energy sum is finite. -/
theorem spatialMacroCoefficientEnergy_ne_top {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    spatialMacroCoefficientEnergy u ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun a ha =>
    (memLp_spatialMomentDerivative u (macroBasisSchwartz i)
      ((mem_ofOrderLE.mp ha).trans (Nat.sub_le _ _))).eLpNorm_ne_top

/-- The coefficient gradient sum is finite. -/
theorem spatialMacroCoefficientGradient_ne_top {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    spatialMacroCoefficientGradient u ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun a ha =>
    (memLp_spatialMomentDerivative u (macroBasisSchwartz i)
      (mem_ofOrderLE.mp (Finset.mem_of_mem_erase ha))).eLpNorm_ne_top

/-- The energy of all macroscopic coefficients is controlled by the
original spatial energy. -/
theorem exists_spatialMacroCoefficientEnergy_le {K : CollisionKernel 3} {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W K N, spatialMacroCoefficientEnergy u ≤ C * ‖u.toEnergy‖ₑ := by
  let C := ∑ i : I, ∑ _a ∈ spatialOrders (N - 1),
    ‖(macroBasisSchwartz i).toLp 2 (volume : Measure V)‖ₑ
  have hC : C ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top
  refine ⟨C, hC, fun u => ?_⟩
  unfold spatialMacroCoefficientEnergy spatialDerivativeSum C
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a ha => ?_
  have h : (∑ j, a j) ≤ N := (mem_ofOrderLE.mp ha).trans (Nat.sub_le _ _)
  let j : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨momentSpatialIndex a,
    momentSpatialIndex_mem h⟩
  let ψ := macroBasisSchwartz i
  rw [spatialMacroCoefficient, ← eLpNorm_congr_ae (spatialMomentCLM_apply_ae u ψ h),
    ← Lp.enorm_def]
  change ‖velocityMomentCLM (ψ.toLp 2 (volume : Measure V)) (u.toEnergy.components j)‖ₑ ≤ _
  rw [← ofReal_norm, ← ofReal_norm (ψ.toLp 2 volume), ← ofReal_norm u.toEnergy,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((norm_velocityMomentCLM_le _ _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.toEnergy.components j) (norm_nonneg _)))

/-- Each pair of macroscopic derivatives obeys the energy times gradient
bound entering both the quadratic moment and the microscopic energy. -/
theorem exists_spatialMacroCoefficient_product_le {K : CollisionKernel 3}
    {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a b : A) (i j : I),
      order a + order b ≤ N →
      eLpNorm (spatialMacroCoefficient u i a * spatialMacroCoefficient u j b) 2 volume ≤
        C * ‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u := by
  obtain ⟨C, hC, hProd⟩ := exists_weakPartialDeriv_productTerm_le N hN
  obtain ⟨B, hB, hE⟩ := exists_spatialMacroCoefficientEnergy_le (K := K) (N := N)
  refine ⟨2 * C * B, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC) hB,
    fun u a b i j hab => ?_⟩
  let ψ := macroBasisSchwartz i
  let φ := macroBasisSchwartz j
  let m (ψ : 𝓢(V, ℝ)) := velocityMoment (volume : Measure V) u.toEnergy.representative ψ
  have ha : ∑ k, a k ≤ N := by unfold order at hab; omega
  have hb : ∑ k, b k ≤ N := by unfold order at hab; omega
  have h₁ := spatialMomentDerivative_ae_weakPartialDeriv u ψ ha
  have h₂ := spatialMomentDerivative_ae_weakPartialDeriv u φ hb
  rw [spatialMacroCoefficient, spatialMacroCoefficient, eLpNorm_congr_ae (h₁.mul h₂)]
  have h := hProd (memWkp_spatialMoment u ψ) (memWkp_spatialMoment u φ) a b hab
  let E := spatialMacroCoefficientEnergy u
  let D := spatialMacroCoefficientGradient u
  have hSum (S : Finset A) (hS : ∀ d ∈ S, order d ≤ N) (i : I) :
      spatialDerivativeSum S (fun d => weakPartialDeriv volume ⊤ d (m (macroBasisSchwartz i))) =
        spatialDerivativeSum S (spatialMacroCoefficient u i) := by
    unfold spatialDerivativeSum
    refine Finset.sum_congr rfl fun d hd => ?_
    exact eLpNorm_congr_ae (spatialMomentDerivative_ae_weakPartialDeriv u _ (hS d hd)).symm
  have hR (d : A) (hd : d ∈ spatialOrders (N - 1)) : order d ≤ N :=
    (mem_ofOrderLE.mp hd).trans (Nat.sub_le _ _)
  have hS (d : A) (hd : d ∈ spatialPositiveOrders N) : order d ≤ N :=
    mem_ofOrderLE.mp (Finset.mem_of_mem_erase hd)
  dsimp only at h
  rw [hSum _ hR i, hSum _ hR j, hSum _ hS i, hSum _ hS j] at h
  have hL (i : I) : spatialDerivativeSum (spatialOrders (N - 1)) (spatialMacroCoefficient u i) ≤
      B * ‖u.toEnergy‖ₑ :=
    (Finset.single_le_sum (f := fun j => spatialDerivativeSum (spatialOrders (N - 1))
      (spatialMacroCoefficient u j)) (fun _ _ => bot_le) (Finset.mem_univ i)).trans (hE u)
  have hD (i : I) : spatialDerivativeSum (spatialPositiveOrders N) (spatialMacroCoefficient u i)
    ≤ D :=
    Finset.single_le_sum (f := fun j => spatialDerivativeSum (spatialPositiveOrders N)
      (spatialMacroCoefficient u j)) (fun _ _ => bot_le) (Finset.mem_univ i)
  refine h.trans ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hL i) (hD j))
    (mul_le_mul' (hD i) (hL j)))).trans_eq ?_)
  change C * (B * ‖u.toEnergy‖ₑ * D + D * (B * ‖u.toEnergy‖ₑ)) =
    2 * C * B * ‖u.toEnergy‖ₑ * D
  rw [mul_comm D, ← two_mul]
  ac_rfl

/-- Each nonnegative macroscopic derivative norm is a continuous
function of the solution graph. -/
theorem continuous_toReal_eLpNorm_spatialMacroCoefficient {K : CollisionKernel 3} {N : ℕ}
    (i : I) {a : A} (ha : order a ≤ N) :
    Continuous (fun u : W K N => (eLpNorm (spatialMacroCoefficient u i a) 2 volume).toReal) := by
  let p : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨momentSpatialIndex a,
    momentSpatialIndex_mem ha⟩
  let L := spatialMomentCLM (K := K) (macroBasisSchwartz i) p
  have he (u : W K N) : (eLpNorm (spatialMacroCoefficient u i a) 2 volume).toReal = ‖L u‖ := by
    rw [spatialMacroCoefficient, ← eLpNorm_congr_ae
      (spatialMomentCLM_apply_ae u (macroBasisSchwartz i) ha), ← Lp.enorm_def, toReal_enorm]
  simp_rw [he]
  exact L.continuous.norm

/-- The finite sum controlling the macroscopic gradients acts
continuously on the spatial graph. -/
theorem continuous_spatialMacroCoefficientGradient_toReal {K : CollisionKernel 3} {N : ℕ} :
    Continuous (fun u : W K N => (spatialMacroCoefficientGradient u).toReal) := by
  classical
  have hS {a : A} (ha : a ∈ spatialPositiveOrders N) : order a ≤ N :=
    mem_ofOrderLE.mp (Finset.mem_of_mem_erase ha)
  have he (u : W K N) : (spatialMacroCoefficientGradient u).toReal =
      ∑ i : I, ∑ a ∈ spatialPositiveOrders N,
        (eLpNorm (spatialMacroCoefficient u i a) 2 volume).toReal := by
    unfold spatialMacroCoefficientGradient spatialDerivativeSum
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact ENNReal.toReal_sum fun a ha => (memLp_spatialMomentDerivative u
        (macroBasisSchwartz i) (hS ha)).eLpNorm_ne_top
    · intro i _
      exact ENNReal.sum_ne_top.mpr fun a ha => (memLp_spatialMomentDerivative u
        (macroBasisSchwartz i) (hS ha)).eLpNorm_ne_top
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a ha =>
    continuous_toReal_eLpNorm_spatialMacroCoefficient i (hS ha)

/-- The sum of the macroscopic derivative norms is square-integrable
in time for fields square-integrable in the solution graph. -/
theorem memLp_spatialMacroCoefficientGradient_toReal {K : CollisionKernel 3} {N : ℕ}
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) :
    MemLp (fun t => (spatialMacroCoefficientGradient (u t)).toReal) 2 μ := by
  classical
  let S := ↥(spatialPositiveOrders N)
  have hS (a : S) : order a.val ≤ N := mem_ofOrderLE.mp (Finset.mem_of_mem_erase a.property)
  let L (i : I) (a : S) := spatialMomentCLM (K := K) (macroBasisSchwartz i)
    ⟨momentSpatialIndex a.val, momentSpatialIndex_mem (hS a)⟩
  have h (i : I) (a : S) (t : ℝ) :
      (eLpNorm (spatialMacroCoefficient (u t) i a.val) 2 volume).toReal = ‖L i a (u t)‖ := by
    rw [spatialMacroCoefficient, ← eLpNorm_congr_ae
      (spatialMomentCLM_apply_ae (u t) (macroBasisSchwartz i) (hS a)), ← Lp.enorm_def, toReal_enorm]
  have he (t : ℝ) : (spatialMacroCoefficientGradient (u t)).toReal =
      ∑ i : I, ∑ a : S, ‖L i a (u t)‖ := by
    unfold spatialMacroCoefficientGradient spatialDerivativeSum
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun a _ => h i a t
      · exact fun a _ => (memLp_spatialMomentDerivative (u t) (macroBasisSchwartz i)
          (hS a)).eLpNorm_ne_top
    · intro i _
      exact ENNReal.sum_ne_top.mpr fun a ha => (memLp_spatialMomentDerivative (u t)
        (macroBasisSchwartz i) (hS ⟨a, ha⟩)).eLpNorm_ne_top
  simp_rw [he]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun a _ => ((L i a).comp_memLp' hu).norm

end KineticTheory.Boltzmann.AMUXY.JFA
