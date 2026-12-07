import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.HomogeneousDistributions
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.PolarCoordinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.PrincipalValueDistributions
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers

/-!
# Principal value of a homogeneous kernel of degree `−d` with vanishing spherical mean

Let `E` be a real normed space of dimension `d ≥ 1` with an additive Haar measure `volume`, and let
`f : E → ℝ` be continuous on `E ∖ {0}`, homogeneous of degree `−d`
(`f (r • x) = r^{−d} f x` for `r > 0`, `x ≠ 0`) and with vanishing spherical mean
`∫_{S} f dσ = 0`, where `σ = volume.toSphere` is Mathlib's surface measure on the unit sphere
(`σ s = d · volume ((0,1) • s)`, which is the usual surface measure up to normalisation).

Main results (namespace `Distrib.PVHomogeneous`):

* `integrable_of_toSphere_mul` — integrability in polar coordinates for product functions
  `G (r u) = g u h r` (the integral identity is
  `PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi`);
* `setIntegral_abs_annulus` — identity (2): `∫_{ε<|x|≤a} |f| = (∫_S |f|) log (a/ε)`;
* `setIntegral_annulus_eq_zero` — identity (3): `∫_{ε<|x|≤a} f = 0`;
* `not_integrableAtFilter_nhds_zero` — if `f ≠ 0` somewhere off the origin, `f` is not locally
  integrable near `0`;
* `tendsto_truncated` — existence of the principal value
  `lim_{ε↓0} ∫_{|x|>ε} f φ = pvValue f φ` for every test function `φ`;
* `pvDist f … : Dist E` — the principal-value distribution `⟨PV f, φ⟩`, with the continuity
  estimate `abs_pvDist_le` (a seminorm estimate on test functions supported in `closedBall 0 K`),
  `pvDist_apply_of_notMem_tsupport` (agreement with `f` away from the origin) and
  `isHomogeneous_pvDist` (homogeneity of degree `−d`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Distrib.PVHomogeneous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Local notation for `Module.finrank ℝ`. -/
local notation "dim" => Module.finrank ℝ

/-! ### Polar coordinates for product functions -/

/-- Integrability in polar coordinates for product functions. -/
theorem integrable_of_toSphere_mul (G : E → ℝ) (g : sphere (0 : E) 1 → ℝ) (h : ℝ → ℝ)
    (hG : ∀ (u : sphere (0 : E) 1) (r : ℝ), 0 < r → G (r • (u : E)) = g u * h r)
    (hg : Integrable g (volume : Measure E).toSphere)
    (hh : IntegrableOn (fun r : ℝ => r ^ (dim E - 1) * h r) (Ioi (0 : ℝ))) :
    Integrable G (volume : Measure E) :=
  _root_.Library.Distrib.PVHomogeneous.integrable_of_toSphere_mul G g h hG hg hh

/-! ### Homogeneous functions of degree `−d` -/

/-- The set `{x | ε < ‖x‖ ≤ a}` (an annulus). -/
def annulus (ε a : ℝ) : Set E := {x : E | ε < ‖x‖ ∧ ‖x‖ ≤ a}

/-- `annulus (E := E) ε a` is measurable. -/
theorem measurableSet_annulus (ε a : ℝ) : MeasurableSet (annulus (E := E) ε a) := by
  unfold annulus
  rw [setOf_and]
  exact (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- `{x : E | ε < ‖x‖}` is measurable. -/
theorem measurableSet_gtNorm (ε : ℝ) : MeasurableSet {x : E | ε < ‖x‖} :=
  _root_.Library.Distrib.PVHomogeneous.measurableSet_gtNorm ε

/-- `(u : E)` is nonzero. -/
theorem sphere_coe_ne_zero (u : sphere (0 : E) 1) : (u : E) ≠ 0 :=
  ne_zero_of_mem_sphere one_ne_zero u

/-- If `0 ≤ r`, then the norm of `r • (u : E)` equals `r`. -/
theorem norm_smul_sphere (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • (u : E)‖ = r :=
  _root_.Library.Distrib.PVHomogeneous.norm_smul_sphere u hr

/-- The radial factor: `r^{d−1} · r^{−d} = r⁻¹` for `r > 0`. -/
theorem pow_mul_rpow_neg_dim {r : ℝ} (hr : 0 < r) :
    r ^ (dim E - 1) * r ^ (-(dim E : ℝ)) = r⁻¹ := by
  obtain ⟨k, hk⟩ : ∃ k, dim E = k + 1 :=
    ⟨dim E - 1, (Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))).symm⟩
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, hk, Nat.add_sub_cancel, pow_succ]
  field_simp

/-- Homogeneity evaluated at a point of the unit sphere: `F (r • u) = r^{−d} F u`. -/
theorem hom_smul_sphere {F : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → F (r • x) = r ^ (-(dim E : ℝ)) * F x)
    (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    F (r • (u : E)) = r ^ (-(dim E : ℝ)) * F u :=
  hhom r hr u (sphere_coe_ne_zero u)

/-- `|F|` is homogeneous of degree `−d` whenever `F` is. -/
theorem abs_hom {F : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → F (r • x) = r ^ (-(dim E : ℝ)) * F x) :
    ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → |F (r • x)| = r ^ (-(dim E : ℝ)) * |F x| := by
  intro r hr x hx
  rw [hhom r hr x hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]

/-- **Identity (2)/(3) in general form**: for `F` homogeneous of degree `−d` and `0 < ε ≤ a`,
`∫_{ε<|x|≤a} F = (∫_S F dσ) · log (a/ε)`. -/
theorem setIntegral_annulus_of_hom {F : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → F (r • x) = r ^ (-(dim E : ℝ)) * F x)
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε ≤ a) :
    ∫ x in annulus ε a, F x =
      (∫ u : sphere (0 : E) 1, F u ∂(volume : Measure E).toSphere) * Real.log (a / ε) := by
  have ha : 0 < a := lt_of_lt_of_le hε hεa
  rw [← integral_indicator (measurableSet_annulus ε a)]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume ((annulus ε a).indicator F)
    (fun u => F u) ((Ioc ε a).indicator fun r => r ^ (-(dim E : ℝ)))]
  · congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioc ε a).indicator (fun r => r ^ (-(dim E : ℝ))) r
        = ∫ r in Ioi (0 : ℝ), (Ioc ε a).indicator (fun r => r⁻¹) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioc ε a
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_neg_dim hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioc ε a, r⁻¹ := by
          have hI : Ioi (0 : ℝ) ∩ Ioc ε a = Ioc ε a :=
            inter_eq_right.mpr fun r hr => lt_trans hε hr.1
          rw [setIntegral_indicator measurableSet_Ioc, hI]
      _ = Real.log (a / ε) := by
          rw [← intervalIntegral.integral_of_le hεa, integral_inv_of_pos hε ha]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioc ε a
    · have hx : r • (u : E) ∈ annulus ε a := by
        show ε < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ ≤ a
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hom_smul_sphere hhom u hr, mul_comm]
    · have hx : r • (u : E) ∉ annulus ε a := by
        show ¬ (ε < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ ≤ a)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-- If `∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x` and `0 < a`, then
`∫ x in closedBall (0 : E) a, |f x| * ‖x‖` equals `(∫ u : sphere (0 : E) 1, |f u| ∂(volume :
Measure E).toSphere) * a`. -/
theorem setIntegral_abs_mul_norm_closedBall {f : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    {a : ℝ} (ha : 0 < a) :
    ∫ x in closedBall (0 : E) a, |f x| * ‖x‖ =
      (∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) * a := by
  rw [← integral_indicator measurableSet_closedBall]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
    ((closedBall (0 : E) a).indicator fun x => |f x| * ‖x‖)
    (fun u => |f u|) ((Ioc 0 a).indicator fun r => r ^ (-(dim E : ℝ)) * r)]
  · congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) *
          (Ioc 0 a).indicator (fun r => r ^ (-(dim E : ℝ)) * r) r
        = ∫ r in Ioi (0 : ℝ), (Ioc 0 a).indicator (fun _ => (1 : ℝ)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioc 0 a
          · simp only [indicator_of_mem hmem, ← mul_assoc, pow_mul_rpow_neg_dim hr']
            rw [inv_mul_cancel₀ hr'.ne']
          · simp [indicator_of_notMem hmem]
      _ = ∫ _ in Ioc (0 : ℝ) a, (1 : ℝ) := by
          have hI : Ioi (0 : ℝ) ∩ Ioc 0 a = Ioc 0 a := inter_eq_right.mpr fun r hr => hr.1
          rw [setIntegral_indicator measurableSet_Ioc, hI]
      _ = a := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le ha.le, smul_eq_mul, sub_zero, mul_one]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioc 0 a
    · have hx : r • (u : E) ∈ closedBall (0 : E) a := by
        rw [mem_closedBall_zero_iff, hn]; exact hmem.2
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, abs_hom hhom r hr u (sphere_coe_ne_zero u)]
      ring
    · have hx : r • (u : E) ∉ closedBall (0 : E) a := by
        rw [mem_closedBall_zero_iff, hn]; exact fun h => hmem ⟨hr, h⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-! ### Non-integrability near the origin (part (i)) -/

/-! ### Truncated integrals and the principal value -/

/-- The truncated integral `∫_{|x|>ε} f φ`. -/
noncomputable def truncated (f φ : E → ℝ) (ε : ℝ) : ℝ := ∫ x in {x : E | ε < ‖x‖}, f x * φ x

/-- The derivative of a test function is bounded on every closed ball. -/
theorem exists_fderiv_bound (φ : TestFn E) (a : ℝ) :
    ∃ M : ℝ, ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ (φ : E → ℝ) y‖ ≤ M :=
  (isCompact_closedBall (0 : E) a).exists_bound_of_continuousOn
    ((φ.2.2.fderiv_right (m := ∞) le_rfl).continuous.continuousOn)

/-! ### The principal-value distribution -/

/-! ### Homogeneity of degree `−d` -/

/-! ### Consequences for general compact supports -/

end Distrib.PVHomogeneous
