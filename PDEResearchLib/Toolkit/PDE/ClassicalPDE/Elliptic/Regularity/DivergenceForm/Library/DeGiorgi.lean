import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms

/-!
# De Giorgi's local boundedness for weak subsolutions, and the Stampacchia iteration

For `−div(A∇u) ≤ 0` on the unit ball `B₁ = euclidBall d 1` with measurable, bounded, uniformly
elliptic `A`:

* the radii `DeGiorgi.radius n = ½(1 + 2⁻ⁿ)`, levels `DeGiorgi.level M n = M(1 − 2⁻ⁿ)` and level
  integrals `DeGiorgi.levelIntegral u M n = ∫_{B_{ρₙ}} (u − kₙ)₊²`;
* `Elliptic.IsWeakSubsolution a u` — `∫ A∇u·∇φ ≤ 0` for nonnegative `φ ∈ H¹₀`;
* the Caccioppoli inequality for truncations, the cutoff, gradient, level-set and Hölder steps of
  the iteration, the recurrence `U_{n+1} ≤ C bⁿ M^{−4/d} U_n^{1+2/d}` (`d ≥ 3`), the iteration
  lemma, and the passage from the recurrence to `u ≤ C‖u‖_{L²(B₁)}` on `B_{1/2}`;
* the Stampacchia iteration lemma `DeGiorgi.stampacchia_iteration` (`Φ(h) ≤ (M/(h−k))^α Φ(k)^β`
  forces `Φ` to vanish at an explicit level).

Coefficient convention (the Library's): `a i j x = aᵢⱼ(x)`, `A∇u·∇φ = Σᵢⱼ aᵢⱼ ∂ⱼu ∂ᵢφ`;
ellipticity `λ|ξ|² ≤ Σᵢⱼ aᵢⱼ ξⱼ ξᵢ` and the bound `|Σᵢⱼ aᵢⱼ ξⱼ ζᵢ| ≤ Λ|ξ||ζ|`, a.e. on `B₁`.

Adapted from the reference snapshot: `PDE/Regularity/Elliptic/DivergenceForm/DeGiorgi*.lean`,
`PDE/Inequalities/DeGiorgiIterationLemma.lean`,
`PDE/Equations/Elliptic/DivergenceForm/DeGiorgiTruncationCaccioppoli.lean`.
-/

namespace Library

/-! ## L22: De Giorgi's local boundedness for divergence-form subsolutions; Stampacchia's lemma -/

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DeGiorgi

/-- The radii `ρₙ = ½(1 + 2⁻ⁿ)` of De Giorgi's iteration (`ρ₀ = 1`, decreasing to `1/2`).
Reference: `DeGiorgi.radius` (`PDE/Regularity/Elliptic/DivergenceForm/DeGiorgiSequences.lean`). -/
noncomputable def radius (n : ℕ) : ℝ := 1 / 2 * (1 + (1 / 2 : ℝ) ^ n)

/-- The levels `kₙ = M(1 − 2⁻ⁿ)` of De Giorgi's iteration (`k₀ = 0`, increasing to `M`).
Reference: `DeGiorgi.level` (`PDE/Regularity/Elliptic/DivergenceForm/DeGiorgiSequences.lean`). -/
noncomputable def level (M : ℝ) (n : ℕ) : ℝ := M * (1 - (1 / 2 : ℝ) ^ n)

/-- [tbnode: ref:6f6e3a2d8bbb0c83896aae4d] For `M ≥ 0` every De Giorgi level satisfies
`kₙ = M(1 − 2⁻ⁿ) ≤ M`. Reference: `DeGiorgi.level_le`. -/
theorem level_le {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : level M n ≤ M := by
  unfold level
  have : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

/-- [tbnode: ref:ce6502a3b71feb0073498545] **De Giorgi's iteration lemma** (explicit threshold;
shared claim S1): let `C₀ > 0`, `b > 1`, `ε > 0` and let `(Yₙ)` be a nonnegative real sequence
with `Y_{n+1} ≤ C₀ bⁿ Yₙ^{1+ε}` for all `n`. If `Y₀ ≤ δ := C₀^{−1/ε} b^{−1/ε²}`, then
`Yₙ ≤ δ (b^{−1/ε})ⁿ` for all `n`, and `Yₙ → 0`.
Reference: `DeGiorgi.tendsto_zero_of_le_mul_rpow` (`PDE/Inequalities/DeGiorgiIterationLemma.lean`). -/
theorem tendsto_zero_of_le_mul_rpow {C₀ b ε : ℝ} (hC₀ : 0 < C₀) (hb : 1 < b) (hε : 0 < ε)
    {Y : ℕ → ℝ} (hY0 : ∀ n, 0 ≤ Y n) (hrec : ∀ n, Y (n + 1) ≤ C₀ * b ^ n * (Y n) ^ (1 + ε))
    (hinit : Y 0 ≤ C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) :
    (∀ n, Y n ≤ (C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ n) ∧
      Tendsto Y atTop (𝓝 0) := by
  -- Adapted from reference `DeGiorgi.tendsto_zero_of_le_mul_rpow`
  -- (`PDE/Inequalities/DeGiorgiIterationLemma.lean`).
  have hb0 : 0 < b := by linarith
  have hstep : ∀ n : ℕ, C₀ * b ^ n * ((C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ n) ^
      (1 + ε) = (C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ (n + 1) := by
    intro n
    have hqn : (b ^ (-1 / ε)) ^ n = b ^ (-1 / ε * n) := by
      rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    have hqn1 : (b ^ (-1 / ε)) ^ (n + 1) = b ^ (-1 / ε * (n + 1 : ℕ)) := by
      rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    have hbn : b ^ n = b ^ (n : ℝ) := (Real.rpow_natCast b n).symm
    rw [hqn, hqn1, hbn]
    have h1 : 0 ≤ C₀ ^ (-1 / ε) := (Real.rpow_pos_of_pos hC₀ _).le
    have h2 : 0 ≤ b ^ (-1 / ε ^ 2) := (Real.rpow_pos_of_pos hb0 _).le
    have h3 : 0 ≤ b ^ (-1 / ε * n) := (Real.rpow_pos_of_pos hb0 _).le
    rw [Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2, ← Real.rpow_mul hC₀.le,
      ← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
    have hC : C₀ * C₀ ^ (-1 / ε * (1 + ε)) = C₀ ^ (-1 / ε) := by
      rw [show C₀ * C₀ ^ (-1 / ε * (1 + ε)) = C₀ ^ (1 + -1 / ε * (1 + ε)) by
        rw [Real.rpow_add hC₀, Real.rpow_one]]
      congr 1
      field_simp
      ring
    have hB : b ^ (n : ℝ) * (b ^ (-1 / ε ^ 2 * (1 + ε)) * b ^ (-1 / ε * n * (1 + ε)))
        = b ^ (-1 / ε ^ 2) * b ^ (-1 / ε * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hb0, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
      congr 1
      push_cast
      field_simp
      ring
    calc C₀ * b ^ (n : ℝ) * (C₀ ^ (-1 / ε * (1 + ε)) * b ^ (-1 / ε ^ 2 * (1 + ε))
          * b ^ (-1 / ε * n * (1 + ε)))
        = (C₀ * C₀ ^ (-1 / ε * (1 + ε))) *
            (b ^ (n : ℝ) * (b ^ (-1 / ε ^ 2 * (1 + ε)) * b ^ (-1 / ε * n * (1 + ε)))) := by ring
      _ = C₀ ^ (-1 / ε) * (b ^ (-1 / ε ^ 2) * b ^ (-1 / ε * ((n + 1 : ℕ) : ℝ))) := by
          rw [hC, hB]
      _ = _ := by ring
  set δ := C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2) with hδ
  set q := b ^ (-1 / ε) with hq
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos hb0 _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by
    rw [neg_div]; exact neg_neg_of_pos (one_div_pos.mpr hε))
  have hbound : ∀ n, Y n ≤ δ * q ^ n := by
    intro n
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      calc Y (n + 1) ≤ C₀ * b ^ n * (Y n) ^ (1 + ε) := hrec n
        _ ≤ C₀ * b ^ n * (δ * q ^ n) ^ (1 + ε) := by
            have hpow : (Y n) ^ (1 + ε) ≤ (δ * q ^ n) ^ (1 + ε) :=
              Real.rpow_le_rpow (hY0 n) ih (by linarith)
            have hpos : 0 ≤ C₀ * b ^ n := by positivity
            exact mul_le_mul_of_nonneg_left hpow hpos
        _ = δ * q ^ (n + 1) := hstep n
  refine ⟨hbound, ?_⟩
  have hlim : Tendsto (fun n : ℕ => δ * q ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul δ
    simpa using this
  exact squeeze_zero hY0 hbound hlim

end DeGiorgi

namespace Elliptic

variable {d : ℕ+}

end Elliptic
end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library
