import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Space
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.LpOperator
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.Symbols

/-!
# Bessel potential spaces `H^{s,p}` for `1 < p < ∞`: multipliers, inclusions, derivatives

Mathlib's `TemperedDistribution.MemSobolev s p u` says that the Bessel potential `J^s u` (symbol
`(1 + ‖ξ‖²)^{s/2}`) is an `Lᵖ` function; `PDEResLib.BesselPotentialSpace E F s p` bundles it as a
Banach space with `‖u‖ = ‖J^s u‖_{Lᵖ}` (`Sobolev/Bessel/Space.lean`). Mathlib proves the basic
mapping properties only for `p = 2`, by Plancherel (`MemSobolev.mono`, `MemSobolev.lineDerivOp`).
With the Mikhlin multiplier theorem (`Mikhlin.exists_distLpNorm_fourierMultiplierCLM_le`) they hold
for every `1 < p < ∞` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n ≥ 1`, for `ℂ`-valued distributions.

## Main results

* `exists_distLpNorm_besselPotential_fourierMultiplierCLM_le`,
  `MemSobolev.fourierMultiplierCLM_of_isSymbolZero`: a Mikhlin symbol `m` of temperate growth maps
  `H^{s,p}` to itself, `‖J^s m(D) u‖_p ≤ C ‖J^s u‖_p` (`m(D)` commutes with `J^s`,
  `besselPotential_fourierMultiplierCLM`);
* `exists_distLpNorm_besselPotential_le`, `MemSobolev.mono_of_one_lt`: `H^{s,p} ⊂ H^{s',p}` for
  `s' ≤ s` (the symbol `(1 + ‖ξ‖²)^{(s'−s)/2}`);
* `exists_distLpNorm_besselPotential_lineDerivOp_le`, `MemSobolev.lineDerivOp_of_one_lt`:
  `∂_v : H^{s,p} → H^{s−1,p}` (the symbol `⟪ξ, v⟫ (1 + ‖ξ‖²)^{−1/2}`).

## Bundled operators

* `BesselPotentialSpace.restrictCLM`: a linear map `T` of `𝓢'` with `‖J^t T u‖_p ≤ C ‖J^s u‖_p`
  restricts to a bounded operator `H^{s,p} →L[ℂ] H^{t,p}` (any `E`, any `1 ≤ p ≤ ∞`).
* `BesselPotentialSpace.fourierMultiplierCLMOfOneLt` (`H^{s,p} → H^{s,p}`),
  `BesselPotentialSpace.inclusionOfOneLt` (`H^{s,p} → H^{s',p}`, `s' ≤ s`) and
  `BesselPotentialSpace.lineDerivCLMOfOneLt` (`H^{s,p} → H^{s−1,p}`) for `1 < p < ∞`; the `p = 2`
  versions on a general `E` and a Hilbert `F`, with explicit constants, are
  `BesselPotentialSpace.mult`, `inclusion` and `lineDerivCLM` (`Bessel/Multipliers/Basic.lean`,
  `Bessel/Inclusion.lean`).

The symbol estimates are in `Toolkit/HarmonicAnalysis/Multipliers/Mikhlin/Symbols.lean`.
-/

open MeasureTheory TemperedDistribution SymbolClassZero
open scoped ENNReal LineDeriv Real SchwartzMap

noncomputable section

namespace PDEResLib

/-! ### General facts -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier multipliers commute with the Bessel potential. -/
theorem besselPotential_fourierMultiplierCLM {m : E → ℂ} (hm : m.HasTemperateGrowth) (s : ℝ)
    (u : 𝓢'(E, F)) :
    besselPotential E F s (fourierMultiplierCLM F m u) =
      fourierMultiplierCLM F m (besselPotential E F s u) := by
  rw [besselPotential, fourierMultiplierCLM_fourierMultiplierCLM_apply hm (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hm, mul_comm]

variable {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `u ∈ H^{s,p}` iff `J^s u` has finite `Lᵖ` size. -/
theorem memSobolev_iff_distLpNorm_ne_top {u : 𝓢'(E, ℂ)} :
    MemSobolev s p u ↔ Besov.distLpNorm p (besselPotential E ℂ s u) ≠ ⊤ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hg, Besov.distLpNorm_coe]
    exact eNorm_ne_top
  · obtain ⟨g, hg, -⟩ := Besov.exists_eq_of_distLpNorm_ne_top h
    exact ⟨g, hg.symm⟩

/-- A map of tempered distributions with `‖J^t T u‖_p ≤ C ‖J^s u‖_p`, `C < ∞`, maps `H^{s,p}` to
`H^{t,p}`. -/
theorem _root_.TemperedDistribution.MemSobolev.of_distLpNorm_le {T : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ u, Besov.distLpNorm p (besselPotential E ℂ t (T u)) ≤
      C * Besov.distLpNorm p (besselPotential E ℂ s u))
    {u : 𝓢'(E, ℂ)} (hu : MemSobolev s p u) : MemSobolev t p (T u) :=
  memSobolev_iff_distLpNorm_ne_top.2 <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hC (memSobolev_iff_distLpNorm_ne_top.1 hu)) (hT u)

namespace BesselPotentialSpace

/-- The norm of `H^{s,p}` is the `Lᵖ` size of `J^s u`. -/
theorem enorm_eq_distLpNorm (u : BesselPotentialSpace E ℂ s p) :
    ‖u‖ₑ = Besov.distLpNorm p (besselPotential E ℂ s u.toDistribution) := by
  rw [besselPotential_toDistribution, Besov.distLpNorm_coe, enorm_def]

/-- The norm bound behind `restrictCLM`. -/
theorem norm_ofMemSobolev_le {T : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ u, Besov.distLpNorm p (besselPotential E ℂ t (T u)) ≤
      C * Besov.distLpNorm p (besselPotential E ℂ s u)) (u : BesselPotentialSpace E ℂ s p) :
    ‖(ofMemSobolev (MemSobolev.of_distLpNorm_le hC hT u.memSobolev) :
      BesselPotentialSpace E ℂ t p)‖ ≤ C.toReal * ‖u‖ := by
  have h : ‖(ofMemSobolev (MemSobolev.of_distLpNorm_le hC hT u.memSobolev) :
      BesselPotentialSpace E ℂ t p)‖ₑ ≤ C * ‖u‖ₑ := by
    rw [enorm_eq_distLpNorm, enorm_eq_distLpNorm, toDistribution_ofMemSobolev]
    exact hT _
  rw [← toReal_eNorm, ← toReal_eNorm u, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC eNorm_ne_top) h

variable (s t p) in
/-- A linear map `T` of tempered distributions with `‖J^t T u‖_p ≤ C ‖J^s u‖_p`, `C < ∞`,
restricts to a bounded operator `H^{s,p} →L[ℂ] H^{t,p}` (`norm_restrictCLM_apply_le`). -/
def restrictCLM (T : 𝓢'(E, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ u, Besov.distLpNorm p (besselPotential E ℂ t (T u)) ≤
      C * Besov.distLpNorm p (besselPotential E ℂ s u)) :
    BesselPotentialSpace E ℂ s p →L[ℂ] BesselPotentialSpace E ℂ t p :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofMemSobolev (MemSobolev.of_distLpNorm_le hC hT u.memSobolev)
      map_add' := fun u v ↦ ext <| by simp
      map_smul' := fun c u ↦ ext <| by simp }
    C.toReal (norm_ofMemSobolev_le hC hT)

/-- The restriction of `T` to a Bessel potential space acts as `T` on the underlying distribution.
-/
@[simp]
theorem toDistribution_restrictCLM (T : 𝓢'(E, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ u, Besov.distLpNorm p (besselPotential E ℂ t (T u)) ≤
      C * Besov.distLpNorm p (besselPotential E ℂ s u)) (u : BesselPotentialSpace E ℂ s p) :
    (restrictCLM s t p T hC hT u).toDistribution = T u.toDistribution :=
  rfl

/-- The restriction of `T` to a Bessel potential space is bounded by the constant in its hypothesis.
-/
theorem norm_restrictCLM_apply_le (T : 𝓢'(E, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ u, Besov.distLpNorm p (besselPotential E ℂ t (T u)) ≤
      C * Besov.distLpNorm p (besselPotential E ℂ s u)) (u : BesselPotentialSpace E ℂ s p) :
    ‖restrictCLM s t p T hC hT u‖ ≤ C.toReal * ‖u‖ :=
  norm_ofMemSobolev_le hC hT u

end BesselPotentialSpace

end General

/-! ### Mikhlin multipliers, inclusions and derivatives on `H^{s,p}(ℝⁿ)`, `1 < p < ∞` -/

section Euclidean

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Mikhlin multipliers on `H^{s,p}`**, `1 < p < ∞`: `‖J^s m(D) u‖_p ≤ C ‖J^s u‖_p`, with `C`
depending only on `n`, `p` and the symbol constants `A`. -/
theorem exists_distLpNorm_besselPotential_fourierMultiplierCLM_le (hn : 0 < n) (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) (A : ℕ → ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, m.HasTemperateGrowth →
      IsSymbolZero (n + 2) A m → ∀ (s : ℝ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)),
        Besov.distLpNorm p (besselPotential _ ℂ s (fourierMultiplierCLM ℂ m u)) ≤
          C * Besov.distLpNorm p (besselPotential _ ℂ s u) := by
  obtain ⟨C, hC, h⟩ := Mikhlin.exists_distLpNorm_fourierMultiplierCLM_le hn hp1 hp2 A
  exact ⟨C, hC, fun m hm hsym s u ↦ by
    rw [besselPotential_fourierMultiplierCLM hm]; exact h m hm hsym _⟩

/-- Mikhlin multipliers map `H^{s,p}` to `H^{s,p}`, `1 < p < ∞`. -/
theorem _root_.TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_isSymbolZero (hn : 0 < n)
    (hp1 : 1 < p) (hp2 : p ≠ ⊤) {A : ℕ → ℝ} {m : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : m.HasTemperateGrowth) (hsym : IsSymbolZero (n + 2) A m) {s : ℝ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : MemSobolev s p u) :
    MemSobolev s p (fourierMultiplierCLM ℂ m u) := by
  obtain ⟨C, hC, h⟩ := exists_distLpNorm_besselPotential_fourierMultiplierCLM_le hn hp1 hp2 A
  exact MemSobolev.of_distLpNorm_le hC (h m hm hsym s) hu

/-- `‖J^{s'} u‖_p ≤ C ‖J^s u‖_p` for `s' ≤ s`, `1 < p < ∞`. -/
theorem exists_distLpNorm_besselPotential_le (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    {s s' : ℝ} (hs : s' ≤ s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ),
      Besov.distLpNorm p (besselPotential _ ℂ s' u) ≤
        C * Besov.distLpNorm p (besselPotential _ ℂ s u) := by
  obtain ⟨A, hA⟩ := Mikhlin.isSymbolZero_bessel_neg (V := EuclideanSpace ℝ (Fin n))
    (t := s - s') (by linarith) (n + 2)
  obtain ⟨C, hC, h⟩ := Mikhlin.exists_distLpNorm_fourierMultiplierCLM_le hn hp1 hp2 A
  refine ⟨C, hC, fun u ↦ ?_⟩
  have heq : besselPotential _ ℂ s' u = besselPotential _ ℂ (s' - s) (besselPotential _ ℂ s u) := by
    rw [besselPotential_besselPotential_apply, show s + (s' - s) = s' by ring]
  have hsym : IsSymbolZero (n + 2) A
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖x‖ ^ 2) ^ ((s' - s) / 2) : ℝ) : ℂ)) :=
    hA.congr fun x ↦ by congr 3; ring
  rw [heq]
  exact h _ (by fun_prop) hsym _

/-- **`H^{s,p} ⊂ H^{s',p}`** for `s' ≤ s`, `1 < p < ∞` (Mathlib's `MemSobolev.mono` is `p = 2`). -/
theorem _root_.TemperedDistribution.MemSobolev.mono_of_one_lt (hn : 0 < n) (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) {s s' : ℝ} (hs : s' ≤ s) {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : MemSobolev s p u) : MemSobolev s' p u := by
  obtain ⟨C, hC, h⟩ := exists_distLpNorm_besselPotential_le hn hp1 hp2 hs
  exact MemSobolev.of_distLpNorm_le (T := id) hC h hu

/-- `‖J^{s−1} ∂_v u‖_p ≤ C ‖J^s u‖_p`, `1 < p < ∞`. -/
theorem exists_distLpNorm_besselPotential_lineDerivOp_le (hn : 0 < n) (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (s : ℝ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)),
      Besov.distLpNorm p (besselPotential _ ℂ (s - 1) (∂_{v} u)) ≤
        C * Besov.distLpNorm p (besselPotential _ ℂ s u) := by
  obtain ⟨A, hA⟩ := Mikhlin.isSymbolZero_inner_mul_bessel v (n + 2)
  obtain ⟨C, hC, h⟩ := exists_distLpNorm_besselPotential_fourierMultiplierCLM_le hn hp1 hp2 A
  refine ⟨‖2 * π * Complex.I‖ₑ * C, ENNReal.mul_ne_top eNorm_ne_top hC, fun s u ↦ ?_⟩
  have heq : besselPotential _ ℂ (s - 1) (∂_{v} u) =
      (2 * π * Complex.I) • besselPotential _ ℂ s
        (fourierMultiplierCLM ℂ (fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.ofReal (inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ))) u) := by
    have h1 : besselPotential _ ℂ (s - 1) (∂_{v} u) =
        besselPotential _ ℂ s (besselPotential _ ℂ (-1) (∂_{v} u)) := by
      rw [besselPotential_besselPotential_apply, show -1 + s = s - 1 by ring]
    rw [h1, besselPotential_neg_one_lineDerivOp_eq u, map_smul]
  rw [heq, Besov.distLpNorm_smul]
  exact (mul_le_mul_right (h _ (Mikhlin.hasTemperateGrowth_inner_mul_bessel v) hA s u) _).trans_eq
    (mul_assoc _ _ _).symm

/-- **`∂_v : H^{s,p} → H^{s−1,p}`**, `1 < p < ∞` (Mathlib's `MemSobolev.lineDerivOp` is
`p = 2`). -/
theorem _root_.TemperedDistribution.MemSobolev.lineDerivOp_of_one_lt (hn : 0 < n) (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) {s : ℝ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : MemSobolev s p u)
    (v : EuclideanSpace ℝ (Fin n)) : MemSobolev (s - 1) p (∂_{v} u) := by
  obtain ⟨C, hC, h⟩ := exists_distLpNorm_besselPotential_lineDerivOp_le hn hp1 hp2 v
  exact MemSobolev.of_distLpNorm_le (T := fun u ↦ ∂_{v} u) hC (h s) hu

/-! ### The bundled operators -/

namespace BesselPotentialSpace

variable {s s' : ℝ}

/-- A **Mikhlin multiplier** `m(D)` as a bounded operator on `H^{s,p}(ℝⁿ)`, `1 < p < ∞`. -/
def fourierMultiplierCLMOfOneLt (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) {A : ℕ → ℝ}
    {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : m.HasTemperateGrowth)
    (hsym : IsSymbolZero (n + 2) A m) :
    BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ s p →L[ℂ]
      BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ s p :=
  restrictCLM s s p (fourierMultiplierCLM ℂ m).toLinearMap
    (exists_distLpNorm_besselPotential_fourierMultiplierCLM_le hn hp1 hp2 A).choose_spec.1
    ((exists_distLpNorm_besselPotential_fourierMultiplierCLM_le hn hp1 hp2 A).choose_spec.2
      m hm hsym s)

/-- The Fourier multiplier on `H^{s,p}` acts as the Fourier multiplier on the underlying
distribution. -/
@[simp]
theorem toDistribution_fourierMultiplierCLMOfOneLt (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    {A : ℕ → ℝ} {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : m.HasTemperateGrowth)
    (hsym : IsSymbolZero (n + 2) A m) (u : BesselPotentialSpace _ ℂ s p) :
    (fourierMultiplierCLMOfOneLt hn hp1 hp2 hm hsym u).toDistribution =
      fourierMultiplierCLM ℂ m u.toDistribution :=
  rfl

/-- The **inclusion** `H^{s,p}(ℝⁿ) →L[ℂ] H^{s',p}(ℝⁿ)` for `s' ≤ s`, `1 < p < ∞`, the identity on
the underlying tempered distributions (for `p = 2`: `BesselPotentialSpace.inclusion`). -/
def inclusionOfOneLt (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (h : s' ≤ s) :
    BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ s p →L[ℂ]
      BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ s' p :=
  restrictCLM s s' p LinearMap.id (exists_distLpNorm_besselPotential_le hn hp1 hp2 h).choose_spec.1
    (exists_distLpNorm_besselPotential_le hn hp1 hp2 h).choose_spec.2

/-- The inclusion of `H^{s,p}` into `H^{s',p}` does not change the underlying distribution. -/
@[simp]
theorem toDistribution_inclusionOfOneLt (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (h : s' ≤ s)
    (u : BesselPotentialSpace _ ℂ s p) :
    (inclusionOfOneLt hn hp1 hp2 h u).toDistribution = u.toDistribution :=
  toDistribution_restrictCLM _ _ _ u

/-- The inclusion of `H^{s,p}` into `H^{s',p}` is injective. -/
theorem inclusionOfOneLt_injective (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (h : s' ≤ s) :
    Function.Injective (inclusionOfOneLt (n := n) hn hp1 hp2 h) :=
  fun u v huv ↦ ext <| by
    rw [← toDistribution_inclusionOfOneLt hn hp1 hp2 h u,
      ← toDistribution_inclusionOfOneLt hn hp1 hp2 h v, huv]

/-- The **line derivative** `∂_v : H^{s,p}(ℝⁿ) →L[ℂ] H^{s−1,p}(ℝⁿ)`, `1 < p < ∞` (for `p = 2`:
`BesselPotentialSpace.lineDerivCLM`). -/
def lineDerivCLMOfOneLt (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) (v : EuclideanSpace ℝ (Fin n)) :
    BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ s p →L[ℂ]
      BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ (s - 1) p :=
  restrictCLM s (s - 1) p (LineDeriv.lineDerivOpCLM ℂ _ v).toLinearMap
    (exists_distLpNorm_besselPotential_lineDerivOp_le hn hp1 hp2 v).choose_spec.1
    ((exists_distLpNorm_besselPotential_lineDerivOp_le hn hp1 hp2 v).choose_spec.2 s)

/-- The directional derivative on `H^{s,p}` is the distributional directional derivative. -/
@[simp]
theorem toDistribution_lineDerivCLMOfOneLt (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    (v : EuclideanSpace ℝ (Fin n)) (u : BesselPotentialSpace _ ℂ s p) :
    (lineDerivCLMOfOneLt hn hp1 hp2 v u).toDistribution = ∂_{v} u.toDistribution :=
  rfl

end BesselPotentialSpace

end Euclidean

end PDEResLib
