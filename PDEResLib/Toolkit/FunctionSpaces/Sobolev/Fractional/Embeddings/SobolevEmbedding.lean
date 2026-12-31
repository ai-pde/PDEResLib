import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# The embedding `W^{s,p}(E; F) ⊂ L^q(E; F)`, `p ≤ q ≤ p*_s`

Let `E` be a finite-dimensional real inner-product space, `n = dim E`, `μ` an additive Haar
measure on `E`, `F` a real Banach space, `1 ≤ p < ∞`, `0 < s < 1` with `sp < n`, and
`p*_s = np/(n - sp)` (`fracSobolevConjugate`). The fractional Sobolev space `W^{s,p}(E; F)`
(`WspSpace μ ⊤ p s F`, `Sobolev/Fractional/Space.lean`) embeds continuously into `L^q(E; F)`
for every `p ≤ q ≤ p*_s` (Di Nezza–Palatucci–Valdinoci, *Hitchhiker's guide to the fractional
Sobolev spaces*, Cor 6.6). This is the bundled form of
`PDEResLib.eLpNorm_le_eLpNorm_add_fracSobolevConst_mul_fracDiffENorm`
(`Sobolev/Fractional/Embeddings/SobolevInequality.lean`).

## Main results

* `PDEResLib.WspSpace.eLpNorm_le_enorm`: `‖u‖_{L^q} ≤ (1 + C) ‖u‖_{W^{s,p}}`,
  `C = fracSobolevConst μ s p`.
* `PDEResLib.WspSpace.memLp_of_le`: `u ∈ L^q(E; F)`.
* `PDEResLib.WspSpace.toLpOfLE`: the embedding as a continuous linear map
  `W^{s,p}(E; F) →L[ℝ] L^q(E; F)`, with `WspSpace.coeFn_toLpOfLE` and
  `WspSpace.norm_toLpOfLE_le` (`‖toLpOfLE‖ ≤ 1 + C`).

## Implementation notes

The inner product on `E` is only needed for the norm of `WspSpace` (as for `WkpSpace`); for
`0 < s < 1` that norm is `(‖u‖ᵖ_{Lᵖ} + [u]ᵖ_{W^{s,p}})^{1/p}`. The underlying inequality holds on
any finite-dimensional normed space (`eLpNorm_le_eLpNorm_add_fracSobolevConst_mul_fracDiffENorm`).
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

namespace WspSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {s : ℝ} {p : ℝ≥0}
  [Fact (1 ≤ (p : ℝ≥0∞))] {q : ℝ≥0∞}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Equality almost everywhere on the open set `⊤` is equality almost everywhere. -/
private theorem ae_eq_of_restrict_top {β : Type*} {f g : E → β}
    (h : f =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] g) : f =ᵐ[μ] g := by
  rwa [restrict_top_eq] at h

omit [μ.IsAddHaarMeasure] [Fact (1 ≤ (p : ℝ≥0∞))] in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An element of `W^{s,p}(E; F)` lies in `Lᵖ(E; F)` (for the measure `μ` on the whole space). -/
private theorem memLp [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u : WspSpace μ ⊤ p s F) : MemLp u p μ := by
  have h : ∀ f : E → F, MemLp f p (μ.restrict ((⊤ : Opens E) : Set E)) → MemLp f p μ := by
    intro f hf; rwa [restrict_top_eq] at hf
  exact h _ (Lp.memLp u.toLp)

/-- **Embedding `W^{s,p}(E; F) ⊂ L^q(E; F)`, `p ≤ q ≤ p*_s`** (Di Nezza–Palatucci–Valdinoci,
Cor 6.6): `‖u‖_{L^q} ≤ (1 + C) ‖u‖_{W^{s,p}}` for `0 < s < 1` and `sp < n`, with
`C = fracSobolevConst μ s p`. -/
theorem eLpNorm_le_enorm (hs0 : 0 < s) (hs1 : s < 1) (hsp : s * p < Module.finrank ℝ E)
    (hpq : (p : ℝ≥0∞) ≤ q) (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p)
    (u : WspSpace μ ⊤ p s F) :
    eLpNorm u q μ ≤ (1 + fracSobolevConst μ s p) * ‖u‖ₑ := by
  have hp : 1 ≤ p := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hL : eLpNorm u p μ ≤ ‖u‖ₑ := by
    have h : ∀ f : E → F, eLpNorm f p (μ.restrict ((⊤ : Opens E) : Set E)) = eLpNorm f p μ := by
      intro f; rw [restrict_top_eq]
    rw [coeFn_def, ← h, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_toLp_le u)
  have hS : fracDiffENorm μ univ p s u ≤ ‖u‖ₑ := by
    have hfr : Int.fract s ≠ 0 := by rw [Int.fract_eq_self.2 ⟨hs0.le, hs1⟩]; exact hs0.ne'
    have h := homogeneousWspENorm_le_enorm hfr u
    rw [homogeneousWspENorm_of_mem_Ioo ⟨hs0, hs1⟩] at h
    have h' : ∀ f : E → F, fracDiffENorm μ ((⊤ : Opens E) : Set E) p s f =
        fracDiffENorm μ univ p s f := fun f ↦ by rw [Opens.coe_top]
    rwa [h'] at h
  calc eLpNorm u q μ ≤ eLpNorm u p μ + fracSobolevConst μ s p * fracDiffENorm μ univ p s u :=
        eLpNorm_le_eLpNorm_add_fracSobolevConst_mul_fracDiffENorm hp hs0 hsp hpq hq (memLp u)
    _ ≤ ‖u‖ₑ + fracSobolevConst μ s p * ‖u‖ₑ := by gcongr
    _ = (1 + fracSobolevConst μ s p) * ‖u‖ₑ := by ring

/-- Elements of `W^{s,p}(E; F)` lie in `L^q(E; F)` for `p ≤ q ≤ p*_s` (`0 < s < 1`, `sp < n`). -/
theorem memLp_of_le (hs0 : 0 < s) (hs1 : s < 1) (hsp : s * p < Module.finrank ℝ E)
    (hpq : (p : ℝ≥0∞) ≤ q) (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p)
    (u : WspSpace μ ⊤ p s F) : MemLp u q μ :=
  ((memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hpq)).ne').2
    ((eLpNorm_le_enorm hs0 hs1 hsp hpq hq u).trans_lt
      (ENNReal.mul_lt_top (by simp) eNorm_lt_top)))

variable [Fact (1 ≤ q)]

/-- The **embedding `W^{s,p}(E; F) →L[ℝ] L^q(E; F)`**, `p ≤ q ≤ p*_s`, `0 < s < 1`, `sp < n`, of
norm at most `1 + fracSobolevConst μ s p` (`norm_toLpOfLE_le`). -/
def toLpOfLE (hs0 : 0 < s) (hs1 : s < 1) (hsp : s * p < Module.finrank ℝ E)
    (hpq : (p : ℝ≥0∞) ≤ q) (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p) :
    WspSpace μ ⊤ p s F →L[ℝ] Lp F q μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_of_le hs0 hs1 hsp hpq hq u).toLp u
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        simpa only [coeFn_def, toLp_add] using ae_eq_of_restrict_top (Lp.coeFn_add u.toLp v.toLp)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        simpa only [coeFn_def, toLp_smul] using ae_eq_of_restrict_top (Lp.coeFn_smul c u.toLp) }
    (1 + fracSobolevConst μ s p) fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      refine (eLpNorm_le_enorm hs0 hs1 hsp hpq hq u).trans_eq ?_
      congr 1
      rw [ENNReal.ofReal_add zero_le_one NNReal.zero_le_coe, ENNReal.ofReal_one,
        ENNReal.ofReal_coe_nnreal]

/-- `toLpOfLE u` is `u`, a.e. -/
theorem coeFn_toLpOfLE (hs0 : 0 < s) (hs1 : s < 1) (hsp : s * p < Module.finrank ℝ E)
    (hpq : (p : ℝ≥0∞) ≤ q) (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p)
    (u : WspSpace μ ⊤ p s F) : toLpOfLE hs0 hs1 hsp hpq hq u =ᵐ[μ] u :=
  MemLp.coeFn_toLp (memLp_of_le hs0 hs1 hsp hpq hq u)

/-- `‖toLpOfLE‖ ≤ 1 + fracSobolevConst μ s p`. -/
theorem norm_toLpOfLE_le (hs0 : 0 < s) (hs1 : s < 1) (hsp : s * p < Module.finrank ℝ E)
    (hpq : (p : ℝ≥0∞) ≤ q) (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p) :
    ‖(toLpOfLE hs0 hs1 hsp hpq hq : WspSpace μ ⊤ p s F →L[ℝ] Lp F q μ)‖ ≤
      1 + fracSobolevConst μ s p :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end WspSpace

end PDEResLib
