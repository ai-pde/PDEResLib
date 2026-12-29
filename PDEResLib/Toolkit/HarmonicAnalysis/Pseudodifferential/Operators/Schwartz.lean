import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.PhaseIntegral
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.SchwartzFamily
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Pseudodifferential operators on the Schwartz space

For a symbol `a(x, ξ)` with values in the continuous linear maps `F → G`, the pseudodifferential
operator with symbol `a` is

`Op(a) f(x) = ∫ e^{2πi x·ξ} a(x, ξ) f̂(ξ) dξ`,

where `f̂` is the Fourier transform with the convention of Mathlib. For symbols of any order `m` and
any type `(ρ, δ)` it maps the Schwartz space `𝓢(E, F)` continuously to `𝓢(E, G)`.

## Main definitions

* `quantize a f`: the function `Op(a) f`.
* `pseudodiffOp a`: the operator `Op(a)` as a continuous linear map `𝓢(E, F) → 𝓢(E, G)`. It is `0`
  if `a` is not a symbol.

## Main results

* `pseudodiffOp_apply`: the integral formula.
* `pseudodiffOp_add`, `pseudodiffOp_sub`, `pseudodiffOp_sum`, `pseudodiffOp_clm_comp_apply`:
  linearity in the symbol.

## Implementation notes

`leftQuantize` in `Cordes/Cordes.lean` is the same integral for scalar functions `a` on
`WithLp 2 (E × E)` with finitely many bounded derivatives.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {ι E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The image of a family with uniform Schwartz bounds under a continuous linear map is again such a
family. -/
theorem IsSchwartzFamily.clm_comp {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ι → D → F} (hg : IsSchwartzFamily g)
    (L : 𝓢(D, F) →L[ℂ] 𝓢(E, G)) : IsSchwartzFamily fun i ↦ ⇑(L (hg.toSchwartzMap i)) := by
  have h1 : IsSchwartzFamily fun f : Set.range hg.toSchwartzMap ↦ ⇑f.val := by
    refine ⟨fun f ↦ f.val.smooth _, fun k n ↦ ?_⟩
    obtain ⟨C, hC⟩ := hg.bound k n
    refine ⟨C, ?_⟩
    rintro ⟨_, i, rfl⟩ x
    exact hC i x
  have h2 := isVonNBounded_iff_isSchwartzFamily.1
    ((isVonNBounded_iff_isSchwartzFamily.2 h1).image L)
  refine ⟨fun i ↦ (L _).smooth _, fun k n ↦ (h2.bound k n).imp fun C hC i x ↦ ?_⟩
  exact hC ⟨_, _, ⟨i, rfl⟩, rfl⟩ x

/-- The functions `a(x, ξ) gᵢ(ξ)` decay rapidly in `ξ` if `a` is a symbol and the `gᵢ` satisfy
uniform Schwartz bounds. -/
theorem IsSymbol.hasRapidDecaySnd {ρ δ m : ℝ} {a : E × E → F →L[ℂ] G} (ha : IsSymbol ρ δ m a)
    {g : ι → E → F} (hg : IsSchwartzFamily g) :
    HasRapidDecaySnd 0 fun i z ↦ a z (g i z.2) := by
  intro N
  let B : (F →L[ℂ] G) →L[ℝ] F →L[ℝ] G := ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ
  refine ⟨fun i ↦ (B.contDiff.comp ha.contDiff).clm_apply ((hg.contDiff i).comp contDiff_snd),
    fun n ↦ ?_⟩
  let l := ⌈|δ|⌉₊ + ⌈|ρ|⌉₊
  let j : ℝ := -(N : ℝ) - m - l * n
  obtain ⟨A, hA1, hA⟩ := (isSymbol_iff_family.1 ha).exists_bound
    (fun z ↦ bracket_rpow_nonneg _ _) n
  obtain ⟨D, hD1, hD⟩ := (hg.hasSymbolBounds j).exists_bound
    (fun x ↦ bracket_rpow_nonneg _ _) n
  refine ⟨‖B‖ * (2 * n) ^ n * A * D * 2 ^ n, fun i z v ↦ ?_⟩
  have hz := bracket_pos z.2
  let s := 2 * bracket z.2 ^ l
  have hs : 0 ≤ s := by positivity
  have hs1 : 1 ≤ s := by nlinarith [one_le_pow₀ (n := l) (one_le_bracket z.2)]
  have hp (u : E × E) : (‖s‖₊ • normSeminorm ℝ (E × E)) u = s * ‖u‖ := by
    change ‖s‖ * ‖u‖ = _
    rw [Real.norm_of_nonneg hs]
  have hsym (u : E × E) : symbolSeminorm ρ δ z u ≤ s * ‖u‖ := by
    rw [symbolSeminorm_apply]
    have h1 : bracket z.2 ^ δ ≤ bracket z.2 ^ l := by
      rw [← Real.rpow_natCast]
      refine bracket_rpow_mono ((le_abs_self δ).trans ((Nat.le_ceil _).trans ?_))
      simp [l]
    have h2 : bracket z.2 ^ (-ρ) ≤ bracket z.2 ^ l := by
      rw [← Real.rpow_natCast]
      refine bracket_rpow_mono ((neg_le_abs ρ).trans ((Nat.le_ceil _).trans ?_))
      simp [l]
    calc _ ≤ bracket z.2 ^ l * ‖u‖ + bracket z.2 ^ l * ‖u‖ := by
          gcongr
          · exact norm_fst_le u
          · exact norm_snd_le u
      _ = s * ‖u‖ := by ring
  refine (norm_iteratedFDeriv_bilinear_apply_le B (f := a) (g := fun z ↦ g i z.2) (x := z)
    (p := ‖s‖₊ • normSeminorm ℝ (E × E)) (C := A * bracket z.2 ^ m) (D := D * bracket z.2 ^ j)
    ha.contDiff ((hg.contDiff i).comp contDiff_snd) (by positivity) (by positivity)
    (fun k hk v ↦ ?_) (fun k hk v ↦ ?_) v).trans_eq ?_
  · refine (hA k hk () z v).trans ?_
    gcongr with q
    rw [hp]
    exact hsym _
  · have h := (ContinuousLinearMap.snd ℝ E E).iteratedFDeriv_comp_right (f := g i) (i := k)
      (hg.contDiff i) z (by exact_mod_cast le_top)
    have h' : g i ∘ ContinuousLinearMap.snd ℝ E E = fun z ↦ g i z.2 := rfl
    rw [← h', h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (hD k hk i z.2 _).trans ?_
    gcongr with q
    rw [hp]
    exact (norm_snd_le (v q)).trans (le_mul_of_one_le_left (norm_nonneg _) hs1)
  · have h1 : bracket z.2 ^ (-(N : ℝ)) = bracket z.2 ^ m * bracket z.2 ^ j
        * (bracket z.2 ^ l) ^ n := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hz, ← Real.rpow_add hz]
      push_cast [j]
      ring_nf
    simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.rpow_zero, one_mul, coe_normSeminorm]
    rw [h1]
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The function `Op(a) f(x) = ∫ e^{2πi x·ξ} a(x, ξ) f̂(ξ) dξ`. -/
def quantize (a : E × E → F →L[ℂ] G) (f : 𝓢(E, F)) (x : E) : G :=
  ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) (𝓕 f ξ)

/-- The integrand of `Op(a) f` is integrable. -/
theorem IsSymbol.integrable_quantize {ρ δ m : ℝ} {a : E × E → F →L[ℂ] G} (ha : IsSymbol ρ δ m a)
    (f : 𝓢(E, F)) (x : E) : Integrable fun ξ ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) (𝓕 f ξ) :=
  have h := ha.hasRapidDecaySnd (𝓕 f : 𝓢(E, F)).isSchwartzFamily
  h.integrable_phase_smul () x

variable [CompleteSpace G]

/-- `Op(a)` maps bounded families of Schwartz functions to bounded families. -/
theorem IsSymbol.isSchwartzFamily_quantize {ρ δ m : ℝ} {a : E × E → F →L[ℂ] G}
    (ha : IsSymbol ρ δ m a) (f : ι → 𝓢(E, F)) (hf : IsSchwartzFamily fun i ↦ ⇑(f i)) :
    IsSchwartzFamily fun i ↦ quantize a (f i) := by
  have h := ha.hasRapidDecaySnd (hf.clm_comp (FourierTransform.fourierCLM ℂ 𝓢(E, F)))
  exact ⟨h.contDiff_phaseIntegral, h.exists_pow_mul_iteratedFDeriv_phaseIntegral_le⟩

open scoped Classical in
/-- **The pseudodifferential operator** `Op(a)` as a continuous linear map between Schwartz spaces.
It is `0` if `a` is not a symbol. -/
def pseudodiffOp (a : E × E → F →L[ℂ] G) : 𝓢(E, F) →L[ℂ] 𝓢(E, G) :=
  if h : ∃ ρ δ m : ℝ, IsSymbol ρ δ m a then
    schwartzCLMOfFamily (quantize a)
      (fun f g x ↦ by
        obtain ⟨ρ, δ, m, ha⟩ := h
        simp only [quantize, FourierTransform.fourier_add, add_apply, map_add, smul_add]
        exact integral_add (ha.integrable_quantize f x) (ha.integrable_quantize g x))
      (fun c f x ↦ by
        simp only [quantize, FourierTransform.fourier_smul, smul_apply, map_smul,
          smul_comm _ c]
        exact integral_smul c _)
      (fun s hs ↦ by
        obtain ⟨ρ, δ, m, ha⟩ := h
        exact ha.isSchwartzFamily_quantize (fun f : s ↦ f.val) hs)
  else 0

/-- The integral formula for `Op(a) f`. -/
theorem pseudodiffOp_apply {ρ δ m : ℝ} {a : E × E → F →L[ℂ] G} (ha : IsSymbol ρ δ m a)
    (f : 𝓢(E, F)) (x : E) :
    pseudodiffOp a f x = ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) (𝓕 f ξ) := by
  rw [pseudodiffOp, dite_eq_left_of_eq_true (eq_true ⟨ρ, δ, m, ha⟩)]
  rfl

/-! ### Linearity in the symbol -/

section Linear

variable {ρ δ m : ℝ} {a b : E × E → F →L[ℂ] G}

/-- `Op(a + b) = Op(a) + Op(b)`. -/
theorem pseudodiffOp_add (ha : IsSymbol ρ δ m a) (hb : IsSymbol ρ δ m b) :
    pseudodiffOp (fun z ↦ a z + b z) = pseudodiffOp a + pseudodiffOp b := by
  ext f x
  rw [pseudodiffOp_apply (ha.add hb), add_apply, add_apply, pseudodiffOp_apply ha,
    pseudodiffOp_apply hb, ← integral_add (ha.integrable_quantize f x) (hb.integrable_quantize f x)]
  simp only [add_apply, smul_add]

/-- `Op(a − b) = Op(a) − Op(b)`. -/
theorem pseudodiffOp_sub (ha : IsSymbol ρ δ m a) (hb : IsSymbol ρ δ m b) :
    pseudodiffOp (fun z ↦ a z - b z) = pseudodiffOp a - pseudodiffOp b := by
  ext f x
  rw [pseudodiffOp_apply (ha.sub hb), sub_apply, sub_apply, pseudodiffOp_apply ha,
    pseudodiffOp_apply hb, ← integral_sub (ha.integrable_quantize f x) (hb.integrable_quantize f x)]
  simp only [sub_apply, smul_sub]

/-- `Op(∑ aₖ) = ∑ Op(aₖ)`. -/
theorem pseudodiffOp_sum {κ : Type*} {s : Finset κ} {a : κ → E × E → F →L[ℂ] G}
    (ha : ∀ k ∈ s, IsSymbol ρ δ m (a k)) :
    pseudodiffOp (fun z ↦ ∑ k ∈ s, a k z) = ∑ k ∈ s, pseudodiffOp (a k) := by
  ext f x
  rw [pseudodiffOp_apply (IsSymbol.sum ha), sum_apply, sum_apply]
  rw [Finset.sum_congr rfl fun k hk ↦ pseudodiffOp_apply (ha k hk) f x,
    ← integral_finsetSum _ fun k hk ↦ (ha k hk).integrable_quantize f x]
  simp only [sum_apply, Finset.smul_sum]

/-- Constant linear maps on the left: `L ∘ Op(a) = Op(L ∘ a)`. -/
theorem pseudodiffOp_clm_comp_apply [CompleteSpace H] (L : G →L[ℂ] H) (ha : IsSymbol ρ δ m a)
    (f : 𝓢(E, F)) (x : E) : pseudodiffOp (fun z ↦ L ∘L a z) f x = L (pseudodiffOp a f x) := by
  let A : (F →L[ℂ] G) →L[ℝ] F →L[ℂ] H := (ContinuousLinearMap.compL ℂ F G H L).restrictScalars ℝ
  have hL : IsSymbol ρ δ m fun z ↦ L ∘L a z := ha.clm_comp A
  rw [pseudodiffOp_apply hL, pseudodiffOp_apply ha, ← L.integral_comp_comm
    (ha.integrable_quantize f x)]
  simp

end Linear

end PDEResLib
