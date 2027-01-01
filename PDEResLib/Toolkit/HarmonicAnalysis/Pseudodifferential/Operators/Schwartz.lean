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
  let l : ℝ := |ρ| + |δ|
  have hl : 0 ≤ l := add_nonneg (abs_nonneg ρ) (abs_nonneg δ)
  have ha' : IsSymbol (-l) l m a := ha.of_type_le
    (by linarith [neg_abs_le ρ, abs_nonneg δ]) (by linarith [le_abs_self δ, abs_nonneg ρ])
  have hnorm (z v : E × E) : symbolSeminorm (-l) l z v
      = bracket z.2 ^ l * (‖v.1‖ + ‖v.2‖) := by
    rw [symbolSeminorm_apply, neg_neg, mul_add]
  -- The products are symbols of every order.
  have hprod (r : ℝ) : HasSymbolBounds (fun z : E × E ↦ bracket z.2 ^ m * bracket z.2 ^ r)
      (symbolSeminorm (-l) l) fun i z ↦ a z (g i z.2) := by
    refine ((isSymbol_iff_family.1 ha').reindex fun _ ↦ ()).bilinear B
      ((hg.hasSymbolBounds r).comp_clm (fun ξ ↦ bracket_rpow_nonneg _ _)
        (fun _ ↦ ContinuousLinearMap.snd ℝ E E) (A := 1) (fun _ z ↦ by simp) zero_le_one
        fun _ z v ↦ ?_) (fun z ↦ bracket_rpow_nonneg _ _) fun z ↦ bracket_rpow_nonneg _ _
    rw [hnorm, one_mul]
    exact (le_add_of_nonneg_left (norm_nonneg v.1)).trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (one_le_bracket _) hl))
  refine ⟨(hprod 0).contDiff, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := (hprod (-(N : ℝ) - m - l * n)).bound n
  refine ⟨|C| * 2 ^ n, fun i z v ↦ (hC i z v).trans ?_⟩
  have hz := bracket_pos z.2
  have h1 : ∏ i, symbolSeminorm (-l) l z (v i) ≤ ∏ i, bracket z.2 ^ l * (2 * ‖v i‖) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
    rw [hnorm]
    gcongr
    linarith [norm_fst_le (v i), norm_snd_le (v i)]
  have h2 : bracket z.2 ^ m * bracket z.2 ^ (-(N : ℝ) - m - l * n) * (bracket z.2 ^ l) ^ n
      = bracket z.2 ^ (-(N : ℝ)) := by
    rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_add hz, ← Real.rpow_add hz]
    ring_nf
  calc _ ≤ |C| * (bracket z.2 ^ m * bracket z.2 ^ (-(N : ℝ) - m - l * n))
        * ∏ i, bracket z.2 ^ l * (2 * ‖v i‖) := by
        gcongr
        exact le_abs_self C
    _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.rpow_zero, one_mul, coe_normSeminorm, ← h2]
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
