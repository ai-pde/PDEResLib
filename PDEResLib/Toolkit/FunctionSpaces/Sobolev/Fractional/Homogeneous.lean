import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm

/-!
# `MemWsp` and the homogeneous seminorm of real order

Basic properties of the predicate `PDEResLib.MemWsp μ Ω p s f` (`f ∈ W^{s,p}(Ω; F)`) and of the
homogeneous seminorm `PDEResLib.homogeneousWspENorm μ Ω p s f`
(`Sobolev/Fractional/Defs.lean`), `s = k + σ`, `k = ⌊s⌋₊`, `σ = Int.fract s`.

## Main results

* `MemWsp`: `MemWsp.memWkp`, `MemWsp.memLp`, `MemWsp.fracDiffENorm_lt_top`; integer order
  (`memWsp_natCast`, `memWsp_iff_of_fract_eq_zero`: `MemWsp = MemWkp`); a.e. congruence and the
  linear structure (`memWsp_zero`, `MemWsp.neg`, `MemWsp.const_smul`, `MemWsp.add`, `MemWsp.sub`;
  every `p`).
* `homogeneousWspENorm`: integer order (`homogeneousWspENorm_natCast`,
  `homogeneousWspENorm_of_fract_eq_zero`: Core's `homogeneousWkpENorm`;
  `homogeneousWspENorm_zero_order`: `‖f‖_{Lᵖ(Ω)}`), order `0 < s < 1`
  (`homogeneousWspENorm_of_mem_Ioo`: the Gagliardo seminorm `[f]_{W^{s,p}(Ω)}`), the formula through
  any family of weak differentials (`HasWeakFTaylorSeriesUpTo.homogeneousWspENorm_eq`), and the
  seminorm properties without hypotheses on `f` (`homogeneousWspENorm_zero`,
  `homogeneousWspENorm_const_smul`, `homogeneousWspENorm_neg`, `homogeneousWspENorm_congr_ae`,
  `homogeneousWspENorm_mono_set`, the triangle inequality `homogeneousWspENorm_add_le` for `s ≥ 1`
  and `homogeneousWspENorm_add_le_of_aestronglyMeasurable` for all `s`).
* `memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top`: `W^{s,p}(Ω) = W^{k,p}(Ω) ∩ Ẇ^{s,p}(Ω)`
  (the operator and Frobenius norms of `D^k f` being equivalent).
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### The predicate `MemWsp` -/

section MemWsp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {f g : E → F}

/-- `W^{s,p}(Ω) ⊆ W^{⌊s⌋₊,p}(Ω)`. -/
theorem MemWsp.memWkp (h : MemWsp μ Ω p s f) : MemWkp μ Ω p ⌊s⌋₊ f :=
  h.1

/-- For noninteger `s = k + σ`, `f ∈ W^{s,p}(Ω)` has `[D^k f]_{W^{σ,p}(Ω)} < ∞`. -/
theorem MemWsp.fracDiffENorm_lt_top (h : MemWsp μ Ω p s f) (hs : Int.fract s ≠ 0) :
    fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω ⌊s⌋₊ f) < ⊤ :=
  h.2 hs

/-- `W^{s,p}(Ω) ⊆ Lᵖ(Ω)`. -/
theorem MemWsp.memLp (h : MemWsp μ Ω p s f) : MemLp f p (μ.restrict Ω) :=
  h.1.memLp

/-- For integer `s`, `W^{s,p}(Ω) = W^{⌊s⌋₊,p}(Ω)`. -/
theorem memWsp_iff_of_fract_eq_zero (hs : Int.fract s = 0) :
    MemWsp μ Ω p s f ↔ MemWkp μ Ω p ⌊s⌋₊ f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ absurd hs h'⟩⟩

/-- **Integer order**: `W^{k,p}(Ω)` in the sense of `MemWsp` is `MemWkp`. -/
@[simp]
theorem memWsp_natCast {k : ℕ} : MemWsp μ Ω p k f ↔ MemWkp μ Ω p k f := by
  rw [memWsp_iff_of_fract_eq_zero (Int.fract_natCast k), Nat.floor_natCast]

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- `MemWsp` only depends on the a.e. class of `f` on `Ω`. -/
theorem MemWsp.congr_ae (h : MemWsp μ Ω p s f) (hfg : f =ᵐ[μ.restrict Ω] g) :
    MemWsp μ Ω p s g :=
  ⟨h.1.congr_ae hfg, fun hs ↦ by
    rw [← fracDiffENorm_congr_ae (weakIteratedFDeriv_congr_ae hfg)]
    exact h.2 hs⟩

/-- `MemWsp` only depends on the a.e. class of `f` on `Ω`. -/
theorem memWsp_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) : MemWsp μ Ω p s f ↔ MemWsp μ Ω p s g :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- `0 ∈ W^{s,p}(Ω)`. -/
theorem memWsp_zero : MemWsp μ Ω p s (0 : E → F) :=
  ⟨memWkp_zero, fun _ ↦ by
    rw [fracDiffENorm_congr_ae (HasWeakFTaylorSeriesUpTo.zero.weakIteratedFDeriv_ae_eq le_rfl)]
    simp⟩

/-- `W^{s,p}(Ω)` is closed under negation. -/
theorem MemWsp.neg (h : MemWsp μ Ω p s f) : MemWsp μ Ω p s (-f) :=
  ⟨h.1.neg, fun hs ↦ by
    rw [fracDiffENorm_congr_ae (h.1.weakIteratedFDeriv_neg le_rfl), fracDiffENorm_neg]
    exact h.2 hs⟩

/-- `W^{s,p}(Ω)` is closed under multiplication by scalars of any normed field `𝕜` acting on `F`
(commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued `f`. -/
theorem MemWsp.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (h : MemWsp μ Ω p s f) : MemWsp μ Ω p s (c • f) :=
  ⟨h.1.const_smul c, fun hs ↦ by
    rw [fracDiffENorm_congr_ae (h.1.weakIteratedFDeriv_const_smul c le_rfl),
      fracDiffENorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top (h.2 hs)⟩

/-- `W^{s,p}(Ω)` is closed under addition (every `p`). -/
theorem MemWsp.add (hf : MemWsp μ Ω p s f) (hg : MemWsp μ Ω p s g) : MemWsp μ Ω p s (f + g) :=
  ⟨hf.1.add hg.1, fun hs ↦ by
    rw [fracDiffENorm_congr_ae (hf.1.weakIteratedFDeriv_add hg.1 le_rfl), fracDiffENorm,
      fracDiffQuot_add]
    have hfm := (hf.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    have hgm := (hg.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [eLpNorm_exponent_zero ((hfm.fracDiffQuot _ _).add (hgm.fracDiffQuot _ _))]
      exact ENNReal.zero_lt_top
    exact ((memLp_fracDiffQuot hp0 hfm (hf.2 hs)).add
      (memLp_fracDiffQuot hp0 hgm (hg.2 hs))).eLpNorm_lt_top⟩

/-- `W^{s,p}(Ω)` is closed under subtraction (every `p`). -/
theorem MemWsp.sub (hf : MemWsp μ Ω p s f) (hg : MemWsp μ Ω p s g) : MemWsp μ Ω p s (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end MemWsp

/-! ### The homogeneous seminorm `homogeneousWspENorm` -/

section Homogeneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {s : ℝ} {f g : E → F}
  {D D₁ D₂ : (j : ℕ) → E → E [×j]→L[ℝ] F}

open FrobeniusMultilinear

omit [BorelSpace E] in
/-- **Integer order**: for `Int.fract s = 0`, the seminorm is `homogeneousWkpENorm` of order
`⌊s⌋₊`. -/
theorem homogeneousWspENorm_of_fract_eq_zero (hs : Int.fract s = 0) :
    homogeneousWspENorm μ Ω p s f = homogeneousWkpENorm μ Ω p ⌊s⌋₊ f := by
  rw [homogeneousWspENorm, ite_eq_left hs]

omit [BorelSpace E] in
/-- **Integer order**: `homogeneousWspENorm μ Ω p k f = homogeneousWkpENorm μ Ω p k f`. -/
@[simp]
theorem homogeneousWspENorm_natCast (k : ℕ) :
    homogeneousWspENorm μ Ω p k f = homogeneousWkpENorm μ Ω p k f := by
  rw [homogeneousWspENorm_of_fract_eq_zero (Int.fract_natCast k), Nat.floor_natCast]

/-- **Order `0`**: the seminorm is `‖f‖_{Lᵖ(Ω)}`, for every `f`. -/
@[simp]
theorem homogeneousWspENorm_zero_order :
    homogeneousWspENorm μ Ω p 0 f = eLpNorm f p (μ.restrict Ω) := by
  simpa using homogeneousWspENorm_natCast (μ := μ) (Ω := Ω) (p := p) (f := f) 0

omit [BorelSpace E] in
/-- **Noninteger order**: the seminorm is `[D^k f]_{W^{σ,p}(Ω)}` (Frobenius norm pointwise) if `f`
has weak differentials up to order `k = ⌊s⌋₊`. -/
theorem homogeneousWspENorm_of_fract_ne_zero (hs : Int.fract s ≠ 0)
    (h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D) :
    homogeneousWspENorm μ Ω p s f = fracDiffENorm μ Ω p (Int.fract s)
      (fun x ↦ toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ f x)) := by
  rw [homogeneousWspENorm, ite_eq_right hs, ite_eq_left h]

omit [BorelSpace E] in
/-- Without weak differentials up to order `⌊s⌋₊`, the seminorm is `∞`. -/
theorem homogeneousWspENorm_of_not (h : ¬∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D) :
    homogeneousWspENorm μ Ω p s f = ⊤ := by
  by_cases hs : Int.fract s = 0
  · rw [homogeneousWspENorm_of_fract_eq_zero hs, homogeneousWkpENorm_of_not h]
  · rw [homogeneousWspENorm, ite_eq_right hs, ite_eq_right h]

omit [BorelSpace E] in
/-- A function with finite seminorm has weak differentials up to order `⌊s⌋₊`. -/
theorem exists_hasWeakFTaylorSeriesUpTo_of_homogeneousWspENorm_ne_top
    (h : homogeneousWspENorm μ Ω p s f ≠ ⊤) : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D := by
  by_contra h'
  exact h (homogeneousWspENorm_of_not h')

/-- **The seminorm through any family of weak differentials** (noninteger `s`):
`homogeneousWspENorm μ Ω p s f = [D k]_{W^{σ,p}(Ω)}`, `k = ⌊s⌋₊`, `σ = Int.fract s`. -/
theorem HasWeakFTaylorSeriesUpTo.homogeneousWspENorm_eq (hs : Int.fract s ≠ 0)
    (h : HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D) :
    homogeneousWspENorm μ Ω p s f =
      fracDiffENorm μ Ω p (Int.fract s) (fun x ↦ toFrobenius (D ⌊s⌋₊ x)) := by
  rw [homogeneousWspENorm_of_fract_ne_zero hs ⟨D, h⟩]
  exact fracDiffENorm_congr_ae ((h.weakIteratedFDeriv_ae_eq le_rfl).mono fun x hx ↦ by
    simp only [hx])

omit [BorelSpace E] in
/-- **Order `0 < s < 1`**: the seminorm is the Gagliardo seminorm `[f]_{W^{s,p}(Ω)}`, for every
`f`. -/
theorem homogeneousWspENorm_of_mem_Ioo (hs : s ∈ Ioo (0 : ℝ) 1) :
    homogeneousWspENorm μ Ω p s f = fracDiffENorm μ Ω p s f := by
  have h₀ : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 hs.2
  have h₁ : Int.fract s = s := Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩
  rw [homogeneousWspENorm, ite_eq_right (h₁.symm ▸ hs.1.ne'), h₀,
    ite_eq_left ⟨_, hasWeakFTaylorSeriesUpTo_zero_order f⟩, h₁]
  rw [weakIteratedFDeriv_zero]
  let L : F →ₗᵢ[ℝ] FrobeniusMultilinear E F 0 :=
    { toFun := fun y ↦ toFrobenius ((continuousMultilinearCurryFin0 ℝ E F).symm y)
      map_add' := fun x y ↦ by rw [map_add, toFrobenius_add]
      map_smul' := fun c x ↦ by rw [map_smul, toFrobenius_smul]; rfl
      norm_map' := fun y ↦ norm_toFrobenius_continuousMultilinearCurryFin0_symm y }
  exact fracDiffENorm_linearIsometry_comp L f

/-! #### Seminorm properties -/

/-- `homogeneousWspENorm μ Ω p s 0 = 0`. -/
@[simp]
theorem homogeneousWspENorm_zero : homogeneousWspENorm μ Ω p s (0 : E → F) = 0 := by
  by_cases hs : Int.fract s = 0
  · rw [homogeneousWspENorm_of_fract_eq_zero hs, homogeneousWkpENorm_zero]
  · rw [HasWeakFTaylorSeriesUpTo.zero.homogeneousWspENorm_eq hs]
    simp

/-- **Homogeneity**, for every `f`: `homogeneousWspENorm (c f) = |c| homogeneousWspENorm f`. -/
theorem homogeneousWspENorm_const_smul (c : ℝ) (f : E → F) :
    homogeneousWspENorm μ Ω p s (c • f) = ‖c‖ₑ * homogeneousWspENorm μ Ω p s f := by
  by_cases hs : Int.fract s = 0
  · simp only [homogeneousWspENorm_of_fract_eq_zero hs, homogeneousWkpENorm_const_smul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D
  · obtain ⟨D, hD⟩ := h
    rw [(hD.const_smul c).homogeneousWspENorm_eq hs, hD.homogeneousWspENorm_eq hs,
      ← fracDiffENorm_const_smul]
    rfl
  · rw [homogeneousWspENorm_of_not h, homogeneousWspENorm_of_not
      ((exists_hasWeakFTaylorSeriesUpTo_const_smul_iff hc).not.2 h),
      ENNReal.mul_top (eNorm_ne_zero.2 hc)]

/-- `homogeneousWspENorm (-f) = homogeneousWspENorm f`. -/
@[simp]
theorem homogeneousWspENorm_neg (f : E → F) :
    homogeneousWspENorm μ Ω p s (-f) = homogeneousWspENorm μ Ω p s f := by
  rw [show -f = (-1 : ℝ) • f by simp, homogeneousWspENorm_const_smul]
  simp

/-- The seminorm only depends on the a.e. class of `f` on `Ω`. -/
theorem homogeneousWspENorm_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) :
    homogeneousWspENorm μ Ω p s f = homogeneousWspENorm μ Ω p s g := by
  by_cases hs : Int.fract s = 0
  · simp only [homogeneousWspENorm_of_fract_eq_zero hs]
    exact homogeneousWkpENorm_congr_ae hfg
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D
  · obtain ⟨D, hD⟩ := h
    rw [homogeneousWspENorm_of_fract_ne_zero hs ⟨D, hD⟩,
      homogeneousWspENorm_of_fract_ne_zero hs ⟨_, hD.congr_ae hfg⟩]
    exact fracDiffENorm_congr_ae ((weakIteratedFDeriv_congr_ae (j := ⌊s⌋₊) hfg).mono
      fun x hx ↦ by simp only [hx])
  · rw [homogeneousWspENorm_of_not h,
      homogeneousWspENorm_of_not fun ⟨_, hD⟩ ↦ h ⟨_, hD.congr_ae hfg.symm⟩]

/-- **Restriction**: `homogeneousWspENorm μ Ω' p s f ≤ homogeneousWspENorm μ Ω p s f` for
`Ω' ⊆ Ω`. -/
theorem homogeneousWspENorm_mono_set [SFinite μ] (hΩ : Ω' ≤ Ω) (f : E → F) :
    homogeneousWspENorm μ Ω' p s f ≤ homogeneousWspENorm μ Ω p s f := by
  by_cases hs : Int.fract s = 0
  · simp only [homogeneousWspENorm_of_fract_eq_zero hs]
    exact homogeneousWkpENorm_mono_set hΩ f
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D
  · obtain ⟨D, hD⟩ := h
    rw [(hD.mono_set hΩ).homogeneousWspENorm_eq hs, hD.homogeneousWspENorm_eq hs]
    exact fracDiffENorm_mono_set (SetLike.coe_subset_coe.2 hΩ) _
  · rw [homogeneousWspENorm_of_not h]
    exact le_top

omit [BorelSpace E] in
/-- The top term of a family of weak differentials of an a.e. strongly measurable function is a.e.
strongly measurable (for `k = 0` it is `f` itself). -/
private theorem HasWeakFTaylorSeriesUpTo.aestronglyMeasurable_top_of {k : ℕ}
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    AEStronglyMeasurable (D k) (μ.restrict Ω) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [h.zero_eq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_aestronglyMeasurable hf
  · exact h.aestronglyMeasurable_top hk

/-- The triangle inequality, given the measurability of the top differentials. -/
private theorem homogeneousWspENorm_add_le_aux (hp : 1 ≤ p) (hs : Int.fract s ≠ 0)
    (h₁ : HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D₁) (h₂ : HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ g D₂)
    (hm₁ : AEStronglyMeasurable (D₁ ⌊s⌋₊) (μ.restrict Ω))
    (hm₂ : AEStronglyMeasurable (D₂ ⌊s⌋₊) (μ.restrict Ω)) :
    homogeneousWspENorm μ Ω p s (f + g) ≤
      homogeneousWspENorm μ Ω p s f + homogeneousWspENorm μ Ω p s g := by
  rw [(h₁.add h₂).homogeneousWspENorm_eq hs, h₁.homogeneousWspENorm_eq hs,
    h₂.homogeneousWspENorm_eq hs]
  have e : (fun x ↦ toFrobenius ((D₁ + D₂) ⌊s⌋₊ x)) =
      (fun x ↦ toFrobenius (D₁ ⌊s⌋₊ x)) + fun x ↦ toFrobenius (D₂ ⌊s⌋₊ x) := by
    funext x
    simp
  rw [e]
  exact fracDiffENorm_add_le hp (continuous_toFrobenius.comp_aestronglyMeasurable hm₁)
    (continuous_toFrobenius.comp_aestronglyMeasurable hm₂)

/-- **Triangle inequality**, `s ≥ 1`, `1 ≤ p`, for all `f, g`. -/
theorem homogeneousWspENorm_add_le (hs : 1 ≤ s) (hp : 1 ≤ p) (f g : E → F) :
    homogeneousWspENorm μ Ω p s (f + g) ≤
      homogeneousWspENorm μ Ω p s f + homogeneousWspENorm μ Ω p s g := by
  have hk : 0 < ⌊s⌋₊ := (Nat.one_le_floor_iff s).2 hs
  by_cases hσ : Int.fract s = 0
  · simp only [homogeneousWspENorm_of_fract_eq_zero hσ]
    exact homogeneousWkpENorm_add_le hk hp f g
  by_cases hf : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D
  · by_cases hg : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ g D
    · obtain ⟨D₁, h₁⟩ := hf
      obtain ⟨D₂, h₂⟩ := hg
      exact homogeneousWspENorm_add_le_aux hp hσ h₁ h₂ (h₁.aestronglyMeasurable_top hk)
        (h₂.aestronglyMeasurable_top hk)
    · rw [homogeneousWspENorm_of_not hg, add_top]
      exact le_top
  · rw [homogeneousWspENorm_of_not hf, top_add]
    exact le_top

/-- **Triangle inequality**, all `s`, `1 ≤ p`, for a.e. strongly measurable `f, g`. -/
theorem homogeneousWspENorm_add_le_of_aestronglyMeasurable (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    homogeneousWspENorm μ Ω p s (f + g) ≤
      homogeneousWspENorm μ Ω p s f + homogeneousWspENorm μ Ω p s g := by
  by_cases hσ : Int.fract s = 0
  · simp only [homogeneousWspENorm_of_fract_eq_zero hσ]
    exact homogeneousWkpENorm_add_le_of_aestronglyMeasurable hp hf hg
  by_cases hf' : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D
  · by_cases hg' : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ g D
    · obtain ⟨D₁, h₁⟩ := hf'
      obtain ⟨D₂, h₂⟩ := hg'
      exact homogeneousWspENorm_add_le_aux hp hσ h₁ h₂ (h₁.aestronglyMeasurable_top_of hf)
        (h₂.aestronglyMeasurable_top_of hg)
    · rw [homogeneousWspENorm_of_not hg', add_top]
      exact le_top
  · rw [homogeneousWspENorm_of_not hf', top_add]
    exact le_top

/-- `homogeneousWspENorm (f - g) ≤ homogeneousWspENorm f + homogeneousWspENorm g`
(`s ≥ 1`, `1 ≤ p`). -/
theorem homogeneousWspENorm_sub_le (hs : 1 ≤ s) (hp : 1 ≤ p) (f g : E → F) :
    homogeneousWspENorm μ Ω p s (f - g) ≤
      homogeneousWspENorm μ Ω p s f + homogeneousWspENorm μ Ω p s g := by
  rw [sub_eq_add_neg, ← homogeneousWspENorm_neg (μ := μ) (Ω := Ω) (p := p) (s := s) g]
  exact homogeneousWspENorm_add_le hs hp f (-g)

/-! #### Relation with `MemWsp` -/

/-- **`W^{s,p}(Ω)` through the homogeneous seminorm**: `f ∈ W^{s,p}(Ω)` iff `f ∈ W^{⌊s⌋₊,p}(Ω)` and
`homogeneousWspENorm μ Ω p s f < ∞` (the operator and Frobenius norms of `D^k f` are
equivalent). -/
theorem memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top :
    MemWsp μ Ω p s f ↔ MemWkp μ Ω p ⌊s⌋₊ f ∧ homogeneousWspENorm μ Ω p s f < ⊤ := by
  by_cases hσ : Int.fract s = 0
  · rw [memWsp_iff_of_fract_eq_zero hσ, homogeneousWspENorm_of_fract_eq_zero hσ]
    exact ⟨fun h ↦ ⟨h, h.homogeneousWkpENorm_lt_top le_rfl⟩, fun h ↦ h.1⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, fun _ ↦ ?_⟩⟩
  · rw [homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, h.1.hasWeakFTaylorSeriesUpTo⟩]
    let C : ℝ≥0 := ⟨√((Module.finrank ℝ E : ℝ) ^ ⌊s⌋₊), Real.sqrt_nonneg _⟩
    refine (fracDiffENorm_le_mul_of_norm_sub_le (C := C)
      ((continuous_toFrobenius.comp_aestronglyMeasurable
        (h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).fracDiffQuot _ _) fun x y ↦ ?_).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (h.2 hσ))
    rw [← toFrobenius_sub]
    exact norm_toFrobenius_le _
  · have h₂ := h.2
    rw [homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, h.1.hasWeakFTaylorSeriesUpTo⟩] at h₂
    refine (fracDiffENorm_le_mul_of_norm_sub_le (C := 1)
      ((h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.fracDiffQuot _ _) fun x y ↦ ?_).trans_lt
      (by simpa using h₂)
    rw [← toFrobenius_sub, NNReal.coe_one, one_mul]
    exact norm_le_norm_toFrobenius _

/-- `W^{s,p}(Ω)` is contained in the homogeneous space of order `s`. -/
theorem MemWsp.homogeneousWspENorm_lt_top (h : MemWsp μ Ω p s f) :
    homogeneousWspENorm μ Ω p s f < ⊤ :=
  (memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top.1 h).2

end Homogeneous

end PDEResLib
