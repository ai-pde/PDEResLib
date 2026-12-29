import Mathlib.Analysis.Fourier.LpSpace

/-!
# Bounded Fourier multipliers on `L²`

Using Mathlib's `L²` Fourier transform `𝓕 : L²(V) ≃ₗᵢ L²(V)` (Plancherel) on a finite-dimensional
real inner product space `V`, we define, for a bounded measurable symbol `m : V → ℂ`, the
multiplication operator `g ↦ m · g` on `L²` (`mulL2`) and the Fourier multiplier
`T_m g = 𝓕⁻ (m · 𝓕 g)` (`multiplier`), and record

* `norm_sq_eq_integral`: `‖g‖² = ∫ ‖g‖²` on `L²`;
* `norm_multiplier_sq`: `‖T_m g‖² = ∫ |m(ξ)|² |𝓕g(ξ)|² dξ` (Plancherel);
* `multiplier_sub_multiplier`: `T_{m₁} g - T_{m₂} g = T_{m₁ - m₂} g`, `multiplier_one`: `T_1 = id`;
* `multiplier_injective`: `T_m` is injective when `m` vanishes nowhere.

This is the functional-analytic setting of "solve the Cauchy problem on the Fourier side" for
constant-coefficient evolution equations with `L²` data (heat semigroup, fractional heat semigroup,
Schrödinger group, …).
-/

open MeasureTheory
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierMultiplierL2

/-- A bounded measurable symbol on `V`. -/
structure BoundedSymbol (V : Type*) [MeasurableSpace V] where
  /-- The symbol. -/
  m : V → ℂ
  /-- The symbol is measurable. -/
  measurable : Measurable m
  /-- A uniform bound. -/
  bound : ℝ
  /-- The symbol is bounded by `bound`. -/
  norm_le : ∀ x, ‖m x‖ ≤ bound

namespace BoundedSymbol

section basic

variable {V : Type*} [MeasurableSpace V] (s : BoundedSymbol V)

/-- The bound of a bounded symbol is nonnegative. -/
theorem bound_nonneg [Nonempty V] : 0 ≤ s.bound :=
  (norm_nonneg _).trans (s.norm_le (Classical.arbitrary V))

/-- The constant symbol `1`. -/
def one : BoundedSymbol V where
  m := fun _ ↦ 1
  measurable := measurable_const
  bound := 1
  norm_le := fun _ ↦ by simp

/-- The difference of two symbols. -/
def sub (s₁ s₂ : BoundedSymbol V) : BoundedSymbol V where
  m := fun x ↦ s₁.m x - s₂.m x
  measurable := s₁.measurable.sub s₂.measurable
  bound := s₁.bound + s₂.bound
  norm_le := fun x ↦ (norm_sub_le _ _).trans (add_le_add (s₁.norm_le x) (s₂.norm_le x))

/-- `(one : BoundedSymbol V).m x` equals one. -/
@[simp] lemma one_m (x : V) : (one : BoundedSymbol V).m x = 1 := rfl

/-- `(s₁.sub s₂).m x` equals `s₁.m x - s₂.m x`. -/
@[simp] lemma sub_m (s₁ s₂ : BoundedSymbol V) (x : V) : (s₁.sub s₂).m x = s₁.m x - s₂.m x := rfl

end basic

end BoundedSymbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `‖g‖² = ∫ ‖g x‖²` for `g ∈ L²(V, ℂ)`. -/
theorem norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure V)) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have h := (Lp.memLp g).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  have := Real.rpow_inv_natCast_pow (x := ∫ x, ‖g x‖ ^ 2) (n := 2)
    (integral_nonneg fun x ↦ by positivity) two_ne_zero
  simpa using this

/-- `s.m` belongs to $L^\infty$ with respect to `(volume : Measure V)`. -/
theorem BoundedSymbol.memLp_top (s : BoundedSymbol V) : MemLp s.m ∞ (volume : Measure V) :=
  memLp_top_of_bound s.measurable.aestronglyMeasurable s.bound (ae_of_all _ s.norm_le)

/-- Multiplication by a bounded symbol, as a map `L² → L²`. -/
def mulL2 (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V) :=
  (s.memLp_top.mul (Lp.memLp g)).toLp

/-- `(mulL2 s g : V → ℂ)` agrees with the map `fun x ↦ s.m x * g x` almost everywhere with
respect to `volume`. -/
theorem coeFn_mulL2 (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    (mulL2 s g : V → ℂ) =ᵐ[volume] fun x ↦ s.m x * g x :=
  MemLp.coeFn_toLp _

/-- The multiplier with symbol `1` is the identity. -/
theorem mulL2_one (g : Lp ℂ 2 (volume : Measure V)) : mulL2 BoundedSymbol.one g = g := by
  refine Lp.ext ((coeFn_mulL2 _ g).trans (Filter.Eventually.of_forall fun x ↦ ?_))
  simp

/-- `mulL2 s₁ g - mulL2 s₂ g` equals `mulL2 (s₁.sub s₂) g`. -/
theorem mulL2_sub_mulL2 (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    mulL2 s₁ g - mulL2 s₂ g = mulL2 (s₁.sub s₂) g := by
  refine Lp.ext ?_
  have h1 := coeFn_mulL2 s₁ g
  have h2 := coeFn_mulL2 s₂ g
  have h3 := coeFn_mulL2 (s₁.sub s₂) g
  have h4 := Lp.coeFn_sub (mulL2 s₁ g) (mulL2 s₂ g)
  filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3, BoundedSymbol.sub_m, sub_mul]

/-- `‖m · g‖² = ∫ |m|² |g|²`. -/
theorem norm_mulL2_sq (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ‖mulL2 s g‖ ^ 2 = ∫ x, ‖s.m x‖ ^ 2 * ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ((coeFn_mulL2 s g).mono fun x hx ↦ ?_)
  change ‖(mulL2 s g) x‖ ^ 2 = ‖s.m x‖ ^ 2 * ‖g x‖ ^ 2
  rw [hx, norm_mul, mul_pow]

/-- The Fourier multiplier `T_m g = 𝓕⁻ (m · 𝓕 g)` on `L²(V)`. -/
def multiplier (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    Lp ℂ 2 (volume : Measure V) :=
  𝓕⁻ (mulL2 s (𝓕 g))

/-- Plancherel: `‖T_m g‖² = ∫ |m(ξ)|² |𝓕g(ξ)|² dξ`. -/
theorem norm_multiplier_sq (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ‖multiplier s g‖ ^ 2 = ∫ ξ, ‖s.m ξ‖ ^ 2 * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
  rw [multiplier, ← norm_mulL2_sq]
  congr 1
  exact (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _

/-- `multiplier BoundedSymbol.one g` equals `g`. -/
theorem multiplier_one (g : Lp ℂ 2 (volume : Measure V)) : multiplier BoundedSymbol.one g = g := by
  rw [multiplier, mulL2_one]
  exact FourierTransform.fourierInv_fourier_eq g

/-- `multiplier s₁ g - multiplier s₂ g` equals `multiplier (s₁.sub s₂) g`. -/
theorem multiplier_sub_multiplier (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    multiplier s₁ g - multiplier s₂ g = multiplier (s₁.sub s₂) g := by
  unfold multiplier
  rw [← mulL2_sub_mulL2]
  exact ((Lp.fourierTransformₗᵢ V ℂ).symm.map_sub _ _).symm

/-- `‖T_m g - T_{m'} g‖² = ∫ |m - m'|² |𝓕g|²`. -/
theorem norm_multiplier_sub_sq (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ‖multiplier s₁ g - multiplier s₂ g‖ ^ 2 =
      ∫ ξ, ‖s₁.m ξ - s₂.m ξ‖ ^ 2 * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
  rw [multiplier_sub_multiplier, norm_multiplier_sq]
  rfl

/-- The multiplier depends only on the symbol, not on its bound. -/
theorem mulL2_congr {s₁ s₂ : BoundedSymbol V} (h : s₁.m = s₂.m) (g : Lp ℂ 2 (volume : Measure V)) :
    mulL2 s₁ g = mulL2 s₂ g := by
  refine Lp.ext ((coeFn_mulL2 s₁ g).trans ?_)
  rw [h]
  exact (coeFn_mulL2 s₂ g).symm

/-- The multiplier depends only on the symbol (not on the bound). -/
theorem multiplier_congr {s₁ s₂ : BoundedSymbol V} (h : s₁.m = s₂.m)
    (g : Lp ℂ 2 (volume : Measure V)) : multiplier s₁ g = multiplier s₂ g := by
  unfold multiplier
  rw [mulL2_congr h]

/-- A multiplier with a nowhere-vanishing symbol is injective. -/
theorem multiplier_injective (s : BoundedSymbol V) (hs : ∀ x, s.m x ≠ 0)
    {g₁ g₂ : Lp ℂ 2 (volume : Measure V)} (h : multiplier s g₁ = multiplier s g₂) : g₁ = g₂ := by
  have h1 : mulL2 s (𝓕 g₁) = mulL2 s (𝓕 g₂) :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.injective h
  have h2 : (𝓕 g₁ : Lp ℂ 2 (volume : Measure V)) = 𝓕 g₂ := by
    refine Lp.ext ?_
    have e1 := coeFn_mulL2 s (𝓕 g₁)
    have e2 := coeFn_mulL2 s (𝓕 g₂)
    rw [h1] at e1
    filter_upwards [e1, e2] with x e1 e2
    exact mul_left_cancel₀ (hs x) (e1.symm.trans e2)
  exact (Lp.fourierTransformₗᵢ V ℂ).injective h2

/-- `‖𝓕 g‖²` is integrable for `g ∈ L²`. -/
theorem integrable_norm_sq_fourier (g : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun ξ ↦ ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) :=
  (Lp.memLp _).integrable_norm_pow (p := 2) two_ne_zero

/-- **Strong continuity of multipliers**: if uniformly bounded symbols `s i` converge pointwise to
`s₀` along a countably generated filter, then `T_{s i} g → T_{s₀} g` in `L²` (dominated
convergence). -/
theorem tendsto_multiplier {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s : ι → BoundedSymbol V) (s₀ : BoundedSymbol V) {C : ℝ} (hC : ∀ i x, ‖(s i).m x‖ ≤ C)
    (hlim : ∀ x, Filter.Tendsto (fun i ↦ (s i).m x) l (nhds (s₀.m x)))
    (g : Lp ℂ 2 (volume : Measure V)) :
    Filter.Tendsto (fun i ↦ multiplier (s i) g) l (nhds (multiplier s₀ g)) := by
  set G : V → ℝ := fun ξ ↦ ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 with hG
  have hGi : Integrable G := integrable_norm_sq_fourier g
  have hmeas : AEStronglyMeasurable (𝓕 g : Lp ℂ 2 (volume : Measure V)) volume :=
    (Lp.memLp _).aestronglyMeasurable
  -- the squared distances tend to zero
  have hsq : Filter.Tendsto (fun i ↦ ∫ ξ, ‖(s i).m ξ - s₀.m ξ‖ ^ 2 * G ξ) l (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ ξ, ‖s₀.m ξ - s₀.m ξ‖ ^ 2 * G ξ := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ (C + s₀.bound) ^ 2 * G ξ) ?_ ?_ (hGi.const_mul _) ?_
    · refine Filter.Eventually.of_forall fun i ↦ ?_
      refine AEStronglyMeasurable.mul ?_ (hmeas.norm.pow 2)
      exact (((s i).measurable.sub s₀.measurable).norm.pow_const 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hC i ξ) (s₀.norm_le ξ))
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      refine Filter.Tendsto.mul_const _ ?_
      refine Filter.Tendsto.pow ?_ 2
      exact ((hlim ξ).sub_const _).norm
  have hnorm : Filter.Tendsto (fun i ↦ ‖multiplier (s i) g - multiplier s₀ g‖) l (nhds 0) := by
    have h1 : ∀ i, ‖multiplier (s i) g - multiplier s₀ g‖ =
        Real.sqrt (∫ ξ, ‖(s i).m ξ - s₀.m ξ‖ ^ 2 * G ξ) := by
      intro i
      rw [← norm_multiplier_sub_sq, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [h1]
    have := hsq.sqrt
    simpa using this
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end FourierMultiplierL2

end
