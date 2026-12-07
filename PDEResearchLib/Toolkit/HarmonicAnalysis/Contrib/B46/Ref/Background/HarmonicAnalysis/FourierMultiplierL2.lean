import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

namespace GraduateBatchB46

/-! Ported from `PDE.Background.HarmonicAnalysis.FourierMultiplierL2` (reference snapshot `PDE/Background/HarmonicAnalysis/FourierMultiplierL2.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library

open MeasureTheory
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierMultiplierL2

/-- A bounded measurable symbol on `V`. -/
structure BoundedSymbol (V : Type*) [MeasurableSpace V] where
  /-- The symbol. -/
  m : V → ℂ
  /-- `m` is measurable. -/
  measurable : Measurable m
  /-- A uniform bound. -/
  bound : ℝ
  /-- For every `x`, the norm of `m x` is bounded above by `bound`. -/
  norm_le : ∀ x, ‖m x‖ ≤ bound

namespace BoundedSymbol

section basic

variable {V : Type*} [MeasurableSpace V] (s : BoundedSymbol V)

/-- The constant symbol `1`. -/
def one : BoundedSymbol V where
  m := fun _ => 1
  measurable := measurable_const
  bound := 1
  norm_le := fun _ => by simp

/-- The difference of two symbols. -/
def sub (s₁ s₂ : BoundedSymbol V) : BoundedSymbol V where
  m := fun x => s₁.m x - s₂.m x
  measurable := s₁.measurable.sub s₂.measurable
  bound := s₁.bound + s₂.bound
  norm_le := fun x => (norm_sub_le _ _).trans (add_le_add (s₁.norm_le x) (s₂.norm_le x))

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
    (integral_nonneg fun x => by positivity) two_ne_zero
  simpa using this

/-- `s.m` belongs to $L^\infty$ with respect to `(volume : Measure V)`. -/
theorem BoundedSymbol.memLp_top (s : BoundedSymbol V) : MemLp s.m ∞ (volume : Measure V) :=
  memLp_top_of_bound s.measurable.aestronglyMeasurable s.bound (ae_of_all _ s.norm_le)

/-- Multiplication by a bounded symbol, as a map `L² → L²`. -/
def mulL2 (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V) :=
  ((Lp.memLp g).mul s.memLp_top).toLp

/-- `(mulL2 s g : V → ℂ)` agrees with the map `fun x => s.m x * g x` almost everywhere with
respect to `volume`. -/
theorem coeFn_mulL2 (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    (mulL2 s g : V → ℂ) =ᵐ[volume] fun x => s.m x * g x :=
  MemLp.coeFn_toLp _

/-- `mulL2 BoundedSymbol.one g` equals `g`. -/
theorem mulL2_one (g : Lp ℂ 2 (volume : Measure V)) : mulL2 BoundedSymbol.one g = g := by
  refine Lp.ext ((coeFn_mulL2 _ g).trans (Filter.Eventually.of_forall fun x => ?_))
  simp

/-- The Fourier multiplier `T_m g = 𝓕⁻ (m · 𝓕 g)` on `L²(V)`. -/
def multiplier (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    Lp ℂ 2 (volume : Measure V) :=
  𝓕⁻ (mulL2 s (𝓕 g))

/-- `multiplier BoundedSymbol.one g` equals `g`. -/
theorem multiplier_one (g : Lp ℂ 2 (volume : Measure V)) : multiplier BoundedSymbol.one g = g := by
  rw [multiplier, mulL2_one]
  exact FourierTransform.fourierInv_fourier_eq g

/-- `‖𝓕 g‖²` is integrable for `g ∈ L²`. -/
theorem integrable_norm_sq_fourier (g : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun ξ => ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) :=
  (Lp.memLp _).integrable_norm_pow (p := 2) two_ne_zero

end FourierMultiplierL2

end

end Library

end GraduateBatchB46
