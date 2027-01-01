import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.Examples
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded

/-!
# Families of functions with uniform Schwartz bounds

A linear map between Schwartz spaces is continuous if it maps bounded sets to bounded sets. This
file states boundedness in terms of functions: a family of smooth functions `g i` is bounded in the
Schwartz space if every `‖x‖^k ‖Dⁿgᵢ(x)‖` is bounded, uniformly in `x` and `i`. The estimates for
pseudodifferential operators are proved in this form, so that no seminorms have to be tracked.

## Main definitions

* `IsSchwartzFamily g`: uniform Schwartz bounds for a family of functions.
* `IsSchwartzFamily.toSchwartzMap`: the members of the family as Schwartz functions.
* `schwartzCLMOfFamily`: the continuous linear map between Schwartz spaces defined by an operation
  on functions that preserves these families.

## Main results

* `isVonNBounded_iff_isSchwartzFamily`: bounded sets in the Schwartz space.
* `IsSchwartzFamily.hasSymbolBounds`: decay faster than every power of `⟨x⟩`.
-/

open scoped ContDiff SchwartzMap

noncomputable section

namespace PDEResLib

variable {ι D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The functions `g i` are smooth, and `‖x‖^k ‖Dⁿgᵢ(x)‖` is bounded uniformly in `x` and `i`, for
all `k` and `n`. -/
structure IsSchwartzFamily (g : ι → E → G) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (g i)
  /-- The uniform bounds. -/
  bound : ∀ k n : ℕ, ∃ C : ℝ, ∀ i x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (g i) x‖ ≤ C

namespace IsSchwartzFamily

variable {g : ι → E → G}

/-- The members of a family with uniform Schwartz bounds, as Schwartz functions. -/
def toSchwartzMap (hg : IsSchwartzFamily g) (i : ι) : 𝓢(E, G) where
  toFun := g i
  smooth' := hg.contDiff i
  decay' k n := (hg.bound k n).imp fun _ hC x ↦ hC i x

/-- The functions underlying `toSchwartzMap`. -/
@[simp]
theorem coe_toSchwartzMap (hg : IsSchwartzFamily g) (i : ι) : ⇑(hg.toSchwartzMap i) = g i := rfl

/-- The derivatives of a family with uniform Schwartz bounds decay faster than every power
of `⟨x⟩`. -/
theorem hasSymbolBounds (hg : IsSchwartzFamily g) (r : ℝ) :
    HasSymbolBounds (fun x ↦ bracket x ^ r) (fun _ ↦ normSeminorm ℝ E) g := by
  refine ⟨hg.contDiff, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_le_bracket_rpow (fun k ↦ hg.bound k n) r
  exact ⟨C, fun i x ↦ ContinuousMultilinearMap.le_of_opNorm_le (hC i x)⟩

/-- The products `⟨x⟩^r g i` are bounded with all their derivatives. -/
theorem hasSymbolBounds_bracket_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ι → E → G} (hg : IsSchwartzFamily g) (r : ℝ) :
    HasSymbolBounds (fun _ ↦ 1) (fun _ ↦ normSeminorm ℝ E) fun i x ↦ bracket x ^ r • g i x := by
  have h := (hasSymbolBounds_bracket_rpow_clm r (.id ℝ E)).bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ) (hg.hasSymbolBounds (-r))
    (fun _ ↦ bracket_rpow_nonneg _ _) fun _ ↦ bracket_rpow_nonneg _ _
  simpa [← Real.rpow_add (bracket_pos _)] using h

end IsSchwartzFamily

/-- A set in the Schwartz space is bounded if and only if its elements satisfy uniform Schwartz
bounds. -/
theorem isVonNBounded_iff_isSchwartzFamily {s : Set 𝓢(E, G)} :
    Bornology.IsVonNBounded ℂ s ↔ IsSchwartzFamily fun f : s ↦ ⇑f.val := by
  rw [(schwartz_withSeminorms ℂ E G).isVonNBounded_iff_seminorm_bounded]
  constructor
  · refine fun h ↦ ⟨fun f ↦ f.val.smooth _, fun k n ↦ ?_⟩
    obtain ⟨r, -, hr⟩ := h (k, n)
    exact ⟨r, fun f x ↦ (SchwartzMap.le_seminorm ℂ k n f.val x).trans (hr f.val f.property).le⟩
  · rintro h ⟨k, n⟩
    obtain ⟨C, hC⟩ := h.bound k n
    refine ⟨max C 0 + 1, by positivity, fun f hf ↦ lt_of_le_of_lt ?_ (lt_add_one _)⟩
    exact SchwartzMap.seminorm_le_bound ℂ k n f (le_max_right _ _)
      fun x ↦ (hC ⟨f, hf⟩ x).trans (le_max_left _ _)

/-- A single Schwartz function is a family with uniform bounds. -/
theorem _root_.SchwartzMap.isSchwartzFamily (f : 𝓢(E, G)) :
    IsSchwartzFamily fun _ : Unit ↦ ⇑f :=
  ⟨fun _ ↦ f.smooth _, fun k n ↦ (f.decay k n).imp fun _ h _ ↦ h.2⟩

/-- An operation `T` from Schwartz functions to functions, which is linear and maps bounded families
of Schwartz functions to bounded families, defines a continuous linear map of Schwartz spaces. -/
def schwartzCLMOfFamily (T : 𝓢(D, F) → E → G) (hadd : ∀ f g x, T (f + g) x = T f x + T g x)
    (hsmul : ∀ (c : ℂ) f x, T (c • f) x = c • T f x)
    (hT : ∀ s : Set 𝓢(D, F), IsSchwartzFamily (fun f : s ↦ ⇑f.val) →
      IsSchwartzFamily fun f : s ↦ T f.val) : 𝓢(D, F) →L[ℂ] 𝓢(E, G) :=
  have h1 (f : 𝓢(D, F)) : IsSchwartzFamily fun _ : Unit ↦ T f := by
    have h2 : IsSchwartzFamily fun g : ({f} : Set 𝓢(D, F)) ↦ ⇑g.val :=
      isVonNBounded_iff_isSchwartzFamily.1 (Bornology.isVonNBounded_singleton f)
    have h3 := hT _ h2
    exact ⟨fun _ ↦ h3.contDiff ⟨f, rfl⟩, fun k n ↦ (h3.bound k n).imp fun _ h _ ↦ h ⟨f, rfl⟩⟩
  let L : 𝓢(D, F) →ₗ[ℂ] 𝓢(E, G) :=
    { toFun f := (h1 f).toSchwartzMap ()
      map_add' f g := by
        ext x
        exact hadd f g x
      map_smul' c f := by
        ext x
        exact hsmul c f x }
  { L with
    cont := by
      refine L.continuous_of_locally_bounded fun s hs ↦ ?_
      have h2 := hT s (isVonNBounded_iff_isSchwartzFamily.1 hs)
      refine isVonNBounded_iff_isSchwartzFamily.2 ⟨fun f ↦ f.val.smooth _, fun k n ↦ ?_⟩
      obtain ⟨C, hC⟩ := h2.bound k n
      refine ⟨C, ?_⟩
      rintro ⟨_, f, hf, rfl⟩ x
      exact hC ⟨f, hf⟩ x }

/-- The values of `schwartzCLMOfFamily`. -/
@[simp]
theorem schwartzCLMOfFamily_apply (T : 𝓢(D, F) → E → G)
    (hadd : ∀ f g x, T (f + g) x = T f x + T g x) (hsmul : ∀ (c : ℂ) f x, T (c • f) x = c • T f x)
    (hT : ∀ s : Set 𝓢(D, F), IsSchwartzFamily (fun f : s ↦ ⇑f.val) →
      IsSchwartzFamily fun f : s ↦ T f.val) (f : 𝓢(D, F)) (x : E) :
    schwartzCLMOfFamily T hadd hsmul hT f x = T f x := rfl

end PDEResLib
