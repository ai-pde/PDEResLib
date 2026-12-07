import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.CalderonZygmundQuartic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers

/-!
# Symbols of order `0`: `‖w‖^j ‖D^j a(w)‖ ≤ A_j`

A function `a : V → F` on a normed space is a **symbol of order `0`** up to order `N`, with
constants `A : ℕ → ℝ` (`SymbolClassZero.IsSymbolZero N A a`), if it is `C^N` on the punctured space
`{0}ᶜ` and `‖w‖^j ‖D^j a(w)‖ ≤ A j` for all `j ≤ N` and `w ≠ 0` (derivatives taken within `{0}ᶜ`,
which coincide with the ordinary ones there, `IsSymbolZero.norm_iteratedFDeriv_le`).

The elementary calculus of this class:
* `IsSymbolZero.mul` — closure under products (Leibniz rule), with explicit constants `mulConst`;
* `IsSymbolZero.ofReal` — real symbols are complex symbols with the same constants;
* `IsSymbolZero.sub_const` — subtraction of a constant;
* `isSymbolZero_of_homogeneous` — a function `C^N` away from `0` and homogeneous of degree `0` is a
  symbol of order `0` (its derivatives on the unit sphere are bounded by compactness);
* `exists_isSymbolZero_dilation` — a **dilation family** `w ↦ f(tw)`, `t > 0`, built from a function
  `f` which is `C^N` away from `0`, bounded, and constant near `0` and near `∞`, is a symbol of
  order `0` with constants **independent of `t`**;
* `isSymbolZero_schwartz` — Schwartz functions are symbols of order `0` (constants: Schwartz
  seminorms).

Applications (used for the truncated Calderón–Zygmund multipliers `Ψ_ε w^I/Σwᵢ⁴`):
* `exists_isSymbolZero_cutoff` — the annular cutoffs `Ψ_ε = η(|w|/ε) η(1/(ε|w|))` of
  `AnnularCutoff` are symbols of order `0` **uniformly in `ε > 0`**;
* `exists_isSymbolZero_profileLow` — likewise the low-frequency pieces `w ↦ η(|w| t)`;
* `exists_isSymbolZero_quarticSymbol` — `m_I(w) = w^I/Σwᵢ⁴`, `|I| = 4`, is a symbol of order `0`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SymbolClassZero

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A **symbol of order `0`** up to order `N` with constants `A`: `C^N` away from the origin with
`‖w‖^j ‖D^j a(w)‖ ≤ A j` for `j ≤ N`, `w ≠ 0` (derivatives within `{0}ᶜ`). -/
structure IsSymbolZero (N : ℕ) (A : ℕ → ℝ) (a : V → F) : Prop where
  /-- `a` is of differentiability order `N` on `{0}ᶜ`. -/
  contDiffOn : toolkit_field% (@_root_.Library.SymbolClassZero.IsSymbolZero.mk V _ _ F _ _ N A a)
  /-- For every `j : ℕ`, if `j` is bounded above by `N`, then for every `w : V`, if `w` is
  nonzero, then `‖w‖ ^ j * ‖iteratedFDerivWithin ℝ j a {0}ᶜ w‖` is bounded above by `A j`. -/
  bound : toolkit_field% (@_root_.Library.SymbolClassZero.IsSymbolZero.mk V _ _ F _ _ N A a contDiffOn)

/-- Fieldwise conversion to the migrated predicate. -/
theorem IsSymbolZero.iffMigrated (N : ℕ) (A : ℕ → ℝ) (a : V → F) :
    @IsSymbolZero V _ _ F _ _ N A a ↔ @_root_.Library.SymbolClassZero.IsSymbolZero V _ _ F _ _ N A a :=
  ⟨fun h => ⟨h.contDiffOn, h.bound⟩,
   fun h => ⟨h.contDiffOn, h.bound⟩⟩

/-- Derivatives over `ℝ` within `({0}ᶜ : Set V)` are unique. -/
theorem uniqueDiffOn_punctured : UniqueDiffOn ℝ ({0}ᶜ : Set V) :=
  _root_.Library.SymbolClassZero.uniqueDiffOn_punctured

/-- If `w ≠ 0`, then `w` belongs to `({0}ᶜ : Set V)`. -/
theorem mem_punctured {w : V} (hw : w ≠ 0) : w ∈ ({0}ᶜ : Set V) :=
  _root_.Library.SymbolClassZero.mem_punctured hw

variable {N : ℕ} {A : ℕ → ℝ}

/-- Assume `IsSymbolZero N A a`, `j ≤ N`, and `w ≠ 0`. Then `A j` is nonnegative. -/
theorem IsSymbolZero.nonneg {a : V → F} (h : IsSymbolZero N A a) {j : ℕ} (hj : j ≤ N) {w : V}
    (hw : w ≠ 0) : 0 ≤ A j := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.nonneg h hj hw

/-- Away from the origin the derivatives within `{0}ᶜ` are the ordinary ones. -/
theorem IsSymbolZero.norm_iteratedFDeriv_le {a : V → F} (h : IsSymbolZero N A a) {j : ℕ}
    (hj : j ≤ N) {w : V} (hw : w ≠ 0) : ‖w‖ ^ j * ‖iteratedFDeriv ℝ j a w‖ ≤ A j := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.norm_iteratedFDeriv_le h hj hw

/-- The order-zero symbol estimates remain valid through any smaller derivative order. -/
theorem IsSymbolZero.of_le {a : V → F} (h : IsSymbolZero N A a) {M : ℕ} (hM : M ≤ N) :
    IsSymbolZero M A a := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.of_le h hM

/-- Pointwise equal functions satisfy the same order-zero symbol estimates. -/
theorem IsSymbolZero.congr {a b : V → F} (h : IsSymbolZero N A a) (hab : ∀ w, a w = b w) :
    IsSymbolZero N A b := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.congr h hab

/-! ### Products -/

/-- The Leibniz constants `Σ_i C(n,i) A_i B_{n−i}`. -/
def mulConst (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  toolkit_unfold% (_root_.Library.SymbolClassZero.mulConst A B n)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **Leibniz**: products of symbols of order `0` are symbols of order `0`. -/
theorem IsSymbolZero.mul {a b : V → 𝔸} {B : ℕ → ℝ} (ha : IsSymbolZero N A a)
    (hb : IsSymbolZero N B b) : IsSymbolZero N (mulConst A B) (fun w => a w * b w) := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.mul ha hb

/-! ### Real symbols as complex symbols, constants -/

/-- A real symbol of order `0` is a complex one with the same constants. -/
theorem IsSymbolZero.ofReal {a : V → ℝ} (ha : IsSymbolZero N A a) :
    IsSymbolZero N A (fun w => ((a w : ℝ) : ℂ)) := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.ofReal ha

/-- Subtracting a constant. -/
theorem IsSymbolZero.sub_const {a : V → F} (ha : IsSymbolZero N A a) (c : F) :
    IsSymbolZero N (fun j => A j + ‖c‖) (fun w => a w - c) := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.sub_const ha c

/-- Differences of symbols of order `0`. -/
theorem IsSymbolZero.sub {a b : V → F} {B : ℕ → ℝ} (ha : IsSymbolZero N A a)
    (hb : IsSymbolZero N B b) : IsSymbolZero N (fun j => A j + B j) (fun w => a w - b w) := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.IsSymbolZero.sub ha hb

/-! ### Homogeneous functions -/

variable [FiniteDimensional ℝ V]

/-- A function which is `C^N` away from the origin and homogeneous of degree `0` is a symbol of
order `0`. -/
theorem isSymbolZero_of_homogeneous {a : V → F} (N : ℕ) (ha : ContDiffOn ℝ N a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ w : V, a (t • w) = a w) :
    ∃ A : ℕ → ℝ, IsSymbolZero N A a := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.isSymbolZero_of_homogeneous N ha hhom

/-! ### Dilation families -/

/-! ### Schwartz functions -/

omit [FiniteDimensional ℝ V] in
/-- Schwartz functions are symbols of order `0`, with the seminorms `‖w‖^j ‖D^j g‖ ≤ p_{j,j}(g)`
as constants. -/
theorem isSymbolZero_schwartz (g : SchwartzMap V F) (N : ℕ) :
    IsSymbolZero N (fun j => SchwartzMap.seminorm ℝ j j g) (g : V → F) := by
  simp only [SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.isSymbolZero_schwartz g N

end General

/-! ### Application: the annular cutoffs `Ψ_ε` -/

section Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
open AnnularCutoff

/-- The dilation family `w ↦ η(t‖w‖)` (`= η(‖w‖/ε)` for `t = ε⁻¹`) is a symbol of order `0`
uniformly in `t > 0`. -/
theorem exists_isSymbolZero_profileLow {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ t : ℝ, 0 < t → IsSymbolZero N A (fun w : V => η (t * ‖w‖)) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated, SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.exists_isSymbolZero_profileLow hη N

/-- **The annular cutoffs `Ψ_ε` are symbols of order `0` uniformly in `ε > 0`.** -/
theorem exists_isSymbolZero_cutoff {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → IsSymbolZero N A (cutoff η ε : V → ℝ) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated, SymbolClassZero.IsSymbolZero.iffMigrated] at *
  exact _root_.Library.SymbolClassZero.exists_isSymbolZero_cutoff hη N

end Cutoff

/-! ### Application: the quartic symbol `m_I = w^I / Σ wᵢ⁴` -/

section Quartic

open QuarticSymbol

variable {n : ℕ}

end Quartic

end SymbolClassZero

end
