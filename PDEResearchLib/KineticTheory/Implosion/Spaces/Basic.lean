import PDEResearchLib.KineticTheory.Implosion.Spaces.Calculus
import PDEResearchLib.KineticTheory.Implosion.PhaseEmbedding
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Algebra.Order.Chebyshev

/-!
# Weighted phase-space spaces: definitions

BCGJVY §2.4 (arXiv 2602.05981): the spatial weight `φ₁` (`SpatialWeight`), the regularity
classes `IsPhaseRegular`, `IsRegularFamily`, `IsMacroRegular`, the weighted derivatives
`D_{α,β}` (2.24) (`Background.Dab`), the dissipation norm (2.28), the norms `Y_η`, `Y_{Λ,η}`,
`Y^k_η`, `Y^k_{Λ,η}` and the pairing `⟨·,·⟩_{Y^k_η}` (2.29), and the hydrodynamic norm `Xⁿ_η`
(4.6). Phase-regular functions are Schwartz in `V` (`IsPhaseRegular.schwartzFn`, via
`PhaseEmbedding`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos continuous_bracket)

/-- The spatial weight `φ₁` of BCGJVY Lemma 4.1, through the properties (4.4a) used in the
kinetic framework: `φ₁ ≍ ⟨X⟩`, `|∇φ₁| ≲ 1`, `|D^α_X φ₁| ≲_α φ₁`. -/
structure SpatialWeight where
  /-- The weight `φ₁`. -/
  φ : Vel 3 → ℝ
  /-- `φ` is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- For every `X Y : Vel 3`, if the norm of `X` equals the norm of `Y`, then `φ X` equals `φ Y`.
  -/
  radial : ∀ X Y : Vel 3, ‖X‖ = ‖Y‖ → φ X = φ Y
  /-- There exists `c C : ℝ` such that `c` is positive and for every `X`, `c * bracket X` is
  bounded above by `φ X` and `φ X` is bounded above by `C * bracket X`. -/
  comparable : ∃ c C : ℝ, 0 < c ∧ ∀ X, c * bracket X ≤ φ X ∧ φ X ≤ C * bracket X
  /-- For every `k : ℕ`, there exists `C : ℝ` such that for every `X`, the norm of `iteratedFDeriv
  ℝ k φ X` is bounded above by `C * φ X ^ (1 - (k : ℝ))`. -/
  deriv_le : ∀ k : ℕ, ∃ C : ℝ, ∀ X, ‖iteratedFDeriv ℝ k φ X‖ ≤ C * φ X ^ (1 - (k : ℝ))
  /-- BCGJVY (4.4b), `X·∇log φ₁ = 1 + O(⟨X⟩⁻¹)`, in the form `|X·∇φ − φ| ≤ C`. Needed for
  (C.10): without it, `φ = ⟨X⟩(2 + sin log⟨X⟩)` satisfies the other fields but violates (C.10). -/
  log_deriv : ∃ C : ℝ, ∀ X, |fderiv ℝ φ X X - φ X| ≤ C

/-! ### Norms -/

/-- **The regularity class of the perturbations** at spatial weight `⟨X⟩^η`: smooth, with
`⟨X⟩^{η/2+|α|} ⟨V⟩^m ∂^α_X ∂^β_V g ∈ L²(ℝ⁶)` for all `α, β, m` (all `Yⁿ_η`, `Yⁿ_{Λ,η}` norms are
finite; contains the Schwartz functions). -/
def IsPhaseRegular (η : ℝ) (g : PhaseFn) : Prop :=
  ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => g p.1 p.2) ∧
  ∀ (α β : MI) (m : ℕ), ∫⁻ X, ∫⁻ V,
    ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m * pdXV α β g X V ^ 2) < ⊤

/-- Time-dependent families in the class `IsPhaseRegular η`, with the same bounds for every time
derivative `∂_s^j g`, locally uniformly in `s` (so that the `Y`-norms of all `∂_s^j g(s)` are finite
and differentiable in `s`). Since 2026-11-17 (design fix 3, user decision) all time orders `j`;
formerly `j ≤ 1`, which does not make the moments `F_E(g)` smooth in `s` (counterexample at
`rf_FE_family`), with the stronger class `IsSmoothFamily` as a patch. This is the regularity BCGJVY
Remark 10.3 gives for solutions of (10.1) with data in `⋂ₖ Yᵏ_{η̄}`. -/
def IsRegularFamily (η : ℝ) (g : ℝ → PhaseFn) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => g p.1 p.2.1 p.2.2) ∧
  ∀ (T : ℝ) (α β : MI) (m j : ℕ), ∫⁻ X, ∫⁻ V, ⨆ s ∈ Icc (-T) T,
    ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
      iteratedDeriv j (fun τ => pdXV α β (g τ) X V) s ^ 2) < ⊤

/-- The `j`-th time derivative `∂_s^j F(s)` of a family of phase-space functions (pointwise in
`(X, V)`). -/
def iterDtF (j : ℕ) (F : ℝ → PhaseFn) (s : ℝ) : PhaseFn :=
  fun X V => iteratedDeriv j (fun τ => F τ X V) s


/-- `‖g‖²_{Y_η} = ∫ ⟨X⟩^η ‖g(X, ·)‖²_{L²_V} dX` (2.29a). -/
def YNormSq (η : ℝ) (g : PhaseFn) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (g X V ^ 2)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- `B'` has the same profile and cutoff as `B` (only `R₀` differs); constants in the framework
estimates are uniform over such `B'`. -/
def Sibling (B' : Background) : Prop := B'.P = B.P ∧ B'.χ = B.χ

/-- The weighted derivative `D_{α,β} g = φ₁^{|α|} C̄_s^{|β|} ∂^α_X ∂^β_V g` (2.24). -/
def Dab (s : ℝ) (α β : MI) (g : PhaseFn) : PhaseFn :=
  fun X V => Wt.φ X ^ α.abs * B.Cs s X ^ β.abs * pdXV α β g X V

/-- `Λ = C̄_s^{γ+3} ⟨V̊⟩^{gain}` (5.7). -/
def Lam (s : ℝ) (X V : Vel 3) : ℝ := B.Cs s X ^ (Q.γ + 3) * bracket (B.Vring s X V) ^ Q.gain

/-- The local dissipation norm (2.28) at `(s, X)`: `‖h‖²_σ = C̄_s^{γ+6} ‖h(Ū + C̄_s ·)‖²_{σ,µ}`. -/
def sigmaNormSq (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (B.Cs s X ^ (Q.γ + 6)) * Q.dissNormSq fun W => h (B.Ubar X + B.Cs s X • W)

/-- `‖g‖²_{Y_{Λ,η}} = ∫ ⟨X⟩^η ‖g(X, ·)‖²_σ dX` (2.29a). -/
def YLamNormSq (s η : ℝ) (g : PhaseFn) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * B.sigmaNormSq Q s X (g X)

/-- The coefficient `ν^{|α|+|β|−k} |α|!/α!` of (2.29b). -/
def yCoeff (ν : ℝ) (k : ℕ) (α β : MI) : ℝ :=
  ν ^ ((α.abs + β.abs : ℤ) - k) * ((α.abs.factorial : ℝ) / α.fact)

/-- `‖g‖²_{Y^k_η}` (2.29b). -/
def YkNormSq (s ν : ℝ) (k : ℕ) (η : ℝ) (g : PhaseFn) : ℝ≥0∞ :=
  ∑ p ∈ miPairs k, ENNReal.ofReal (yCoeff ν k p.1 p.2) * YNormSq η (B.Dab Wt s p.1 p.2 g)

/-- `‖g‖²_{Y^k_{Λ,η}}` (2.29b). -/
def YkLamNormSq (s ν : ℝ) (k : ℕ) (η : ℝ) (g : PhaseFn) : ℝ≥0∞ :=
  ∑ p ∈ miPairs k, ENNReal.ofReal (yCoeff ν k p.1 p.2) *
    B.YLamNormSq Q s η (B.Dab Wt s p.1 p.2 g)

/-- `‖g‖_{Y^k_η}`. -/
def YkNorm (s ν : ℝ) (k : ℕ) (η : ℝ) (g : PhaseFn) : ℝ := √(B.YkNormSq Wt s ν k η g).toReal

/-- `‖g‖_{Y^k_{Λ,η}}`. -/
def YkLamNorm (s ν : ℝ) (k : ℕ) (η : ℝ) (g : PhaseFn) : ℝ :=
  √(B.YkLamNormSq Q Wt s ν k η g).toReal

/-- The pairing `⟨f, g⟩_{Y^k_η} = Σ ν^{|α|+|β|−k} |α|!/α! ∬ ⟨X⟩^η D_{α,β}f D_{α,β}g` (2.29b),
(8.3). -/
def YkInner (s ν : ℝ) (k : ℕ) (η : ℝ) (f g : PhaseFn) : ℝ :=
  ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 *
    ∫ X, bracket X ^ η * ∫ V, B.Dab Wt s p.1 p.2 f X V * B.Dab Wt s p.1 p.2 g X V

end Background

/-- `Δᵏ f`. -/
def lapIter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : Vel 3 → F) :
    Vel 3 → F :=
  (fun g : Vel 3 → F => Δ g)^[k] f

/-! ### Iterated Laplacians -/

namespace Background.LapAux

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated Laplacian of `(fun _ : Vel 3 => (0 : F))` at order `k` is given pointwise by `fun
_ => 0`. -/
theorem lapIter_zero (k : ℕ) : lapIter k (fun _ : Vel 3 => (0 : F)) = fun _ => 0 :=
  Function.iterate_fixed (f := fun g : Vel 3 → F => Δ g) InnerProductSpace.laplacian_const k

/-- `Δf = Σᵢ ∂ᵢ∂ᵢ f`. -/
theorem laplacian_eq_sum {f : Vel 3 → F} :
    Δ f = fun x => ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  funext x
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  rfl

/-- If `f` is smooth, then `Δ f` is smooth. -/
theorem contDiff_laplacian {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [laplacian_eq_sum]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl
  exact ContDiff.sum fun i _ => (h2.clm_apply contDiff_const).clm_apply contDiff_const

/-- The iterated Laplacian of `f` at order `k + 1` equals `Δ (lapIter k f)`. -/
theorem lapIter_succ (k : ℕ) (f : Vel 3 → F) : lapIter (k + 1) f = Δ (lapIter k f) :=
  Function.iterate_succ_apply' _ _ _

/-- If `f` is smooth, then the iterated Laplacian of `f` at order `k` is smooth. -/
theorem contDiff_lapIter {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (lapIter k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [lapIter_succ]; exact contDiff_laplacian ih


/-- If `f` is smooth, then the norm of `iteratedFDeriv ℝ j (Δ f) x` is bounded above by `3 *
‖iteratedFDeriv ℝ (j + 2) f x‖`. -/
theorem norm_iteratedFDeriv_laplacian_le {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    (x : Vel 3) :
    ‖iteratedFDeriv ℝ j (Δ f) x‖ ≤ 3 * ‖iteratedFDeriv ℝ (j + 2) f x‖ := by
  rw [laplacian_eq_sum]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i 1)) := fun i => h2.clm_apply contDiff_const
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hi i).clm_apply contDiff_const).contDiffAt.of_le
    (by exact_mod_cast le_top))]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i : Fin 3, ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 2) f x‖ := by
    intro i
    have hs : ‖(EuclideanSpace.single i (1 : ℝ) : Vel 3)‖ = 1 := by simp
    refine (norm_iteratedFDeriv_clm_apply_const (hi i).contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    rw [hs, one_mul]
    refine (norm_iteratedFDeriv_clm_apply_const h2.contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    rw [hs, one_mul, norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_fderiv]
  calc _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ (j + 2) f x‖ := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp

/-- If `f` is smooth, then the norm of `iteratedFDeriv ℝ j (lapIter k f) x` is bounded above by `3
^ k * ‖iteratedFDeriv ℝ (j + 2 * k) f x‖`. -/
theorem norm_iteratedFDeriv_lapIter_le {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (k j : ℕ)
    (x : Vel 3) :
    ‖iteratedFDeriv ℝ j (lapIter k f) x‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ (j + 2 * k) f x‖ := by
  induction k generalizing j with
  | zero => simp [lapIter]
  | succ k ih =>
    rw [lapIter_succ]
    refine (norm_iteratedFDeriv_laplacian_le (contDiff_lapIter hf k) j x).trans ?_
    have h := ih (j + 2)
    rw [show j + 2 + 2 * k = j + 2 * (k + 1) by ring] at h
    rw [pow_succ]; nlinarith [norm_nonneg (iteratedFDeriv ℝ (j + 2 * (k + 1)) f x)]

/-- If `f` is smooth, then the norm of `lapIter k f x` is bounded above by `3 ^ k *
‖iteratedFDeriv ℝ (2 * k) f x‖`. -/
theorem norm_lapIter_le {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : Vel 3) :
    ‖lapIter k f x‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ (2 * k) f x‖ := by
  have h := norm_iteratedFDeriv_lapIter_le hf k 0 x
  rwa [norm_iteratedFDeriv_zero, zero_add] at h

end Background.LapAux

/-- The weighted pairing `Σ_{g = U, P, B} w_g ⟨T g_a, T g_b⟩`, `(w_U, w_P, w_B) = (1, 1, 3/2)`, of
two macro fields after applying the same linear operation `T` to each component. -/
def macroPair (TU : (Vel 3 → Vel 3) → Vel 3 → Vel 3) (TS : (Vel 3 → ℝ) → Vel 3 → ℝ)
    (Wa Wb : MacroField) (X : Vel 3) : ℝ :=
  ⟪TU (fun Y => (Wa Y).1) X, TU (fun Y => (Wb Y).1) X⟫ +
    TS (fun Y => (Wa Y).2.1) X * TS (fun Y => (Wb Y).2.1) X +
    3 / 2 * (TS (fun Y => (Wa Y).2.2) X * TS (fun Y => (Wb Y).2.2) X)

/-- The top-order pairing of (4.6): `Δᵏ` for `n = 2k`, `∇Δᵏ` (summed over directions) for
`n = 2k + 1`. -/
def topPair (n : ℕ) (Wa Wb : MacroField) (X : Vel 3) : ℝ :=
  if Even n then macroPair (lapIter (n / 2)) (lapIter (n / 2)) Wa Wb X
  else ∑ i : Fin 3,
    macroPair (fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1))
      (fun f Y => fderiv ℝ (lapIter (n / 2) f) Y (EuclideanSpace.single i 1)) Wa Wb X

/-- The hydrodynamic inner product `⟨W_a, W_b⟩_{Xⁿ_η}` (4.6), `n ≥ 1`:
`Σ_g w_g ∫ (⟨Dⁿg_a, Dⁿg_b⟩ φ₁^{2n} + ϖ g_a·g_b) ⟨X⟩^η` with `Dⁿ = Δ^{n/2}` or `∇Δ^{(n−1)/2}`.
(For `n = 0`, (4.6) has no `ϖ` term; this formula gives `(1 + ϖ)` times it.)
Local definition, to be identified with part B's `Xⁿ_η`. -/
def XnInner (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (Wa Wb : MacroField) : ℝ :=
  ∫ X, bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n Wa Wb X + ϖ * macroPair id id Wa Wb X)

/-- `‖W‖_{Xⁿ_η}`. -/
def XnNorm (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (W : MacroField) : ℝ :=
  √(XnInner Wt n η ϖ W W)

/-- Smooth macro fields with `⟨X⟩^{η/2+n} ∇ⁿW ∈ L²` for all `n` (finite `Xⁿ_η` norms). -/
def IsMacroRegular (η : ℝ) (W : MacroField) : Prop :=
  ContDiff ℝ ∞ W ∧
    ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * n) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) < ⊤

namespace PhaseCalc

/-- If `p.1.abs + p.2.abs = n`, then the absolute value of `B'.Dab Wt s p.1 p.2 f X V` is bounded
above by `∑ q ∈ miPairs n, if q.1.abs + q.2.abs = n then |B'.Dab Wt s q.1 q.2 f X V| else 0`. -/
theorem abs_Dab_le_sum {B' : Background} {Wt : SpatialWeight} {s : ℝ} {f : PhaseFn}
    {X V : Vel 3} {n : ℕ} {p : MI × MI} (hp : p.1.abs + p.2.abs = n) :
    |B'.Dab Wt s p.1 p.2 f X V| ≤ ∑ q ∈ miPairs n, if q.1.abs + q.2.abs = n then
      |B'.Dab Wt s q.1 q.2 f X V| else 0 := by
  have h := Finset.single_le_sum (f := fun q : MI × MI => if q.1.abs + q.2.abs = n then
      |B'.Dab Wt s q.1 q.2 f X V| else 0) (fun q _ => by positivity)
    (mem_miPairs.2 hp.le)
  simpa [hp] using h

end PhaseCalc

/-! ### Phase-regular functions are Schwartz in `V` -/

/-- **Weighted Sobolev embedding in phase space**: for phase-regular `g` and every `X`, the slice
`g(X, ·)` has rapidly decaying `V`-derivatives (`KineticTheory.Implosion.PhaseEmbedding`). -/
theorem IsPhaseRegular.slice_decay {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (X : Vel 3)
    (k n : ℕ) : ∃ C : ℝ, ∀ V, ‖V‖ ^ k * ‖iteratedFDeriv ℝ n (g X) V‖ ≤ C :=
  PhaseEmbedding.slice_decay (P := fun α β => pdXV α β g) hg.1
    (fun α β X V => by rw [PhaseCalc.pdXV_eq hg.1, PhaseCalc.ddL_eq hg.1]; rfl) hg.2 X k n

/-- Phase-regular functions have weighted derivatives bounded locally uniformly in `X`. -/
theorem IsPhaseRegular.locUnif {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (X₀ : Vel 3)
    (r : ℝ) (m : ℕ) (α β : MI) :
    ∃ C, ∀ X ∈ Metric.ball X₀ r, ∀ V, bracket V ^ m * |pdXV α β g X V| ≤ C :=
  PhaseEmbedding.locUnif_bound (P := fun α β => pdXV α β g) hg.1
    (fun α β X V => by rw [PhaseCalc.pdXV_eq hg.1, PhaseCalc.ddL_eq hg.1]; rfl) hg.2 X₀ r m α β

/-- Phase-regular functions are Schwartz in `V` for each `X` (Sobolev embedding in `(X, V)`). -/
theorem IsPhaseRegular.schwartzFn {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (X : Vel 3) :
    IsSchwartzFn (g X) := by
  have hs : ContDiff ℝ ∞ (g X) := by
    have h : ContDiff ℝ ∞ ((fun p : Vel 3 × Vel 3 => g p.1 p.2) ∘ fun V : Vel 3 => (X, V)) :=
      hg.1.comp (contDiff_const.prodMk contDiff_id)
    exact h
  exact ⟨⟨g X, hs, hg.slice_decay X⟩, rfl⟩

/-! ### Sums of phase-regular functions -/

open PhaseCalc in
/-- The class `IsPhaseRegular η` is closed under addition. -/
theorem isPhaseRegular_add {η : ℝ} {f g : PhaseFn} (hf : IsPhaseRegular η f)
    (hg : IsPhaseRegular η g) : IsPhaseRegular η (fun X V => f X V + g X V) := by
  have hfS : Sm f := hf.1
  have hgS : Sm g := hg.1
  have hS : Sm (fun X V => f X V + g X V) := hfS.add hgS
  refine ⟨hS, fun α β m => ?_⟩
  have e : pdXV α β (fun X V => f X V + g X V) = pdXV α β f + pdXV α β g := by
    rw [show (fun X V => f X V + g X V) = f + g from rfl, pdXV_eq (hfS.add hgS), ddL_add hfS hgS,
      ← pdXV_eq hfS, ← pdXV_eq hgS]
  have hc : ∀ (u : PhaseFn), Sm u → Measurable fun q : Vel 3 × Vel 3 => ENNReal.ofReal
      (2 * (bracket q.1 ^ (η + 2 * (α.abs : ℝ)) * bracket q.2 ^ m * pdXV α β u q.1 q.2 ^ 2)) := by
    intro u hu
    have h2 : Sm (pdXV α β u) := by rw [pdXV_eq hu]; exact hu.ddLs _
    exact (continuous_const.mul ((((continuous_bracket.comp continuous_fst).rpow_const
      fun _ => Or.inl (bracket_pos _).ne').mul
      ((continuous_bracket.comp continuous_snd).pow _)).mul
      (h2.continuous.pow 2))).measurable.ennreal_ofReal
  have hpt : ∀ (X : Vel 3) (V : Vel 3), ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
      bracket V ^ m *
      pdXV α β (fun X V => f X V + g X V) X V ^ 2) ≤
        ENNReal.ofReal (2 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
            pdXV α β f X V ^ 2)) +
        ENNReal.ofReal (2 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
            pdXV α β g X V ^ 2)) := by
    intro X V
    have hw : 0 ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m :=
      mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
        (pow_nonneg (bracket_pos _).le _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), e]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (pdXV α β f X V - pdXV α β g X V)]
  have hf2 := hf.2 α β m
  have hg2 := hg.2 α β m
  have h2 : ∀ (u : PhaseFn), Sm u → ∫⁻ X, ∫⁻ V, ENNReal.ofReal
      (2 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * pdXV α β u X V ^ 2)) =
        2 * ∫⁻ X, ∫⁻ V, ENNReal.ofReal
          (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * pdXV α β u X V ^ 2) := by
    intro u hu
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun X => ?_
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun V => ?_
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
        pdXV α β (fun X V => f X V + g X V) X V ^ 2)
      ≤ ∫⁻ X, ∫⁻ V, (ENNReal.ofReal (2 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
          pdXV α β f X V ^ 2)) + ENNReal.ofReal (2 * (bracket X ^ (η + 2 * (α.abs : ℝ)) *
            bracket V ^ m * pdXV α β g X V ^ 2))) :=
        lintegral_mono fun X => lintegral_mono fun V => hpt X V
    _ = (∫⁻ X, ∫⁻ V, ENNReal.ofReal (2 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
          pdXV α β f X V ^ 2))) + ∫⁻ X, ∫⁻ V, ENNReal.ofReal (2 * (bracket X ^ (η + 2 *
              (α.abs : ℝ)) *
            bracket V ^ m * pdXV α β g X V ^ 2)) := by
        rw [← lintegral_add_left ((hc f hfS).lintegral_prod_right')]
        refine lintegral_congr fun X => ?_
        exact lintegral_add_left ((hc f hfS).comp measurable_prodMk_left) _
    _ < ⊤ := by
        rw [h2 f hfS, h2 g hgS]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hf2,
          ENNReal.mul_lt_top (by simp) hg2⟩

end KineticTheory.Implosion
