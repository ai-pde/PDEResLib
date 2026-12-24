import PDEResLib.KineticTheory.Calculus.PhaseSpace.Symbols
import PDEResLib.KineticTheory.Implosion.Spaces.ProfileBounds

/-!
# The weighted symbol calculus of BCGJVY (instance of `PhaseSpace.IsSymbol`, `d = 3`)

BCGJVY (arXiv 2602.05981), Appendix C. The generic calculus is
`KineticTheory/Calculus/PhaseSpace/Symbols.lean`; here it is instantiated with

* the index family `Idx = Background × ℝ`, `j = (B', s)`, restricted to `SpAux.Adm B`
  (`B'` a sibling of `B`, `s ≥ 0`): **all constants are uniform over siblings and `s ≥ 0`**;
* the **basic scales** `scX Wt = φ₁(X)` in `X` and `scV = C̄_s(X)` in `V` — exactly the weights
  of `D_{α,β}` (2.24) — giving `ImpSym B Wt m f`;
* the **Gaussian scales** `gX Wt = φ₁⟨V̊⟩⁻²`, `gV = C̄_s⟨V̊⟩⁻¹` of (C.21) (needed for `M₁^{±1/2}`,
  `Φᵢ`, … whose derivatives cost powers of `⟨V̊⟩`), giving `GaussSym B Wt m f`;
* the wide scales `(φ₁, C̄_s⟨V̊⟩)` (`scVw`), at which `V̊ᵢ` is a symbol of order `⟨V̊⟩`.

Notation: `vr j X V = V̊`, `jv j X V = ⟨V̊⟩` (for `j = (B', s)`).

## Bridges (the only way estimates leave the calculus)

* `ImpSym.Dab_le`: `|D_{α,β} f| ≤ C m` (`D_{α,β}` absorbs the scale weights);
* `GaussSym.Dab_le`: `|D_{α,β} f| ≤ C ⟨V̊⟩^{|β|+2|α|} m`.

## Building blocks

| lemma | symbol | order | scales |
|---|---|---|---|
| `symX` | any `w(X)` with `‖Dᵏw‖ ≲ F ⟨X⟩^{−k}` | `F` | `(a ≤ φ₁, any b)` |
| `sym_Cs`, `sym_Cs_rpow` | `C̄_s`, `C̄_s^p` | `C̄_s`, `C̄_s^p` | `(a ≤ φ₁, any b)` |
| `sym_Ubar` | `Ūᵢ` | `C̄_s` | `(a ≤ φ₁, any b)` |
| `sym_coordV` | `Vᵢ` | `C̄_s⟨V̊⟩` | wide |
| `sym_Vring_wide`, `sym_Vring`, `gsym_Vring` | `V̊ᵢ` | `⟨V̊⟩` | wide, basic, Gaussian |
| `sym_jv_rpow`, `gsym_jv_rpow` | `⟨V̊⟩^p` | `⟨V̊⟩^p` | basic, Gaussian |
| `dsym_normSq` | `|V̊|²` (log-symbol) | `1` | Gaussian |
| `gsym_expV` | `e^{−(5/6)|V̊|²}` | itself | Gaussian |
| `gsym_M1`, `gsym_sqrtM1`, `gsym_sqrtM1_inv` | `M₁`, `M₁^{±1/2}` | themselves | Gaussian |
| `gsym_normSq`, `gsym_refPoly` | `|V̊|²`, `pᵢ(V̊)` | `⟨V̊⟩²` | Gaussian |
| `gsym_basis` | `Φᵢ` | `⟨V̊⟩² M₁^{1/2}` | Gaussian |

Coefficients of `X` of order `⟨X⟩^{−r}` (`∇C̄_s`, `∂ₗŪₖ`, `∇·Ū`, `E_C`, `E_U`) are in
`Spaces/DerivDM.lean`, section `SymCalc` (`gsym_gradCs`, `gsym_dUbar`, `gsym_div`, `gsym_errorC`,
`gsym_errorU`, from `SpAux.coef_bounds_r`), since they need the closed forms there.

## Uses

`deriv_sqrtM1_le` (C.21), `Dab_basis_le` (bounds on `D_{t,b}Φᵢ`), `deriv_errorForcing_le`,
`deriv_ddMicro_le`, `deriv_dM_le` (C.16), `FmPos_resc_le`, and the coordinate bounds in
`L55Coords` and `CollisionWeightedFrame` are proved with this calculus.

## How to use

To bound `|D_{α,β} F|` for an explicit `F` built from `C̄_s`, `Ū`, `V̊`, `M₁^{1/2}`, coefficient
functions of `X`, …: write `F` (pointwise) as sums/products of the building blocks, combine with
`IsSymbol.mul`/`add`/`const_mul`/`sum`/`rpow`, move the order with `IsSymbol.mono` /
`congr_order`, the function with `IsSymbol.congr`, and conclude with `ImpSym.Dab_le` or
`GaussSym.Dab_le`. Coefficients `c(X)` enter through `symX` (from `iteratedFDeriv` bounds of the
`SymbFam`/`coef_bounds_*` form); basic-scale symbols move to the Gaussian scales with
`IsSymbol.scale_mono` and `scale_basic_to_gauss`.
-/

open Real Set Finset
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos norm_le_bracket one_le_bracket)
open PhaseSpace (IsSymbol IsDSymbol isSymbol_const isSymbol_of_X isSymbol_coordV)

namespace SymCalc

/-- The index family `(B', s)`. -/
abbrev Idx := Background × ℝ

/-- `V̊` at `j = (B', s)`. -/
def vr (j : Idx) (X V : Vel 3) : Vel 3 := j.1.Vring j.2 X V

/-- `⟨V̊⟩` at `j = (B', s)`. -/
def jv (j : Idx) (X V : Vel 3) : ℝ := bracket (vr j X V)

/-- The basic `X`-scale `φ₁`. -/
def scX (Wt : SpatialWeight) : Idx → PhaseFn := fun _ X _ => Wt.φ X

/-- The basic `V`-scale `C̄_s`. -/
def scV : Idx → PhaseFn := fun j X _ => j.1.Cs j.2 X

/-- The wide `V`-scale `C̄_s⟨V̊⟩`. -/
def scVw : Idx → PhaseFn := fun j X V => j.1.Cs j.2 X * jv j X V

/-- The Gaussian `X`-scale `φ₁⟨V̊⟩⁻²` (C.21). -/
def gX (Wt : SpatialWeight) : Idx → PhaseFn := fun j X V => Wt.φ X * (jv j X V)⁻¹ ^ 2

/-- The Gaussian `V`-scale `C̄_s⟨V̊⟩⁻¹` (C.21). -/
def gV : Idx → PhaseFn := fun j X V => j.1.Cs j.2 X * (jv j X V)⁻¹

variable (B : Background) (Wt : SpatialWeight)

/-- `f` is a symbol of order `m` at the basic scales `(φ₁, C̄_s)`, uniformly over siblings and
`s ≥ 0`. -/
abbrev ImpSym (m f : Idx → PhaseFn) : Prop := IsSymbol (Background.SpAux.Adm B) (scX Wt) scV m f

/-- `f` is a symbol of order `m` at the Gaussian scales `(φ₁⟨V̊⟩⁻², C̄_s⟨V̊⟩⁻¹)`. -/
abbrev GaussSym (m f : Idx → PhaseFn) : Prop :=
  IsSymbol (Background.SpAux.Adm B) (gX Wt) gV m f

/-! ### Elementary facts on the scales -/

/-- `1` is bounded above by `jv j X V`. -/
theorem one_le_jv (j : Idx) (X V : Vel 3) : 1 ≤ jv j X V := one_le_bracket _

/-- `jv j X V` is positive. -/
theorem jv_pos (j : Idx) (X V : Vel 3) : 0 < jv j X V := bracket_pos _

/-- `Wt.φ X` is positive. -/
theorem phi_pos (X : Vel 3) : 0 < Wt.φ X := by
  obtain ⟨c, C, C1, hc, -, h⟩ := Background.SpAux.phi_bounds Wt
  exact lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1

/-- `j.1.Cs j.2 X` is positive. -/
theorem Cs_pos' (j : Idx) (X : Vel 3) : 0 < j.1.Cs j.2 X := j.1.Cs_pos j.2 X

/-- The absolute value of `vr j X V i` is bounded above by `jv j X V`. -/
theorem abs_vr_le (j : Idx) (X V : Vel 3) (i : Fin 3) : |vr j X V i| ≤ jv j X V :=
  ((PiLp.norm_apply_le (vr j X V) i).trans (norm_le_bracket _))

/-- `jv j X V ^ 2` equals `1 + ∑ i : Fin 3, vr j X V i ^ 2`. -/
theorem jv_sq (j : Idx) (X V : Vel 3) : jv j X V ^ 2 = 1 + ∑ i : Fin 3, vr j X V i ^ 2 := by
  rw [jv, bracket, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]

/-- `gX Wt j X V` is bounded above by `Wt.φ X`. -/
theorem gX_le (j : Idx) (X V : Vel 3) : gX Wt j X V ≤ Wt.φ X := by
  have h := phi_pos Wt X
  have : (jv j X V)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by have := jv_pos j X V; positivity)
    (inv_le_one_of_one_le₀ (one_le_jv j X V))
  exact mul_le_of_le_one_right h.le this

/-- Basic-scale symbols are Gaussian-scale symbols (the Gaussian scales are smaller). -/
theorem scale_basic_to_gauss {m f : Idx → PhaseFn} (h : ImpSym B Wt m f) :
    GaussSym B Wt m f := by
  refine h.scale_mono le_rfl (fun _ _ X _ => phi_pos Wt X) (fun j _ X _ => Cs_pos' j X)
    (fun j _ X V => ⟨by have := phi_pos Wt X; have := jv_pos j X V; simp only [gX]; positivity,
      by rw [one_mul]; exact gX_le Wt j X V⟩) (fun j _ X V => ⟨?_, ?_⟩)
  · have := Cs_pos' j X; have := jv_pos j X V; simp only [gV]; positivity
  · rw [one_mul]
    exact mul_le_of_le_one_right (Cs_pos' j X).le (inv_le_one_of_one_le₀ (one_le_jv j X V))

/-! ### Bridges to `D_{α,β}` -/

/-- `B'.Dab Wt s α β g X V` equals `Wt.φ X ^ PhaseSpace.mabs α * B'.Cs s X ^ PhaseSpace.mabs β *
PhaseSpace.pdXV α β g X V`. -/
theorem Dab_eq (B' : Background) (s : ℝ) (α β : MI) (g : PhaseFn) (X V : Vel 3) :
    B'.Dab Wt s α β g X V = Wt.φ X ^ PhaseSpace.mabs α * B'.Cs s X ^ PhaseSpace.mabs β *
      PhaseSpace.pdXV α β g X V := by
  rw [Background.Dab, PhaseCalc.pdXV_gen]; rfl

/-- **Bridge (basic scales)**: `|D_{α,β} f| ≤ C m`. -/
theorem ImpSym.Dab_le {B} {Wt} {m f : Idx → PhaseFn} (h : ImpSym B Wt m f) (α β : MI) :
    ∃ C, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s α β (f (B', s)) X V| ≤ C * m (B', s) X V := by
  obtain ⟨C, hC, h⟩ := h.pdXV_le α β
  exact ⟨C, hC, fun B' hB' s hs X V => by rw [Dab_eq]; exact h (B', s) ⟨hB', hs⟩ X V⟩

/-- **Bridge (Gaussian scales)**: `|D_{α,β} f| ≤ C ⟨V̊⟩^{|β|+2|α|} m`. -/
theorem GaussSym.Dab_le {B} {Wt} {m f : Idx → PhaseFn} (h : GaussSym B Wt m f) (α β : MI) :
    ∃ C, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s α β (f (B', s)) X V| ≤
        C * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs) * m (B', s) X V := by
  obtain ⟨C, hC, h⟩ := h.pdXV_le α β
  refine ⟨C, hC, fun B' hB' s hs X V => ?_⟩
  have h1 := h (B', s) ⟨hB', hs⟩ X V
  set J := jv (B', s) X V with hJ
  have hJ0 : 0 < J := jv_pos _ X V
  have e : B'.Dab Wt s α β (f (B', s)) X V = J ^ (β.abs + 2 * α.abs) *
      (gX Wt (B', s) X V ^ PhaseSpace.mabs α * gV (B', s) X V ^ PhaseSpace.mabs β *
        PhaseSpace.pdXV α β (f (B', s)) X V) := by
    rw [Dab_eq]
    simp only [gX, gV, ← hJ, MI.abs, PhaseSpace.mabs, mul_pow, inv_pow, ← pow_mul]
    field_simp
    ring
  have hJp : 0 ≤ J ^ (β.abs + 2 * α.abs) := by positivity
  rw [e, abs_mul, abs_of_nonneg hJp]
  calc J ^ (β.abs + 2 * α.abs) * |_| ≤ J ^ (β.abs + 2 * α.abs) * (C * m (B', s) X V) :=
        mul_le_mul_of_nonneg_left h1 hJp
    _ = _ := by simp only [jv, vr] at hJ; rw [hJ]; ring

/-! ### Functions of `X` -/

/-- **Coefficients of `X`**: `‖Dᵏ w‖ ≤ A_k F ⟨X⟩^{−k}` (the class of BCGJVY App. C, as in
`SpAux.SymbFam`, `coef_bounds_*`) gives a symbol of order `F` at any scales `(a, b)` with
`0 ≤ a ≤ φ₁`. -/
theorem symX {a b : Idx → PhaseFn} (ha : ∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X)
    {w F : Idx → Vel 3 → ℝ} (hw : ∀ j, Background.SpAux.Adm B j → ContDiff ℝ ∞ (w j))
    (hF : ∀ j, Background.SpAux.Adm B j → ∀ X, 0 ≤ F j X)
    (hb : ∀ k : ℕ, ∃ A, ∀ j, Background.SpAux.Adm B j → ∀ X,
      ‖iteratedFDeriv ℝ k (w j) X‖ ≤ A * F j X * (bracket X)⁻¹ ^ k) :
    IsSymbol (Background.SpAux.Adm B) a b (fun j X _ => F j X) (fun j X _ => w j X) := by
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := Background.SpAux.phi_bounds Wt
  refine isSymbol_of_X hw (fun j _ X V => (ha j X V).1) (fun j hj X _ => hF j hj X)
    fun k => ?_
  obtain ⟨A, hA⟩ := hb k
  refine ⟨|A| * |Cφ| ^ k, fun j hj X V => ?_⟩
  have hJ := bracket_pos X
  have haX : a j X V ≤ |Cφ| * bracket X :=
    (ha j X V).2.trans ((hφ X).2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hJ.le))
  have hF0 := hF j hj X
  calc ‖iteratedFDeriv ℝ k (w j) X‖ * a j X V ^ k
      ≤ (|A| * F j X * (bracket X)⁻¹ ^ k) * (|Cφ| * bracket X) ^ k :=
        mul_le_mul ((hA j hj X).trans (by gcongr; exact le_abs_self _))
          (pow_le_pow_left₀ (ha j X V).1 haX k) (pow_nonneg (ha j X V).1 k) (by positivity)
    _ = |A| * |Cφ| ^ k * F j X := by
        rw [mul_pow, inv_pow]; field_simp

/-- Vector-valued coefficients `h(X)` read through a functional `L` (coordinates, matrix entries,
`⟪·, v⟫`, …). -/
theorem symX_clm {a b : Idx → PhaseFn} (ha : ∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : Idx → Vel 3 → F}
    {G : Idx → Vel 3 → ℝ} (hh : ∀ j, Background.SpAux.Adm B j → ContDiff ℝ ∞ (h j))
    (hG : ∀ j, Background.SpAux.Adm B j → ∀ X, 0 ≤ G j X)
    (hb : ∀ k : ℕ, ∃ A, ∀ j, Background.SpAux.Adm B j → ∀ X,
      ‖iteratedFDeriv ℝ k (h j) X‖ ≤ A * G j X * (bracket X)⁻¹ ^ k) (L : F →L[ℝ] ℝ) :
    IsSymbol (Background.SpAux.Adm B) a b (fun j X _ => G j X) (fun j X _ => L (h j X)) :=
  symX B Wt ha (fun j hj => L.contDiff.comp (hh j hj)) hG fun k =>
    let ⟨A, hA⟩ := hb k
    ⟨‖L‖ * A, fun j hj X => ((L.norm_iteratedFDeriv_comp_left (hh j hj).contDiffAt
      (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left (hA j hj X)
        (norm_nonneg L))).trans_eq (by ring)⟩

/-- If `∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X`, then `fun j X _ => j.1.Cs j.2 X` is a symbol of
order `fun j X _ => j.1.Cs j.2 X` at scales `a` and `b`, uniformly on `Background.SpAux.Adm B`. -/
theorem sym_Cs {a b : Idx → PhaseFn} (ha : ∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X) :
    IsSymbol (Background.SpAux.Adm B) a b (fun j X _ => j.1.Cs j.2 X)
      (fun j X _ => j.1.Cs j.2 X) :=
  symX B Wt ha (Background.SpAux.symb_Cs B).1 (fun j _ X => (Cs_pos' j X).le)
    (Background.SpAux.symb_Cs B).2

/-- `C̄_s^p` is a symbol of order `C̄_s^p`. -/
theorem sym_Cs_rpow {a b : Idx → PhaseFn} (ha : ∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X)
    (p : ℝ) : IsSymbol (Background.SpAux.Adm B) a b (fun j X _ => j.1.Cs j.2 X ^ p)
      (fun j X _ => j.1.Cs j.2 X ^ p) :=
  (sym_Cs B Wt ha).rpow (fun j _ X _ => Cs_pos' j X) p

/-- `Ūᵢ` is a symbol of order `C̄_s` ((3.1a) and `C̄_s ≳ ⟨X⟩^{−r+1}`). -/
theorem sym_Ubar {a b : Idx → PhaseFn} (ha : ∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X)
    (i : Fin 3) : IsSymbol (Background.SpAux.Adm B) a b (fun j X _ => j.1.Cs j.2 X)
      (fun j X _ => j.1.Ubar X i) := by
  obtain ⟨c, Kc, hc, -, hCb⟩ := Background.SpAux.Cs_bounds B
  have hL : ‖(EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact PiLp.norm_apply_le v i
  refine symX B Wt ha (w := fun j X => j.1.Ubar X i)
    (fun j _ => (contDiff_apply ℝ (fun _ => ℝ) i).comp (PiLp.contDiff_ofLp.comp j.1.contDiff_Ubar))
    (fun j _ X => (Cs_pos' j X).le) fun k => ?_
  obtain ⟨K, hK⟩ := B.P.vel_decay k
  refine ⟨|K| / c, fun j hj X => ?_⟩
  have hU : j.1.Ubar = FluidEquations.CompressibleEuler.Implosion.velField B.P.U := by
    funext Y
    simp [Background.Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel,
      hj.1.1]
  have hJ := bracket_pos X
  have h1 : ‖iteratedFDeriv ℝ k (fun Y => j.1.Ubar Y i) X‖ ≤ ‖iteratedFDeriv ℝ k j.1.Ubar X‖ := by
    have := (EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
      (f := j.1.Ubar) (x := X) (n := k) j.1.contDiff_Ubar.contDiffAt
      (by exact_mod_cast le_top)
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h2 := (hCb j.1 hj.1 j.2 X).1
  have e : bracket X ^ (-B.P.r + 1 - k) = bracket X ^ (-B.r + 1) * (bracket X)⁻¹ ^ k := by
    rw [Real.rpow_sub hJ, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  calc ‖iteratedFDeriv ℝ k (fun Y => j.1.Ubar Y i) X‖ ≤ K * bracket X ^ (-B.P.r + 1 - k) := by
        rw [hU] at h1 ⊢; exact h1.trans (hK X)
    _ ≤ |K| * (bracket X ^ (-B.r + 1) * (bracket X)⁻¹ ^ k) := by
        rw [e]; exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * (j.1.Cs j.2 X / c * (bracket X)⁻¹ ^ k) := by
        gcongr; rw [le_div_iff₀ hc]; linarith
    _ = |K| / c * j.1.Cs j.2 X * (bracket X)⁻¹ ^ k := by ring

/-! ### The velocity variables -/

/-- `Vᵢ` is a symbol of order `C̄_s⟨V̊⟩` at the wide scales. -/
theorem sym_coordV (i : Fin 3) : IsSymbol (Background.SpAux.Adm B) (scX Wt) scVw
    (fun j X V => j.1.Cs j.2 X * jv j X V) (fun _ _ V => V i) := by
  obtain ⟨K, hK, hV⟩ := Background.SpAux.norm_V_le B
  refine isSymbol_coordV i (fun j _ X V => (mul_pos (Cs_pos' j X) (jv_pos j X V)).le)
    (C := K + 1) (by positivity) (fun j hj X V => ?_) (fun j _ X V => ?_)
  · have h := (PiLp.norm_apply_le V i).trans (hV j.1 hj.1 j.2 X V)
    rw [Real.norm_eq_abs] at h
    have : 0 ≤ j.1.Cs j.2 X * jv j X V := (mul_pos (Cs_pos' j X) (jv_pos j X V)).le
    simp only [jv, vr] at this ⊢
    nlinarith
  · have : 0 ≤ j.1.Cs j.2 X * jv j X V := (mul_pos (Cs_pos' j X) (jv_pos j X V)).le
    simp only [scVw]; nlinarith

/-- `vr j X V i` equals `(j.1.Cs j.2 X)⁻¹ * V i - (j.1.Cs j.2 X)⁻¹ * j.1.Ubar X i`. -/
theorem vr_apply (j : Idx) (X V : Vel 3) (i : Fin 3) :
    vr j X V i = (j.1.Cs j.2 X)⁻¹ * V i - (j.1.Cs j.2 X)⁻¹ * j.1.Ubar X i := by
  simp [vr, Background.Vring, mul_sub]

/-- **`V̊ᵢ` is a symbol of order `⟨V̊⟩` at the wide scales `(φ₁, C̄_s⟨V̊⟩)`.** -/
theorem sym_Vring_wide (i : Fin 3) : IsSymbol (Background.SpAux.Adm B) (scX Wt) scVw jv
    (fun j X V => vr j X V i) := by
  have ha : ∀ j X V, 0 ≤ scX Wt j X V ∧ scX Wt j X V ≤ Wt.φ X :=
    fun _ X _ => ⟨(phi_pos Wt X).le, le_rfl⟩
  have hi := (sym_Cs B Wt (b := scVw) ha).inv fun j _ X _ => Cs_pos' j X
  have h1 := (hi.mul (sym_coordV B Wt i)).mono (m' := jv) zero_le_one fun j _ X V => by
    have := Cs_pos' j X; rw [one_mul, ← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]
  have h2 := (hi.mul (sym_Ubar B Wt ha i)).mono (m' := jv) zero_le_one fun j _ X V => by
    have := Cs_pos' j X; rw [one_mul, inv_mul_cancel₀ this.ne']; exact one_le_jv j X V
  exact (h1.sub h2).congr fun j _ X V => (vr_apply j X V i).symm

/-- `V̊ᵢ` is a symbol of order `⟨V̊⟩` at the basic scales. -/
theorem sym_Vring (i : Fin 3) : ImpSym B Wt jv (fun j X V => vr j X V i) :=
  (sym_Vring_wide B Wt i).scale_mono le_rfl (fun _ _ X _ => phi_pos Wt X)
    (fun j _ X V => mul_pos (Cs_pos' j X) (jv_pos j X V))
    (fun _ _ X _ => ⟨(phi_pos Wt X).le, by simp [scX]⟩)
    (fun j _ X V => ⟨(Cs_pos' j X).le, by
      simp only [scV, scVw, one_mul]
      exact le_mul_of_one_le_right (Cs_pos' j X).le (one_le_jv j X V)⟩)

/-- `V̊ᵢ` is a symbol of order `⟨V̊⟩` at the Gaussian scales. -/
theorem gsym_Vring (i : Fin 3) : GaussSym B Wt jv (fun j X V => vr j X V i) :=
  scale_basic_to_gauss B Wt (sym_Vring B Wt i)

/-- `⟨V̊⟩^p` from symbols `V̊ᵢ` of order `⟨V̊⟩` (at any scales). -/
theorem sym_jv_rpow_of {a b : Idx → PhaseFn}
    (hV : ∀ i, IsSymbol (Background.SpAux.Adm B) a b jv (fun j X V => vr j X V i)) (p : ℝ) :
    IsSymbol (Background.SpAux.Adm B) a b (fun j X V => jv j X V ^ p)
      (fun j X V => jv j X V ^ p) := by
  have h1 : IsSymbol (Background.SpAux.Adm B) a b (fun j X V => jv j X V ^ 2)
      (fun _ _ _ => 1) := (isSymbol_const 1).mono zero_le_one fun j _ X V => by
    rw [one_mul]; exact one_le_pow₀ (one_le_jv j X V)
  have h2 := IsSymbol.sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    ((hV i).mul (hV i)).congr_order (m' := fun j X V => jv j X V ^ 2) fun _ _ _ _ => (sq _).symm
  have h3 := ((h1.add h2).congr fun j _ X V => by
    rw [jv_sq]; simp only [sq]).rpow (fun j _ X V => pow_pos (jv_pos j X V) 2) (p / 2)
  refine (h3.congr fun j _ X V => ?_).congr_order fun j _ X V => ?_ <;>
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (jv_pos j X V).le]; ring_nf

/-- The normalized velocity bracket to power `p` is an implosion symbol with that same bracket
power as its order. -/
theorem sym_jv_rpow (p : ℝ) : ImpSym B Wt (fun j X V => jv j X V ^ p)
    (fun j X V => jv j X V ^ p) := sym_jv_rpow_of B (sym_Vring B Wt) p

/-- The normalized velocity bracket to power `p` is a Gaussian-scale symbol of the corresponding
order. -/
theorem gsym_jv_rpow (p : ℝ) : GaussSym B Wt (fun j X V => jv j X V ^ p)
    (fun j X V => jv j X V ^ p) := sym_jv_rpow_of B (gsym_Vring B Wt) p

/-! ### The Gaussian `M₁` -/

/-- `gX Wt j X V` is nonnegative. -/
theorem gX_nonneg (j : Idx) (X V : Vel 3) : 0 ≤ gX Wt j X V := by
  have := jv_pos j X V; have := phi_pos Wt X; simp only [gX]; positivity

/-- `gV j X V` is nonnegative. -/
theorem gV_nonneg (j : Idx) (X V : Vel 3) : 0 ≤ gV j X V := by
  have := jv_pos j X V; have := Cs_pos' j X; simp only [gV]; positivity

/-- `gV j X V` equals `(jv j X V)⁻¹ ^ 2 * scVw j X V`. -/
theorem gV_eq (j : Idx) (X V : Vel 3) : gV j X V = (jv j X V)⁻¹ ^ 2 * scVw j X V := by
  have := jv_pos j X V; simp only [gV, scVw]; field_simp

/-- `|V̊|²` is a log-symbol of order `1` at the Gaussian scales: each `V̊ᵢ` gains `⟨V̊⟩⁻²`
from the wide to the Gaussian scales (`IsDSymbol.scale_gain`), and the product rule. -/
theorem dsym_normSq : IsDSymbol (Background.SpAux.Adm B) (gX Wt) gV (fun _ _ _ => 1)
    (fun j X V => ∑ i : Fin 3, vr j X V i ^ 2) := by
  have hg : ∀ i, IsDSymbol (Background.SpAux.Adm B) (gX Wt) gV
      (fun j X V => (jv j X V)⁻¹ ^ 2 * jv j X V) (fun j X V => vr j X V i) := fun i =>
    (sym_Vring_wide B Wt i).toD.scale_gain (fun _ _ X _ => phi_pos Wt X)
      (fun j _ X V => mul_pos (Cs_pos' j X) (jv_pos j X V))
      (fun j _ X V => ⟨by have := jv_pos j X V; positivity,
        pow_le_one₀ (by have := jv_pos j X V; positivity)
          (inv_le_one_of_one_le₀ (one_le_jv j X V))⟩)
      (fun j _ X V => ⟨gX_nonneg Wt j X V, by simp only [gX, scX]; rw [mul_comm]⟩)
      (fun j _ X V => ⟨gV_nonneg j X V, le_of_eq (gV_eq j X V)⟩)
  refine IsDSymbol.sum Finset.univ fun i _ => ?_
  have hm := (hg i).mul (hg i) zero_le_one (fun j _ X V => by rw [one_mul]; exact abs_vr_le j X V i)
    (fun j _ X V => by rw [one_mul]; exact abs_vr_le j X V i)
    (fun j _ X V => by have := jv_pos j X V; positivity)
    (fun j _ X V => by have := jv_pos j X V; positivity)
    (fun j _ X V => (jv_pos j X V).le) (fun j _ X V => (jv_pos j X V).le)
  refine (hm.mono (C := 3) (by norm_num) fun j _ X V => ?_).congr fun j _ X V => (sq _).symm
  have h1 := one_le_jv j X V
  have h0 := jv_pos j X V
  have e : (jv j X V)⁻¹ ^ 2 * jv j X V = (jv j X V)⁻¹ := by field_simp
  rw [e, mul_one]
  have : (jv j X V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have : (jv j X V)⁻¹ * (jv j X V)⁻¹ ≤ 1 := mul_le_one₀ this (by positivity) this
  have : jv j X V * (jv j X V)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  linarith

/-- `e^{−(5/6)|V̊|²}` is a symbol of order itself at the Gaussian scales. -/
theorem gsym_expV : GaussSym B Wt (fun j X V => Real.exp (-(5 / 6) * ‖vr j X V‖ ^ 2))
    (fun j X V => Real.exp (-(5 / 6) * ‖vr j X V‖ ^ 2)) := by
  have h := (dsym_normSq B Wt).const_mul (-(5 / 6))
  refine (h.exp.congr fun j _ X V => ?_).congr_order fun j _ X V => ?_ <;>
  · rw [EuclideanSpace.real_norm_sq_eq]

/-- `mu v` equals `Background.muConst * Real.exp (-(5 / 6) * ‖v‖ ^ 2)`. -/
theorem mu_eq_exp (v : Vel 3) : mu v = Background.muConst * Real.exp (-(5 / 6) * ‖v‖ ^ 2) := by
  unfold mu maxwellian Background.muConst
  simp only [sub_zero, one_mul]
  congr 2
  ring

/-- `j.1.M1 j.2 X V` equals `Background.muConst * (j.1.Cs j.2 X ^ (-3 : ℝ) * Real.exp (-(5 / 6) *
‖vr j X V‖ ^ 2))`. -/
theorem M1_eq_exp (j : Idx) (X V : Vel 3) : j.1.M1 j.2 X V = Background.muConst *
    (j.1.Cs j.2 X ^ (-3 : ℝ) * Real.exp (-(5 / 6) * ‖vr j X V‖ ^ 2)) := by
  rw [Background.M1_eq_mu, mu_eq_exp, Real.rpow_neg (Cs_pos' j X).le, inv_pow]
  simp only [vr]; norm_num; ring

/-- `Background.muConst` is positive. -/
theorem muConst_pos : 0 < Background.muConst := by unfold Background.muConst; positivity

/-- `M₁` is a symbol of order `M₁` at the Gaussian scales. -/
theorem gsym_M1 : GaussSym B Wt (fun j X V => j.1.M1 j.2 X V) (fun j X V => j.1.M1 j.2 X V) := by
  have ha : ∀ j X V, 0 ≤ gX Wt j X V ∧ gX Wt j X V ≤ Wt.φ X := fun j X V =>
    ⟨by have := phi_pos Wt X; have := jv_pos j X V; simp only [gX]; positivity, gX_le Wt j X V⟩
  have h := (((sym_Cs_rpow B Wt (b := gV) ha (-3)).mul (gsym_expV B Wt)).const_mul
    Background.muConst).congr fun j _ X V => (M1_eq_exp j X V).symm
  refine h.mono (C := Background.muConst⁻¹) (inv_nonneg.2 muConst_pos.le) fun j _ X V => ?_
  rw [M1_eq_exp, ← mul_assoc, inv_mul_cancel₀ muConst_pos.ne', one_mul]

/-- The square root of the local Maxwellian satisfies the Gaussian-scale symbol estimates. -/
theorem gsym_sqrtM1 : GaussSym B Wt (fun j X V => √(j.1.M1 j.2 X V))
    (fun j X V => √(j.1.M1 j.2 X V)) :=
  (gsym_M1 B Wt).sqrt fun j _ X V => j.1.M1_pos j.2 X V

/-- The inverse square root of the local Maxwellian satisfies the Gaussian-scale symbol estimates.
-/
theorem gsym_sqrtM1_inv : GaussSym B Wt (fun j X V => (√(j.1.M1 j.2 X V))⁻¹)
    (fun j X V => (√(j.1.M1 j.2 X V))⁻¹) :=
  (gsym_sqrtM1 B Wt).inv fun j _ X V => Real.sqrt_pos.2 (j.1.M1_pos j.2 X V)

/-- For every `j X V`, `gX Wt j X V` is nonnegative and `gX Wt j X V` is bounded above by `Wt.φ
X`. -/
theorem gX_adm : ∀ j X V, 0 ≤ gX Wt j X V ∧ gX Wt j X V ≤ Wt.φ X :=
  fun j X V => ⟨gX_nonneg Wt j X V, gX_le Wt j X V⟩

/-- `⟪v, A w⟫` expands as the sum `∑ k : Fin 3, ∑ l : Fin 3, v k * A (EuclideanSpace.single l 1) k
* w l`. -/
theorem inner_apply_sum (A : Vel 3 →L[ℝ] Vel 3) (v w : Vel 3) :
    ⟪v, A w⟫ = ∑ k : Fin 3, ∑ l : Fin 3, v k * A (EuclideanSpace.single l 1) k * w l := by
  have hA : A w = ∑ l : Fin 3, w l • A (EuclideanSpace.single l 1) := by
    conv_lhs => rw [PhaseSpace.vel_eq_sum w]
    simp only [map_sum, map_smul]
  rw [hA]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

/-! ### The basis `Φᵢ` -/

/-- The unit function satisfies Gaussian symbol bounds with the indicated velocity bracket weight.
-/
theorem gsym_one_le (p : ℕ) : GaussSym B Wt (fun j X V => jv j X V ^ p) (fun _ _ _ => 1) :=
  (isSymbol_const 1).mono zero_le_one fun j _ X V => by
    rw [one_mul]; exact one_le_pow₀ (one_le_jv j X V)

/-- The squared normalized relative velocity satisfies Gaussian symbol bounds of quadratic
velocity order. -/
theorem gsym_Vring_sq (i : Fin 3) : GaussSym B Wt (fun j X V => jv j X V ^ 2)
    (fun j X V => vr j X V i) :=
  (gsym_Vring B Wt i).mono zero_le_one fun j _ X V => by
    rw [one_mul]; nlinarith [one_le_jv j X V]

/-- `|V̊|²` from symbols `V̊ᵢ` of order `⟨V̊⟩` (at any scales). -/
theorem sym_normSq_of {a b : Idx → PhaseFn}
    (hV : ∀ i, IsSymbol (Background.SpAux.Adm B) a b jv (fun j X V => vr j X V i)) :
    IsSymbol (Background.SpAux.Adm B) a b (fun j X V => jv j X V ^ 2)
      (fun j X V => ‖vr j X V‖ ^ 2) :=
  (IsSymbol.sum Finset.univ fun i (_ : i ∈ Finset.univ) => ((hV i).mul (hV i)).congr_order
    (m' := fun j X V => jv j X V ^ 2) fun _ _ _ _ => (sq _).symm).congr fun j _ X V => by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [sq]

/-- `|V̊|²` is a symbol of order `⟨V̊⟩²`. -/
theorem gsym_normSq : GaussSym B Wt (fun j X V => jv j X V ^ 2) (fun j X V => ‖vr j X V‖ ^ 2) :=
  sym_normSq_of B (gsym_Vring B Wt)

/-- The polynomials `pᵢ(V̊)` of the basis (2.20) are symbols of order `⟨V̊⟩²`. -/
theorem gsym_refPoly (i : Fin 5) : GaussSym B Wt (fun j X V => jv j X V ^ 2)
    (fun j X V => refPoly i (vr j X V)) := by
  fin_cases i
  · exact gsym_one_le B Wt 2
  · exact (gsym_Vring_sq B Wt 0).const_mul _
  · exact (gsym_Vring_sq B Wt 1).const_mul _
  · exact (gsym_Vring_sq B Wt 2).const_mul _
  · refine ((((gsym_normSq B Wt).const_mul kappa).sub ((gsym_one_le B Wt 2).const_mul 3)).const_mul
      (√6)⁻¹).congr fun j _ X V => ?_
    simp only [refPoly]; ring

/-- `Φᵢ = pᵢ(V̊) M₁^{1/2}` is a symbol of order `⟨V̊⟩² M₁^{1/2}` at the Gaussian scales. -/
theorem gsym_basis (i : Fin 5) : GaussSym B Wt (fun j X V => jv j X V ^ 2 * √(j.1.M1 j.2 X V))
    (fun j => j.1.basis i j.2) :=
  (gsym_refPoly B Wt i).mul (gsym_sqrtM1 B Wt)

/-! ### Demonstrations -/

end SymCalc

end KineticTheory.Implosion
