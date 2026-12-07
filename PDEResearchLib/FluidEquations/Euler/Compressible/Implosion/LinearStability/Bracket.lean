import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.Profile
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Derivative bounds for `⟨X⟩^s` and `log⟨X⟩` on `ℝ³`

* `norm_iteratedFDeriv_gpow_le`: `‖Dʲ (1 + |x|²)^s‖ ≲_{j,s} (1 + |x|²)^{s − j/2}` (symbol
  estimates);
* `norm_iteratedFDeriv_log_le`: `‖Dʲ log(1 + |x|²)‖ ≲ⱼ (1 + |x|²)^{−j/2}` for `j ≥ 1`;
* `norm_iteratedFDeriv_clm_le`: for a continuous linear map `L`,
  `‖Dᵐ L(x)‖ ≤ ‖L‖ (1 + |x|²)^{(1−m)/2}`;
* `Symb.SymbAt`: pointwise symbol bounds `‖Dⁱf(X)‖ ≤ Kᵢ A ⟨X⟩^{−i}` (all `i`), with the calculus
  rules `SymbAt.smul` (Leibniz), `.add`, `.neg`, `.const_smul`, `.clm_comp`, `.fderiv`, `.inv`
  (Faà di Bruno for `1/h`, `h ≥ c > 0`), `Symb.exists_symb_bracket` (`⟨X⟩` has order `1`) and
  `Symb.exists_symb_of_eq_const` (smooth, constant off a ball: order `0`).

These verify the weight hypotheses of the K5 theorems for `W = ⟨X⟩^η` (`K5Bridge.lean`).
Proof: induction on `j` with the Leibniz rule (`norm_iteratedFDeriv_smul_le`), using
`D(1 + |x|²)^s = (1 + |x|²)^{s−1} · 2s⟨x, ·⟩`.
-/

open Real
open PDEResLib (bracket bracket_pos bracket_rpow_sub_nat one_le_bracket)

open scoped ContDiff Nat

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

/-- `g(x) = 1 + |x|²`. -/
def gsq (x : R3) : ℝ := 1 + ‖x‖ ^ 2

/-- `gsq x` is positive. -/
theorem gsq_pos (x : R3) : 0 < gsq x := by unfold gsq; positivity

/-- `1` is bounded above by `gsq x`. -/
theorem one_le_gsq (x : R3) : 1 ≤ gsq x := by unfold gsq; nlinarith [norm_nonneg x]

/-- `gsq` is smooth. -/
theorem contDiff_gsq : ContDiff ℝ ∞ gsq := contDiff_const.add (contDiff_norm_sq ℝ)

/-- The map `fun x => gsq x ^ s` is smooth. -/
theorem contDiff_gsq_rpow (s : ℝ) : ContDiff ℝ ∞ fun x => gsq x ^ s :=
  contDiff_gsq.rpow_const_of_ne fun x => (gsq_pos x).ne'

/-- The norm of `x` is bounded above by `gsq x ^ ((1 : ℝ) / 2)`. -/
theorem norm_le_gsq_rpow (x : R3) : ‖x‖ ≤ gsq x ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by unfold gsq; linarith)

/-- Iterated derivatives of a continuous linear map. -/
theorem norm_iteratedFDeriv_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : R3 →L[ℝ] F) (m : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ m L x‖ ≤ ‖L‖ * gsq x ^ ((1 - (m : ℝ)) / 2) := by
  rcases m with _ | _ | m
  · rw [norm_iteratedFDeriv_zero]
    simp only [CharP.cast_eq_zero, sub_zero]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (norm_le_gsq_rpow x) (norm_nonneg _))
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    simp
  · have h : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, h, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (gsq_pos x) _).le

/-- The Fréchet derivative of `fun x => gsq x ^ s` is given pointwise by `fun x => gsq x ^ (s - 1)
• ((2 * s) • innerSL ℝ x)`. -/
theorem fderiv_gsq_rpow (s : ℝ) :
    fderiv ℝ (fun x => gsq x ^ s) = fun x => gsq x ^ (s - 1) • ((2 * s) • innerSL ℝ x) := by
  funext x
  have h1 : HasFDerivAt gsq (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h3 := h1.rpow_const (p := s) (Or.inl (gsq_pos x).ne')
  rw [h3.fderiv]
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul]
  push_cast
  ring

/-- **Symbol estimate** for `(1 + |x|²)^s`. -/
theorem norm_iteratedFDeriv_gpow_le (j : ℕ) :
    ∀ s : ℝ, ∃ C : ℝ, ∀ x : R3,
      ‖iteratedFDeriv ℝ j (fun x => gsq x ^ s) x‖ ≤ C * gsq x ^ (s - j / 2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro s
    rcases j with _ | j
    · refine ⟨1, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (gsq_pos x) _)]
      simp
    · have hC : ∀ i ∈ Finset.range (j + 1), ∃ C : ℝ, ∀ x : R3,
          ‖iteratedFDeriv ℝ i (fun x => gsq x ^ (s - 1)) x‖ ≤ C * gsq x ^ (s - 1 - i / 2) :=
        fun i hi => ih i (by simp at hi; omega) (s - 1)
      choose! C hC using hC
      refine ⟨∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * |C i| * ‖(2 * s) • innerSL ℝ (E := R3)‖,
        fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, fderiv_gsq_rpow]
      have hL : ContDiff ℝ ∞ fun y : R3 => (2 * s) • innerSL ℝ y :=
        ((2 * s) • innerSL ℝ (E := R3)).contDiff
      refine (norm_iteratedFDeriv_smul_le (contDiff_gsq_rpow (s - 1)) hL x
        (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := by simp at hi; omega
      have h1 := hC i hi x
      have h2 := norm_iteratedFDeriv_clm_le ((2 * s) • innerSL ℝ (E := R3)) (j - i) x
      have hg := gsq_pos x
      have hexp : gsq x ^ (s - 1 - i / 2) * gsq x ^ ((1 - ((j - i : ℕ) : ℝ)) / 2) =
          gsq x ^ (s - ((j + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hg]
        congr 1
        rw [Nat.cast_sub hij]
        push_cast
        ring
      have hp1 : 0 ≤ gsq x ^ (s - 1 - i / 2) := (Real.rpow_pos_of_pos hg _).le
      have hp2 : 0 ≤ gsq x ^ ((1 - ((j - i : ℕ) : ℝ)) / 2) := (Real.rpow_pos_of_pos hg _).le
      have hch : (0 : ℝ) ≤ j.choose i := Nat.cast_nonneg _
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => gsq x ^ (s - 1)) x‖ *
            ‖iteratedFDeriv ℝ (j - i) (fun y : R3 => (2 * s) • innerSL ℝ y) x‖
          ≤ (j.choose i : ℝ) * (|C i| * gsq x ^ (s - 1 - i / 2)) *
            (‖(2 * s) • innerSL ℝ (E := R3)‖ * gsq x ^ ((1 - ((j - i : ℕ) : ℝ)) / 2)) := by
            gcongr
            · exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp1)
            · exact h2
        _ = (j.choose i : ℝ) * |C i| * ‖(2 * s) • innerSL ℝ (E := R3)‖ *
            gsq x ^ (s - ((j + 1 : ℕ) : ℝ) / 2) := by rw [← hexp]; ring

/-- **Derivatives of `log(1 + |x|²)`**: `‖Dʲ log g‖ ≲ⱼ g^{−j/2}` for `j ≥ 1`. -/
theorem norm_iteratedFDeriv_log_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ j (fun x => Real.log (gsq x)) x‖ ≤
      C * gsq x ^ (-((j : ℝ) / 2)) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd : fderiv ℝ (fun x => Real.log (gsq x)) =
      fun x => gsq x ^ (-1 : ℝ) • (2 • innerSL ℝ x) := by
    funext x
    have h1 : HasFDerivAt gsq (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
    rw [(h1.log (gsq_pos x).ne').fderiv, Real.rpow_neg_one]
  have hC : ∀ i ∈ Finset.range (j + 1), ∃ C : ℝ, ∀ x : R3,
      ‖iteratedFDeriv ℝ i (fun x => gsq x ^ (-1 : ℝ)) x‖ ≤ C * gsq x ^ (-1 - (i : ℝ) / 2) :=
    fun i _ => norm_iteratedFDeriv_gpow_le i (-1)
  choose! C hC using hC
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |C i| * ‖(2 : ℕ) • innerSL ℝ (E := R3)‖,
    fun x => ?_⟩
  rw [← norm_iteratedFDeriv_fderiv, hd]
  have hL : ContDiff ℝ ∞ fun y : R3 => (2 : ℕ) • innerSL ℝ y :=
    ((2 : ℕ) • innerSL ℝ (E := R3)).contDiff
  refine (norm_iteratedFDeriv_smul_le (contDiff_gsq_rpow (-1)) hL x
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := by simp at hi; omega
  have h1 := hC i hi x
  have h2 := norm_iteratedFDeriv_clm_le ((2 : ℕ) • innerSL ℝ (E := R3)) (j - i) x
  have hg := gsq_pos x
  have hexp : gsq x ^ (-1 - (i : ℝ) / 2) * gsq x ^ ((1 - ((j - i : ℕ) : ℝ)) / 2) =
      gsq x ^ (-(((j + 1 : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add hg]
    congr 1
    rw [Nat.cast_sub hij]
    push_cast
    ring
  have hp1 : 0 ≤ gsq x ^ (-1 - (i : ℝ) / 2) := (Real.rpow_pos_of_pos hg _).le
  have hch : (0 : ℝ) ≤ j.choose i := Nat.cast_nonneg _
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => gsq x ^ (-1 : ℝ)) x‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun y : R3 => (2 : ℕ) • innerSL ℝ y) x‖
      ≤ (j.choose i : ℝ) * (|C i| * gsq x ^ (-1 - (i : ℝ) / 2)) *
        (‖(2 : ℕ) • innerSL ℝ (E := R3)‖ * gsq x ^ ((1 - ((j - i : ℕ) : ℝ)) / 2)) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp1)
        · exact h2
    _ = (j.choose i : ℝ) * |C i| * ‖(2 : ℕ) • innerSL ℝ (E := R3)‖ *
        gsq x ^ (-(((j + 1 : ℕ) : ℝ) / 2)) := by rw [← hexp]; ring

/-! ### Pointwise symbol calculus -/

namespace Symb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(bracket X)⁻¹ ^ i` is nonnegative. -/
theorem rho_nonneg (X : R3) (i : ℕ) : 0 ≤ (bracket X)⁻¹ ^ i := by
  have := bracket_pos X; positivity

/-- `(bracket X)⁻¹ ^ i` is bounded above by `1`. -/
theorem rho_le_one (X : R3) (i : ℕ) : (bracket X)⁻¹ ^ i ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 (bracket_pos X).le) (inv_le_one_of_one_le₀ (one_le_bracket X))

/-- **Pointwise symbol bound** at `X`: `‖Dⁱf(X)‖ ≤ Kᵢ A ⟨X⟩^{−i}` for all `i`. -/
def SymbAt (f : R3 → F) (K : ℕ → ℝ) (A : ℝ) (X : R3) : Prop :=
  ∀ i : ℕ, ‖iteratedFDeriv ℝ i f X‖ ≤ K i * A * (bracket X)⁻¹ ^ i

/-- The Leibniz constants. -/
def leib (K L : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i * L (n - i)

/-- Leibniz-type bounds give symbol bounds. -/
theorem symbAt_leib_of_norm_iteratedFDeriv_le {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F' : R3 → F} {f : R3 → G} {g : R3 → H}
    {K L : ℕ → ℝ} {A B : ℝ} {X : R3}
    (hL : ∀ n : ℕ, ‖iteratedFDeriv ℝ n F' X‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f X‖ * ‖iteratedFDeriv ℝ (n - i) g X‖)
    (h1 : SymbAt f K A X) (h2 : SymbAt g L B X) : SymbAt F' (leib K L) (A * B) X := by
  intro n
  refine (hL n).trans ?_
  rw [leib, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := by simp at hi; omega
  have e : (bracket X)⁻¹ ^ n = (bracket X)⁻¹ ^ i * (bracket X)⁻¹ ^ (n - i) := by
    rw [← pow_add]; congr 1; omega
  have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f X‖ * ‖iteratedFDeriv ℝ (n - i) g X‖
      ≤ (n.choose i : ℝ) * (K i * A * (bracket X)⁻¹ ^ i) *
          (L (n - i) * B * (bracket X)⁻¹ ^ (n - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h1 i) hch) (h2 (n - i)) (norm_nonneg _)
          (mul_nonneg hch ((norm_nonneg _).trans (h1 i)))
    _ = (n.choose i : ℝ) * K i * L (n - i) * (A * B) * (bracket X)⁻¹ ^ n := by rw [e]; ring

/-- Pointwise scalar multiplication combines symbol bounds by multiplying their amplitudes and
taking the Leibniz convolution of their derivative constants. -/
theorem SymbAt.smul {f : R3 → ℝ} {g : R3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K L : ℕ → ℝ} {A B : ℝ} {X : R3} (h1 : SymbAt f K A X) (h2 : SymbAt g L B X) :
    SymbAt (fun y => f y • g y) (leib K L) (A * B) X :=
  symbAt_leib_of_norm_iteratedFDeriv_le
      (fun _ => norm_iteratedFDeriv_smul_le hf hg X (by exact_mod_cast le_top))
    h1 h2

/-- Leibniz rule for `X ↦ f(X) (g(X))`, `f` operator-valued. -/
theorem SymbAt.clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : R3 → G →L[ℝ] F} {g : R3 → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K L : ℕ → ℝ} {A B : ℝ} {X : R3} (h1 : SymbAt f K A X) (h2 : SymbAt g L B X) :
    SymbAt (fun y => f y (g y)) (leib K L) (A * B) X :=
  symbAt_leib_of_norm_iteratedFDeriv_le
      (fun _ => norm_iteratedFDeriv_clm_apply hf hg X (by exact_mod_cast le_top))
    h1 h2

/-- Moving a nonnegative factor from `A` into the constants. -/
theorem SymbAt.scale {f : R3 → F} {K : ℕ → ℝ} {A c : ℝ} {X : R3} (h : SymbAt f K (c * A) X) :
    SymbAt f (fun i => c * K i) A X := fun i => (h i).trans (le_of_eq (by ring))

/-- If `∀ i, 0 ≤ K i` and `∀ i, 0 ≤ L i`, then `leib K L n` is nonnegative. -/
theorem leib_nonneg {K L : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) (hL : ∀ i, 0 ≤ L i) (n : ℕ) :
    0 ≤ leib K L n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK i)) (hL _)

/-- The product of two scalar symbols satisfies the pointwise bounds with the product amplitude
and Leibniz convolution of their derivative constants. -/
theorem SymbAt.mul {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K L : ℕ → ℝ} {A B : ℝ} {X : R3} (h1 : SymbAt f K A X) (h2 : SymbAt g L B X) :
    SymbAt (fun y => f y * g y) (leib K L) (A * B) X :=
  SymbAt.smul hf hg h1 h2

/-- Assume `f` satisfies the pointwise symbol bounds at `X` with amplitude `A` and constants `K`,
`∀ i, 0 ≤ K i`, and `A ≤ B`. Then `f` satisfies the pointwise symbol bounds at `X` with amplitude
`B` and constants `K`. -/
theorem SymbAt.mono {f : R3 → F} {K : ℕ → ℝ} {A B : ℝ} {X : R3} (h : SymbAt f K A X)
    (hK : ∀ i, 0 ≤ K i) (hAB : A ≤ B) : SymbAt f K B X := fun i =>
  (h i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (hK i))
    (rho_nonneg X i))

/-- Assume `f` satisfies the pointwise symbol bounds at `X` with amplitude `A` and constants `K`,
`0 ≤ A`, and `∀ i, K i ≤ L i`. Then `f` satisfies the pointwise symbol bounds at `X` with
amplitude `A` and constants `L`. -/
theorem SymbAt.mono_K {f : R3 → F} {K L : ℕ → ℝ} {A : ℝ} {X : R3} (h : SymbAt f K A X)
    (hA : 0 ≤ A) (hKL : ∀ i, K i ≤ L i) : SymbAt f L A X := fun i =>
  (h i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKL i) hA)
    (rho_nonneg X i))

/-- The sum of two symbols with the same amplitude satisfies the pointwise bound with the sum of
the derivative constants. -/
theorem SymbAt.add {f g : R3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K L : ℕ → ℝ} {A : ℝ} {X : R3} (h1 : SymbAt f K A X) (h2 : SymbAt g L A X) :
    SymbAt (fun y => f y + g y) (fun i => K i + L i) A X := fun i => by
  have := iteratedFDeriv_add_apply (i := i) (f := f) (g := g) (x := X)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  change ‖iteratedFDeriv ℝ i (f + g) X‖ ≤ _
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have := h1 i; have := h2 i
  linarith

/-- If `f` satisfies the pointwise symbol bounds at `X` with amplitude `A` and constants `K`, then
the map `fun y => -f y` satisfies the pointwise symbol bounds at `X` with amplitude `A` and
constants `K`. -/
theorem SymbAt.neg {f : R3 → F} {K : ℕ → ℝ} {A : ℝ} {X : R3} (h : SymbAt f K A X) :
    SymbAt (fun y => -f y) K A X := fun i => by
  change ‖iteratedFDeriv ℝ i (-f) X‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]; exact h i

/-- Assume `f` is smooth and `f` satisfies the pointwise symbol bounds at `X` with amplitude `A`
and constants `K`. Then the map `fun y => c • f y` satisfies the pointwise symbol bounds at `X`
with amplitude `|c| * A` and constants `K`. -/
theorem SymbAt.const_smul {f : R3 → F} (hf : ContDiff ℝ ∞ f) {K : ℕ → ℝ} {A : ℝ} {X : R3}
    (h : SymbAt f K A X) (c : ℝ) : SymbAt (fun y => c • f y) K (|c| * A) X := fun i => by
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left (h i) (abs_nonneg c)
  linarith [this]

/-- Composition on the left with a continuous linear map. -/
theorem SymbAt.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : R3 → F}
    (hf : ContDiff ℝ ∞ f) (L : F →L[ℝ] G) {K : ℕ → ℝ} {A : ℝ} {X : R3}
    (h : SymbAt f K A X) : SymbAt (fun y => L (f y)) K (‖L‖ * A) X := fun i => by
  have := L.iteratedFDeriv_comp_left (hf.contDiffAt (x := X)) (i := i)
    (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (L ∘ f) X‖ ≤ _
  rw [this]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have := mul_le_mul_of_nonneg_left (h i) (norm_nonneg L)
  linarith

/-- The derivative: `SymbAt (Df)` with the shifted constants and `A⟨X⟩⁻¹`. -/
theorem SymbAt.fderiv {f : R3 → F} {K : ℕ → ℝ} {A : ℝ} {X : R3} (h : SymbAt f K A X) :
    SymbAt (fderiv ℝ f) (fun i => K (i + 1)) (A * (bracket X)⁻¹) X := fun i => by
  rw [norm_iteratedFDeriv_fderiv]
  refine (h (i + 1)).trans (le_of_eq ?_)
  ring

/-- Bounds for `D(1/h)` from bounds on `Dh`, `h ≥ c > 0` (via Faà di Bruno). -/
def invK (c : ℝ) (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  n ! * (n ! * (1 + c⁻¹) ^ (n + 1)) * (1 + ∑ i ∈ Finset.range (n + 1), |K i|) ^ n

/-- Assume `0 < c`, `c ≤ y`, and `i ≤ n`. Then the norm of `iteratedFDerivWithin ℝ i (Inv.inv : ℝ
→ ℝ) (Set.Ioi 0) y` is bounded above by `n ! * (1 + c⁻¹) ^ (n + 1)`. -/
theorem norm_iteratedFDeriv_inv_le {c y : ℝ} (hc : 0 < c) (hy : c ≤ y) {i n : ℕ} (hin : i ≤ n) :
    ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Set.Ioi 0) y‖ ≤ n ! * (1 + c⁻¹) ^ (n + 1) := by
  have hy0 : 0 < y := hc.trans_le hy
  rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (Set.mem_Ioi.2 hy0),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_of_pos (zpow_pos hy0 _)]
  have h1 : (i ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hin
  have h2 : y ^ (-1 - (i : ℤ)) ≤ (1 + c⁻¹) ^ (n + 1) := by
    rw [show (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow]
    calc y⁻¹ ^ (i + 1) ≤ (1 + c⁻¹) ^ (i + 1) := by
          gcongr
          exact (inv_anti₀ hc hy).trans (by linarith [inv_pos.2 hc])
      _ ≤ (1 + c⁻¹) ^ (n + 1) :=
          pow_le_pow_right₀ (by linarith [inv_pos.2 hc]) (by omega)
  exact mul_le_mul h1 h2 (zpow_pos hy0 _).le (by positivity)

/-- Assume `h` is smooth, `∀ y, 0 < h y`, `0 < c`, `c ≤ h X`, and `∀ i, 1 ≤ i → ‖iteratedFDeriv ℝ
i h X‖ ≤ K i * (bracket X)⁻¹ ^ i`. Then the map `fun y => (h y)⁻¹` satisfies the pointwise symbol
bounds at `X` with amplitude `1` and constants `invK c K`. -/
theorem SymbAt.inv {h : R3 → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ y, 0 < h y) {c : ℝ}
    (hc : 0 < c) {X : R3} (hcX : c ≤ h X) {K : ℕ → ℝ}
    (hK : ∀ i, 1 ≤ i → ‖iteratedFDeriv ℝ i h X‖ ≤ K i * (bracket X)⁻¹ ^ i) :
    SymbAt (fun y => (h y)⁻¹) (invK c K) 1 X := fun n => by
  set M := 1 + ∑ i ∈ Finset.range (n + 1), |K i|
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), |K i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hg : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Set.Ioi 0) :=
    (contDiffOn_inv (𝕜 := ℝ)).mono fun x hx => ne_of_gt hx
  have := norm_iteratedFDeriv_comp_le' (g := (Inv.inv : ℝ → ℝ)) (f := h) (n := n)
    (t := Set.Ioi 0) (by rintro _ ⟨y, rfl⟩; exact hpos y) isOpen_Ioi.uniqueDiffOn hg hh
    (by exact_mod_cast le_top) X (C := n ! * (1 + c⁻¹) ^ (n + 1)) (D := M * (bracket X)⁻¹)
    (fun i hi => norm_iteratedFDeriv_inv_le hc hcX hi) (fun i hi1 hin => by
      refine (hK i hi1).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg X i)
      have h1 : |K i| ≤ ∑ j ∈ Finset.range (n + 1), |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      calc K i ≤ M := by linarith [le_abs_self (K i)]
        _ ≤ M ^ i := le_self_pow₀ hM (by omega))
  refine this.trans (le_of_eq ?_)
  simp only [invK, mul_pow, mul_one]
  ring

/-- `⟨X⟩` is a symbol of order `1`. -/
theorem exists_symb_bracket : ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ X, SymbAt bracket K (bracket X) X :=
    by
  have h := fun j => norm_iteratedFDeriv_gpow_le j (1 / 2)
  choose C hC using h
  refine ⟨fun i => |C i|, fun _ => abs_nonneg _, fun X i => ?_⟩
  have hf : bracket = fun x => gsq x ^ ((1 : ℝ) / 2) := by
    funext x; rw [bracket, Real.sqrt_eq_rpow]; rfl
  have hfi : iteratedFDeriv ℝ i bracket X = iteratedFDeriv ℝ i (fun x => gsq x ^ ((1 : ℝ) / 2)) X :=
      by
    rw [hf]
  rw [hfi]
  refine (hC i X).trans ?_
  have hg : gsq X = bracket X ^ 2 := by
    rw [bracket, Real.sq_sqrt (by positivity)]; rfl
  have he : gsq X ^ ((1 : ℝ) / 2 - i / 2) = bracket X * (bracket X)⁻¹ ^ i := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos X).le,
      show ((2 : ℕ) : ℝ) * (1 / 2 - i / 2) = 1 - i by push_cast; ring,
      bracket_rpow_sub_nat, Real.rpow_one]
  rw [he]
  have : 0 ≤ bracket X * (bracket X)⁻¹ ^ i := mul_nonneg (bracket_pos X).le (rho_nonneg X i)
  calc C i * (bracket X * (bracket X)⁻¹ ^ i) ≤ |C i| * (bracket X * (bracket X)⁻¹ ^ i) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) this
    _ = |C i| * bracket X * (bracket X)⁻¹ ^ i := by ring

/-- A smooth function constant outside a ball is a symbol of order `0`. -/
theorem exists_symb_of_eq_const {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {ρ0 a : ℝ}
    (hc : ∀ X, ρ0 ≤ ‖X‖ → f X = a) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ X, SymbAt f K 1 X := by
  have hg : HasCompactSupport (fun X => f X - a) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) ρ0) fun X hX => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hX
    simp [hc X hX.le]
  have hgs : ContDiff ℝ ∞ (fun X => f X - a) := hf.sub contDiff_const
  have hb : ∀ i : ℕ, ∃ M : ℝ, ∀ X, ‖iteratedFDeriv ℝ i (fun X => f X - a) X‖ ≤ M := fun i =>
    (hgs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hg.iteratedFDeriv i)
  choose M hM using hb
  set J := √(1 + max ρ0 0 ^ 2)
  have hJ : 1 ≤ J := by rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (max ρ0 0)]
  refine ⟨fun i => (|M i| + |a|) * J ^ i, fun i => by positivity, fun X i => ?_⟩
  have hfg : f = fun X => (f X - a) + a := by funext X; ring
  have hρ := rho_nonneg X i
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
    have := hM 0 X
    rw [norm_iteratedFDeriv_zero] at this
    simp only [pow_zero, mul_one]
    calc ‖f X‖ = ‖(f X - a) + a‖ := by ring_nf
      _ ≤ ‖f X - a‖ + |a| := by rw [← Real.norm_eq_abs a]; exact norm_add_le _ _
      _ ≤ |M 0| + |a| := by linarith [le_abs_self (M 0)]
  · have hD : iteratedFDeriv ℝ (i + 1) f X = iteratedFDeriv ℝ (i + 1) (fun X => f X - a) X := by
      conv_lhs => rw [hfg]
      rw [fun_iteratedFDeriv_add_apply (f := fun X => f X - a) (g := fun _ => a)
        (hgs.contDiffAt.of_le (by exact_mod_cast le_top)) contDiff_const.contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, add_zero]
    rw [hD]
    by_cases hX : ρ0 < ‖X‖
    · have hz : (fun X => f X - a) =ᶠ[nhds X] fun _ => 0 := by
        filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Ioi).mem_nhds hX] with Y hY
        simp [hc Y (le_of_lt hY)]
      rw [(hz.iteratedFDeriv ℝ (i + 1)).eq_of_nhds, iteratedFDeriv_const_of_ne
        (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
      positivity
    · push Not at hX
      have hjX : bracket X ≤ J := by
        unfold bracket
        refine Real.sqrt_le_sqrt ?_
        have : ‖X‖ ≤ max ρ0 0 := hX.trans (le_max_left _ _)
        nlinarith [norm_nonneg X]
      have h1 : 1 ≤ J ^ (i + 1) * (bracket X)⁻¹ ^ (i + 1) := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [← div_eq_mul_inv, one_le_div (bracket_pos X)]; exact hjX
      calc ‖iteratedFDeriv ℝ (i + 1) (fun X => f X - a) X‖ ≤ |M (i + 1)| + |a| := by
            linarith [hM (i + 1) X, le_abs_self (M (i + 1)), abs_nonneg a]
        _ ≤ (|M (i + 1)| + |a|) * (J ^ (i + 1) * (bracket X)⁻¹ ^ (i + 1)) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring

end Symb

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
