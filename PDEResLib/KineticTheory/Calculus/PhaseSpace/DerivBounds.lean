import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivative bounds at a point

`BDn.BD n C f`: `f : E → F` is smooth and `‖Dⁱ f(0)‖ ≤ C` for all `i ≤ n`. The class is closed
under bounded bilinear maps (products, scalar multiplication, inner products), sums, scalar
multiples, precomposition with contractions and rescalings, and composition with a smooth scalar
function (Faà di Bruno, `BD.comp`). It is used to bound weighted derivatives
`a^{|α|} b^{|β|} ∂^α_X ∂^β_V g(X₀, V₀)` through the rescaled function
`(Y, W) ↦ g(X₀ + aY, V₀ + bW)` (`PhaseSpace.abs_scaled_pdXV_le` in `Partials.lean`).

Everything here is for general real normed spaces `E, F, G, H`.

(Moved from `KineticTheory/Implosion/Spaces.lean`, where it was `KineticTheory.Implosion.BDn`.)
-/

open scoped ContDiff

noncomputable section

namespace KineticTheory

namespace BDn

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- `f` is smooth and its derivatives of order `≤ n` at `0` are bounded by `C`. -/
def BD (n : ℕ) (C : ℝ) (f : E → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ i ≤ n, ‖iteratedFDeriv ℝ i f 0‖ ≤ C

variable {n : ℕ} {C C₁ C₂ : ℝ}

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C`, then `C` is
nonnegative. -/
theorem BD.nonneg {f : E → F} (h : BD n C f) : 0 ≤ C :=
  (norm_nonneg _).trans (h.2 0 (Nat.zero_le _))

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C` and `C ≤ C'`,
then `f` is smooth with derivatives through order `n` bounded at the origin by `C'`. -/
theorem BD.mono {f : E → F} (h : BD n C f) {C' : ℝ} (hC : C ≤ C') : BD n C' f :=
  ⟨h.1, fun i hi => (h.2 i hi).trans hC⟩

/-- `((i : ℕ∞) : WithTop ℕ∞)` is bounded above by `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
theorem natCast_le_top (i : ℕ) : ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-- Assume `‖B‖ ≤ 1`, `f` is smooth with derivatives through order `n` bounded at the origin by
`C₁`, and `g` is smooth with derivatives through order `n` bounded at the origin by `C₂`. Then the
map `fun x => B (f x) (g x)` is smooth with derivatives through order `n` bounded at the origin by
`2 ^ n * C₁ * C₂`. -/
theorem BD.bilin (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1) {f : E → F} {g : E → G}
    (hf : BD n C₁ f) (hg : BD n C₂ g) : BD n (2 ^ n * C₁ * C₂) (fun x => B (f x) (g x)) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp (hf.1.prodMk hg.1), fun i hi => ?_⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 0 (natCast_le_top i)).trans ?_
  have h1 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k f 0‖ *
      ‖iteratedFDeriv ℝ (i - k) g 0‖ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * C₁ * C₂ := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ i := by simp at hk; omega
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 k (hk'.trans hi)) (Nat.cast_nonneg _))
      (hg.2 (i - k) ((Nat.sub_le _ _).trans hi)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hf.nonneg)
  have h2 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * C₁ * C₂ = 2 ^ i * C₁ * C₂ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose i
  have h3 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have h4 : 0 ≤ 2 ^ i * C₁ * C₂ := mul_nonneg (mul_nonneg (by positivity) hf.nonneg) hg.nonneg
  calc ‖B‖ * ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k f 0‖ *
        ‖iteratedFDeriv ℝ (i - k) g 0‖ ≤ 1 * (2 ^ i * C₁ * C₂) := by
        rw [← h2]
        exact mul_le_mul hB h1 (Finset.sum_nonneg fun k _ => by positivity) zero_le_one
    _ ≤ 2 ^ n * C₁ * C₂ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hf.nonneg) hg.nonneg

/-- Assume `f` is smooth with derivatives through order `n` bounded at the origin by `C₁` and `g`
is smooth with derivatives through order `n` bounded at the origin by `C₂`. Then the map `fun x =>
f x * g x` is smooth with derivatives through order `n` bounded at the origin by `2 ^ n * C₁ *
C₂`. -/
theorem BD.mul {f g : E → ℝ} (hf : BD n C₁ f) (hg : BD n C₂ g) :
    BD n (2 ^ n * C₁ * C₂) (fun x => f x * g x) :=
  hf.bilin (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hg

/-- Assume `f` is smooth with derivatives through order `n` bounded at the origin by `C₁` and `g`
is smooth with derivatives through order `n` bounded at the origin by `C₂`. Then the map `fun x =>
f x • g x` is smooth with derivatives through order `n` bounded at the origin by `2 ^ n * C₁ *
C₂`. -/
theorem BD.smul {f : E → ℝ} {g : E → F} (hf : BD n C₁ f) (hg : BD n C₂ g) :
    BD n (2 ^ n * C₁ * C₂) (fun x => f x • g x) :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le hg

/-- Assume `f` is smooth with derivatives through order `n` bounded at the origin by `C₁` and `g`
is smooth with derivatives through order `n` bounded at the origin by `C₂`. Then the map `fun x =>
inner ℝ (f x) (g x)` is smooth with derivatives through order `n` bounded at the origin by `2 ^ n
* C₁ * C₂`. -/
theorem BD.inner {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {f g : E → F'}
    (hf : BD n C₁ f) (hg : BD n C₂ g) :
    BD n (2 ^ n * C₁ * C₂) (fun x => inner ℝ (f x) (g x)) :=
  hf.bilin (innerSL ℝ) (norm_innerSL_le ℝ) hg

/-- Assume `f` is smooth with derivatives through order `n` bounded at the origin by `C₁` and `g`
is smooth with derivatives through order `n` bounded at the origin by `C₂`. Then the map `fun x =>
f x + g x` is smooth with derivatives through order `n` bounded at the origin by `C₁ + C₂`. -/
theorem BD.add {f g : E → F} (hf : BD n C₁ f) (hg : BD n C₂ g) :
    BD n (C₁ + C₂) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun i hi => ?_⟩
  have e : (fun x => f x + g x) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (natCast_le_top i))
    (hg.1.contDiffAt.of_le (natCast_le_top i))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C`, then the map
`fun x => c • f x` is smooth with derivatives through order `n` bounded at the origin by `|c| *
C`. -/
theorem BD.const_smul {f : E → F} (hf : BD n C f) (c : ℝ) : BD n (|c| * C) (fun x => c • f x) := by
  refine ⟨hf.1.const_smul c, fun i hi => ?_⟩
  have e : (fun x => c • f x) = c • f := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (natCast_le_top i)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi) (abs_nonneg _)

/-- `(fun _ : E => c)` is smooth with derivatives through order `n` bounded at the origin by the
norm of `c`. -/
theorem BD.const (c : F) : BD n ‖c‖ (fun _ : E => c) := by
  refine ⟨contDiff_const, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · rw [iteratedFDeriv_const_of_ne h.ne']; simp

/-- Precomposition with a linear map of norm `≤ 1`. -/
theorem BD.comp_clm {f : E → F} (hf : BD n C f) (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) :
    BD n C (fun x => f (L x)) := by
  refine ⟨hf.1.comp L.contDiff, fun i hi => ?_⟩
  have e : (fun x => f (L x)) = f ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hf.1 0 (natCast_le_top i), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ i f 0‖ * ∏ _k : Fin i, ‖L‖ ≤ C * ∏ _k : Fin i, (1 : ℝ) :=
        mul_le_mul (hf.2 i hi) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hf.nonneg
    _ = C := by simp

/-- Rescaling a function vanishing at `0`: `δ⁻¹ f(δ x)`, `0 < δ ≤ 1`. -/
theorem BD.rescale {f : E → F} (hf : BD n C f) (h0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : BD n C (fun x => δ⁻¹ • f (δ • x)) := by
  set L : E →L[ℝ] E := δ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ δ := ContinuousLinearMap.opNorm_le_bound _ hδ.le fun x => by
    simp [L, norm_smul, abs_of_pos hδ]
  have hc : ContDiff ℝ ∞ (fun x => f (L x)) := hf.1.comp L.contDiff
  refine ⟨hc.const_smul δ⁻¹, fun i hi => ?_⟩
  have e : (fun x => δ⁻¹ • f (δ • x)) = δ⁻¹ • (fun x => f (L x)) := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le (natCast_le_top i)),
    show (fun x => f (L x)) = f ∘ L from rfl,
    L.iteratedFDeriv_comp_right hf.1 0 (natCast_le_top i), map_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have hz : iteratedFDeriv ℝ 0 f 0 = 0 := by ext m; simp [h0]
    have hz2 : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F).compContinuousLinearMap
        (fun _ => L) = 0 := by ext m; simp
    rw [hz, hz2, norm_zero, mul_zero]; exact hf.nonneg
  have hb := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i f 0) (fun _ : Fin i => L)
  have hp : ∏ _k : Fin i, ‖L‖ ≤ δ ^ i := by
    calc ∏ _k : Fin i, ‖L‖ ≤ ∏ _k : Fin i, δ := by gcongr
      _ = δ ^ i := by simp
  have hδi : δ⁻¹ * δ ^ i ≤ 1 := by
    rw [inv_mul_le_iff₀ hδ, mul_one]
    calc δ ^ i ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 hi0
      _ = δ := pow_one δ
  calc δ⁻¹ * ‖(iteratedFDeriv ℝ i f 0).compContinuousLinearMap fun _ => L‖
      ≤ δ⁻¹ * (‖iteratedFDeriv ℝ i f 0‖ * δ ^ i) := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    _ = (δ⁻¹ * δ ^ i) * ‖iteratedFDeriv ℝ i f 0‖ := by ring
    _ ≤ 1 * C := mul_le_mul hδi (hf.2 i hi) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- The constant of the Faà di Bruno bound for `g` at `y₀`. -/
def outerC (g : ℝ → ℝ) (t : Set ℝ) (y₀ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ i g t y₀‖

/-- Composition with a scalar function smooth on an open set. -/
theorem BD.comp {f : E → ℝ} (hf : BD n C f) (g : ℝ → ℝ) {t : Set ℝ} (ht : IsOpen t)
    (hg : ContDiffOn ℝ ∞ g t) (hft : ∀ x, f x ∈ t) {y₀ : ℝ} (hf0 : f 0 = y₀) :
    BD n (n.factorial * outerC g t y₀ n * max 1 C ^ n) (fun x => g (f x)) := by
  refine ⟨hg.comp_contDiff hf.1 hft, fun i hi => ?_⟩
  have hC : ∀ k, k ≤ i → ‖iteratedFDerivWithin ℝ k g t (f 0)‖ ≤ outerC g t y₀ n := by
    intro k hk
    rw [hf0]
    exact Finset.single_le_sum (f := fun k => ‖iteratedFDerivWithin ℝ k g t y₀‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  have hD : ∀ k, 1 ≤ k → k ≤ i → ‖iteratedFDeriv ℝ k f 0‖ ≤ max 1 C ^ k := by
    intro k hk1 hki
    calc ‖iteratedFDeriv ℝ k f 0‖ ≤ C := hf.2 k (hki.trans hi)
      _ ≤ max 1 C := le_max_right _ _
      _ = max 1 C ^ 1 := (pow_one _).symm
      _ ≤ max 1 C ^ k := pow_le_pow_right₀ (le_max_left _ _) hk1
  have h := norm_iteratedFDeriv_comp_le' (by rintro _ ⟨x, rfl⟩; exact hft x)
    ht.uniqueDiffOn hg hf.1 (natCast_le_top i) 0 hC hD
  have hO : 0 ≤ outerC g t y₀ n := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine h.trans ?_
  have h1 : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have h2 : max 1 C ^ i ≤ max 1 C ^ n := pow_le_pow_right₀ (le_max_left _ _) hi
  have h3 : 0 ≤ max 1 C ^ i := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  calc (i.factorial : ℝ) * outerC g t y₀ n * max 1 C ^ i ≤
      n.factorial * outerC g t y₀ n * max 1 C ^ n := by
        gcongr

end BDn

namespace BDn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- If `‖L‖ ≤ 1`, then the map `fun x => L x` is smooth with derivatives through order `n` bounded
at the origin by `1`. -/
theorem BD.clm (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) : BD n 1 (fun x => L x) := by
  refine ⟨L.contDiff, fun i _ => ?_⟩
  rcases i with _ | _ | k
  · simp
  · rw [norm_iteratedFDeriv_one, L.fderiv]; exact hL
  · rw [iteratedFDeriv_succ_eq_comp_right]
    have : (fun y => fderiv ℝ (fun x => L x) y) = fun _ => L := funext fun y => L.fderiv
    rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    rw [Function.comp_apply, Pi.zero_apply]
    have : (continuousMultilinearCurryRightEquiv' ℝ (k + 1) E F).symm 0 = 0 :=
      LinearIsometryEquiv.map_zero _
    rw [this, norm_zero]; exact zero_le_one

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C` and `f = g`,
then `g` is smooth with derivatives through order `n` bounded at the origin by `C`. -/
theorem BD.congr {f g : E → F} (hf : BD n C f) (e : f = g) : BD n C g := e ▸ hf

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C` and `|c| ≤
1`, then the map `fun x => c • f x` is smooth with derivatives through order `n` bounded at the
origin by `C`. -/
theorem BD.const_smul_le_one {f : E → F} (hf : BD n C f) {c : ℝ} (hc : |c| ≤ 1) :
    BD n C (fun x => c • f x) :=
  (hf.const_smul c).mono (by nlinarith [hf.nonneg, abs_nonneg c])

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C` and `0 ≤ c`,
then the norm of `iteratedFDeriv ℝ n (fun x => c * f x) 0` is bounded above by `c * C`. -/
theorem BD.norm_const_mul_le {f : E → ℝ} (hf : BD n C f) {c : ℝ} (hc : 0 ≤ c) :
    ‖iteratedFDeriv ℝ n (fun x => c * f x) 0‖ ≤ c * C := by
  have h := (hf.const_smul c).2 n le_rfl
  rwa [abs_of_nonneg hc] at h

/-- Bounds at a point give bounds for the rescaled function `f(x₀ + r Y)`. -/
theorem BD.of_point {f : E → F} (hf : ContDiff ℝ ∞ f) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {K : ℝ}
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x₀‖ * r ^ i ≤ K) :
    BD n K (fun Y => f (x₀ + r • Y)) := by
  set L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr fun x => by
    simp [L, norm_smul, abs_of_nonneg hr]
  have hf' : ContDiff ℝ ∞ (fun z => f (x₀ + z)) := hf.comp (contDiff_const.add contDiff_id)
  refine ⟨hf'.comp L.contDiff, fun i hi => ?_⟩
  rw [show (fun Y => f (x₀ + r • Y)) = (fun z => f (x₀ + z)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hf' 0 (natCast_le_top i), map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine le_trans ?_ (hb i hi)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ _k : Fin i, ‖L‖ ≤ ∏ _k : Fin i, r :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hL
    _ = r ^ i := by simp

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C` and `|c| ≤
K`, then the map `fun x => c • f x` is smooth with derivatives through order `n` bounded at the
origin by `K * C`. -/
theorem BD.const_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {C : ℝ} {f : E → F} (hf : BD n C f)
    {c K : ℝ} (hc : |c| ≤ K) : BD n (K * C) (fun x => c • f x) :=
  (hf.const_smul c).mono (mul_le_mul_of_nonneg_right hc hf.nonneg)

/-- If `f` is smooth with derivatives through order `n` bounded at the origin by `C`, then the map
`fun x => L (f x)` is smooth with derivatives through order `n` bounded at the origin by `‖L‖ *
C`. -/
theorem BD.clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    {C : ℝ} {f : E → F} (hf : BD n C f) (L : F →L[ℝ] G) :
    BD n (‖L‖ * C) (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, fun i hi => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (x := (0 : E)) (n := i)
    (hf.1.contDiffAt) (natCast_le_top i)
  exact h.trans (mul_le_mul_of_nonneg_left (hf.2 i hi) (norm_nonneg _))

end BDn

end KineticTheory
