import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Holder
import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear

/-!
# De Giorgi classes

The energy method (De Giorgi–Nash–Moser) works with functions satisfying **Caccioppoli inequalities
for all truncations** (Ladyzhenskaya–Ural'tseva, Giaquinta–Giusti). For `1 ≤ p`, `γ ≥ 0` and an open
`Ω ⊆ ℝᵈ`, `u ∈ W^{1,p}(Ω)` is in the **De Giorgi class** `DG⁺_p(Ω, γ)` if for every Euclidean ball
`B_R(x₀) ⊆ Ω`, every `0 < ρ < R` and every level `k`,

  `∫_{B_ρ(x₀) ∩ {u > k}} |Du|ᵖ ≤ γ (R − ρ)^{−p} ∫_{B_R(x₀)} (u − k)₊ᵖ`

(`|D(u − k)₊| = 1_{u>k} |Du|`), in `DG⁻_p(Ω, γ)` if `−u ∈ DG⁺_p(Ω, γ)`, and in `DG_p(Ω, γ)` if both.
Weak sub- and supersolutions of uniformly elliptic divergence-form equations, and quasi-minima of
variational integrals with `p`-growth, are the basic examples.

Functions live on `ℝᵈ = EuclideanSpace ℝ (Fin d)` with Lebesgue measure and the balls `ball x r`;
`|Du|` is the Euclidean length `‖weakFDeriv volume Ω u x‖` of the weak gradient on `Ω`
(`PDEResLib.weakFDeriv`), and `W^{1,p}(Ω)` is `PDEResLib.MemWkp volume Ω (ENNReal.ofReal p) 1`. The
cylinder geometry of the abstract engine is `euclidean d` (`Q_r(x) = B_r(x)`), and

* `isScaleInvariantClass_deGiorgiClass` — `DG_p(·, γ)`, taken on the doubled balls `B_{2r}(z)`
  (`deGiorgiClass`), is a scale-invariant class: closed under restriction to smaller balls,
  rescaling `u ↦ u(z + r ·)`, `u ↦ a u + b` (`a ≥ 0`) and `u ↦ −u`, all with the same `γ`.

The proofs go through `CaccPlus`, the Caccioppoli inequalities for an arbitrary pair `(u, g)` of a
function and a gradient bound; it is stable under a.e. changes on `U`, shrinking `U`, monotone
affine maps (`CaccPlus.affine`) and dilations (`CaccPlus.comp_affine`), and `DG⁻` is `DG⁺` of
`−u`.

## References

* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory Metric TopologicalSpace PDEResLib
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}

/-! ### Balls under doubling -/

/-- A ball contained in another ball has a smaller radius. -/
theorem radius_le_of_ball_subset {z z' : EuclideanSpace ℝ (Fin d)} {r r' : ℝ}
    (hr' : 0 < r') (h : ball z r ⊆ ball z' r') : r ≤ r' := by
  refine le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans hr'.le
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    inferInstance
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) hs0.le
  have h1 := h (show z + v ∈ ball z r by simpa [hv] using hs)
  have h2 := h (show z - v ∈ ball z r by simpa [mem_ball, dist_eq_norm, hv] using hs)
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h3 : ‖(2 : ℝ) • v‖ ≤ ‖z + v - z'‖ + ‖z - v - z'‖ := by
    refine le_of_eq_of_le ?_ (norm_sub_le _ _)
    congr 1
    module
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, hv] at h3
  linarith

/-- **Doubling preserves inclusions**: `B_{r'}(z') ⊆ B_r(z)` gives `B_{2r'}(z') ⊆ B_{2r}(z)`. For
`y = z' + 2w`, both `z' ± w` lie in `B_r(z)`, so
`y − z = (3/2)(z' + w − z) − (1/2)(z' − w − z)` has norm `< 2r`. -/
theorem ball_two_mul_subset {z z' : EuclideanSpace ℝ (Fin d)} {r r' : ℝ}
    (h : ball z' r' ⊆ ball z r) : ball z' (2 * r') ⊆ ball z (2 * r) := by
  have hin : ∀ V : EuclideanSpace ℝ (Fin d), ‖V‖ < r' → ‖z' + V - z‖ < r := fun V hV ↦ by
    have := h (show z' + V ∈ ball z' r' by simpa [mem_ball, dist_eq_norm] using hV)
    rwa [mem_ball, dist_eq_norm] at this
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy ⊢
  set W : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (y - z')
  have hW : ‖W‖ < r' := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h1 := hin W hW
  have h2 := hin (-W) (by rwa [norm_neg])
  calc ‖y - z‖ = ‖(3 / 2 : ℝ) • (z' + W - z) - (1 / 2 : ℝ) • (z' + -W - z)‖ := by
        congr 1
        simp only [W]
        module
    _ ≤ 3 / 2 * ‖z' + W - z‖ + 1 / 2 * ‖z' + -W - z‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
          Real.norm_of_nonneg (by norm_num)]
    _ < 2 * r := by linarith

/-! ### The De Giorgi classes -/

/-- `u ∈ DG⁺_p(Ω, γ)`: Caccioppoli inequalities for all upper truncations on all balls in `Ω`. -/
def MemDeGiorgiPlus (p γ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), ball x₀ R ⊆ Ω → ∀ ρ, 0 < ρ → ρ < R → ∀ k : ℝ,
    ∫⁻ y in ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (‖weakFDeriv volume Ω u y‖ ^ p) ≤
      ENNReal.ofReal (γ * (R - ρ) ^ (-p)) *
        ∫⁻ y in ball x₀ R, ENNReal.ofReal (max (u y - k) 0 ^ p)

/-- `u ∈ DG⁻_p(Ω, γ)`: Caccioppoli inequalities for all lower truncations on all balls in `Ω`. -/
def MemDeGiorgiMinus (p γ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), ball x₀ R ⊆ Ω → ∀ ρ, 0 < ρ → ρ < R → ∀ k : ℝ,
    ∫⁻ y in ball x₀ ρ ∩ {y | u y < k}, ENNReal.ofReal (‖weakFDeriv volume Ω u y‖ ^ p) ≤
      ENNReal.ofReal (γ * (R - ρ) ^ (-p)) *
        ∫⁻ y in ball x₀ R, ENNReal.ofReal (max (k - u y) 0 ^ p)

/-- `u ∈ DG_p(Ω, γ) = DG⁺_p(Ω, γ) ∩ DG⁻_p(Ω, γ)`. -/
def MemDeGiorgi (p γ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemDeGiorgiPlus p γ Ω u ∧ MemDeGiorgiMinus p γ Ω u

/-- The De Giorgi class on the doubled ball `B_{2r}(z)`, as functions on `ℝᵈ`: those in
`W^{1,p}(B_{2r}(z))` and in `DG_p(B_{2r}(z), γ)`. (The doubling leaves room around `B_r(z)` for the
Caccioppoli inequalities used at scale `r`.) -/
def deGiorgiClass (p γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | MemWkp volume ⟨ball z (2 * r), isOpen_ball⟩ (ENNReal.ofReal p) 1 u ∧
    MemDeGiorgi p γ ⟨ball z (2 * r), isOpen_ball⟩ u}

/-! ### Caccioppoli inequalities for a function and a gradient bound -/

/-- The Caccioppoli inequalities for all upper truncations of `u` on all balls in `U`, with `g` in
place of `|Du|`: `∫_{B_ρ ∩ {u > k}} gᵖ ≤ γ (R − ρ)^{−p} ∫_{B_R} (u − k)₊ᵖ`. -/
def CaccPlus (p γ : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (u g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), ball x₀ R ⊆ U → ∀ ρ, 0 < ρ → ρ < R → ∀ k : ℝ,
    ∫⁻ y in ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ p) ≤
      ENNReal.ofReal (γ * (R - ρ) ^ (-p)) *
        ∫⁻ y in ball x₀ R, ENNReal.ofReal (max (u y - k) 0 ^ p)

variable {p γ : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} {u g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `CaccPlus` passes to smaller sets `U' ⊆ U`. -/
theorem CaccPlus.mono {U' : Set (EuclideanSpace ℝ (Fin d))} (h : CaccPlus p γ U u g)
    (hU : U' ⊆ U) : CaccPlus p γ U' u g := fun x₀ R hR ↦ h x₀ R (hR.trans hU)

/-- `CaccPlus` only sees `u` and `g` a.e. on `U`. -/
theorem CaccPlus.congr {u' g' : EuclideanSpace ℝ (Fin d) → ℝ} (h : CaccPlus p γ U u g)
    (hu : u =ᵐ[volume.restrict U] u') (hg : g =ᵐ[volume.restrict U] g') :
    CaccPlus p γ U u' g' := by
  intro x₀ R hR ρ hρ hρR k
  have hρU : ball x₀ ρ ⊆ U := (ball_subset_ball hρR.le).trans hR
  have hu' := (ae_restrict_iff' measurableSet_ball).1
    (ae_restrict_of_ae_restrict_of_subset hρU hu)
  have hset : (ball x₀ ρ ∩ {y | k < u' y} : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      (ball x₀ ρ ∩ {y | k < u y} : Set (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [hu'] with y hy
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · rwa [Set.mem_ofPred_eq, hy h1]
    · rwa [Set.mem_ofPred_eq, ← hy h1]
  calc ∫⁻ y in ball x₀ ρ ∩ {y | k < u' y}, ENNReal.ofReal (g' y ^ p)
      = ∫⁻ y in ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ p) := by
        rw [Measure.restrict_congr_set hset]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.inter_subset_left.trans hρU) hg] with y hy
        rw [hy]
    _ ≤ _ := h x₀ R hR ρ hρ hρR k
    _ = _ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hR hu] with y hy
        rw [hy]

/-- A gradient bound vanishing a.e. on `U` satisfies all Caccioppoli inequalities (`p ≠ 0`). -/
theorem caccPlus_of_ae_eq_zero (hp : p ≠ 0) (hg : g =ᵐ[volume.restrict U] 0) :
    CaccPlus p γ U u g := by
  intro x₀ R hR ρ hρ hρR k
  refine le_of_eq_of_le ?_ zero_le
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_left.trans ((ball_subset_ball hρR.le).trans hR)) hg] with y hy
  simp [hy, Real.zero_rpow hp]

/-- **Monotone affine maps**: `(u, g) ↦ (a u + b, a g)` for `a ≥ 0`, since
`(a u + b − k)₊ = a (u − (k − b)/a)₊` and `{a u + b > k} = {u > (k − b)/a}` for `a > 0`. -/
theorem CaccPlus.affine (hp : p ≠ 0) (hg : ∀ y, 0 ≤ g y) (h : CaccPlus p γ U u g) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) : CaccPlus p γ U (fun y ↦ a * u y + b) (fun y ↦ a * g y) := by
  rcases ha.eq_or_lt with rfl | ha
  · exact caccPlus_of_ae_eq_zero hp (ae_of_all _ fun y ↦ zero_mul (g y))
  intro x₀ R hR ρ hρ hρR k
  have hset : {y | k < a * u y + b} = {y | (k - b) / a < u y} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, div_lt_iff₀ ha]
    constructor <;> intro <;> linarith
  have hL : ∀ y, ENNReal.ofReal ((a * g y) ^ p) =
      ENNReal.ofReal (a ^ p) * ENNReal.ofReal (g y ^ p) := fun y ↦ by
    rw [Real.mul_rpow ha.le (hg y), ENNReal.ofReal_mul (by positivity)]
  have hR' : ∀ y, ENNReal.ofReal (max (a * u y + b - k) 0 ^ p) =
      ENNReal.ofReal (a ^ p) * ENNReal.ofReal (max (u y - (k - b) / a) 0 ^ p) := fun y ↦ by
    have : a * u y + b - k = a * (u y - (k - b) / a) := by field_simp; ring
    rw [this, ← mul_zero a, ← mul_max_of_nonneg _ _ ha.le, mul_zero,
      Real.mul_rpow ha.le (le_max_right _ _), ENNReal.ofReal_mul (by positivity)]
  simp only [hset, hL, hR']
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  gcongr
  exact h x₀ R hR ρ hρ hρR _

/-- **Dilations**: `(u, g) ↦ (u ∘ A, r · g ∘ A)` for `A y = z + r y`, `r > 0`, mapping
`A⁻¹(U)`: both sides of each inequality pick up the Jacobian `r^{−d}` and the factor `r^p`
(on the left from `|D(u ∘ A)| = r |Du| ∘ A`, on the right from `(rR − rρ)^{−p}`). -/
theorem CaccPlus.comp_affine (hg : ∀ y, 0 ≤ g y) (h : CaccPlus p γ U u g)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    CaccPlus p γ ((fun y ↦ z + r • y) ⁻¹' U) (fun y ↦ u (z + r • y))
      (fun y ↦ r * g (z + r • y)) := by
  intro x₀ R hR ρ hρ hρR k
  have hpre := preimage_affine_ball z x₀ hr
  have hRU : ball (z + r • x₀) (r * R) ⊆ U := by
    rw [← Set.image_preimage_eq (ball (z + r • x₀) (r * R)) (surjective_affine z hr.ne'), hpre]
    exact (Set.image_mono hR).trans (Set.image_preimage_subset _ _)
  have key := h (z + r • x₀) (r * R) hRU (r * ρ) (by positivity)
    (mul_lt_mul_of_pos_left hρR hr) k
  have hL : ∀ y, ENNReal.ofReal ((r * g (z + r • y)) ^ p) =
      ENNReal.ofReal (r ^ p) * ENNReal.ofReal (g (z + r • y) ^ p) := fun y ↦ by
    rw [Real.mul_rpow hr.le (hg _), ENNReal.ofReal_mul (by positivity)]
  have hC : ENNReal.ofReal (γ * (r * R - r * ρ) ^ (-p)) =
      ENNReal.ofReal (r ^ (-p)) * ENNReal.ofReal (γ * (R - ρ) ^ (-p)) := by
    rw [← mul_sub, Real.mul_rpow hr.le (by linarith), mul_left_comm,
      ENNReal.ofReal_mul (by positivity)]
  have hrr : ENNReal.ofReal (r ^ p) * ENNReal.ofReal (r ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hsetL : ball x₀ ρ ∩ {y | k < u (z + r • y)} =
      (fun y ↦ z + r • y) ⁻¹' (ball (z + r • x₀) (r * ρ) ∩ {y | k < u y}) := by
    rw [Set.preimage_inter, hpre]
    rfl
  simp only [hL]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsetL,
    setLIntegral_comp_affine volume z hr _ (fun y ↦ ENNReal.ofReal (g y ^ p)), ← hpre R,
    setLIntegral_comp_affine volume z hr _ (fun y ↦ ENNReal.ofReal (max (u y - k) 0 ^ p))]
  rw [hC] at key
  set J := ENNReal.ofReal (r ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)))
  calc ENNReal.ofReal (r ^ p) * (J *
        ∫⁻ y in ball (z + r • x₀) (r * ρ) ∩ {y | k < u y}, ENNReal.ofReal (g y ^ p))
      ≤ ENNReal.ofReal (r ^ p) * (J *
        (ENNReal.ofReal (r ^ (-p)) * ENNReal.ofReal (γ * (R - ρ) ^ (-p)) *
          ∫⁻ y in ball (z + r • x₀) (r * R), ENNReal.ofReal (max (u y - k) 0 ^ p))) := by
        gcongr
    _ = ENNReal.ofReal (r ^ p) * ENNReal.ofReal (r ^ (-p)) *
        (ENNReal.ofReal (γ * (R - ρ) ^ (-p)) * (J *
          ∫⁻ y in ball (z + r • x₀) (r * R), ENNReal.ofReal (max (u y - k) 0 ^ p))) := by
        ring
    _ = _ := by rw [hrr, one_mul]

/-- `DG⁺_p(Ω, γ)` is `CaccPlus` for `(u, |Du|)`. -/
theorem memDeGiorgiPlus_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    MemDeGiorgiPlus p γ Ω u ↔ CaccPlus p γ Ω u (fun y ↦ ‖weakFDeriv volume Ω u y‖) :=
  Iff.rfl

/-- `DG⁻_p(Ω, γ)` is `CaccPlus` for `(−u, |Du|)` (levels `k ↦ −k`). -/
theorem memDeGiorgiMinus_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    MemDeGiorgiMinus p γ Ω u ↔
      CaccPlus p γ Ω (fun y ↦ -u y) (fun y ↦ ‖weakFDeriv volume Ω u y‖) := by
  have hset₁ : ∀ k : ℝ, {y | k < -u y} = {y | u y < -k} := fun k ↦ by
    ext y; exact lt_neg (a := k)
  have hset₂ : ∀ k : ℝ, {y | -k < -u y} = {y | u y < k} := fun k ↦ by
    ext y; exact neg_lt_neg_iff (b := u y)
  have hmax₁ : ∀ (k : ℝ) y, -u y - k = -k - u y := fun k y ↦ by ring
  have hmax₂ : ∀ (k : ℝ) y, -u y - -k = k - u y := fun k y ↦ by ring
  constructor
  · intro h x₀ R hR ρ hρ hρR k
    simpa only [hset₁, hmax₁] using h x₀ R hR ρ hρ hρR (-k)
  · intro h x₀ R hR ρ hρ hρR k
    simpa only [hset₂, hmax₂] using h x₀ R hR ρ hρ hρR (-k)

/-- `|Dw| = |c| |Dv| ∘ φ` a.e. on `V` when `D w = c (Dv) ∘ φ` is a weak differential of `w` on
`V`. -/
theorem norm_weakFDeriv_ae_eq_of_hasWeakFDeriv {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (w v : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : HasWeakFDeriv volume V w fun x ↦ c • weakFDeriv volume U v (φ x)) :
    (fun x ↦ ‖weakFDeriv volume V w x‖) =ᵐ[volume.restrict V]
      fun x ↦ |c| * ‖weakFDeriv volume U v (φ x)‖ := by
  filter_upwards [h.weakFDeriv_ae_eq] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs]

/-- A function `w` is in `DG_p(Ω, γ)` if it agrees a.e. on `Ω` with `u`, `|Dw| = g` a.e. on `Ω`,
and `(u, g)`, `(−u, g)` satisfy the Caccioppoli inequalities. -/
theorem memDeGiorgi_of_caccPlus {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hu : w =ᵐ[volume.restrict Ω] u)
    (hg : (fun y ↦ ‖weakFDeriv volume Ω w y‖) =ᵐ[volume.restrict Ω] g)
    (h₁ : CaccPlus p γ Ω u g) (h₂ : CaccPlus p γ Ω (fun y ↦ -u y) g) : MemDeGiorgi p γ Ω w :=
  ⟨h₁.congr hu.symm hg.symm, memDeGiorgiMinus_iff.2 (h₂.congr hu.symm.neg hg.symm)⟩

/-- **De Giorgi classes are scale invariant.** -/
theorem isScaleInvariantClass_deGiorgiClass {p γ : ℝ} (hp : 1 ≤ p) :
    IsScaleInvariantClass (euclidean d) (deGiorgiClass (d := d) p γ) := by
  have hp0 : p ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- restriction to `B_{2r'}(z') ⊆ B_{2r}(z)`
    intro z r z' r' _ hsub u ⟨hu, h₁, h₂⟩
    have hsub₂ := ball_two_mul_subset hsub
    set B' : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball z' (2 * r'), isOpen_ball⟩
    set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball z (2 * r), isOpen_ball⟩
    have hBB : B' ≤ B := hsub₂
    have hgrad := norm_weakFDeriv_ae_eq_of_hasWeakFDeriv (U := B) (V := B') u u 1 id
      (by simpa using (hu.hasWeakFDeriv_weakFDeriv le_rfl).mono hBB)
    refine ⟨hu.mono_set hBB, memDeGiorgi_of_caccPlus u (ae_of_all _ fun _ ↦ rfl) ?_
      ((memDeGiorgiPlus_iff.1 h₁).mono hsub₂) ((memDeGiorgiMinus_iff.1 h₂).mono hsub₂)⟩
    filter_upwards [hgrad] with x hx
    rw [hx, abs_one, one_mul, id]
  · -- rescaling `u ↦ u(z + r ·)`, mapping `B_2(0)` onto `B_{2r}(z)`
    intro z r hr u ⟨hu, h₁, h₂⟩
    set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball z (2 * r), isOpen_ball⟩
    set B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 (2 * 1), isOpen_ball⟩
    have hpre : (fun y ↦ z + r • y) ⁻¹' ball z (2 * r) = ball 0 (2 * 1) := by
      simpa [mul_comm r] using preimage_affine_ball z 0 hr 2
    have hle : B₁ ≤ Opens.comap ⟨(r • ·), continuous_const_smul r⟩
        (Opens.comap ⟨(· + z), continuous_add_const z⟩ B) := by
      intro y hy
      change r • y + z ∈ ball z (2 * r)
      rw [add_comm]
      change y ∈ (fun y ↦ z + r • y) ⁻¹' ball z (2 * r)
      rw [hpre]
      exact hy
    have hmem : MemWkp volume B₁ (ENNReal.ofReal p) 1 fun y ↦ u (z + r • y) :=
      (((hu.comp_add_right z).comp_smul hr.ne').mono_set hle).congr_ae
        (ae_of_all _ fun y ↦ by simp only [add_comm])
    have hD : HasWeakFDeriv volume B₁ (fun y ↦ u (z + r • y))
        fun y ↦ r • weakFDeriv volume B u (z + r • y) := by
      have := (((hu.hasWeakFDeriv_weakFDeriv le_rfl).comp_add_right z).comp_smul
        hr.ne').mono hle
      simpa only [add_comm] using this
    have hgrad := norm_weakFDeriv_ae_eq_of_hasWeakFDeriv _ u r _ hD
    rw [abs_of_pos hr] at hgrad
    refine ⟨hmem, memDeGiorgi_of_caccPlus _ (ae_of_all _ fun _ ↦ rfl) hgrad ?_ ?_⟩
    · change CaccPlus p γ (ball 0 (2 * 1)) _ _
      rw [← hpre]
      exact (memDeGiorgiPlus_iff.1 h₁).comp_affine (fun _ ↦ norm_nonneg _) z hr
    · change CaccPlus p γ (ball 0 (2 * 1)) _ _
      rw [← hpre]
      exact (memDeGiorgiMinus_iff.1 h₂).comp_affine (fun _ ↦ norm_nonneg _) z hr
  · -- `u ↦ a u + b`
    intro z r u ⟨hu, h₁, h₂⟩ a b ha
    set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball z (2 * r), isOpen_ball⟩
    have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hc : MemWkp volume B (ENNReal.ofReal p) 1 fun _ ↦ b :=
      memWkp_one_iff.2 ⟨memLp_const b, 0, hasWeakFDeriv_const b,
        MemLp.zero (ε := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)⟩
    have hD : HasWeakFDeriv volume B (fun y ↦ a * u y + b)
        fun y ↦ a • weakFDeriv volume B u (id y) :=
      ((((hu.hasWeakFDeriv_weakFDeriv le_rfl).const_smul a).add
        (hasWeakFDeriv_const (μ := volume) (Ω := B) b))).congr_ae
        (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ by simp)
    have hgrad := norm_weakFDeriv_ae_eq_of_hasWeakFDeriv _ u a id hD
    simp only [id, abs_of_nonneg ha] at hgrad
    refine ⟨((hu.const_smul a).add hc).congr_ae (ae_of_all _ fun _ ↦ rfl),
      memDeGiorgi_of_caccPlus _ (ae_of_all _ fun _ ↦ rfl) hgrad
        ((memDeGiorgiPlus_iff.1 h₁).affine hp0 (fun _ ↦ norm_nonneg _) ha b) ?_⟩
    exact ((memDeGiorgiMinus_iff.1 h₂).affine hp0 (fun _ ↦ norm_nonneg _) ha (-b)).congr
      (ae_of_all _ fun x ↦ by ring) (ae_of_all _ fun x ↦ rfl)
  · -- `u ↦ −u`, swapping `DG⁺` and `DG⁻`
    intro z r u ⟨hu, h₁, h₂⟩
    set B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball z (2 * r), isOpen_ball⟩
    have hD : HasWeakFDeriv volume B (fun y ↦ -u y)
        fun y ↦ (-1 : ℝ) • weakFDeriv volume B u (id y) :=
      (hu.hasWeakFDeriv_weakFDeriv le_rfl).neg.congr_ae (ae_of_all _ fun _ ↦ rfl)
        (ae_of_all _ fun _ ↦ by simp)
    have hgrad := norm_weakFDeriv_ae_eq_of_hasWeakFDeriv _ u (-1) id hD
    simp only [id, abs_neg, abs_one, one_mul] at hgrad
    refine ⟨hu.neg, memDeGiorgi_of_caccPlus _ (ae_of_all _ fun _ ↦ rfl) hgrad
      (memDeGiorgiMinus_iff.1 h₂) ((memDeGiorgiPlus_iff.1 h₁).congr
        (ae_of_all _ fun x ↦ (neg_neg _).symm) (ae_of_all _ fun x ↦ rfl))⟩

end EllipticRegularity
