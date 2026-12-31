import PDEResLib.EllipticRegularity.Foundations.Geometry.BallFamily
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Energy settings and abstract De Giorgi classes

An `EnergySetting` is a ball family together with, for each ball, a set of **admissible pairs**
`(u, g)` — `g ≥ 0` plays the role of `|∇u|` — closed under restriction, `u ↦ a u + b` (`g ↦ a g`)
and `u ↦ −u`, with `u ∈ Lᵖ` on the ball, satisfying the two inequalities De Giorgi's method uses
(`ν ≥ 1` is the Sobolev gain, `ν = d` in `ℝᵈ`):

* **localized Sobolev inequality**: for `ρ < r`,
  `‖(u−k)₊‖_{Lᵖ(B_ρ)} ≤ S (|B_r ∩ {u>k}| / |B_r|)^{1/ν} (r ‖g‖_{Lᵖ(B_r ∩ {u>k})} + r/(r−ρ)
  ‖(u−k)₊‖_{Lᵖ(B_r)})` (cutoff + Sobolev on the support);
* **isoperimetric (De Giorgi) inequality**: for `k < h` with `|B_r ∩ {u ≤ k}| ≠ 0`,
  `(h−k) |B_r ∩ {u ≥ h}| |B_r ∩ {u ≤ k}|^{1−1/ν} ≤ C_I r |B_r|^{1−1/ν} ∫_{B_r ∩ {k<u<h}} g`.

Instances: `ℝᵈ` with `(u, |∇u|)`, `u ∈ W^{1,p}` (`Elliptic/Euclidean/Setting.lean`); later
weighted (`A₂`, `|y|^a`) settings, Carnot groups, metric measure spaces — each only proves its own
Sobolev and isoperimetric inequalities.

**De Giorgi classes** `DG⁺`, `DG⁻` on `B(x, R)`: Caccioppoli inequalities for all truncations on all
balls inside `B(x, R)`; `dgClass` is the resulting ball class (`isBallClass_dgClass`).

**De Giorgi classes with a source term** (`MemDGPlusSource`, `dgClassSource`): the Caccioppoli
inequalities have an additional term, of size `K r^β` on balls of radius `r`, which comes from the
right side of an equation. Without it (`K = 0`) they are the classes above.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

/-- An **energy setting**: a ball family with admissible pairs `(u, g)` satisfying a localized
Sobolev inequality and an isoperimetric inequality. -/
structure EnergySetting (X : Type*) [MeasurableSpace X] (μ : Measure X) extends BallFamily X μ where
  /-- The integrability exponent `p > 1`. -/
  p : ℝ
  /-- The energy exponent is strictly greater than one. -/
  one_lt_p : 1 < p
  /-- The Sobolev gain `ν ≥ 1` (`ν = d` in `ℝᵈ`). -/
  nu : ℝ
  /-- The dimension parameter in the level-set estimates is at least one. -/
  one_le_nu : 1 ≤ nu
  /-- Admissible pairs `(u, g)` on `B(x, r)`; `g` bounds `|∇u|`. -/
  adm : X → ℝ → Set ((X → ℝ) × (X → ℝ))
  /-- Admissibility passes to smaller balls of positive radius. -/
  adm_restrict : ∀ x r x' r', 0 < r' → ball x' r' ⊆ ball x r → adm x r ⊆ adm x' r'
  /-- Scaling the function by a nonnegative factor scales its gradient bound by the same factor.
  Adding a constant preserves this bound. -/
  adm_affine : ∀ x r, ∀ ug ∈ adm x r, ∀ a b : ℝ, 0 ≤ a →
    ((fun y ↦ a * ug.1 y + b), (fun y ↦ a * ug.2 y)) ∈ adm x r
  /-- Negating an admissible function preserves its gradient bound. -/
  adm_neg : ∀ x r, ∀ ug ∈ adm x r, ((fun y ↦ -ug.1 y), ug.2) ∈ adm x r
  /-- The function in an admissible pair is almost everywhere measurable on its ball. -/
  aemeasurable_fst : ∀ x r, ∀ ug ∈ adm x r, AEMeasurable ug.1 (μ.restrict (ball x r))
  /-- The gradient bound in an admissible pair is almost everywhere measurable on its ball. -/
  aemeasurable_snd : ∀ x r, ∀ ug ∈ adm x r, AEMeasurable ug.2 (μ.restrict (ball x r))
  /-- An admissible gradient bound is pointwise nonnegative. -/
  snd_nonneg : ∀ x r, ∀ ug ∈ adm x r, ∀ y, 0 ≤ ug.2 y
  /-- An admissible function has finite integral of its absolute `p`th power on its ball. -/
  lintegral_lt_top : ∀ x r, ∀ ug ∈ adm x r,
    ∫⁻ y in ball x r, ENNReal.ofReal (|ug.1 y| ^ p) ∂μ < ⊤
  /-- The Sobolev constant `S`. -/
  sobolevConst : ℝ
  /-- The local Sobolev estimate controls a positive truncation on a smaller ball using the
  superlevel measure and the energy on the larger ball. -/
  sobolev : ∀ x r, 0 < r → ∀ ug ∈ adm x r, ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    (∫⁻ y in ball x ρ, ENNReal.ofReal (max (ug.1 y - k) 0 ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal sobolevConst * (μ (ball x r ∩ {y | k < ug.1 y}) / μ (ball x r)) ^ (1 / nu) *
        (ENNReal.ofReal r *
            (∫⁻ y in ball x r ∩ {y | k < ug.1 y}, ENNReal.ofReal (ug.2 y ^ p) ∂μ) ^ (1 / p) +
          ENNReal.ofReal (r / (r - ρ)) *
            (∫⁻ y in ball x r, ENNReal.ofReal (max (ug.1 y - k) 0 ^ p) ∂μ) ^ (1 / p))
  /-- The isoperimetric constant `C_I`. -/
  isoConst : ℝ
  /-- The relative isoperimetric estimate controls the upper level set by the integral of the
  gradient bound between two levels when the lower level set has positive measure. -/
  isoperimetric : ∀ x r, 0 < r → ∀ ug ∈ adm x r, ∀ k h : ℝ, k < h →
    μ {y | y ∈ ball x r ∧ ug.1 y ≤ k} ≠ 0 →
    ENNReal.ofReal (h - k) * μ {y | y ∈ ball x r ∧ h ≤ ug.1 y} *
        μ {y | y ∈ ball x r ∧ ug.1 y ≤ k} ^ (1 - 1 / nu) ≤
      ENNReal.ofReal (isoConst * r) * μ (ball x r) ^ (1 - 1 / nu) *
        ∫⁻ y in ball x r ∩ {y | k < ug.1 y ∧ ug.1 y < h}, ENNReal.ofReal (ug.2 y) ∂μ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (E : EnergySetting X μ)

/-- `(u, g) ∈ DG⁺(B(x, R), γ)`: `∫_{B_ρ(x₀) ∩ {u>k}} gᵖ ≤ γ (r−ρ)^{−p} ∫_{B_r(x₀)} (u−k)₊ᵖ` for all
balls `B_r(x₀) ⊆ B(x, R)`, `ρ < r`, and all levels `k`. -/
def MemDGPlus (γ : ℝ) (x : X) (R : ℝ) (u g : X → ℝ) : Prop :=
  ∀ x₀ r, E.ball x₀ r ⊆ E.ball x R → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∫⁻ y in E.ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ E.p) ∂μ ≤
      ENNReal.ofReal (γ * (r - ρ) ^ (-E.p)) *
        ∫⁻ y in E.ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ

/-- `(u, g) ∈ DG⁻(B(x, R), γ)`: the same for lower truncations `(k − u)₊`. -/
def MemDGMinus (γ : ℝ) (x : X) (R : ℝ) (u g : X → ℝ) : Prop :=
  ∀ x₀ r, E.ball x₀ r ⊆ E.ball x R → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∫⁻ y in E.ball x₀ ρ ∩ {y | u y < k}, ENNReal.ofReal (g y ^ E.p) ∂μ ≤
      ENNReal.ofReal (γ * (r - ρ) ^ (-E.p)) *
        ∫⁻ y in E.ball x₀ r, ENNReal.ofReal (max (k - u y) 0 ^ E.p) ∂μ

/-- `(u, g) ∈ DG⁺(B(x, R), γ)` **with a source term** of size `K r^β` on balls of radius `r`: the
Caccioppoli inequalities of `MemDGPlus` with the additional term
`(K r^β / r)ᵖ |B_r| (|B_r ∩ {u > k}| / |B_r|)^{1−τ}`. -/
def MemDGPlusSource (γ K β τ : ℝ) (x : X) (R : ℝ) (u g : X → ℝ) : Prop :=
  ∀ x₀ r, E.ball x₀ r ⊆ E.ball x R → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∫⁻ y in E.ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ E.p) ∂μ ≤
      ENNReal.ofReal (γ * (r - ρ) ^ (-E.p)) *
          ∫⁻ y in E.ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ +
        ENNReal.ofReal ((K * r ^ β / r) ^ E.p) *
          (μ (E.ball x₀ r) * (μ (E.ball x₀ r ∩ {y | k < u y}) / μ (E.ball x₀ r)) ^ (1 - τ))

/-- The **De Giorgi class** on `B(x, r)`: functions with an admissible `g` such that
`(u, g) ∈ DG⁺ ∩ DG⁻`. -/
def dgClass (γ : ℝ) (x : X) (r : ℝ) : Set (X → ℝ) :=
  {u | ∃ g, (u, g) ∈ E.adm x r ∧ MemDGPlus E γ x r u g ∧ MemDGMinus E γ x r u g}

/-- The **one-sided De Giorgi class with a source term** on `B(x, r)`: functions `u` with an
admissible `g` such that `(u, g)` satisfies `MemDGPlusSource`. -/
def dgPlusClassSource (γ K β τ : ℝ) (x : X) (r : ℝ) : Set (X → ℝ) :=
  {u | ∃ g, (u, g) ∈ E.adm x r ∧ MemDGPlusSource E γ K β τ x r u g}

/-- The **De Giorgi class with a source term** on `B(x, r)`: functions `u` with an admissible `g`
such that `(u, g)` and `(−u, g)` satisfy `MemDGPlusSource`. -/
def dgClassSource (γ K β τ : ℝ) (x : X) (r : ℝ) : Set (X → ℝ) :=
  {u | ∃ g, (u, g) ∈ E.adm x r ∧ MemDGPlusSource E γ K β τ x r u g ∧
    MemDGPlusSource E γ K β τ x r (fun y ↦ -u y) g}

variable {E}

/-- `DG⁻` of `u` is `DG⁺` of `−u` (levels `k ↦ −k`). -/
theorem memDGMinus_iff_memDGPlus_neg {γ : ℝ} {x : X} {R : ℝ} {u g : X → ℝ} :
    MemDGMinus E γ x R u g ↔ MemDGPlus E γ x R (fun y ↦ -u y) g := by
  have hset₁ : ∀ k : ℝ, {y | k < -u y} = {y | u y < -k} := fun k ↦ by
    ext y; exact lt_neg (a := k)
  have hset₂ : ∀ k : ℝ, {y | -k < -u y} = {y | u y < k} := fun k ↦ by
    ext y; exact neg_lt_neg_iff (b := u y)
  have hmax₁ : ∀ (k : ℝ) y, -u y - k = -k - u y := fun k y ↦ by ring
  have hmax₂ : ∀ (k : ℝ) y, -u y - -k = k - u y := fun k y ↦ by ring
  constructor
  · intro h x₀ r hr ρ hρ hρr k
    simpa only [hset₁, hmax₁] using h x₀ r hr ρ hρ hρr (-k)
  · intro h x₀ r hr ρ hρ hρr k
    simpa only [hset₂, hmax₂] using h x₀ r hr ρ hρ hρr (-k)

/-- Without a source term, `MemDGPlusSource` is `MemDGPlus`. -/
theorem memDGPlusSource_zero_iff {γ β τ : ℝ} {x : X} {R : ℝ} {u g : X → ℝ} :
    MemDGPlusSource E γ 0 β τ x R u g ↔ MemDGPlus E γ x R u g := by
  have hp : E.p ≠ 0 := by linarith [E.one_lt_p]
  simp only [MemDGPlusSource, MemDGPlus, zero_mul, zero_div, Real.zero_rpow hp,
    ENNReal.ofReal_zero, add_zero]

/-- The inequalities of `MemDGPlusSource` pass to smaller balls. -/
theorem MemDGPlusSource.mono {γ K β τ : ℝ} {x x' : X} {R R' : ℝ} {u g : X → ℝ}
    (h : MemDGPlusSource E γ K β τ x R u g) (hsub : E.ball x' R' ⊆ E.ball x R) :
    MemDGPlusSource E γ K β τ x' R' u g :=
  fun x₀ r hr ↦ h x₀ r (hr.trans hsub)

/-- `DG⁺` with a source term under monotone affine maps: `(u, g) ↦ (a u + b, a g)` for `a ≥ 0`,
since `(a u + b − k)₊ = a (u − (k − b)/a)₊` and `{a u + b > k} = {u > (k − b)/a}` for `a > 0`; for
`a = 0` the left side vanishes. The size `K` of the source term is multiplied by `a`. -/
theorem MemDGPlusSource.affine {γ K β τ : ℝ} {x : X} {R : ℝ} {u g : X → ℝ}
    (h : MemDGPlusSource E γ K β τ x R u g) (hK : 0 ≤ K) (hg : ∀ y, 0 ≤ g y) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    MemDGPlusSource E γ (a * K) β τ x R (fun y ↦ a * u y + b) (fun y ↦ a * g y) := by
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  intro x₀ r hr ρ hρ hρr k
  have hr0 : 0 < r := hρ.trans hρr
  rcases ha.eq_or_lt with rfl | ha
  · simp [Real.zero_rpow hp.ne']
  have hset : {y | k < a * u y + b} = {y | (k - b) / a < u y} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, div_lt_iff₀ ha]
    constructor <;> intro <;> linarith
  have hL : ∀ y, ENNReal.ofReal ((a * g y) ^ E.p) =
      ENNReal.ofReal (a ^ E.p) * ENNReal.ofReal (g y ^ E.p) := fun y ↦ by
    rw [Real.mul_rpow ha.le (hg y), ENNReal.ofReal_mul (by positivity)]
  have hR' : ∀ y, ENNReal.ofReal (max (a * u y + b - k) 0 ^ E.p) =
      ENNReal.ofReal (a ^ E.p) * ENNReal.ofReal (max (u y - (k - b) / a) 0 ^ E.p) := fun y ↦ by
    have : a * u y + b - k = a * (u y - (k - b) / a) := by field_simp; ring
    rw [this, ← mul_zero a, ← mul_max_of_nonneg _ _ ha.le, mul_zero,
      Real.mul_rpow ha.le (le_max_right _ _), ENNReal.ofReal_mul (by positivity)]
  have hS : ENNReal.ofReal ((a * K * r ^ β / r) ^ E.p) =
      ENNReal.ofReal (a ^ E.p) * ENNReal.ofReal ((K * r ^ β / r) ^ E.p) := by
    rw [show a * K * r ^ β / r = a * (K * r ^ β / r) by ring,
      Real.mul_rpow ha.le (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp only [hset, hL, hR', hS]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_left_comm, mul_assoc (ENNReal.ofReal (a ^ E.p)), ← mul_add]
  gcongr
  exact h x₀ r hr ρ hρ hρr _

/-- `DG⁺` under monotone affine maps: `(u, g) ↦ (a u + b, a g)` for `a ≥ 0`. -/
theorem MemDGPlus.affine {γ : ℝ} {x : X} {R : ℝ} {u g : X → ℝ} (h : MemDGPlus E γ x R u g)
    (hg : ∀ y, 0 ≤ g y) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    MemDGPlus E γ x R (fun y ↦ a * u y + b) (fun y ↦ a * g y) := by
  have := (memDGPlusSource_zero_iff (β := 0) (τ := 0).2 h).affine le_rfl hg ha b
  rw [mul_zero] at this
  exact memDGPlusSource_zero_iff.1 this

/-- Without a source term, `dgClassSource` is `dgClass`. -/
theorem dgClassSource_zero {γ β τ : ℝ} {x : X} {r : ℝ} :
    dgClassSource E γ 0 β τ x r = dgClass E γ x r := by
  simp only [dgClassSource, dgClass, memDGPlusSource_zero_iff, memDGMinus_iff_memDGPlus_neg]

/-- Functions of the De Giorgi class are in the one-sided class. -/
theorem dgClassSource_subset_dgPlusClassSource {γ K β τ : ℝ} {x : X} {r : ℝ} :
    dgClassSource E γ K β τ x r ⊆ dgPlusClassSource E γ K β τ x r :=
  fun _ ⟨g, hadm, h₁, _⟩ ↦ ⟨g, hadm, h₁⟩

/-- The negative of a function of the De Giorgi class is in the one-sided class. -/
theorem neg_mem_dgPlusClassSource {γ K β τ : ℝ} {x : X} {r : ℝ} {u : X → ℝ}
    (hu : u ∈ dgClassSource E γ K β τ x r) : (fun y ↦ -u y) ∈ dgPlusClassSource E γ K β τ x r :=
  hu.elim fun g ⟨hadm, _, h₂⟩ ↦ ⟨g, E.adm_neg x r _ hadm, h₂⟩

/-- The one-sided class with a source term passes to smaller balls. -/
theorem dgPlusClassSource_restrict {γ K β τ : ℝ} {z z' : X} {r r' : ℝ} (hr' : 0 < r')
    (hsub : E.ball z' r' ⊆ E.ball z r) {u : X → ℝ} (hu : u ∈ dgPlusClassSource E γ K β τ z r) :
    u ∈ dgPlusClassSource E γ K β τ z' r' :=
  hu.elim fun g ⟨hadm, h⟩ ↦ ⟨g, E.adm_restrict z r z' r' hr' hsub hadm, h.mono hsub⟩

/-- The one-sided class with a source term under `u ↦ a u + b`, `a ≥ 0`: the source term is
multiplied by `a`. -/
theorem dgPlusClassSource_affine {γ K β τ : ℝ} {z : X} {r : ℝ} (hK : 0 ≤ K) {u : X → ℝ}
    (hu : u ∈ dgPlusClassSource E γ K β τ z r) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (fun y ↦ a * u y + b) ∈ dgPlusClassSource E γ (a * K) β τ z r :=
  hu.elim fun g ⟨hadm, h⟩ ↦ ⟨fun y ↦ a * g y, E.adm_affine z r _ hadm a b ha,
    h.affine hK (E.snd_nonneg z r _ hadm) ha b⟩

/-- The class with a source term passes to smaller balls. -/
theorem dgClassSource_restrict {γ K β τ : ℝ} {z z' : X} {r r' : ℝ} (hr' : 0 < r')
    (hsub : E.ball z' r' ⊆ E.ball z r) {u : X → ℝ} (hu : u ∈ dgClassSource E γ K β τ z r) :
    u ∈ dgClassSource E γ K β τ z' r' := by
  obtain ⟨g, hadm, h₁, h₂⟩ := hu
  exact ⟨g, E.adm_restrict z r z' r' hr' hsub hadm, h₁.mono hsub, h₂.mono hsub⟩

/-- The class with a source term under `u ↦ a u + b`, `a ≥ 0`: the source term is multiplied by
`a`. -/
theorem dgClassSource_affine {γ K β τ : ℝ} {z : X} {r : ℝ} (hK : 0 ≤ K) {u : X → ℝ}
    (hu : u ∈ dgClassSource E γ K β τ z r) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (fun y ↦ a * u y + b) ∈ dgClassSource E γ (a * K) β τ z r := by
  obtain ⟨g, hadm, h₁, h₂⟩ := hu
  have hg := E.snd_nonneg z r _ hadm
  refine ⟨fun y ↦ a * g y, E.adm_affine z r _ hadm a b ha, h₁.affine hK hg ha b, ?_⟩
  have := h₂.affine hK hg ha (-b)
  convert this using 2 with y
  ring

/-- The class with a source term is closed under `u ↦ −u`. -/
theorem dgClassSource_neg {γ K β τ : ℝ} {z : X} {r : ℝ} {u : X → ℝ}
    (hu : u ∈ dgClassSource E γ K β τ z r) : (fun y ↦ -u y) ∈ dgClassSource E γ K β τ z r := by
  obtain ⟨g, hadm, h₁, h₂⟩ := hu
  exact ⟨g, E.adm_neg z r _ hadm, h₂, by simpa only [neg_neg] using h₁⟩

variable (E) in
/-- De Giorgi classes form a ball class. -/
theorem isBallClass_dgClass (γ : ℝ) : IsBallClass E.toBallFamily (dgClass E γ) := by
  have e : dgClass E γ = dgClassSource E γ 0 0 0 := by
    funext x r
    exact dgClassSource_zero.symm
  rw [e]
  refine ⟨fun z r z' r' hr' hsub u ↦ dgClassSource_restrict hr' hsub, fun z r u hu a b ha ↦ ?_,
    fun z r u ↦ dgClassSource_neg⟩
  simpa only [mul_zero] using dgClassSource_affine le_rfl hu ha b

end EllipticRegularity
