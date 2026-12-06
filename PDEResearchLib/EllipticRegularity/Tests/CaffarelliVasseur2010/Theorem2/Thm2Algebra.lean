import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Proposition5
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.Oscillation

/-!
# Theorem 2, helpers: the extended problem under affine changes of variables

Pointwise and measure-theoretic identities for the terms of `LocalEnergyDrift` under the affine
map `q ↦ (c, 0) + r q` of `ℝᴺ × ℝ` (`affP c r`), the level shift `θ ↦ θ + c`, and the partial
derivatives of a jointly `C¹` cutoff family.

* `poissonExt_comp_add`, `poissonExt_comp_affine` — `(θ(c + r ·))*(q) = θ*((c, 0) + r q)`;
* `poissonExt_add_const` — `(θ + c)* = θ* + c` on the half-space (`θ ∈ Lᵖ`);
* `truncGradSq_affP`, `cutoffGradSq_affP` — the gradient terms scale by `r⁻²`;
* `deriv_eq_fderiv_uncurry`, `fderiv_eq_fderiv_uncurry` — partial derivatives of `uncurry η`;
* `lintegral_E_affine`, `integral_E_affine`, `lintegral_H_affine`, `lintegral_Ioc_affine`,
  `integral_Ioc_affine` — changes of variables in the integrals;
* `LocalEnergyDrift.mono` — restriction to a smaller cylinder.
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal

open PDEResLib.Laplace (halfSpacePoissonKernel integrable_halfSpacePoissonKernel
  integrable_halfSpacePoissonKernel_sub_mul integral_halfSpacePoissonKernel isOpen_lt_snd
  poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Points -/

theorem pt_add (a c : E) (b d : ℝ) : pt a b + pt c d = pt (a + c) (b + d) := by
  simp only [pt, ← WithLp.toLp_add, Prod.mk_add_mk]

theorem smul_pt (r : ℝ) (a : E) (b : ℝ) : r • pt a b = pt (r • a) (r * b) := by
  simp only [pt, ← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul]

theorem pt_sub (a c : E) (b d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := by
  simp only [pt, ← WithLp.toLp_sub, Prod.mk_sub_mk]

theorem ofLp_pt (a : E) (b : ℝ) : WithLp.ofLp (pt a b) = (a, b) := rfl

theorem pt_ofLp (p : P) : pt (WithLp.ofLp p).1 (WithLp.ofLp p).2 = p := rfl

/-- The affine map `q ↦ (c, 0) + r q` of `ℝᴺ × ℝ`. -/
def affP (c : E) (r : ℝ) (q : P) : P := pt c 0 + r • q

theorem affP_pt (c : E) (r : ℝ) (y : E) (z : ℝ) : affP c r (pt y z) = pt (c + r • y) (r * z) := by
  simp only [affP, smul_pt, pt_add, zero_add]

theorem ofLp_affP (c : E) (r : ℝ) (q : P) :
    WithLp.ofLp (affP c r q) = (c + r • (WithLp.ofLp q).1, r * (WithLp.ofLp q).2) := by
  rw [← pt_ofLp q, affP_pt]; rfl

theorem affP_mem_upperHalfSpace {c : E} {r : ℝ} (hr : 0 < r) {q : P} :
    affP c r q ∈ upperHalfSpace E ↔ q ∈ upperHalfSpace E := by
  simp only [upperHalfSpace, mem_setOf_eq, ofLp_affP]
  exact mul_pos_iff_of_pos_left hr

theorem continuous_affP (c : E) (r : ℝ) : Continuous (affP c r) := by
  unfold affP; fun_prop

theorem measurable_affP (c : E) (r : ℝ) : Measurable (affP c r) := (continuous_affP c r).measurable

/-- The inverse affine map. -/
theorem affP_inv (c : E) {r : ℝ} (hr : r ≠ 0) (p : P) : affP c r (r⁻¹ • (p - pt c 0)) = p := by
  simp only [affP, smul_inv_smul₀ hr, add_sub_cancel]

theorem inv_affP (c : E) {r : ℝ} (hr : r ≠ 0) (q : P) : r⁻¹ • (affP c r q - pt c 0) = q := by
  simp only [affP, add_sub_cancel_left, inv_smul_smul₀ hr]

/-! ### The harmonic extension -/

/-- **Translation**: `(θ(c + ·))*(p) = θ*((c, 0) + p)`. -/
theorem poissonExt_comp_add (θ : E → ℝ) (c : E) (p : P) :
    poissonExtension (fun y => θ (c + y)) p = poissonExtension θ (pt c 0 + p) := by
  have hz : (WithLp.ofLp (pt c 0 + p)).2 = (WithLp.ofLp p).2 := by
    simp [pt]
  have hx : (WithLp.ofLp (pt c 0 + p)).1 = c + (WithLp.ofLp p).1 := by
    simp [pt]
  by_cases h : 0 < (WithLp.ofLp p).2
  · rw [poissonExtension, if_pos h, poissonExtension, if_pos (hz ▸ h), hz, hx]
    conv_rhs => rw [← integral_add_left_eq_self _ c]
    congr 1; funext y; rw [add_sub_add_left_eq_sub]
  · rw [poissonExtension, if_neg h, poissonExtension, if_neg (hz ▸ h)]

/-- **Translation and dilation**: `(θ(c + r ·))*(q) = θ*((c, 0) + r q)`. -/
theorem poissonExt_comp_affine {r : ℝ} (hr : 0 < r) (θ : E → ℝ) (c : E) (q : P) :
    poissonExtension (fun y => θ (c + r • y)) q = poissonExtension θ (affP c r q) := by
  have h := poissonExt_comp_smul (r := r⁻¹) (inv_pos.2 hr) (θ := fun y => θ (c + y)) q
  simp only [inv_inv] at h
  rw [h, poissonExt_comp_add, affP]

/-- **Level shift**: `(θ + c)* = θ* + c` on the half-space, for `θ ∈ Lᵖ`. -/
theorem poissonExt_add_const {q : ℝ≥0∞} [Fact (1 ≤ q)] {θ : E → ℝ} (hθ : MemLp θ q) (c : ℝ)
    {p : P} (hp : p ∈ upperHalfSpace E) :
    poissonExtension (fun y => θ y + c) p = poissonExtension θ p + c := by
  have hz : 0 < (WithLp.ofLp p).2 := hp
  rw [poissonExtension, if_pos hz, poissonExtension, if_pos hz]
  simp_rw [mul_add]
  rw [integral_add (integrable_halfSpacePoissonKernel_sub_mul hθ hz _)
    (((integrable_halfSpacePoissonKernel hz).comp_sub_left _).mul_const c), integral_mul_const,
    integral_sub_left_eq_self (halfSpacePoissonKernel E
        _) volume, integral_halfSpacePoissonKernel hz, one_mul]

/-! ### Derivatives under affine maps -/

/-- The derivative of `p ↦ ζ(r⁻¹ (p − c))` at `c + r q` is `r⁻¹ ∇ζ(q)`. -/
theorem fderiv_pullP (ζ : P → ℝ) (c : E) {r : ℝ} (hr : r ≠ 0) (q : P) :
    fderiv ℝ (fun p => ζ (r⁻¹ • (p - pt c 0))) (affP c r q) = r⁻¹ • fderiv ℝ ζ q := by
  have : (fun p => ζ (r⁻¹ • (p - pt c 0))) = fun p => (fun p => ζ (r⁻¹ • p)) (p + (-pt c 0)) := by
    funext p; simp [sub_eq_add_neg]
  rw [this, fderiv_comp_add_right (f := fun p => ζ (r⁻¹ • p)),
    fderiv_comp_smul (f := ζ) (c := r⁻¹)]
  simp only [affP, add_neg_cancel_comm, inv_smul_smul₀ hr]

/-- The derivative of `q ↦ F(c + r q)` is `r ∇F(c + r q)`. -/
theorem fderiv_comp_affP (F : P → ℝ) (c : E) (r : ℝ) (q : P) :
    fderiv ℝ (fun q => F (affP c r q)) q = r • fderiv ℝ F (affP c r q) := by
  have : (fun q => F (affP c r q)) = fun q => (fun p => F (pt c 0 + p)) (r • q) := by
    funext q; rfl
  rw [this, fderiv_comp_smul (f := fun p => F (pt c 0 + p)) (c := r), fderiv_comp_add_left]
  rfl

/-- `|∇(η (F − k)₊)|²` under the affine map: `r⁻²` times the value for the pulled-back data. -/
theorem truncGradSq_affP (ζ F : P → ℝ) (c : E) {r : ℝ} (hr : r ≠ 0) (k : ℝ) (q : P) :
    truncGradSq (fun p => ζ (r⁻¹ • (p - pt c 0))) F k (affP c r q) =
      r⁻¹ ^ 2 * truncGradSq ζ (fun q => F (affP c r q)) k q := by
  have hF : fderiv ℝ F (affP c r q) = r⁻¹ • fderiv ℝ (fun q => F (affP c r q)) q := by
    rw [fderiv_comp_affP, smul_smul, inv_mul_cancel₀ hr, one_smul]
  simp only [truncGradSq, fderiv_pullP ζ c hr q, hF, inv_affP c hr q, smul_comm _ r⁻¹, ← smul_add,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- `|∇η|² (F − k)₊²` under the affine map. -/
theorem cutoffGradSq_affP (ζ F : P → ℝ) (c : E) {r : ℝ} (hr : r ≠ 0) (k : ℝ) (q : P) :
    cutoffGradSq (fun p => ζ (r⁻¹ • (p - pt c 0))) F k (affP c r q) =
      r⁻¹ ^ 2 * cutoffGradSq ζ (fun q => F (affP c r q)) k q := by
  simp only [cutoffGradSq, fderiv_pullP ζ c hr q, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-! ### Level shifts -/

theorem max_add_sub (a c k : ℝ) : max (a + c - k) 0 = max (a - (k - c)) 0 := by
  congr 1; ring

/-! ### Partial derivatives of a jointly differentiable family -/

/-- `∂ₛ η(s, q) = Dη(s, q)(1, 0)`. -/
theorem deriv_eq_fderiv_uncurry {η : ℝ → P → ℝ} {s : ℝ} {q : P}
    (h : DifferentiableAt ℝ (Function.uncurry η) (s, q)) :
    deriv (fun s => η s q) s = fderiv ℝ (Function.uncurry η) (s, q) (1, 0) := by
  have h1 : HasFDerivAt (fun s : ℝ => (s, q)) (ContinuousLinearMap.inl ℝ ℝ P) s :=
    hasFDerivAt_prodMk_left s q
  have := h.hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt
  rw [show (fun s => η s q) = Function.uncurry η ∘ fun s : ℝ => (s, q) from rfl, this.deriv]
  rfl

/-- `∇_q η(s, q) w = Dη(s, q)(0, w)`. -/
theorem fderiv_eq_fderiv_uncurry {η : ℝ → P → ℝ} {s : ℝ} {q : P}
    (h : DifferentiableAt ℝ (Function.uncurry η) (s, q)) (w : P) :
    fderiv ℝ (η s) q w = fderiv ℝ (Function.uncurry η) (s, q) (0, w) := by
  have h1 : HasFDerivAt (fun q : P => (s, q)) (ContinuousLinearMap.inr ℝ ℝ P) q :=
    hasFDerivAt_prodMk_right s q
  have := h.hasFDerivAt.comp q h1
  rw [show η s = Function.uncurry η ∘ fun q : P => (s, q) from rfl, this.fderiv]
  rfl

/-! ### Changes of variables in the integrals -/

/-- `∫⁻ f = rᴺ ∫⁻ f(c + r y)`. -/
theorem lintegral_E_affine {r : ℝ} (hr : 0 < r) (c : E) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x = ENNReal.ofReal (r ^ N) * ∫⁻ y, f (c + r • y) := by
  have h := lintegral_comp_smul_addHaar (volume : Measure E) (fun y => f (c + y)) hr.ne'
  rw [lintegral_add_left_eq_self (fun y => f y) c, finrank_euclideanSpace_fin] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- `∫ f = rᴺ ∫ f(c + r y)`. -/
theorem integral_E_affine {r : ℝ} (hr : 0 < r) (c : E) (f : E → ℝ) :
    ∫ x, f x = r ^ N * ∫ y, f (c + r • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E) (fun y => f (c + y)) r
    (hR := hr.le)
  rw [integral_add_left_eq_self (fun y => f y) c, finrank_euclideanSpace_fin, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The half-space is invariant under horizontal translations. -/
theorem lintegral_H_add_left (c : E) (f : P → ℝ≥0∞) :
    ∫⁻ p in upperHalfSpace E, f (pt c 0 + p) = ∫⁻ p in upperHalfSpace E, f p := by
  have hH : MeasurableSet (upperHalfSpace E) := (isOpen_lt_snd 0).measurableSet
  rw [← lintegral_indicator hH, ← lintegral_indicator hH, ← lintegral_add_left_eq_self
    ((upperHalfSpace E).indicator f) (pt c 0)]
  congr 1; funext p
  have hmem : pt c 0 + p ∈ upperHalfSpace E ↔ p ∈ upperHalfSpace E := by
    simp [upperHalfSpace, pt]
  by_cases hp : p ∈ upperHalfSpace E
  · rw [indicator_of_mem hp, indicator_of_mem (hmem.2 hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hmem.1 h))]

/-- `∫⁻_{z>0} f = r^{N+1} ∫⁻_{z>0} f((c, 0) + r q)`. -/
theorem lintegral_H_affine {r : ℝ} (hr : 0 < r) (c : E) (f : P → ℝ≥0∞) :
    ∫⁻ p in upperHalfSpace E, f p =
      ENNReal.ofReal (r ^ (N + 1)) * ∫⁻ q in upperHalfSpace E, f (affP c r q) := by
  have h := lintegral_H_comp_inv_smul (N := N) (r := r⁻¹) (inv_pos.2 hr) (fun p => f (pt c 0 + p))
  simp only [inv_inv] at h
  rw [lintegral_H_add_left] at h
  rw [show (fun q => f (affP c r q)) = fun q => f (pt c 0 + r • q) from rfl, h, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_pow, mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- `∫⁻_{(t₁, t₂]} G = r ∫⁻_{(s₁, s₂]} G(t₀ + r s)`. -/
theorem lintegral_Ioc_affine {r : ℝ} (hr : 0 < r) (t₀ s₁ s₂ : ℝ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioc (t₀ + r * s₁) (t₀ + r * s₂), G t =
      ENNReal.ofReal r * ∫⁻ s in Ioc s₁ s₂, G (t₀ + r * s) := by
  have hI : ∀ s, s ∈ Ioc s₁ s₂ ↔ t₀ + r * s ∈ Ioc (t₀ + r * s₁) (t₀ + r * s₂) := fun s => by
    simp only [mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
  have hind : ∀ s, (Ioc s₁ s₂).indicator (fun s => G (t₀ + r * s)) s =
      (Ioc (t₀ + r * s₁) (t₀ + r * s₂)).indicator G (t₀ + r * s) := fun s => by
    by_cases hs : s ∈ Ioc s₁ s₂
    · rw [indicator_of_mem hs, indicator_of_mem ((hI s).1 hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs ((hI s).2 h))]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  simp_rw [hind]
  have h := lintegral_comp_smul_addHaar (volume : Measure ℝ)
    (fun t => (Ioc (t₀ + r * s₁) (t₀ + r * s₂)).indicator G (t₀ + t)) hr.ne'
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at h
  rw [h, lintegral_add_left_eq_self (fun t => (Ioc (t₀ + r * s₁) (t₀ + r * s₂)).indicator G t) t₀,
    ← mul_assoc, ← ENNReal.ofReal_mul hr.le, abs_of_pos hr, mul_inv_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul]

/-- `∫_{(t₁, t₂]} G = r ∫_{(s₁, s₂]} G(t₀ + r s)` for `s₁ ≤ s₂`. -/
theorem integral_Ioc_affine {r : ℝ} (hr : 0 < r) (t₀ : ℝ) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    (G : ℝ → ℝ) :
    ∫ t in Ioc (t₀ + r * s₁) (t₀ + r * s₂), G t = r * ∫ s in Ioc s₁ s₂, G (t₀ + r * s) := by
  rw [← intervalIntegral.integral_of_le h12, ← intervalIntegral.integral_of_le (by nlinarith),
    intervalIntegral.integral_comp_add_mul _ hr.ne', smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]

/-! ### Restriction of `LocalEnergyDrift` -/

/-- The localized energy inequalities with drift restrict to smaller cylinders. -/
theorem LocalEnergyDrift.mono {θ : ℝ → E → ℝ} {v : ℝ → E → E} {a b R a' b' R' : ℝ}
    (h : LocalEnergyDrift θ v a b R) (ha : a ≤ a') (hb : b' ≤ b) (hR : R' ≤ R) :
    LocalEnergyDrift θ v a' b' R' := by
  intro k η hη hbox
  have hbox' : ∀ t, IsBoxCutoff R (η t) := fun t =>
    ⟨(hbox t).1, (hbox t).2.1, (hbox t).2.2.trans fun p hp =>
      ⟨BMO.cube_mono 0 hR hp.1, hp.2.trans_le hR⟩⟩
  exact (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) (h k η hη hbox')).mono
    fun t₁ ht t₂ h12 h2 => ht t₂ h12 (h2.trans hb)

end CaffarelliVasseur2010
