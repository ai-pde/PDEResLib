import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.EllipticOperators

/-!
# Semicontinuous viscosity sub- and supersolutions of nonlocal equations
 Comparison and existence theorems need viscosity subsolutions which are only upper semicontinuous
and supersolutions which are only lower semicontinuous. This file defines them for a general
nonlocal operator `I`, and collects the order properties of elliptic operators used with them.

## Main definitions

* `IsNonlocalUpperSub σ I f Ω u`: upper semicontinuous viscosity subsolutions of `I u ≥ f` in `Ω`.
* `IsNonlocalLowerSuper σ I f Ω u`: lower semicontinuous viscosity supersolutions of `I u ≤ f`.
* `IsTranslationInvariant I`: the operator commutes with translations.
* `HasTranslationModulus σ I Ω ω`: the operator commutes with translations by `a` up to `ω(|a|)`.

## Main results

* `isNonlocalElliptic_nonlocalPucciPlus`, `isNonlocalElliptic_nonlocalPucciMinus`: the extremal
  operators are elliptic.
* `IsNonlocalElliptic.le_of_touch`: `I v ≤ I w` at a point where `v ≤ w` touch.
* `IsNonlocalElliptic.sub_le_integral`: an upper bound of `I v − I w` from an upper bound of the
  second differences of `v − w`.
* `isNonlocalViscSol_iff`: a viscosity solution is a function which is both.

## References

* G. Barles, C. Imbert, *Second-order elliptic integro-differential equations: viscosity solutions'
  theory revisited*, Ann. Inst. H. Poincaré Anal. Non Linéaire 25 (2008).
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### Definitions -/

/-- Operators commuting with translations: `I (v(· + a))(x) = I v(x + a)`. -/
def IsTranslationInvariant (I : (E → ℝ) → E → ℝ) : Prop :=
  ∀ (v : E → ℝ) (a x : E), I (fun y ↦ v (y + a)) x = I v (x + a)

/-- **Operators which almost commute with translations** in `Ω`: `|I (v(· + a))(x) − I v(x + a)|` is
at most `ω(|a|)`, uniformly in `v`, with `ω(t) → 0` for `t → 0`. An example is the infimum of
translation invariant operators plus equicontinuous functions of `x`. -/
def HasTranslationModulus (σ : ℝ) (I : (E → ℝ) → E → ℝ) (Ω : Set E) (ω : ℝ → ℝ) : Prop :=
  Filter.Tendsto ω (nhds 0) (nhds 0) ∧ ∀ x ∈ Ω, ∀ a : E, x + a ∈ Ω → ∀ v : E → ℝ,
    IsNonlocalAdmissible σ v (x + a) → |I (fun y ↦ v (y + a)) x - I v (x + a)| ≤ ω ‖a‖

open Classical in
/-- **Upper semicontinuous viscosity subsolutions** `I u ≥ f` in `Ω`. -/
def IsNonlocalUpperSub (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableWeighted σ u ∧ UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, u y ≤ φ y) → f x ≤ I (N.piecewise φ u) x

open Classical in
/-- **Lower semicontinuous viscosity supersolutions** `I u ≤ f` in `Ω`. -/
def IsNonlocalLowerSuper (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) :
    Prop :=
  IntegrableWeighted σ u ∧ LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, φ y ≤ u y) → I (N.piecewise φ u) x ≤ f x

/-- Continuous viscosity subsolutions are upper semicontinuous viscosity subsolutions. -/
theorem IsNonlocalViscSub.isNonlocalUpperSub (h : IsNonlocalViscSub σ I f Ω u) :
    IsNonlocalUpperSub σ I f Ω u :=
  ⟨h.1, h.2.1.upperSemicontinuousOn, h.2.2⟩

/-- Continuous viscosity supersolutions are lower semicontinuous viscosity supersolutions. -/
theorem IsNonlocalViscSuper.isNonlocalLowerSuper (h : IsNonlocalViscSuper σ I f Ω u) :
    IsNonlocalLowerSuper σ I f Ω u :=
  ⟨h.1, h.2.1.lowerSemicontinuousOn, h.2.2⟩

/-- **Viscosity solutions** are the functions which are upper semicontinuous subsolutions and lower
semicontinuous supersolutions. -/
theorem isNonlocalViscSol_iff :
    IsNonlocalViscSol σ I f Ω u ↔
      IsNonlocalUpperSub σ I f Ω u ∧ IsNonlocalLowerSuper σ I f Ω u := by
  refine ⟨fun h ↦ ⟨h.1.isNonlocalUpperSub, h.2.isNonlocalLowerSuper⟩, fun h ↦ ?_⟩
  have hc : ContinuousOn u Ω :=
    continuousOn_iff_lower_upperSemicontinuousOn.2 ⟨h.2.2.1, h.1.2.1⟩
  exact ⟨⟨h.1.1, hc, h.1.2.2⟩, h.2.1, hc, h.2.2.2⟩

/-- `−u` is a supersolution of the reflected operator `v ↦ −I(−v)` if `u` is a subsolution. -/
theorem IsNonlocalUpperSub.neg (h : IsNonlocalUpperSub σ I f Ω u) :
    IsNonlocalLowerSuper σ (fun v x ↦ -I (fun y ↦ -v y) x) (fun x ↦ -f x) Ω (fun x ↦ -u x) :=
  ⟨h.1.neg, fun x hx c hc ↦ (h.2.1 x hx (-c) (lt_neg_of_lt_neg hc)).mono fun y hy ↦
    lt_neg_of_lt_neg hy, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ by
    simpa only [neg_piecewise_neg] using neg_le_neg (h.2.2 x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg
      (by simpa only [abs_neg] using hM) (by simp [hφx]) fun y hy ↦ le_neg_of_le_neg (hφu y hy))⟩

/-- `−u` is a subsolution of the reflected operator `v ↦ −I(−v)` if `u` is a supersolution. -/
theorem IsNonlocalLowerSuper.neg (h : IsNonlocalLowerSuper σ I f Ω u) :
    IsNonlocalUpperSub σ (fun v x ↦ -I (fun y ↦ -v y) x) (fun x ↦ -f x) Ω (fun x ↦ -u x) :=
  ⟨h.1.neg, fun x hx c hc ↦ (h.2.1 x hx (-c) (neg_lt_of_neg_lt hc)).mono fun y hy ↦
    neg_lt_of_neg_lt hy, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ by
    simpa only [neg_piecewise_neg] using neg_le_neg (h.2.2 x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg
      (by simpa only [abs_neg] using hM) (by simp [hφx]) fun y hy ↦ neg_le_of_neg_le (hφu y hy))⟩

/-- Subsolutions on smaller sets with smaller right-hand sides. -/
theorem IsNonlocalUpperSub.mono {σ : ℝ} {f u : E → ℝ} {I : (E → ℝ) → E → ℝ}
    {Ω : Set E} (h : IsNonlocalUpperSub σ I f Ω u) {Ω' : Set E} (hΩ : Ω' ⊆ Ω)
    {g : E → ℝ} (hg : ∀ x ∈ Ω', g x ≤ f x) : IsNonlocalUpperSub σ I g Ω' u :=
  ⟨h.1, h.2.1.mono hΩ, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
    (hg x hx).trans (h.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ) φ hφ hM hφx hle)⟩

/-- Supersolutions on smaller sets with larger right-hand sides. -/
theorem IsNonlocalLowerSuper.mono {σ : ℝ} {f u : E → ℝ} {I : (E → ℝ) → E → ℝ}
    {Ω : Set E} (h : IsNonlocalLowerSuper σ I f Ω u) {Ω' : Set E} (hΩ : Ω' ⊆ Ω)
    {g : E → ℝ} (hg : ∀ x ∈ Ω', f x ≤ g x) : IsNonlocalLowerSuper σ I g Ω' u :=
  ⟨h.1, h.2.1.mono hΩ, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
    (h.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ) φ hφ hM hφx hle).trans (hg x hx)⟩

/-- Viscosity solutions on smaller sets. -/
theorem IsNonlocalViscSol.mono (h : IsNonlocalViscSol σ I f Ω u) {Ω' : Set E} (hΩ : Ω' ⊆ Ω) :
    IsNonlocalViscSol σ I f Ω' u :=
  ⟨⟨h.1.1, h.1.2.1.mono hΩ, fun x hx N hN hxN hNΩ ↦ h.1.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ)⟩,
    h.2.1, h.2.2.1.mono hΩ, fun x hx N hN hxN hNΩ ↦ h.2.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ)⟩

/-! ### Translation invariance -/

/-- Second differences commute with translations. -/
theorem secondDiff_comp_add (v : E → ℝ) (a x y : E) :
    secondDiff (fun z ↦ v (z + a)) x y = secondDiff v (x + a) y := by
  simp only [secondDiff]
  rw [add_right_comm, sub_add_eq_add_sub]

/-- The operator `𝓜⁺` commutes with translations. -/
theorem isTranslationInvariant_nonlocalPucciPlus (σ lam Lam : ℝ) :
    IsTranslationInvariant (nonlocalPucciPlus (d := d) σ lam Lam) := fun v a x ↦ by
  simp only [nonlocalPucciPlus, secondDiff_comp_add]

/-- The operator `𝓜⁻` commutes with translations. -/
theorem isTranslationInvariant_nonlocalPucciMinus (σ lam Lam : ℝ) :
    IsTranslationInvariant (nonlocalPucciMinus (d := d) σ lam Lam) := fun v a x ↦ by
  simp only [nonlocalPucciMinus, secondDiff_comp_add]

/-- Linear operators with kernel `K(y)` commute with translations. -/
theorem isTranslationInvariant_linearNonlocal (K : E → ℝ) :
    IsTranslationInvariant (linearNonlocal fun _ : E ↦ K) := fun v a x ↦ by
  simp only [linearNonlocal, secondDiff_comp_add]

/-- Suprema of translation invariant operators are translation invariant. -/
theorem IsTranslationInvariant.iSup {ι : Sort*} {J : ι → (E → ℝ) → E → ℝ}
    (h : ∀ i, IsTranslationInvariant (J i)) :
    IsTranslationInvariant fun v x ↦ ⨆ i, J i v x := fun v a x ↦ by
  simp only [h _ v a x]

/-- Infima of translation invariant operators are translation invariant. -/
theorem IsTranslationInvariant.iInf {ι : Sort*} {J : ι → (E → ℝ) → E → ℝ}
    (h : ∀ i, IsTranslationInvariant (J i)) :
    IsTranslationInvariant fun v x ↦ ⨅ i, J i v x := fun v a x ↦ by
  simp only [h _ v a x]

/-- The reflected operator `v ↦ −I(−v)` of a translation invariant operator is translation
invariant. -/
theorem IsTranslationInvariant.neg (h : IsTranslationInvariant I) :
    IsTranslationInvariant fun v x ↦ -I (fun y ↦ -v y) x := fun v a x ↦ by
  beta_reduce
  rw [h (fun y ↦ -v y) a x]

/-- Translation invariant operators have the modulus zero. -/
theorem IsTranslationInvariant.hasTranslationModulus (h : IsTranslationInvariant I) (σ : ℝ)
    (Ω : Set E) : HasTranslationModulus σ I Ω fun _ ↦ 0 :=
  ⟨tendsto_const_nhds, fun x _ a _ v _ ↦ by rw [h v a x, sub_self, abs_zero]⟩

/-- The reflected operator `v ↦ −I(−v)` has the same modulus. -/
theorem HasTranslationModulus.neg {ω : ℝ → ℝ} (h : HasTranslationModulus σ I Ω ω) :
    HasTranslationModulus σ (fun v x ↦ -I (fun y ↦ -v y) x) Ω ω :=
  ⟨h.1, fun x hx a hxa v hv ↦ by
    have := h.2 x hx a hxa (fun y ↦ -v y) hv.neg
    rwa [neg_sub_neg, abs_sub_comm]⟩

/-- The modulus on smaller sets. -/
theorem HasTranslationModulus.mono {ω : ℝ → ℝ} (h : HasTranslationModulus σ I Ω ω) {Ω' : Set E}
    (hΩ : Ω' ⊆ Ω) : HasTranslationModulus σ I Ω' ω :=
  ⟨h.1, fun x hx a hxa ↦ h.2 x (hΩ hx) a (hΩ hxa)⟩

/-- A translation invariant operator is constant at the function `0`. -/
theorem IsTranslationInvariant.apply_zero (h : IsTranslationInvariant I) (x : E) :
    I 0 x = I 0 0 := by
  have := h 0 x 0
  rw [zero_add] at this
  exact this.symm

/-- Weighted integrability is preserved by translations. -/
theorem IntegrableWeighted.comp_add (hσ : 0 ≤ σ) (hu : IntegrableWeighted σ u) (a : E) :
    IntegrableWeighted σ fun y ↦ u (y + a) := by
  simpa only [one_smul, add_comm a] using hu.comp_affine hσ a one_pos

/-- Translations of admissible functions are admissible. -/
theorem IsNonlocalAdmissible.comp_add (hσ : 0 ≤ σ) {v : E → ℝ} {x a : E}
    (h : IsNonlocalAdmissible σ v (x + a)) : IsNonlocalAdmissible σ (fun y ↦ v (y + a)) x := by
  obtain ⟨N, hN, hx, hv⟩ := h.contDiff
  exact ⟨h.weighted.comp_add hσ a, (· + a) ⁻¹' N, hN.preimage (by fun_prop), hx,
    hv.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hy ↦ hy⟩

/-! ### Order properties of elliptic operators -/

/-- `m⁺(s) − m⁺(t) ≤ m⁺(s − t)` for `λ ≤ Λ`. -/
theorem pucciPlusFn_sub_le (hlL : lam ≤ Lam) (s t : ℝ) :
    pucciPlusFn lam Lam s - pucciPlusFn lam Lam t ≤ pucciPlusFn lam Lam (s - t) := by
  have := pucciMinusFn_add_le hlL (-s) (s - t)
  rw [show -s + (s - t) = -t by ring, pucciMinusFn_neg, pucciMinusFn_neg] at this
  linarith

/-- `m⁻(s) − m⁻(t) ≤ m⁺(s − t)` for `λ ≤ Λ`. -/
theorem pucciMinusFn_sub_le (hlL : lam ≤ Lam) (s t : ℝ) :
    pucciMinusFn lam Lam s - pucciMinusFn lam Lam t ≤ pucciPlusFn lam Lam (s - t) := by
  have := pucciMinusFn_add_le hlL t (s - t)
  rw [add_sub_cancel] at this
  linarith

/-- `m⁺(a − b) ≤ Λ a − λ b` for `a, b ≥ 0`. -/
theorem pucciPlusFn_sub_le_mul (hlL : lam ≤ Lam) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pucciPlusFn lam Lam (a - b) ≤ Lam * a - lam * b := by
  have := le_pucciMinusFn_sub hlL hb ha
  rw [show b - a = -(a - b) by ring, pucciMinusFn_neg] at this
  linarith

/-- Operators given by a function `m` with `m(s) − m(t) ≤ m⁺(s − t)` are elliptic. -/
theorem isNonlocalElliptic_of_integrand (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) {m : ℝ → ℝ} (hm : Continuous m) (hmL : ∀ t, |m t| ≤ Lam * |t|)
    (hsub : ∀ s t, m s - m t ≤ pucciPlusFn lam Lam (s - t)) (Ω : Set E) :
    IsNonlocalElliptic σ lam Lam Ω
      fun v x ↦ (2 - σ) * ∫ y, m (secondDiff v x y) * nlKernel d σ y := by
  intro x _ v w hv hw
  have iv := hv.integrable_comp hd hσ0 hσ hm hmL
  have iw := hw.integrable_comp hd hσ0 hσ hm hmL
  beta_reduce
  rw [← mul_sub, ← integral_sub iv iw, nonlocalPucciPlus_eq]
  refine mul_le_mul_of_nonneg_left (integral_mono (iv.sub iw) ((hv.sub hw).integrable_comp hd hσ0 hσ
    pucciPlusFn_continuous (abs_pucciPlusFn_le hl hlL)) fun y ↦ ?_) (by linarith)
  simp only [secondDiff_sub, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (hsub _ _) (nlKernel_nonneg σ y)

/-- **The extremal operator `𝓜⁺` is elliptic**. -/
theorem isNonlocalElliptic_nonlocalPucciPlus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (Ω : Set E) :
    IsNonlocalElliptic σ lam Lam Ω (nonlocalPucciPlus (d := d) σ lam Lam) :=
  isNonlocalElliptic_of_integrand hd hσ0 hσ hl hlL pucciPlusFn_continuous
    (abs_pucciPlusFn_le hl hlL) (pucciPlusFn_sub_le hlL) Ω

/-- **The extremal operator `𝓜⁻` is elliptic**. -/
theorem isNonlocalElliptic_nonlocalPucciMinus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (Ω : Set E) :
    IsNonlocalElliptic σ lam Lam Ω (nonlocalPucciMinus (d := d) σ lam Lam) :=
  isNonlocalElliptic_of_integrand hd hσ0 hσ hl hlL pucciMinusFn_continuous
    (abs_pucciMinusFn_le hl hlL) (pucciMinusFn_sub_le hlL) Ω

/-- Ellipticity on a smaller set. -/
theorem IsNonlocalElliptic.mono (h : IsNonlocalElliptic σ lam Lam Ω I) {Ω' : Set E}
    (hΩ : Ω' ⊆ Ω) : IsNonlocalElliptic σ lam Lam Ω' I :=
  fun x hx ↦ h x (hΩ hx)

/-- **Elliptic operators are monotone at touching points**: if `v ≤ w` with equality at `x`, then
`I v(x) ≤ I w(x)`. -/
theorem IsNonlocalElliptic.le_of_touch (h : IsNonlocalElliptic σ lam Lam Ω I) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) {x : E} (hx : x ∈ Ω) {v w : E → ℝ} (hv : IsNonlocalAdmissible σ v x)
    (hw : IsNonlocalAdmissible σ w x) (hvw : ∀ y, v y ≤ w y) (hxx : v x = w x) :
    I v x ≤ I w x := by
  have h1 := h.le_sub hx hw hv
  have h2 := nonlocalPucciMinus_nonneg (Lam := Lam) hl hσ
    (show (fun y ↦ w y - v y) x = 0 by simp [hxx]) fun y ↦ sub_nonneg.2 (hvw y)
  linarith

/-- An upper bound of `𝓜⁺ v(x)` from a bound of its integrand. -/
theorem nonlocalPucciPlus_le_integral (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) {x : E} {v : E → ℝ} (hv : IsNonlocalAdmissible σ v x) {g : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y)
    (hle : ∀ y, pucciPlusFn lam Lam (secondDiff v x y) ≤ g y) :
    nonlocalPucciPlus σ lam Lam v x ≤ (2 - σ) * ∫ y, g y * nlKernel d σ y := by
  rw [nonlocalPucciPlus_eq]
  exact mul_le_mul_of_nonneg_left (integral_mono (hv.integrable_comp hd hσ0 hσ
    pucciPlusFn_continuous (abs_pucciPlusFn_le hl hlL)) hg fun y ↦
      mul_le_mul_of_nonneg_right (hle y) (nlKernel_nonneg σ y)) (by linarith)

/-- **Upper bound of `I v − I w`** from an upper bound `g` of the second differences of `v − w`,
in terms of the integrand `m⁺`. -/
theorem IsNonlocalElliptic.sub_le_integral_pucciPlusFn (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω)
    {v w : E → ℝ} (hv : IsNonlocalAdmissible σ v x) (hw : IsNonlocalAdmissible σ w x) {g : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y)
    (hle : ∀ y, pucciPlusFn lam Lam (secondDiff v x y - secondDiff w x y) ≤ g y) :
    I v x - I w x ≤ (2 - σ) * ∫ y, g y * nlKernel d σ y :=
  (h x hx v w hv hw).trans (nonlocalPucciPlus_le_integral hd hσ0 hσ hl hlL (hv.sub hw) hg
    fun y ↦ by simpa only [secondDiff_sub] using hle y)

/-- **Upper bound of `I v − I w`** from a nonnegative upper bound `g` of the second differences of
`v − w`. -/
theorem IsNonlocalElliptic.sub_le_integral (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω) {v w : E → ℝ}
    (hv : IsNonlocalAdmissible σ v x) (hw : IsNonlocalAdmissible σ w x) {g : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y) (hg0 : ∀ y, 0 ≤ g y)
    (hle : ∀ y, secondDiff v x y - secondDiff w x y ≤ g y) :
    I v x - I w x ≤ (2 - σ) * Lam * ∫ y, g y * nlKernel d σ y := by
  have h1 := h.sub_le_integral_pucciPlusFn hd hσ0 hσ hl hlL hx hv hw (g := fun y ↦ Lam * g y)
    (by simpa only [mul_assoc] using hg.const_mul Lam) fun y ↦
      (pucciPlusFn_mono hl (hl.trans hlL) (hle y)).trans_eq (pucciPlusFn_of_nonneg (hg0 y))
  simpa only [mul_assoc, integral_const_mul] using h1

/-- **Changes away from the point**: if `v − w` is constant on `B_r(x)` and elsewhere larger by at
most `G`, then `I v(x)` exceeds `I w(x)` by at most a multiple of `G` and the tail of the kernel. -/
theorem IsNonlocalElliptic.le_add_integral_compl_ball (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω)
    {v w : E → ℝ} (hv : IsNonlocalAdmissible σ v x) (hw : IsNonlocalAdmissible σ w x) {r G : ℝ}
    (hr : 0 < r) (hG : 0 ≤ G) (hnear : ∀ y ∈ ball x r, v y - w y = v x - w x)
    (hfar : ∀ y, v y - w y ≤ v x - w x + G) :
    I v x ≤ I w x + (2 - σ) * Lam * (2 * G * ∫ y in (ball (0 : E) r)ᶜ, nlKernel d σ y) := by
  have hg : (fun y ↦ (ball (0 : E) r)ᶜ.indicator (fun _ ↦ 2 * G) y * nlKernel d σ y) =
      (ball (0 : E) r)ᶜ.indicator fun y ↦ 2 * G * nlKernel d σ y := by
    simp only [← indicator_mul_left]
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx hv hw
    (g := (ball (0 : E) r)ᶜ.indicator fun _ ↦ 2 * G) (by
      rw [hg]
      exact (integrable_indicator_iff measurableSet_ball.compl).2
        ((integrableOn_compl_ball_kernel hd hσ0 hr).const_mul _))
    (fun y ↦ indicator_nonneg (fun _ _ ↦ by positivity) y) fun y ↦ by
      by_cases hy : y ∈ ball (0 : E) r
      · rw [indicator_of_notMem (notMem_compl_iff.2 hy)]
        simp only [secondDiff]
        linarith [hnear (x + y) (by simpa using hy),
          hnear (x - y) (by simpa [mem_ball_iff_norm] using hy)]
      · rw [indicator_of_mem (mem_compl hy)]
        simp only [secondDiff]
        linarith [hfar (x + y), hfar (x - y)]
  rw [hg, integral_indicator measurableSet_ball.compl, integral_const_mul] at h1
  linarith

/-! ### Upper bounds of `𝓜⁺` -/

/-- The function `|y|² |y|^{−d−σ}` on a ball, extended by zero, is integrable. -/
theorem integrable_indicator_ball_kernel_sq (hd : 0 < d) (hσ : σ < 2) {r : ℝ} (hr : 0 < r) :
    Integrable fun y : E ↦ (ball (0 : E) r).indicator (fun y ↦ ‖y‖ ^ 2) y * nlKernel d σ y := by
  simpa only [← indicator_mul_left] using
    (integrableOn_ball_kernel_sq hd hσ hr).integrable_indicator measurableSet_ball

/-- The integral of `|y|² |y|^{−d−σ}` on a ball, written with an indicator function. -/
theorem integral_indicator_ball_kernel_sq (r : ℝ) :
    ∫ y : E, (ball (0 : E) r).indicator (fun y ↦ ‖y‖ ^ 2) y * nlKernel d σ y =
      ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y := by
  simp_rw [← integral_indicator measurableSet_ball, ← indicator_mul_left]

/-- `𝓜⁺ (v(a + r ·))(x) = r^σ 𝓜⁺ v(a + r x)`. -/
theorem nonlocalPucciPlus_comp_affine (σ lam Lam : ℝ) (v : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r)
    (x : E) : nonlocalPucciPlus σ lam Lam (fun z ↦ v (a + r • z)) x =
      r ^ σ * nonlocalPucciPlus σ lam Lam v (a + r • x) := by
  rw [nonlocalPucciPlus_eq, integral_secondDiff_comp_affine _ σ v a hr, nonlocalPucciPlus_eq]
  ring

/-- The kernel is at least `D^{−d−σ}` on `B_D`, away from the origin. -/
theorem le_nlKernel (hσ : 0 ≤ σ) {D : ℝ} {y : E} (hy : y ≠ 0) (hyD : ‖y‖ ≤ D) :
    D ^ (-((d : ℝ) + σ)) ≤ nlKernel d σ y :=
  Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hy) hyD
    (neg_nonpos.2 (add_nonneg (Nat.cast_nonneg d) hσ))

/-- The kernel is integrable on sets which stay away from the origin. -/
theorem integrableOn_nlKernel_of_subset (hd : 0 < d) (hσ : 0 < σ) {S : Set E} {r : ℝ} (hr : 0 < r)
    (hSr : ∀ y ∈ S, r ≤ ‖y‖) : IntegrableOn (nlKernel d σ) S :=
  (integrableOn_compl_ball_kernel hd hσ hr).mono_set fun y hy ↦ by simpa using hSr y hy

/-- A lower bound of the integral of the kernel over a ball which stays away from the origin. -/
theorem le_setIntegral_ball_nlKernel (hd : 0 < d) (hσ : 0 < σ) {p : E} {ρ r D : ℝ} (hr : 0 < r)
    (hpr : ∀ y ∈ ball p ρ, r ≤ ‖y‖) (hpD : ∀ y ∈ ball p ρ, ‖y‖ ≤ D) :
    D ^ (-((d : ℝ) + σ)) * volume.real (ball (0 : E) ρ) ≤ ∫ y in ball p ρ, nlKernel d σ y := by
  rw [← Measure.addHaar_real_ball_center volume p]
  exact setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
    (fun y hy ↦ le_nlKernel hσ.le (norm_pos_iff.1 (hr.trans_le (hpr y hy))) (hpD y hy))
    (integrableOn_nlKernel_of_subset hd hσ hr hpr)

end EllipticRegularity
