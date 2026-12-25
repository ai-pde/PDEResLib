import PDE.Methods.Galerkin.Parabolic.WeakFormulation
import PDE.Methods.ODEMethods.AbsolutelyContinuous

/-!
# The Galerkin ODE system and its coefficient regularity (Evans §7.1.2, Theorem 1 step)

Projecting the parabolic problem onto `span {w₁, …, wₘ}` turns it into the linear ODE
system `d'(t) = F(t) − A(t)·d(t)` for the coefficients (`GalerkinODE`).

Solvability itself lives in `parabolic_operator_caratheodory.lean`
(`galerkin_ode_solvable_ac`), which solves the system in Evans's own regime - coefficients
and forcing merely *measurable* in `t` - via Carathéodory existence.  Evans's Theorem 1
produces an **absolutely continuous** `dₘ`, and `GalerkinRegular` below is the regularity
package the rest of the pipeline consumes; there is deliberately no `C¹` route, since with
measurable data `C¹` solutions need not exist at all.

This file proves the identities along solutions consumed by the energy estimates: the
energy identity, the differential inequality via Gårding, absolute continuity of the
energy, the initial-value computation, and the Bochner-norm formulas.  The Grönwall
integrating-factor lemma is `gronwall_integrating_factor_ac` in `ac_substrate.lean`.
-/

open MeasureTheory ENNReal Filter Topology NNReal


variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)

def GalerkinODE
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U))
    {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) : Prop :=
  (∀ k : Fin m,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
        deriv (dCoeffs k) t
          + ∑ j : Fin m, dCoeffs j t * parabilinform (P t) (G.w j.val) (G.w k.val)
        = inner ℝ (f t) (WkpU.toLp (G.w k.val).val))
  ∧ (∀ k : Fin m, dCoeffs k 0 = inner ℝ g (WkpU.toLp (G.w k.val).val))


/-- The regularity the Galerkin pipeline actually needs from its coefficient functions.

In the honest measurable-in-`t` regime the Carathéodory solutions of the Galerkin system are
**absolutely continuous**, never `C¹` - forcing by the indicator of a fat Cantor set `K` admits no
`C¹` solution, since `deriv d` would then be a continuous function a.e. equal to `1_K`, forcing
`deriv d ≡ 0` by density of `Kᶜ` and contradicting `|K| > 0`.  The energy estimates and the
weak-time-derivative identity are therefore stated against this package rather than
`ContDiff ℝ 1`:

* `cont` - global continuity, used to lift `uapprox` into `L²(0,T;H¹₀)`;
* `ac` - absolute continuity on `[0,T]`, which is what powers FTC, the product rule and
  integration by parts (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and friends);
* `derivMemLp` - square integrability of the derivative, used to lift `u'approx` into
  `L²(0,T;H⁻¹)`.  This does **not** follow from absolute continuity, which only gives `L¹`; it
  comes from the Galerkin ODE itself (`deriv dₖ = ⟪f,wₖ⟫ − ∑ⱼ dⱼ B[wⱼ,wₖ]` a.e., and the right
  side is `L²`).

This is exactly what `galerkin_ode_solvable_ac` delivers, and it is strictly weaker than
`ContDiff ℝ 1` - which is the point, since `C¹` is unattainable here. -/
structure GalerkinRegular (T : ℝ) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) : Prop where
  cont : ∀ k, Continuous (dCoeffs k)
  ac : ∀ k, AbsolutelyContinuousOnInterval (dCoeffs k) 0 T
  derivMemLp : ∀ k, MemLp (deriv (dCoeffs k)) 2 (volume.restrict (Set.Icc (0:ℝ) T))

/-- Absolutely continuous coefficients are differentiable at almost every `t ∈ [0,T]`.  This is
the a.e. replacement for the global `Differentiable ℝ (dCoeffs k)` that the classical route
supplied; the energy identity and differential inequality are a.e. statements anyway, so they
never needed more. -/
theorem GalerkinRegular.ae_differentiableAt {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    {dCoeffs : Fin m → ℝ → ℝ} (hreg : GalerkinRegular T dCoeffs) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)), ∀ k, DifferentiableAt ℝ (dCoeffs k) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h : ∀ᵐ t, ∀ k, t ∈ Set.uIcc (0:ℝ) T → DifferentiableAt ℝ (dCoeffs k) t :=
    ae_all_iff.mpr (fun k => (hreg.ac k).ae_differentiableAt)
  filter_upwards [h] with t ht htmem k
  exact ht k (by rw [Set.uIcc_of_le hT]; exact htmem)


/-- differentiation of Galerkin basis in l2norm -/
lemma uapprox_L2_normSq_hasDerivAt {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (t : ℝ)
    (hd : ∀ k, HasDerivAt (dCoeffs k) (deriv (dCoeffs k) t) t) :
    HasDerivAt (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
      (2 * ∑ k : Fin m, deriv (dCoeffs k) t * dCoeffs k t) t := by
  have hfun : (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
      = fun t => ∑ k : Fin m, dCoeffs k t ^ 2 := by
    funext s; exact uapprox_L2_normSq G dCoeffs s
  have hpow : ∀ k, HasDerivAt ((dCoeffs k) ^ 2)
      (2 * dCoeffs k t * deriv (dCoeffs k) t) t :=
    fun k => by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hd k).pow 2
  rw [hfun, show (2 * ∑ k : Fin m, deriv (dCoeffs k) t * dCoeffs k t)
        = ∑ k : Fin m, 2 * dCoeffs k t * deriv (dCoeffs k) t from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
  have h := HasDerivAt.sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => hpow k)
  have hfn : (∑ k ∈ (Finset.univ : Finset (Fin m)), (dCoeffs k) ^ 2)
      = fun t => ∑ k : Fin m, dCoeffs k t ^ 2 := by
    funext s; simp only [Finset.sum_apply, Pi.pow_apply]
  rw [hfn] at h
  exact h

/-- **The Galerkin energy is absolutely continuous on `[0,T]`.**  By `L²`-orthonormality of the
basis the energy is `∑ₖ dₖ(t)²`, a finite sum of products of absolutely continuous functions.

This is what replaces "the energy is `C¹`" in the measurable-in-`t` regime, and it is exactly the
hypothesis `gronwall_integrating_factor_ac` and
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` (FTC) need. -/
lemma uapprox_L2_normSq_ac {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) {m : ℕ} {dCoeffs : Fin m → ℝ → ℝ} {T : ℝ}
    (hreg : GalerkinRegular T dCoeffs) :
    AbsolutelyContinuousOnInterval
      (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) 0 T := by
  have hfun : (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
      = fun t => ∑ k : Fin m, dCoeffs k t ^ 2 := by
    funext s; exact uapprox_L2_normSq G dCoeffs s
  rw [hfun]
  refine AbsolutelyContinuousOnInterval.sum Finset.univ (fun k _ => ?_)
  exact ((hreg.ac k).fun_mul (hreg.ac k)).congr_of_eqOn (fun t _ => by ring)

/-- `B[uₘ, uₘ] = ∑ⱼ∑ₖ dⱼ dₖ B[wⱼ, wₖ]` - the quadratic-form expansion used in the energy identity. -/
lemma parabilinform_uapprox {M : ℝ} (hP_bdd : P.IsBounded M) (G : GalerkinBasis d U hU)
    {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (t : ℝ) :
    parabilinform P (uapprox G dCoeffs t) (uapprox G dCoeffs t)
      = ∑ j : Fin m, ∑ k : Fin m,
          dCoeffs j t * dCoeffs k t * parabilinform P (G.w j.val) (G.w k.val) := by
  unfold uapprox
  rw [parabilinform_sum_left (P := P) hP_bdd]
  simp only [parabilinform_sum_right (P := P) hP_bdd, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

/-- Galerkin energy identity. -/
lemma galerkin_energy_identity (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    {M : ℝ} (hP_bdd : ∀ t, (P t).IsBounded M)
    (hdiff : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)), ∀ k, DifferentiableAt ℝ (dCoeffs k) t)
    (hODE : GalerkinODE G P T f g dCoeffs) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      (1 / 2) * deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t
        + parabilinform (P t) (uapprox G dCoeffs t) (uapprox G dCoeffs t)
      = inner ℝ (f t) (WkpU.toLp (uapprox G dCoeffs t).val) := by
  obtain ⟨hODE1, _⟩ := hODE
  filter_upwards [ae_all_iff.2 hODE1, hdiff] with t ht hdt
  have hderiv : (1 / 2 : ℝ) * deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t
      = ∑ k, dCoeffs k t * deriv (dCoeffs k) t := by
    rw [(uapprox_L2_normSq_hasDerivAt G dCoeffs t
        (fun k => (hdt k).hasDerivAt)).deriv,
      ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 from by norm_num, one_mul]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hquad : parabilinform (P t) (uapprox G dCoeffs t) (uapprox G dCoeffs t)
      = ∑ k, dCoeffs k t * ∑ j, dCoeffs j t * parabilinform (P t) (G.w j.val) (G.w k.val) := by
    rw [parabilinform_uapprox (P := P t) (hP_bdd t), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hf : inner ℝ (f t) (WkpU.toLp (uapprox G dCoeffs t).val)
      = ∑ k, dCoeffs k t * inner ℝ (f t) (WkpU.toLp (G.w k.val).val) := by
    unfold uapprox
    rw [galerkin_combo_toLp G (fun k => dCoeffs k t), inner_sum]
    exact Finset.sum_congr rfl (fun k _ => real_inner_smul_right _ _ _)
  rw [hderiv, hquad, hf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [← mul_add, ht k])

/-- `d/dt η + θ‖uₘ‖²_{H¹} ≤ (1+2γ)η + ‖f‖²`,
`η = ‖uₘ‖²_{L²}`, `γ = θ/2 + M + M²d/(2θ)`.  From the energy identity (C1): substitute the
Gårding lower bound (B2) for `B[uₘ,uₘ]` and Cauchy–Young `(f,uₘ) ≤ ½‖f‖² + ½η`. -/
lemma galerkin_diff_ineq {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ) (hP_bdd : ∀ t, (P t).IsBounded M)
    (hdiff : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)), ∀ k, DifferentiableAt ℝ (dCoeffs k) t)
    (hODE : GalerkinODE G P T f g dCoeffs) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
      deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t
        + θ * ‖uapprox G dCoeffs t‖ ^ 2
      ≤ (1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)))
          * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 + ‖f t‖ ^ 2 := by
  filter_upwards [galerkin_energy_identity G P T f g dCoeffs hP_bdd hdiff hODE] with t hC1
  have hgard := parabilinform_garding (P := P t) hθ hMpos (hP_para t) (hP_bdd t)
    (uapprox G dCoeffs t)
  have hload : inner ℝ (f t) (WkpU.toLp (uapprox G dCoeffs t).val)
      ≤ (1 / 2) * ‖f t‖ ^ 2 + (1 / 2) * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have h := cauchy_eps (a := ‖f t‖) (b := ‖WkpU.toLp (uapprox G dCoeffs t).val‖)
      (ε := 1 / 2) (by norm_num)
    rw [show (4 : ℝ) * (1 / 2) = 2 from by norm_num] at h
    linarith [h]
  linarith [hC1, hgard, hload]

/-- (Bessel): `‖uₘ(0)‖²_{L²} = ∑ₖ (g, wₖ)² ≤ ‖g‖²`.  Uses the Galerkin
initial condition `dₖ(0) = (g, wₖ)` and finite Bessel for the orthonormal basis. -/
lemma uapprox_init (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ)
    (hODE : GalerkinODE G P T f g dCoeffs) :
    ‖WkpU.toLp (uapprox G dCoeffs 0).val‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  obtain ⟨_, hinit⟩ := hODE
  have hon : Orthonormal ℝ (fun k : Fin m => WkpU.toLp (G.w (k : ℕ)).val) :=
    G.orthonormal_L2.comp _ Fin.val_injective
  rw [uapprox_L2_normSq]
  refine le_trans (le_of_eq ?_) (hon.sum_inner_products_le (x := g) (s := Finset.univ))
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hinit k, Real.norm_eq_abs, sq_abs, real_inner_comm]

/-- Bochner norm as integral saves us from having to rewrite in line -/
lemma L2TL2_norm_sq {d : ℕ+} {U : Set (Fin d → ℝ)} {T : ℝ} (f : L2TL2 d U T) :
      ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂(volume.restrict (Set.Icc (0:ℝ) T)) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ (fun t => real_inner_self_eq_norm_sq (f t)))

/-- Bochner `L²(0,T;H¹₀)` norm as an integral: `‖F‖² = ∫₀ᵀ ‖F t‖²_{H¹}`. -/
lemma L2TH10U_norm_sq {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
    (F : L2TH10U d U hU T) :
    ‖F‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 ∂(volume.restrict (Set.Icc (0:ℝ) T)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ (fun t => real_inner_self_eq_norm_sq (F t)))

/-- Bochner `L²(0,T;H⁻¹)` norm as an integral: `‖F‖² = ∫₀ᵀ ‖F t‖²_{H⁻¹}`.  Same proof as
`L2TH10U_norm_sq`, now unblocked by the dual inner-product instance. -/
lemma L2TH10U_dual_norm_sq {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
    (F : L2TH10U_dual d U hU T) :
    ‖F‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 ∂(volume.restrict (Set.Icc (0:ℝ) T)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ (fun t => real_inner_self_eq_norm_sq (F t)))
