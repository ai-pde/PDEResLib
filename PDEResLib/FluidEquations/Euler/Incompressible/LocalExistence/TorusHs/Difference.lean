import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.LinearizedTorusHs.Uniqueness

/-!
# Incompressible Euler on `𝕋ᵈ` in `Hˢ`: setting and difference estimate

Copied from `Galerkin/Tests/Problem105/Difference.lean`; declarations renamed.

For `d ≥ 2`, `s > d/2 + 1` and `u₀ ∈ Hˢ_σ`, the incompressible Euler equations

  `∂ₜu + ℙ((u·∇)u) = 0`,  `div u = 0`,  `u(0) = u₀`

(equivalently `∂ₜu + (u·∇)u + ∇p = 0`). A solution on `[0,T]` (`IsEulerSolution`) is a solution of
the
linearized Euler problem **whose drift is the solution itself**, bounded in `Hˢ`:
`u ∈ L^∞(0,T; Hˢ_σ)` and `u(t) = u₀ − ∫₀ᵗ ℙ((u·∇)u)` in `H^{s−1}` for a.e. `t ∈ (0,T]`.

* `l2emb : Hˢ_σ → L²`, the VectorField.inclusion;
* `norm_drift_L2_le` — `‖(a·∇)b‖_{L²} ≤ C ‖a‖_{L²} ‖b‖_{Hˢ}` (the gradient of `b ∈ Hˢ` has
  summable Fourier coefficients; Young `ℓ² ⋆ ℓ¹`), with the constant `l2DriftConst d hs`;
* `ae_norm_sq_sub_le_euler` — **difference estimate**: two solutions `u₁,
  u₂` of the linearized Euler problem (no
  forcing, same data) with drifts `v₁, v₂` satisfy
  `‖u₁(t) − u₂(t)‖²_{L²} ≤ 2 C R ∫₀ᵗ ‖v₁ − v₂‖_{L²} ‖u₁ − u₂‖_{L²}` (`‖u₂‖_{Hˢ} ≤ R`).
  Proof: the `L²` energy identity of the linearized Euler problem (`ae_norm_sq_eq_of_primitive`) for
  `w = u₁ − u₂`, `w' = −ℙ((v₁·∇)w) − ℙ(((v₁ − v₂)·∇)u₂)`; the first term drops out by
  `re_inner_leray_transport_self`, the second is bounded by `norm_drift_L2_le`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv_comm sobolevConst sobolevConst_nonneg)

variable {d : Type*} [Fintype d] {s : ℝ}

/-- The VectorField.inclusion `Hˢ_σ → L²`. -/
noncomputable def l2emb (hs : (Fintype.card d : ℝ) / 2 + 1 < s) : Solenoidal d s →L[ℝ] VectorField d
    0 :=
  ((VectorField.inclusion (d := d) (t := 0) (s := s)
      (by linarith [one_le_of_half_card_add_one_lt hs])).restrictScalars ℝ).comp
    (solenoidal d s).subtypeL

/-- The embedding into $L^2$ is the order-zero Sobolev inclusion on the underlying vector field.
-/
theorem l2emb_apply (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (x : Solenoidal d s) :
    l2emb hs x = VectorField.inclusion (t := 0)
        (by linarith [one_le_of_half_card_add_one_lt hs]) (x : VectorField d s) :=
  rfl

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `l2emb (d := d) hs` is injective. -/
theorem l2emb_injective (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    Function.Injective (l2emb (d := d) hs) := fun _ _ h =>
  Subtype.ext (VectorField.inclusion_injective _ h)

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then the norm of `l2emb hs x` is bounded above by the
norm of `x`. -/
theorem norm_l2emb_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (x : Solenoidal d s) :
    ‖l2emb hs x‖ ≤ ‖x‖ :=
  norm_inclusion_le _ _

/-- Componentwise, `((a·∇)b)ᵢ = Σⱼ (∂ⱼbᵢ) aⱼ` in `L²` (multiplication by `∂ⱼbᵢ`, whose
coefficients are summable since `s − 1 > d/2`; Young `ℓ¹ ⋆ ℓ²` via `conv_comm`). -/
private theorem comp_incl_drift (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (a b : Solenoidal d s)
    (i : d) :
    component i (VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
        (drift hs a b) : VectorField d 0)
      = ∑ j, TorusSobolev.mulL2 (TorusSobolev.partialDeriv j (component i (b : VectorField d s)))
          (TorusSobolev.summable_norm_coeff (by linarith) _)
          (component j (l2emb hs a)) := by
  have hs' : (Fintype.card d : ℝ) / 2 < s := by linarith
  refine TorusSobolev.ext fun k => ?_
  conv_rhs => rw [← TorusSobolev.coeffCLM_apply, map_sum]
  rw [show TorusSobolev.coeff (component i _) k = coeff _ i k from rfl, coeff_inclusion]
  change coeff (transport _ _ (a : VectorField d s) (VectorField.inclusion _ (b : VectorField d s)))
      i k = _
  rw [coeff_transport]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : TorusSobolev.coeff (component j (l2emb hs a)) = coeff (a : VectorField d s) j := funext
      fun m => by
    rw [l2emb_apply]; exact coeff_inclusion _ _ _ _
  rw [TorusSobolev.coeffCLM_apply, TorusSobolev.coeff_mulL2, e, conv_comm]
  congr 1
  funext m
  rw [TorusSobolev.coeff_partialDeriv, coeff_inclusion]
  rfl

/-- `‖(a·∇)b‖_{L²} ≤ C ‖a‖_{L²} ‖b‖_{Hˢ}` for `a, b ∈ Hˢ_σ`, `s > d/2 + 1`. -/
theorem exists_norm_drift_L2_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Solenoidal d s,
      ‖(VectorField.inclusion (t := 0)
          (by linarith [one_le_of_half_card_add_one_lt hs]) (drift hs a b) : VectorField d 0)‖
        ≤ C * ‖l2emb hs a‖ * ‖b‖ := by
  have hs1 : (Fintype.card d : ℝ) / 2 < s - 1 := by linarith
  set S := sobolevConst d (s - 1) * (2 * Real.pi) with hS
  have hS0 : 0 ≤ S := mul_nonneg (sobolevConst_nonneg _) (by positivity)
  have hn : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  refine ⟨Fintype.card d * Fintype.card d * S, by positivity, fun a b => ?_⟩
  set X := (VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
    (drift hs a b) : VectorField d 0)
  set M := Fintype.card d * S * ‖l2emb hs a‖ * ‖b‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hcomp : ∀ i, ‖component i X‖ ≤ M := fun i => by
    rw [comp_incl_drift]
    calc ‖∑ j, TorusSobolev.mulL2 (TorusSobolev.partialDeriv j (component i (b : VectorField d s)))
            (TorusSobolev.summable_norm_coeff hs1 _)
            (component j (l2emb hs a))‖
        ≤ ∑ j, ‖TorusSobolev.mulL2 (TorusSobolev.partialDeriv j (component i (b : VectorField d s)))
            (TorusSobolev.summable_norm_coeff hs1 _)
            (component j (l2emb hs a))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : d, S * ‖b‖ * ‖l2emb hs a‖ := Finset.sum_le_sum fun j _ => by
          refine (TorusSobolev.norm_mulL2_apply_le _ _ _).trans
              (mul_le_mul ?_ (norm_component_le _ _)
            (norm_nonneg _) (by positivity))
          refine (TorusSobolev.wiener_le hs1 _).trans ?_
          rw [hS, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((TorusSobolev.norm_partialDeriv_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_component_le _ _) (by positivity)))
                (sobolevConst_nonneg _)
      _ = M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM]; ring
  have hsq : ‖X‖ ^ 2 ≤ (Fintype.card d * M) ^ 2 := by
    rw [norm_sq_eq]
    calc ∑ i, ‖component i X‖ ^ 2 ≤ ∑ _i : d, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
      _ = Fintype.card d * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card d * M) ^ 2 := by
          rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast h0
            nlinarith [sq_nonneg M]
  refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq).trans (le_of_eq ?_)
  rw [hM]; ring

variable (d) in
/-- The constant of `exists_norm_drift_L2_le`. -/
noncomputable def l2DriftConst (hs : (Fintype.card d : ℝ) / 2 + 1 < s) : ℝ :=
  Classical.choose (exists_norm_drift_L2_le (d := d) hs)

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `l2DriftConst d hs` is nonnegative. -/
theorem l2DriftConst_nonneg (hs : (Fintype.card d : ℝ) / 2 + 1 < s) : 0 ≤ l2DriftConst d hs :=
  (Classical.choose_spec (exists_norm_drift_L2_le (d := d) hs)).1

/-- The $L^2$ norm of the drift is bounded by the $L^2$ norm of the advecting field times the
Sobolev norm of the advected field, with constant `l2DriftConst`. -/
theorem norm_drift_L2_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (a b : Solenoidal d s) :
    ‖(VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
        (drift hs a b) : VectorField d 0)‖
      ≤ l2DriftConst d hs * ‖l2emb hs a‖ * ‖b‖ :=
  (Classical.choose_spec (exists_norm_drift_L2_le (d := d) hs)).2 a b

variable [DecidableEq d]

/-- `u` solves the incompressible Euler equations on `[0,T]` with data `u₀`: it is bounded in `Hˢ`
and
solves the linearized Euler problem (no forcing) with drift `u` itself, i.e.
`u(t) = u₀ − ∫₀ᵗ ℙ((u·∇)u)` in `H^{s−1}` for a.e. `t ∈ (0,T]`. -/
def IsEulerSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (u₀ : Solenoidal d s) (T : ℝ)
    (u : ℝ → Solenoidal d s) : Prop :=
  IsLinEulerSolution hs u 0 u₀ T u ∧ ∃ R : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R

/-- **Difference estimate** for two solutions of the linearized problem with drifts `v₁, v₂`. -/
theorem ae_norm_sq_sub_le_euler (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {T : ℝ} (hT : 0 < T)
    {u₀ : Solenoidal d s} {v₁ v₂ u₁ u₂ : ℝ → Solenoidal d s}
    (h₁ : IsLinEulerSolution hs v₁ 0 u₀ T u₁) (h₂ : IsLinEulerSolution hs v₂ 0 u₀ T u₂)
    (hv₁ : AEStronglyMeasurable v₁ (volume.restrict (Ioc 0 T)))
    (hv₂ : AEStronglyMeasurable v₂ (volume.restrict (Ioc 0 T))) {K R : ℝ}
    (hK₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖v₁ t‖ ≤ K)
    (hK₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖v₂ t‖ ≤ K)
    (hR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u₂ t‖ ≤ R) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖l2emb hs (u₁ t - u₂ t)‖ ^ 2
        ≤ 2 * l2DriftConst d hs * R *
          ∫ τ in (0 : ℝ)..t, ‖l2emb hs (v₁ τ - v₂ τ)‖ * ‖l2emb hs (u₁ τ - u₂ τ)‖ := by
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  have hC := l2DriftConst_nonneg (d := d) hs
  set C := l2DriftConst d hs with hC_def
  -- `w = u₁ − u₂` is the primitive of `−g`, `g = rhs₁ − rhs₂` (as in `linEuler_uniqueness`)
  set w : ℝ → VectorField d s := fun t => (u₁ t : VectorField d s) - (u₂ t : VectorField d s) with
      hw_def
  set g : ℝ → VectorField d (s - 1) := fun τ => linEulerRhs hs v₁ 0 u₁ τ - linEulerRhs hs v₂ 0 u₂ τ
      with
      hg_def
  have hg : IntegrableOn g (Ioc 0 T) := h₁.2.1.sub h₂.2.1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    (continuous_subtype_val.comp_aestronglyMeasurable h₁.1.aestronglyMeasurable).sub
      (continuous_subtype_val.comp_aestronglyMeasurable h₂.1.aestronglyMeasurable)
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (w t)
        = VectorField.inclusion (by linarith) (0 : VectorField d s) - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hi₁ : IntervalIntegrable (linEulerRhs hs v₁ 0 u₁) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₁.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (linEulerRhs hs v₂ 0 u₂) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₂.2.1.mono_set hsub)
    have hint : (∫ τ in (0 : ℝ)..t, g τ)
        = (∫ τ in (0 : ℝ)..t, linEulerRhs hs v₁ 0 u₁ τ) - ∫ τ in (0 : ℝ)..t,
            linEulerRhs hs v₂ 0 u₂ τ :=
      intervalIntegral.integral_sub hi₁ hi₂
    simp only [hw_def, map_sub, map_zero, hint]
    rw [ht₁, ht₂]
    abel
  have hw_emb : ∀ τ, l2emb hs (u₁ τ - u₂ τ) = VectorField.inclusion (t := 0) (by linarith) (w τ) :=
    fun _ => rfl
  -- pointwise bound: `g = ℙ((v₁·∇)w) + ℙ(((v₁ − v₂)·∇)u₂)`, the first term is orthogonal to `w`
  have hbound : ∀ τ, |(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re|
        ≤ C * ‖l2emb hs (v₁ τ - v₂ τ)‖ * ‖u₂ τ‖ * ‖l2emb hs (u₁ τ - u₂ τ)‖ := by
    intro τ
    have hgτ : g τ = leray (transport (r := s - 1) (by linarith) (by linarith)
        (v₁ τ : VectorField d s)
        (VectorField.inclusion (by linarith) (w τ))) + leray (drift hs (v₁ τ - v₂ τ) (u₂ τ)) := by
      simp only [hg_def, linEulerRhs, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, sub_zero]
      rw [← map_add, ← map_sub]
      refine congrArg leray ?_
      have hd : ∀ x y : Solenoidal d s, drift hs x y = transport (r := s - 1) (by linarith)
          (by linarith) (x : VectorField d s) (VectorField.inclusion (t := s - 1 + 1) (by linarith)
              (y : VectorField d s)) :=
        fun _ _ => rfl
      rw [hd, hd, hd, Submodule.coe_sub, hw_def]
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
      abel
    have hv := mem_solenoidal.mp (v₁ τ).2
    have hwσ : w τ ∈ solenoidal d s := (u₁ τ - u₂ τ).2
    rw [hgτ, map_add, inner_add_left, Complex.add_re,
      re_inner_leray_transport_self hs hv.1 hv.2 (mem_solenoidal.mp hwσ).2, zero_add, ← leray_incl,
      inner_leray_left, leray_of_isDivFree (mem_solenoidal.mp hwσ).2.inclusion]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [← hw_emb]
    exact mul_le_mul_of_nonneg_right (norm_drift_L2_le hs _ _) (norm_nonneg _)
  -- integrability of the right-hand side: `‖δv‖_{L²} ≤ 2K`, `‖w‖_{L²} ∈ L¹`
  have hWi : IntegrableOn (fun τ => ‖l2emb hs (u₁ τ - u₂ τ)‖) (Ioc 0 T) :=
    ((l2emb hs).integrable_comp ((h₁.1.sub h₂.1).integrable one_le_two)).norm
  have hVm : AEStronglyMeasurable (fun τ => ‖l2emb hs (v₁ τ - v₂ τ)‖)
      (volume.restrict (Ioc 0 T)) :=
    (l2emb hs).continuous.norm.comp_aestronglyMeasurable (hv₁.sub hv₂)
  have hVb : ∀ᵐ τ ∂(volume.restrict (Ioc 0 T)), ‖‖l2emb hs (v₁ τ - v₂ τ)‖‖ ≤ 2 * K := by
    filter_upwards [hK₁, hK₂] with τ h1 h2
    rw [norm_norm]
    exact (norm_l2emb_le hs _).trans ((norm_sub_le _ _).trans (by linarith))
  have hPi : IntegrableOn
      (fun τ => ‖l2emb hs (v₁ τ - v₂ τ)‖ * ‖l2emb hs (u₁ τ - u₂ τ)‖) (Ioc 0 T) :=
    hWi.bdd_mul hVm hVb
  have hR' := (ae_restrict_iff' measurableSet_Ioc).1 hR
  have hE := ae_norm_sq_eq_of_primitive hs1 hT hwm 0 hg hprim
  filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with t ht htI
  rw [hw_emb, ht, map_zero, norm_zero]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun τ => (⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re)
    (g := fun τ => C * R * (‖l2emb hs (v₁ τ - v₂ τ)‖ * ‖l2emb hs (u₁ τ - u₂ τ)‖))
    htI.1.le ?_ ?_
  · rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hint
    have := neg_abs_le (∫ τ in (0 : ℝ)..t, (⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) :
        VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re)
    nlinarith
  · filter_upwards [hR'] with τ hτ hτt
    have hu := hτ ⟨hτt.1, hτt.2.trans htI.2⟩
    rw [Real.norm_eq_abs]
    refine (hbound τ).trans ?_
    have h0 : 0 ≤ C * ‖l2emb hs (v₁ τ - v₂ τ)‖ * ‖l2emb hs (u₁ τ - u₂ τ)‖ := by positivity
    nlinarith
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2
      (hPi.mono_set (Ioc_subset_Ioc_right htI.2))).const_mul (C * R)

end FluidEquations.IncompressibleTorus
