import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Space

/-!
# Quasilinear symmetric hyperbolic systems: the difference estimate

The `ℝⁿ` counterpart of `FluidEquations/…/Incompressible/LocalExistence/TorusHs/Difference.lean`.

* `opVarL2Const a hs`, the constant of `exists_norm_opVarL2_le`, and
  `norm_incl_drift_sub_le`: `‖Σₖ (Aₖ(v₁) − Aₖ(v₂))∂ₖu‖_{L²} ≤ C₂ ‖v₁ − v₂‖_{L²} ‖u‖_{Hˢ}`;
* `ae_norm_sq_sub_le_quasi` — **difference estimate**: two solutions `u₁, u₂` of the linearized
  problem (no forcing, same data) with coefficient fields `v₁, v₂` (`‖vᵢ‖_{Hˢ} ≤ K`,
  `‖u₂‖_{Hˢ} ≤ R`) satisfy, for `w = u₁ − u₂`,

    `‖w(t)‖²_{L²} ≤ 2 C₁ K ∫₀ᵗ ‖w‖²_{L²} + 2 C₂ R ∫₀ᵗ ‖v₁ − v₂‖_{L²} ‖w‖_{L²}`,

  `C₁ = quasiL2Const a hs`, `C₂ = opVarL2Const a hs`. Proof: the `L²` energy identity
  (`ae_norm_sq_eq_of_primitive`) for `w`, `w' = −Σₖ Aₖ(v₁)∂ₖw − Σₖ (Aₖ(v₁) − Aₖ(v₂))∂ₖu₂`;
  the first term is bounded by `abs_re_inner_quasiOp_L2_le` (it does not cancel, unlike in the
  incompressible Euler case), the second by `norm_incl_drift_sub_le`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace

open scoped InnerProductSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- The constant of `exists_norm_opVarL2_le`. -/
def opVarL2Const (hs : (n : ℝ) / 2 + 1 < s) : ℝ :=
  Classical.choose (exists_norm_opVarL2_le a hs)

/-- If `(n : ℝ) / 2 + 1 < s`, then `opVarL2Const a hs` is nonnegative. -/
theorem opVarL2Const_nonneg (hs : (n : ℝ) / 2 + 1 < s) : 0 ≤ opVarL2Const a hs :=
  (Classical.choose_spec (exists_norm_opVarL2_le a hs)).1

/-- If `(n : ℝ) / 2 + 1 < s`, then the norm of `opVarL2 a hs v u` is bounded above by
`opVarL2Const a hs * ‖v‖ * ‖u‖`. -/
theorem norm_opVarL2_le (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] 0) (u : 𝐇[n, m] s) :
    ‖opVarL2 a hs v u‖ ≤ opVarL2Const a hs * ‖v‖ * ‖u‖ :=
  (Classical.choose_spec (exists_norm_opVarL2_le a hs)).2 v u

/-- `drift(v₁)u − drift(v₂)u = Σₖⱼ Aʲₖ (v₁ − v₂)ⱼ ∂ₖu`. -/
theorem drift_sub_drift (hs : (n : ℝ) / 2 + 1 < s) (v₁ v₂ u : 𝐇ᵣ[n, m] s) :
    drift a hs v₁ u - drift a hs v₂ u
      = opVar a (r := s - 1) (by linarith) (by linarith) ((v₁ - v₂ : 𝐇ᵣ[n, m] s) :
          𝐇[n, m] s) (inclusion _ (s' := s - 1 + 1) (by linarith) (u : 𝐇[n, m] s)) := by
  rw [drift_apply, drift_apply, quasiOp_apply, quasiOp_apply, Submodule.coe_sub, map_sub,
    sub_apply]
  abel

/-- `‖Σₖ (Aₖ(v₁) − Aₖ(v₂))∂ₖu‖_{L²} ≤ C₂ ‖v₁ − v₂‖_{L²} ‖u‖_{Hˢ}`. -/
theorem norm_incl_drift_sub_le (hs : (n : ℝ) / 2 + 1 < s) (v₁ v₂ u : 𝐇ᵣ[n, m] s) :
    ‖(inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs])
        (drift a hs v₁ u - drift a hs v₂ u) : 𝐇[n, m] 0)‖
      ≤ opVarL2Const a hs * ‖l2emb n m hs (v₁ - v₂)‖ * ‖u‖ := by
  rw [drift_sub_drift, incl_opVar_eq_opVarL2]
  exact norm_opVarL2_le a hs _ _

/-- The real-variable step of the difference estimate: from `y(t) = −2 ∫₀ᵗ f` and
`|f| ≤ α y + β p` a.e. on `(0, T]`, with `y`, `p` integrable, `y(t) ≤ 2α ∫₀ᵗ y + 2β ∫₀ᵗ p`. -/
private theorem le_of_eq_neg_two_mul_integral {T t α β : ℝ} {f y p : ℝ → ℝ} (htI : t ∈ Ioc 0 T)
    (hy : IntegrableOn y (Ioc 0 T)) (hp : IntegrableOn p (Ioc 0 T))
    (hb : ∀ᵐ τ, τ ∈ Ioc 0 T → |f τ| ≤ α * y τ + β * p τ)
    (ht : y t = 0 ^ 2 - 2 * ∫ τ in (0 : ℝ)..t, f τ) :
    y t ≤ 2 * α * (∫ τ in (0 : ℝ)..t, y τ) + 2 * β * ∫ τ in (0 : ℝ)..t, p τ := by
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htI.2
  have hyt : IntervalIntegrable y volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hy.mono_set hsub)
  have hpt : IntervalIntegrable p volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hp.mono_set hsub)
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f)
    (g := fun τ ↦ α * y τ + β * p τ) htI.1.le (by
      filter_upwards [hb] with τ hτ hτt
      rw [Real.norm_eq_abs]
      exact hτ ⟨hτt.1, hτt.2.trans htI.2⟩) ((hyt.const_mul _).add (hpt.const_mul _))
  rw [intervalIntegral.integral_add (hyt.const_mul _) (hpt.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Real.norm_eq_abs] at hint
  have := neg_abs_le (∫ τ in (0 : ℝ)..t, f τ)
  rw [ht]
  linarith

/-- **Difference estimate** for two solutions of the linearized problem with coefficient fields
`v₁, v₂`. -/
theorem ae_norm_sq_sub_le_quasi (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ} (hT : 0 < T)
    {u₀ : 𝐇ᵣ[n, m] s} {v₁ v₂ u₁ u₂ : ℝ → 𝐇ᵣ[n, m] s}
    (h₁ : IsLinSolution a hs v₁ 0 u₀ T u₁) (h₂ : IsLinSolution a hs v₂ 0 u₀ T u₂)
    (hv₁ : AEStronglyMeasurable v₁ (volume.restrict (Ioc 0 T)))
    (hv₂ : AEStronglyMeasurable v₂ (volume.restrict (Ioc 0 T))) {K R : ℝ}
    (hK₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖v₁ t‖ ≤ K)
    (hK₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖v₂ t‖ ≤ K)
    (hR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u₂ t‖ ≤ R) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖l2emb n m hs (u₁ t - u₂ t)‖ ^ 2
        ≤ 2 * quasiL2Const a hs * K * (∫ τ in (0 : ℝ)..t, ‖l2emb n m hs (u₁ τ - u₂ τ)‖ ^ 2)
          + 2 * opVarL2Const a hs * R *
            ∫ τ in (0 : ℝ)..t, ‖l2emb n m hs (v₁ τ - v₂ τ)‖ * ‖l2emb n m hs (u₁ τ - u₂ τ)‖ := by
  have hs1 : 1 ≤ s := (one_lt_of_half_add_one_lt hs).le
  have hC₁ := quasiL2Const_nonneg a hs
  have hC₂ := opVarL2Const_nonneg a hs
  set C₁ := quasiL2Const a hs
  set C₂ := opVarL2Const a hs
  set L := l2emb n m hs
  -- `w = u₁ − u₂` is the primitive of `−g`, `g = rhs₁ − rhs₂`
  set w : ℝ → 𝐇[n, m] s := fun t ↦ ((u₁ t - u₂ t : 𝐇ᵣ[n, m] s) : 𝐇[n, m] s)
    with hw_def
  set g : ℝ → 𝐇[n, m] (s - 1) := fun τ ↦ linRhs a hs v₁ 0 u₁ τ - linRhs a hs v₂ 0 u₂ τ
    with hg_def
  have hg : IntegrableOn g (Ioc 0 T) := h₁.2.1.sub h₂.2.1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    continuous_subtypeVal.comp_aestronglyMeasurable
      (h₁.1.aestronglyMeasurable.sub h₂.1.aestronglyMeasurable)
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      inclusion _ (s' := s - 1) (by linarith) (w t)
        = inclusion _ (by linarith) (0 : 𝐇[n, m] s) - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hi₁ : IntervalIntegrable (linRhs a hs v₁ 0 u₁) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₁.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (linRhs a hs v₂ 0 u₂) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₂.2.1.mono_set hsub)
    have hint : (∫ τ in (0 : ℝ)..t, g τ)
        = (∫ τ in (0 : ℝ)..t, linRhs a hs v₁ 0 u₁ τ) - ∫ τ in (0 : ℝ)..t,
            linRhs a hs v₂ 0 u₂ τ :=
      intervalIntegral.integral_sub hi₁ hi₂
    simp only [hw_def, Submodule.coe_sub, map_sub, map_zero, hint]
    rw [ht₁, ht₂]
    abel
  have hw_emb : ∀ τ, L (u₁ τ - u₂ τ) = inclusion _ (s' := 0) (by linarith) (w τ) := fun _ ↦ rfl
  -- pointwise bound: `g = Σₖ Aₖ(v₁)∂ₖw + Σₖ (Aₖ(v₁) − Aₖ(v₂))∂ₖu₂`
  have hbound : ∀ τ, |(⟪(inclusion _ (s' := 0) (by linarith) (g τ) : 𝐇[n, m] 0),
      inclusion _ (s' := 0) (by linarith) (w τ)⟫_ℂ).re|
        ≤ C₁ * ‖v₁ τ‖ * ‖L (u₁ τ - u₂ τ)‖ ^ 2
          + C₂ * ‖L (v₁ τ - v₂ τ)‖ * ‖u₂ τ‖ * ‖L (u₁ τ - u₂ τ)‖ := by
    intro τ
    have hgτ : g τ = drift a hs (v₁ τ) (u₁ τ - u₂ τ)
        + (drift a hs (v₁ τ) (u₂ τ) - drift a hs (v₂ τ) (u₂ τ)) := by
      simp only [hg_def, linRhs, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, sub_zero,
        map_sub]
      abel
    rw [hgτ, map_add, inner_add_left, Complex.add_re]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [drift_apply]
      exact abs_re_inner_quasiOp_L2_le a hs (v₁ τ).property (u₁ τ - u₂ τ).property
    · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [← hw_emb]
      exact mul_le_mul_of_nonneg_right (norm_incl_drift_sub_le a hs _ _ _) (norm_nonneg _)
  -- integrability: `‖δv‖_{L²} ≤ 2K`, `‖w‖_{L²} ∈ L²`
  have hWm : MemLp (fun τ ↦ L (u₁ τ - u₂ τ)) 2 (volume.restrict (Ioc 0 T)) :=
    L.comp_memLp' (h₁.1.sub h₂.1)
  have hWi : IntegrableOn (fun τ ↦ ‖L (u₁ τ - u₂ τ)‖) (Ioc 0 T) :=
    (hWm.integrable one_le_two).norm
  have hYi : IntegrableOn (fun τ ↦ ‖L (u₁ τ - u₂ τ)‖ ^ 2) (Ioc 0 T) :=
    hWm.integrable_norm_pow two_ne_zero
  have hVm : AEStronglyMeasurable (fun τ ↦ ‖L (v₁ τ - v₂ τ)‖) (volume.restrict (Ioc 0 T)) :=
    L.continuous.norm.comp_aestronglyMeasurable (hv₁.sub hv₂)
  have hVb : ∀ᵐ τ ∂(volume.restrict (Ioc 0 T)), ‖‖L (v₁ τ - v₂ τ)‖‖ ≤ 2 * K := by
    filter_upwards [hK₁, hK₂] with τ h1 h2
    rw [norm_norm]
    exact (norm_l2emb_le hs _).trans ((norm_sub_le _ _).trans (by linarith))
  have hPi : IntegrableOn (fun τ ↦ ‖L (v₁ τ - v₂ τ)‖ * ‖L (u₁ τ - u₂ τ)‖) (Ioc 0 T) :=
    hWi.bdd_mul hVm hVb
  have hK₁' := (ae_restrict_iff' measurableSet_Ioc).1 hK₁
  have hR' := (ae_restrict_iff' measurableSet_Ioc).1 hR
  have hE := ae_norm_sq_eq_of_primitive hs1 hT.le hwm 0 hg hprim
  filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with t ht htI
  rw [map_zero, norm_zero, ← hw_emb] at ht
  refine (le_of_eq_neg_two_mul_integral (α := C₁ * K) (β := C₂ * R) htI hYi hPi ?_ ht).trans_eq
    (by ring)
  filter_upwards [hK₁', hR'] with τ hτK hτR hτ
  have hk := hτK hτ
  have hu := hτR hτ
  refine (hbound τ).trans ?_
  have hy0 : 0 ≤ ‖L (u₁ τ - u₂ τ)‖ ^ 2 := sq_nonneg _
  have h1 : C₁ * ‖v₁ τ‖ * ‖L (u₁ τ - u₂ τ)‖ ^ 2 ≤ C₁ * K * ‖L (u₁ τ - u₂ τ)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC₁) hy0
  have h0 : 0 ≤ C₂ * (‖L (v₁ τ - v₂ τ)‖ * ‖L (u₁ τ - u₂ τ)‖) := by positivity
  have h2 : C₂ * (‖L (v₁ τ - v₂ τ)‖ * ‖L (u₁ τ - u₂ τ)‖) * ‖u₂ τ‖
      ≤ C₂ * (‖L (v₁ τ - v₂ τ)‖ * ‖L (u₁ τ - u₂ τ)‖) * R :=
    mul_le_mul_of_nonneg_left hu h0
  linarith

end HyperbolicEquations.Quasilinear
