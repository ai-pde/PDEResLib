import PDEResLib.FluidEquations.NavierStokes.Incompressible.LocalExistence.TorusHs.Linearized

/-!
# Incompressible Navier–Stokes: difference estimate and the solution concept

Copied from `Galerkin/Tests/Problem106/Difference.lean`; declarations renamed.

* `ae_norm_sq_sub_le_ns` — two solutions `u₁, u₂` of the linearized problem (same `ν ≥ 0`,
  data `u₀`)
  with drifts `v₁, v₂` satisfy, for a.e. `t`,
  `‖u₁(t) − u₂(t)‖²_{L²} ≤ 2 C_L R ∫₀ᵗ ‖v₁ − v₂‖_{L²} ‖u₁ − u₂‖_{L²}` (`‖u₂‖_{Hˢ} ≤ R`,
  `C_L = l2DriftConst`). As in the Euler problem (`ae_norm_sq_sub_le_euler`),
  with the extra viscous term
  `−2ν∫ Re⟨−Δw, w⟩_{L²} ≤ 0` (`re_inner_laplacian_self_nonpos`), which is dropped.
* `linNS_uniqueness` — uniqueness for the linearized problem: for the difference the
  drift term cancels by `re_inner_leray_transport_self` and the viscous term is dissipative, so the
  `L²` energy identity (the linearized Euler problem's `ae_norm_sq_eq_of_primitive`) gives `‖w(t)‖²
  ≤ 0`.
* `IsNSSolution` — `u` solves the incompressible Navier–Stokes equations: a solution of the
  linearized problem whose drift is `u` itself, bounded in `Hˢ`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- The difference of the right-hand sides: `rhs₁ − rhs₂ = ℙ((v₁·∇)w) + ℙ(((v₁ − v₂)·∇)u₂) − νΔ(u₁ −
u₂)`. -/
private theorem linNSRhs_sub (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (v₁ v₂ : ℝ → Solenoidal
    d s)
    (u₁ u₂ : ℝ → Solenoidal d (s + 1)) (τ : ℝ) :
    linNSRhs hs ν v₁ u₁ τ - linNSRhs hs ν v₂ u₂ τ
      = leray (transport (r := s - 1) (by linarith) (by linarith) (v₁ τ : VectorField d s)
          (VectorField.inclusion (by linarith)
            ((TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ) : Solenoidal d
                s) : VectorField d s)))
        + leray (drift hs (v₁ τ - v₂ τ) (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
            (u₂ τ)))
        - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
            (laplacian ((u₁ τ - u₂ τ : Solenoidal d (s + 1)) : VectorField d (s + 1))) := by
  have hd : ∀ x y : Solenoidal d s, drift hs x y = transport (r := s - 1) (by linarith)
      (by linarith) (x : VectorField d s) (VectorField.inclusion (t := s - 1 + 1) (by linarith)
          (y : VectorField d s)) :=
    fun _ _ ↦ rfl
  have hL : leray (drift hs (v₁ τ) (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
      (u₁ τ)))
        - leray (drift hs (v₂ τ) (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₂ τ)))
      = leray (transport (r := s - 1) (by linarith) (by linarith) (v₁ τ : VectorField d s)
          (VectorField.inclusion (by linarith)
            ((TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ) : Solenoidal d
                s) : VectorField d s)))
        + leray (drift hs (v₁ τ - v₂ τ) (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
            (u₂ τ))) := by
    rw [← map_add, ← map_sub]
    refine congrArg leray ?_
    rw [hd, hd, hd, map_sub, Submodule.coe_sub, Submodule.coe_sub]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    abel
  have hV : ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2)
      (by linarith) (laplacian (u₁ τ : VectorField d (s + 1)))
        - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
            (laplacian (u₂ τ : VectorField d (s + 1)))
      = ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
          (laplacian ((u₁ τ - u₂ τ : Solenoidal d (s + 1)) : VectorField d (s + 1))) := by
    rw [Submodule.coe_sub, map_sub, map_sub, smul_sub]
  simp only [linNSRhs]
  rw [sub_sub_sub_comm, hL, hV]

/-- Pointwise bound: `−Re⟨rhs₁ − rhs₂, w⟩_{L²} ≤ ‖((v₁ − v₂)·∇)u₂‖_{L²} ‖w‖_{L²}` (the transport
term is orthogonal to `w`, the viscous term is dissipative). -/
private theorem neg_re_inner_linNSRhs_sub_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ}
    (hν : 0 ≤ ν) (v₁ v₂ : ℝ → Solenoidal d s) (u₁ u₂ : ℝ → Solenoidal d (s + 1)) (τ : ℝ) :
    -(⟪(VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
        (linNSRhs hs ν v₁ u₁ τ - linNSRhs hs ν v₂ u₂ τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
        ((TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ) : Solenoidal d s) :
            VectorField d s)⟫_ℂ).re
      ≤ ‖(VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
            (drift hs (v₁ τ - v₂ τ) (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
                (u₂ τ))) : VectorField d 0)‖
        * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖ := by
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  set z : VectorField d (s + 1) := ((u₁ τ - u₂ τ : Solenoidal d (s + 1)) : VectorField d (s + 1))
      with hz
  have hv := mem_solenoidal.mp (v₁ τ).property
  have hwσ := mem_solenoidal.mp (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
      (u₁ τ - u₂ τ)).property
  have hB : (⟪(VectorField.inclusion (t := 0) (by linarith)
      (VectorField.inclusion (t := s - 1) (s := s + 1 - 2)
      (by linarith) (laplacian z)) : VectorField d 0), VectorField.inclusion (t := 0) (by linarith)
        ((TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ) : Solenoidal d s) :
            VectorField d s)⟫_ℂ).re
        ≤ 0 := by
    rw [VectorField.inclusion_inclusion, TorusSobolev.Solenoidal.coe_inclusion,
        VectorField.inclusion_inclusion]
    exact re_inner_laplacian_self_nonpos (s := s + 1) (by linarith) z
  rw [linNSRhs_sub, map_sub, map_add, inner_sub_left, inner_add_left, Complex.sub_re,
      Complex.add_re,
    re_inner_leray_transport_self hs hv.1 hv.2 hwσ.2, zero_add,
        ContinuousLinearMap.map_smul_of_tower,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, Complex.smul_re,
    ← leray_incl, inner_leray_left, leray_of_isDivFree hwσ.2.inclusion]
  have key : ∀ a b c : ℝ, b ≤ 0 → |a| ≤ c → -(a - ν • b) ≤ c := fun a b c hb hac ↦ by
    rw [smul_eq_mul]; nlinarith [neg_abs_le a, mul_nonneg hν (neg_nonneg.2 hb)]
  exact key _ _ _ hB ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))

/-- **Difference estimate** for two solutions of the linearized Navier–Stokes problem. -/
theorem ae_norm_sq_sub_le_ns (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    {T : ℝ} (hT : 0 < T) {u₀ : Solenoidal d s} {v₁ v₂ : ℝ → Solenoidal d s}
    {u₁ u₂ : ℝ → Solenoidal d (s + 1)}
    (h₁ : IsLinNSSolution hs ν v₁ u₀ T u₁) (h₂ : IsLinNSSolution hs ν v₂ u₀ T u₂)
    (hv₁ : AEStronglyMeasurable v₁ (volume.restrict (Ioc 0 T)))
    (hv₂ : AEStronglyMeasurable v₂ (volume.restrict (Ioc 0 T))) {K R : ℝ}
    (hK₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖v₁ t‖ ≤ K)
    (hK₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖v₂ t‖ ≤ K)
    (hR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖TorusSobolev.Solenoidal.inclusion (t := s)
        (by linarith) (u₂ t)‖ ≤ R) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ t - u₂ t))‖ ^ 2
        ≤ 2 * l2DriftConst d hs * R *
          ∫ τ in (0 : ℝ)..t, ‖l2emb hs (v₁ τ - v₂ τ)‖ *
            ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖ :=
                by
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  have hC := l2DriftConst_nonneg (d := d) hs
  set C := l2DriftConst d hs with hC_def
  -- `w = ι(u₁ − u₂) ∈ Hˢ` is the primitive of `−g`,
  -- `g = rhs₁ − rhs₂` (as in `ae_norm_sq_sub_le_euler`)
  set w : ℝ → VectorField d s := fun t ↦
    ((TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ t - u₂ t) : Solenoidal d s) :
        VectorField d s) with hw_def
  set g : ℝ → VectorField d (s - 1) := fun τ ↦ linNSRhs hs ν v₁ u₁ τ - linNSRhs hs ν v₂ u₂ τ with
      hg_def
  have hg : IntegrableOn g (Ioc 0 T) := h₁.2.1.sub h₂.2.1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    (continuous_subtypeVal.comp (TorusSobolev.Solenoidal.inclusion (d := d) (t := s)
        (by linarith)).continuous
      ).comp_aestronglyMeasurable (h₁.1.aestronglyMeasurable.sub h₂.1.aestronglyMeasurable)
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (w t)
        = VectorField.inclusion (by linarith) (0 : VectorField d s) - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hi₁ : IntervalIntegrable (linNSRhs hs ν v₁ u₁) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₁.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (linNSRhs hs ν v₂ u₂) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₂.2.1.mono_set hsub)
    have hint : (∫ τ in (0 : ℝ)..t, g τ)
        = (∫ τ in (0 : ℝ)..t, linNSRhs hs ν v₁ u₁ τ) - ∫ τ in (0 : ℝ)..t, linNSRhs hs ν v₂ u₂ τ :=
      intervalIntegral.integral_sub hi₁ hi₂
    have hw : VectorField.inclusion (t := s - 1) (by linarith) (w t)
        = VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith)
            (u₁ t : VectorField d (s + 1))
          - VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith)
              (u₂ t : VectorField d (s + 1)) := by
      simp only [hw_def, TorusSobolev.Solenoidal.coe_inclusion, VectorField.inclusion_inclusion,
          Submodule.coe_sub, map_sub]
    rw [hw, ht₁, ht₂, hint, map_zero]
    abel
  have hw_emb : ∀ τ, l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
      (u₁ τ - u₂ τ))
      = VectorField.inclusion (t := 0) (by linarith) (w τ) := fun _ ↦ rfl
  -- pointwise bound: transport term orthogonal to `w`, viscous term dissipative
  have hbound : ∀ τ, -(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re
        ≤ C * ‖l2emb hs (v₁ τ - v₂ τ)‖ * ‖TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
            (u₂ τ)‖
          * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖ :=
              fun τ ↦
    (neg_re_inner_linNSRhs_sub_le hs hν v₁ v₂ u₁ u₂ τ).trans
      (mul_le_mul_of_nonneg_right (norm_drift_L2_le hs _ _) (norm_nonneg _))
  -- integrability of the right-hand side: `‖δv‖_{L²} ≤ 2K`, `‖w‖_{L²} ∈ L¹`
  have hWi : IntegrableOn
      (fun τ ↦ ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖)
          (Ioc 0 T) :=
    (((l2emb hs).comp (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith))).integrable_comp
      ((h₁.1.sub h₂.1).integrable one_le_two)).norm
  have hVm : AEStronglyMeasurable (fun τ ↦ ‖l2emb hs (v₁ τ - v₂ τ)‖)
      (volume.restrict (Ioc 0 T)) :=
    (l2emb hs).continuous.norm.comp_aestronglyMeasurable (hv₁.sub hv₂)
  have hVb : ∀ᵐ τ ∂(volume.restrict (Ioc 0 T)), ‖‖l2emb hs (v₁ τ - v₂ τ)‖‖ ≤ 2 * K := by
    filter_upwards [hK₁, hK₂] with τ h1 h2
    rw [norm_norm]
    exact (norm_l2emb_le hs _).trans ((norm_sub_le _ _).trans (by linarith))
  have hPi : IntegrableOn
      (fun τ ↦ ‖l2emb hs (v₁ τ - v₂ τ)‖
        * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖)
            (Ioc 0 T) :=
    hWi.bdd_mul hVm hVb
  have hR0 : 0 ≤ R := by
    have hne : volume.restrict (Ioc (0 : ℝ) T) ≠ 0 := by
      simp [Measure.restrict_eq_zero, Real.volume_Ioc, hT]
    have := ae_neBot.2 hne
    obtain ⟨t, ht⟩ := hR.exists
    exact (norm_nonneg _).trans ht
  have hR' := (ae_restrict_iff' measurableSet_Ioc).1 hR
  have hE := ae_norm_sq_eq_of_primitive hs1 hT.le hwm 0 hg hprim
  filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with t ht htI
  rw [hw_emb, ht, map_zero, norm_zero]
  have hmain : (∫ τ in (0 : ℝ)..t, -(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) :
      VectorField d 0),
        VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re)
      ≤ ∫ τ in (0 : ℝ)..t, C * R * (‖l2emb hs (v₁ τ - v₂ τ)‖
        * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖) := by
    rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le]
    by_cases hi : IntegrableOn (fun τ ↦ -(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) :
        VectorField d 0),
        VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re) (Ioc 0 t)
    · refine setIntegral_mono_ae_restrict hi
        ((hPi.mono_set (Ioc_subset_Ioc_right htI.2)).const_mul (C * R)) ?_
      filter_upwards [ae_restrict_of_ae hR', ae_restrict_mem measurableSet_Ioc] with τ hτ hτt
      have hu := hτ ⟨hτt.1, hτt.2.trans htI.2⟩
      refine (hbound τ).trans ?_
      have h0 : 0 ≤ C * ‖l2emb hs (v₁ τ - v₂ τ)‖
          * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ τ - u₂ τ))‖ :=
              by positivity
      nlinarith
    · rw [integral_undef hi]
      exact integral_nonneg fun τ ↦ mul_nonneg (mul_nonneg hC hR0) (by positivity)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hmain
  nlinarith

/-- **Linearized Navier–Stokes, uniqueness.** -/
theorem linNS_uniqueness (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    {T : ℝ} {u₀ : Solenoidal d s} {v : ℝ → Solenoidal d s} {u₁ u₂ : ℝ → Solenoidal d (s + 1)}
    (h₁ : IsLinNSSolution hs ν v u₀ T u₁) (h₂ : IsLinNSSolution hs ν v u₀ T u₂) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u₁ t = u₂ t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]
    simp
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  -- `w = ι(u₁ − u₂) ∈ Hˢ` is the primitive of `−g`, `g = rhs₁ − rhs₂` (as in `linEuler_uniqueness`)
  set w : ℝ → VectorField d s := fun t ↦
    ((TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ t - u₂ t) : Solenoidal d s) :
        VectorField d s) with hw_def
  set g : ℝ → VectorField d (s - 1) := fun τ ↦ linNSRhs hs ν v u₁ τ - linNSRhs hs ν v u₂ τ with
      hg_def
  have hg : IntegrableOn g (Ioc 0 T) := h₁.2.1.sub h₂.2.1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    (continuous_subtypeVal.comp (TorusSobolev.Solenoidal.inclusion (d := d) (t := s)
        (by linarith)).continuous
      ).comp_aestronglyMeasurable (h₁.1.aestronglyMeasurable.sub h₂.1.aestronglyMeasurable)
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (w t)
        = VectorField.inclusion (by linarith) (0 : VectorField d s) - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hi₁ : IntervalIntegrable (linNSRhs hs ν v u₁) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₁.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (linNSRhs hs ν v u₂) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₂.2.1.mono_set hsub)
    have hint : (∫ τ in (0 : ℝ)..t, g τ)
        = (∫ τ in (0 : ℝ)..t, linNSRhs hs ν v u₁ τ) - ∫ τ in (0 : ℝ)..t, linNSRhs hs ν v u₂ τ :=
      intervalIntegral.integral_sub hi₁ hi₂
    have hw : VectorField.inclusion (t := s - 1) (by linarith) (w t)
        = VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith)
            (u₁ t : VectorField d (s + 1))
          - VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith)
              (u₂ t : VectorField d (s + 1)) := by
      simp only [hw_def, TorusSobolev.Solenoidal.coe_inclusion, VectorField.inclusion_inclusion,
          Submodule.coe_sub, map_sub]
    rw [hw, ht₁, ht₂, hint, map_zero]
    abel
  -- the integrand is nonnegative: no drift difference, transport orthogonal, viscosity dissipative
  have hdz : ∀ x, drift hs 0 x = 0 := fun x ↦ by simp [drift]
  have hnn : ∀ τ, 0 ≤ (⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re := fun τ ↦ by
    have h := neg_re_inner_linNSRhs_sub_le hs hν v v u₁ u₂ τ
    rw [sub_self, hdz, map_zero, norm_zero, zero_mul] at h
    exact neg_nonpos.mp h
  have hE := ae_norm_sq_eq_of_primitive hs1 hT.le hwm 0 hg hprim
  filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with t ht htI
  rw [map_zero, norm_zero] at ht
  have hI := intervalIntegral.integral_nonneg (μ := volume) htI.1.le (fun τ _ ↦ hnn τ)
  have hsq : ‖(VectorField.inclusion (t := 0) (by linarith) (w t) : VectorField d 0)‖ ^ 2 ≤ 0 := by
    rw [ht]; nlinarith
  have h0 : VectorField.inclusion (t := 0) (by linarith) (w t)
      = VectorField.inclusion (t := 0) (by linarith) (0 : VectorField d s) := by
    rw [map_zero]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm hsq (sq_nonneg _)))
  have hw0 : TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ t - u₂ t) = 0 :=
    Subtype.ext (VectorField.inclusion_injective (by linarith) h0)
  rw [← map_zero (TorusSobolev.Solenoidal.inclusion (d := d) (t := s) (s := s + 1) (by linarith))]
      at hw0
  exact sub_eq_zero.mp (TorusSobolev.Solenoidal.inclusion_injective _ hw0)

/-- `u ∈ L²(0,T; H^{s+1}_σ)` solves the incompressible Navier–Stokes equations on `[0,T]` with data
`u₀`: it solves the linearized problem with drift `u` itself, and is bounded in `Hˢ`. -/
def IsNSSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (u₀ : Solenoidal d s) (T : ℝ)
    (u : ℝ → Solenoidal d (s + 1)) : Prop :=
  IsLinNSSolution hs ν (fun t ↦ TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u t)) u₀
      T u ∧
    ∃ R : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖TorusSobolev.Solenoidal.inclusion (t := s)
        (by linarith) (u t)‖ ≤ R

end FluidEquations.IncompressibleTorus
