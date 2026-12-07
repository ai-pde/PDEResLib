import PDEResearchLib.FluidEquations.NavierStokes.Incompressible.SpectralMethod.FourierGalerkinTorus.Scheme

/-!
# The Fourier–Galerkin scheme for Navier–Stokes: the error estimate

Copied from `Galerkin/Tests/Problem107/Error.lean`; declarations renamed.

Let `u` solve the Navier–Stokes equations on `[0,T]` (the Navier–Stokes problem's linearized problem
with drift
`u` itself, `‖u‖_{Hˢ} ≤ R`) and `u_N` the Galerkin solution (`‖u_N‖_{Hˢ} ≤ R`). For the error
`e = u − u_N`:

* `neg_re_inner_err_le` — the **pointwise bound**
  `−Re⟨g, e⟩_{L²} ≤ C_L ‖u‖_{Hˢ} ‖e‖²_{L²} + (1 + N²)^{−(s−1)/2} C_T ‖u_N‖²_{Hˢ} ‖e‖_{L²}`,
  where `g` is the difference of the right-hand sides. Writing
  `(u·∇)u − (u_N·∇)u_N = (e·∇)u + (u_N·∇)e`: the term `(u_N·∇)e` is orthogonal to `e`
  (`re_inner_leray_transport_self`), `(e·∇)u` is bounded by `norm_drift_L2_le`, the viscous term
  `νΔe` is dissipative (`re_inner_laplacian_self_nonpos`), and the truncation leaves the tail
  `(I − P_N)ℙ((u_N·∇)u_N)`, bounded by `norm_incl_sub_proj_le`;
* `ae_norm_sq_err_le` — the **error estimate**: for a.e. `t ∈ (0,T]`,
  `‖e(t)‖²_{L²} ≤ (‖(I − P_N)u₀‖²_{L²} + A² T)(1 + K T e^{KT})`, `K = 2 C_L R + 1`,
  `A = (1 + N²)^{−(s−1)/2} C_T R²`. Proof: the `L²` energy identity of the linearized Euler problem
  (`ae_norm_sq_eq_of_primitive`) for `e`, the pointwise bound, Young, and pde_ai's Grönwall lemma
  `AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral` for `η(t) = ∫₀ᵗ ‖e‖²`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- **Pointwise error bound.** `g = linNSRhs(u) + F_N(u_N)` is the difference of the right-hand
sides
(`u(t) = u₀ − ∫ linNSRhs`, `u_N(t) = P_N u₀ + ∫ F_N(u_N)`), and `e = u − u_N`. -/
theorem neg_re_inner_err_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ)
    (U : Solenoidal d (s + 1)) (V : GalSpace d s N) :
    -(⟪(VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
        (leray (drift hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) U)
            (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) U))
          - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
              (laplacian (U : VectorField d (s + 1)))
          + VectorField.inclusion (t := s - 1) (by linarith) (galField hs ν N (GalSpace.toSol N V)))
              : VectorField d 0),
      l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) U - GalSpace.toSol N
          V)⟫_ℂ).re
      ≤ l2DriftConst d hs * ‖TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) U‖
          * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) U - GalSpace.toSol N
              V)‖ ^ 2
        + (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) * (transportConst d (s - 1) * ‖V‖ ^ 2)
          * ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) U - GalSpace.toSol N
              V)‖ := by
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  have hr : (0 : ℝ) ≤ s - 1 := by linarith
  set Us := TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith) U with hUs
  set Vs := GalSpace.toSol N V with hVs
  set E := Us - Vs with hE
  set W : VectorField d 0 := l2emb hs E with hW
  have hEσ := mem_solenoidal.mp E.2
  have hVσ := mem_solenoidal.mp Vs.2
  have hVp : ∀ i k, TorusSobolev.projSymbol N k * coeff (V : VectorField d s) i k = coeff
      (V : VectorField d s) i k :=
    fun i k => by rw [← coeff_proj, GalSpace.proj_eq]
  -- `e⁺ = u − P_N u_N ∈ H^{s+1}`, with `ι e⁺ = e`
  set Ep : VectorField d (s + 1) :=
    (U : VectorField d (s + 1)) - projSmooth N (show s ≤ s + 1 by linarith) (V : VectorField d s)
        with hEp
  have hWEp : W = VectorField.inclusion (t := 0) (by linarith) Ep := ext_coeff fun i k => by
    simp only [hW, l2emb_apply, hE, Submodule.coe_sub, hUs, hVs,
        TorusSobolev.Solenoidal.coe_inclusion,
      GalSpace.coe_toSol, coeff_inclusion, coeff_sub, hEp, coeff_projSmooth, hVp]
  -- `(u·∇)u = (e·∇)u + (u_N·∇)e + (u_N·∇)u_N`
  have hD : drift hs Us Us = drift hs E Us + drift hs Vs E + drift hs Vs Vs := by
    simp only [hE, drift_apply, Submodule.coe_sub, map_sub, sub_apply]
    abel
  -- decomposition of `g` in `L²`
  have hdec : (VectorField.inclusion (t := 0) (by linarith)
        (leray (drift hs Us Us)
          - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
              (laplacian (U : VectorField d (s + 1)))
          + VectorField.inclusion (t := s - 1) (by linarith) (galField hs ν N Vs)) : VectorField d
              0)
      = VectorField.inclusion (t := 0) hr (leray (drift hs E Us))
        + VectorField.inclusion (t := 0) hr (leray (drift hs Vs E))
        + (VectorField.inclusion (t := 0) hr (leray (drift hs Vs Vs))
          - proj N (VectorField.inclusion (t := 0) hr (leray (drift hs Vs Vs))))
        - ν • VectorField.inclusion (t := 0) (s := s + 1 - 2) (by linarith) (laplacian Ep) := by
    rw [hD]
    simp only [map_add]
    refine ext_coeff fun i k => ?_
    simp only [galField, coeff_add, coeff_sub, coeff_smul_real, coeff_inclusion, coeff_projSmooth,
      coeff_laplacian, coeff_proj, hEp, hVs, GalSpace.coe_toSol]
    ring
  -- the four contributions
  have hWdiv : IsDivFree W := hEσ.2.inclusion
  have hleray : ∀ X : VectorField d (s - 1),
      ⟪(VectorField.inclusion (t := 0) hr (leray X) : VectorField d 0), W⟫_ℂ =
          ⟪VectorField.inclusion (t := 0) hr X, W⟫_ℂ :=
    fun X => by rw [← leray_incl, inner_leray_left, leray_of_isDivFree hWdiv]
  have h1 : |(⟪(VectorField.inclusion (t := 0) hr (leray (drift hs E Us)) : VectorField d 0),
      W⟫_ℂ).re|
      ≤ l2DriftConst d hs * ‖Us‖ * ‖W‖ ^ 2 := by
    rw [hleray]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := norm_drift_L2_le hs E Us
    calc _ ≤ l2DriftConst d hs * ‖l2emb hs E‖ * ‖Us‖ * ‖W‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by rw [← hW]; ring
  have h2 : (⟪(VectorField.inclusion (t := 0) hr (leray (drift hs Vs E)) : VectorField d 0),
      W⟫_ℂ).re = 0 :=
    re_inner_leray_transport_self hs hVσ.1 hVσ.2 hEσ.2
  have h3 : |(⟪(VectorField.inclusion (t := 0) hr (leray (drift hs Vs Vs))
        - proj N (VectorField.inclusion (t := 0) hr (leray (drift hs Vs Vs))) : VectorField d 0),
            W⟫_ℂ).re|
      ≤ (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) * (transportConst d (s - 1) * ‖V‖ ^ 2) * ‖W‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ((norm_incl_sub_proj_le hr N _).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ((norm_leray_le _).trans
      ((norm_drift_le hs _ _).trans (le_of_eq ?_))) (by positivity)
    rw [hVs, GalSpace.norm_toSol]
    ring
  have h4 : (⟪(VectorField.inclusion (t := 0) (s := s + 1 - 2) (by linarith) (laplacian Ep) :
      VectorField d 0), W⟫_ℂ).re
      ≤ 0 := by
    rw [hWEp]
    exact re_inner_laplacian_self_nonpos (by linarith) Ep
  have h4' : (⟪(ν • VectorField.inclusion (t := 0) (s := s + 1 - 2) (by linarith) (laplacian Ep) :
      VectorField d 0),
      W⟫_ℂ).re = ν * (⟪(VectorField.inclusion (t := 0) (s := s + 1 - 2) (by linarith) (laplacian Ep)
          : VectorField d 0),
        W⟫_ℂ).re := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, Complex.smul_re, smul_eq_mul]
  rw [hdec, inner_sub_left, inner_add_left, inner_add_left, Complex.sub_re, Complex.add_re,
    Complex.add_re, h2, h4']
  have := mul_nonpos_of_nonneg_of_nonpos hν h4
  have := neg_abs_le (⟪(VectorField.inclusion (t := 0) hr (leray (drift hs E Us)) : VectorField d
      0), W⟫_ℂ).re
  have := neg_abs_le (⟪(VectorField.inclusion (t := 0) hr (leray (drift hs Vs Vs))
        - proj N (VectorField.inclusion (t := 0) hr (leray (drift hs Vs Vs))) : VectorField d 0),
            W⟫_ℂ).re
  linarith

omit [Fintype d] [DecidableEq d] in
/-- `C_L b z² + a z ≤ (K/2) z² + A²/2` for `b ≤ R`, `a ≤ A`, `K = 2 C_L R + 1` (Young). -/
private theorem mul_mul_sq_add_mul_le_div_two_mul_sq_add_sq_div_two {z a b CL R A K : ℝ}
    (hz : 0 ≤ z) (hCL : 0 ≤ CL) (hK : K = 2 * CL * R + 1) (hb : b ≤ R) (ha : a ≤ A) :
    CL * b * z ^ 2 + a * z ≤ K / 2 * z ^ 2 + A ^ 2 / 2 := by
  have h1 : CL * b * z ^ 2 ≤ CL * R * z ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hCL) (sq_nonneg z)
  have h2 : a * z ≤ A * z := mul_le_mul_of_nonneg_right ha hz
  have h3 := sq_nonneg (z - A)
  rw [hK]
  nlinarith

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `galField (d := d) hs ν N` is continuous. -/
theorem continuous_galField (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (N : ℕ) :
    Continuous (galField (d := d) hs ν N) := by
  unfold galField
  simp only [drift_apply]
  fun_prop

/-- The Galerkin solution in integral form: `u_N(t) = P_N u₀ + ∫₀ᵗ F_N(u_N)` in `Hˢ`. -/
theorem IsGalerkinSolution.eq_add_integral {hs : (Fintype.card d : ℝ) / 2 + 1 < s} {ν : ℝ} {N : ℕ}
    {u₀ : Solenoidal d s} {T : ℝ} {uN : ℝ → GalSpace d s N} (h : IsGalerkinSolution hs ν N u₀ T uN)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (uN t : VectorField d s) = proj N (u₀ : VectorField d s)
      + ∫ τ in (0 : ℝ)..t, galField hs ν N (GalSpace.toSol N (uN τ)) := by
  have hcont : ContinuousOn uN (Icc 0 T) := fun τ hτ => (h.2 τ hτ).continuousWithinAt
  have hcF : ContinuousOn (fun τ => galField hs ν N (GalSpace.toSol N (uN τ))) (Icc 0 T) :=
    (continuous_galField hs ν N).comp_continuousOn
      ((GalSpace.toSol N).continuous.comp_continuousOn hcont)
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun τ => (uN τ : VectorField d
      s))
    ht.1 ((continuous_subtype_val.comp_continuousOn hcont).mono (Icc_subset_Icc_right ht.2))
    (fun x hx => by
      have hd := (h.2 x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))
      exact ((galSpace d s N).subtypeL.hasFDerivAt.comp_hasDerivAt x hd).hasDerivWithinAt)
    ((hcF.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  rw [key, h.1]
  show _ = proj N (u₀ : VectorField d s) + (_ - proj N (u₀ : VectorField d s))
  abel

set_option maxHeartbeats 800000 in
/-- **Error estimate** for the Fourier–Galerkin scheme: for a.e. `t ∈ (0,T]`,
`‖u(t) − u_N(t)‖²_{L²} ≤ (‖(I − P_N)u₀‖²_{L²} + A² T)(1 + K T e^{KT})` with `K = 2 C_L R + 1` and
`A = (1 + N²)^{−(s−1)/2} C_T R²`, provided `‖u‖_{Hˢ}, ‖u_N‖_{Hˢ} ≤ R`. -/
theorem ae_norm_sq_err_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ)
    {T : ℝ} (hT : 0 < T) {u₀ : Solenoidal d s} {u : ℝ → Solenoidal d (s + 1)}
    (hu : IsLinNSSolution hs ν (fun t => TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
        (u t)) u₀ T u)
    {R : ℝ} (hR0 : 0 ≤ R)
    (huR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖TorusSobolev.Solenoidal.inclusion (t := s)
        (by linarith) (u t)‖ ≤ R)
    {uN : ℝ → GalSpace d s N} (huN : IsGalerkinSolution hs ν N u₀ T uN)
    (huNR : ∀ t ∈ Icc 0 T, ‖uN t‖ ≤ R) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u t) - GalSpace.toSol N
          (uN t))‖ ^ 2
        ≤ (‖(VectorField.inclusion (t := 0) (by linarith [one_le_of_half_card_add_one_lt hs])
            (u₀ : VectorField d s)
              : VectorField d 0) - proj N (VectorField.inclusion (t := 0)
                  (by linarith [one_le_of_half_card_add_one_lt hs])
                (u₀ : VectorField d s))‖ ^ 2
            + ((1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) * (transportConst d (s - 1) * R ^ 2)) ^ 2 * T)
          * (1 + (2 * l2DriftConst d hs * R + 1) * T
            * Real.exp ((2 * l2DriftConst d hs * R + 1) * T)) := by
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  have h0s : (0 : ℝ) ≤ s := by linarith
  have hss : s ≤ s + 1 := by linarith
  have hCL : 0 ≤ l2DriftConst d hs := l2DriftConst_nonneg hs
  have hCT : 0 ≤ transportConst d (s - 1) := transportConst_nonneg _
  set CL := l2DriftConst d hs with hCLdef
  set K := 2 * CL * R + 1 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set A := (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) * (transportConst d (s - 1) * R ^ 2) with hAdef
  set y₀ := ‖(VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s) : VectorField d 0)
    - proj N (VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s))‖ ^ 2 with hy₀
  set c₀ := y₀ + A ^ 2 * T with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  -- the error `e = ι u − u_N ∈ Hˢ`
  set Ef : ℝ → Solenoidal d s := fun t => TorusSobolev.Solenoidal.inclusion hss (u t) -
      GalSpace.toSol N (uN t)
    with hEf
  set e : ℝ → VectorField d s := fun t => (Ef t : VectorField d s) with he
  set y : ℝ → ℝ := fun t => ‖l2emb hs (Ef t)‖ ^ 2 with hy
  set g : ℝ → VectorField d (s - 1) := fun τ =>
    linNSRhs hs ν (fun t => TorusSobolev.Solenoidal.inclusion hss (u t)) u τ
      + VectorField.inclusion (t := s - 1) (by linarith) (galField hs ν N (GalSpace.toSol N (uN τ)))
          with hg_def
  -- regularity of the Galerkin solution
  have hcont : ContinuousOn uN (Icc 0 T) := fun τ hτ => (huN.2 τ hτ).continuousWithinAt
  have hcF : ContinuousOn (fun τ => galField hs ν N (GalSpace.toSol N (uN τ))) (Icc 0 T) :=
    (continuous_galField hs ν N).comp_continuousOn
      ((GalSpace.toSol N).continuous.comp_continuousOn hcont)
  have hFi : IntegrableOn (fun τ => VectorField.inclusion (t := s - 1) (by linarith)
      (galField hs ν N (GalSpace.toSol N (uN τ)))) (Ioc 0 T) :=
    (((VectorField.inclusion (d := d) (t := s - 1) (s := s)
        (by linarith)).continuous.comp_continuousOn
      hcF).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hgi : IntegrableOn g (Ioc 0 T) := hu.2.1.add hFi
  have hμ : volume.restrict (Ioc (0 : ℝ) T) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have huNm : AEStronglyMeasurable uN (volume.restrict (Ioc 0 T)) :=
    (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure hμ
  have hEfm : AEStronglyMeasurable Ef (volume.restrict (Ioc 0 T)) :=
    ((TorusSobolev.Solenoidal.inclusion hss).continuous.comp_aestronglyMeasurable hu.1.1).sub
      ((GalSpace.toSol N).continuous.comp_aestronglyMeasurable huNm)
  have hwm : AEStronglyMeasurable e (volume.restrict (Ioc 0 T)) :=
    continuous_subtype_val.comp_aestronglyMeasurable hEfm
  -- `e` is the primitive of `−g` in `H^{s−1}`
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (e t)
        = VectorField.inclusion (by linarith) ((u₀ : VectorField d s) - proj N
            (u₀ : VectorField d s))
          - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [hu.2.2, ae_restrict_mem measurableSet_Ioc] with t ht htI
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htI.2
    have hi₁ : IntervalIntegrable (linNSRhs hs ν (fun t => TorusSobolev.Solenoidal.inclusion hss
        (u t)) u) volume 0 t
        :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hu.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (fun τ => VectorField.inclusion (t := s - 1) (by linarith)
        (galField hs ν N (GalSpace.toSol N (uN τ)))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hFi.mono_set hsub)
    have hN := huN.eq_add_integral (Ioc_subset_Icc_self htI)
    have hNi : VectorField.inclusion (t := s - 1) (by linarith) (uN t : VectorField d s)
        = VectorField.inclusion (by linarith) (proj N (u₀ : VectorField d s))
          + ∫ τ in (0 : ℝ)..t, VectorField.inclusion (t := s - 1) (by linarith)
              (galField hs ν N (GalSpace.toSol N (uN τ))) := by
      rw [hN, map_add, ContinuousLinearMap.intervalIntegral_comp_comm _
        ((hcF.mono (Icc_subset_Icc_right htI.2)).intervalIntegrable_of_Icc htI.1.le)]
    have hev : VectorField.inclusion (t := s - 1) (by linarith) (e t)
        = VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith)
            (u t : VectorField d (s + 1))
          - VectorField.inclusion (by linarith) (uN t : VectorField d s) := by
      simp only [he, hEf, Submodule.coe_sub, TorusSobolev.Solenoidal.coe_inclusion,
          GalSpace.coe_toSol, map_sub,
        VectorField.inclusion_inclusion]
    rw [hev, ht, hNi, hg_def, intervalIntegral.integral_add hi₁ hi₂, map_sub]
    abel
  have hE := ae_norm_sq_eq_of_primitive hs1 hT hwm _ hgi hprim
  -- the initial error
  have hw₀ : (VectorField.inclusion (t := 0) (by linarith)
      ((u₀ : VectorField d s) - proj N (u₀ : VectorField d s)) : VectorField d 0)
      = VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s) - proj N
          (VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s)) :=
    ext_coeff fun i k => by simp only [coeff_inclusion, coeff_sub, coeff_proj]
  -- pointwise bound
  have hpt : ∀ τ, -(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (e τ)⟫_ℂ).re
        ≤ CL * ‖TorusSobolev.Solenoidal.inclusion hss (u τ)‖ * ‖l2emb hs (Ef τ)‖ ^ 2
          + (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) * (transportConst d (s - 1) * ‖uN τ‖ ^ 2)
            * ‖l2emb hs (Ef τ)‖ :=
    fun τ => neg_re_inner_err_le hs hν N (u τ) (uN τ)
  -- integrability of `y = ‖e‖²_{L²}`
  have hyI : IntervalIntegrable y volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ?_
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have h2 : MemLp (fun t => GalSpace.toSol N (uN t)) (2 : ℕ) (volume.restrict (Ioc 0 T)) :=
      MemLp.of_bound ((GalSpace.toSol N).continuous.comp_aestronglyMeasurable huNm) R
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => by
          rw [GalSpace.norm_toSol]; exact huNR t (Ioc_subset_Icc_self ht)))
    have h1 : MemLp (fun t => TorusSobolev.Solenoidal.inclusion hss (u t)) (2 : ℕ)
        (volume.restrict (Ioc 0 T)) :=
      (TorusSobolev.Solenoidal.inclusion hss).comp_memLp' (by exact_mod_cast hu.1)
    exact ((l2emb hs).comp_memLp' (h1.sub h2)).integrable_norm_pow two_ne_zero
  have hyI' : ∀ t ∈ Icc 0 T, IntervalIntegrable y volume 0 t := fun t ht =>
    hyI.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact ht))
  set η : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, y τ with hη
  -- `y(t) ≤ y₀ + K η(t) + A² t`
  have huR' := (ae_restrict_iff' measurableSet_Ioc).1 huR
  have hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y t ≤ y₀ + K * η t + A ^ 2 * t := by
    filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with t ht htI
    have hyt := hyI' t (Ioc_subset_Icc_self htI)
    have hint : (∫ τ in (0 : ℝ)..t, -(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) :
        VectorField d 0),
          VectorField.inclusion (t := 0) (by linarith) (e τ)⟫_ℂ).re)
        ≤ ∫ τ in (0 : ℝ)..t, (K / 2 * y τ + A ^ 2 / 2) := by
      have hRi : IntervalIntegrable (fun τ => K / 2 * y τ + A ^ 2 / 2) volume 0 t :=
        (hyt.const_mul _).add intervalIntegrable_const
      rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le]
      by_cases hi : IntegrableOn (fun τ => -(⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) :
          VectorField d 0),
          VectorField.inclusion (t := 0) (by linarith) (e τ)⟫_ℂ).re) (Ioc 0 t)
      · refine setIntegral_mono_ae_restrict hi
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).1 hRi) ?_
        filter_upwards [ae_restrict_of_ae huR', ae_restrict_mem measurableSet_Ioc] with τ hτ hτt
        have hτT : τ ∈ Ioc 0 T := ⟨hτt.1, hτt.2.trans htI.2⟩
        have hu1 := hτ hτT
        have hu2 := huNR τ (Ioc_subset_Icc_self hτT)
        have hz := norm_nonneg (l2emb hs (Ef τ))
        have hp : 0 ≤ (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) := by positivity
        have hA' : (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) * (transportConst d (s - 1) * ‖uN τ‖ ^ 2)
            ≤ A := by
          rw [hAdef]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hu2 2) hCT) hp
        have hA0 : 0 ≤ (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2)
            * (transportConst d (s - 1) * ‖uN τ‖ ^ 2) := by positivity
        exact (hpt τ).trans
            (mul_mul_sq_add_mul_le_div_two_mul_sq_add_sq_div_two hz hCL hKdef hu1 hA')
      · rw [integral_undef hi]
        refine integral_nonneg fun τ => ?_
        have : 0 ≤ y τ := by simp only [hy]; positivity
        exact add_nonneg (mul_nonneg (div_nonneg hK0 zero_le_two) this) (by positivity)
    have hcalc : ∫ τ in (0 : ℝ)..t, (K / 2 * y τ + A ^ 2 / 2) = K / 2 * η t + A ^ 2 / 2 * t := by
      rw [intervalIntegral.integral_add (hyt.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [hcalc, intervalIntegral.integral_neg] at hint
    have hyt' : y t = ‖(VectorField.inclusion (t := 0) (by linarith) (e t) : VectorField d 0)‖ ^ 2
        := rfl
    rw [hyt', ht, hw₀]
    linarith
  -- Grönwall for `η(t) = ∫₀ᵗ y`
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    hyI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hμ' : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hineq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), deriv η t ≤ K * η t + c₀ := by
    have hder := (ae_restrict_iff' measurableSet_Icc).2
      (hyI.ae_hasDerivAt_integral.mono fun t ht htI => ht (by rwa [uIcc_of_le hT.le]))
    rw [← hμ'] at hder ⊢
    filter_upwards [hder, hle, ae_restrict_mem measurableSet_Ioc] with t ht1 ht2 htI
    rw [(ht1 0 left_mem_uIcc).deriv, hc₀]
    have : A ^ 2 * t ≤ A ^ 2 * T := mul_le_mul_of_nonneg_left htI.2 (sq_nonneg _)
    linarith
  have hgr := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral (φ := fun _ => c₀) (δ := 0)
      hT.le hK0 hηac
    intervalIntegrable_const hineq (fun _ _ => hc₀0) (by simp [hη]) le_rfl
  filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have h1 := hgr t (Ioc_subset_Icc_self htI)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, zero_add] at h1
  have h2 : K * η t ≤ K * (Real.exp (K * T) * (T * c₀)) := mul_le_mul_of_nonneg_left h1 hK0
  have h3 : A ^ 2 * t ≤ A ^ 2 * T := mul_le_mul_of_nonneg_left htI.2 (sq_nonneg _)
  show y t ≤ c₀ * (1 + K * T * Real.exp (K * T))
  nlinarith

end FluidEquations.IncompressibleTorus
