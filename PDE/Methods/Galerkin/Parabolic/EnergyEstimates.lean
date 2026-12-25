import PDE.Methods.Galerkin.Parabolic.GalerkinODE

/-!
# Galerkin energy estimates (Evans §7.1.2, Theorem 2)

The three a-priori bounds on the Galerkin approximations `uₘ`, uniform in `m`:
pointwise `‖uₘ(t)‖²_{L²}`, integrated `∫‖uₘ‖²_{H¹}`, and integrated `∫‖uₘ'‖²_{H⁻¹}`,
each dominated by `C(‖f‖² + ‖g‖²)` - energy identity + Grönwall.
-/

open MeasureTheory ENNReal Filter Topology NNReal


variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

-- Energy bound 1: pointwise L² of u_m  ‖u_m(t)‖²_L² ≤ C(‖f‖² + ‖g‖²)  a.e. t
-- Proof: energy identity + Gronwall on ‖u_m(t)‖²_L² with IC ≤ ‖g‖²
lemma galerkin_bound_L2_pointwise
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ}
        (dCoeffs : Fin m → ℝ → ℝ), GalerkinRegular T dCoeffs →
        GalerkinODE G P T f g dCoeffs →
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
          ‖WkpU.toLp (uapprox G dCoeffs t).val‖^2
            ≤ C * (‖f‖^2 + ‖g‖^2) := by
  refine ⟨Real.exp ((1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ))) * T),
    (Real.exp_pos _).le, ?_⟩
  intro f g m dCoeffs hreg hODE
  have hKnn : 0 ≤ 1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) := by
    have h2 : 0 ≤ M ^ 2 * (d : ℝ) / (2 * θ) := div_nonneg (by positivity) (by linarith)
    nlinarith [hMpos, hθ, h2]
  -- the energy is absolutely continuous on `[0,T]`; that is all Grönwall needs
  have hηac : AbsolutelyContinuousOnInterval
      (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) 0 T := uapprox_L2_normSq_ac G hreg
  have hφint : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume 0 T := by
    apply MeasureTheory.IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le hT.le]
    have hnorm : MemLp (fun t => ‖f t‖) 2 (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)) :=
      (Lp.memLp f).norm
    exact hnorm.integrable_sq
  have hineq : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)),
      deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t
        ≤ (1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)))
            * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 + ‖f t‖ ^ 2 := by
    filter_upwards [galerkin_diff_ineq hθ hMpos G P T f g dCoeffs hP_para hP_bdd
      (hreg.ae_differentiableAt hT.le) hODE] with t hC2
    nlinarith [hC2, mul_nonneg hθ.le (sq_nonneg ‖uapprox G dCoeffs t‖)]
  have hgron := gronwall_integrating_factor_ac hT.le hKnn hηac hφint hineq
    (fun t _ => sq_nonneg _) (uapprox_init G P T f g dCoeffs hODE) (sq_nonneg _)
  have hfnorm : (∫ s in (0:ℝ)..T, ‖f s‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← L2TL2_norm_sq]
  rw [hfnorm] at hgron
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  have h := hgron t ht
  rwa [add_comm (‖g‖ ^ 2) (‖f‖ ^ 2)] at h


-- Energy bound 2: L²(0,T;H¹₀) integral  ∫ ‖u_m(t)‖²_H¹ ≤ C(‖f‖² + ‖g‖²)
lemma galerkin_bound_H1_integral
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ}
        (dCoeffs : Fin m → ℝ → ℝ), GalerkinRegular T dCoeffs →
        GalerkinODE G P T f g dCoeffs →
        (∫ t in Set.Icc (0:ℝ) T, ‖uapprox G dCoeffs t‖^2)
          ≤ C * (‖f‖^2 + ‖g‖^2) := by
  obtain ⟨C₁, hC₁nn, hC₁⟩ := galerkin_bound_L2_pointwise hθ hMpos G P T hT hP_para hP_bdd
  have hKnn : 0 ≤ 1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)) := by
    have h2 : 0 ≤ M ^ 2 * (d : ℝ) / (2 * θ) := div_nonneg (by positivity) (by linarith)
    nlinarith [hMpos, hθ, h2]
  refine ⟨((1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ))) * T * C₁ + 1) / θ,
    div_nonneg (by nlinarith [mul_nonneg (mul_nonneg hKnn hT.le) hC₁nn]) hθ.le, ?_⟩
  intro f g m dCoeffs hreg hODE
  -- the energy `η = ‖uₘ(·)‖²_{L²} = ∑ₖ dₖ²` is continuous and absolutely continuous
  have hηac : AbsolutelyContinuousOnInterval
      (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) 0 T := uapprox_L2_normSq_ac G hreg
  have hηcont : Continuous (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) := by
    have hfun : (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
        = fun t => ∑ k : Fin m, dCoeffs k t ^ 2 := by
      funext s; exact uapprox_L2_normSq G dCoeffs s
    rw [hfun]
    exact continuous_finsetSum _ (fun k _ => (hreg.cont k).pow 2)
  have hHcont : Continuous (fun t => ‖uapprox G dCoeffs t‖ ^ 2) :=
    (continuous_finsetSum _
      (fun k _ => (hreg.cont k).smul continuous_const)).norm.pow 2
  have hηint : IntegrableOn (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
      (Set.Icc (0:ℝ) T) := hηcont.integrableOn_Icc
  -- `deriv η` is merely `L¹` here - exactly what absolute continuity delivers
  have hη'int : IntegrableOn
      (fun t => deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t)
      (Set.Icc (0:ℝ) T) := by
    have h := hηac.intervalIntegrable_deriv
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le] at h
  have hHint : IntegrableOn (fun t => ‖uapprox G dCoeffs t‖ ^ 2)
      (Set.Icc (0:ℝ) T) := hHcont.integrableOn_Icc
  have hφint : IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Icc (0:ℝ) T) := by
    have hnorm : MemLp (fun t => ‖f t‖) 2 (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)) :=
      (Lp.memLp f).norm
    exact hnorm.integrable_sq
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)),
      θ * ‖uapprox G dCoeffs t‖ ^ 2
        ≤ (1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)))
            * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 + ‖f t‖ ^ 2
          - deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t := by
    filter_upwards [galerkin_diff_ineq hθ hMpos G P T f g dCoeffs hP_para hP_bdd
      (hreg.ae_differentiableAt hT.le) hODE] with t ht
    linarith [ht]
  have hKη_int : IntegrableOn (fun t => (1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)))
      * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) (Set.Icc (0:ℝ) T) := hηint.const_mul _
  have hKηφ_int : IntegrableOn (fun t => (1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)))
      * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 + ‖f t‖ ^ 2) (Set.Icc (0:ℝ) T) :=
    hKη_int.add hφint
  have hmono : (∫ t in Set.Icc (0:ℝ) T, θ * ‖uapprox G dCoeffs t‖ ^ 2)
      ≤ ∫ t in Set.Icc (0:ℝ) T, ((1 + 2 * (θ / 2 + M + M ^ 2 * (d : ℝ) / (2 * θ)))
          * ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2 + ‖f t‖ ^ 2
          - deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t) :=
    MeasureTheory.integral_mono_ae (hHint.const_mul θ) (hKηφ_int.sub hη'int) hae
  rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub hKηφ_int hη'int,
      MeasureTheory.integral_add hKη_int hφint,
      MeasureTheory.integral_const_mul] at hmono
  -- FTC for absolutely continuous functions replaces the classical `C¹` FTC here
  have hFTCη : (∫ t in Set.Icc (0:ℝ) T,
        deriv (fun t => ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2) t)
      = ‖WkpU.toLp (uapprox G dCoeffs T).val‖ ^ 2
        - ‖WkpU.toLp (uapprox G dCoeffs 0).val‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    exact hηac.integral_deriv_eq_sub
  have hφnorm : (∫ t in Set.Icc (0:ℝ) T, ‖f t‖ ^ 2) = ‖f‖ ^ 2 := (L2TL2_norm_sq f).symm
  have hvol : MeasureTheory.volume.real (Set.Icc (0:ℝ) T) = T := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hηbound : (∫ t in Set.Icc (0:ℝ) T, ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
      ≤ T * (C₁ * (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
    calc (∫ t in Set.Icc (0:ℝ) T, ‖WkpU.toLp (uapprox G dCoeffs t).val‖ ^ 2)
        ≤ ∫ _t in Set.Icc (0:ℝ) T, C₁ * (‖f‖ ^ 2 + ‖g‖ ^ 2) :=
          MeasureTheory.integral_mono_ae hηint
            (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            (hC₁ f g dCoeffs hreg hODE)
      _ = T * (C₁ * (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
          rw [MeasureTheory.setIntegral_const, hvol, smul_eq_mul]
  rw [hFTCη, hφnorm] at hmono
  have hη0 : ‖WkpU.toLp (uapprox G dCoeffs 0).val‖ ^ 2 ≤ ‖g‖ ^ 2 :=
    uapprox_init G P T f g dCoeffs hODE
  have hKη := mul_le_mul_of_nonneg_left hηbound hKnn
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
  nlinarith [hmono, hKη, sq_nonneg ‖WkpU.toLp (uapprox G dCoeffs T).val‖, hη0]


-- (`L2ToHinvCLM_apply` now lives in `Foundations/gelfand_triple.lean`.)

/-- **(E1)** L²-orthogonal projection of `v` onto `span{w₀,…,w_{m-1}}`, as an `H¹₀` element. -/
noncomputable def galerkinProj (G : GalerkinBasis d U hU) (m : ℕ) (v : H1U0 d U hU) :
    H1U0 d U hU :=
  ∑ k : Fin m, (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ) • G.w (k : ℕ)

lemma galerkinProj_toLp (G : GalerkinBasis d U hU) (m : ℕ) (v : H1U0 d U hU) :
    WkpU.toLp (galerkinProj G m v).val
      = ∑ k : Fin m, (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)
          • WkpU.toLp (G.w (k : ℕ)).val :=
  galerkin_combo_toLp G (fun k => inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val))

/-- The projection is `L²`-non-expansive: `‖P_m v‖_{L²} ≤ ‖v‖_{H¹}` (Parseval + Bessel). -/
lemma galerkinProj_L2_le (G : GalerkinBasis d U hU) (m : ℕ) (v : H1U0 d U hU) :
    ‖WkpU.toLp (galerkinProj G m v).val‖ ≤ ‖v‖ := by
  have hon : Orthonormal ℝ (fun k : Fin m => WkpU.toLp (G.w (k : ℕ)).val) :=
    G.orthonormal_L2.comp _ Fin.val_injective
  have hnorm_eq : ‖WkpU.toLp (galerkinProj G m v).val‖ ^ 2
      = ∑ k : Fin m, (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ) ^ 2 :=
    galerkin_combo_normSq G (fun k => inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val))
  have hbessel : (∑ k : Fin m,
      (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ) ^ 2)
      ≤ ‖WkpU.toLp v.val‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (hon.sum_inner_products_le (x := WkpU.toLp v.val)
      (s := Finset.univ))
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hL2 := H1U0.l2_norm_le_norm v
  nlinarith [hnorm_eq, hbessel, hL2, norm_nonneg (WkpU.toLp (galerkinProj G m v).val),
    norm_nonneg (WkpU.toLp v.val), norm_nonneg v]

/-- The projection is `H¹`-non-expansive (the added basis property). -/
lemma galerkinProj_H1_le (G : GalerkinBasis d U hU) (m : ℕ) (v : H1U0 d U hU) :
    ‖galerkinProj G m v‖ ≤ ‖v‖ := G.projL2_H1_le m v

/-- **(E1 pairing)** From the Galerkin ODE, `(u'ₘ, v)_{L²} = (f, Pₘv)_{L²} − B[uₘ, Pₘv]`. -/
lemma galerkin_uprime_pairing {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (G : GalerkinBasis d U hU) (P : ParabolicCoeffs d) {M : ℝ} (hP_bdd : P.IsBounded M)
    {m : ℕ} (dCoeffs : Fin m → ℝ → ℝ) (t : ℝ) (fL2 : Lp ℝ 2 (μU d U))
    (hODE : ∀ k : Fin m, deriv (dCoeffs k) t
      + ∑ j : Fin m, dCoeffs j t * parabilinform P (G.w (j : ℕ)) (G.w (k : ℕ))
      = inner ℝ fL2 (WkpU.toLp (G.w (k : ℕ)).val))
    (v : H1U0 d U hU) :
    inner ℝ (WkpU.toLp (u'approx G dCoeffs t).val) (WkpU.toLp v.val)
      = inner ℝ fL2 (WkpU.toLp (galerkinProj G m v).val)
        - parabilinform P (uapprox G dCoeffs t) (galerkinProj G m v) := by
  have e1 : inner ℝ (WkpU.toLp (u'approx G dCoeffs t).val) (WkpU.toLp v.val)
      = ∑ k : Fin m, deriv (dCoeffs k) t
          * inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val) := by
    unfold u'approx
    rw [galerkin_combo_toLp G (fun k => deriv (dCoeffs k) t), sum_inner]
    exact Finset.sum_congr rfl (fun k _ => by rw [real_inner_smul_left, real_inner_comm])
  have e2 : inner ℝ fL2 (WkpU.toLp (galerkinProj G m v).val)
      = ∑ k : Fin m, inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val)
          * inner ℝ fL2 (WkpU.toLp (G.w (k : ℕ)).val) := by
    rw [galerkinProj_toLp, inner_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [real_inner_smul_right])
  have e3 : parabilinform P (uapprox G dCoeffs t) (galerkinProj G m v)
      = ∑ k : Fin m, inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val)
          * ∑ j : Fin m, dCoeffs j t * parabilinform P (G.w (j : ℕ)) (G.w (k : ℕ)) := by
    unfold galerkinProj uapprox
    rw [parabilinform_sum_right (P := P) hP_bdd]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [parabilinform_sum_left (P := P) hP_bdd]
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  linear_combination (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ) * hODE k

-- Energy bound 3: L²(0,T; H⁻¹) integral on u'_m  ∫ ‖u'_m(t)‖²_H⁻¹ ≤ C(‖f‖² + ‖g‖²)
--complication by needing to show u'm is in H^-1, but that causes a heartbeat blowup where it cannot refer that far up the tree
lemma galerkin_bound_Hinv_integral
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ}
        (dCoeffs : Fin m → ℝ → ℝ), GalerkinRegular T dCoeffs →
        GalerkinODE G P T f g dCoeffs →
        (∫ t in Set.Icc (0:ℝ) T,
            (hinvNormOfH1 (u'approx G dCoeffs t))^2)
          ≤ C * (‖f‖^2 + ‖g‖^2) := by
  obtain ⟨C₂, hC₂nn, hC₂⟩ := galerkin_bound_H1_integral hθ hMpos G P T hT hP_para hP_bdd
  refine ⟨2 + 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2 * C₂, by positivity, ?_⟩
  intro f g m dCoeffs hreg hODE
  -- pointwise bound: hinvNormOfH1(u'ₘ) ≤ ‖f t‖ + C'‖uₘ‖_{H¹}
  have hpoint : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)),
      hinvNormOfH1 (u'approx G dCoeffs t)
        ≤ ‖f t‖ + M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖uapprox G dCoeffs t‖ := by
    obtain ⟨hODE1, _⟩ := hODE
    filter_upwards [ae_all_iff.2 hODE1] with t ht
    rw [hinvNormOfH1]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [L2ToHinvCLM_apply, galerkin_uprime_pairing G (P t) (hP_bdd t) dCoeffs t (f t) ht v]
    have hb1 : |inner ℝ (f t) (WkpU.toLp (galerkinProj G m v).val)| ≤ ‖f t‖ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (galerkinProj_L2_le G m v) (norm_nonneg _))
    have hb2 : |parabilinform (P t) (uapprox G dCoeffs t) (galerkinProj G m v)|
        ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖uapprox G dCoeffs t‖ * ‖v‖ :=
      (parabilinform_bound (P := P t) M (hP_bdd t) (uapprox G dCoeffs t)
        (galerkinProj G m v)).trans
        (mul_le_mul_of_nonneg_left (galerkinProj_H1_le G m v)
          (by positivity))
    calc ‖inner ℝ (f t) (WkpU.toLp (galerkinProj G m v).val)
            - parabilinform (P t) (uapprox G dCoeffs t) (galerkinProj G m v)‖
        ≤ ‖inner ℝ (f t) (WkpU.toLp (galerkinProj G m v).val)‖
            + ‖parabilinform (P t) (uapprox G dCoeffs t) (galerkinProj G m v)‖ := norm_sub_le _ _
      _ ≤ ‖f t‖ * ‖v‖ + M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖uapprox G dCoeffs t‖ * ‖v‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact add_le_add hb1 hb2
      _ = (‖f t‖ + M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖uapprox G dCoeffs t‖) * ‖v‖ := by ring
  -- `deriv dₖ` is no longer continuous, merely square integrable; that is still enough for the
  -- integrability of `hinvNormOfH1(u'ₘ·)²`
  have heq : (fun t => hinvNormOfH1 (u'approx G dCoeffs t))
      = fun t => ‖∑ k : Fin m,
          deriv (dCoeffs k) t
            • L2ToHinvCLM (d := d) (U := U) (hU := hU) (WkpU.toLp (G.w (k : ℕ)).val)‖ := by
    funext t
    rw [hinvNormOfH1]
    refine congrArg norm ?_
    unfold u'approx
    rw [galerkin_combo_toLp G (fun k => deriv (dCoeffs k) t), map_sum]
    exact Finset.sum_congr rfl (fun k _ => map_smul _ _ _)
  have hmemHinv : MemLp (fun t => hinvNormOfH1 (u'approx G dCoeffs t)) 2
      (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)) := by
    rw [heq]
    exact (memLp_finsetSum _ (fun k _ =>
      (hreg.derivMemLp k).smul_const
        (L2ToHinvCLM (d := d) (U := U) (hU := hU) (WkpU.toLp (G.w (k : ℕ)).val)))).norm
  have hHinvint : IntegrableOn (fun t => hinvNormOfH1 (u'approx G dCoeffs t) ^ 2)
      (Set.Icc (0:ℝ) T) := by
    exact hmemHinv.integrable_sq
  have hφint : IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Icc (0:ℝ) T) := by
    have hnorm : MemLp (fun t => ‖f t‖) 2 (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)) :=
      (Lp.memLp f).norm
    exact hnorm.integrable_sq
  have hHint : IntegrableOn (fun t => ‖uapprox G dCoeffs t‖ ^ 2) (Set.Icc (0:ℝ) T) :=
    ((continuous_finsetSum _
      (fun k _ => (hreg.cont k).smul continuous_const)).norm.pow 2).integrableOn_Icc
  -- square bound
  have hsq : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)),
      hinvNormOfH1 (u'approx G dCoeffs t) ^ 2
        ≤ 2 * ‖f t‖ ^ 2
          + 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2 * ‖uapprox G dCoeffs t‖ ^ 2 := by
    filter_upwards [hpoint] with t hpt
    have h0 := hinvNormOfH1_nonneg (u'approx G dCoeffs t)
    nlinarith [hpt, h0, sq_nonneg (‖f t‖ - M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖uapprox G dCoeffs t‖)]
  have hRHSint : IntegrableOn (fun t => 2 * ‖f t‖ ^ 2
      + 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2 * ‖uapprox G dCoeffs t‖ ^ 2)
      (Set.Icc (0:ℝ) T) := (hφint.const_mul 2).add (hHint.const_mul _)
  calc (∫ t in Set.Icc (0:ℝ) T, hinvNormOfH1 (u'approx G dCoeffs t) ^ 2)
      ≤ ∫ t in Set.Icc (0:ℝ) T, (2 * ‖f t‖ ^ 2
          + 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2 * ‖uapprox G dCoeffs t‖ ^ 2) :=
        MeasureTheory.integral_mono_ae hHinvint hRHSint hsq
    _ = 2 * (∫ t in Set.Icc (0:ℝ) T, ‖f t‖ ^ 2)
          + 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2
            * (∫ t in Set.Icc (0:ℝ) T, ‖uapprox G dCoeffs t‖ ^ 2) := by
        rw [MeasureTheory.integral_add (hφint.const_mul 2) (hHint.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ (2 + 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2 * C₂) * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
        rw [(L2TL2_norm_sq f).symm]
        have hD2 := hC₂ f g dCoeffs hreg hODE
        have hfg : (0:ℝ) ≤ ‖f‖ ^ 2 := sq_nonneg _
        have hCnn : 0 ≤ 2 * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) ^ 2 := by positivity
        nlinarith [hD2, hfg, sq_nonneg ‖g‖, hCnn]



--Theorem 2: combined energy estimate (pointwise L² + L²(0,T;H¹₀) + L²(0,T;H⁻¹) on u'_m)
theorem galerkin_energy_estimate
    {θ M : ℝ} (hθ : 0 < θ) (hMpos : 0 < M)
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    (hP_para : ∀ t, (P t).IsUniformlyParabolic U θ)
    (hP_bdd : ∀ t, (P t).IsBounded M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) {m : ℕ}
        (dCoeffs : Fin m → ℝ → ℝ), GalerkinRegular T dCoeffs →
        GalerkinODE G P T f g dCoeffs →
        (∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) T)),
            ‖WkpU.toLp (uapprox G dCoeffs t).val‖^2
              ≤ C * (‖f‖^2 + ‖g‖^2))
        ∧
        ((∫ t in Set.Icc (0:ℝ) T, ‖uapprox G dCoeffs t‖^2)
            ≤ C * (‖f‖^2 + ‖g‖^2))
        ∧
        ((∫ t in Set.Icc (0:ℝ) T,
            (hinvNormOfH1 (u'approx G dCoeffs t))^2)
            ≤ C * (‖f‖^2 + ‖g‖^2)) := by
  obtain ⟨C₁, hC₁nn, hC₁⟩ := galerkin_bound_L2_pointwise hθ hMpos G P T hT hP_para hP_bdd
  obtain ⟨C₂, hC₂nn, hC₂⟩ := galerkin_bound_H1_integral hθ hMpos G P T hT hP_para hP_bdd
  obtain ⟨C₃, hC₃nn, hC₃⟩ := galerkin_bound_Hinv_integral hθ hMpos G P T hT hP_para hP_bdd
  refine ⟨max C₁ (max C₂ C₃), le_trans hC₁nn (le_max_left _ _), ?_⟩
  intro f g m dCoeffs hreg hODE
  have hfgnn : (0:ℝ) ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hC₁ f g dCoeffs hreg hODE] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfgnn)
  · exact (hC₂ f g dCoeffs hreg hODE).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hfgnn)
  · exact (hC₃ f g dCoeffs hreg hODE).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hfgnn)
