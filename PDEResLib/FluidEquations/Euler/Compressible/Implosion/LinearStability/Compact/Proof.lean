import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact.Multiplier
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.Theorem42

/-!
# Proposition 4.6: the localized Ehrling inequality and the proof

Part of `LinearStability/Compact.lean`. The analytic inputs of the Ehrling inequality
(`exists_l2_partner`,
`restrictBall_perp_le`), the localized Ehrling inequality
`exists_mul_integral_closedBall_norm_sq_le`, and the
finite-rank construction of `K_{k,η}` (`finRankOp`, Proposition 4.6).
-/

open Real Set MeasureTheory
open PDEResLib (bracket bracket_pos contDiff_bracket_rpow continuous_bracket_rpow
  exists_le_bracket_rpow)
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

section EhrlingInputs

/-- **Integration by parts** (the `g_i` of `exists_mul_integral_closedBall_norm_sq_le`): for a real
radial test field `h`, `g = ⟨X⟩^{−η}Δᵏ(φ₁^{4k}⟨X⟩^ηΔᵏh) + ϖh` is a real radial test field with
`⟨h, W⟩_{X^{2k}_η} = ⟨g, W⟩_{X^0_η}` (`k` integrations by parts of `Δ`; `φ₁ = φ_b(|X|)` and
`⟨X⟩^η` are smooth and radial, and `Δ` preserves radial fields). Isolated helper. -/
theorem exists_l2_partner {χ : R3 → ℝ} (w : Phi1Weight P χ) (η ϖ : ℝ) (k : ℕ)
    (h : radialTest) (hh : IsRealField (h : R3 → St5)) :
    ∃ g : radialTest, IsRealField (g : R3 → St5) ∧ ∀ W : radialTest,
      xInner w.field η ϖ (2 * k) (h : R3 → St5) W = l2Inner η (g : R3 → St5) W := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨h, hh, fun W => rfl⟩
  have hk1 : 1 ≤ k := hk
  obtain ⟨hs, hc, hr⟩ := h.2
  set a : R3 → ℝ := fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η
  have ha : ContDiff ℝ ∞ a := (w.contDiff_field'.pow _).mul (contDiff_bracket_rpow η)
  have hac : ContDiff ℝ ∞ fun X => ((a X : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp ha
  set F : R3 → St5 := fun X => ((a X : ℝ) : ℂ) • lapIter k (h : R3 → St5) X
  have hF : ContDiff ℝ ∞ F := hac.smul (contDiff_lapIter k hs)
  have hFc : HasCompactSupport F :=
    (hasCompactSupport_lapIter k hc).mono fun X hX h0 => hX (by simp only [F, h0, smul_zero])
  have hFr : IsRadialField F :=
    isRadialField_smul (fun ξ => ((phi1Rad w.φb w.c2 w.c3 ξ ^ (2 * (2 * k)) *
      Real.sqrt (1 + ξ ^ 2) ^ η : ℝ) : ℂ)) (fun X => rfl) (isRadialField_lapIter k hs hr)
  have hFR : IsRealField F := isRealField_smul (isRealField_lapIter k hs hh)
  set b : R3 → ℝ := fun X => bracket X ^ (-η)
  have hb : ContDiff ℝ ∞ fun X => ((b X : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_bracket_rpow (-η))
  set G : R3 → St5 := fun X => ((b X : ℝ) : ℂ) • lapIter k F X
  have hG : G ∈ radialTest :=
    ⟨hb.smul (contDiff_lapIter k hF),
      (hasCompactSupport_lapIter k hFc).mono fun X hX h0 => hX (by simp only [G, h0, smul_zero]),
      isRadialField_smul (fun ξ => ((Real.sqrt (1 + ξ ^ 2) ^ (-η) : ℝ) : ℂ)) (fun X => rfl)
        (isRadialField_lapIter k hF hFr)⟩
  set g : radialTest := ⟨G, hG⟩ + (ϖ : ℂ) • h
  refine ⟨g, isRealField_add_smul (isRealField_smul (isRealField_lapIter k hF hFR)) hh ϖ,
    fun W => ?_⟩
  obtain ⟨hWs, hWc, -⟩ := W.2
  rw [xInner_two_mul _ _ _ hk1]
  have htop : topInner w.field η (2 * k) (h : R3 → St5) W =
      ∫ X, wInner (lapIter k F X) ((W : R3 → St5) X) := by
    unfold topInner
    rw [if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos,
      ← integral_wInner_lapIter_symm k hF hFc hWs hWc]
    congr 1
    funext X
    simp only [F, wInner_smul_left, Complex.conj_ofReal, a]
  rw [htop]
  have hgX : ∀ X, (g : R3 → St5) X = G X + (ϖ : ℂ) • (h : R3 → St5) X := fun X => rfl
  unfold l2Inner
  have e : ∀ X, ((bracket X ^ η : ℝ) : ℂ) * wInner ((g : R3 → St5) X) ((W : R3 → St5) X) =
      wInner (lapIter k F X) ((W : R3 → St5) X) +
        (ϖ : ℂ) * (((bracket X ^ η : ℝ) : ℂ) * wInner ((h : R3 → St5) X) ((W : R3 → St5) X)) := by
    intro X
    rw [hgX, wInner_add_left, wInner_smul_left, wInner_smul_left, Complex.conj_ofReal,
      Complex.conj_ofReal]
    have hj := bracket_pos X
    have h1 : ((bracket X ^ η : ℝ) : ℂ) * ((b X : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, show b X = bracket X ^ (-η) from rfl, ← Real.rpow_add hj,
        add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
    linear_combination (wInner (lapIter k F X) ((W : R3 → St5) X)) * h1
  simp_rw [e]
  have i1 : Integrable fun X => wInner (lapIter k F X) ((W : R3 → St5) X) := by
    have := integrable_wInner (c := fun _ => (1 : ℝ)) continuous_const
      (contDiff_lapIter k hF).continuous hWs.continuous hWc
    simpa using this
  have i2 : Integrable fun X => ((bracket X ^ η : ℝ) : ℂ) *
      wInner ((h : R3 → St5) X) ((W : R3 → St5) X) :=
    integrable_wInner (continuous_bracket_rpow η) hs.continuous hWs.continuous hWc
  rw [integral_add i1 (i2.const_mul _), integral_const_mul]

/-- **Rellich** (step (ii) of `exists_mul_integral_closedBall_norm_sq_le`): on the closure `Y` of
the test fields
supported in `B̄(0, 4R)`, the restriction `X^{2k}_{ℂ,η} → L²(B̄_R)` is compact (on such fields the
`X^{2k}_η` norm controls the `H^{2k}(ℝ³)` norm, `k ≥ 1`;
`totallyBounded_setOf_contDiff_integral_sq_le`). Isolated
helper. -/
theorem isCompactOperator_restrictBall {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {ϖ : ℝ} (hϖ : 0 < ϖ) {R : ℝ} (hR : 0 < R) :
    IsCompactOperator ((restrictBall (w.par η ϖ hϖ) (2 * k) R).comp
      (testsInX (w.par η ϖ hϖ) (2 * k) (4 * R)).topologicalClosure.subtypeL) := by
  have _ := hR
  set p := w.par η ϖ hϖ
  set D := testsInX p (2 * k) (4 * R)
  obtain ⟨C, hC0, hC⟩ := exists_h1_le P w η hk hϖ (4 * R)
  set S0 : Set (Lp St5 2 (volume : Measure R3)) := {f | ∃ g : R3 → St5, ContDiff ℝ 1 g ∧
      tsupport g ⊆ Metric.closedBall 0 (4 * R) ∧ ∫ x, ‖g x‖ ^ 2 ≤ 4 * C ∧
      ∫ x, ‖fderiv ℝ g x‖ ^ 2 ≤ 4 * C ∧ (f : R3 → St5) =ᵐ[volume] g}
  have hS0 : TotallyBounded S0 :=
    PDEResLib.totallyBounded_setOf_contDiff_integral_sq_le (isCompact_closedBall (0 : R3) (4 * R))
      (4 * C)
  set ρ := LpToLpRestrictCLM R3 St5 ℂ (volume : Measure R3) 2 (Metric.closedBall 0 R)
  set K := closure (ρ '' S0)
  have hK : IsCompact K :=
    (hS0.image ρ.uniformContinuous).closure.isCompact_of_isClosed isClosed_closure
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ one_pos, K, hK, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyD : (y : XC p (2 * k)) ∈ closure (D : Set (XC p (2 * k))) := by
    rw [← Submodule.topologicalClosure_coe]; exact y.2
  obtain ⟨x, hxD, hx⟩ := mem_closure_iff_seq_limit.1 hyD
  have hy1 : ‖(y : XC p (2 * k))‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy; exact hy
  have hev : ∀ᶠ n in Filter.atTop, ‖x n‖ < 2 :=
    (continuous_norm.tendsto _ |>.comp hx).eventually (gt_mem_nhds (by linarith))
  refine mem_closure_of_tendsto ((restrictBall p (2 * k) R).continuous.tendsto _ |>.comp hx)
    (hev.mono fun n hn => ?_)
  obtain ⟨W, hW, e⟩ := Submodule.mem_map.1 (hxD n)
  have hWs : tsupport (W : R3 → St5) ⊆ Metric.closedBall 0 (4 * R) := hW
  have hWt : IsTestField (W : R3 → St5) := ⟨W.2.1, W.2.2.1⟩
  have hmem : MemLp (W : R3 → St5) 2 (volume : Measure R3) :=
    W.2.1.continuous.memLp_of_hasCompactSupport W.2.2.1
  have hxn : xNormSq w.field η ϖ (2 * k) W ≤ 4 := by
    have h2 : ‖x n‖ ^ 2 = xNormSq w.field η ϖ (2 * k) W := by
      rw [← e]; exact norm_ofRad_sq W
    nlinarith [norm_nonneg (x n)]
  obtain ⟨h1, h2⟩ := hC _ hWt hWs
  refine ⟨hmem.toLp _, ⟨_, contDiff_infty.1 W.2.1 1, hWs, ?_, ?_, hmem.coeFn_toLp⟩, ?_⟩
  · nlinarith
  · nlinarith
  · simp only [Function.comp_apply, ← e]
    change ρ (hmem.toLp _) = restrictBall p (2 * k) R (ofRad W)
    rw [restrictBall_ofRad]
    refine Lp.ext ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ (Metric.closedBall (0 : R3) R) (hmem.toLp _),
      ae_restrict_of_ae hmem.coeFn_toLp, (memLp_ball W R).coeFn_toLp] with X h1 h2 h3
    rw [h1, h2, h3]

/-- **Localization** (step (i) of `exists_mul_integral_closedBall_norm_sq_le`): on the orthogonal
complement `Yᗮ`
of the fields supported in `B̄(0, 4R)`, `ϖ∫_{B_R}|z|² ≤ δ‖z‖²_{X^{2k}_η}` once `ϖ` is large. (For
a radial cutoff `ψ` with `ψ = 1` on `B_R`, `supp ψ ⊂ B_{2R}`: `ψz ∈ Y`, so `0 = Re⟨ψz, z⟩_{X^{2k}}
≥ ϖ∫ψ|z|²⟨X⟩^η − ε‖Δᵏzφ₁^{2k}‖² − C_ε‖z‖²_{X^0}` by Leibniz and Lemmas B.2, B.3, with `C_ε`
independent of `ϖ`, and `‖z‖²_{X^0} ≤ ϖ⁻¹‖z‖²_{X^{2k}}`.) Isolated helper. -/
theorem restrictBall_perp_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ϖ0 : ℝ, 0 < ϖ0 ∧ ∀ (ϖ : ℝ) (hϖ : 0 < ϖ), ϖ0 ≤ ϖ →
      ∀ z ∈ (testsInX (w.par η ϖ hϖ) (2 * k) (4 * R)).topologicalClosureᗮ,
        ϖ * ‖restrictBall (w.par η ϖ hϖ) (2 * k) R z‖ ^ 2 ≤ δ * ‖z‖ ^ 2 := by
  set ψ : R3 → ℝ := fun X => cutR R ‖X‖
  have hψ : ContDiff ℝ ∞ ψ := contDiff_cutR R
  have hψs := tsupport_cutR_subset hR
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) (2 * R)) fun X hX =>
      image_eq_zero_of_notMem_tsupport fun h => hX (hψs h)
  have hψ0 : ∀ X, 0 ≤ ψ X := fun X => Real.smoothTransition.nonneg _
  obtain ⟨c, hc, hcb⟩ := exists_le_bracket_rpow (E := R3) η R
  set ε := c * δ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨Cε, hCε0, hG⟩ := exists_re_topInner_mul_ge P w η k hψ hψc hψ0 hε
  refine ⟨2 * Cε / (c * δ) + 1, by positivity, fun ϖ hϖ hϖ0 z hz => ?_⟩
  obtain ⟨M, hM⟩ := exists_mulX P w η hk hϖ hψ hψc (σ := cutR R) (fun X => rfl)
  set Y := (testsInX (w.par η ϖ hϖ) (2 * k) (4 * R)).topologicalClosure
  -- `M` maps into `Y`
  have hMY : ∀ x, M x ∈ Y := by
    intro x
    refine (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)).induction_on (p := fun x => M x ∈ Y) x
      ((Submodule.isClosed_topologicalClosure _).preimage M.continuous) fun W => ?_
    rw [hM]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_map.2 ⟨mulRad hψ (fun X => rfl) W,
      ?_, rfl⟩)
    change tsupport (fun X => ψ X • (W : R3 → St5) X) ⊆ Metric.closedBall 0 (4 * R)
    exact (tsupport_smul_subset_left _ _).trans (hψs.trans
      (Metric.closedBall_subset_closedBall (by linarith)))
  -- the inequality on the dense set, then everywhere
  set κ := c⁻¹ * (ε + Cε / ϖ)
  have key : ∀ x : XC (w.par η ϖ hϖ) (2 * k), ϖ * ‖restrictBall (w.par η ϖ hϖ) (2 * k) R x‖ ^ 2 ≤
      c⁻¹ * RCLike.re ⟪M x, x⟫_ℂ + κ * ‖x‖ ^ 2 := by
    intro x
    refine (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)).induction_on (p := fun x => ϖ *
      ‖restrictBall (w.par η ϖ hϖ) (2 * k) R x‖ ^ 2 ≤ c⁻¹ * RCLike.re ⟪M x, x⟫_ℂ + κ * ‖x‖ ^ 2) x
      (isClosed_le (continuous_const.mul
        ((restrictBall (w.par η ϖ hϖ) (2 * k) R).continuous.norm.pow 2))
        ((continuous_const.mul (RCLike.continuous_re.comp
          (M.continuous.inner continuous_id))).add (continuous_const.mul
            (continuous_norm.pow 2)))) fun W => ?_
    have hWt : IsTestField (W : R3 → St5) := ⟨W.2.1, W.2.2.1⟩
    rw [hM, norm_restrictBall_ofRad_sq, inner_ofRad, norm_ofRad_sq]
    change ϖ * _ ≤ c⁻¹ * RCLike.re (xInner w.field η ϖ (2 * k)
      (fun X => ψ X • (W : R3 → St5) X) W) + κ * xNormSq w.field η ϖ (2 * k) W
    rw [re_xInner_two_mul _ _ _ hk, xNormSq, re_xInner_two_mul _ _ _ hk,
      re_l2Inner_smul η ψ _ _ hψ.continuous W.2.1.continuous W.2.1.continuous W.2.2.1]
    have hg := hG W hWt
    set T := RCLike.re (topInner w.field η (2 * k) (W : R3 → St5) W)
    set L := RCLike.re (l2Inner η (W : R3 → St5) W)
    have hT0 : 0 ≤ T := re_topInner_self_nonneg _ _ _ _
    have hL0 : 0 ≤ L := by simp only [L, re_l2Inner_self]; exact l2_density_nonneg η W
    -- `∫_{B_R} |W|² ≤ c⁻¹ ∫ ψ ⟨X⟩^η |W|²_w`
    have hc0 := W.2.1.continuous
    have hI : Integrable fun X => ψ X * (bracket X ^ η * RCLike.re (wInner ((W : R3 → St5) X)
        ((W : R3 → St5) X))) :=
      integrable_of_test (hψ.continuous.mul ((continuous_bracket_rpow _).mul
        (RCLike.continuous_re.comp (continuous_wInner hc0 hc0)))) W.2.2.1
        fun X h0 => by simp [h0, wInner]
    have hball : ∫ X in Metric.closedBall 0 R, ‖(W : R3 → St5) X‖ ^ 2 ≤
        c⁻¹ * ∫ X, ψ X * (bracket X ^ η * RCLike.re (wInner ((W : R3 → St5) X)
          ((W : R3 → St5) X))) := by
      rw [← integral_const_mul]
      have hnn : ∀ X, 0 ≤ c⁻¹ * (ψ X * (bracket X ^ η * RCLike.re (wInner ((W : R3 → St5) X)
          ((W : R3 → St5) X)))) := fun X => by
        rw [wInner_self]
        simp only [Complex.ofReal_re, RCLike.re_to_complex]
        exact mul_nonneg (inv_pos.2 hc).le (mul_nonneg (hψ0 X) (mul_nonneg
          (Real.rpow_pos_of_pos (bracket_pos X) _).le (wNormSq_nonneg _)))
      refine (setIntegral_mono_on (integrable_of_test (hc0.norm.pow 2) W.2.2.1
        fun X h0 => by simp [h0]).integrableOn (hI.const_mul _).integrableOn
        Metric.isClosed_closedBall.measurableSet fun X hX => ?_).trans
        (setIntegral_le_integral (hI.const_mul _) (Filter.Eventually.of_forall hnn))
      rw [wInner_self]
      simp only [Complex.ofReal_re, RCLike.re_to_complex]
      have h1 : ψ X = 1 := cutR_eq_one hR (norm_nonneg _) (by
        rwa [Metric.mem_closedBall, dist_zero_right] at hX)
      rw [h1, one_mul, le_inv_mul_iff₀ hc]
      exact mul_le_mul (hcb X (mem_closedBall_zero_iff.1 hX)) (norm_sq_le_wNormSq _) (sq_nonneg _)
        (Real.rpow_pos_of_pos (bracket_pos X) _).le
    set Iψ := ∫ X, ψ X * (bracket X ^ η * RCLike.re (wInner ((W : R3 → St5) X)
      ((W : R3 → St5) X)))
    have e1 : κ * (T + ϖ * L) = c⁻¹ * (ε * (T + ϖ * L) + Cε * L + Cε / ϖ * T) := by
      simp only [κ]; field_simp; ring
    have h2 : 0 ≤ c⁻¹ * (ε * (ϖ * L) + Cε / ϖ * T) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hball hϖ.le
    have h4 : ϖ * (c⁻¹ * Iψ) = c⁻¹ * (ϖ * Iψ) := by ring
    rw [e1]
    have h5 : c⁻¹ * (ϖ * Iψ) ≤ c⁻¹ * (RCLike.re (topInner w.field η (2 * k)
        (fun X => ψ X • (W : R3 → St5) X) W) + ϖ * Iψ + (ε * T + Cε * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hc).le
    nlinarith
  have h0 : ⟪M z, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (hMY z) hz
  have hk' := key z
  rw [h0, map_zero, mul_zero, zero_add] at hk'
  refine hk'.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hCϖ : Cε / ϖ ≤ c * δ / 2 := by
    rw [div_le_iff₀ hϖ]
    have : 2 * Cε / (c * δ) ≤ ϖ := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  simp only [κ, ε]
  rw [inv_mul_le_iff₀ hc]
  linarith

end EhrlingInputs

/-! ### The localized Ehrling inequality (the analytic input) -/

/-- **Localized Ehrling inequality** (the analytic content of Proposition 4.6; Rellich's theorem
plus a localization). For `k ≥ 1`, `R > 0`, `C_q ≥ 0`, `δ > 0`, for all large `ϖ` there are real
radial test fields `h₁, …, h_N` supported in `B̄(0, 4R)`, real radial test fields `g_i` with
`⟨h_i, W⟩_{X^{2k}_η} = ⟨g_i, W⟩_{X^0_η}` (integration by parts:
`g_i = ⟨X⟩^{−η}Δᵏ(φ₁^{4k}⟨X⟩^ηΔᵏh_i) + ϖh_i`), and `M ≥ 0` with

  `ϖ C_q ∫_{|X| ≤ R} |W|² ≤ δ‖W‖²_{X^{2k}_η} + M Σᵢ |⟨h_i, W⟩_{X^{2k}_η}|²`.

Proof sketch. Let `Y ⊂ X^{2k}_{ℂ,η}` be the closure of the test fields supported in `B̄(0, 4R)` and
`q(f) = ϖC_q∫_{B_R}|f|²`. (i) On `Y^⊥`, `q ≤ (δ/4)‖·‖²` once `ϖ` is large: for `z ∈ Y^⊥` and a
radial cutoff `ψ` (`ψ = 1` on `B_R`, `supp ψ ⊂ B_{2R}`), `0 = Re⟨ψz, z⟩_{X^{2k}} ≥
ϖ∫ψ|z|²⟨X⟩^η − ε‖Δᵏz φ₁^{2k}‖² − C_ε‖z‖²_{X^0}` (Leibniz and Lemmas B.2, B.3), with `C_ε`
independent of `ϖ`. (ii) On `Y`, `q` is a compact form (Rellich), so `q(y) ≤ (δ/8)‖y‖² +
Σ_{i ≤ N} μ_i|⟨e_i, y⟩|²` with `e_i ∈ Y`; approximate `e_i` by real and imaginary parts of test
fields in `B̄(0, 4R)`. Then `q(f) ≤ 2q(Πf) + 2q(f − Πf)` gives the claim. -/
theorem exists_mul_integral_closedBall_norm_sq_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {R Cq δ : ℝ} (hR : 0 < R) (hCq : 0 ≤ Cq) (hδ : 0 < δ) :
    ∃ ϖ0 : ℝ, 0 < ϖ0 ∧ ∀ ϖ : ℝ, ϖ0 ≤ ϖ → ∃ (N : ℕ) (g h : Fin N → radialTest) (M : ℝ),
      0 ≤ M ∧
      (∀ i, IsRealField (g i : R3 → St5) ∧ IsRealField (h i : R3 → St5) ∧
        tsupport (h i : R3 → St5) ⊆ Metric.closedBall 0 (4 * R)) ∧
      (∀ i (W : radialTest),
        xInner w.field η ϖ (2 * k) (h i : R3 → St5) W = l2Inner η (g i : R3 → St5) W) ∧
      ∀ W : radialTest, ϖ * Cq * ∫ X in Metric.closedBall 0 R, ‖(W : R3 → St5) X‖ ^ 2 ≤
        δ * xNormSq w.field η ϖ (2 * k) W +
          M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 := by
  set δ' := δ / (4 * (Cq + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ϖ0, hϖ0, hperp⟩ := restrictBall_perp_le P w η hk hR hδ'
  refine ⟨ϖ0, hϖ0, fun ϖ hϖ0le => ?_⟩
  have hϖ : 0 < ϖ := lt_of_lt_of_le hϖ0 hϖ0le
  set p := w.par η ϖ hϖ
  set D := testsInX p (2 * k) (4 * R)
  set S : XC p (2 * k) →L[ℂ] L2Ball R :=
    ((Real.sqrt (ϖ * Cq) : ℝ) : ℂ) • restrictBall p (2 * k) R
  have hSn : ∀ x, ‖S x‖ ^ 2 = ϖ * Cq * ‖restrictBall p (2 * k) R x‖ ^ 2 := by
    intro x
    change ‖(((Real.sqrt (ϖ * Cq) : ℝ) : ℂ)) • restrictBall p (2 * k) R x‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (mul_nonneg hϖ.le hCq)]
  have hK : IsCompactOperator (S.comp D.topologicalClosure.subtypeL) := by
    rw [ContinuousLinearMap.smul_comp]
    exact (isCompactOperator_restrictBall P w η hk hϖ hR).smul (((Real.sqrt (ϖ * Cq) : ℝ) : ℂ))
  have hperpS : ∀ z ∈ D.topologicalClosureᗮ, ‖S z‖ ^ 2 ≤ (Cq * δ') * ‖z‖ ^ 2 := by
    intro z hz
    rw [hSn]
    have := hperp ϖ hϖ hϖ0le z hz
    calc ϖ * Cq * ‖restrictBall p (2 * k) R z‖ ^ 2
        = Cq * (ϖ * ‖restrictBall p (2 * k) R z‖ ^ 2) := by ring
      _ ≤ Cq * (δ' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left this hCq
      _ = Cq * δ' * ‖z‖ ^ 2 := by ring
  obtain ⟨m, d, M, hM, hdD, hineq⟩ :=
    exists_norm_sq_le_mul_norm_sq_add_mul_sum_inner S D hK (by positivity) hperpS (b := δ / 2)
        (by positivity)
  -- `d i = ofRad (u i)` with `u i` supported in `B̄(0, 4R)`
  have hdu : ∀ i, ∃ u : radialTest, u ∈ testsIn (4 * R) ∧ ofRad u = d i := fun i => by
    obtain ⟨u, hu, e⟩ := Submodule.mem_map.1 (hdD i)
    exact ⟨u, hu, e⟩
  choose u hu hud using hdu
  -- real and imaginary parts
  let re : Fin m → radialTest := fun i => (1 / 2 : ℂ) • (u i + cjRad (u i))
  let im : Fin m → radialTest := fun i => (-Complex.I / 2) • (u i - cjRad (u i))
  let h : Fin (m + m) → radialTest := Fin.append re im
  have hsupp : ∀ (c : ℂ) (s : ℂ) (i : Fin m),
      tsupport ((c • (u i + s • cjRad (u i)) : radialTest) : R3 → St5) ⊆
        Metric.closedBall 0 (4 * R) := by
    intro c s i
    have hui := hu i
    simp only [testsIn, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, tsupport_subset_closedBall_iff] at hui
    rw [tsupport_subset_closedBall_iff]
    refine Set.Subset.trans (fun X hX => ?_) hui
    by_contra h0
    apply hX
    have h0' : (u i : R3 → St5) X = 0 := by simpa using h0
    change c • ((u i : R3 → St5) X + s • cjL ((u i : R3 → St5) X)) = 0
    rw [h0', map_zero, smul_zero, add_zero, smul_zero]
  have hre_eq : ∀ i, re i = (1 / 2 : ℂ) • (u i + (1 : ℂ) • cjRad (u i)) := fun i => by
    show (1 / 2 : ℂ) • (u i + cjRad (u i)) = _
    rw [one_smul]
  have him_eq : ∀ i, im i = (-Complex.I / 2) • (u i + (-1 : ℂ) • cjRad (u i)) := fun i => by
    show (-Complex.I / 2) • (u i - cjRad (u i)) = _
    module
  have hreal_re : ∀ i, IsRealField (re i : R3 → St5) := fun i X c => by
    change (((1 / 2 : ℂ) • ((u i : R3 → St5) X + cjL ((u i : R3 → St5) X))) c).im = 0
    simp
  have hreal_im : ∀ i, IsRealField (im i : R3 → St5) := fun i X c => by
    change (((-Complex.I / 2) • ((u i : R3 → St5) X - cjL ((u i : R3 → St5) X))) c).im = 0
    simp [Complex.mul_im]
  have hh : ∀ j, IsRealField (h j : R3 → St5) ∧
      tsupport (h j : R3 → St5) ⊆ Metric.closedBall 0 (4 * R) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [h, Fin.append_left]
      exact ⟨hreal_re i, by rw [hre_eq]; exact hsupp _ _ i⟩
    · simp only [h, Fin.append_right]
      exact ⟨hreal_im i, by rw [him_eq]; exact hsupp _ _ i⟩
  choose g hg using fun j => exists_l2_partner P w η ϖ k (h j) (hh j).1
  refine ⟨m + m, g, h, 2 * M, by positivity, fun j => ⟨(hg j).1, (hh j).1, (hh j).2⟩,
    fun j W => (hg j).2 W, fun W => ?_⟩
  -- the main inequality
  have h1 := hineq (ofRad W)
  rw [hSn, norm_restrictBall_ofRad_sq, norm_ofRad_sq] at h1
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
  have hsplit : ∀ i, ‖⟪d i, (ofRad W : XC p (2 * k))⟫_ℂ‖ ^ 2 ≤
      2 * ‖xInner w.field η ϖ (2 * k) (re i : R3 → St5) W‖ ^ 2 +
        2 * ‖xInner w.field η ϖ (2 * k) (im i : R3 → St5) W‖ ^ 2 := by
    intro i
    have hu_eq : u i = re i + Complex.I • im i := by
      simp only [re, im, smul_smul, hI]
      module
    rw [← hud i, inner_ofRad, show ((u i : radialTest) : R3 → St5) =
      ((re i + Complex.I • im i : radialTest) : R3 → St5) from congrArg _ hu_eq,
      xInner_add_left p (2 * k) (re i) (Complex.I • im i) W,
      xInner_smul_left p (2 * k) (im i) W Complex.I]
    change ‖xInner w.field η ϖ (2 * k) (re i : R3 → St5) W +
      conj Complex.I * xInner w.field η ϖ (2 * k) (im i : R3 → St5) W‖ ^ 2 ≤ _
    have hn : ‖conj Complex.I * xInner w.field η ϖ (2 * k) (im i : R3 → St5) W‖ =
        ‖xInner w.field η ϖ (2 * k) (im i : R3 → St5) W‖ := by
      rw [norm_mul, Complex.conj_I, norm_neg, Complex.norm_I, one_mul]
    have ht := norm_add_le (xInner w.field η ϖ (2 * k) (re i : R3 → St5) W)
      (conj Complex.I * xInner w.field η ϖ (2 * k) (im i : R3 → St5) W)
    rw [hn] at ht
    nlinarith [norm_nonneg (xInner w.field η ϖ (2 * k) (re i : R3 → St5) W),
      norm_nonneg (xInner w.field η ϖ (2 * k) (im i : R3 → St5) W),
      norm_nonneg (xInner w.field η ϖ (2 * k) (re i : R3 → St5) W +
        conj Complex.I * xInner w.field η ϖ (2 * k) (im i : R3 → St5) W),
      sq_nonneg (‖xInner w.field η ϖ (2 * k) (re i : R3 → St5) W‖ -
        ‖xInner w.field η ϖ (2 * k) (im i : R3 → St5) W‖)]
  have hsum : ∑ j, ‖xInner w.field η ϖ (2 * k) (h j : R3 → St5) W‖ ^ 2 =
      ∑ i, ‖xInner w.field η ϖ (2 * k) (re i : R3 → St5) W‖ ^ 2 +
        ∑ i, ‖xInner w.field η ϖ (2 * k) (im i : R3 → St5) W‖ ^ 2 := by
    rw [Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right]
  have hds : ∑ i, ‖⟪d i, (ofRad W : XC p (2 * k))⟫_ℂ‖ ^ 2 ≤
      2 * ∑ j, ‖xInner w.field η ϖ (2 * k) (h j : R3 → St5) W‖ ^ 2 := by
    rw [hsum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hsplit i
  have hX := (xInner_self_eq p (2 * k) W).2
  have hcoef : 2 * (Cq * δ') + δ / 2 ≤ δ := by
    have : 2 * (Cq * δ') = δ / 2 * (Cq / (Cq + 1)) := by simp only [δ']; field_simp; ring
    rw [this]
    have : Cq / (Cq + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith
  calc ϖ * Cq * ∫ X in Metric.closedBall 0 R, ‖(W : R3 → St5) X‖ ^ 2
      ≤ (2 * (Cq * δ') + δ / 2) * xNormSq p.φ1 p.η p.ϖ (2 * k) W +
          M * ∑ i, ‖⟪d i, (ofRad W : XC p (2 * k))⟫_ℂ‖ ^ 2 := h1
    _ ≤ δ * xNormSq w.field η ϖ (2 * k) W +
          2 * M * ∑ j, ‖xInner w.field η ϖ (2 * k) (h j : R3 → St5) W‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hds hM
        have := mul_le_mul_of_nonneg_right hcoef hX
        change _ ≤ δ * xNormSq p.φ1 p.η p.ϖ (2 * k) W + _
        nlinarith

/-! ### Proof of Proposition 4.6 -/

/-- (4.5a) with the rate `5λ_η/4` (`coercivity_strong`) also for the limiting operator `L_E`. -/
theorem coercivity_strong_LE {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη Cη : ℝ, 0 < Rη ∧ 0 < Cη ∧
      ∀ k : ℕ, k0 ≤ k → ∃ ϖ1 : ℝ, 0 < ϖ1 ∧ ∀ ϖ : ℝ, ϖ1 ≤ ϖ →
        (∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
          RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) ≤
            -(5 / 4) * lamEta P η * xNormSq w.field η ϖ (2 * k) W +
              ϖ * Cη * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2) ∧
        ∀ W ∈ radialTest,
          RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) ≤
            -(5 / 4) * lamEta P η * xNormSq w.field η ϖ (2 * k) W +
              ϖ * Cη * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 := by
  obtain ⟨k0, hk0, h⟩ := coercivity_strong P hχ w hr
  refine ⟨k0, hk0, fun η hη => ?_⟩
  obtain ⟨Rη, Cη, hRη, hCη, h2⟩ := h η hη
  refine ⟨Rη, Cη, hRη, hCη, fun k hk => ?_⟩
  obtain ⟨ϖ1, hϖ1, h3⟩ := h2 k hk
  refine ⟨ϖ1, hϖ1, fun ϖ hϖ => ⟨h3 ϖ hϖ, fun W hW => ?_⟩⟩
  obtain ⟨ρ, hρ⟩ := hW.2.1.isCompact.isBounded.subset_ball (0 : R3)
  set R0 := max w.R01 1
  have hR0 : 1 ≤ R0 := le_max_right _ _
  have hcx := cx_pos P
  set s := |ρ| / P.cx
  have hs : 0 ≤ s := by positivity
  have hRs : ρ < Rs R0 P.cx s := by
    unfold Rs
    have he : P.cx * s = |ρ| := by simp only [s]; field_simp
    rw [he]
    have h1 := Real.add_one_le_exp |ρ|
    have h2 : Real.exp |ρ| ≤ R0 * Real.exp |ρ| := le_mul_of_one_le_left (Real.exp_pos _).le hR0
    linarith [le_abs_self ρ]
  have hsupp : tsupport W ⊆ Metric.ball 0 (Rs R0 P.cx s) :=
    hρ.trans (Metric.ball_subset_ball hRs.le)
  have := h3 ϖ hϖ R0 s (le_max_left _ _) hR0 hs W hW
  rwa [LEs_eq_LE P hχ (by linarith) hsupp] at this

/-- If `V` is real-valued and `W` is real-valued, then `(l2Inner η V W).im` vanishes. -/
theorem l2Inner_im_eq_zero {V W : R3 → St5} (hV : IsRealField V) (hW : IsRealField W) (η : ℝ) :
    (l2Inner η V W).im = 0 := by
  have h : conj (l2Inner η V W) = l2Inner η V W := by
    unfold l2Inner
    rw [← integral_conj]
    congr 1; funext X
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    unfold wInner
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : conj (V X c) = V X c := Complex.conj_eq_iff_im.2 (hV X c)
    have h2 : conj (W X c) = W X c := Complex.conj_eq_iff_im.2 (hW X c)
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj, h2, h1]
  exact Complex.conj_eq_iff_im.1 h

/-- On the real space `X^0_η`, pairing with a real radial test field is real. -/
theorem inner_ofRad_im_eq_zero {p : XPar} (g : radialTest) (hg : IsRealField (g : R3 → St5))
    {f : XC p 0} (hf : f ∈ XReal p 0) : (⟪(ofRad g : XC p 0), f⟫_ℂ).im = 0 := by
  let ℓ : XC p 0 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((innerSL ℂ (ofRad g : XC p 0)).restrictScalars ℝ)
  have hmem : XReal p 0 ≤ LinearMap.ker (ℓ : XC p 0 →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker ℓ)
    rintro _ ⟨W, hW, rfl⟩
    change (⟪(ofRad g : XC p 0), ofRad W⟫_ℂ).im = 0
    rw [inner_ofRad]
    exact l2Inner_im_eq_zero hg hW p.η
  exact hmem hf

/-- The finite-rank operator `f ↦ Σᵢ M⟨g_i, f⟩_{X^0} h_i`. -/
def finRankOp {p q : XPar} {n m : ℕ} {N : ℕ} (M : ℝ) (g h : Fin N → radialTest) :
    XC p n →L[ℂ] XC q m :=
  (∑ i, (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ).smulRight
      (ofRad (h i) : XC q m)).comp
    (ContinuousLinearMap.pi fun i => (M : ℂ) • innerSL ℂ (ofRad (g i) : XC p n))

/-- `finRankOp (q := q) (m := m) M g h f` expands as the sum `∑ i, ((M : ℂ) * ⟪(ofRad (g i) : XC p
n), f⟫_ℂ) • (ofRad (h i) : XC q m)`. -/
theorem finRankOp_apply {p q : XPar} {n m : ℕ} {N : ℕ} (M : ℝ) (g h : Fin N → radialTest)
    (f : XC p n) :
    finRankOp (q := q) (m := m) M g h f =
      ∑ i, ((M : ℂ) * ⟪(ofRad (g i) : XC p n), f⟫_ℂ) • (ofRad (h i) : XC q m) := by
  simp [finRankOp]

/-- `finRankOp (p := p) (q := q) (n := n) (m := m) M g h` is a compact operator. -/
theorem isCompactOperator_finRankOp {p q : XPar} {n m : ℕ} {N : ℕ} (M : ℝ)
    (g h : Fin N → radialTest) : IsCompactOperator (finRankOp (p := p) (q := q) (n := n)
      (m := m) M g h) :=
  (isCompactOperator_of_locallyCompactSpace_dom _).clm_comp _

/-- **Proposition 4.6.** -/
theorem compact_perturbation {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη : ℝ, 0 < Rη ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ (ϖ : ℝ) (hϖ : 0 < ϖ) (Cb : ℝ), 0 < Cb ∧
        -- (4.5a) in the space `X^{2k}_η` of `ϖ`
        (∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
          RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) ≤
            -lamEta P η * xNormSq w.field η ϖ (2 * k) W +
              Cb * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2) ∧
        ∃ K0 : XC (w.par η 1 one_pos) 0 →L[ℂ] XC (w.par η 1 one_pos) (2 * k + 6),
          -- (a) localization
          (∀ f, K0 f ∈ supportedIn (w.par η 1 one_pos) (2 * k + 6) (4 * Rη)) ∧
          -- (b) compactness on `X^{2k}`
          IsCompactOperator (kOnX P w hϖ k K0) ∧
          -- `K` is real
          (∀ f ∈ XReal (w.par η 1 one_pos) 0, K0 f ∈ XReal (w.par η 1 one_pos) (2 * k + 6)) ∧
          -- (d) dissipativity (4.18), for `L_{E,s}` (all `s ≥ 0`, `R₀ ≥ R₀₁`) and for `L_E`
          (∀ R0 s : ℝ, w.R01 ≤ R0 → ∀ hR0 : 1 ≤ R0, 0 ≤ s → ∀ W : radialTest,
            RCLike.re ⟪ofRad (LEsRad P hχ (zero_le_one.trans hR0) s W) - kOnX P w hϖ k K0 (ofRad W),
              (ofRad W : XC (w.par η ϖ hϖ) (2 * k))⟫_ℂ ≤
              -lamEta P η * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2) ∧
          (∀ W : radialTest,
            RCLike.re ⟪ofRad (LERad P W) - kOnX P w hϖ k K0 (ofRad W),
              (ofRad W : XC (w.par η ϖ hϖ) (2 * k))⟫_ℂ ≤
              -lamEta P η * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2) := by
  obtain ⟨k0, hk0, hco⟩ := coercivity_strong_LE P hχ w hr
  refine ⟨k0, hk0, fun η hη => ?_⟩
  obtain ⟨Rη, Cη, hRη, hCη, hco2⟩ := hco η hη
  have hlam := lamEta_pos P hη.2
  refine ⟨Rη, hRη, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ϖ1, hϖ1, hco3⟩ := hco2 k hk
  obtain ⟨ϖ0, hϖ0, hE⟩ := exists_mul_integral_closedBall_norm_sq_le P w η hk1 hRη hCη.le
    (δ := lamEta P η / 4) (by positivity)
  let ϖ := max ϖ1 ϖ0
  have hϖ : 0 < ϖ := lt_of_lt_of_le hϖ1 (le_max_left _ _)
  obtain ⟨hLs, hLE⟩ := hco3 ϖ (le_max_left _ _)
  obtain ⟨N, g, h, M, hM, hgh, hIBP, hEhr⟩ := hE ϖ (le_max_right _ _)
  let p1 := w.par η 1 one_pos
  let K0 : XC p1 0 →L[ℂ] XC p1 (2 * k + 6) := finRankOp M g h
  have hB0 : ∀ W : R3 → St5, 0 ≤ ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 :=
    fun W => integral_nonneg fun X => sq_nonneg _
  have hK : ∀ W : radialTest, RCLike.re ⟪kOnX P w hϖ k K0 (ofRad W),
      (ofRad W : XC (w.par η ϖ hϖ) (2 * k))⟫_ℂ =
      M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 := by
    intro W
    have e1 : kOnX P w hϖ k K0 (ofRad W) = ∑ i,
        ((M : ℂ) * xInner w.field η ϖ (2 * k) (h i : R3 → St5) W) •
          (ofRad (h i) : XC (w.par η ϖ hϖ) (2 * k)) := by
      simp only [K0, kOnX, Phi1Weight.incl, ContinuousLinearMap.comp_apply, incl_ofRad]
      rw [finRankOp_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, incl_ofRad, inner_ofRad]
      congr 2
      exact (hIBP i W).symm
    rw [e1, sum_inner, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_ofRad]
    change RCLike.re (conj ((M : ℂ) * xInner w.field η ϖ (2 * k) (h i : R3 → St5) W) *
      xInner w.field η ϖ (2 * k) (h i : R3 → St5) W) = _
    have e2 : ∀ z : ℂ, conj ((M : ℂ) * z) * z = ((M * ‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']; push_cast; ring
    rw [e2, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨ϖ, hϖ, ϖ * Cη, by positivity, fun R0 s hR01 hR0 hs W hW => ?_, K0, ?_, ?_, ?_,
    fun R0 s hR01 hR0 hs W => ?_, fun W => ?_⟩
  · have h1 := hLs R0 s hR01 hR0 hs W hW
    have hN : 0 ≤ xNormSq w.field η ϖ (2 * k) W := (xInner_self_eq (w.par η ϖ hϖ) (2 * k) W).2
    linarith only [h1, mul_nonneg hlam.le hN]
  · -- (a)
    intro f
    simp only [K0, finRankOp_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h i, (hgh i).2.2, rfl⟩)
  · -- (b)
    have hK₀ : IsCompactOperator K0 :=
      isCompactOperator_finRankOp (p := p1) (q := p1) (n := 0) (m := 2 * k + 6) M g h
    exact (hK₀.comp_clm (w.incl P (w.par η ϖ hϖ) p1 rfl rfl (Nat.zero_le (2 * k)) le_rfl)).clm_comp
      (w.incl P p1 (w.par η ϖ hϖ) rfl rfl (n := 2 * k + 6) (m := 2 * k) (by omega) le_rfl)
  · -- reality
    intro f hf
    simp only [K0, finRankOp_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have him := inner_ofRad_im_eq_zero (g i) (hgh i).1 hf
    have hre : (M : ℂ) * ⟪(ofRad (g i) : XC p1 0), f⟫_ℂ =
        ((M * (⟪(ofRad (g i) : XC p1 0), f⟫_ℂ).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hre, Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨h i, (hgh i).2.1, rfl⟩))
  · -- (d) for `L_{E,s}`
    rw [inner_sub_left, map_sub, hK, inner_ofRad, norm_ofRad_sq]
    have h1 := hLs R0 s hR01 hR0 hs W W.2
    have h2 := hEhr W
    change RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) -
      M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 ≤
      -lamEta P η * xNormSq w.field η ϖ (2 * k) W
    linarith only [h1, h2]
  · -- (d) for `L_E`
    rw [inner_sub_left, map_sub, hK, inner_ofRad, norm_ofRad_sq]
    have h1 := hLE W W.2
    have h2 := hEhr W
    change RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) -
      M * ∑ i, ‖xInner w.field η ϖ (2 * k) (h i : R3 → St5) W‖ ^ 2 ≤
      -lamEta P η * xNormSq w.field η ϖ (2 * k) W
    linarith only [h1, h2]

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
