import PDEResLib.KineticTheory.Landau.Implosion.LocalExistence.BarrierAux

/-!
# Local well-posedness: the barrier subsolution and Proposition 10.2 (BCGJVY §10.5)

Part of `KineticTheory/Landau/Implosion/LocalExistence/All.lean`. The collision term of the barrier
(`lwp_collision_gauss_ge`), the scalar inequalities, `gaussBarrier_subsolution` and
Proposition 10.2 (`gaussian_lower_bound`).
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos one_le_bracket)
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3 velField)

section Augmented

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {P : Parameters B (landau γ hγ hc ht)}
variable (H : MacroStability B (landau γ hγ hc ht) Wt P) {B' : Background} {ε₀ gflag : ℝ}
  {W1 : ℝ → MacroField}
open SliceEmb (seE seE_update seInd seInd_insert seInd_empty seInd_abs se_sq_sum_le
  se_lintegral_affine)

/-- Bound of the collision term `T` by the powers of `c` and `j` (step in the proof of
`lwp_collision_gauss_ge`). -/
private theorem lwp_collision_gauss_ge_hT {γ : ℝ} {B : Background} {Wt : SpatialWeight} {ν ζ₀ : ℝ}
    (hpar : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (G : PhaseFn), IsPhaseRegular
    (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ ζ₀ → ∀ (X V ξ : Vel 3), 1 / 2 *
    ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫ ≤ ⟪diffMatrix γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * G X W) V
    ξ, ξ⟫ ∧ ⟪diffMatrix γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * G X W) V ξ, ξ⟫ ≤ 3 / 2 *
    ⟪diffMatrix γ (B'.M s X) V ξ, ξ⟫) {C₀ : ℝ} (hC₀1 : 1 ≤ C₀)
    (hcomp : ∀ (c : ℝ), 0 < c → ∀ (u V ξ : Vel 3), sigmaForm γ c u V ξ / C₀ ≤ ⟪diffMatrix γ (Mloc c
    u) V ξ, ξ⟫ ∧ ⟪diffMatrix γ (Mloc c u) V ξ, ξ⟫ ≤ C₀ * sigmaForm γ c u V ξ) (hC₀ : 0 ≤ C₀)
    {B' : Background} (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {G : PhaseFn}
    (hG : IsPhaseRegular (etaBar B.r) G) (hGn : B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ ζ₀) {X : Vel 3}
    (V : Vel 3) {c : ℝ} (hc_def : c = B'.Cs s X) (hc : 0 < c) {u : Vel 3} (hu_def : u = B'.Ubar X)
    {z : Vel 3} (hz_def : z = B'.Vring s X V) {j : ℝ} (hj_def : j = bracket z) {F : Vel 3 → ℝ}
    (hF_def : F = fun W ↦ B'.M s X W + √(B'.M1 s X W) * G X W) {A : Vel 3 → Vel 3}
    (hA_def : A = diffMatrix γ F V) {T : ℝ}
    (hTdef : T = ∑ i, ⟪(EuclideanSpace.basisFun (Fin 3) ℝ : Fin 3 → EuclideanSpace ℝ (Fin 3)) i, A
    ((EuclideanSpace.basisFun (Fin 3) ℝ : Fin 3 → EuclideanSpace ℝ (Fin 3)) i)⟫)
    (hMloc : B'.M s X = Mloc c u) : T ≤ 9 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2)) := by
  subst hA_def hF_def hj_def hz_def hu_def hc_def
  set c : ℝ := B'.Cs s X with hc_def
  set u : Vel 3 := B'.Ubar X with hu_def
  set z : Vel 3 := B'.Vring s X V with hz_def
  set j : ℝ := bracket z with hj_def
  set F : Vel 3 → ℝ := fun W ↦ B'.M s X W + √(B'.M1 s X W) * G X W with hF_def
  set A : Vel 3 → Vel 3 := diffMatrix γ F V with hA_def
  have hb : ∀ i : Fin 3, ⟪EuclideanSpace.basisFun (Fin 3) ℝ i,
      A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ ≤
      3 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2)) := by
    intro i
    set e := EuclideanSpace.basisFun (Fin 3) ℝ i
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
    have h1 := (hpar B' hB s hs G hG hGn X V e).2
    have h2 := (hcomp c hc u V e).2
    rw [← hMloc] at h2
    have h3 := lwp_sigmaForm_le (γ := γ) c hc.le u V e
    rw [he] at h3
    have e5 : c ^ (γ + 5) = c ^ (γ + 3) * c ^ 2 := by
      rw [show γ + 5 = (γ + 3) + 2 by ring, Real.rpow_add hc,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e5] at h3
    have hring : ringV c u V = z := rfl
    rw [hring] at h3
    rw [real_inner_comm]
    have hC0' : 0 ≤ C₀ := hC₀
    calc ⟪A e, e⟫ ≤ 3 / 2 * ⟪diffMatrix γ (B'.M s X) V e, e⟫ := h1
      _ ≤ 3 / 2 * (C₀ * sigmaForm γ c u V e) := by linarith
      _ ≤ 3 / 2 * (C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2) * 1 ^ 2)) := by gcongr
      _ = _ := by ring
  calc T ≤ ∑ _i : Fin 3, 3 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2)) := by
        rw [hTdef]; exact Finset.sum_le_sum fun i _ ↦ hb i
    _ = _ := by simp; ring

/-- **The collision term of the barrier** (BCGJVY §10.5, term `II`, with (10.78)–(10.79)): for
`F = M + M₁^{1/2}G`, `‖G‖_{Y^{k_L}_{η̄}} ≤ ζ`, and `a ≥ 1`,
`Q(F, M^a) ≥ M^a C̄_s^{γ+3}(k₁a²⟨V̊⟩^γ|V̊|² − K₂a⟨V̊⟩^{γ+2})`. -/
theorem lwp_collision_gauss_ge {γ : ℝ} (hγ : 0 ≤ γ) (B : Background) (Wt : SpatialWeight)
    (hadm : Admissible γ B.r) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ ζ k₁ K₂ : ℝ, 0 < ζ ∧ 0 < k₁ ∧ 0 ≤ K₂ ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ G : PhaseFn, IsPhaseRegular (etaBar B.r) G →
      B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ ζ → ∀ a, 1 ≤ a → ∀ X V,
        B'.M s X V ^ a * (B'.Cs s X ^ (γ + 3) *
          (k₁ * a ^ 2 * (bracket (B'.Vring s X V) ^ γ * ‖B'.Vring s X V‖ ^ 2) -
            K₂ * a * bracket (B'.Vring s X V) ^ (γ + 2))) ≤
        collision γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * G X W)
          (fun W ↦ B'.M s X W ^ a) V := by
  obtain ⟨ζ₀, hζ₀, hζ₀1, hpar⟩ := parabolicity hγ B Wt hadm ν hν hν1
  obtain ⟨C₀, hC₀1, hcomp⟩ := diffMatrix_M_comparable hγ
  obtain ⟨Kd, hKd0, hKd⟩ := cmp_divb_le hγ hadm.le_two B Wt hν hν1
  have hC₀ : 0 < C₀ := by linarith
  refine ⟨ζ₀, 25 / (18 * C₀), 15 / 2 * C₀ + Kd, hζ₀, by positivity, by positivity,
    fun B' hB s hs G hG hGn a ha X V ↦ ?_⟩
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  set u := B'.Ubar X with hudef
  set z := B'.Vring s X V with hzdef
  set j := bracket z with hjdef
  have hj1 : 1 ≤ j := one_le_bracket _
  set F : Vel 3 → ℝ := fun W ↦ B'.M s X W + √(B'.M1 s X W) * G X W with hFdef
  have hFS : IsSchwartzFn F := by
    obtain ⟨φ₁, h₁⟩ := B'.isSchwartzFn_M s X
    obtain ⟨φ₂, h₂⟩ := B'.isSchwartzFn_sqrtM1_mul s X (hG.schwartzFn X)
    refine ⟨φ₁ + φ₂, funext fun W ↦ ?_⟩
    rw [show (φ₁ + φ₂) W = φ₁ W + φ₂ W from rfl, congrFun h₁ W, congrFun h₂ W]
  obtain ⟨φ, hφ⟩ := hFS
  -- the Gaussian `g = M^a = K e^{−(λ/2)|x − u|²}`
  set lam := 5 / 3 * a * c⁻¹ ^ 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set g : Vel 3 → ℝ := fun W ↦ B'.M s X W ^ a with hgdef
  set K := Background.muConst ^ a with hK
  have hgexp : g = fun x ↦ K * Real.exp (-(lam / 2) * ‖x - u‖ ^ 2) := by
    funext x
    simp only [hgdef, B'.M_eq_exp, hK]
    rw [Real.mul_rpow (by unfold Background.muConst; positivity) (Real.exp_pos _).le,
      ← Real.exp_mul]
    congr 2
    rw [hlam]; ring
  have hgpos : ∀ x, 0 ≤ g x := fun x ↦ Real.rpow_nonneg (by
    rw [B'.M_eq_mu]; exact (maxwellian_pos one_pos (by norm_num) _).le) _
  have hgd : ∀ x, HasFDerivAt g ((-lam * g x) • innerSL ℝ (x - u)) x := by
    intro x
    have h1 : HasFDerivAt (fun y : Vel 3 ↦ ‖y - u‖ ^ 2) (2 • innerSL ℝ (x - u)) x := by
      have := ((hasFDerivAt_id x).sub_const u).norm_sq
      simpa using this
    have h2 := ((h1.const_mul (-(lam / 2))).exp).const_mul K
    rw [hgexp]
    refine h2.congr_fderiv ?_
    ext k
    simp
    ring
  have hfd : ∀ x k, fderiv ℝ g x k = -lam * g x * ⟪x - u, k⟫ := by
    intro x k; rw [(hgd x).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  -- the second derivatives
  have hC2 : ContDiff ℝ 2 g := by
    rw [hgexp]
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))
  have hhj : ∀ e : Vel 3, (fun x ↦ fderiv ℝ g x e) = fun x ↦ -lam * g x * ⟪e, x - u⟫ := by
    intro e; funext x; rw [hfd, real_inner_comm]
  have hhd : ∀ e k : Vel 3, fderiv ℝ (fun x ↦ fderiv ℝ g x e) V k =
      -lam * (-lam * g V * ⟪V - u, k⟫ * ⟪e, V - u⟫ + g V * ⟪e, k⟫) := by
    intro e k
    rw [hhj]
    have hI : HasFDerivAt (fun x ↦ ⟪e, x - u⟫) ((innerSL ℝ e).comp
        (ContinuousLinearMap.id ℝ (Vel 3))) V :=
      (innerSL ℝ e).hasFDerivAt.comp V ((hasFDerivAt_id V).sub_const u)
    have h : HasFDerivAt (fun x ↦ -lam * g x * ⟪e, x - u⟫) _ V :=
      ((hgd V).const_mul (-lam)).mul hI
    rw [h.fderiv]
    simp [inner_sub_left]
    ring
  -- the non-divergence form
  have hFd : Differentiable ℝ F := hφ ▸ φ.differentiable
  have hfi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * F w := by
    rw [← hφ]; exact integrable_weight_mul_schwartz φ (by linarith)
  have hgi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * ‖gradient F w‖ := by
    rw [← hφ]; exact integrable_weight_mul_norm_gradient_schwartz φ (by linarith)
  have hQ := collision_eq_nondiv (d := 3) hγ hFd hfi hgi hC2 V
  have hfm : AEStronglyMeasurable F := hFd.continuous.aestronglyMeasurable
  have hfi' : Integrable fun w ↦ (1 + ‖w - 0‖) ^ (γ + 2) * F w := by simpa using hfi
  set A : Vel 3 → Vel 3 := diffMatrix γ F V with hAdef
  have hAlin : A = diffCLM γ φ V := by
    funext ξ; rw [hAdef, ← hφ]; exact diffMatrix_eq_diffCLM (by linarith) φ V ξ
  have hterm : ∀ e : Vel 3, ⟪A (gradient (fun x ↦ fderiv ℝ g x e) V), e⟫ =
      -lam * (-lam * g V * ⟪V - u, A e⟫ * ⟪e, V - u⟫ + g V * ⟪e, A e⟫) := by
    intro e
    rw [hAdef, inner_diffMatrix_comm (by linarith) hfm hfi', inner_gradient_left, hhd]
  simp_rw [hterm] at hQ
  set w := V - u with hwdef
  -- `Σⱼ ⟪w, A eⱼ⟫⟪eⱼ, w⟫ = ⟪w, A w⟫`
  have hsum : ∑ i : Fin 3, ⟪w, A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ *
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, w⟫ = ⟪w, A w⟫ := by
    rw [hAlin, Background.inner_clm_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [EuclideanSpace.basisFun_apply]
    rw [mul_comm]
    congr 1; exact real_inner_comm _ _
  obtain ⟨P1, hP1def⟩ : ∃ x, x = ⟪w, A w⟫ := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ x, x = ∑ i : Fin 3, ⟪EuclideanSpace.basisFun (Fin 3) ℝ i,
    A (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ := ⟨_, rfl⟩
  have hQ' : collision γ F g V = g V * (lam ^ 2 * P1 - lam * T) -
      g V * divergence (drift γ F) V := by
    rw [hQ, hP1def, hTdef]
    congr 1
    rw [← hsum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  -- bounds
  have hMloc : B'.M s X = Mloc c u := rfl
  have hP1 : c ^ (γ + 3) * c ^ 4 * (j ^ γ * ‖z‖ ^ 2) / (2 * C₀) ≤ P1 := by
    have h1 := (hpar B' hB s hs G hG hGn X V w).1
    have h2 := (hcomp c hc u V w).1
    rw [← hMloc] at h2
    rw [lwp_sigmaForm_radial hc.ne'] at h2
    have e : c ^ (γ + 5) * c ^ 2 = c ^ (γ + 3) * c ^ 4 := by
      rw [show γ + 5 = (γ + 3) + 2 by ring, Real.rpow_add hc,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [e] at h2
    have hP : P1 = ⟪diffMatrix γ F V w, w⟫ := by rw [hP1def, hAdef, real_inner_comm]
    rw [hP]
    have : c ^ (γ + 3) * c ^ 4 * (j ^ γ * ‖z‖ ^ 2) / (2 * C₀) =
        1 / 2 * (c ^ (γ + 3) * c ^ 4 * (bracket (ringV c u V) ^ γ * ‖ringV c u V‖ ^ 2) / C₀) := by
      rw [div_mul_eq_mul_div]; field_simp; rfl
    rw [this]
    linarith
  have hT : T ≤ 9 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2)) := lwp_collision_gauss_ge_hT hpar
      hC₀1 hcomp hC₀.le hB hs hG hGn V rfl hc rfl rfl rfl rfl rfl hTdef hMloc
  have hD : divergence (drift γ F) V ≤ Kd * (c ^ (γ + 3) * j ^ (γ + 2)) := by
    have h := hKd B' hB s hs G hG (hGn.trans hζ₀1.le) X V
    have hjj : j ^ γ ≤ j ^ (γ + 2) := Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)
    have hc3 : 0 ≤ c ^ (γ + 3) := Real.rpow_nonneg hc.le _
    calc divergence (drift γ F) V ≤ |divergence (drift γ F) V| := le_abs_self _
      _ ≤ Kd * c ^ (γ + 3) * j ^ γ := h
      _ ≤ Kd * c ^ (γ + 3) * j ^ (γ + 2) := by gcongr
      _ = _ := by ring
  -- conclude
  have hl2 : lam ^ 2 * c ^ 4 = 25 / 9 * a ^ 2 := by
    rw [hlam]; field_simp; ring
  have hl1 : lam * c ^ 2 = 5 / 3 * a := by
    rw [hlam]; field_simp
  have hX1 : 0 ≤ c ^ (γ + 3) * (j ^ γ * ‖z‖ ^ 2) := by
    have := Real.rpow_nonneg hc.le (γ + 3)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ j) γ
    positivity
  have hX2 : 0 ≤ c ^ (γ + 3) * j ^ (γ + 2) := by
    have := Real.rpow_nonneg hc.le (γ + 3)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ j) (γ + 2)
    positivity
  have hgV := hgpos V
  change g V * (c ^ (γ + 3) * (25 / (18 * C₀) * a ^ 2 * (j ^ γ * ‖z‖ ^ 2) -
    (15 / 2 * C₀ + Kd) * a * j ^ (γ + 2))) ≤ collision γ F g V
  rw [hQ']
  have k1 : lam ^ 2 * (c ^ (γ + 3) * c ^ 4 * (j ^ γ * ‖z‖ ^ 2) / (2 * C₀)) ≤ lam ^ 2 * P1 :=
    mul_le_mul_of_nonneg_left hP1 (sq_nonneg _)
  have k2 : lam * T ≤ lam * (9 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2))) :=
    mul_le_mul_of_nonneg_left hT hlam0
  have e1 : lam ^ 2 * (c ^ (γ + 3) * c ^ 4 * (j ^ γ * ‖z‖ ^ 2) / (2 * C₀)) =
      25 / (18 * C₀) * a ^ 2 * (c ^ (γ + 3) * (j ^ γ * ‖z‖ ^ 2)) := by
    rw [show lam ^ 2 * (c ^ (γ + 3) * c ^ 4 * (j ^ γ * ‖z‖ ^ 2) / (2 * C₀)) =
      (lam ^ 2 * c ^ 4) * (c ^ (γ + 3) * (j ^ γ * ‖z‖ ^ 2)) / (2 * C₀) by ring, hl2]
    field_simp; ring
  have e2 : lam * (9 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2))) =
      15 / 2 * C₀ * a * (c ^ (γ + 3) * j ^ (γ + 2)) := by
    rw [show lam * (9 / 2 * C₀ * (c ^ (γ + 3) * c ^ 2 * j ^ (γ + 2))) =
      9 / 2 * C₀ * (lam * c ^ 2) * (c ^ (γ + 3) * j ^ (γ + 2)) by ring, hl1]
    ring
  have k3 : Kd * (c ^ (γ + 3) * j ^ (γ + 2)) ≤ Kd * a * (c ^ (γ + 3) * j ^ (γ + 2)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hKd0) hX2
    linarith
  have hin : c ^ (γ + 3) * (25 / (18 * C₀) * a ^ 2 * (j ^ γ * ‖z‖ ^ 2) -
      (15 / 2 * C₀ + Kd) * a * j ^ (γ + 2)) ≤
      lam ^ 2 * P1 - lam * T - divergence (drift γ F) V := by
    have eL : c ^ (γ + 3) * (25 / (18 * C₀) * a ^ 2 * (j ^ γ * ‖z‖ ^ 2) -
        (15 / 2 * C₀ + Kd) * a * j ^ (γ + 2)) =
        25 / (18 * C₀) * a ^ 2 * (c ^ (γ + 3) * (j ^ γ * ‖z‖ ^ 2)) -
          15 / 2 * C₀ * a * (c ^ (γ + 3) * j ^ (γ + 2)) -
          Kd * a * (c ^ (γ + 3) * j ^ (γ + 2)) := by ring
    rw [eL, ← e1, ← e2]
    linarith
  have := mul_le_mul_of_nonneg_left hin hgV
  linarith

/-- The scalar inequality closing the barrier computation (the two velocity regimes). -/
theorem lwp_barrier_scalar {a b om ei Kt K₂ k₁ Λ₀ X1 X2 Tr : ℝ} (ha : 1 ≤ a) (hk₁ : 0 < k₁)
    (hK₂ : 0 ≤ K₂) (hKt : 0 ≤ Kt) (hΛ₀ : 0 ≤ Λ₀) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hei : 1 ≤ ei)
    (hak : 2 * (K₂ + Kt) / k₁ ≤ a) (hb : a * (Kt * (1 + Λ₀) + K₂ * Λ₀) ≤ b * om)
    (hTr : Tr ≤ Kt * a * (1 + X2)) (hcase : X2 ≤ 2 * X1 ∨ X2 ≤ Λ₀) :
    -(b * om * ei) + Tr ≤ ei * (k₁ * a ^ 2 * X1 - K₂ * a * X2) := by
  have hKta : 0 ≤ Kt * a := by positivity
  have hbo : 0 ≤ b * om := le_trans (by positivity) hb
  rcases hcase with h | h
  · have hk1a : (K₂ + Kt) * 2 ≤ k₁ * a := by
      rw [div_le_iff₀ hk₁] at hak; linarith
    have h1 : Kt * a * X2 ≤ k₁ * a ^ 2 * X1 - K₂ * a * X2 := by
      have h2 : (K₂ + Kt) * a * X2 ≤ (K₂ + Kt) * a * (2 * X1) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : (K₂ + Kt) * 2 * a * X1 ≤ k₁ * a * a * X1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1a (by linarith)) hX1
      nlinarith
    have h4 : ei * (Kt * a * X2) ≤ ei * (k₁ * a ^ 2 * X1 - K₂ * a * X2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h5 : Kt * a * X2 ≤ ei * (Kt * a * X2) := by
      have := mul_nonneg hKta hX2; nlinarith
    have h6 : Kt * a ≤ b * om := by
      have := mul_nonneg hKt hΛ₀; have := mul_nonneg hK₂ hΛ₀; nlinarith
    have h7 : b * om ≤ b * om * ei := by nlinarith
    nlinarith
  · have h1 : -(K₂ * a * Λ₀) ≤ k₁ * a ^ 2 * X1 - K₂ * a * X2 := by
      have := mul_nonneg (mul_nonneg hk₁.le (sq_nonneg a)) hX1
      have : K₂ * a * X2 ≤ K₂ * a * Λ₀ := mul_le_mul_of_nonneg_left h (by positivity)
      linarith
    have h2 : ei * -(K₂ * a * Λ₀) ≤ ei * (k₁ * a ^ 2 * X1 - K₂ * a * X2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : Kt * a * (1 + X2) ≤ Kt * a * (1 + Λ₀) := by gcongr
    have h4 : Kt * a * (1 + Λ₀) ≤ ei * (Kt * a * (1 + Λ₀)) := by
      have := mul_nonneg hKta (by linarith : (0 : ℝ) ≤ 1 + Λ₀); nlinarith
    have h5 : ei * (Kt * a * (1 + Λ₀)) + ei * (K₂ * a * Λ₀) ≤ b * om * ei := by
      have := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ ei); nlinarith
    nlinarith

/-- The two velocity regimes: `Λ ≤ 2 C̄_s^{γ+3}⟨V̊⟩^γ|V̊|²` for `|V̊| ≥ 1`, `Λ ≤ K^{γ+3}√2^{γ+2}`
otherwise. -/
theorem lwp_lam_case {γ : ℝ} (hγ : 0 ≤ γ) {C Kb j n : ℝ} (hC : 0 < C) (hCK : C ≤ Kb)
    (hn : 0 ≤ n) (hj0 : 0 ≤ j) (hj : j ^ 2 = 1 + n ^ 2) :
    C ^ (γ + 3) * j ^ (γ + 2) ≤ 2 * (C ^ (γ + 3) * (j ^ γ * n ^ 2)) ∨
      C ^ (γ + 3) * j ^ (γ + 2) ≤ Kb ^ (γ + 3) * √2 ^ (γ + 2) := by
  have hj1 : 1 ≤ j := by nlinarith
  have hCγ := Real.rpow_nonneg hC.le (γ + 3)
  rcases le_or_gt 1 n with h | h
  · left
    have e : j ^ (γ + 2) = j ^ γ * j ^ 2 := by
      rw [Real.rpow_add (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hjγ := Real.rpow_nonneg hj0 γ
    have hz2 : 1 + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    have h1 : j ^ (γ + 2) ≤ 2 * (j ^ γ * n ^ 2) := by
      rw [e, hj]; have := mul_le_mul_of_nonneg_left hz2 hjγ; linarith
    have := mul_le_mul_of_nonneg_left h1 hCγ
    linarith
  · right
    have hjb : j ≤ √2 := by
      rw [show j = √(j ^ 2) from (Real.sqrt_sq hj0).symm, hj]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have : 0 ≤ Kb ^ (γ + 3) := Real.rpow_nonneg (by linarith) _
    gcongr

variable (hγ hc ht B Wt P) in
/-- **The Gaussian barrier is a subsolution** (the computation of BCGJVY §10.5): for `a ≥ a₀` and
`b ≳ a²`, `ψ = c e^{b(ε₀⁻¹ − ε_s⁻¹)} ⟨X⟩^{−l} M^a` satisfies
`(∂_s + T)ψ ≤ ε_s⁻¹ Q(F, ψ)` along any `F = M + M₁^{1/2}F̃` with `‖F̃‖_{Y^{k_L}_{η̄}} < ζ`.
(The terms `a²⟨A[F]∇log M, ∇log M⟩ ≳ a² C̄_s^{γ+3}⟨V̊⟩^{γ}|V̊|²` beat `a tr A[F]`, the drift and
the transport of `M^a` and `⟨X⟩^{−l}` at large `|V̊|`; `−bω ε_s⁻¹ψ` beats them at bounded `|V̊|`;
`A[F] ≍ A[M]` by Lemma 10.5.) Pointwise in time; no PDE input.

**Status (proved 2026-11-16).** Proof (BCGJVY §10.5): `(∂_s + T)ψ = ψ(−bωε_s⁻¹ −
l⟪X, c̄_x X + V⟫/⟨X⟩² + a E_M/M)` (`gaussBarrier_transport_eq`), the coefficients are
`≲ a(1 + Λ)` (`gaussBarrier_transport_coeff_le`, Lemma 6.1 and `|E_M| ≲ ⟨X⟩⁻¹C̄_s⟨V̊⟩³M`,
`lwp_errorM_le`), `Q(F, M^a) ≥ M^a C̄_s^{γ+3}(k₁a²⟨V̊⟩^γ|V̊|² − K₂a⟨V̊⟩^{γ+2})`
(`lwp_collision_gauss_ge`: non-divergence form `Landau.collision_eq_nondiv`, Lemma 10.5, Lemma 5.1,
and `|∇·b[F]| ≲ C̄_s^{γ+3}⟨V̊⟩^γ`, `cmp_divb_le`), and the scalar inequality in the two regimes
`|V̊| ≥ 1`, `|V̊| < 1` (`lwp_barrier_scalar`, `lwp_lam_case`), using `ε_s⁻¹ ≥ 1`. The previous
remark on the window `|V̊| ≤ V₀(X)` is superseded: Lemma 6.1 bounds the cubic transport term by
`Λ^{3/gain} ≤ 1 + Λ` directly, so no condition on `ω` beyond `ω > 0` is used. Original analysis:
With `Q(F, g) = A[F] : ∇²g − c[F] g` (`∇·A = b`),
`ε_s Q(F, M^a)/M^a = ε_s (a²⟨A[F]w, w⟩/θ² − a tr A[F]/θ − c[F])`, `w = V − Ū`. The worst
transport terms are cubic in `V̊` with coefficient `≲ C̄_s⟨X⟩⁻¹` (`V·∇_X log M`; the quadratic
terms of `(∂_s + c̄_x X·∇_X + c̄_v V·∇_V) log M` cancel by self-similarity); against the
diffusion `a² ε_s⁻¹ C̄_s^{γ+3}|V̊|^{γ+2}` they leave a window `|V̊| ≤ V₀(X)` which the term
`−bω ε_s⁻¹` absorbs provided `ε_s^{1+p} ⟨X⟩^{−r(1+p)} C̄_s^{−(γ+3)p}` is bounded, `p = 3/(γ − 1)`;
with `r(1 + ω) = (γ + 3)(r − 1)` this is `⟨X⟩^{r(ωp − 1)} ≤ 1` (`3ω < γ − 1`). So `b` can be
chosen uniformly in `R₀ ≥ 1` and `ε₀ ≤ 1`, as the statement requires. Inputs: the Landau
expansion of `collision` (differentiation of `A[F]` under the integral), Lemma 5.1 for `A[M]`,
`diffMatrix_perturb_le` for `A[M₁^{1/2}F̃]`, a bound on `c[M₁^{1/2}F̃]`, and the explicit form of
`(∂_s + T)M` (framework `errorM`). -/
theorem gaussBarrier_subsolution (hadm : Admissible γ B.r) :
    ∃ a₀ ζ : ℝ, 1 ≤ a₀ ∧ 0 < ζ ∧ ∀ a, a₀ ≤ a → ∃ b : ℝ, 0 < b ∧
    ∀ l ∈ Icc (0 : ℝ) 100, ∀ c, 0 < c → ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ T (Ft : ℝ → PhaseFn), (∀ s ∈ Ico 0 T, IsPhaseRegular (etaBar B.r) (Ft s)) →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) < ζ) →
      IsLandauSubsolution (landau γ hγ hc ht) B' ε₀ T
        (fun s X V ↦ B'.M s X V + √(B'.M1 s X V) * Ft s X V)
        (gaussBarrier (landau γ hγ hc ht) B' ε₀ c b l a) := by
  have hQ : TransportAdmissible (landau γ hγ hc ht) B.r := landau_transportAdmissible hadm
  obtain ⟨Kt, hKt0, hKt⟩ := gaussBarrier_transport_coeff_le B (landau γ hγ hc ht) hQ
  obtain ⟨ζ, k₁, K₂, hζ, hk₁, hK₂, hcol⟩ :=
    lwp_collision_gauss_ge hγ B Wt hadm P.ν_pos P.ν_le_one
  obtain ⟨cb, Kb, hcb, hKb, hbd⟩ := Background.SpAux.Cs_bounds B
  have hω : 0 < omega γ B.r := hadm.omega_pos
  set om := omega γ B.r with homdef2
  set Λ₀ := Kb ^ (γ + 3) * √2 ^ (γ + 2) with hΛ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Real.rpow_nonneg hKb.le _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨max 1 (2 * (K₂ + Kt) / k₁), ζ, le_max_left _ _, hζ, fun a ha ↦ ?_⟩
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha2 : 2 * (K₂ + Kt) / k₁ ≤ a := (le_max_right _ _).trans ha
  refine ⟨a * (Kt * (1 + Λ₀) + K₂ * Λ₀) / om + 1, by positivity,
    fun l hl c hc0 ε₀ hε₀ hε₁ B' hB T Ft hreg hsmall s hs X V ↦ ?_⟩
  set b := a * (Kt * (1 + Λ₀) + K₂ * Λ₀) / om + 1 with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hrr : B'.r = B.r := by simp [Background.r, hB.1]
  have hωQ : omega (landau γ hγ hc ht).γ B'.r = om := by rw [hrr]; rfl
  have hs0 : 0 ≤ s := hs.1.le
  have hsI : s ∈ Ico 0 T := ⟨hs0, hs.2⟩
  -- the transport side
  rw [gaussBarrier_transport_eq (landau γ hγ hc ht) B' hε₀ hc0 hb0 hl.1 ha1 (hωQ ▸ hω.le) s X V,
    hωQ]
  set ψ := gaussBarrier (landau γ hγ hc ht) B' ε₀ c b l a s X V with hψ
  set k := c * Real.exp (b * (ε₀⁻¹ - (B'.eps (landau γ hγ hc ht) ε₀ s)⁻¹)) *
      bracket X ^ (-l) with hk
  have hk0 : 0 < k := by have := bracket_pos X; positivity
  have hMpos : 0 < B'.M s X V := by
    rw [B'.M_eq_mu]; exact maxwellian_pos one_pos (by norm_num) _
  have hψe : ψ = k * B'.M s X V ^ a := rfl
  have hψ0 : 0 < ψ := by rw [hψe]; exact mul_pos hk0 (Real.rpow_pos_of_pos hMpos _)
  set ei := (B'.eps (landau γ hγ hc ht) ε₀ s)⁻¹ with hei
  have hei1 : 1 ≤ ei := by
    rw [hei, Background.eps, hωQ]
    have h1 : ε₀ * Real.exp (-(om * s)) ≤ 1 := by
      have : Real.exp (-(om * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      nlinarith [Real.exp_pos (-(om * s))]
    exact one_le_inv₀ (by positivity) |>.2 h1
  set L := B'.Lam (landau γ hγ hc ht) s X V with hL
  have htr := hKt B' hB s hs0 X V l hl a ha1
  -- the collision side
  have hsm : B'.YkNorm Wt s P.ν kL (etaBar B.r) (Ft s) ≤ ζ := by
    have := hsmall s hsI
    unfold ykL at this
    exact this.le
  have hcolV := hcol B' hB s hs0 (Ft s) (hreg s hsI) hsm a ha1 X V
  have hcolψ : (landau γ hγ hc ht).Q (fun V ↦ B'.M s X V + √(B'.M1 s X V) * Ft s X V)
      (gaussBarrier (landau γ hγ hc ht) B' ε₀ c b l a s X) V =
      k * collision γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W)
        (fun W ↦ B'.M s X W ^ a) V := by
    rw [← collision_const_mul_right]; rfl
  rw [hcolψ]
  set z := B'.Vring s X V with hz
  set j := bracket z with hj
  set C := B'.Cs s X with hC
  have hC0 : 0 < C := B'.Cs_pos s X
  have hj1 : 1 ≤ j := one_le_bracket _
  set X1 := C ^ (γ + 3) * (j ^ γ * ‖z‖ ^ 2) with hX1
  set X2 := C ^ (γ + 3) * j ^ (γ + 2) with hX2
  have hLX : L = X2 := by
    rw [hL, Background.Lam, landau_γ, landau_gain]
  have hX10 : 0 ≤ X1 := by
    have := Real.rpow_nonneg hC0.le (γ + 3); have := Real.rpow_nonneg (by linarith : 0 ≤ j) γ
    positivity
  have hX20 : 0 ≤ X2 := by
    have := Real.rpow_nonneg hC0.le (γ + 3)
    have := Real.rpow_nonneg (by linarith : 0 ≤ j) (γ + 2)
    positivity
  rw [← hL, hLX] at htr
  -- `Q(F, M^a) ≥ M^a (k₁ a² X1 − K₂ a X2)`
  have hcol' : B'.M s X V ^ a * (k₁ * a ^ 2 * X1 - K₂ * a * X2) ≤
      collision γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W)
        (fun W ↦ B'.M s X W ^ a) V := by
    refine le_trans (le_of_eq ?_) hcolV
    rw [hX1, hX2]; ring
  -- reduce to the scalar inequality
  have hcase : X2 ≤ 2 * X1 ∨ X2 ≤ Λ₀ := by
    rw [hX2, hX1, hΛ₀]
    refine lwp_lam_case hγ hC0 ((hbd B' hB s X).2 hs0) (norm_nonneg z) (by linarith) ?_
    rw [hj, bracket, Real.sq_sqrt (by positivity)]
  have hωb : a * (Kt * (1 + Λ₀) + K₂ * Λ₀) ≤ b * om := by
    rw [hbdef, add_mul, div_mul_cancel₀ _ hω.ne']
    have : 0 ≤ om := hω.le
    linarith
  have key := lwp_barrier_scalar ha1 hk₁ hK₂ hKt0 hΛ₀0 hX10 hX20 hei1 ha2 hωb htr hcase
  have hMa : 0 < B'.M s X V ^ a := Real.rpow_pos_of_pos hMpos _
  calc ψ * (-(b * om * ei) - l * ⟪X, B'.cx • X + V⟫ / bracket X ^ 2 +
        a * (B'.errorM s X V / B'.M s X V))
      = ψ * (-(b * om * ei) + (-(l * ⟪X, B'.cx • X + V⟫ / bracket X ^ 2) +
        a * (B'.errorM s X V / B'.M s X V))) := by ring
    _ ≤ ψ * (ei * (k₁ * a ^ 2 * X1 - K₂ * a * X2)) := mul_le_mul_of_nonneg_left key hψ0.le
    _ = ei * (k * (B'.M s X V ^ a * (k₁ * a ^ 2 * X1 - K₂ * a * X2))) := by rw [hψe]; ring
    _ ≤ ei * (k * collision γ (fun W ↦ B'.M s X W + √(B'.M1 s X W) * Ft s X W)
        (fun W ↦ B'.M s X W ^ a) V) := by
        gcongr

variable (hγ hc ht B Wt P) in
/-- **BCGJVY Proposition 10.2** (Gaussian lower bound (10.10)): for solutions of the perturbation
equation (`g = 0`) with `‖F̃‖_{Y^{k_L}_{η̄}} < ζ` and `F = M + M₁^{1/2}F̃`, if
`F(0) ≥ c⟨X⟩^{−l} M(0)^a` with `l ∈ [0, 100]`, `a ≥ a₀`, then
`F(s) ≥ c exp(b(ε₀⁻¹ − ε_s⁻¹)) ⟨X⟩^{−l} M(s)^a` for some `b > 0` (`b ≳ a²`). -/
theorem gaussian_lower_bound (hadm : Admissible γ B.r) :
    ∃ a₀ ζ : ℝ, 1 ≤ a₀ ∧ 0 < ζ ∧ ∀ a, a₀ ≤ a → ∃ b : ℝ, 0 < b ∧
    ∀ l ∈ Icc (0 : ℝ) 100, ∀ c, 0 < c → ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ B', B.Sibling B' →
    ∀ W1 T Ft, IsAugmentedSolutionOn H B' ε₀ 0 W1 T Ft →
      (∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) < ζ) →
      (∀ X V, c * bracket X ^ (-l) * B'.M 0 X V ^ a ≤ B'.M 0 X V + √(B'.M1 0 X V) * Ft 0 X V) →
      ∀ s ∈ Ico 0 T, ∀ X V,
        c * Real.exp (b * (ε₀⁻¹ - (B'.eps (landau γ hγ hc ht) ε₀ s)⁻¹)) * bracket X ^ (-l) *
            B'.M s X V ^ a ≤ B'.M s X V + √(B'.M1 s X V) * Ft s X V := by
  obtain ⟨a₀, ζb, ha₀, hζb, hbar⟩ := gaussBarrier_subsolution hγ hc ht B Wt P hadm
  obtain ⟨ζc, hζc, hcmp⟩ := landau_comparison hγ hc ht B Wt P H hadm
  refine ⟨a₀, min ζb ζc, ha₀, lt_min hζb hζc, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, hbar'⟩ := hbar a ha
  refine ⟨b, hb, fun l hl c hc0 ε₀ hε₀ hε₁ B' hB W1 T Ft hsol hsmall hinit ↦ ?_⟩
  have hω : 0 ≤ omega (landau γ hγ hc ht).γ B'.r := by
    have hr : B'.r = B.r := by simp [Background.r, hB.1]
    rw [landau_γ, hr]; exact hadm.omega_pos.le
  obtain ⟨hsm, hbd⟩ := gaussBarrier_props (landau γ hγ hc ht) B' hε₀ hc0 hb.le hl.1
    (ha₀.trans ha) hω
  have hsub := hbar' l hl c hc0 ε₀ hε₀ hε₁ B' hB T Ft hsol.1
    (fun s hs ↦ (hsmall s hs).trans_le (min_le_left _ _))
  have h0 : ∀ X V, gaussBarrier (landau γ hγ hc ht) B' ε₀ c b l a 0 X V ≤
      B'.M 0 X V + √(B'.M1 0 X V) * Ft 0 X V := by
    intro X V
    have he : B'.eps (landau γ hγ hc ht) ε₀ 0 = ε₀ := by simp [Background.eps]
    simp only [gaussBarrier, he, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact hinit X V
  exact hcmp ε₀ hε₀ hε₁ B' hB W1 T Ft hsol (fun s hs ↦ (hsmall s hs).trans_le (min_le_right _ _))
    _ hsm ⟨c, hbd⟩ hsub h0

end Augmented

end KineticTheory.Landau.Implosion

end
