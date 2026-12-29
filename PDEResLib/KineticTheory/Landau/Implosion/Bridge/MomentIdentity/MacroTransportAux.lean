import PDEResLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroGauss
import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.LEsRegular

/-!
# The moment identity (3.11): free transport of the macroscopic part, auxiliary results

Helpers for `Bridge/MomentIdentity/MacroTransport.lean` (namespace `MacroId.TrAux`):

* `LDX_mul_poly`: `FMAux.LDX_mul` with an extra polynomial factor `⟨W⟩ᵏ` in the bound of the
  smooth factor (needed for `Vₖ Σᵢ cᵢ Φᵢ`, `mulV_basis_bound`);
* `hasFDerivAt_Vring`: `∂_e V̊ = dVr e` at fixed `V`; `contDiff_FE'`: `F_E(g)` is smooth;
* `tMom_cons`: the conservation form
  `∫ ∇_X(M₁^{1/2}P_M g)·V ψ(V̊) = Σₖ ∂ₖ ∫ M₁^{1/2}F_M(W) Vₖ ψ(V̊) − ∫ M₁^{1/2}F_M(W) ∇ψ(V̊)·dVr V`
  for `ψ` in the span of the basis polynomials (differentiation under the integral via `LDX`);
* `tMom_one`, `tMom_vec`, `tMom_P`: the closed forms `trOne`, `trVec`, `trP`, from the Gaussian
  moments `gauss_one`, `gauss_vec`, `gauss_P`, `gauss_dvec`, `gauss_dP`.
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos norm_le_bracket one_le_bracket)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3)

/-! ### Differentiation under the integral with a polynomial weight -/

namespace TrAux

open Background Background.FMAux PhaseCalc

/-- `LDX_mul` with an extra polynomial factor `⟨W⟩ᵏ` in the bound of `G`. -/
theorem LDX_mul_poly {η : ℝ} {f G : PhaseFn} (hf : IsPhaseRegular η f) (hG : Sm G) (k : ℕ)
    (hGb : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 G Y W| ≤ C * bracket W ^ (k + 2 * (a.abs + 2))) :
    LDX (fun Y W ↦ f Y W * G Y W) := by
  have hfS : Sm f := hf.1
  refine ⟨hfS.mul hG, fun l X₀ ↦ ?_⟩
  set L := l.length
  set M := k + 2 * (L + 2)
  choose Cf hCf using fun a : MI ↦ hf.locUnif X₀ 1 (M + 4) a 0
  choose Cg hCg using fun a : MI ↦ hGb X₀ a
  set Sf := ∑ p ∈ miPairs L, |Cf p.1|
  set Sg := ∑ p ∈ miPairs L, |Cg p.1|
  have hmem : ∀ a : MI, a.abs ≤ L → (a, (0 : MI)) ∈ miPairs L := fun a ha ↦
    PhaseCalc.mem_miPairs.2 (by simp only [miabs_zero, add_zero]; exact ha)
  have hSf : ∀ a : MI, a.abs ≤ L → |Cf a| ≤ Sf := fun a ha ↦
    Finset.single_le_sum (f := fun p : MI × MI ↦ |Cf p.1|) (fun _ _ ↦ abs_nonneg _) (hmem a ha)
  have hSg : ∀ a : MI, a.abs ≤ L → |Cg a| ≤ Sg := fun a ha ↦
    Finset.single_le_sum (f := fun p : MI × MI ↦ |Cg p.1|) (fun _ _ ↦ abs_nonneg _) (hmem a ha)
  have hterm : ∀ a₁ a₂ : MI, a₁.abs ≤ L → a₂.abs ≤ L → ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a₁ 0 f Y W * pdXV a₂ 0 G Y W| ≤ Sf * Sg * (bracket W ^ 4)⁻¹ := by
    intro a₁ a₂ h₁ h₂ Y hY W
    have hJ := bracket_pos W
    have hJ1 := one_le_bracket W
    have e2 : |pdXV a₂ 0 G Y W| ≤ Sg * bracket W ^ M := by
      refine (hCg a₂ Y hY W).trans ?_
      have k1 : Cg a₂ ≤ Sg := (le_abs_self _).trans (hSg a₂ h₂)
      have k2 : bracket W ^ (k + 2 * (a₂.abs + 2)) ≤ bracket W ^ M :=
          pow_le_pow_right₀ hJ1 (by omega)
      have k3 : 0 ≤ Sg := (abs_nonneg _).trans (hSg a₂ h₂)
      exact mul_le_mul k1 k2 (by positivity) k3
    have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have e1 := (hCf a₁ Y hY W).trans (le_abs_self _) |>.trans (hSf a₁ h₁)
    rw [abs_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have k1 : |pdXV a₁ 0 f Y W| * |pdXV a₂ 0 G Y W| * bracket W ^ 4 ≤
        |pdXV a₁ 0 f Y W| * (Sg * bracket W ^ M) * bracket W ^ 4 := by gcongr
    have k2 : |pdXV a₁ 0 f Y W| * (Sg * bracket W ^ M) * bracket W ^ 4 =
        Sg * (bracket W ^ (M + 4) * |pdXV a₁ 0 f Y W|) := by rw [pow_add]; ring
    have k3 : Sg * (bracket W ^ (M + 4) * |pdXV a₁ 0 f Y W|) ≤ Sg * Sf := by gcongr
    linarith
  refine ⟨2 ^ L * (Sf * Sg), fun Y hY W ↦ ?_⟩
  have hJ := bracket_pos W
  have hfW : ContDiff ℝ ∞ (fun Y ↦ f Y W) := hfS.comp (contDiff_id.prodMk contDiff_const)
  have hGW : ContDiff ℝ ∞ (fun Y ↦ G Y W) := hG.comp (contDiff_id.prodMk contDiff_const)
  have hS : Sm (fun Y W ↦ f Y W * G Y W) := hfS.mul hG
  rw [ddL_eX_slice hS, dXL_mul hfW hGW]
  have hfirst : |dXL l (fun Y ↦ f Y W) Y * G Y W| ≤ Sf * Sg * (bracket W ^ 4)⁻¹ := by
    have h := hterm (cnt l) 0 (by rw [miabs_cnt]) (by simp [miabs_zero]) Y hY W
    rwa [← dXL_slice_eq hfS, show pdXV 0 0 G = G by simp [pdXV]] at h
  have hrest : |((partsNR l).map fun p ↦ dXL p.1 (fun Y ↦ f Y W) Y *
      dXL p.2 (fun Y ↦ G Y W) Y).sum| ≤ (partsNR l).length * (Sf * Sg * (bracket W ^ 4)⁻¹) := by
    refine abs_list_sum_le _ _ fun p hp ↦ ?_
    have hc := cnt_le_of_parts hp
    have h := hterm (cnt p.1) (cnt p.2) (by omega) (by omega) Y hY W
    rwa [← dXL_slice_eq hfS, ← dXL_slice_eq hG] at h
  have hlen : ((partsNR l).length : ℝ) + 1 = 2 ^ L := by
    exact_mod_cast length_partsNR l
  have h4 : 0 < bracket W ^ 4 := by have := bracket_pos W; positivity
  calc bracket W ^ 4 * |dXL l (fun Y ↦ f Y W) Y * G Y W + ((partsNR l).map fun p ↦
        dXL p.1 (fun Y ↦ f Y W) Y * dXL p.2 (fun Y ↦ G Y W) Y).sum|
      ≤ bracket W ^ 4 * ((1 + (partsNR l).length) * (Sf * Sg * (bracket W ^ 4)⁻¹)) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        linarith
    _ = 2 ^ L * (Sf * Sg) := by
        rw [add_comm (1 : ℝ), hlen]
        field_simp

/-- `∂^a_X` commutes with multiplication by a coordinate `Vₖ`. -/
theorem pdXV_mulV {h : PhaseFn} (hh : Sm h) (k : Fin 3) (a : MI) :
    pdXV a 0 (mulV k h) = mulV k (pdXV a 0 h) := by
  rw [pdXV_eq (hh.mulV k), pdXV_eq hh]
  refine ddL_mulV hh k _ fun u hu ↦ ?_
  simp only [lst, List.mem_append, List.mem_replicate] at hu
  rcases hu with ((((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨h0, -⟩) | ⟨h0, -⟩) | ⟨h0, -⟩ <;>
    simp_all [eX]

/-- `Vₖ Σᵢ cᵢ Φᵢ` has `X`-derivatives of polynomial growth `⟨W⟩^{1 + 2(|a| + 2)}`. -/
theorem mulV_basis_bound (B : Background) {s : ℝ} (hs : 0 ≤ s) (c : Fin 5 → ℝ) (k : Fin 3)
    (X₀ : Vel 3) (a : MI) : ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 (mulV k fun Y W ↦ ∑ i, c i * B.basis i s Y W) Y W| ≤
        C * bracket W ^ (1 + 2 * (a.abs + 2)) := by
  have hsm : ∀ i, Sm (fun Y W ↦ c i * B.basis i s Y W) := fun i ↦
    (sm_basis B i s).smul (c i)
  have hS : Sm (fun Y W ↦ ∑ i, c i * B.basis i s Y W) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (sm_basis B i s)
  choose Cb hCb using fun i ↦ basis_bound_X B PMReg.bracketWeight i hs X₀ a
  refine ⟨∑ i, |c i| * |Cb i|, fun Y hY W ↦ ?_⟩
  have hJ := bracket_pos W
  have hJ1 := one_le_bracket W
  have hsi : ∀ i, pdXV a 0 (fun Y W ↦ c i * B.basis i s Y W) =
      fun Y W ↦ c i * pdXV a 0 (B.basis i s) Y W := by
    intro i
    have e : (fun Y W ↦ c i * B.basis i s Y W) = c i • B.basis i s := rfl
    rw [e, pdXV_eq ((sm_basis B i s).smul (c i)), pdXV_eq (sm_basis B i s),
      ddL_smul (sm_basis B i s)]
    rfl
  rw [pdXV_mulV hS k a, pdXV_finsum _ hsm a]
  simp only [mulV, hsi]
  rw [abs_mul, Finset.sum_mul]
  have hk : |W k| ≤ bracket W :=
    ((Real.norm_eq_abs (W k)).symm.le.trans (PiLp.norm_apply_le W k)).trans
      (norm_le_bracket W)
  calc |W k| * |∑ i, c i * pdXV a 0 (B.basis i s) Y W|
      ≤ bracket W * ∑ i, |c i| * (|Cb i| * bracket W ^ (2 * (a.abs + 2))) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        gcongr
        exact (hCb i Y hY W).trans (by gcongr; exact le_abs_self _)
    _ = ∑ i, |c i| * |Cb i| * bracket W ^ (1 + 2 * (a.abs + 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add, pow_one]; ring

end TrAux

namespace TrAux

open Background Background.FMAux PhaseCalc

/-- `∂_e V̊ = dVr e`: the spatial derivative of `V̊` at fixed `V`. -/
theorem hasFDerivAt_Vring (B : Background) (s : ℝ) (X V : Vel 3) :
    ∃ L : Vel 3 →L[ℝ] Vel 3, HasFDerivAt (fun Z ↦ B.Vring s Z V) L X ∧
      ∀ e, L e = dVr B s X V e := by
  have hC0 := (B.Cs_pos s X).ne'
  have hC := (B.differentiableAt_Cs_space s X).hasFDerivAt
  have hU := ((B.contDiff_Ubar.differentiable (by simp)) X).hasFDerivAt
  have h := ((hasFDerivAt_inv hC0).comp X hC).smul ((hasFDerivAt_const V X).sub hU)
  refine ⟨_, h, fun e ↦ ?_⟩
  have hg : fderiv ℝ (B.Cs s) X e = ⟪gradient (B.Cs s) X, e⟫ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, zero_sub,
    neg_apply, dVr, Vring, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_def]
  rw [hg]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul,
    Pi.sub_apply]
  field_simp
  ring

end TrAux

/-- The macroscopic fields `F_E(g)` of a phase-regular `g` are smooth. -/
theorem contDiff_FE' (B : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) : ContDiff ℝ ∞ (B.FE s g) := by
  have hc : ∀ i, ContDiff ℝ ∞ (fun Y ↦ pairV (g Y) (B.basis i s Y)) := fun i ↦
    (Background.FMAux.LDX_basis B PMReg.bracketWeight i hs hg).contDiff
  have e : B.FE s g = fun Y ↦
      ((pairV (g Y) (B.basis 1 s Y) / √kappa) • EuclideanSpace.single 0 (1 : ℝ) +
        (pairV (g Y) (B.basis 2 s Y) / √kappa) • EuclideanSpace.single 1 (1 : ℝ) +
        (pairV (g Y) (B.basis 3 s Y) / √kappa) • EuclideanSpace.single 2 (1 : ℝ),
      (√6 * pairV (g Y) (B.basis 4 s Y) + 3 * pairV (g Y) (B.basis 0 s Y)) / (3 * kappa),
      pairV (g Y) (B.basis 0 s Y) -
        (√6 * pairV (g Y) (B.basis 4 s Y) + 3 * pairV (g Y) (B.basis 0 s Y)) / (3 * kappa)) :=
    funext fun Y ↦ B.FE_eq_coords s g Y
      (fun j ↦ B.integrable_mul_basis_of_schwartz (hg.schwartzFn Y) j s Y)
  rw [e]
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact (((h1.div_const _).smul contDiff_const).add ((h2.div_const _).smul contDiff_const)).add
      ((h3.div_const _).smul contDiff_const)
  · exact ((contDiff_const.mul h4).add (contDiff_const.mul h0)).div_const _
  · exact h0.sub (((contDiff_const.mul h4).add (contDiff_const.mul h0)).div_const _)

namespace TrAux

open Background Background.FMAux PhaseCalc

/-- `Σₖ yₖ L eₖ = L y`. -/
theorem sum_coord_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vel 3 →L[ℝ] F) (y : Vel 3) :
    ∑ k : Fin 3, y k • L (EuclideanSpace.single k 1) = L y := by
  conv_rhs => rw [Background.vec_eq_sum y, map_sum]
  simp_rw [map_smul]

/-- `∂_{Xₖ} h = (dd (eX k) h)` as an `fderiv` at fixed `V`. -/
theorem dd_eX_eq {h : PhaseFn} (hh : Sm h) (k : Fin 3) (Y V : Vel 3) :
    dd (eX k) h Y V = fderiv ℝ (fun Z ↦ h Z V) Y (EuclideanSpace.single k 1) := by
  change fderiv ℝ (jt h) (Y, V) (eX k) = _
  rw [eX, fderiv_jt_apply hh, map_zero, add_zero]

/-- **Conservation form** of the free transport of the macroscopic part: for
`ψ = Σᵢ cᵢ pᵢ`, `∫ ∇_X(M₁^{1/2}P_M g)·V ψ(V̊) = Σₖ ∂ₖ ∫ M₁^{1/2}F_M(W) Vₖ ψ(V̊)
− ∫ M₁^{1/2}F_M(W) ∇ψ(V̊)·∂_V V̊`. -/
theorem tMom_cons (B : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) (c : Fin 5 → ℝ) (ψ : Vel 3 → ℝ)
    (hψ : ∀ w, ψ w = ∑ i, c i * refPoly i w)
    (hD : PolyGrowth fun V ↦ fderiv ℝ ψ (B.Vring s X V) (dVr B s X V V)) :
    tMom B s (B.projMacro s g) ψ X =
      ∑ k : Fin 3, fderiv ℝ (fun Y ↦ ∫ V, √(B.M1 s Y V) * B.FM s (B.FE s g) Y V *
        (V k * ψ (B.Vring s Y V))) X (EuclideanSpace.single k 1) -
      ∫ V, √(B.M1 s X V) * B.FM s (B.FE s g) X V *
        fderiv ℝ (fun w ↦ ψ w) (B.Vring s X V) (dVr B s X V V) := by
  set W := B.FE s g
  have hPM : ∀ Y V, B.projMacro s g Y V = B.FM s W Y V := fun Y V ↦
    (congrFun (congrFun (B.FM_FE s fun Y ↦ hg.schwartzFn Y) Y) V).symm
  have hPr : IsPhaseRegular η (B.projMacro s g) := PMReg.isPhaseRegular_projMacro' hg B hs
  have hψd : ContDiff ℝ ∞ ψ := by
    have e : ψ = fun w ↦ ∑ i, c i * refPoly i w := funext hψ
    rw [e]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_refPoly i)
  set Φ : PhaseFn := fun Y V ↦ ∑ i, c i * B.basis i s Y V with hΦdef
  have hΦ : ∀ Y V, Φ Y V = √(B.M1 s Y V) * ψ (B.Vring s Y V) := by
    intro Y V
    simp only [hΦdef, basis, hψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hΦS : Sm Φ := ContDiff.sum fun i _ ↦ contDiff_const.mul (sm_basis B i s)
  set h : Fin 3 → PhaseFn := fun k Y V ↦ B.projMacro s g Y V * mulV k Φ Y V with hhdef
  have hL : ∀ k, LDX (h k) := fun k ↦
    LDX_mul_poly hPr (hΦS.mulV k) 1 (mulV_basis_bound B hs c k)
  have hS : Sm (B.projMacro s g) := hPr.1
  -- the moments as parametric integrals
  have hIv : ∀ k, (fun Y ↦ ∫ V, √(B.M1 s Y V) * B.FM s W Y V * (V k * ψ (B.Vring s Y V))) =
      Iv (h k) := by
    intro k; funext Y
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [hhdef, mulV, hΦ, hPM]; ring
  have hder : ∀ k, fderiv ℝ (Iv (h k)) X (EuclideanSpace.single k 1) =
      ∫ V, fderiv ℝ (fun Z ↦ h k Z V) X (EuclideanSpace.single k 1) := by
    intro k
    rw [(hL k).fderiv_apply]
    simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [Iv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ dd_eX_eq (hL k).1 k X V)
  have hint : ∀ k, Integrable fun V ↦ fderiv ℝ (fun Z ↦ h k Z V) X
      (EuclideanSpace.single k 1) := by
    intro k
    have := ((hL k).dd k).integrable X
    exact this.congr (Filter.Eventually.of_forall fun V ↦ dd_eX_eq (hL k).1 k X V)
  -- the pointwise product rule
  set A : PhaseFn := fun Z V ↦ √(B.M1 s Z V) * B.projMacro s g Z V with hAdef
  have hAS : Sm A := (sm_sqrtM1 B s).mul hS
  have hpt : ∀ V, ∑ k : Fin 3, fderiv ℝ (fun Z ↦ h k Z V) X (EuclideanSpace.single k 1) =
      fderiv ℝ (fun Z ↦ A Z V) X V * ψ (B.Vring s X V) +
        √(B.M1 s X V) * B.FM s W X V * fderiv ℝ ψ (B.Vring s X V) (dVr B s X V V) := by
    intro V
    obtain ⟨Lv, hLv, hLve⟩ := hasFDerivAt_Vring B s X V
    have hA : HasFDerivAt (fun Z ↦ A Z V) (fderiv ℝ (fun Z ↦ A Z V) X) X :=
      ((hAS.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) X).hasFDerivAt
    have hψV := ((hψd.differentiable (by simp)) (B.Vring s X V)).hasFDerivAt.comp X hLv
    have hP := hA.mul hψV
    have he : ∀ k, (fun Z ↦ h k Z V) = fun Z ↦ V k * (A Z V * ψ (B.Vring s Z V)) := by
      intro k; funext Z
      simp only [hhdef, mulV, hΦ, hAdef]; ring
    simp_rw [he]
    have hk : ∀ k, fderiv ℝ (fun Z ↦ V k * (A Z V * ψ (B.Vring s Z V))) X
        (EuclideanSpace.single k 1) = V k • (A X V • ((fderiv ℝ ψ (B.Vring s X V)).comp Lv) +
          ψ (B.Vring s X V) • fderiv ℝ (fun Z ↦ A Z V) X) (EuclideanSpace.single k 1) := by
      intro k
      have hP' : HasFDerivAt (fun Z ↦ V k * (A Z V * ψ (B.Vring s Z V))) _ X :=
        hP.const_mul (V k)
      rw [hP'.fderiv]
      simp only [smul_apply, smul_eq_mul, Function.comp_def]
    simp_rw [hk]
    rw [sum_coord_mul]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, hLve, hAdef, hPM]
    ring
  -- integrate
  have hDint : Integrable fun V ↦ √(B.M1 s X V) * B.FM s W X V *
      fderiv ℝ ψ (B.Vring s X V) (dVr B s X V V) := integrable_FM_mul B s W X hD
  have htot : Integrable fun V ↦ ∑ k : Fin 3, fderiv ℝ (fun Z ↦ h k Z V) X
      (EuclideanSpace.single k 1) := integrable_finsetSum _ fun k _ ↦ hint k
  have hT : Integrable fun V ↦ fderiv ℝ (fun Z ↦ A Z V) X V * ψ (B.Vring s X V) := by
    have := htot.sub hDint
    refine this.congr (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [Pi.sub_apply, hpt]; ring
  simp_rw [hIv, hder]
  rw [← integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hpt]
  rw [integral_add hT hDint, add_sub_cancel_right]
  rfl

end TrAux

namespace TrAux

/-- `(L v)ᵢ = Σₖ vₖ (L eₖ)ᵢ`. -/
theorem clm_coord_vec (L : Vel 3 →L[ℝ] Vel 3) (v : Vel 3) (i : Fin 3) :
    L v i = ∑ k : Fin 3, v k * L (EuclideanSpace.single k 1) i := by
  rw [← sum_coord_mul L v]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

/-- `⟪a, b⟫ = Σₖ aₖ bₖ`. -/
theorem inner_coord (a b : Vel 3) : ⟪a, b⟫ = ∑ k : Fin 3, a k * b k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `(∇f)ₖ = ∂ₖ f`. -/
theorem gradient_coord (f : Vel 3 → ℝ) (X : Vel 3) (k : Fin 3) :
    gradient f X k = fderiv ℝ f X (EuclideanSpace.single k 1) := by
  have h := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient f X)
  rw [gradient, InnerProductSpace.toDual_symm_apply] at h
  rw [h]; simp; rfl

/-- The coordinate `F(·)ₖ` of a differentiable vector field. -/
theorem hasFDerivAt_coord {F : Vel 3 → Vel 3} {X : Vel 3} (h : DifferentiableAt ℝ F X)
    (k : Fin 3) : HasFDerivAt (fun Y ↦ F Y k)
      ((EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).comp (fderiv ℝ F X)) X :=
  (EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).hasFDerivAt.comp X h.hasFDerivAt

end TrAux

namespace TrAux

/-- The free transport of `M₁^{1/2}P_M g` against `1`. -/
theorem tMom_one (B : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) :
    tMom B s (B.projMacro s g) (fun _ ↦ 1) X = trOne B s (B.FE s g) X := by
  have hc := tMom_cons B hs hg X ![1, 0, 0, 0, 0] (fun _ ↦ 1)
    (fun w ↦ by simp [Fin.sum_univ_five, refPoly]) (by
      simp only [fderiv_const_apply, zero_apply]
      exact PolyGrowth.const 0)
  rw [hc]
  simp only [fderiv_const_apply, zero_apply, mul_zero,
    integral_zero, sub_zero, mul_one, gauss_one]
  set W := B.FE s g
  have hW := contDiff_FE' B hs hg
  have hWd : DifferentiableAt ℝ W X := (hW.differentiable (by simp)) X
  have hU : DifferentiableAt ℝ B.Ubar X := (B.contDiff_Ubar.differentiable (by simp)) X
  have hC := (B.differentiableAt_Cs_space s X).hasFDerivAt
  have hu : DifferentiableAt ℝ (fun Y ↦ (W Y).1) X := hWd.fst
  have hρ : DifferentiableAt ℝ (fun Y ↦ (W Y).2.1 + (W Y).2.2) X := hWd.snd.fst.add hWd.snd.snd
  have hd : ∀ k : Fin 3, fderiv ℝ (fun Y ↦ B.Ubar Y k * ((W Y).2.1 + (W Y).2.2) +
      B.Cs s Y * (W Y).1 k) X (EuclideanSpace.single k 1) =
      fderiv ℝ B.Ubar X (EuclideanSpace.single k 1) k * ((W X).2.1 + (W X).2.2) +
        B.Ubar X k * fderiv ℝ (fun Y ↦ (W Y).2.1 + (W Y).2.2) X (EuclideanSpace.single k 1) +
        (fderiv ℝ (B.Cs s) X (EuclideanSpace.single k 1) * (W X).1 k +
          B.Cs s X * fderiv ℝ (fun Y ↦ (W Y).1) X (EuclideanSpace.single k 1) k) := by
    intro k
    have h : HasFDerivAt (fun Y ↦ B.Ubar Y k * ((W Y).2.1 + (W Y).2.2) +
        B.Cs s Y * (W Y).1 k) _ X := ((hasFDerivAt_coord hU k).mul hρ.hasFDerivAt).add
      (hC.mul (hasFDerivAt_coord hu k))
    rw [h.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply]
    ring
  simp_rw [hd]
  simp only [trOne, div3, inner_coord, gradient_coord]
  rw [Implosion.LEsAux.fderiv_eq_sum (fderiv ℝ (fun Y ↦ (W Y).2.1 + (W Y).2.2) X) (B.Ubar X)]
  simp only [Fin.sum_univ_three]
  ring

end TrAux

namespace TrAux

/-- `fun v : Vel 3 ↦ L v` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_clm (L : Vel 3 →L[ℝ] Vel 3) : PolyGrowth fun v : Vel 3 ↦ L v :=
  ⟨L.continuous, ‖L‖, 1, fun v ↦ by
    rw [pow_one]
    exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v])
      (norm_nonneg _))⟩

/-- If `F` is continuous and grows at most polynomially in velocity, then the map `fun v ↦ F v j`
is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_coord {F : Vel 3 → Vel 3} (hF : PolyGrowth F) (j : Fin 3) :
    PolyGrowth fun v ↦ F v j := by
  obtain ⟨hc, C, k, h⟩ := hF
  exact ⟨(EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).continuous.comp hc, C, k, fun v ↦
    (PiLp.norm_apply_le (F v) j).trans (h v)⟩

/-- The map `fun V ↦ dVr B s X V V` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_dVr (B : Background) (s : ℝ) (X : Vel 3) :
    PolyGrowth fun V ↦ dVr B s X V V := by
  have e : (fun V ↦ dVr B s X V V) = fun V ↦
      (-(⟪gradient (B.Cs s) X, V⟫ * (B.Cs s X)⁻¹)) • B.Vring s X V -
        (B.Cs s X)⁻¹ • fderiv ℝ B.Ubar X V := by
    funext V; simp only [dVr, div_eq_mul_inv]
  rw [e]
  exact ((((PolyGrowth.const _).inner PolyGrowth.id).mul (PolyGrowth.const _)).neg.smul
    (Implosion.Background.polyGrowth_Vring_bs B s X)).sub ((PolyGrowth.const _).smul
        (polyGrowth_clm _))

/-- `∂(Y ↦ ∫ √M1 F_M(W) Vₖ V̊ⱼ)`, coordinates of a smooth `W`. -/
theorem tMom_vec (B : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) (j : Fin 3) :
    tMom B s (B.projMacro s g) (fun w ↦ w j) X = trVec B s (B.FE s g) X j := by
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have hc := tMom_cons B hs hg X (fun i ↦ if (i : ℕ) = (j : ℕ) + 1 then (√kappa)⁻¹ else 0)
    (fun w ↦ w j) (fun w ↦ by
      fin_cases j <;> simp [Fin.sum_univ_five, refPoly] <;> field_simp) (by
      have e : (fun V ↦ fderiv ℝ (fun w : Vel 3 ↦ w j) (B.Vring s X V) (dVr B s X V V)) =
          fun V ↦ dVr B s X V V j := by
        funext V
        rw [show (fun w : Vel 3 ↦ w j) = (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ) from rfl,
          ContinuousLinearMap.fderiv]
        rfl
      rw [e]; exact polyGrowth_coord (polyGrowth_dVr B s X) j)
  rw [hc]
  have ed : ∀ V, fderiv ℝ (fun w : Vel 3 ↦ w j) (B.Vring s X V) (dVr B s X V V) =
      dVr B s X V V j := by
    intro V
    rw [show (fun w : Vel 3 ↦ w j) = (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  simp only [ed, gauss_vec, gauss_dvec]
  set W := B.FE s g
  have hW := contDiff_FE' B hs hg
  have hWd : DifferentiableAt ℝ W X := (hW.differentiable (by simp)) X
  have hU : DifferentiableAt ℝ B.Ubar X := (B.contDiff_Ubar.differentiable (by simp)) X
  have hC := (B.differentiableAt_Cs_space s X).hasFDerivAt
  have hu : DifferentiableAt ℝ (fun Y ↦ (W Y).1) X := hWd.fst
  have hp : DifferentiableAt ℝ (fun Y ↦ (W Y).2.1) X := hWd.snd.fst
  have hd : ∀ k : Fin 3, fderiv ℝ (fun Y ↦ B.Ubar Y k * (W Y).1 j +
      if k = j then B.Cs s Y * (W Y).2.1 else 0) X (EuclideanSpace.single k 1) =
      fderiv ℝ B.Ubar X (EuclideanSpace.single k 1) k * (W X).1 j +
        B.Ubar X k * fderiv ℝ (fun Y ↦ (W Y).1) X (EuclideanSpace.single k 1) j +
        (if k = j then 1 else 0) * (fderiv ℝ (B.Cs s) X (EuclideanSpace.single k 1) *
          (W X).2.1 + B.Cs s X * fderiv ℝ (fun Y ↦ (W Y).2.1) X
            (EuclideanSpace.single k 1)) := by
    intro k
    have e : (fun Y ↦ B.Ubar Y k * (W Y).1 j + if k = j then B.Cs s Y * (W Y).2.1 else 0) =
        fun Y ↦ B.Ubar Y k * (W Y).1 j + (if k = j then 1 else 0) * (B.Cs s Y * (W Y).2.1) := by
      funext Y; split_ifs <;> ring
    have h : HasFDerivAt (fun Y ↦ B.Ubar Y k * (W Y).1 j +
        (if k = j then 1 else 0) * (B.Cs s Y * (W Y).2.1)) _ X :=
      ((hasFDerivAt_coord hU k).mul (hasFDerivAt_coord hu j)).add
        ((hC.mul hp.hasFDerivAt).const_mul _)
    rw [e, h.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply]
    ring
  simp_rw [hd]
  simp only [trVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div3, inner_coord,
    gradient_coord]
  rw [clm_coord_vec (fderiv ℝ (fun Y ↦ (W Y).1) X) (B.Ubar X),
    clm_coord_vec (fderiv ℝ B.Ubar X) (W X).1, clm_coord_vec (fderiv ℝ B.Ubar X) (B.Ubar X)]
  simp only [Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

end TrAux

namespace TrAux

/-- `fderiv ℝ (fun w : Vel 3 ↦ ‖w‖ ^ 2 / 3) v d` equals `2 / 3 * ⟪v, d⟫`. -/
theorem fderiv_normSq_third (v d : Vel 3) :
    fderiv ℝ (fun w : Vel 3 ↦ ‖w‖ ^ 2 / 3) v d = 2 / 3 * ⟪v, d⟫ := by
  have h : HasFDerivAt (fun w : Vel 3 ↦ ‖w‖ ^ 2 / 3) ((1 / 3 : ℝ) • (2 • innerSL ℝ v)) v := by
    have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul (1 / 3 : ℝ)
    have e : (fun w : Vel 3 ↦ ‖w‖ ^ 2 / 3) = fun w ↦ 1 / 3 * ‖w‖ ^ 2 := by
      funext w; ring
    rw [e]; exact h
  rw [h.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

/-- The free transport of `M₁^{1/2}P_M g` against `|V̊|²/3`. -/
theorem tMom_P (B : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) :
    tMom B s (B.projMacro s g) (fun w ↦ ‖w‖ ^ 2 / 3) X = trP B s (B.FE s g) X := by
  have hc := tMom_cons B hs hg X ![kappa⁻¹, 0, 0, 0, √6 / (3 * kappa)]
    (fun w ↦ ‖w‖ ^ 2 / 3) (fun w ↦ by
      simp only [refPoly, Fin.isValue, Fin.sum_univ_five, Matrix.cons_val_zero, mul_one,
        Matrix.cons_val_one, zero_mul, add_zero, Matrix.cons_val, ne_eq, Nat.ofNat_nonneg,
        sqrt_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true,
        div_mul_div_cancel₀']; unfold kappa; field_simp; ring) (by
      simp only [fderiv_normSq_third]
      exact (PolyGrowth.const _).mul ((Implosion.Background.polyGrowth_Vring_bs B s X).inner
          (polyGrowth_dVr B s X)))
  rw [hc]
  simp only [fderiv_normSq_third, gauss_P, gauss_dP]
  set W := B.FE s g
  have hW := contDiff_FE' B hs hg
  have hWd : DifferentiableAt ℝ W X := (hW.differentiable (by simp)) X
  have hU : DifferentiableAt ℝ B.Ubar X := (B.contDiff_Ubar.differentiable (by simp)) X
  have hC := (B.differentiableAt_Cs_space s X).hasFDerivAt
  have hu : DifferentiableAt ℝ (fun Y ↦ (W Y).1) X := hWd.fst
  have hp : DifferentiableAt ℝ (fun Y ↦ (W Y).2.1) X := hWd.snd.fst
  have hd : ∀ k : Fin 3, fderiv ℝ (fun Y ↦ B.Ubar Y k * (W Y).2.1 + B.Cs s Y * (W Y).1 k) X
      (EuclideanSpace.single k 1) =
      fderiv ℝ B.Ubar X (EuclideanSpace.single k 1) k * (W X).2.1 +
        B.Ubar X k * fderiv ℝ (fun Y ↦ (W Y).2.1) X (EuclideanSpace.single k 1) +
        (fderiv ℝ (B.Cs s) X (EuclideanSpace.single k 1) * (W X).1 k +
          B.Cs s X * fderiv ℝ (fun Y ↦ (W Y).1) X (EuclideanSpace.single k 1) k) := by
    intro k
    have h : HasFDerivAt (fun Y ↦ B.Ubar Y k * (W Y).2.1 + B.Cs s Y * (W Y).1 k) _ X :=
      ((hasFDerivAt_coord hU k).mul hp.hasFDerivAt).add (hC.mul (hasFDerivAt_coord hu k))
    rw [h.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply]
    ring
  simp_rw [hd]
  simp only [trP, div3, inner_coord, gradient_coord]
  simp_rw [clm_coord_vec (fderiv ℝ B.Ubar X) (B.Ubar X)]
  rw [Implosion.LEsAux.fderiv_eq_sum (fderiv ℝ (fun Y ↦ (W Y).2.1) X) (B.Ubar X)]
  have hC0 := (B.Cs_pos s X).ne'
  simp only [Fin.sum_univ_three]
  field_simp
  ring

end TrAux

end KineticTheory.Landau.Implosion.MacroId
