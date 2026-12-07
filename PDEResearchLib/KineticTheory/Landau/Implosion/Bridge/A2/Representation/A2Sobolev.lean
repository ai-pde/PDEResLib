import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Main
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.TimeDependent
import PDEResearchLib.KineticTheory.Landau.Implosion.SliceEmbedding

/-!
# Representation of part B's spaces, step 1: a local Sobolev bound in `X^{2k}_η`

Part of the construction of `A₂` (`exists_bridgeA2`, BCGJVY (9.4)). Part B's spaces
`X^n_{ℂ,η}` (`XC p n`) are abstract completions of the radial test fields. To realize their
elements as smooth functions we bound point values of derivatives of test fields by the
`X^{2k}_η` norm, locally uniformly in `X`:

* `iw_le_xNormSq`: `∫ ⟨X⟩^{2j+η} |∇ʲW|² ≲ ‖W‖²_{X^{2k}_η}` for `j < 2k` (part B's weighted
  elliptic estimates `Iw_le_ladder_all`, Lemma 4.5 `xNestedness`, `φ₁ ≍ ⟨X⟩`);
* `enorm_iteratedFDeriv_apply_le_cube`: the elementary Sobolev bound on the unit cube at `X₀`
  (`Toolkit/Sobolev/Euclidean/PointwiseBound.lean`):
  `|∂ᵢW(X₀)| ≤ Σ_{T ⊆ {0,1,2}} ∫_{[0,1]³} |∇^{|T|+|i|}W(X₀ + y)| dy`;
* `norm_iteratedFDeriv_apply_le_ofRad`: for `‖X₀‖ ≤ R` and `|i| + 4 ≤ 2k`,
  `|∂ᵢW(X₀)| ≤ C_R ‖W‖_{X^{2k}_{ℂ,η}}`.

Here `∂ᵢW(X) = D^j W(X)(e_{i 0}, …, e_{i (j-1)})` for `i : Fin j → Fin 3`.
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_const_mul_bracket_rpow)
open MeasureTheory Real Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability
open KineticTheory.Landau.Implosion.SliceEmb (seE seE_single seE_apply norm_seE_le)

/-- The tuple `(e_{i 0}, …, e_{i (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single ((i : Fin _ → Fin 3) l) (1 : ℝ)

/-! ### Weighted derivative norms against `X^{2k}_η` -/

section Iw

variable {P : ImplodingProfile} {χ : R3 → ℝ}

/-- `∫ ⟨X⟩^{2j+η} |∇ʲW|² ≲ ‖W‖²_{X^{2k}_η}` for radial test fields and `j < 2k`. -/
theorem iw_le_xNormSq (w : Phi1Weight P χ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest, ∀ j, j < 2 * k →
      Iw 1 η j (W : R3 → St5) ≤ C * xNormSq w.field η ϖ (2 * k) W := by
  rcases k with _ | k
  · exact ⟨0, le_rfl, fun W j hj => absurd hj (by omega)⟩
  obtain ⟨CI, hCI0, hI⟩ := Iw_le_ladder_all η k
  obtain ⟨CN, hCN0, hN⟩ := xNestedness (w.par η ϖ hϖ) (w.par η ϖ hϖ) rfl w.comparable
    (n := 2 * (k + 1)) (m := 2 * k + 1) (by omega) le_rfl
  obtain ⟨c, K, hc, hcK⟩ := w.comparable
  have hcn : 0 < c ^ (2 * (2 * k + 1)) := pow_pos hc _
  refine ⟨CI * ((c ^ (2 * (2 * k + 1)))⁻¹ + ϖ⁻¹) * CN, by positivity, fun W j hj => ?_⟩
  have hW : IsTestField (W : R3 → St5) := ⟨W.2.1, W.2.2.1⟩
  have h1 := hI W hW j (by omega)
  have h2 := hN W
  have hs := xNormSq_succ_eq w.field η ϖ (2 * k) (W : R3 → St5)
  have hl := ladN_le_top w.contDiff_field'.continuous hc (fun X => (hcK X).1) η (2 * k + 1)
    hW.1 hW.2
  have hl0 := ladN_nonneg η (W : R3 → St5) 0
  have hl1 := ladN_nonneg η (W : R3 → St5) (2 * k + 1)
  change xNormSq w.field η ϖ (2 * k + 1) W ≤ CN * xNormSq w.field η ϖ (2 * (k + 1)) W at h2
  have h3 : ladN η (W : R3 → St5) (2 * k + 1) + ladN η W 0 ≤
      ((c ^ (2 * (2 * k + 1)))⁻¹ + ϖ⁻¹) * xNormSq w.field η ϖ (2 * k + 1) W := by
    rw [hs, add_mul]
    have e1 : ladN η (W : R3 → St5) (2 * k + 1) ≤ (c ^ (2 * (2 * k + 1)))⁻¹ *
        ∫ X, w.field X ^ (2 * (2 * k + 1)) * bracket X ^ η * ladD (W : R3 → St5) (2 * k + 1) X := by
      rw [le_inv_mul_iff₀ hcn]; exact hl
    have hT : 0 ≤ ∫ X, w.field X ^ (2 * (2 * k + 1)) * bracket X ^ η *
        ladD (W : R3 → St5) (2 * k + 1) X := le_trans (by positivity) hl
    have e2 : ladN η (W : R3 → St5) 0 = ϖ⁻¹ * (ϖ * ladN η W 0) := by field_simp
    have e3 : 0 ≤ (c ^ (2 * (2 * k + 1)))⁻¹ * (ϖ * ladN η W 0) := by positivity
    have e4 : 0 ≤ ϖ⁻¹ * ∫ X, w.field X ^ (2 * (2 * k + 1)) * bracket X ^ η *
        ladD (W : R3 → St5) (2 * k + 1) X := by positivity
    linarith
  have hx0 : 0 ≤ xNormSq w.field η ϖ (2 * k + 1) W := by
    rw [hs]; exact add_nonneg (le_trans (by positivity) hl) (by positivity)
  calc Iw 1 η j (W : R3 → St5) ≤ CI * (ladN η W (2 * k + 1) + ladN η W 0) := h1
    _ ≤ CI * (((c ^ (2 * (2 * k + 1)))⁻¹ + ϖ⁻¹) * xNormSq w.field η ϖ (2 * k + 1) W) :=
        mul_le_mul_of_nonneg_left h3 hCI0
    _ ≤ CI * (((c ^ (2 * (2 * k + 1)))⁻¹ + ϖ⁻¹) * (CN * xNormSq w.field η ϖ (2 * (k + 1)) W)) := by
        gcongr
    _ = _ := by ring

end Iw

/-! ### The Sobolev bound on the unit cube -/

section Cube

/-- The coordinate vectors `eᵢ` of a multi-index, as a list. -/
def basisList {j : ℕ} (i : Fin j → Fin 3) : List R3 :=
  List.ofFn fun l => EuclideanSpace.single (i l) (1 : ℝ)

/-- If `∀ v ∈ l, ‖v‖ ≤ 1`, then the norm of `l.get k` is bounded above by `1`. -/
theorem norm_list_get_le_one {l : List R3} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (k : Fin l.length) :
    ‖l.get k‖ ≤ 1 :=
  hl _ (List.get_mem l k)

/-- A value `D^n W(x)(v₁, …, vₙ)` on unit vectors is bounded by `‖D^n W(x)‖`. -/
theorem norm_iteratedFDeriv_apply_le {W : R3 → St5} {n : ℕ} {v : Fin n → R3}
    (hv : ∀ k, ‖v k‖ ≤ 1) (x : R3) :
    ‖iteratedFDeriv ℝ n W x v‖ ≤ ‖iteratedFDeriv ℝ n W x‖ := by
  refine ((iteratedFDeriv ℝ n W x).le_opNorm _).trans ?_
  calc ‖iteratedFDeriv ℝ n W x‖ * ∏ k, ‖v k‖
      ≤ ‖iteratedFDeriv ℝ n W x‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun k _ => norm_nonneg _) fun k _ => hv k
    _ = _ := mul_one _

/-- The norm of `(EuclideanSpace.single a (1 : ℝ) : R3)` is bounded above by `1`. -/
theorem norm_single_le_one (a : Fin 3) : ‖(EuclideanSpace.single a (1 : ℝ) : R3)‖ ≤ 1 := by
  simp

/-- **The Sobolev bound on the unit cube**: for a smooth `W`, a multi-index `i` and `X₀`,
`|∂ᵢW(X₀)| ≤ Σ_{T ⊆ {0,1,2}} ∫_{[0,1]³} ‖D^{|T|+|i|}W(X₀ + y)‖ dy`. -/
theorem enorm_iteratedFDeriv_apply_le_cube {W : R3 → St5} (hW : ContDiff ℝ ∞ W) {j : ℕ}
    (i : Fin j → Fin 3) (X₀ : R3) :
    ‖iteratedFDeriv ℝ j W X₀ 𝐞[i]‖ₑ ≤ ∑ T : Finset (Fin 3), ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1,
      ‖iteratedFDeriv ℝ (T.card + j) W (X₀ + seE y)‖ₑ := by
  set e : Fin j → R3 := fun l => EuclideanSpace.single (i l) (1 : ℝ)
  set G : R3 → St5 := fun x => iteratedFDeriv ℝ j W x 𝐞[i] with hG
  have hGe : G = fun x => iteratedFDeriv ℝ j W x e := rfl
  have hGs : ContDiff ℝ ∞ G := by
    rw [hGe]; exact PDEResLib.contDiff_iteratedFDeriv_apply hW j e
  set v₀ : St5 := G X₀
  set L : St5 →L[ℝ] ℝ := innerSL ℝ v₀
  set u : (Fin 3 → ℝ) → ℝ := fun y => L (G (X₀ + seE y)) with hu
  have hGa : ContDiff ℝ ∞ fun x => G (X₀ + x) := hGs.comp (contDiff_const.add contDiff_id)
  have hGa' : ContDiff ℝ ∞ fun y => G (X₀ + seE y) := hGa.comp seE.contDiff
  have hus : ContDiff ℝ ∞ u := L.contDiff.comp hGa'
  have hcube := PDEResLib.enorm_le_sum_setLIntegral_Icc_iteratedFDeriv hus 0
  rw [zero_add] at hcube
  -- the mixed derivatives of `u`
  have hpd : ∀ (T : Finset (Fin 3)) (y : Fin 3 → ℝ),
      ‖iteratedFDeriv ℝ T.card u y (fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ))‖ₑ ≤
        ‖v₀‖ₑ * ‖iteratedFDeriv ℝ (T.card + j) W (X₀ + seE y)‖ₑ := by
    intro T y
    set eT : Fin T.card → Fin 3 → ℝ := fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ)
    have e1 : iteratedFDeriv ℝ T.card u y eT =
        L (iteratedFDeriv ℝ (T.card + j) W (X₀ + seE y) (Fin.append (fun k => seE (eT k)) e)) := by
      rw [show u = L ∘ fun y => G (X₀ + seE y) from rfl,
        L.iteratedFDeriv_comp_left hGa'.contDiffAt (by exact_mod_cast le_top),
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        show (fun y => G (X₀ + seE y)) = (fun x => G (X₀ + x)) ∘ seE from rfl,
        seE.iteratedFDeriv_comp_right hGa y (by exact_mod_cast le_top),
        ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
        hGe, PDEResLib.iteratedFDeriv_iteratedFDeriv_apply (hW.contDiffAt.of_le (mod_cast le_top))]
    have hl : ∀ k, ‖Fin.append (fun k => seE (eT k)) e k‖ ≤ 1 := by
      intro k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [Fin.append_left]; simp only [eT]; rw [seE_single]; exact norm_single_le_one _
      · rw [Fin.append_right]; exact norm_single_le_one _
    have h1 := norm_iteratedFDeriv_apply_le (W := W) hl (X₀ + seE y)
    rw [e1, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ((L.le_opNorm _).trans ?_)
    exact mul_le_mul (innerSL_apply_norm ℝ v₀).le h1 (norm_nonneg _) (norm_nonneg _)
  have hu0 : u 0 = ‖v₀‖ ^ 2 := by
    simp only [hu, map_zero, add_zero, L, innerSL_apply_apply, v₀]
    exact real_inner_self_eq_norm_sq _
  rw [hu0] at hcube
  have hsum : ‖(‖v₀‖ ^ 2 : ℝ)‖ₑ ≤ ‖v₀‖ₑ * ∑ T : Finset (Fin 3), ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1,
      ‖iteratedFDeriv ℝ (T.card + j) W (X₀ + seE y)‖ₑ := by
    refine hcube.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    exact lintegral_mono fun y => hpd T y
  by_cases h0 : v₀ = 0
  · change ‖G X₀‖ₑ ≤ _
    rw [show G X₀ = v₀ from rfl, h0, enorm_zero]; exact zero_le
  have hv : ‖(‖v₀‖ ^ 2 : ℝ)‖ₑ = ‖v₀‖ₑ * ‖v₀‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Real.norm_of_nonneg (by positivity), sq]
  rw [hv] at hsum
  have hne : ‖v₀‖ₑ ≠ 0 := by simpa using h0
  exact (ENNReal.mul_le_mul_iff_right hne enorm_ne_top).1 hsum

/-- From the cube to the whole space with a weight `⟨X⟩^b`, for `‖X₀‖ ≤ R`. -/
theorem lintegral_cube_le {g : R3 → ℝ} (hg : Continuous g) {X₀ : R3} {R : ℝ} (hX : ‖X₀‖ ≤ R)
    {b c : ℝ} (hc : ∀ X : R3, ‖X‖ ≤ R + 2 → 1 ≤ c * bracket X ^ b) :
    ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ‖g (X₀ + seE y)‖ₑ ≤
      (ENNReal.ofReal c * ∫⁻ X, ENNReal.ofReal (bracket X ^ b * g X ^ 2)) ^ (1 / 2 : ℝ) := by
  have hm : Measurable fun y : Fin 3 → ℝ => ‖g (X₀ + seE y)‖ₑ :=
    (hg.comp (continuous_const.add seE.continuous)).measurable.enorm
  have hvol : (volume.restrict (Icc (0 : Fin 3 → ℝ) 1)) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, ← zero_add (1 : Fin 3 → ℝ), PDEResLib.volume_Icc_add_one]
  refine (PDEResLib.lintegral_le_sqrt_lintegral_sq hvol hm.aemeasurable).trans ?_
  gcongr
  have hF : Measurable fun X : R3 => ENNReal.ofReal (bracket X ^ b * g X ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_bracket_rpow b).mul (hg.pow 2)).measurable)
  calc ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ‖g (X₀ + seE y)‖ₑ ^ 2
      ≤ ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1, ENNReal.ofReal c *
          ENNReal.ofReal (bracket (X₀ + seE y) ^ b * g (X₀ + seE y) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
        have hn : ‖X₀ + seE y‖ ≤ R + 2 := (norm_add_le _ _).trans (by linarith [norm_seE_le hy])
        have h1 := hc _ hn
        have hj : 0 ≤ bracket (X₀ + seE y) ^ b := (Real.rpow_pos_of_pos (bracket_pos _) _).le
        have hc0 : 0 ≤ c := by
          by_contra hneg
          push Not at hneg
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hj]
        rw [← ENNReal.ofReal_mul hc0, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, sq_abs]
        have hg2 := sq_nonneg (g (X₀ + seE y))
        nlinarith
    _ ≤ ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (bracket (X₀ + seE y) ^ b * g (X₀ + seE y) ^ 2) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * ∫⁻ X, ENNReal.ofReal (bracket X ^ b * g X ^ 2) := by
        rw [lintegral_const_mul (ENNReal.ofReal c)
          (f := fun y => ENNReal.ofReal (bracket (X₀ + seE y) ^ b * g (X₀ + seE y) ^ 2))
          (hF.comp (by fun_prop : Measurable fun y : Fin 3 → ℝ => X₀ + seE y))]
        congr 1
        have hpres : MeasurePreserving (fun y : Fin 3 → ℝ => (seE y : R3)) :=
          PiLp.volume_preserving_toLp (ι := Fin 3)
        rw [hpres.lintegral_comp (f := fun X => ENNReal.ofReal (bracket (X₀ + X) ^ b *
          g (X₀ + X) ^ 2)) (hF.comp (measurable_const.add measurable_id))]
        exact lintegral_add_left_eq_self (fun X => ENNReal.ofReal (bracket X ^ b * g X ^ 2)) X₀

/-- `∫ ⟨X⟩^{2n+η} ‖DⁿW‖² ≤ 9ⁿ Iₙ` (`Iw`, sum over coordinate derivatives). -/
theorem lintegral_iteratedFDeriv_le_iw {W : R3 → St5} (hW : IsTestField W) (η : ℝ) (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ (2 * (n : ℝ) + η) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) ≤
      ENNReal.ofReal (9 ^ n * Iw 1 η n W) := by
  have hi : Integrable fun X => 9 ^ n * (bracket X ^ (2 * (n : ℝ) * 1 + η) * gradSq n W X) :=
    (integrable_bracket_gradSq hW _ n).const_mul _
  rw [Iw, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun X => mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (gradSq_nonneg _ _ _)))]
  refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
  have h := norm_iteratedFDeriv_sq_le_gradSq n W X
  have hj : 0 ≤ bracket X ^ (2 * (n : ℝ) + η) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  rw [mul_one]
  calc bracket X ^ (2 * (n : ℝ) + η) * ‖iteratedFDeriv ℝ n W X‖ ^ 2
      ≤ bracket X ^ (2 * (n : ℝ) + η) * (9 ^ n * gradSq n W X) := mul_le_mul_of_nonneg_left h hj
    _ = _ := by ring

end Cube

/-! ### The local pointwise bound in `X^{2k}_{ℂ,η}` -/

section Pointwise

variable {P : ImplodingProfile} {χ : R3 → ℝ}

/-- **The local Sobolev bound in `X^{2k}_{ℂ,η}`**: for `‖X₀‖ ≤ R` and `|i| + 4 ≤ 2k`,
`|∂ᵢW(X₀)| ≤ C ‖W‖_{X^{2k}_{ℂ,η}}` on radial test fields. -/
theorem norm_iteratedFDeriv_apply_le_ofRad (w : Phi1Weight P χ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) (k : ℕ)
    {R : ℝ} (hR : 0 ≤ R) (j : ℕ) (hj : j + 4 ≤ 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : radialTest) (i : Fin j → Fin 3) (X₀ : R3), ‖X₀‖ ≤ R →
      ‖iteratedFDeriv ℝ j (W : R3 → St5) X₀ 𝐞[i]‖ ≤
        C * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖ := by
  obtain ⟨CI, hCI0, hI⟩ := iw_le_xNormSq w η hϖ k
  set A : ℝ := (R + 3) ^ |η| * 9 ^ (j + 3) * CI
  have hA : 0 ≤ A := by positivity
  refine ⟨8 * √A, by positivity, fun W i X₀ hX => ?_⟩
  have hW : IsTestField (W : R3 → St5) := ⟨W.2.1, W.2.2.1⟩
  set N := ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖
  have hN : N ^ 2 = xNormSq w.field η ϖ (2 * k) W := norm_ofRad_sq W
  have hterm : ∀ T : Finset (Fin 3), ∫⁻ y in Icc (0 : Fin 3 → ℝ) 1,
      ‖iteratedFDeriv ℝ (T.card + j) (W : R3 → St5) (X₀ + seE y)‖ₑ ≤
        ENNReal.ofReal (√A * N) := by
    intro T
    set n := T.card + j
    have hn3 : n ≤ j + 3 := by
      have := Finset.card_le_univ T; simp only [Fintype.card_fin] at this
      simp only [n]; omega
    have hcont : Continuous fun X => ‖iteratedFDeriv ℝ n (W : R3 → St5) X‖ :=
      (hW.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have h1 := lintegral_cube_le hcont hX (fun X hX' => one_le_const_mul_bracket_rpow hR η n hX')
    refine (le_of_eq_of_le (by simp only [enorm_norm]) h1).trans ?_
    have h2 := lintegral_iteratedFDeriv_le_iw hW η n
    have h3 := hI W n (by omega)
    have h9 : (9 : ℝ) ^ n ≤ 9 ^ (j + 3) := pow_le_pow_right₀ (by norm_num) hn3
    have hIw0 : 0 ≤ Iw 1 η n (W : R3 → St5) := Iw_nonneg _ _ _ _
    have hle : ENNReal.ofReal ((R + 3) ^ |η|) *
        ∫⁻ X, ENNReal.ofReal (bracket X ^ (2 * (n : ℝ) + η) *
          ‖iteratedFDeriv ℝ n (W : R3 → St5) X‖ ^ 2) ≤ ENNReal.ofReal ((√A * N) ^ 2) := by
      refine (mul_le_mul_of_nonneg_left h2 zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by linarith) _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, Real.sq_sqrt hA, hN]
      have hp : 0 ≤ (R + 3) ^ |η| := (Real.rpow_pos_of_pos (by linarith) _).le
      calc (R + 3) ^ |η| * (9 ^ n * Iw 1 η n (W : R3 → St5))
          ≤ (R + 3) ^ |η| * (9 ^ (j + 3) * (CI * xNormSq w.field η ϖ (2 * k) W)) := by
            gcongr
        _ = _ := by ring
    refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
  have hb := enorm_iteratedFDeriv_apply_le_cube hW.1 i X₀
  have hsum : ‖iteratedFDeriv ℝ j (W : R3 → St5) X₀ 𝐞[i]‖ₑ ≤ ENNReal.ofReal (8 * (√A * N)) := by
    refine hb.trans ((Finset.sum_le_sum fun T _ => hterm T).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [← ofReal_norm] at hsum
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
  linarith

end Pointwise

end KineticTheory.Landau.Implosion.A2
