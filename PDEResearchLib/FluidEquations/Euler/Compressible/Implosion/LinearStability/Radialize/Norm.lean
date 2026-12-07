import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Radialize.Average
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.K5Bridge
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The rotation average is bounded in `Hᵏ_w` for radial weights

For a radial weight `w` (`w(X)` depends only on `|X|`, e.g. `⟨X⟩^η`), the rotation average `Π`
(`avgR`) satisfies `‖ΠW‖²_{Hᵏ_w} ≤ 625 · 9ᵏ ‖W‖²_{Hᵏ_w}` on test fields (`hkNormSq_avgR_le`).

Proof: `∂ᵈ(Q·W)(X) = ρ(Q) DʲW(Q⁻¹X)(Q⁻¹e_{d₁}, …)` expands (multilinearity, entries of `Q⁻¹` in
`[−1, 1]`) into `Σ_r ±∂ʳW(Q⁻¹X)` (`norm_iteratedFDeriv_rotF_apply_le`, with `‖ρ(Q)‖ ≤ 25`);
Jensen's inequality for the probability measure `dQ` gives
`|∂ᵈΠW(X)|² ≤ C ∫ Σ_r |∂ʳW(Q⁻¹X)|² dQ` (`sq_norm_iteratedFDeriv_avgR_apply_le`); integrate against
`w dX`, swap the integrals (Fubini) and change variables `X ↦ Q⁻¹X` (`integral_integral_rot`).
Here `∂ᵈ W X = Dʲ W X (e_{d 0}, …, e_{d (j-1)})`, and `w` is any continuous radial weight.
-/

open MeasureTheory Set TopologicalSpace
open PDEResLib (ContinuousWeight)
open HyperbolicEquations (hkNormSq)
open scoped ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

/-- The tuple `(e_{d 0}, …, e_{d (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" d "]" => fun l => EuclideanSpace.single ((d : Fin _ → Fin 3) l) (1 : ℝ)

variable {W : R3 → St5}

/-! ### Pointwise bounds -/

/-- If `∀ x, ‖A x‖ = ‖x‖`, then the absolute value of `A (e3 a) b` is bounded above by `1`. -/
theorem abs_apply_rot_le (A : R3 →L[ℝ] R3) (hA : ∀ x, ‖A x‖ = ‖x‖) (a b : Fin 3) :
    |A (e3 a) b| ≤ 1 := by
  have h := PiLp.norm_apply_le (A (e3 a)) b
  rw [hA, Real.norm_eq_abs] at h
  simpa [e3] using h

/-- The norm of `rhoA (g : R3 →L[ℝ] R3)` is bounded above by `25`. -/
theorem norm_rhoA_le (g : Rot) : ‖rhoA (g : R3 →L[ℝ] R3)‖ ≤ 25 := by
  refine (norm_matOf_le _).trans ?_
  have h : ∀ i j, |rhoMat (g : R3 →L[ℝ] R3) i j| ≤ 1 := by
    intro i j
    unfold rhoMat
    split_ifs
    · exact abs_apply_rot_le _ (norm_rot_apply g) _ _
    all_goals simp
  calc ∑ i, ∑ j, |rhoMat (g : R3 →L[ℝ] R3) i j| ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 25 := by norm_num

/-- If `W` is of differentiability order `j`, then `iteratedFDeriv ℝ j (rotF A W) X 𝐞[d]` equals
`rhoA A (iteratedFDeriv ℝ j W (star A X) (fun l => star A (e3 (d l))))`. -/
theorem iteratedFDeriv_rotF_apply {j : ℕ} (hW : ContDiff ℝ j W) (A : R3 →L[ℝ] R3)
    (d : Fin j → Fin 3) (X : R3) : iteratedFDeriv ℝ j (rotF A W) X 𝐞[d] =
      rhoA A (iteratedFDeriv ℝ j W (star A X) (fun l => star A (e3 (d l)))) := by
  set B : R3 →L[ℝ] R3 := star A
  have e : rotF A W = ((rhoA A).restrictScalars ℝ) ∘ (W ∘ B) := rfl
  have hc : ContDiff ℝ j (W ∘ B) := hW.comp B.contDiff
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_left _ hc.contDiffAt le_rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hW X le_rfl]
  rfl

/-- `x` expands as the sum `∑ m : Fin 3, x m • e3 m`. -/
theorem eq_sum_e3 (x : R3) : x = ∑ m : Fin 3, x m • e3 m := by
  simpa using clm_apply_eq_sum (ContinuousLinearMap.id ℝ R3) x

/-- `|∂ᵈ(Q·W)(X)| ≤ 25 Σ_r |∂ʳW(Q⁻¹X)|`. -/
theorem norm_iteratedFDeriv_rotF_apply_le {j : ℕ} (hW : ContDiff ℝ j W) (g : Rot)
    (d : Fin j → Fin 3) (X : R3) : ‖iteratedFDeriv ℝ j (rotF (g : R3 →L[ℝ] R3) W) X 𝐞[d]‖ ≤
      25 * ∑ r : Fin j → Fin 3, ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖ := by
  rw [iteratedFDeriv_rotF_apply hW]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (norm_rhoA_le g) ?_ (norm_nonneg _) (by norm_num))
  set A := star (g : R3 →L[ℝ] R3)
  have hA : ∀ x, ‖A x‖ = ‖x‖ := norm_star_rot_apply g
  set D := iteratedFDeriv ℝ j W (A X)
  have hexp : (fun l => A (e3 (d l))) = fun l => ∑ m : Fin 3, A (e3 (d l)) m • e3 m :=
    funext fun l => eq_sum_e3 _
  rw [hexp, D.map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [D.map_smul_univ (fun l => A (e3 (d l)) (r l)) (fun l => e3 (r l)), norm_smul]
  have hc : ‖∏ l, A (e3 (d l)) (r l)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ => by
      rw [Real.norm_eq_abs]; exact abs_apply_rot_le A hA _ _
  calc ‖∏ l, A (e3 (d l)) (r l)‖ * ‖D fun l => e3 (r l)‖ ≤ 1 * ‖D fun l => e3 (r l)‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j W (A X) 𝐞[r]‖ := by rw [one_mul]

/-- If `W` is smooth, then `fun g : Rot => iteratedFDeriv ℝ n (rotF (g : R3 →L[ℝ] R3) W) X` is
continuous. -/
theorem continuous_iteratedFDeriv_rotF (hW : ContDiff ℝ ∞ W) (n : ℕ) (X : R3) :
    Continuous fun g : Rot => iteratedFDeriv ℝ n (rotF (g : R3 →L[ℝ] R3) W) X := by
  have h := CompactParam.iteratedFDeriv_slice (contDiff_rotF hW) n X
  simp only at h
  simp only [h]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => ContinuousLinearMap.inl ℝ R3 (R3 →L[ℝ] R3))).continuous.comp
      (CompactParam.continuous_comp continuous_subtype_val
        (Ψ := iteratedFDeriv ℝ n fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1)
        ((contDiff_rotF hW).continuous_iteratedFDeriv (by exact_mod_cast le_top)) X)

/-- If `W` is smooth, then `iteratedFDeriv ℝ j (avgR W) X 𝐞[d]` is the integral `∫ g : Rot,
iteratedFDeriv ℝ j (rotF (g : R3 →L[ℝ] R3) W) X 𝐞[d] ∂haarRot`. -/
theorem iteratedFDeriv_avgR_apply (hW : ContDiff ℝ ∞ W) {j : ℕ} (d : Fin j → Fin 3) (X : R3) :
    iteratedFDeriv ℝ j (avgR W) X 𝐞[d] =
      ∫ g : Rot, iteratedFDeriv ℝ j (rotF (g : R3 →L[ℝ] R3) W) X 𝐞[d] ∂haarRot := by
  rw [iteratedFDeriv_avgR hW, ContinuousMultilinearMap.integral_apply
    (CompactParam.integrable_of_continuous (continuous_iteratedFDeriv_rotF hW j X))]

/-- If `W` is smooth, then `fun g : Rot => iteratedFDeriv ℝ j (rotF (g : R3 →L[ℝ] R3) W) X 𝐞[d]`
is continuous. -/
theorem continuous_iteratedFDeriv_rotF_apply (hW : ContDiff ℝ ∞ W) {j : ℕ} (d : Fin j → Fin 3)
    (X : R3) :
    Continuous fun g : Rot => iteratedFDeriv ℝ j (rotF (g : R3 →L[ℝ] R3) W) X 𝐞[d] :=
  (continuous_eval_const _).comp (continuous_iteratedFDeriv_rotF hW j X)

/-- **Jensen**: `|∂ᵈΠW(X)|² ≤ 625 · 3ʲ ∫ Σ_r |∂ʳW(Q⁻¹X)|² dQ`. -/
theorem sq_norm_iteratedFDeriv_avgR_apply_le (hW : ContDiff ℝ ∞ W) {j : ℕ} (d : Fin j → Fin 3)
    (X : R3) :
    ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2 ≤ 625 * 3 ^ j * ∫ g : Rot,
      ∑ r : Fin j → Fin 3, ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖ ^ 2 ∂haarRot := by
  set f : Rot → ℝ := fun g => ‖iteratedFDeriv ℝ j (rotF (g : R3 →L[ℝ] R3) W) X 𝐞[d]‖
  have hf : Continuous f := (continuous_iteratedFDeriv_rotF_apply hW d X).norm
  have hi : Integrable f haarRot := CompactParam.integrable_of_continuous hf
  have hi2 : Integrable (fun g => f g ^ 2) haarRot :=
    CompactParam.integrable_of_continuous (hf.pow 2)
  have hr : ∀ r : Fin j → Fin 3, Continuous fun g : Rot =>
      ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖ ^ 2 := fun r =>
    (((PDEResLib.contDiff_iteratedFDeriv_apply hW j 𝐞[r]).continuous.comp
      ((continuous_star_R3.comp continuous_subtype_val).clm_apply continuous_const)).norm).pow 2
  have h1 : ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2 ≤ (∫ g, f g ∂haarRot) ^ 2 := by
    rw [iteratedFDeriv_avgR_apply hW]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
  have h2 : (∫ g, f g ∂haarRot) ^ 2 ≤ ∫ g, f g ^ 2 ∂haarRot :=
    (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun g => norm_nonneg _) hi hi2
  have h3 : ∀ g, f g ^ 2 ≤ 625 * 3 ^ j *
      ∑ r : Fin j → Fin 3, ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖ ^ 2 := fun g => by
    have hb := norm_iteratedFDeriv_rotF_apply_le (contDiff_infty.1 hW j) g d X
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun r : Fin j → Fin 3 => ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hs
    push_cast at hs
    calc f g ^ 2 ≤ (25 * ∑ r : Fin j → Fin 3,
          ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = 625 * (∑ r : Fin j → Fin 3,
          ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖) ^ 2 := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by norm_num)
  calc ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2 ≤ ∫ g, f g ^ 2 ∂haarRot := h1.trans h2
    _ ≤ ∫ g, 625 * 3 ^ j * ∑ r : Fin j → Fin 3,
          ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖ ^ 2 ∂haarRot :=
        integral_mono hi2 (CompactParam.integrable_of_continuous
          (continuous_const.mul (continuous_finsetSum _ fun r _ => hr r))) h3
    _ = _ := integral_const_mul _ _


/-! ### Integration: Fubini and rotation invariance of `dX` -/

/-- `∫ X, G (star (g : R3 →L[ℝ] R3) X)` is the integral `∫ X, G X`. -/
theorem integral_comp_rot (G : R3 → ℝ) (g : Rot) :
    ∫ X, G (star (g : R3 →L[ℝ] R3) X) = ∫ X, G X := by
  set L : R3 ≃ₗᵢ[ℝ] R3 := Unitary.linearIsometryEquiv (star g)
  have hL : ∀ X, star (g : R3 →L[ℝ] R3) X = L X := fun X => rfl
  simp only [hL]
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding G

/-- If `tsupport G ⊆ Metric.closedBall 0 R` and `X` lies outside `Metric.closedBall (0 : R3) R`,
then `star (g : R3 →L[ℝ] R3) X` lies outside the topological support of `G`. -/
theorem star_rot_notMem {G : R3 → ℝ} {R : ℝ} (hR : tsupport G ⊆ Metric.closedBall 0 R)
    {X : R3} (hX : X ∉ Metric.closedBall (0 : R3) R) (g : Rot) :
    star (g : R3 →L[ℝ] R3) X ∉ tsupport G := fun h => hX (by
  have := hR h
  rwa [Metric.mem_closedBall, dist_zero_right, norm_star_rot_apply, ← dist_zero_right] at this)

/-- `fun p : R3 × Rot => star (p.2 : R3 →L[ℝ] R3) p.1` is continuous. -/
theorem continuous_star_rot_apply :
    Continuous fun p : R3 × Rot => star (p.2 : R3 →L[ℝ] R3) p.1 :=
  (continuous_star_R3.comp (continuous_subtype_val.comp continuous_snd)).clm_apply continuous_fst

/-- `∫ (∫ G(Q⁻¹X) dQ) dX = ∫ G` (Fubini and rotation invariance of `dX`). -/
theorem integral_integral_rot {G : R3 → ℝ} (hG : Continuous G) (hGc : HasCompactSupport G) :
    ∫ X, ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot = ∫ X, G X := by
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall 0
  have hF : Continuous (Function.uncurry fun X (g : Rot) => G (star (g : R3 →L[ℝ] R3) X)) :=
    hG.comp continuous_star_rot_apply
  have hFc : HasCompactSupport
      (Function.uncurry fun X (g : Rot) => G (star (g : R3 →L[ℝ] R3) X)) := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : R3) R).prod isCompact_univ)
      fun p hp => ?_
    have hp1 : p.1 ∉ Metric.closedBall (0 : R3) R := fun h => hp ⟨h, mem_univ _⟩
    show G (star (p.2 : R3 →L[ℝ] R3) p.1) = 0
    exact image_eq_zero_of_notMem_tsupport (star_rot_notMem hR hp1 p.2)
  rw [integral_integral_swap (hF.integrable_of_hasCompactSupport hFc)]
  simp only [integral_comp_rot]
  simp

/-- If `G` is continuous, then `fun X => ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot` is
continuous. -/
theorem continuous_integral_rot {G : R3 → ℝ} (hG : Continuous G) :
    Continuous fun X => ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot :=
  CompactParam.continuous_integral (Φ := fun p : R3 × (R3 →L[ℝ] R3) => G (star p.2 p.1))
    continuous_subtype_val (hG.comp ((continuous_star_R3.comp continuous_snd).clm_apply
      continuous_fst))

/-- If `G` has compact support, then `fun X => ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot`
has compact support. -/
theorem hasCompactSupport_integral_rot {G : R3 → ℝ} (hGc : HasCompactSupport G) :
    HasCompactSupport fun X => ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot := by
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun X hX => ?_
  simp [image_eq_zero_of_notMem_tsupport (star_rot_notMem hR hX _)]

/-- `∫ w |∂ᵈΠW|² ≤ 625 · 3ʲ Σ_r ∫ w |∂ʳW|²` for a radial weight `w`. -/
theorem integral_iteratedFDeriv_avgR_apply_le (w : ContinuousWeight (⊤ : Opens R3))
    (hw : ∀ X Y : R3, ‖X‖ = ‖Y‖ → w X = w Y) (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    {j : ℕ} (d : Fin j → Fin 3) :
    ∫ X, w X * ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2 ≤
      625 * 3 ^ j * ∑ r : Fin j → Fin 3, ∫ X, w X * ‖iteratedFDeriv ℝ j W X 𝐞[r]‖ ^ 2 := by
  set G : R3 → ℝ := fun Y => w Y * ∑ r : Fin j → Fin 3, ‖iteratedFDeriv ℝ j W Y 𝐞[r]‖ ^ 2
  have hG : Continuous G := w.continuous_of_top.mul (continuous_finsetSum _ fun r _ =>
    (PDEResLib.contDiff_iteratedFDeriv_apply hW j 𝐞[r]).continuous.norm.pow 2)
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_iUnion fun r : Fin j → Fin 3 =>
      (HyperbolicEquations.hasCompactSupport_iteratedFDeriv_apply hWc j 𝐞[r]).isCompact)
        fun X hX => ?_
    simp only [mem_iUnion, not_exists] at hX
    simp [G, image_eq_zero_of_notMem_tsupport (hX _)]
  have hpt : ∀ X, w X * ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2 ≤
      625 * 3 ^ j * ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot := fun X => by
    have h1 := mul_le_mul_of_nonneg_left (sq_norm_iteratedFDeriv_avgR_apply_le hW d X)
      (w.pos_of_top X).le
    have h2 : ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot = w X * ∫ g : Rot,
        ∑ r : Fin j → Fin 3, ‖iteratedFDeriv ℝ j W (star (g : R3 →L[ℝ] R3) X) 𝐞[r]‖ ^ 2
          ∂haarRot := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only [G, hw _ X (norm_star_rot_apply g X)]
    rw [h2]
    linarith
  have hint : Integrable fun X => 625 * 3 ^ j * ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X)
      ∂haarRot :=
    ((continuous_integral_rot hG).integrable_of_hasCompactSupport
      (hasCompactSupport_integral_rot hGc)).const_mul _
  have hint' : ∀ {V : R3 → St5}, ContDiff ℝ ∞ V → HasCompactSupport V → ∀ r : Fin j → Fin 3,
      Integrable fun X => w X * ‖iteratedFDeriv ℝ j V X 𝐞[r]‖ ^ 2 := fun hV hVc r =>
    HyperbolicEquations.SymmetricSystem.integrable_weight_mul_norm_sq w
      (PDEResLib.contDiff_iteratedFDeriv_apply hV j 𝐞[r]).continuous
      (HyperbolicEquations.hasCompactSupport_iteratedFDeriv_apply hVc j 𝐞[r])
  calc ∫ X, w X * ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2
      ≤ ∫ X, 625 * 3 ^ j * ∫ g : Rot, G (star (g : R3 →L[ℝ] R3) X) ∂haarRot :=
        integral_mono (hint' (contDiff_avgR hW) (hasCompactSupport_avgR hWc) d) hint hpt
    _ = 625 * 3 ^ j * ∫ X, G X := by rw [integral_const_mul, integral_integral_rot hG hGc]
    _ = _ := by
        congr 1
        simp only [G, Finset.mul_sum]
        exact integral_finsetSum _ fun r _ => hint' hW hWc r

/-- **Boundedness of the rotation average** in `Hᵏ_w` for a radial weight `w`. -/
theorem hkNormSq_avgR_le (k : ℕ) (w : ContinuousWeight (⊤ : Opens R3))
    (hw : ∀ X Y : R3, ‖X‖ = ‖Y‖ → w X = w Y) (hW : ContDiff ℝ ∞ W)
    (hWc : HasCompactSupport W) : hkNormSq k w (avgR W) ≤ 625 * 9 ^ k * hkNormSq k w W := by
  rw [hkNormSq, hkNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  set S := ∑ r : Fin j → Fin 3, ∫ X, w X * ‖iteratedFDeriv ℝ j W X 𝐞[r]‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ =>
    integral_nonneg fun X => mul_nonneg (w.pos_of_top X).le (sq_nonneg _)
  calc ∑ d : Fin j → Fin 3, ∫ X, w X * ‖iteratedFDeriv ℝ j (avgR W) X 𝐞[d]‖ ^ 2
      ≤ ∑ _d : Fin j → Fin 3, 625 * 3 ^ j * S :=
        Finset.sum_le_sum fun d _ => integral_iteratedFDeriv_avgR_apply_le w hw hW hWc d
    _ = 625 * 9 ^ j * S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show (9 : ℝ) ^ j = 3 ^ j * 3 ^ j by rw [← mul_pow]; norm_num]
        ring
    _ ≤ 625 * 9 ^ k * S := by gcongr; norm_num

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
