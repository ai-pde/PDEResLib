import PDEResLib.Toolkit.Calculus.Gluing.Borel
import PDEResLib.Toolkit.Calculus.Gluing.LocalSmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Borel's lemma in the variables `(s, X)`

For coefficient functions `vⱼ : E → V` (`E` finite-dimensional) and scales `0 < εⱼ ≤ 1`, the
**joint Borel series** `G(s, X) = Σⱼ βⱼ(s) vⱼ(X)`, `βⱼ(s) = ψ(s/εⱼ) sʲ/j!`
(`Toolkit.Calculus.borelTerm`), with the scales adapted to local sup bounds of the `vⱼ` and their
`X`-derivatives (`BorelScalesOK`: on every ball, `εⱼ‖Dⁱvⱼ‖ ≤ 1` for `i ≤ k`, `j ≥ j₀(R, k)`):

* `contDiff_jointBorel`: `G` is `C^∞` on `ℝ × E` (`locSummableDerivs_jointBorel`, with
  `Toolkit/Calculus/LocalSmoothSeries.lean`);
* `iteratedDeriv_slice_jointBorel_zero`: `∂ₛᵐ G(0, X) = vₘ(X)` for every `X` (the hypothesis of
  `contDiff_piecewise_of_sJets`, `Toolkit/Calculus/JointGluing.lean`; the slices are
  one-dimensional Borel series, `Toolkit.Calculus.contDiff_borel`);
* quantitative bounds: `iteratedFDeriv_jointBorel` (`DᵏG = Σⱼ DᵏTⱼ`, `Tⱼ = βⱼ ⊗ vⱼ`),
  `norm_iteratedFDeriv_borelTermSmul_le` (Leibniz, `‖DᵏTⱼ(s, X)‖ ≤ Σᵢ C(k,i) |βⱼ⁽ⁱ⁾(s)|
  ‖Dᵏ⁻ⁱvⱼ(X)‖`), `abs_iteratedDeriv_borelTerm_le'` (`|βⱼ⁽ⁱ⁾| ≤ Aᵢ εⱼ/(j−i)!` for `i < j`),
  `iteratedDeriv_borelTerm_eq_zero_of_le` (`βⱼ⁽ⁱ⁾(s) = 0` for `|s| ≥ εⱼ`);
* the `X`-slices: `iteratedFDeriv_slice_jointBorel` (`D_Xᵐ G(s, ·) = Σⱼ βⱼ(s) Dᵐvⱼ`), for the
  weighted Sobolev norms of `G(s)`, `s < 0`.

`exists_borelCutoff` provides the cutoff `ψ`. Used for the fixed point of BCGJVY Theorem 9.2
(`KineticTheory/Implosion/Bootstrap`): the increments of the iteration are extended to `s < 0` by
the joint Borel series of their time jets at `s = 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Nat

noncomputable section

namespace Toolkit.Calculus

/-- **A Borel cutoff**: smooth, `= 1` on `|t| ≤ 1/2`, `= 0` on `|t| ≥ 1`. -/
theorem exists_borelCutoff : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t| ≤ 1 / 2 → ψ t = 1) ∧
    ∀ t, 1 ≤ |t| → ψ t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun t ht ↦ b.one_of_mem_closedBall ?_, fun t ht ↦ ?_⟩
  · change dist t 0 ≤ (1 : ℝ) / 2
    rw [Real.dist_eq, sub_zero]; exact ht
  · exact b.zero_of_le_dist (show (1 : ℝ) ≤ dist t 0 by rw [Real.dist_eq, sub_zero]; exact ht)

variable {ψ : ℝ → ℝ}

/-- The Borel terms vanish, with all derivatives, for `|s| ≥ ε` (`ε > 0`). -/
theorem iteratedDeriv_borelTerm_eq_zero_of_le (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℝ}
    (hε : 0 < ε) (j i : ℕ) {s : ℝ} (hs : ε < |s|) : iteratedDeriv i (borelTerm ψ ε j) s = 0 := by
  have h : borelTerm ψ ε j =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    have ho : IsOpen {t : ℝ | ε < |t|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds hs] with t ht
    have h1 : 1 ≤ |ε⁻¹ * t| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hε), ← div_eq_inv_mul, le_div_iff₀ hε, one_mul]
      exact ht.le
    simp [borelTerm, hψ0 _ h1]
  rw [h.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

/-- **Derivative bounds of the Borel terms** in the form used for summation:
`|βⱼ⁽ⁱ⁾(s)| ≤ Aᵢ εⱼ/(j−i)!` for `i < j`, `0 < ε ≤ 1` (`Aᵢ` depends only on `ψ`). -/
theorem abs_iteratedDeriv_borelTerm_le' (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) :
    ∃ A : ℕ → ℝ, (∀ i, 0 ≤ A i) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i j : ℕ, i < j → ∀ t,
      |iteratedDeriv i (borelTerm ψ ε j) t| ≤ A i * (ε / ((j - i)! : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_iteratedDeriv_le hψ hψ0
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hM i 0)
  refine ⟨fun i ↦ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * M l,
    fun i ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (hM0 l), ?_⟩
  intro ε hε hε1 i j hij t
  refine (abs_iteratedDeriv_borelTerm_le hψ hψ0 hM hε hij.le t).trans ?_
  have hA : 0 ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * M l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (hM0 l)
  have hpow : ε ^ (j - i) ≤ ε := by
    calc ε ^ (j - i) ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 (by omega)
      _ = ε := pow_one _
  gcongr

/-- `‖Dⁱ(f ∘ L)(x)‖ ≤ ‖Dⁱf(Lx)‖` for `‖L‖ ≤ 1`. -/
theorem norm_iteratedFDeriv_comp_clm_le_jb {E₁ E₂ F₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] {f : E₂ → F₁} (hf : ContDiff ℝ ∞ f) (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1)
    (i : ℕ) (x : E₁) : ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ i f (L x)‖ * ∏ _ : Fin i, ‖L‖
      ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ∏ _ : Fin i, (1 : ℝ) := by
        gcongr with k
      _ = _ := by simp

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The term `Tⱼ(s, X) = βⱼ(s) vⱼ(X)` of the joint Borel series. -/
def borelTermSmul (ψ : ℝ → ℝ) (ε : ℝ) (j : ℕ) (v : E → V) (p : ℝ × E) : V :=
  borelTerm ψ ε j p.1 • v p.2

/-- If `ψ` is smooth and `v` is smooth, then `borelTermSmul ψ ε j v` is smooth. -/
theorem contDiff_borelTermSmul (hψ : ContDiff ℝ ∞ ψ) (ε : ℝ) (j : ℕ) {v : E → V}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (borelTermSmul ψ ε j v) :=
  ((contDiff_borelTerm hψ ε j).comp contDiff_fst).smul (hv.comp contDiff_snd)

/-- **Leibniz bound for a Borel term**:
`‖DᵏTⱼ(s, X)‖ ≤ Σᵢ C(k, i) |βⱼ⁽ⁱ⁾(s)| ‖Dᵏ⁻ⁱvⱼ(X)‖`. -/
theorem norm_iteratedFDeriv_borelTermSmul_le (hψ : ContDiff ℝ ∞ ψ) (ε : ℝ) (j : ℕ) {v : E → V}
    (hv : ContDiff ℝ ∞ v) (k : ℕ) (p : ℝ × E) :
    ‖iteratedFDeriv ℝ k (borelTermSmul ψ ε j v) p‖ ≤ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * |iteratedDeriv i (borelTerm ψ ε j) p.1| *
        ‖iteratedFDeriv ℝ (k - i) v p.2‖ := by
  have h1 : ContDiff ℝ ∞ ((borelTerm ψ ε j) ∘ ContinuousLinearMap.fst ℝ ℝ E) :=
    (contDiff_borelTerm hψ ε j).comp (ContinuousLinearMap.fst ℝ ℝ E).contDiff
  have h2 : ContDiff ℝ ∞ (v ∘ ContinuousLinearMap.snd ℝ ℝ E) :=
    hv.comp (ContinuousLinearMap.snd ℝ ℝ E).contDiff
  refine (norm_iteratedFDeriv_smul_le h1 h2 p (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  have ha := norm_iteratedFDeriv_comp_clm_le_jb (contDiff_borelTerm hψ ε j)
    (ContinuousLinearMap.fst ℝ ℝ E) (ContinuousLinearMap.norm_fst_le ℝ ℝ E) i p
  have hb := norm_iteratedFDeriv_comp_clm_le_jb hv (ContinuousLinearMap.snd ℝ ℝ E)
    (ContinuousLinearMap.norm_snd_le ℝ ℝ E) (k - i) p
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at ha
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb (norm_nonneg _)
    (mul_nonneg (by positivity) (abs_nonneg _))

/-- **The joint Borel series** `G(s, X) = Σⱼ βⱼ(s) vⱼ(X)`. -/
def jointBorel (ψ : ℝ → ℝ) (ε : ℕ → ℝ) (v : ℕ → E → V) (p : ℝ × E) : V :=
  ∑' j, borelTermSmul ψ (ε j) j (v j) p

/-- **Admissible Borel scales** for coefficients `vⱼ`: `0 < εⱼ ≤ 1`, and on every ball
`ball 0 R`, for every order `k`, `εⱼ ‖Dⁱvⱼ‖ ≤ 1` (`i ≤ k`) for all large `j`. -/
def BorelScalesOK (ε : ℕ → ℝ) (v : ℕ → E → V) : Prop :=
  (∀ j, 0 < ε j ∧ ε j ≤ 1) ∧ ∀ (R : ℝ) (k : ℕ), ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ i ≤ k,
    ∀ X ∈ ball (0 : E) R, ε j * ‖iteratedFDeriv ℝ i (v j) X‖ ≤ 1

variable [FiniteDimensional ℝ E] [CompleteSpace V]

omit [CompleteSpace V] in
/-- **The Borel terms have locally summable derivative bounds.** -/
theorem locSummableDerivs_jointBorel (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    {ε : ℕ → ℝ} {v : ℕ → E → V} (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hε : BorelScalesOK ε v) :
    LocSummableDerivs fun j ↦ borelTermSmul ψ (ε j) j (v j) := by
  obtain ⟨A, hA0, hA⟩ := abs_iteratedDeriv_borelTerm_le' hψ hψ0
  intro p₀
  refine ⟨1, one_pos, fun k ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hε.2 (‖p₀.2‖ + 1) k
  -- finitely many terms: bounded on the compact closed ball
  have hB : ∀ j, ∃ B : ℝ, ∀ p ∈ closedBall p₀ 1,
      ‖iteratedFDeriv ℝ k (borelTermSmul ψ (ε j) j (v j)) p‖ ≤ B := fun j ↦
    (isCompact_closedBall p₀ 1).exists_bound_of_continuousOn
      ((contDiff_borelTermSmul hψ _ j (hv j)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousOn
  choose B hB using hB
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i
  set u : ℕ → ℝ := fun j ↦ if j₀ + k + 1 ≤ j then S / ((j - k)! : ℝ) else B j
  refine ⟨u, ?_, fun j p hp ↦ ?_⟩
  · rw [← summable_nat_add_iff (j₀ + k + 1)]
    have e : (fun j ↦ u (j + (j₀ + k + 1))) = fun j ↦ S / ((j + (j₀ + k + 1) - k)! : ℝ) := by
      funext j
      simp only [u, ite_eq_left (by omega : j₀ + k + 1 ≤ j + (j₀ + k + 1))]
    rw [e]
    have h := (summable_nat_add_iff j₀).2 (summable_inv_factorial_sub S k)
    convert h using 2 with j
    congr 3
    omega
  · simp only [u]
    split_ifs with hj
    · refine (norm_iteratedFDeriv_borelTermSmul_le hψ _ j (hv j) k p).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hX : p.2 ∈ ball (0 : E) (‖p₀.2‖ + 1) := by
        rw [mem_ball_zero_iff]
        have h1 : ‖p.2 - p₀.2‖ < 1 := by
          have := mem_ball.1 hp
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at this
          exact (le_max_right _ _).trans_lt this
        calc ‖p.2‖ = ‖p₀.2 + (p.2 - p₀.2)‖ := by rw [add_sub_cancel]
          _ ≤ ‖p₀.2‖ + ‖p.2 - p₀.2‖ := norm_add_le _ _
          _ < ‖p₀.2‖ + 1 := by linarith
      have hv1 := hj₀ j (by omega) (k - i) (by omega) p.2 hX
      have hb := hA (ε j) (hε.1 j).1 (hε.1 j).2 i j (by omega) p.1
      have hfac : ((j - k)! : ℝ) ≤ ((j - i)! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hf0 : (0 : ℝ) < ((j - k)! : ℝ) := by positivity
      calc (k.choose i : ℝ) * |iteratedDeriv i (borelTerm ψ (ε j) j) p.1| *
            ‖iteratedFDeriv ℝ (k - i) (v j) p.2‖
          ≤ (k.choose i : ℝ) * (A i * (ε j / ((j - i)! : ℝ))) *
            ‖iteratedFDeriv ℝ (k - i) (v j) p.2‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
              (norm_nonneg _)
        _ = (k.choose i : ℝ) * A i / ((j - i)! : ℝ) *
            (ε j * ‖iteratedFDeriv ℝ (k - i) (v j) p.2‖) := by ring
        _ ≤ (k.choose i : ℝ) * A i / ((j - i)! : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hv1
              (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 i)) (Nat.cast_nonneg _))
        _ ≤ (k.choose i : ℝ) * A i / ((j - k)! : ℝ) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hA0 i)) hf0 hfac
    · exact hB j p (ball_subset_closedBall hp)

variable {ε : ℕ → ℝ} {v : ℕ → E → V}

/-- **The joint Borel series is `C^∞`.** -/
theorem contDiff_jointBorel (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hε : BorelScalesOK ε v) :
    ContDiff ℝ ∞ (jointBorel ψ ε v) :=
  contDiff_tsum_of_loc (fun j ↦ contDiff_borelTermSmul hψ _ j (hv j))
    (locSummableDerivs_jointBorel hψ hψ0 hv hε)

/-- **Termwise derivatives**: `DᵏG = Σⱼ DᵏTⱼ`. -/
theorem iteratedFDeriv_jointBorel (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hε : BorelScalesOK ε v) (k : ℕ) (p : ℝ × E) :
    iteratedFDeriv ℝ k (jointBorel ψ ε v) p =
      ∑' j, iteratedFDeriv ℝ k (borelTermSmul ψ (ε j) j (v j)) p :=
  iteratedFDeriv_tsum_of_loc (fun j ↦ contDiff_borelTermSmul hψ _ j (hv j))
    (locSummableDerivs_jointBorel hψ hψ0 hv hε) k p

omit [FiniteDimensional ℝ E] in
/-- **The time jets of the joint Borel series** on the whole slice `s = 0`:
`∂ₛᵐ G(0, X) = vₘ(X)`. -/
theorem iteratedDeriv_slice_jointBorel_zero (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    (hε : BorelScalesOK ε v) (m : ℕ) (X : E) :
    iteratedDeriv m (fun t ↦ jointBorel ψ ε v (t, X)) 0 = v m X := by
  obtain ⟨j₀, hj₀⟩ := hε.2 (‖X‖ + 1) 0
  have hX : X ∈ ball (0 : E) (‖X‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have hb := contDiff_borel hψ hψ1 hψ0 hε.1 (v := fun j ↦ v j X) (j₀ := j₀) fun j hj ↦ by
    have := hj₀ j hj 0 le_rfl X hX
    rwa [norm_iteratedFDeriv_zero] at this
  exact hb.2 m

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] in
/-- The time slices of the joint Borel series are the one-dimensional Borel series. -/
theorem jointBorel_slice_eq (X : E) :
    (fun t ↦ jointBorel ψ ε v (t, X)) = borel ψ ε (fun j ↦ v j X) := rfl

/-- **The `X`-slices**: `D_Xᵐ G(s, ·)(X) = Σⱼ βⱼ(s) Dᵐvⱼ(X)`. -/
theorem iteratedFDeriv_slice_jointBorel (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hε : BorelScalesOK ε v) (s : ℝ) (m : ℕ) (X : E) :
    iteratedFDeriv ℝ m (fun Y ↦ jointBorel ψ ε v (s, Y)) X =
      ∑' j, borelTerm ψ (ε j) j s • iteratedFDeriv ℝ m (v j) X := by
  obtain ⟨A, hA0, hA⟩ := abs_iteratedDeriv_borelTerm_le' hψ hψ0
  have hcd : ∀ j, ContDiff ℝ ∞ fun Y ↦ borelTerm ψ (ε j) j s • v j Y := fun j ↦
    contDiff_const.smul (hv j)
  have hloc : LocSummableDerivs fun j (Y : E) ↦ borelTerm ψ (ε j) j s • v j Y := by
    intro X₀
    refine ⟨1, one_pos, fun k ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := hε.2 (‖X₀‖ + 1) k
    have hB : ∀ j, ∃ B : ℝ, ∀ Y ∈ closedBall X₀ 1,
        ‖iteratedFDeriv ℝ k (fun Y ↦ borelTerm ψ (ε j) j s • v j Y) Y‖ ≤ B := fun j ↦
      (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn
        (((hcd j).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
    choose B hB using hB
    set u : ℕ → ℝ := fun j ↦ if j₀ + 1 ≤ j then A 0 / ((j - 0)! : ℝ) else B j
    refine ⟨u, ?_, fun j Y hY ↦ ?_⟩
    · rw [← summable_nat_add_iff (j₀ + 1)]
      have e : (fun j ↦ u (j + (j₀ + 1))) = fun j ↦ A 0 / ((j + (j₀ + 1) - 0)! : ℝ) := by
        funext j
        simp only [u, ite_eq_left (by omega : j₀ + 1 ≤ j + (j₀ + 1))]
      rw [e]
      have h := (summable_nat_add_iff j₀).2 (summable_inv_factorial_sub (A 0) 0)
      convert h using 2 with j
    · simp only [u]
      split_ifs with hj
      · have hY' : Y ∈ ball (0 : E) (‖X₀‖ + 1) := by
          rw [mem_ball_zero_iff]
          have := mem_ball.1 hY
          rw [dist_eq_norm] at this
          calc ‖Y‖ = ‖X₀ + (Y - X₀)‖ := by rw [add_sub_cancel]
            _ ≤ ‖X₀‖ + ‖Y - X₀‖ := norm_add_le _ _
            _ < ‖X₀‖ + 1 := by linarith
        rw [iteratedFDeriv_const_smul_apply' ((hv j).contDiffAt.of_le
          (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
        have hb := hA (ε j) (hε.1 j).1 (hε.1 j).2 0 j (by omega) s
        rw [iteratedDeriv_zero] at hb
        have hv1 := hj₀ j (by omega) k le_rfl Y hY'
        calc |borelTerm ψ (ε j) j s| * ‖iteratedFDeriv ℝ k (v j) Y‖
            ≤ A 0 * (ε j / ((j - 0)! : ℝ)) * ‖iteratedFDeriv ℝ k (v j) Y‖ := by gcongr
          _ = A 0 / ((j - 0)! : ℝ) * (ε j * ‖iteratedFDeriv ℝ k (v j) Y‖) := by ring
          _ ≤ A 0 / ((j - 0)! : ℝ) * 1 := by gcongr; exact div_nonneg (hA0 0) (by positivity)
          _ = A 0 / ((j - 0)! : ℝ) := mul_one _
      · exact hB j Y (ball_subset_closedBall hY)
  rw [show (fun Y ↦ jointBorel ψ ε v (s, Y)) =
      fun Y ↦ ∑' j, borelTerm ψ (ε j) j s • v j Y from rfl,
    iteratedFDeriv_tsum_of_loc hcd hloc]
  congr 1
  funext j
  exact iteratedFDeriv_const_smul_apply' ((hv j).contDiffAt.of_le (by exact_mod_cast le_top))

end Toolkit.Calculus
