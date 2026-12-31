import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.OscillatoryFubini
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Oscillatory integrals that depend on parameters

For amplitudes `A(p, ·)` that depend smoothly on a parameter `p`, the oscillatory integral is a
smooth function of `p`, and its derivatives are the oscillatory integrals of the derivatives of `A`.

## Main results

* `exists_iteratedFDeriv_iteratedFDeriv_apply_eq`: derivatives of `z ↦ Dⁿf(z)[V]` in terms of
  those of `f`.
* `exists_norm_oscIntegral_le_mul`: bounds for families of amplitudes with weights.
* `IsParamAmplitude.contDiff_oscIntegral`: smooth dependence on the parameter.
* `IsParamAmplitude.iteratedFDeriv_oscIntegral_apply`: **differentiation under the
  oscillatory integral**.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace PDEResLib

/-! ### Iterated directional derivatives -/

section Directional

variable {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : Z → F}

/-- Directional derivatives of smooth functions are smooth. -/
theorem contDiff_fderiv_apply_const (hf : ContDiff ℝ ∞ f) (u : Z) :
    ContDiff ℝ ∞ fun z ↦ fderiv ℝ f z u :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivative of order `n + 1` is the derivative of order `n` of a directional derivative. -/
theorem iteratedFDeriv_succ_apply_eq (hf : ContDiff ℝ ∞ f) (n : ℕ) (z : Z) (V : Fin (n + 1) → Z) :
    iteratedFDeriv ℝ (n + 1) f z V
      = iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ f z (V (Fin.last n))) z (Fin.init V) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have h2 := (ContinuousLinearMap.apply ℝ F (V (Fin.last n))).iteratedFDeriv_comp_left
    (f := fderiv ℝ f) (x := z) (i := n) h1.contDiffAt (by exact_mod_cast le_top)
  rw [iteratedFDeriv_succ_apply_right]
  exact (congrArg (fun T ↦ T (Fin.init V)) h2).symm

/-- The functions `z ↦ Dⁿf(z)[V]` are smooth. -/
theorem contDiff_iteratedFDeriv_apply_const (hf : ContDiff ℝ ∞ f) {n : ℕ} (V : Fin n → Z) :
    ContDiff ℝ ∞ fun z ↦ iteratedFDeriv ℝ n f z V :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Z) F V).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (by simp))

/-- The derivatives of `z ↦ Dⁿf(z)[V]` are derivatives of `f` of higher order. The new list of
directions `W` consists of the directions in `u` and in `V`. -/
theorem exists_iteratedFDeriv_iteratedFDeriv_apply_eq (hf : ContDiff ℝ ∞ f) {n : ℕ}
    (V : Fin n → Z) (j : ℕ) (z : Z) (u : Fin j → Z) : ∃ W : Fin (j + n) → Z,
      iteratedFDeriv ℝ j (fun z ↦ iteratedFDeriv ℝ n f z V) z u = iteratedFDeriv ℝ (j + n) f z W ∧
        ∀ s : Z → ℝ, ∏ k, s (W k) = (∏ k, s (u k)) * ∏ k, s (V k) := by
  induction n generalizing f with
  | zero => exact ⟨u, by simp, fun s ↦ by simp⟩
  | succ n ih =>
    have hg := contDiff_fderiv_apply_const hf (V (Fin.last n))
    obtain ⟨W, h1, h2⟩ := ih hg (Fin.init V)
    refine ⟨Fin.snoc W (V (Fin.last n)), ?_, fun s ↦ ?_⟩
    · simp only [iteratedFDeriv_succ_apply_eq hf n]
      rw [h1]
      have h3 := iteratedFDeriv_succ_apply_eq hf (j + n) z (Fin.snoc W (V (Fin.last n)))
      rw [Fin.snoc_last, Fin.init_snoc] at h3
      exact h3.symm
    · have h3 := Fin.prod_univ_castSucc
        (f := fun k : Fin (j + n + 1) ↦ s ((Fin.snoc W (V (Fin.last n)) : Fin _ → Z) k))
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at h3
      refine h3.trans ?_
      rw [h2 s, Fin.prod_univ_castSucc (f := fun k ↦ s (V k)), mul_assoc]
      rfl

/-- **Directional derivatives commute** with `z ↦ Dⁿf(z)[V]`. -/
theorem fderiv_iteratedFDeriv_apply (hf : ContDiff ℝ ∞ f) {n : ℕ} (V : Fin n → Z) (u z : Z) :
    fderiv ℝ (fun z ↦ iteratedFDeriv ℝ n f z V) z u
      = iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ f z u) z V := by
  induction n generalizing f z with
  | zero => simp
  | succ n ih =>
    simp only [iteratedFDeriv_succ_apply_eq hf n,
      iteratedFDeriv_succ_apply_eq (contDiff_fderiv_apply_const hf u) n]
    rw [ih (contDiff_fderiv_apply_const hf _)]
    congr 2
    ext w
    have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
    have h2 (a b : Z) : fderiv ℝ (fun z ↦ fderiv ℝ f z a) w b = fderiv ℝ (fderiv ℝ f) w b a := by
      rw [fderiv_clm_apply (h1.differentiable (by simp) w) (differentiableAt_const a)]
      simp
    rw [h2, h2]
    exact ((hf.contDiffAt (x := w)).isSymmSndFDerivAt (by simp)).eq _ _

/-- The derivative along the line `t ↦ z + t u`. -/
theorem hasDerivAt_comp_line (hf : ContDiff ℝ ∞ f) (z u : Z) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (z + t • u)) (fderiv ℝ f (z + t • u) u) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ z + t • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add z
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1

end Directional

variable {ι P E H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {M : ℝ} {w : P → ℝ} {A : P × (E × E) → H}

/-! ### Bounds with weights -/

/-- If the amplitudes `B i` have bounds with the factors `c i`, so do their oscillatory
integrals. -/
theorem exists_norm_oscIntegral_le_mul [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace H] {B : ι → E × E → H} {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ i q (v : Fin n → E × E),
      ‖iteratedFDeriv ℝ n (B i) q v‖ ≤ C * (c i * pairBracket q ^ M) * ∏ j, ‖v j‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖oscIntegral (B i)‖ ≤ C * c i := by
  have h1 : IsAmplitude M fun (k : ι × Set.Ioi (0 : ℝ)) q ↦ (c k.1 + k.2)⁻¹ • B k.1 q := by
    refine ⟨fun k ↦ (hB k.1).const_smul _, fun n ↦ ?_⟩
    obtain ⟨C, hC⟩ := h n
    refine ⟨max C 0, fun k q v ↦ ?_⟩
    have hk : 0 < c k.1 + k.2 := add_pos_of_nonneg_of_pos (hc _) k.2.property
    have hq := pairBracket_rpow_nonneg q M
    have h2 : iteratedFDeriv ℝ n (fun q ↦ (c k.1 + k.2 : ℝ)⁻¹ • B k.1 q) q
        = (c k.1 + k.2 : ℝ)⁻¹ • iteratedFDeriv ℝ n (B k.1) q :=
      iteratedFDeriv_const_smul_apply' ((hB k.1).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [h2, smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk]
    refine (hC k.1 q v).trans ?_
    have h3 : c k.1 ≤ c k.1 + k.2 := le_add_of_nonneg_right k.2.property.le
    have h4 := hc k.1
    calc C * (c k.1 * pairBracket q ^ M) * ∏ j, ‖v j‖
        ≤ max C 0 * ((c k.1 + k.2) * pairBracket q ^ M) * ∏ j, ‖v j‖ := by
          gcongr
          exact le_max_left _ _
      _ = _ := by
          simp only [coe_normSeminorm]
          ring
  obtain ⟨C, hC0, hC⟩ := h1.exists_norm_oscIntegral_le
  refine ⟨C, hC0, fun i ↦ ?_⟩
  have h5 (ε : ℝ) (hε : 0 < ε) : ‖oscIntegral (B i)‖ ≤ C * (c i + ε) := by
    have hk : 0 < c i + ε := add_pos_of_nonneg_of_pos (hc _) hε
    have h6 : IsAmplitude M fun _ : Unit ↦ B i := by
      have h7 := HasSymbolBounds.clm_comp ((c i + ε) • ContinuousLinearMap.id ℝ H)
        (HasSymbolBounds.reindex h1 fun _ : Unit ↦ (i, ⟨ε, hε⟩))
        fun q ↦ pairBracket_rpow_nonneg _ _
      simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ hk.ne'] using h7
    have h7 := h6.oscIntegral_smul (((c i + ε)⁻¹ : ℝ) : ℂ) ()
    have h8 := hC (i, ⟨ε, hε⟩)
    simp only [Complex.coe_smul] at h7
    rw [h7, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk] at h8
    linarith
  have h6 : Tendsto (fun ε ↦ C * (c i + ε)) (𝓝[>] 0) (𝓝 (C * (c i + 0))) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  rw [add_zero] at h6
  exact ge_of_tendsto h6 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h5 ε hε)

/-! ### Smooth dependence -/

/-- Amplitudes on `E × E` that depend smoothly on a parameter `p`, with the weight `w(p) ⟨q⟩^M`. -/
abbrev IsParamAmplitude (w : P → ℝ) (M : ℝ) (A : P × (E × E) → H) : Prop :=
  HasSymbolBounds (fun z : P × (E × E) ↦ w z.1 * pairBracket z.2 ^ M)
    (fun _ ↦ normSeminorm ℝ (P × (E × E))) fun _ : Unit ↦ A

namespace IsParamAmplitude

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [InnerProductSpace ℝ E] in
/-- The weights are nonnegative. -/
private theorem weight_nonneg (hw : ∀ p, 0 ≤ w p) (z : P × (E × E)) :
    0 ≤ w z.1 * pairBracket z.2 ^ M :=
  mul_nonneg (hw _) (pairBracket_rpow_nonneg _ _)

/-- On sets of parameters where the weight is bounded, the amplitudes have uniform bounds. -/
theorem isAmplitude (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p) {p : ι → P} {W : ℝ}
    (hW : ∀ i, w (p i) ≤ W) : IsAmplitude M fun i q ↦ A (p i, q) := by
  have h := (HasSymbolBounds.reindex hA fun _ : ι ↦ ()).comp_add_clm (weight_nonneg hw)
    (fun i ↦ (p i, 0)) (fun _ ↦ ContinuousLinearMap.inr ℝ P (E × E))
    (w' := fun q ↦ pairBracket q ^ M) (q := fun _ ↦ normSeminorm ℝ (E × E)) (A := W)
    (fun i q ↦ by
      have := pairBracket_rpow_nonneg q M
      simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      gcongr
      exact hW i) zero_le_one fun _ q v ↦ by simp [Prod.norm_def]
  simpa using h

/-- Directional derivatives in all variables. -/
protected theorem fderiv_apply (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p)
    (u : P × (E × E)) : IsParamAmplitude w M fun z ↦ fderiv ℝ A z u :=
  (HasSymbolBounds.fderiv_apply hA (weight_nonneg hw) (fun _ ↦ u) (r := fun _ ↦ ‖u‖)
    fun _ _ ↦ le_rfl).mono_weight (fun _ ↦ mul_nonneg (weight_nonneg hw _) (norm_nonneg u))
    (A := ‖u‖) fun _ ↦ (mul_comm _ _).le

/-- Derivatives of higher order in fixed directions. -/
protected theorem iteratedFDeriv_apply (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p) {n : ℕ}
    (V : Fin n → P × (E × E)) : IsParamAmplitude w M fun z ↦ iteratedFDeriv ℝ n A z V := by
  induction n generalizing A with
  | zero => simpa using hA
  | succ n ih =>
    simp only [iteratedFDeriv_succ_apply_eq (hA.contDiff ())]
    exact ih (hA.fderiv_apply hw _) _

/-- The iterates of `oscStep` in the variables `q` lower the growth. -/
private theorem oscStep_iterate (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p) (K : ℕ) :
    IsParamAmplitude w (M - K) fun z ↦ oscStep^[K] (fun q ↦ A (z.1, q)) z.2 := by
  induction K with
  | zero => simpa using hA
  | succ K ih =>
    have h := HasSymbolBounds.oscStep_prodMk hw (fun z u ↦ by simp [Prod.norm_def])
      (fun z v ↦ norm_snd_le v) ih
    simp only [Function.iterate_succ_apply']
    push_cast
    rwa [← sub_sub]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace H]

/-- **Smooth dependence on the parameter** of oscillatory integrals. -/
theorem contDiff_oscIntegral (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p)
    (hwc : Continuous w) : ContDiff ℝ ∞ fun p ↦ oscIntegral fun q ↦ A (p, q) := by
  obtain ⟨K, hK⟩ := exists_sub_lt_neg_finrank (E := E) M
  have hAK := hA.oscStep_iterate hw K
  have hsm := hAK.contDiff ()
  have h1 (p : P) : (oscIntegral fun q ↦ A (p, q))
      = ∫ q, oscPhase q • oscStep^[K] (fun q ↦ A (p, q)) q :=
    (hA.isAmplitude hw (ι := Unit) (p := fun _ ↦ p) fun _ ↦ le_rfl).oscIntegral_eq hK ()
  simp only [h1]
  have h2 (q : E × E) (n : ℕ) (p : P) :
      iteratedFDeriv ℝ n (fun p ↦ oscPhase q • oscStep^[K] (fun q ↦ A (p, q)) q) p
        = oscPhase q • iteratedFDeriv ℝ n (fun p ↦ oscStep^[K] (fun q ↦ A (p, q)) q) p :=
    iteratedFDeriv_const_smul_apply' ((hsm.comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by exact_mod_cast le_top))
  refine contDiff_integral_of_dominated
    (fun q ↦ contDiff_const.smul (hsm.comp (contDiff_id.prodMk contDiff_const)))
    (fun n p ↦ ?_) fun n p₀ ↦ ?_
  · simp only [h2]
    exact (continuous_oscPhase.smul ((continuous_iteratedFDeriv_prodMk hsm n).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · obtain ⟨C, hC1, hC⟩ := hAK.exists_bound (weight_nonneg hw) n
    refine ⟨{p | w p < w p₀ + 1}, (isOpen_lt hwc continuous_const).mem_nhds (by simp),
      fun q ↦ C * ((w p₀ + 1) * pairBracket q ^ (M - K)),
      ((integrable_pairBracket_rpow hK).const_mul _).const_mul _, fun q p hp ↦ ?_⟩
    have hq := pairBracket_rpow_nonneg q (M - K)
    have hw0 := hw p₀
    rw [h2, norm_smul, norm_oscPhase, one_mul]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    rw [iteratedFDeriv_prodMk_left hsm]
    refine (hC n le_rfl () (p, q) _).trans ?_
    have hv (i : Fin n) : normSeminorm ℝ (P × (E × E)) (ContinuousLinearMap.inl ℝ P (E × E) (v i))
        = ‖v i‖ := by simp
    change C * (w p * pairBracket q ^ (M - K)) * _ ≤ C * ((w p₀ + 1) * pairBracket q ^ (M - K)) * _
    gcongr with i
    · exact (Set.mem_ofPred.1 hp).le
    · exact (hv i).le

/-- The increment of an oscillatory integral along a segment of parameters. -/
private theorem oscIntegral_add_smul (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p)
    (hwc : Continuous w) (p v : P) {t : ℝ} (ht : 0 ≤ t) :
    (oscIntegral fun q ↦ A (p + t • v, q)) = (oscIntegral fun q ↦ A (p, q))
      + ∫ s in (0 : ℝ)..t, oscIntegral fun q ↦ fderiv ℝ A (p + s • v, q) (v, 0) := by
  have hA' := hA.fderiv_apply hw (v, 0)
  have hline : ContDiff ℝ ∞ fun s : ℝ ↦ p + s • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 t)
    (f := fun s : ℝ ↦ w (p + s • v)) (hwc.comp hline.continuous).continuousOn
  have hB : IsAmplitude M fun (s : Set.Icc 0 t) q ↦ fderiv ℝ A (p + (s : ℝ) • v, q) (v, 0) :=
    hA'.isAmplitude hw (p := fun s : Set.Icc 0 t ↦ p + (s : ℝ) • v)
      fun s ↦ (le_abs_self _).trans (hW s s.property)
  have hsm : ContDiff ℝ ∞ fun z : (E × E) × ℝ ↦ fderiv ℝ A (p + z.2 • v, z.1) (v, 0) :=
    (hA'.contDiff ()).comp ((hline.comp contDiff_snd).prodMk contDiff_fst)
  have h1 := (oscIntegral_intervalIntegral (B := fun s q ↦ fderiv ℝ A (p + s • v, q) (v, 0))
    ht hB hsm).2
  have h2 (q : E × E) :
      ∫ s in (0 : ℝ)..t, fderiv ℝ A (p + s • v, q) (v, 0) = A (p + t • v, q) - A (p, q) := by
    have h3 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ A (p + s • v, q))
        (fderiv ℝ A (p + s • v, q) (v, 0)) s := by
      simpa using hasDerivAt_comp_line (hA.contDiff ()) (p, q) (v, 0) s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h3 s)]
    · simp
    · exact (hsm.continuous.comp (Continuous.prodMk_right q)).intervalIntegrable _ _
  have h3 (p : P) : IsAmplitude M fun _ : Unit ↦ fun q ↦ A (p, q) :=
    hA.isAmplitude hw (p := fun _ ↦ p) fun _ ↦ le_rfl
  have h4 := IsAmplitude.oscIntegral_add (h3 p)
    (HasSymbolBounds.sub (h3 (p + t • v)) (h3 p) fun q ↦ pairBracket_rpow_nonneg _ _) ()
  simp only [h2] at h1
  simp only [add_sub_cancel] at h4
  rw [h4, h1]

/-- The first derivative of an oscillatory integral in the parameter. -/
theorem fderiv_oscIntegral_apply (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p)
    (hwc : Continuous w) (p v : P) :
    fderiv ℝ (fun p ↦ oscIntegral fun q ↦ A (p, q)) p v
      = oscIntegral fun q ↦ fderiv ℝ A (p, q) (v, 0) := by
  have hk : Continuous fun s : ℝ ↦ oscIntegral fun q ↦ fderiv ℝ A (p + s • v, q) (v, 0) :=
    ((hA.fderiv_apply hw (v, 0)).contDiff_oscIntegral hw hwc).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hG := hasDerivAt_comp_line (hA.contDiff_oscIntegral hw hwc) p v 0
  have hint := (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 0)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_add (oscIntegral fun q ↦ A (p, q))
  have h1 := hint.hasDerivWithinAt.congr (s := Set.Ici 0)
    (fun t ht ↦ hA.oscIntegral_add_smul hw hwc p v ht) (hA.oscIntegral_add_smul hw hwc p v le_rfl)
  have h2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hG.hasDerivWithinAt h1
  simpa only [zero_smul, add_zero] using h2

/-- **Differentiation under the oscillatory integral**, for derivatives of all orders in the
parameter. -/
theorem iteratedFDeriv_oscIntegral_apply (hA : IsParamAmplitude w M A) (hw : ∀ p, 0 ≤ w p)
    (hwc : Continuous w) {n : ℕ} (p : P) (v : Fin n → P) :
    iteratedFDeriv ℝ n (fun p ↦ oscIntegral fun q ↦ A (p, q)) p v
      = oscIntegral fun q ↦ iteratedFDeriv ℝ n A (p, q) fun i ↦ (v i, 0) := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [iteratedFDeriv_succ_apply_eq (hA.contDiff_oscIntegral hw hwc)]
    simp only [hA.fderiv_oscIntegral_apply hw hwc]
    rw [ih (hA.fderiv_apply hw (v (Fin.last n), 0))]
    congr 1
    ext q
    exact (iteratedFDeriv_succ_apply_eq (hA.contDiff ()) n (p, q) fun i ↦ (v i, 0)).symm

end IsParamAmplitude

end PDEResLib
