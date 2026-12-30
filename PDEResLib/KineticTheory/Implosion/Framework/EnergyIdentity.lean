import PDEResLib.KineticTheory.Implosion.MicroLinear.All

/-!
# Energy identities: `d/ds ‖W(s)‖² = 2⟨∂_s W, W⟩`

BCGJVY §9.5 (arXiv 2602.05981) differentiates the energies (9.37) along solutions:
`d/ds ‖F̃_m‖²_{Y^k_η} = 2⟨∂_s F̃_m, F̃_m⟩` (with the `s`-dependence of the weights `C̄_s^{|β|}` of
`D_{α,β}`) and `d/ds ‖W‖²_{Xⁿ_η} = 2⟨∂_s W, W⟩_{Xⁿ_η}` (`s`-independent weights).

## Main statements

* `Background.hasDerivAt_YNormSq_Dab` (from `hasDerivAt_YNormSq_Dab_full` of
  `MicroLinear/EnergyAux.lean`), `Background.hasDerivAt_YkNormSq`: the `Y^k_η` energy identity
  along an `IsRegularFamily` (whose bounds are locally uniform in `s` by definition);
* `IsMacroFamilyLoc`: macro families with locally-uniform-in-`s` bounds on `∇ⁿ W`, `∇ⁿ ∂_s W`
  (`IsMacroFamily` does not provide them: the norm of a smooth family with regular slices need
  not be differentiable in `s`);
* `hasDerivAt_XnInner_even`: the `X^{2m}_η` energy identity along such families.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped ENNReal ContDiff Laplacian RealInnerProductSpace

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos continuous_bracket)

namespace Background

variable (B : Background) (Wt : SpatialWeight)

open PhaseCalc in
/-- **The `Y_η` energy identity for one weighted derivative** along a regular family: for `s > 0`,
`d/ds ‖D_{α,β} g(s)‖²_{Y_η} = ∫∫ ⟨X⟩^η · 2 D_{α,β}g(s) · ∂_s[D_{α,β} g](s)` (the weight
`C̄_s^{|β|}` of `D_{α,β}` depends on `s`; `|∂_s C̄_s| ≲ C̄_s`). Dominated differentiation with the
locally uniform bounds of `IsRegularFamily` (`j = 0, 1`). -/
theorem hasDerivAt_YNormSq_Dab {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ}
    (hs : 0 < s) (α β : MI) :
    HasDerivAt (fun τ ↦ (YNormSq η (B.Dab Wt τ α β (g τ))).toReal)
      (∫ X, ∫ V, bracket X ^ η * (2 * B.Dab Wt s α β (g s) X V *
        deriv (fun τ ↦ B.Dab Wt τ α β (g τ) X V) s)) s :=
  (B.hasDerivAt_YNormSq_Dab_full Wt hg hs α β).2.2

/-- `‖g‖²_{Y^k_η} = Σ ν^{|α|+|β|−k}|α|!/α! ‖D_{α,β} g‖²_{Y_η}` (real form) for phase-regular `g`. -/
theorem YkNormSq_toReal_eq {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s : ℝ}
    (hs : 0 ≤ s) {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    (B.YkNormSq Wt s ν k η g).toReal =
      ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * (YNormSq η (B.Dab Wt s p.1 p.2 g)).toReal := by
  rw [YkNormSq, ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (YNormSq_lt_top_ml (B.isPhaseRegular_Dab Wt hg hs p.1 p.2)).ne]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (yCoeff_nonneg_ml hν k p.1 p.2)]

/-- **The `Y^k_η` energy identity** along a regular family (BCGJVY §6, §9.5): for `s > 0`,
`d/ds ‖g(s)‖²_{Y^k_η} = Σ_{|α|+|β|≤k} ν^{|α|+|β|−k}|α|!/α! ∫∫ ⟨X⟩^η · 2 D_{α,β}g(s) ·
∂_s[D_{α,β}g](s)`. In particular `s ↦ ‖g(s)‖²_{Y^k_η}` is differentiable on `(0, ∞)`. -/
theorem hasDerivAt_YkNormSq {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ}
    (hs : 0 < s) {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    HasDerivAt (fun τ ↦ (B.YkNormSq Wt τ ν k η (g τ)).toReal)
      (∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * ∫ X, ∫ V, bracket X ^ η *
        (2 * B.Dab Wt s p.1 p.2 (g s) X V * deriv (fun τ ↦ B.Dab Wt τ p.1 p.2 (g τ) X V) s))
      s := by
  have h := HasDerivAt.fun_sum (u := miPairs k) fun p _ ↦
    (B.hasDerivAt_YNormSq_Dab Wt hg hs p.1 p.2).const_mul (yCoeff ν k p.1 p.2)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with τ hτ
  exact B.YkNormSq_toReal_eq Wt (hg.isPhaseRegular τ) hτ.le hν.le k

end Background

/-! ### Calculus in `(s, X)`: time derivatives commute with `Δ_X` -/

namespace TimeCalc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The directional derivative of `G : ℝ × ℝ³ → F` along `u`. -/
def dd (u : ℝ × Vel 3) (G : ℝ × Vel 3 → F) : ℝ × Vel 3 → F := fun p ↦ fderiv ℝ G p u

/-- The time direction `(1, 0)`. -/
def tdir : ℝ × Vel 3 := (1, 0)

/-- The direction `eᵢ` in `X`. -/
def xdir (i : Fin 3) : ℝ × Vel 3 := (0, EuclideanSpace.single i 1)

/-- The `X`-Laplacian of a function of `(s, X)`. -/
def lap (G : ℝ × Vel 3 → F) : ℝ × Vel 3 → F := fun p ↦ ∑ i, dd (xdir i) (dd (xdir i) G) p

/-- If `G` is smooth, then `dd u G` is smooth. -/
theorem contDiff_dd {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (u : ℝ × Vel 3) :
    ContDiff ℝ ∞ (dd u G) :=
  (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- If `G` is smooth, then the Laplacian of `G` is smooth. -/
theorem contDiff_lap {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (lap G) :=
  ContDiff.sum fun _ _ ↦ contDiff_dd (contDiff_dd hG _) _

/-- If `G` is smooth, then `lap^[m] G` is smooth. -/
theorem contDiff_lap_iter {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (m : ℕ) :
    ContDiff ℝ ∞ (lap^[m] G) := by
  induction m with
  | zero => exact hG
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_lap ih

/-- If `G` is smooth, then `dd u (dd w G)` equals `dd w (dd u G)`. -/
theorem dd_comm {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (u w : ℝ × Vel 3) :
    dd u (dd w G) = dd w (dd u G) := by
  funext p
  have hD : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have key : ∀ a b : ℝ × Vel 3, dd a (dd b G) p = fderiv ℝ (fderiv ℝ G) p a b := by
    intro a b
    change fderiv ℝ (fun q ↦ fderiv ℝ G q b) p a = _
    rw [fderiv_clm_apply (hD _) (differentiableAt_const b)]
    simp
  rw [key, key]
  exact ContDiffAt.isSymmSndFDerivAt hG.contDiffAt
    (by simp) _ _

/-- If `G` is smooth, then `dd u (lap G)` equals the Laplacian of `dd u G`. -/
theorem dd_lap {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (u : ℝ × Vel 3) :
    dd u (lap G) = lap (dd u G) := by
  funext p
  have hd : ∀ i, DifferentiableAt ℝ (dd (xdir i) (dd (xdir i) G)) p := fun i ↦
    ((contDiff_dd (contDiff_dd hG _) _).differentiable (by simp)) p
  have h1 : dd u (lap G) p = ∑ i, dd u (dd (xdir i) (dd (xdir i) G)) p := by
    change fderiv ℝ (fun q ↦ ∑ i, dd (xdir i) (dd (xdir i) G) q) p u = _
    rw [fderiv_fun_sum fun i _ ↦ hd i]
    simp [dd]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dd_comm (contDiff_dd hG _), dd_comm hG]

/-- If `G` is smooth, then `dd u (lap^[m] G)` equals `lap^[m] (dd u G)`. -/
theorem dd_lap_iter {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (u : ℝ × Vel 3) (m : ℕ) :
    dd u (lap^[m] G) = lap^[m] (dd u G) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      dd_lap (contDiff_lap_iter hG m), ih]

/-- `X`-derivatives of a slice are directional derivatives. -/
theorem fderiv_slice {G : ℝ × Vel 3 → F} (hG : Differentiable ℝ G) (τ : ℝ) (Y v : Vel 3) :
    fderiv ℝ (fun Y ↦ G (τ, Y)) Y v = dd (0, v) G (τ, Y) := by
  have hin : HasFDerivAt (fun Y : Vel 3 ↦ (τ, Y))
      ((0 : Vel 3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vel 3))) Y :=
    (hasFDerivAt_const τ Y).prodMk (hasFDerivAt_id Y)
  have h := ((hG (τ, Y)).hasFDerivAt.comp Y hin).fderiv
  have e : (fun Y ↦ G (τ, Y)) = G ∘ (fun Y ↦ (τ, Y)) := rfl
  rw [e, h]
  simp [dd]

/-- The Laplacian of a slice is the slice of `lap`. -/
theorem laplacian_slice {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (τ : ℝ) :
    Δ (fun Y ↦ G (τ, Y)) = fun Y ↦ lap G (τ, Y) := by
  rw [Background.LapAux.laplacian_eq_sum]
  funext X
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hD : Differentiable ℝ (fderiv ℝ fun Y ↦ G (τ, Y)) := by
    have h : ContDiff ℝ ∞ fun Y ↦ G (τ, Y) := hG.comp (contDiff_const.prodMk contDiff_id)
    exact (h.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have e : (fun Y ↦ fderiv ℝ (fun Y ↦ G (τ, Y)) Y (EuclideanSpace.single i 1)) =
      fun Y ↦ dd (xdir i) G (τ, Y) :=
      funext fun Y ↦ fderiv_slice (hG.differentiable (by simp)) τ Y _
  calc fderiv ℝ (fderiv ℝ fun Y ↦ G (τ, Y)) X (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)
      = fderiv ℝ (fun Y ↦ fderiv ℝ (fun Y ↦ G (τ, Y)) Y (EuclideanSpace.single i 1)) X
          (EuclideanSpace.single i 1) := by
        rw [fderiv_clm_apply (hD X) (differentiableAt_const _)]; simp
    _ = fderiv ℝ (fun Y ↦ dd (xdir i) G (τ, Y)) X (EuclideanSpace.single i 1) := by rw [e]
    _ = dd (xdir i) (dd (xdir i) G) (τ, X) :=
        fderiv_slice ((contDiff_dd hG _).differentiable (by simp)) τ X _

/-- If `G` is smooth, then the iterated Laplacian of `fun Y ↦ G (τ, Y)` at order `m` is given
pointwise by `fun Y ↦ (lap^[m] G) (τ, Y)`. -/
theorem lapIter_slice {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (m : ℕ) (τ : ℝ) :
    lapIter m (fun Y ↦ G (τ, Y)) = fun Y ↦ (lap^[m] G) (τ, Y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Background.LapAux.lapIter_succ, ih, laplacian_slice (contDiff_lap_iter hG m),
      Function.iterate_succ_apply']

/-- If `G` is differentiable, then the derivative of `fun τ ↦ G (τ, Y)` at `τ` is
`dd tdir G (τ, Y)`. -/
theorem hasDerivAt_slice {G : ℝ × Vel 3 → F} (hG : Differentiable ℝ G) (τ : ℝ) (Y : Vel 3) :
    HasDerivAt (fun τ ↦ G (τ, Y)) (dd tdir G (τ, Y)) τ := by
  have hin : HasDerivAt (fun τ : ℝ ↦ (τ, Y)) ((1 : ℝ), (0 : Vel 3)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ Y)
  exact (hG (τ, Y)).hasFDerivAt.comp_hasDerivAt τ hin

/-- **`∂_s Δᵐ_X = Δᵐ_X ∂_s`** for smooth functions of `(s, X)`. -/
theorem hasDerivAt_lapIter {G : ℝ × Vel 3 → F} (hG : ContDiff ℝ ∞ G) (m : ℕ) (τ : ℝ)
    (X : Vel 3) :
    HasDerivAt (fun τ ↦ lapIter m (fun Y ↦ G (τ, Y)) X)
      (lapIter m (fun Y ↦ dd tdir G (τ, Y)) X) τ := by
  have e : (fun τ ↦ lapIter m (fun Y ↦ G (τ, Y)) X) = fun τ ↦ (lap^[m] G) (τ, X) :=
    funext fun τ ↦ congrFun (lapIter_slice hG m τ) X
  rw [e, lapIter_slice (contDiff_dd hG tdir) m τ]
  have h := hasDerivAt_slice ((contDiff_lap_iter hG m).differentiable (by simp)) τ X
  rwa [dd_lap_iter hG] at h

end TimeCalc

/-! ### The `X^{2m}_η` energy identity -/

/-- The time derivative `∂_s W(s)` of a macro family. -/
def dtW (W : ℝ → MacroField) (s : ℝ) : MacroField := fun Y ↦ deriv (fun τ ↦ W τ Y) s

/-- **Macro families with locally uniform bounds**: smooth in `(s, X)`, with
`sup_{|s| ≤ T} ⟨X⟩^{η+2n} (|∇ⁿ_X W(s)|² + |∇ⁿ_X ∂_s W(s)|²)` integrable for all `T`, `n` (the
analogue of `IsRegularFamily`; `IsMacroFamily` does not give it, and without it the `Xⁿ_η` norm
of a smooth family with regular slices need not be differentiable in `s`). -/
def IsMacroFamilyLoc (η : ℝ) (W : ℝ → MacroField) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × Vel 3 ↦ W p.1 p.2) ∧
  ∀ (T : ℝ) (n : ℕ), ∫⁻ X, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
    (‖iteratedFDeriv ℝ n (W s) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W s) X‖ ^ 2)) < ⊤

/-- The pointwise quadratic form of `Xⁿ_η`, `⟨a_U, b_U⟩ + a_P b_P + (3/2) a_B b_B`. -/
def qf (a b : Vel 3 × ℝ × ℝ) : ℝ := ⟪a.1, b.1⟫ + a.2.1 * b.2.1 + 3 / 2 * (a.2.2 * b.2.2)

/-- The absolute value of `qf a b` is bounded above by `4 * (‖a‖ * ‖b‖)`. -/
theorem abs_qf_le (a b : Vel 3 × ℝ × ℝ) : |qf a b| ≤ 4 * (‖a‖ * ‖b‖) := by
  unfold qf
  have h1 : |⟪a.1, b.1⟫| ≤ ‖a‖ * ‖b‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_fst_le a) (norm_fst_le b) (norm_nonneg _) (norm_nonneg _))
  have ha1 : |a.2.1| ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have hb1 : |b.2.1| ≤ ‖b‖ := (norm_fst_le b.2).trans (norm_snd_le b)
  have ha2 : |a.2.2| ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have hb2 : |b.2.2| ≤ ‖b‖ := (norm_snd_le b.2).trans (norm_snd_le b)
  have h2 : |a.2.1 * b.2.1| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (norm_nonneg _)
  have h3 : |a.2.2 * b.2.2| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul]; exact mul_le_mul ha2 hb2 (abs_nonneg _) (norm_nonneg _)
  have h0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  calc |⟪a.1, b.1⟫ + a.2.1 * b.2.1 + 3 / 2 * (a.2.2 * b.2.2)|
      ≤ |⟪a.1, b.1⟫| + |a.2.1 * b.2.1| + 3 / 2 * |a.2.2 * b.2.2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        gcongr; exact abs_add_le _ _
    _ ≤ 4 * (‖a‖ * ‖b‖) := by linarith

/-- `fun p : (Vel 3 × ℝ × ℝ) × (Vel 3 × ℝ × ℝ) ↦ qf p.1 p.2` is continuous. -/
theorem continuous_qf : Continuous fun p : (Vel 3 × ℝ × ℝ) × (Vel 3 × ℝ × ℝ) ↦ qf p.1 p.2 := by
  unfold qf; fun_prop

/-- If the derivative of `u` at `s` is `u'`, then the derivative of `fun τ ↦ qf (u τ) (u τ)` at
`s` is `2 * qf u' (u s)`. -/
theorem hasDerivAt_qf {u : ℝ → Vel 3 × ℝ × ℝ} {u' : Vel 3 × ℝ × ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) : HasDerivAt (fun τ ↦ qf (u τ) (u τ)) (2 * qf u' (u s)) s := by
  have h1 : HasDerivAt (fun τ ↦ (u τ).1) u'.1 s :=
    (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hu
  have h2 : HasDerivAt (fun τ ↦ (u τ).2) u'.2 s :=
    (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hu
  have hP : HasDerivAt (fun τ ↦ (u τ).2.1) u'.2.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have hB : HasDerivAt (fun τ ↦ (u τ).2.2) u'.2.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have h := ((h1.inner ℝ h1).add (hP.mul hP)).add ((hB.mul hB).const_mul (3 / 2))
  refine h.congr_deriv ?_
  unfold qf
  rw [real_inner_comm (u s).1 u'.1]
  ring

/-- `Xⁿ_η` at even order as an integral of `qf`. -/
theorem XnInner_even_eq (Wt : SpatialWeight) (m : ℕ) (η ϖ : ℝ) {Wa Wb : MacroField}
    (ha : ContDiff ℝ ∞ Wa) (hb : ContDiff ℝ ∞ Wb) :
    XnInner Wt (2 * m) η ϖ Wa Wb = ∫ X, bracket X ^ η * (Wt.φ X ^ (2 * (2 * m)) *
      qf (lapIter m Wa X) (lapIter m Wb X) + ϖ * qf (Wa X) (Wb X)) := by
  unfold XnInner
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  have hU := fun {W : MacroField} (hW : ContDiff ℝ ∞ W) ↦
    Background.FMAux.lapIter_clm (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)) hW m
  have hP := fun {W : MacroField} (hW : ContDiff ℝ ∞ W) ↦
    Background.FMAux.lapIter_clm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW m
  have hB := fun {W : MacroField} (hW : ContDiff ℝ ∞ W) ↦
    Background.FMAux.lapIter_clm ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW m
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_snd'] at hU hP hB
  simp only [show Even (2 * m) from even_two_mul m, topPair, ite_true,
    Nat.mul_div_cancel_left m two_pos, macroPair, hU ha, hU hb, hP ha, hP hb, hB ha, hB hb, qf,
    id]

/-- If `|q| ≤ 4 * (x * y)`, then `2 * |q|` is bounded above by `4 * (y ^ 2 + x ^ 2)`. -/
theorem two_abs_le_bs {q x y : ℝ} (h : |q| ≤ 4 * (x * y)) : 2 * |q| ≤ 4 * (y ^ 2 + x ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

/-- If `|q| ≤ 4 * (x * x)`, then the absolute value of `q` is bounded above by `4 * (x ^ 2 + y ^
2)`. -/
theorem abs_le_sq_bs {q x : ℝ} (h : |q| ≤ 4 * (x * x)) (y : ℝ) : |q| ≤ 4 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg y]

/-- If `0 ≤ J` and `0 ≤ P`, then the absolute value of `J * (P * x + w * y)` is bounded above by
`J * (P * |x| + |w| * |y|)`. -/
theorem abs_weighted_le {J P x w y : ℝ} (hJ : 0 ≤ J) (hP : 0 ≤ P) :
    |J * (P * x + w * y)| ≤ J * (P * |x| + |w| * |y|) := by
  rw [abs_mul, abs_of_nonneg hJ]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hJ
  rw [abs_mul, abs_mul, abs_of_nonneg hP]

/-- **The `X^{2m}_η` energy identity** (BCGJVY §9.5; the weights of `Xⁿ_η` do not depend on
`s`): along a macro family with locally uniform bounds,
`d/ds ⟨W, W⟩_{X^{2m}_η} = 2 ⟨∂_s W, W⟩_{X^{2m}_η}`. With `n = 2k + 2, 2k` this is the identity
`d/ds ‖W‖²_{Z^{2k+2}} = 2⟨∂_s W, W⟩_{Z^{2k+2}}` of (9.49). -/
theorem hasDerivAt_XnInner_even (Wt : SpatialWeight) (m : ℕ) {η : ℝ} (ϖ : ℝ)
    {W : ℝ → MacroField} (hW : IsMacroFamilyLoc η W) (s : ℝ) :
    HasDerivAt (fun τ ↦ XnInner Wt (2 * m) η ϖ (W τ) (W τ))
      (2 * XnInner Wt (2 * m) η ϖ (dtW W s) (W s)) s := by
  set G : ℝ × Vel 3 → Vel 3 × ℝ × ℝ := fun p ↦ W p.1 p.2 with hGdef
  have hG : ContDiff ℝ ∞ G := hW.1
  have hdt : ∀ τ, dtW W τ = fun Y ↦ TimeCalc.dd TimeCalc.tdir G (τ, Y) :=
    fun τ ↦ funext fun Y ↦ (TimeCalc.hasDerivAt_slice (hG.differentiable (by simp)) τ Y).deriv
  have hslice (τ : ℝ) : ContDiff ℝ ∞ (fun Y : Vel 3 ↦ (τ, Y)) :=
    contDiff_const.prodMk contDiff_id
  have hsl : ∀ τ, ContDiff ℝ ∞ (W τ) := fun τ ↦ by
    have h := hG.comp (hslice τ)
    simpa only [Function.comp_def, hGdef] using h
  have hsl' : ∀ τ, ContDiff ℝ ∞ (dtW W τ) := fun τ ↦ by
    have h := (TimeCalc.contDiff_dd hG TimeCalc.tdir).comp (hslice τ)
    simpa only [hdt, Function.comp_def] using h
  -- the integrands
  set I : ℝ → Vel 3 → ℝ := fun τ X ↦ bracket X ^ η * (Wt.φ X ^ (2 * (2 * m)) *
    qf (lapIter m (W τ) X) (lapIter m (W τ) X) + ϖ * qf (W τ X) (W τ X)) with hI
  set I' : ℝ → Vel 3 → ℝ := fun τ X ↦ bracket X ^ η * (Wt.φ X ^ (2 * (2 * m)) *
    (2 * qf (lapIter m (dtW W τ) X) (lapIter m (W τ) X)) +
      ϖ * (2 * qf (dtW W τ X) (W τ X))) with hI'
  have hd : ∀ X τ, HasDerivAt (fun τ ↦ I τ X) (I' τ X) τ := by
    intro X τ
    have hu : HasDerivAt (fun τ ↦ lapIter m (W τ) X) (lapIter m (dtW W τ) X) τ := by
      rw [hdt]; exact TimeCalc.hasDerivAt_lapIter hG m τ X
    have hv : HasDerivAt (fun τ ↦ W τ X) (dtW W τ X) τ := by
      rw [hdt]; exact TimeCalc.hasDerivAt_slice (hG.differentiable (by simp)) τ X
    exact (((hasDerivAt_qf hu).const_mul _).add ((hasDerivAt_qf hv).const_mul ϖ)).const_mul _
  -- continuity
  have cJ : Continuous fun X : Vel 3 ↦ bracket X ^ η :=
    continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne'
  have cφ : Continuous Wt.φ := Wt.contDiff.continuous
  have cL : ∀ τ, Continuous (lapIter m (W τ)) := fun τ ↦
    (Background.LapAux.contDiff_lapIter (hsl τ) m).continuous
  have cL' : ∀ τ, Continuous (lapIter m (dtW W τ)) := fun τ ↦
    (Background.LapAux.contDiff_lapIter (hsl' τ) m).continuous
  have cq : ∀ {f g : Vel 3 → Vel 3 × ℝ × ℝ}, Continuous f → Continuous g →
      Continuous fun X ↦ qf (f X) (g X) := fun hf hg ↦ (continuous_qf.comp (hf.prodMk hg) :)
  have cI : ∀ τ, Continuous (I τ) := fun τ ↦
    cJ.mul (((cφ.pow _).mul (cq (cL τ) (cL τ))).add
      (continuous_const.mul (cq (hsl τ).continuous (hsl τ).continuous)))
  have cI' : Continuous (I' s) :=
    cJ.mul (((cφ.pow _).mul (continuous_const.mul (cq (cL' s) (cL s)))).add
      (continuous_const.mul (continuous_const.mul (cq (hsl' s).continuous (hsl s).continuous))))
  -- the dominating function
  obtain ⟨cφ0, Cφ, C1, hcφ, -, hφb⟩ := Background.SpAux.phi_bounds Wt
  set T := |s| + 1
  set H : ℕ → ℝ → Vel 3 → ℝ := fun n τ X ↦ bracket X ^ (η + 2 * (n : ℝ)) *
    (‖iteratedFDeriv ℝ n (W τ) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W τ) X‖ ^ 2) with hH
  set S : ℕ → Vel 3 → ℝ≥0∞ := fun n X ↦ ⨆ τ ∈ Icc (-T) T, ENNReal.ofReal (H n τ X) with hS
  have mS : ∀ n, Measurable (S n) := fun n ↦ measurable_biSup_ofReal (fun τ ↦
    (continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne').mul
      ((((hsl τ).continuous_iteratedFDeriv (m := n) (by simp)).norm.pow 2).add
        (((hsl' τ).continuous_iteratedFDeriv (m := n) (by simp)).norm.pow 2))) _
  have fS : ∀ n, ∫⁻ X, S n X ≠ ⊤ := fun n ↦ (hW.2 T n).ne
  set D := 4 * 9 ^ m * Cφ ^ (2 * (2 * m)) + 4 * |ϖ|
  set A : Vel 3 → ℝ := fun X ↦ D * ((S (2 * m) X).toReal + (S 0 X).toReal)
  have hA : Integrable A :=
    ((integrable_toReal_of_lintegral_ne_top (mS _).aemeasurable (fS _)).add
      (integrable_toReal_of_lintegral_ne_top (mS _).aemeasurable (fS _))).const_mul D
  have hb : ∀ᵐ X ∂(volume : Measure (Vel 3)), ∀ τ ∈ ball s 1, |I τ X| ≤ A X ∧ |I' τ X| ≤ A X := by
    filter_upwards [ae_lt_top' (mS (2 * m)).aemeasurable (fS _),
      ae_lt_top' (mS 0).aemeasurable (fS _)] with X h2 h0 τ hτ
    rw [mem_ball, Real.dist_eq, abs_lt] at hτ
    have hτT : τ ∈ Icc (-T) T := ⟨by linarith [neg_abs_le s, hτ.1],
      by linarith [le_abs_self s, hτ.2]⟩
    have e2 : H (2 * m) τ X ≤ (S (2 * m) X).toReal :=
      le_toReal_biSup (f := fun τ ↦ H (2 * m) τ X) h2.ne hτT
    have e0 : H 0 τ X ≤ (S 0 X).toReal := le_toReal_biSup (f := fun τ ↦ H 0 τ X) h0.ne hτT
    have s2 : 0 ≤ (S (2 * m) X).toReal := ENNReal.toReal_nonneg
    have s0 : 0 ≤ (S 0 X).toReal := ENNReal.toReal_nonneg
    have hJ : 0 < bracket X := bracket_pos X
    have hJη : 0 ≤ bracket X ^ η := Real.rpow_nonneg hJ.le _
    obtain ⟨hφl, hφu, -⟩ := hφb X
    have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) hφl
    have hΦ : 0 ≤ Wt.φ X ^ (2 * (2 * m)) := pow_nonneg hφ0 _
    have hJφ : bracket X ^ η * Wt.φ X ^ (2 * (2 * m)) ≤
        Cφ ^ (2 * (2 * m)) * bracket X ^ (η + 2 * ((2 * m : ℕ) : ℝ)) := by
      have e : bracket X ^ (η + 2 * ((2 * m : ℕ) : ℝ)) = bracket X ^ η * bracket X ^ (2 * (2 *
          m)) := by
        rw [Real.rpow_add hJ, ← Real.rpow_natCast]; push_cast; ring_nf
      have h2' : Wt.φ X ^ (2 * (2 * m)) ≤ (Cφ * bracket X) ^ (2 * (2 * m)) :=
        pow_le_pow_left₀ hφ0 hφu _
      rw [e, mul_pow] at *
      calc bracket X ^ η * Wt.φ X ^ (2 * (2 * m))
          ≤ bracket X ^ η * (Cφ ^ (2 * (2 * m)) * bracket X ^ (2 * (2 * m))) :=
            mul_le_mul_of_nonneg_left h2' hJη
        _ = _ := by ring
    have hC : 0 ≤ Cφ ^ (2 * (2 * m)) := Even.pow_nonneg (even_two_mul _) Cφ
    set a := ‖lapIter m (W τ) X‖
    set a' := ‖lapIter m (dtW W τ) X‖
    set b := ‖W τ X‖
    set b' := ‖dtW W τ X‖
    set N := ‖iteratedFDeriv ℝ (2 * m) (W τ) X‖
    set N' := ‖iteratedFDeriv ℝ (2 * m) (dtW W τ) X‖
    have ha : a ≤ 3 ^ m * N := Background.LapAux.norm_lapIter_le (hsl τ) m X
    have ha' : a' ≤ 3 ^ m * N' := Background.LapAux.norm_lapIter_le (hsl' τ) m X
    have hN : a ^ 2 + a' ^ 2 ≤ 9 ^ m * (N ^ 2 + N' ^ 2) := by
      have h9 : (9 : ℝ) ^ m = (3 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have q1 : a ^ 2 ≤ (3 ^ m * N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
      have q2 : a' ^ 2 ≤ (3 ^ m * N') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha' 2
      rw [h9]; nlinarith
    have hH2 : H (2 * m) τ X = bracket X ^ (η + 2 * ((2 * m : ℕ) : ℝ)) * (N ^ 2 + N' ^ 2) := rfl
    have hH0 : H 0 τ X = bracket X ^ η * (b ^ 2 + b' ^ 2) := by
      simp only [hH, norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, add_zero, b, b']
    set R := bracket X ^ η * (Wt.φ X ^ (2 * (2 * m)) * (4 * (a ^ 2 + a' ^ 2)) +
      |ϖ| * (4 * (b ^ 2 + b' ^ 2)))
    have hRA : R ≤ A X := by
      have t1 : bracket X ^ η * Wt.φ X ^ (2 * (2 * m)) * (4 * (a ^ 2 + a' ^ 2)) ≤
          4 * 9 ^ m * Cφ ^ (2 * (2 * m)) * (S (2 * m) X).toReal := by
        calc _ ≤ (Cφ ^ (2 * (2 * m)) * bracket X ^ (η + 2 * ((2 * m : ℕ) : ℝ))) *
              (4 * (9 ^ m * (N ^ 2 + N' ^ 2))) :=
              mul_le_mul hJφ (by linarith) (by positivity) (by positivity)
          _ = 4 * 9 ^ m * Cφ ^ (2 * (2 * m)) * H (2 * m) τ X := by rw [hH2]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
      have t2 : bracket X ^ η * (|ϖ| * (4 * (b ^ 2 + b' ^ 2))) ≤ 4 * |ϖ| * (S 0 X).toReal := by
        calc _ = 4 * |ϖ| * H 0 τ X := by rw [hH0]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e0 (by positivity)
      have t3 : 4 * 9 ^ m * Cφ ^ (2 * (2 * m)) * (S (2 * m) X).toReal + 4 * |ϖ| * (S 0 X).toReal
          ≤ A X := by
        have f1 : 0 ≤ 4 * 9 ^ m * Cφ ^ (2 * (2 * m)) * (S 0 X).toReal := by positivity
        have f2 : 0 ≤ 4 * |ϖ| * (S (2 * m) X).toReal := by positivity
        have e : A X = 4 * 9 ^ m * Cφ ^ (2 * (2 * m)) * (S (2 * m) X).toReal +
            4 * 9 ^ m * Cφ ^ (2 * (2 * m)) * (S 0 X).toReal +
            4 * |ϖ| * (S (2 * m) X).toReal + 4 * |ϖ| * (S 0 X).toReal := by
          simp only [A, D]; ring
        linarith
      have e : R = bracket X ^ η * Wt.φ X ^ (2 * (2 * m)) * (4 * (a ^ 2 + a' ^ 2)) +
          bracket X ^ η * (|ϖ| * (4 * (b ^ 2 + b' ^ 2))) := by simp only [R]; ring
      linarith
    have q1 := abs_qf_le (lapIter m (W τ) X) (lapIter m (W τ) X)
    have q2 := abs_qf_le (W τ X) (W τ X)
    have q3 := abs_qf_le (lapIter m (dtW W τ) X) (lapIter m (W τ) X)
    have q4 := abs_qf_le (dtW W τ X) (W τ X)
    have hϖ := abs_nonneg ϖ
    constructor
    · refine (abs_weighted_le hJη hΦ).trans (hRA.trans' ?_)
      refine mul_le_mul_of_nonneg_left ?_ hJη
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_le_sq_bs q1 a') hΦ)
        (mul_le_mul_of_nonneg_left (abs_le_sq_bs q2 b') hϖ)
    · refine (abs_weighted_le hJη hΦ).trans (hRA.trans' ?_)
      refine mul_le_mul_of_nonneg_left ?_ hJη
      rw [abs_mul, abs_mul, abs_two]
      have k3 := two_abs_le_bs q3
      have k4 := two_abs_le_bs q4
      exact add_le_add (mul_le_mul_of_nonneg_left k3 hΦ) (mul_le_mul_of_nonneg_left k4 hϖ)
  have hε : (0 : ℝ) < 1 := one_pos
  obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hε)
    (Eventually.of_forall fun τ ↦ (cI τ).aestronglyMeasurable)
    (hA.mono' (cI s).aestronglyMeasurable (hb.mono fun X hX ↦ (hX s (mem_ball_self hε)).1))
    cI'.aestronglyMeasurable (hb.mono fun X hX τ hτ ↦ (hX τ hτ).2) hA
    (Eventually.of_forall fun X τ _ ↦ hd X τ)
  have e1 : (fun τ ↦ XnInner Wt (2 * m) η ϖ (W τ) (W τ)) = fun τ ↦ ∫ X, I τ X :=
    funext fun τ ↦ XnInner_even_eq Wt m η ϖ (hsl τ) (hsl τ)
  rw [e1, XnInner_even_eq Wt m η ϖ (hsl' s) (hsl s), ← integral_const_mul]
  refine hD.congr_deriv (integral_congr_ae (Eventually.of_forall fun X ↦ ?_))
  simp only [hI']; ring

end KineticTheory.Implosion
