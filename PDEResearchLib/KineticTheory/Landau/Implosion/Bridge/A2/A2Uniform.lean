import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.A2.A2Assembly
import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.A2.A2Macro
import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.A2.Representation.A2Norm
import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.TestFields
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarAux

/-!
# Uniform bounds on the time derivatives of `A₂(W₁)` (the conjunct `A2_uniform`)

For `A₂(W₁)(s) = Re U(s)`, `U = Σₗ αₗ Oₗ + Σᵢ ∫₀ˢ cᵢ(s') Ohᵢ(s − s') ds'` (`Ufn`), the time
derivatives are given by the explicit formula (`iteratedDeriv_Ufn`)
`∂ₛʲU(s) = Σₗ αₗ ∂ʲOₗ(s) + Σᵢ (Σ_{m<j} cᵢ^{(m)}(s) ∂^{j−1−m}Ohᵢ(0) + ∫₀ˢ cᵢ(s') ∂ʲOhᵢ(s − s') ds')`
(Leibniz rule `hasDerivAt_duhamel`). On `[0, T]` all orbit factors vanish off a fixed ball and
are bounded with all their `X`-derivatives (compactness), and spatial derivatives pass under the
Duhamel integral (`iteratedFDeriv_intervalIntegral`), so all `X`-derivatives of `∂ₛʲA₂(W₁)(s)`
are bounded by `K · (|α| + sup_{[0,T]} |c| + Σ_{m<j} sup_{[0,T]} |c^{(m)}|)`; the `Xⁿ_η` norm of a
field supported in a fixed ball is controlled by such pointwise bounds (`XnNorm_le_of_ball`).
The main result is `uniform_bound_reUfn`; with `abs_kCoef_le_bar` (`|cᵢ(f)| ≲ ‖f‖_{X⁰_{η̄}}`)
it gives `A2_uniform` in `A2Main.exists_A2_full`.
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow)
open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open KineticTheory.Landau.Implosion
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability (CompactParam.contDiff_slice_iter)
open FluidEquations.CompressibleEuler.Implosion.LinearStability (St5 wNormSq)
open KineticTheory.Implosion.CutoffDensity (xnDens XnInner_eq_integral continuous_xnDens wjet
  wjet_nonneg)

/-! ### Calculus of Duhamel integrals -/

section Calculus

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **Leibniz rule for Duhamel integrals**:
`(d/ds) ∫₀ˢ c(s') g(s − s') ds' = c(s) g(0) + ∫₀ˢ c(s') g'(s − s') ds'`. -/
theorem hasDerivAt_duhamel {c : ℝ → ℝ} {g : ℝ → G} (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g)
    (s : ℝ) :
    HasDerivAt (fun τ => ∫ s' in (0 : ℝ)..τ, c s' • g (τ - s'))
      (c s • g 0 + ∫ s' in (0 : ℝ)..s, c s' • deriv g (s - s')) s := by
  set H : ℝ × ℝ → G := fun p => ∫ s' in (0 : ℝ)..p.2, c s' • g (p.1 - s') with hHdef
  have hHe : H = fun p => p.2 • ∫ u in (0 : ℝ)..1, c (p.2 * u) • g (p.1 - p.2 * u) := by
    funext p
    have h := duhamel_eq_scaled c (fun t => g (p.1 - p.2 + t)) p.2
    have e1 : (fun s' => c s' • g (p.1 - s')) = fun s' => c s' • g (p.1 - p.2 + (p.2 - s')) :=
      funext fun s' => by congr 2; ring
    have e2 : (fun u => c (p.2 * u) • g (p.1 - p.2 * u)) =
        fun u => c (p.2 * u) • g (p.1 - p.2 + (p.2 - p.2 * u)) :=
      funext fun u => by congr 2; ring
    simp only [hHdef, e1, e2]
    exact h
  have hF : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => c (q.1.2 * q.2) • g (q.1.1 - q.1.2 * q.2) :=
    (hc.comp (contDiff_fst.snd.mul contDiff_snd)).smul
      (hg.comp (contDiff_fst.fst.sub (contDiff_fst.snd.mul contDiff_snd)))
  have hI := ParametricIntervalIntegral.contDiffOn_infty_intervalIntegral (U := univ)
    isOpen_univ (F := fun q : (ℝ × ℝ) × ℝ => c (q.1.2 * q.2) • g (q.1.1 - q.1.2 * q.2))
    hF.contDiffOn 0 1
  have hH : ContDiff ℝ ∞ H := by
    rw [hHe]; exact contDiff_snd.smul (contDiffOn_univ.1 hI)
  have hHd : HasFDerivAt H (fderiv ℝ H (s, s)) (s, s) :=
    (hH.differentiable (by simp) (s, s)).hasFDerivAt
  have hF2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.2 • g (q.1 - q.2) :=
    (hc.comp contDiff_snd).smul (hg.comp (contDiff_fst.sub contDiff_snd))
  -- the partial derivative in the first variable
  have hγ1 : HasDerivAt (fun a : ℝ => (a, s)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s s)
  have h1 : HasDerivAt (fun a => H (a, s)) (fderiv ℝ H (s, s) ((1 : ℝ), (0 : ℝ))) s :=
    hHd.comp_hasDerivAt (f := fun a : ℝ => (a, s)) s hγ1
  have h1' : HasDerivAt (fun a => H (a, s)) (∫ y in (0 : ℝ)..s, c y • deriv g (s - y)) s := by
    have h := ParametricIntervalIntegral.hasDerivAt_intervalIntegral (U := univ) isOpen_univ
      (F := fun q : ℝ × ℝ => c q.2 • g (q.1 - q.2))
      (hF2.of_le (by exact_mod_cast le_top)).contDiffOn (mem_univ s) 0 s
    refine h.congr_deriv (intervalIntegral.integral_congr fun y _ => ?_)
    have hgd : HasDerivAt g (deriv g (s - y)) (s - y) :=
      (hg.differentiable (by simp) (s - y)).hasDerivAt
    exact ((hgd.comp_sub_const s y).const_smul (c y)).deriv
  -- the partial derivative in the second variable
  have hγ2 : HasDerivAt (fun b : ℝ => (s, b)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s s).prodMk (hasDerivAt_id' s)
  have h2 : HasDerivAt (fun b => H (s, b)) (fderiv ℝ H (s, s) ((0 : ℝ), (1 : ℝ))) s :=
    hHd.comp_hasDerivAt (f := fun b : ℝ => (s, b)) s hγ2
  have h2' : HasDerivAt (fun b => H (s, b)) (c s • g (s - s)) s :=
    ((hF2.continuous.comp (continuous_const.prodMk continuous_id) :
      Continuous fun s' => c s' • g (s - s')).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hγ3 : HasDerivAt (fun τ : ℝ => (τ, τ)) ((1 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_id' s)
  have hm : HasDerivAt (fun τ => H (τ, τ)) (fderiv ℝ H (s, s) ((1 : ℝ), (1 : ℝ))) s :=
    hHd.comp_hasDerivAt (f := fun τ : ℝ => (τ, τ)) s hγ3
  have e : fderiv ℝ H (s, s) ((1 : ℝ), (1 : ℝ)) =
      fderiv ℝ H (s, s) ((1 : ℝ), (0 : ℝ)) + fderiv ℝ H (s, s) ((0 : ℝ), (1 : ℝ)) := by
    rw [← map_add]; simp
  rw [e, h1.unique h1', h2.unique h2', sub_self, add_comm] at hm
  exact hm

/-- **Spatial derivatives under the integral sign** for a jointly `C^∞` integrand. -/
theorem iteratedFDeriv_intervalIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E × ℝ → G} (hF : ContDiff ℝ ∞ F) (a b : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∫ y in a..b, F (x, y)) =
      fun x => ∫ y in a..b, iteratedFDeriv ℝ n (fun x' => F (x', y)) x := by
  induction n with
  | zero =>
    funext x
    have hc : Continuous fun y => F (x, y) := hF.continuous.comp (continuous_const.prodMk
      continuous_id)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E G).symm.toLinearIsometry.intervalIntegral_comp_comm
      _).symm
  | succ n ih =>
    funext x
    have hD := CompactParam.contDiff_slice_iter hF n
    have hD1 : ContDiffOn ℝ 1 (fun p : E × ℝ => iteratedFDeriv ℝ n (fun y => F (y, p.2)) p.1)
        (univ ×ˢ univ) := (hD.of_le (by exact_mod_cast le_top)).contDiffOn
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (ParametricIntervalIntegral.hasFDerivAt_intervalIntegral isOpen_univ hD1 (mem_univ x) a
        b).fderiv]
    refine (LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ)
      (E := E →L[ℝ] (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G))
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) G)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) G).symm.toLinearIsometry
      _).symm.trans ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [← (ParametricIntervalIntegral.hasFDerivAt_slice_fst isOpen_univ hD1 (mem_univ x)
      y).fderiv]
    rfl

end Calculus

/-- **Spatial derivatives of a Duhamel integral**:
`|Dᵐ_X ∫₀ˢ c(s') O(s − s', X) ds'| ≤ s · sup|c| · sup_{τ ∈ [0,s]} |Dᵐ_X O(τ, X)|`. -/
theorem norm_iteratedFDeriv_duhFn_le {c : ℝ → ℝ} {O : ℝ → R3 → St5} (hc : ContDiff ℝ ∞ c)
    (hO : ContDiff ℝ ∞ fun q : ℝ × R3 => O q.1 q.2) (m : ℕ) {s A B : ℝ} (hs : 0 ≤ s)
    (hA : 0 ≤ A) (X : R3) (hcA : ∀ s' ∈ Icc 0 s, |c s'| ≤ A)
    (hB : ∀ τ ∈ Icc 0 s, ‖iteratedFDeriv ℝ m (O τ) X‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (duhFn c O s) X‖ ≤ s * (A * B) := by
  set F : R3 × ℝ → St5 := fun p => c p.2 • O (s - p.2) p.1 with hFdef
  have hF : ContDiff ℝ ∞ F := (hc.comp contDiff_snd).smul
    (hO.comp ((contDiff_const.sub contDiff_snd).prodMk contDiff_fst))
  have e : duhFn c O s = fun X => ∫ y in (0 : ℝ)..s, F (X, y) := rfl
  rw [e, iteratedFDeriv_intervalIntegral hF 0 s m]
  beta_reduce
  have hb : ∀ y ∈ Set.uIoc (0 : ℝ) s, ‖iteratedFDeriv ℝ m (fun x' => F (x', y)) X‖ ≤ A * B := by
    intro y hy
    rw [uIoc_of_le hs] at hy
    have hOy : ContDiff ℝ ∞ (O (s - y)) := hO.comp (contDiff_const.prodMk contDiff_id)
    have e2 : (fun x' => F (x', y)) = fun x' => c y • O (s - y) x' := rfl
    rw [e2, iteratedFDeriv_const_smul_apply' (hOy.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs]
    have h1 := hcA y ⟨hy.1.le, hy.2⟩
    have h2 := hB (s - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact mul_le_mul h1 h2 (norm_nonneg _) hA
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg hs] at h
  linarith

/-! ### `Xⁿ_η` norms of fields supported in a fixed ball -/

/-- **Pointwise bounds give `Xⁿ_η` bounds** for fields supported in a fixed ball. -/
theorem XnNorm_le_of_ball (Wt : SpatialWeight) (n : ℕ) (η ϖ R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : MacroField) (B : ℝ), 0 ≤ B → ContDiff ℝ ∞ f →
      (∀ X : Vel 3, R < ‖X‖ → f X = 0) →
      (∀ m ≤ n, ∀ X : Vel 3, ‖X‖ ≤ R → ‖iteratedFDeriv ℝ m f X‖ ≤ B) →
      XnNorm Wt n η ϖ f ≤ C * B := by
  obtain ⟨C₀, hC₀, hC⟩ := CutoffDensity.abs_xnDens_le Wt n η ϖ
  set w : Vel 3 → ℝ := fun X => bracket X ^ η * (∑ i ∈ Finset.range (n + 1), bracket X ^ i) ^ 2
  have hjc : Continuous fun X : Vel 3 => bracket X := by
    unfold bracket; fun_prop
  have hw : Continuous w := (continuous_bracket_rpow η).mul
    ((continuous_finsetSum _ fun i _ => hjc.pow i).pow 2)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Vel 3) R).exists_bound_of_continuousOn
    hw.continuousOn
  set V := volume.real (Metric.closedBall (0 : Vel 3) R)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨√(C₀ * |K| * V), Real.sqrt_nonneg _, fun f B hB hf hsupp hder => ?_⟩
  have hpt : ∀ X, |xnDens Wt n η ϖ f f X| ≤
      (Metric.closedBall (0 : Vel 3) R).indicator (fun _ => C₀ * |K| * B ^ 2) X := by
    intro X
    by_cases hX : X ∈ Metric.closedBall (0 : Vel 3) R
    · rw [indicator_of_mem hX]
      have hXR : ‖X‖ ≤ R := by simpa using hX
      have hj : wjet n f X ≤ B * ∑ i ∈ Finset.range (n + 1), bracket X ^ i := by
        unfold wjet
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left
          (hder i (by simp only [Finset.mem_range] at hi; omega) X hXR)
          (pow_nonneg (bracket_pos X).le _)
      have hwK : w X ≤ |K| := (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hK X hX :
        |w X| ≤ K).trans (le_abs_self K))
      have hw0 := wjet_nonneg n f X
      have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) η).le
      have hS : 0 ≤ B * ∑ i ∈ Finset.range (n + 1), bracket X ^ i :=
        mul_nonneg hB (Finset.sum_nonneg fun i _ => pow_nonneg (bracket_pos X).le _)
      calc |xnDens Wt n η ϖ f f X| ≤ C₀ * (bracket X ^ η * (wjet n f X * wjet n f X)) :=
            hC f f hf hf X
        _ ≤ C₀ * (bracket X ^ η * ((B * ∑ i ∈ Finset.range (n + 1), bracket X ^ i) *
            (B * ∑ i ∈ Finset.range (n + 1), bracket X ^ i))) := by gcongr
        _ = C₀ * w X * B ^ 2 := by simp only [w]; ring
        _ ≤ C₀ * |K| * B ^ 2 := by gcongr
    · rw [indicator_of_notMem hX]
      have hXR : R < ‖X‖ := by simpa using hX
      have h0 : wjet n f X = 0 := Finset.sum_eq_zero fun i _ => by
        rw [iteratedFDeriv_eq_zero_far hsupp i hXR, norm_zero, mul_zero]
      have := hC f f hf hf X
      rw [h0] at this
      simpa using this
  have hgi : Integrable ((Metric.closedBall (0 : Vel 3) R).indicator
      fun _ => C₀ * |K| * B ^ 2) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hfi : Integrable (xnDens Wt n η ϖ f f) :=
    hgi.mono' (continuous_xnDens Wt n η ϖ hf hf).aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hpt X)
  have hI : XnInner Wt n η ϖ f f ≤ C₀ * |K| * V * B ^ 2 := by
    rw [XnInner_eq_integral]
    refine (integral_mono hfi hgi fun X => (le_abs_self _).trans (hpt X)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    ring
  rw [XnNorm]
  calc √(XnInner Wt n η ϖ f f) ≤ √(C₀ * |K| * V * B ^ 2) := Real.sqrt_le_sqrt hI
    _ = √(C₀ * |K| * V) * B := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]

/-! ### The coefficients `cᵢ` in `X⁰_{η̄}` -/

/-- `|cᵢ(f)| ≲ ‖f‖_{X⁰_{η̄}}` (the pairing with `gᵢ` has weight `⟨X⟩^{η_} ≤ ⟨X⟩^{η̄}`). -/
theorem abs_kCoef_le_bar (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r) {ϖ : ℝ}
    (hϖ : 0 < ϖ) : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ f : MacroField, IsMacroRegular (etaBar P.r) f →
      ∀ i, |kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f i| ≤
        Kc * XnNorm (stdWt P) 0 (etaBar P.r) ϖ f := by
  set η := stdEtaLow P γ
  have hη : η ≤ etaBar P.r := (stdEtaLow_mem P hadm).2.le
  set G : Fin (stdData P hadm).N → ℝ := fun i => √(∫ X, bracket X ^ η *
    wNormSq (((stdData P hadm).g i : R3 → St5) X))
  set Kc := ∑ i, (stdData P hadm).M * G i * √(3 / 2 * ϖ⁻¹)
  have hG : ∀ i, 0 ≤ G i := fun i => Real.sqrt_nonneg _
  refine ⟨Kc, Finset.sum_nonneg fun i _ => by
    have := (stdData P hadm).M_nonneg; have := hG i; positivity, fun f hf i => ?_⟩
  have hfc : Continuous f := hf.1.continuous
  have hfi := integrable_macroPair_of_regular hη hf
  have hfi' := integrable_macroPair_of_regular le_rfl hf
  obtain ⟨hint, hle⟩ := integral_sqW_le_bs (stdWt P) 0 (etaBar P.r) hϖ hf
  have hmp : ∀ X, 0 ≤ macroPair id id f f X := fun X => by
    simp only [macroPair, id]
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (f X).2.2, sq_nonneg (f X).2.1, sq_nonneg ‖(f X).1‖]
  have hj1 : ∀ X : Vel 3, 1 ≤ bracket X := fun X => by
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖X‖])
  have hpair : ∫ X, bracket X ^ η * macroPair id id f f X ≤
      3 / 2 * (ϖ⁻¹ * XnInner (stdWt P) 0 (etaBar P.r) ϖ f f) := by
    refine (integral_mono hfi hfi' fun X => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (hj1 X) hη) (hmp X)).trans ?_
    refine (integral_mono hfi' (hint.const_mul (3 / 2)) fun X => ?_).trans ?_
    · have hj := (Real.rpow_pos_of_pos (bracket_pos X) (etaBar P.r)).le
      simp only [macroPair, id]
      rw [real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg (f X).2.2, mul_nonneg hj (sq_nonneg (f X).2.2)]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hle) (by norm_num)
  have hX : √(∫ X, bracket X ^ η * macroPair id id f f X) ≤
      √(3 / 2 * ϖ⁻¹) * XnNorm (stdWt P) 0 (etaBar P.r) ϖ f := by
    rw [XnNorm, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc : |kCoef η (stdData P hadm).M (stdData P hadm).g f i| ≤
      (stdData P hadm).M * G i * √(∫ X, bracket X ^ η * macroPair id id f f X) := by
    simp only [kCoef]
    rw [pair0Ext_apply η _ _ hfc, abs_mul, abs_of_nonneg (stdData P hadm).M_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pair0_le η
      ((stdData P hadm).g i).2.1.continuous ((stdData P hadm).g i).2.2.1 hfc hfi)
      (stdData P hadm).M_nonneg
  have hM := (stdData P hadm).M_nonneg
  calc |kCoef η (stdData P hadm).M (stdData P hadm).g f i|
      ≤ (stdData P hadm).M * G i * (√(3 / 2 * ϖ⁻¹) * XnNorm (stdWt P) 0 (etaBar P.r) ϖ f) :=
        hc.trans (mul_le_mul_of_nonneg_left hX (mul_nonneg hM (hG i)))
    _ = ((stdData P hadm).M * G i * √(3 / 2 * ϖ⁻¹)) * XnNorm (stdWt P) 0 (etaBar P.r) ϖ f := by
        ring
    _ ≤ Kc * XnNorm (stdWt P) 0 (etaBar P.r) ϖ f := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum (f := fun i => (stdData P hadm).M * G i * √(3 / 2 * ϖ⁻¹))
          (fun j _ => by have := hG j; positivity) (Finset.mem_univ i)

/-! ### Time derivatives of `U` -/

section TimeDerivatives

/-- The `j`-th time derivative `∂_τʲ G(τ, X)` of a family of fields. -/
def dT (G : ℝ → R3 → St5) (j : ℕ) (τ : ℝ) (X : R3) : St5 :=
  iteratedDeriv j (fun t => G t X) τ

/-- `dT G 0` equals `G`. -/
theorem dT_zero (G : ℝ → R3 → St5) : dT G 0 = G := by
  funext τ X; simp [dT]

variable {G : ℝ → R3 → St5}

/-- If `fun q : ℝ × R3 => G q.1 q.2` is smooth, then `fun q : ℝ × R3 => dT G j q.1 q.2` is smooth.
-/
theorem contDiff_dT (hG : ContDiff ℝ ∞ fun q : ℝ × R3 => G q.1 q.2) (j : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × R3 => dT G j q.1 q.2 :=
  contDiff_iteratedDeriv_fst hG j

/-- If `g` is smooth, then the derivative of `iteratedDeriv j g` at `τ` is `iteratedDeriv (j + 1)
g τ`. -/
theorem hasDerivAt_iteratedDeriv_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (j : ℕ) (τ : ℝ) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g τ) τ := by
  rw [iteratedDeriv_succ]
  exact (hg.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
    τ).hasDerivAt

/-- If `fun q : ℝ × R3 => G q.1 q.2` is smooth, then the derivative of `fun t => dT G j t X` at
`τ` is `dT G (j + 1) τ X`. -/
theorem hasDerivAt_dT (hG : ContDiff ℝ ∞ fun q : ℝ × R3 => G q.1 q.2) (j : ℕ) (τ : ℝ)
    (X : R3) : HasDerivAt (fun t => dT G j t X) (dT G (j + 1) τ X) τ :=
  hasDerivAt_iteratedDeriv_of_contDiff (hG.comp (contDiff_id.prodMk contDiff_const)) j τ

/-- If `g` is smooth, then the derivative of order `j` of `fun τ => L (g τ)` is given pointwise by
`fun τ => L (iteratedDeriv j g τ)`. -/
theorem iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E}
    (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    iteratedDeriv j (fun τ => L (g τ)) = fun τ => L (iteratedDeriv j g τ) := by
  induction j with
  | zero => funext τ; simp
  | succ j ih =>
    funext τ
    rw [iteratedDeriv_succ, ih]
    exact (L.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_iteratedDeriv_of_contDiff hg j τ)).deriv

variable {L N : ℕ} {O : Fin L → ℝ → R3 → St5} {Oh : Fin N → ℝ → R3 → St5}

variable (O Oh) in
/-- **The closed form of `∂ₛʲU(s, X)`**:
`Σₗ αₗ ∂ʲOₗ(s) + Σᵢ (Σ_{m<j} cᵢ^{(m)}(s) ∂^{j−1−m}Ohᵢ(0) + ∫₀ˢ cᵢ(s') ∂ʲOhᵢ(s − s') ds')`. -/
def Uj (α : Fin L → ℂ) (c : Fin N → ℝ → ℝ) (j : ℕ) (s : ℝ) (X : R3) : St5 :=
  ∑ l, α l • dT (O l) j s X + ∑ i, ((∑ m ∈ Finset.range j,
    iteratedDeriv m (c i) s • dT (Oh i) (j - 1 - m) 0 X) + duhFn (c i) (dT (Oh i) j) s X)

/-- Assume `∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2`, `∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 =>
Oh i q.1 q.2`, and `∀ i, ContDiff ℝ ∞ (c i)`. Then the derivative of `fun τ => Uj O Oh α c j τ X`
at `s` is `Uj O Oh α c (j + 1) s X`. -/
theorem hasDerivAt_Uj (hO : ∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2)
    (hOh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 => Oh i q.1 q.2) (α : Fin L → ℂ)
    {c : Fin N → ℝ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (j : ℕ) (s : ℝ) (X : R3) :
    HasDerivAt (fun τ => Uj O Oh α c j τ X) (Uj O Oh α c (j + 1) s X) s := by
  have h1 : HasDerivAt (fun τ => ∑ l, α l • dT (O l) j τ X)
      (∑ l, α l • dT (O l) (j + 1) s X) s :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_dT (hO l) j s X).const_smul (α l)
  have h2 : ∀ i, HasDerivAt (fun τ => ∑ m ∈ Finset.range j,
      iteratedDeriv m (c i) τ • dT (Oh i) (j - 1 - m) 0 X)
      (∑ m ∈ Finset.range j, iteratedDeriv (m + 1) (c i) s • dT (Oh i) (j - 1 - m) 0 X) s :=
    fun i => HasDerivAt.fun_sum fun m _ =>
      (hasDerivAt_iteratedDeriv_of_contDiff (hc i) m s).smul_const _
  have h3 : ∀ i, HasDerivAt (fun τ => duhFn (c i) (dT (Oh i) j) τ X)
      (c i s • dT (Oh i) j 0 X + duhFn (c i) (dT (Oh i) (j + 1)) s X) s := fun i => by
    have hg : ContDiff ℝ ∞ fun t => dT (Oh i) j t X :=
      (contDiff_dT (hOh i) j).comp (contDiff_id.prodMk contDiff_const)
    refine (hasDerivAt_duhamel (hc i) hg s).congr_deriv ?_
    congr 1
    refine intervalIntegral.integral_congr fun s' _ => ?_
    rw [(hasDerivAt_dT (hOh i) j (s - s') X).deriv]
  refine (h1.add (HasDerivAt.fun_sum fun i _ => (h2 i).add (h3 i))).congr_deriv ?_
  simp only [Uj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range_succ', iteratedDeriv_zero, show j + 1 - 1 - 0 = j by omega, add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show j + 1 - 1 - (m + 1) = j - 1 - m by omega]

/-- The iterated time derivatives of the coefficient family `Ufn` are the functions `Uj` of the
corresponding orders. -/
theorem iteratedDeriv_Ufn (hO : ∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2)
    (hOh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 => Oh i q.1 q.2) (α : Fin L → ℂ)
    {c : Fin N → ℝ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (X : R3) :
    ∀ j, iteratedDeriv j (fun τ => Ufn O Oh α c τ X) = fun s => Uj O Oh α c j s X
  | 0 => by funext s; simp [Uj, Ufn, dT_zero]
  | j + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_Ufn hO hOh α hc X j]
    funext s
    exact (hasDerivAt_Uj hO hOh α hc j s X).deriv

/-- Assume `∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2`, `∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 =>
Oh i q.1 q.2`, and `∀ i, ContDiff ℝ ∞ (c i)`. Then `iterDtW j (fun τ X => st5ToMacro (Ufn O Oh α c
τ) X) s` equals `st5ToMacro (fun X => Uj O Oh α c j s X)`. -/
theorem iterDtW_reUfn (hO : ∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2)
    (hOh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 => Oh i q.1 q.2) (α : Fin L → ℂ)
    {c : Fin N → ℝ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (j : ℕ) (s : ℝ) :
    iterDtW j (fun τ X => st5ToMacro (Ufn O Oh α c τ) X) s =
      st5ToMacro (fun X => Uj O Oh α c j s X) := by
  funext X
  have hp : ContDiff ℝ ∞ fun τ : ℝ => (τ, X) := contDiff_id.prodMk contDiff_const
  have hg : ContDiff ℝ ∞ fun τ => Ufn O Oh α c τ X := by
    have h := (contDiff_Ufn hO hOh α hc).comp hp
    simp only [Function.comp_def] at h
    exact h
  have h1 := congrFun (iteratedDeriv_clm_comp reSt5 hg j) s
  rw [iteratedDeriv_Ufn hO hOh α hc X j] at h1
  exact h1

end TimeDerivatives

/-! ### Pointwise bounds -/

section Bounds

/-- If `f` is smooth and `g` is smooth, then the norm of `iteratedFDeriv ℝ m (fun Y => f Y + g Y)
X` is bounded above by `‖iteratedFDeriv ℝ m f X‖ + ‖iteratedFDeriv ℝ m g X‖`. -/
theorem norm_iteratedFDeriv_fun_add_le {f g : R3 → St5} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (m : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ m (fun Y => f Y + g Y) X‖ ≤
      ‖iteratedFDeriv ℝ m f X‖ + ‖iteratedFDeriv ℝ m g X‖ := by
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact norm_add_le _ _

/-- If `∀ i, ContDiff ℝ ∞ (f i)`, then the norm of `iteratedFDeriv ℝ m (fun Y => ∑ i ∈ u, f i Y)
X` is bounded above by `∑ i ∈ u, ‖iteratedFDeriv ℝ m (f i) X‖`. -/
theorem norm_iteratedFDeriv_fun_sum_le {ι : Type*} (u : Finset ι) {f : ι → R3 → St5}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (m : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ m (fun Y => ∑ i ∈ u, f i Y) X‖ ≤
      ∑ i ∈ u, ‖iteratedFDeriv ℝ m (f i) X‖ := by
  rw [iteratedFDeriv_fun_sum_apply fun i _ => (hf i).contDiffAt.of_le
    (by exact_mod_cast le_top)]
  exact norm_sum_le _ _

/-- The orbit factors and their derivatives are bounded on `[0, T] × B_R`. -/
theorem exists_bound_dT {G : ℝ → R3 → St5} (hG : ContDiff ℝ ∞ fun q : ℝ × R3 => G q.1 q.2)
    (n j : ℕ) (T R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ n, ∀ k ≤ j, ∀ τ ∈ Icc 0 T, ∀ X : R3, ‖X‖ ≤ R →
      ‖iteratedFDeriv ℝ m (dT G k τ) X‖ ≤ B := by
  set Ψ : ℝ × R3 → ℝ := fun q => ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
    ‖iteratedFDeriv ℝ m (dT G k q.1) q.2‖
  have hΨ : Continuous Ψ := continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun k _ =>
    (contDiff_iteratedFDeriv_slice (F := dT G k) (contDiff_dT hG k) m).continuous.norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : R3) R)).exists_bound_of_continuousOn hΨ.continuousOn
  refine ⟨|B|, abs_nonneg _, fun m hm k hk τ hτ X hX => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ m (dT G k τ) X‖ ≤ Ψ (τ, X) := by
    refine (Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ m (dT G k τ) X‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (show k < j + 1 by omega))).trans ?_
    exact Finset.single_le_sum (f := fun m => ∑ k ∈ Finset.range (j + 1),
      ‖iteratedFDeriv ℝ m (dT G k τ) X‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (show m < n + 1 by omega))
  have h2 := hB (τ, X) ⟨hτ, by simpa using hX⟩
  rw [Real.norm_eq_abs] at h2
  linarith [le_abs_self (Ψ (τ, X)), le_abs_self B]

end Bounds

/-- **Uniform bounds on the time derivatives of `Re U`** (the analytic core of `A2_uniform`):
on `[0, T]`, `‖∂ₛʲ Re U(s)‖_{Xⁿ_η} ≤ K · A` whenever `|αₗ| ≤ A`, `|cᵢ| ≤ A` on `[0, T]` and
`|cᵢ^{(m)}| ≤ A` on `[0, T]` for `m < j`, with `K` independent of `α`, `c`. -/
theorem uniform_bound_reUfn {L N : ℕ} {O : Fin L → ℝ → R3 → St5}
    {Oh : Fin N → ℝ → R3 → St5} (Wt : SpatialWeight) (η ϖ : ℝ)
    (hO : ∀ l, ContDiff ℝ ∞ fun q : ℝ × R3 => O l q.1 q.2)
    (hOh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × R3 => Oh i q.1 q.2)
    (hsupp : ∀ T : ℝ, ∃ R : ℝ, (∀ l, ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → O l τ X = 0) ∧
      (∀ i, ∀ τ ∈ Icc (-T) T, ∀ X : R3, R < ‖X‖ → Oh i τ X = 0)) (n j : ℕ) (T : ℝ) :
    ∃ K : ℝ, ∀ (A : ℝ) (α : Fin L → ℂ) (c : Fin N → ℝ → ℝ), 0 ≤ A →
      (∀ i, ContDiff ℝ ∞ (c i)) → (∀ l, ‖α l‖ ≤ A) → (∀ i, ∀ s ∈ Icc 0 T, |c i s| ≤ A) →
      (∀ i, ∀ m < j, ∀ s ∈ Icc 0 T, |iteratedDeriv m (c i) s| ≤ A) →
      ∀ s ∈ Icc 0 T, XnNorm Wt n η ϖ
        (iterDtW j (fun τ X => st5ToMacro (Ufn O Oh α c τ) X) s) ≤ K * A := by
  obtain ⟨R, hRO, hROh⟩ := hsupp (|T| + 1)
  obtain ⟨C, hC0, hC⟩ := XnNorm_le_of_ball Wt n η ϖ R
  choose BO hBO0 hBO using fun l => exists_bound_dT (hO l) n j T R
  choose BH hBH0 hBH using fun i => exists_bound_dT (hOh i) n j T R
  set B := ∑ l, BO l + ∑ i, BH i with hBdef
  have hS1 : 0 ≤ ∑ l, BO l := Finset.sum_nonneg fun l _ => hBO0 l
  have hS2 : 0 ≤ ∑ i, BH i := Finset.sum_nonneg fun i _ => hBH0 i
  have hBOl : ∀ l, BO l ≤ B := fun l => by
    have := Finset.single_le_sum (f := BO) (fun l _ => hBO0 l) (Finset.mem_univ l)
    linarith
  have hBHi : ∀ i, BH i ≤ B := fun i => by
    have := Finset.single_le_sum (f := BH) (fun i _ => hBH0 i) (Finset.mem_univ i)
    linarith
  have hB0 : 0 ≤ B := add_nonneg hS1 hS2
  set D : ℝ := (L + N * (j + |T|)) * B with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C * (‖reSt5‖ * D), fun A α c hA hc hα hc0 hcm s hs => ?_⟩
  have hsT : s ≤ |T| := hs.2.trans (le_abs_self T)
  rw [iterDtW_reUfn hO hOh α hc j s]
  have hsl : ∀ {F : ℝ → R3 → St5}, (ContDiff ℝ ∞ fun q : ℝ × R3 => F q.1 q.2) → ∀ τ,
      ContDiff ℝ ∞ (F τ) := fun hF τ => hF.comp (contDiff_const.prodMk contDiff_id)
  have hf1 : ∀ l, ContDiff ℝ ∞ fun X => α l • dT (O l) j s X := fun l =>
    (hsl (contDiff_dT (hO l) j) s).const_smul (α l)
  have hg : ∀ i m, ContDiff ℝ ∞ fun X =>
      iteratedDeriv m (c i) s • dT (Oh i) (j - 1 - m) 0 X := fun i m =>
    (hsl (contDiff_dT (hOh i) (j - 1 - m)) 0).const_smul _
  have hh : ∀ i, ContDiff ℝ ∞ fun X => duhFn (c i) (dT (Oh i) j) s X := fun i =>
    hsl (contDiff_duhFn (hc i) (contDiff_dT (hOh i) j)) s
  have hg' : ∀ i, ContDiff ℝ ∞ fun X => ∑ m ∈ Finset.range j,
      iteratedDeriv m (c i) s • dT (Oh i) (j - 1 - m) 0 X := fun i =>
    ContDiff.sum fun m _ => hg i m
  have hV : ContDiff ℝ ∞ fun X => Uj O Oh α c j s X :=
    (ContDiff.sum fun l _ => hf1 l).add (ContDiff.sum fun i _ => (hg' i).add (hh i))
  have hsm : ContDiff ℝ ∞ (st5ToMacro fun X => Uj O Oh α c j s X) := reSt5.contDiff.comp hV
  -- the support
  have hsp : ∀ X : Vel 3, R < ‖X‖ → st5ToMacro (fun X => Uj O Oh α c j s X) X = 0 := by
    intro X hX
    have h := iterDtW_eq_zero_far (W := fun τ X => st5ToMacro (Ufn O Oh α c τ) X)
      (T := |T| + 1) (R := R) (s := s) (fun τ hτ Y hY => by
        change reSt5 _ = 0
        rw [Ufn_eq_zero_far hRO hROh α c τ hτ Y hY, map_zero]) j
      ⟨by linarith [hs.1, abs_nonneg T], by linarith [hsT]⟩ X hX
    rwa [iterDtW_reUfn hO hOh α hc j s] at h
  -- the pointwise bound
  have hpt : ∀ m ≤ n, ∀ X : Vel 3, ‖X‖ ≤ R →
      ‖iteratedFDeriv ℝ m (st5ToMacro fun X => Uj O Oh α c j s X) X‖ ≤ ‖reSt5‖ * D * A := by
    intro m hm X hX
    refine (norm_reSt5_iteratedFDeriv_le hV m X).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e1 : ∀ l, ‖iteratedFDeriv ℝ m (fun X => α l • dT (O l) j s X) X‖ ≤ A * B := fun l => by
      rw [iteratedFDeriv_const_smul_apply' ((hsl (contDiff_dT (hO l) j) s).contDiffAt.of_le
        (by exact_mod_cast le_top)), norm_smul]
      exact mul_le_mul (hα l) ((hBO l m hm j le_rfl s hs X hX).trans (hBOl l)) (norm_nonneg _) hA
    have e2 : ∀ i, ∀ m' ∈ Finset.range j, ‖iteratedFDeriv ℝ m (fun X =>
        iteratedDeriv m' (c i) s • dT (Oh i) (j - 1 - m') 0 X) X‖ ≤ A * B := fun i m' hm' => by
      rw [iteratedFDeriv_const_smul_apply' ((hsl (contDiff_dT (hOh i) (j - 1 - m'))
        0).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcm i m' (Finset.mem_range.1 hm') s hs)
        ((hBH i m hm (j - 1 - m') (by omega) 0 ⟨le_rfl, hs.1.trans hs.2⟩ X hX).trans (hBHi i))
        (norm_nonneg _) hA
    have e3 : ∀ i, ‖iteratedFDeriv ℝ m (fun X => duhFn (c i) (dT (Oh i) j) s X) X‖ ≤
        |T| * (A * B) := fun i => by
      refine (norm_iteratedFDeriv_duhFn_le (hc i) (contDiff_dT (hOh i) j) m hs.1 hA X
        (fun s' hs' => hc0 i s' ⟨hs'.1, hs'.2.trans hs.2⟩)
        (fun τ hτ => (hBH i m hm j le_rfl τ ⟨hτ.1, hτ.2.trans hs.2⟩ X hX).trans
          (hBHi i))).trans ?_
      exact mul_le_mul_of_nonneg_right hsT (by positivity)
    have hA1 : ContDiff ℝ ∞ fun X => ∑ l, α l • dT (O l) j s X := ContDiff.sum fun l _ => hf1 l
    have hA2 : ContDiff ℝ ∞ fun X => ∑ i, ((∑ m' ∈ Finset.range j,
        iteratedDeriv m' (c i) s • dT (Oh i) (j - 1 - m') 0 X) +
        duhFn (c i) (dT (Oh i) j) s X) := ContDiff.sum fun i _ => (hg' i).add (hh i)
    have hU := norm_iteratedFDeriv_fun_add_le hA1 hA2 m X
    have hU1 := norm_iteratedFDeriv_fun_sum_le Finset.univ hf1 m X
    have hU2 := norm_iteratedFDeriv_fun_sum_le Finset.univ (fun i => (hg' i).add (hh i)) m X
    have hU3 : ∀ i, ‖iteratedFDeriv ℝ m (fun X => (∑ m' ∈ Finset.range j,
        iteratedDeriv m' (c i) s • dT (Oh i) (j - 1 - m') 0 X) +
        duhFn (c i) (dT (Oh i) j) s X) X‖ ≤ j * (A * B) + |T| * (A * B) := fun i => by
      refine (norm_iteratedFDeriv_fun_add_le (hg' i) (hh i) m X).trans (add_le_add ?_ (e3 i))
      refine (norm_iteratedFDeriv_fun_sum_le _ (fun m' => hg i m') m X).trans ?_
      refine (Finset.sum_le_sum (e2 i)).trans (le_of_eq ?_)
      simp
    have hs1 : ∑ l, ‖iteratedFDeriv ℝ m (fun X => α l • dT (O l) j s X) X‖ ≤ L * (A * B) := by
      refine (Finset.sum_le_sum fun l _ => e1 l).trans (le_of_eq ?_)
      simp
    have hs2 : ∑ i, ‖iteratedFDeriv ℝ m (fun X => (∑ m' ∈ Finset.range j,
        iteratedDeriv m' (c i) s • dT (Oh i) (j - 1 - m') 0 X) +
        duhFn (c i) (dT (Oh i) j) s X) X‖ ≤ N * (j * (A * B) + |T| * (A * B)) := by
      refine (Finset.sum_le_sum fun i _ => hU3 i).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : (fun X => Uj O Oh α c j s X) = fun X => (∑ l, α l • dT (O l) j s X) +
        ∑ i, ((∑ m' ∈ Finset.range j, iteratedDeriv m' (c i) s • dT (Oh i) (j - 1 - m') 0 X) +
          duhFn (c i) (dT (Oh i) j) s X) := rfl
    rw [e]
    calc _ ≤ _ := hU
      _ ≤ L * (A * B) + N * (j * (A * B) + |T| * (A * B)) :=
          add_le_add (hU1.trans hs1) (hU2.trans hs2)
      _ = D * A := by rw [hD]; ring
  have := hC _ _ (by positivity) hsm hsp hpt
  calc _ ≤ C * (‖reSt5‖ * D * A) := this
    _ = C * (‖reSt5‖ * D) * A := by ring

end KineticTheory.Landau.Implosion.A2
