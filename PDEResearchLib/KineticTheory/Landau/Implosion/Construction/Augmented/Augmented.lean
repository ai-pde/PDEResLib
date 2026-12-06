import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Augmented.Reformulation
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffAux

/-!
# Construction (BCGJVY §10.1): global solutions of (10.1) give global solutions of (9.39)

Auxiliary for `system_of_augmented` (`Solution.lean`). A global solution `F̃` of (10.1) with
`g = 1` (a solution on every `[0, T)` in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`) agrees on `[0, ∞)`
with one rotation-invariant regular family `G` on all of `ℝ` (`aug_glued_family`): the persistence
families `Gₙ` of `LWPHolds` (`rf_exists_family`, agreeing with `F̃` on `[0, n + 1)`) are glued,
`G = G₀` on `(−∞, 1)` and `G = Gₙ` on `(0, n + 1)` (`isRegularFamily_glue`). Then
`W₁ = F_E(G) − A₂(Ŵ₁)`, `F̃_m = P_m G` solve (9.39) globally (`aug_isSystem_of_family`, the steps
of `isSystemOn_of_augmented` with `T' = ∞`; restated here since `Solution.lean` imports this file).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-! ### Lower semicontinuity of the `Yᵏ_η` norms of time derivatives -/

-- `aug_smT_iterDtF` (time derivatives of jointly smooth families are jointly smooth) moved to
-- `Implosion/Calculus/MomentsBridge.lean`, same name.

/-- `Σ_p liminf bₚ ≤ liminf Σ_p bₚ` in `ℝ≥0∞` (finite sums). -/
theorem aug_sum_liminf_le {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℝ≥0∞) :
    ∑ p ∈ S, liminf (b p) atTop ≤ liminf (fun n => ∑ p ∈ S, b p n) atTop := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    refine (add_le_add le_rfl ih).trans ?_
    set v : ℕ → ℝ≥0∞ := fun n => ∑ p ∈ S, b p n
    show liminf (b a) atTop + liminf v atTop ≤ liminf (fun n => b a n + v n) atTop
    simp only [liminf_eq_iSup_iInf_of_nat]
    rw [ENNReal.iSup_add_iSup fun i j => ⟨max i j, add_le_add
      (biInf_mono fun m hm => (le_max_left i j).trans hm)
      (biInf_mono fun m hm => (le_max_right i j).trans hm)⟩]
    exact iSup_mono fun n => le_iInf₂ fun m hm => add_le_add (iInf₂_le m hm) (iInf₂_le m hm)

/-- **Fatou for `Yᵏ_η` norms of time derivatives**: if `sₙ → s₀` and
`‖∂_s^j F(sₙ)‖²_{Yᵏ_η} ≤ C` eventually, then `‖∂_s^j F(s₀)‖²_{Yᵏ_η} ≤ C` (the integrands
`D_{α,β}∂_s^j F(s)` converge pointwise, `F` being jointly smooth). -/
theorem aug_YkNormSq_le_of_tendsto (B' : Background) (Wt : SpatialWeight) (ν : ℝ) (k : ℕ)
    (η : ℝ) {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) (j : ℕ) {u : ℕ → ℝ} {s₀ : ℝ}
    (hu : Tendsto u atTop (𝓝 s₀)) {C : ℝ≥0∞}
    (hC : ∀ᶠ n in atTop, B'.YkNormSq Wt (u n) ν k η (iterDtF j F (u n)) ≤ C) :
    B'.YkNormSq Wt s₀ ν k η (iterDtF j F s₀) ≤ C := by
  have hG := aug_smT_iterDtF hF j
  -- pointwise convergence of the weighted derivatives
  have hconv : ∀ (α β : MI) (X V : Vel 3), Tendsto
      (fun n => B'.Dab Wt (u n) α β (iterDtF j F (u n)) X V) atTop
      (𝓝 (B'.Dab Wt s₀ α β (iterDtF j F s₀) X V)) := by
    intro α β X V
    have hP := PhaseCalc.SmT.pdXVs hG α β
    have hc1 : Continuous fun τ : ℝ => pdXV α β (iterDtF j F τ) X V :=
      hP.continuous.comp (Continuous.prodMk_left (X, V))
    have hCsj : Continuous fun p : ℝ × Vel 3 => B'.Cs p.1 p.2 := B'.contDiff_Cs.continuous
    have hc2 : Continuous fun τ : ℝ => B'.Cs τ X := by
      have h := hCsj.comp (Continuous.prodMk_left (X := ℝ) X)
      exact h
    have hc : Continuous fun τ : ℝ => B'.Dab Wt τ α β (iterDtF j F τ) X V :=
      (continuous_const.mul (hc2.pow _)).mul hc1
    exact (hc.tendsto s₀).comp hu
  have hmeas : ∀ (α β : MI) (τ : ℝ) (X : Vel 3),
      Measurable fun V => ENNReal.ofReal (B'.Dab Wt τ α β (iterDtF j F τ) X V ^ 2) := by
    intro α β τ X
    have hP := PhaseCalc.SmT.pdXVs hG α β
    have hc1 : Continuous fun V : Vel 3 => pdXV α β (iterDtF j F τ) X V := by
      have h := hP.continuous.comp (Continuous.prodMk_right (Y := Vel 3 × Vel 3) τ |>.comp
        (Continuous.prodMk_right (Y := Vel 3) X))
      exact h
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    simp only [Background.Dab]
    exact (continuous_const.mul hc1).pow 2
  have hmeasX : ∀ (α β : MI) (τ : ℝ), Measurable fun X =>
      ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt τ α β (iterDtF j F τ) X V ^ 2) := by
    intro α β τ
    have hP := PhaseCalc.SmT.pdXVs hG α β
    have hcont : Continuous fun q : Vel 3 × Vel 3 =>
        ENNReal.ofReal (B'.Dab Wt τ α β (iterDtF j F τ) q.1 q.2 ^ 2) := by
      refine ENNReal.continuous_ofReal.comp ?_
      simp only [Background.Dab]
      have hc1 : Continuous fun q : Vel 3 × Vel 3 => pdXV α β (iterDtF j F τ) q.1 q.2 := by
        have h := hP.continuous.comp (Continuous.prodMk_right (Y := Vel 3 × Vel 3) τ)
        exact h
      have hφ : Continuous fun q : Vel 3 × Vel 3 => Wt.φ q.1 := by
        have h := Wt.contDiff.continuous.comp (continuous_fst (X := Vel 3) (Y := Vel 3))
        exact h
      have hCsj : Continuous fun p : ℝ × Vel 3 => B'.Cs p.1 p.2 := B'.contDiff_Cs.continuous
      have hCs : Continuous fun q : Vel 3 × Vel 3 => B'.Cs τ q.1 := by
        have h := hCsj.comp ((Continuous.prodMk_right (Y := Vel 3) τ).comp
          (continuous_fst (X := Vel 3) (Y := Vel 3)))
        exact h
      exact (((hφ.pow _).mul (hCs.pow _)).mul hc1).pow 2
    have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
    have hm := Measurable.lintegral_prod_right' (ν := (volume : Measure (Vel 3)))
      (f := fun q : Vel 3 × Vel 3 =>
      ENNReal.ofReal (B'.Dab Wt τ α β (iterDtF j F τ) q.1 q.2 ^ 2)) hcont.measurable
    exact (ENNReal.measurable_ofReal.comp ((cJ.rpow_const fun X =>
      Or.inl (bracket_pos _).ne').measurable)).mul hm
  -- Fatou for each term
  have hterm : ∀ p : MI × MI, YNormSq η (B'.Dab Wt s₀ p.1 p.2 (iterDtF j F s₀)) ≤
      liminf (fun n => YNormSq η (B'.Dab Wt (u n) p.1 p.2 (iterDtF j F (u n)))) atTop := by
    intro p
    unfold YNormSq
    have hin : ∀ X, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s₀ p.1 p.2 (iterDtF j F s₀) X V ^ 2) ≤
        liminf (fun n => ∫⁻ V, ENNReal.ofReal
          (B'.Dab Wt (u n) p.1 p.2 (iterDtF j F (u n)) X V ^ 2)) atTop := by
      intro X
      calc ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s₀ p.1 p.2 (iterDtF j F s₀) X V ^ 2)
          = ∫⁻ V, liminf (fun n => ENNReal.ofReal
              (B'.Dab Wt (u n) p.1 p.2 (iterDtF j F (u n)) X V ^ 2)) atTop := by
            refine lintegral_congr fun V => ?_
            have h := ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _).comp
              (hconv p.1 p.2 X V)
            exact h.liminf_eq.symm
        _ ≤ _ := lintegral_liminf_le fun n => hmeas p.1 p.2 (u n) X
    calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s₀ p.1 p.2 (iterDtF j F s₀) X V ^ 2)
        ≤ ∫⁻ X, liminf (fun n => ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
            (B'.Dab Wt (u n) p.1 p.2 (iterDtF j F (u n)) X V ^ 2)) atTop := by
          refine lintegral_mono fun X => ?_
          rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          gcongr
          exact hin X
      _ ≤ _ := lintegral_liminf_le fun n => hmeasX p.1 p.2 (u n)
  -- the finite sum
  unfold Background.YkNormSq
  calc ∑ p ∈ miPairs k, ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
        YNormSq η (B'.Dab Wt s₀ p.1 p.2 (iterDtF j F s₀))
      ≤ ∑ p ∈ miPairs k, liminf (fun n => ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
          YNormSq η (B'.Dab Wt (u n) p.1 p.2 (iterDtF j F (u n)))) atTop := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        gcongr
        exact hterm p
    _ ≤ liminf (fun n => ∑ p ∈ miPairs k, ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
          YNormSq η (B'.Dab Wt (u n) p.1 p.2 (iterDtF j F (u n)))) atTop :=
        aug_sum_liminf_le _ _
    _ ≤ C := liminf_le_of_frequently_le' hC.frequently

/-! ### Gluing regular families -/

/-- **The locally uniform bound of a glued family** (any time order `j`): if `G` agrees with the
smooth family `A` on `(−∞, 1)` and with the family `Bₙ` on `(0, n + 1)`, the supremum of
`⟨X⟩^{η+2|α|}⟨V⟩^m |∂_s^j ∂^α_X ∂^β_V G|²` over `s ∈ [−T, T]` is integrable when those of `A` and
`B_{⌈T⌉}` are. -/
theorem aug_glue_sup_lt_top {η : ℝ} {G A : ℝ → PhaseFn} {Bf : ℕ → ℝ → PhaseFn}
    (hA : PhaseCalc.SmT A)
    (hGA : ∀ τ : ℝ, τ < 1 → G τ = A τ) (hGB : ∀ (n : ℕ) (τ : ℝ), τ ∈ Ioo 0 ((n : ℝ) + 1) →
      G τ = Bf n τ) (T : ℝ) (α β : MI) (m j : ℕ)
    (hAb : ∫⁻ X, ∫⁻ V, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) *
      bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (A τ) X V) s ^ 2) < ⊤)
    (hBb : ∫⁻ X, ∫⁻ V, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) *
      bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (Bf ⌈T⌉₊ τ) X V) s ^ 2) < ⊤) :
    ∫⁻ X, ∫⁻ V, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) *
      bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (G τ) X V) s ^ 2) < ⊤ := by
  have evA : ∀ σ : ℝ, σ < 1 → ∀ᶠ τ in 𝓝 σ, G τ = A τ := fun σ hσ => by
    filter_upwards [Iio_mem_nhds hσ] with τ hτ using hGA τ hτ
  have evB : ∀ (n : ℕ) (σ : ℝ), σ ∈ Ioo 0 ((n : ℝ) + 1) → ∀ᶠ τ in 𝓝 σ, G τ = Bf n τ :=
    fun n σ hσ => by filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with τ hτ using hGB n τ hτ
  set n := ⌈T⌉₊
  set w : Vel 3 → Vel 3 → ℝ := fun X V => bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m
  have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
  have cw : Continuous fun q : Vel 3 × Vel 3 => w q.1 q.2 :=
    ((cJ.comp continuous_fst).rpow_const fun q => Or.inl (bracket_pos _).ne').mul
      ((cJ.comp continuous_snd).pow m)
  set S : (ℝ → PhaseFn) → Vel 3 × Vel 3 → ℝ≥0∞ := fun F q => ⨆ σ ∈ Icc (-T) T,
    ENNReal.ofReal (w q.1 q.2 * iteratedDeriv j (fun τ => pdXV α β (F τ) q.1 q.2) σ ^ 2)
    with hS
  have mS : ∀ F : ℝ → PhaseFn, PhaseCalc.SmT F → Measurable (S F) := fun F hF => by
    have hc : ∀ σ : ℝ, Continuous fun q : Vel 3 × Vel 3 =>
        iteratedDeriv j (fun τ => pdXV α β (F τ) q.1 q.2) σ := fun σ => by
      have h := (aug_smT_iterDtF (PhaseCalc.SmT.pdXVs hF α β) j).continuous.comp
        (Continuous.prodMk_right (Y := Vel 3 × Vel 3) σ)
      exact h
    exact (lowerSemicontinuous_biSup fun σ _ => (ENNReal.continuous_ofReal.comp (cw.mul
      ((hc σ).pow 2))).lowerSemicontinuous).measurable
  -- the derivatives of `G` are those of `A` or of `Bₙ`
  have hpt : ∀ (X : Vel 3) V, ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
      bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (G τ) X V) σ ^ 2) ≤
      2 * S A (X, V) + 2 * S (Bf n) (X, V) := fun X V => by
    refine iSup₂_le fun σ hσ => ?_
    have hle : ∀ F : ℝ → PhaseFn, (∀ᶠ τ in 𝓝 σ, G τ = F τ) →
        ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
          iteratedDeriv j (fun τ => pdXV α β (G τ) X V) σ ^ 2) ≤ S F (X, V) := by
      intro F hF
      have he : (fun τ => pdXV α β (G τ) X V) =ᶠ[𝓝 σ] fun τ => pdXV α β (F τ) X V := by
        filter_upwards [hF] with τ hτ; rw [hτ]
      rw [he.iteratedDeriv_eq]
      exact le_iSup₂ (f := fun σ (_ : σ ∈ Icc (-T) T) => ENNReal.ofReal (w X V *
        iteratedDeriv j (fun τ => pdXV α β (F τ) X V) σ ^ 2)) σ hσ
    have h2 : ∀ x : ℝ≥0∞, x ≤ 2 * x := fun x => by
      calc x = 1 * x := (one_mul x).symm
        _ ≤ 2 * x := by gcongr; norm_num
    by_cases h1 : σ < 1
    · exact (hle A (evA σ h1)).trans ((h2 _).trans le_self_add)
    · have hσn : σ ∈ Ioo 0 ((n : ℝ) + 1) :=
        ⟨by linarith, by linarith [hσ.2, Nat.le_ceil T]⟩
      exact (hle _ (evB n σ hσn)).trans ((h2 _).trans le_add_self)
  have hfX : Measurable fun X => ∫⁻ V, S A (X, V) := (mS A hA).lintegral_prod_right'
  calc ∫⁻ X, ∫⁻ V, ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
        bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (G τ) X V) σ ^ 2)
      ≤ ∫⁻ X, ∫⁻ V, (2 * S A (X, V) + 2 * S (Bf n) (X, V)) :=
        lintegral_mono fun X => lintegral_mono fun V => hpt X V
    _ = 2 * (∫⁻ X, ∫⁻ V, S A (X, V)) + 2 * ∫⁻ X, ∫⁻ V, S (Bf n) (X, V) := by
        refine (lintegral_congr fun X =>
          lintegral_two_add_rf ((mS A hA).comp measurable_prodMk_left)).trans ?_
        exact lintegral_two_add_rf hfX
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hAb,
        ENNReal.mul_lt_top (by simp) hBb⟩

/-- **Gluing regular families**: a family `G` that agrees with a regular family `A` on `(−∞, 1)`
and, for each `n`, with a regular family `Bₙ` on `(0, n + 1)` is regular (smoothness is local in
`s`; on `[−T, T]` the supremum in `s` is bounded by those of `A` and `B_{⌈T⌉}`). -/
theorem isRegularFamily_glue {η : ℝ} {G A : ℝ → PhaseFn} {Bf : ℕ → ℝ → PhaseFn}
    (hA : IsRegularFamily η A) (hB : ∀ n, IsRegularFamily η (Bf n))
    (hGA : ∀ τ : ℝ, τ < 1 → G τ = A τ) (hGB : ∀ (n : ℕ) (τ : ℝ), τ ∈ Ioo 0 ((n : ℝ) + 1) →
      G τ = Bf n τ) :
    IsRegularFamily η G := by
  have evA : ∀ σ : ℝ, σ < 1 → ∀ᶠ τ in 𝓝 σ, G τ = A τ := fun σ hσ => by
    filter_upwards [Iio_mem_nhds hσ] with τ hτ using hGA τ hτ
  have evB : ∀ (n : ℕ) (σ : ℝ), σ ∈ Ioo 0 ((n : ℝ) + 1) → ∀ᶠ τ in 𝓝 σ, G τ = Bf n τ :=
    fun n σ hσ => by filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with τ hτ using hGB n τ hτ
  have hcover : ∀ σ : ℝ, σ < 1 ∨ σ ∈ Ioo 0 ((⌈σ⌉₊ : ℝ) + 1) := fun σ => by
    by_cases h : σ < 1
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, by linarith [Nat.le_ceil σ]⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun T α β m j =>
    aug_glue_sup_lt_top hA.1 hGA hGB T α β m j (hA.2 T α β m j) ((hB _).2 T α β m j)⟩
  -- smoothness is local
  have hev : ∀ F : ℝ → PhaseFn, (∀ᶠ τ in 𝓝 p.1, G τ = F τ) →
      ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => F p.1 p.2.1 p.2.2) →
      ContDiffAt ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => G p.1 p.2.1 p.2.2) p := by
    intro F hF hFc
    refine hFc.contDiffAt.congr_of_eventuallyEq ?_
    have h := (continuous_fst.tendsto p).eventually hF
    filter_upwards [h] with q hq
    rw [hq]
  rcases hcover p.1 with h | h
  · exact hev A (evA _ h) hA.1
  · exact hev _ (evB _ _ h) (hB _).1

/-! ### The glued family of a global solution -/

section Family

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- **The regular family of a global solution** of (10.1) (`g = 1`): one rotation-invariant
regular family `G` (`IsRegularFamily`, all time derivatives) on `ℝ` with `G = F̃` on `[0, ∞)`
(gluing the persistence families of `LWPHolds`, `rf_exists_family`, with
`isRegularFamily_glue`). -/
theorem aug_glued_family {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) {B' : Background}
    (hB : B.Sibling B') {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) {W1hat : ℝ → MacroField}
    (hW1hat : IsMacroFamily (etaBar B.r) W1hat)
    (hball : ∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
      (B'.eps (landau γ hγ hc ht) ε₀ s) ^ (2 / 3 : ℝ))
    {Ft : ℝ → PhaseFn}
    (hglob : ∀ T, 0 < T → IsAugmentedSolutionOn H B' ε₀ 1 W1hat T Ft ∧
      ∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ₁)
    (hreg0 : IsPhaseRegular (etaBar B.r) (Ft 0)) (hrot0 : IsRotInvariant (Ft 0)) :
    ∃ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G ∧ (∀ s, IsRotInvariant (G s)) ∧
      (∀ s, 0 ≤ s → G s = Ft s) ∧ ∀ s, 0 < s → ∀ᶠ τ in 𝓝 s, G τ = Ft τ := by
  have hfam : ∀ n : ℕ, ∃ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G ∧
      (∀ s, IsRotInvariant (G s)) ∧ ∀ s ∈ Ico 0 ((n : ℝ) + 1), G s = Ft s := fun n => by
    have hT : (0 : ℝ) < n + 2 := by positivity
    obtain ⟨G, hG, hGrot, -, hGF, -⟩ := rf_exists_family H hL hB hε₀ hε₁ hW1hat hball
      (hglob _ hT).1 (hglob _ hT).2 hreg0 hrot0 (T' := (n : ℝ) + 1) (by linarith)
    exact ⟨G, hG, hGrot, hGF⟩
  choose Gs hGs hGsrot hGsF using hfam
  refine ⟨fun s => if s < 0 then Gs 0 s else Ft s, ?_, fun s => ?_, fun s hs => if_neg
    (not_lt.2 hs), fun s hs => ?_⟩
  · refine isRegularFamily_glue (hGs 0) hGs (fun τ hτ => ?_) (fun n τ hτ => ?_)
    · by_cases h : τ < 0
      · exact if_pos h
      · rw [if_neg h]
        exact (hGsF 0 τ ⟨not_lt.1 h, by simpa using hτ⟩).symm
    · rw [if_neg (not_lt.2 hτ.1.le)]
      exact (hGsF n τ ⟨hτ.1.le, hτ.2⟩).symm
  · by_cases h : s < 0
    · simp only [if_pos h]; exact hGsrot 0 s
    · simp only [if_neg h]
      rw [← hGsF ⌈s⌉₊ s ⟨not_lt.1 h, by linarith [Nat.le_ceil s]⟩]
      exact hGsrot _ s
  · filter_upwards [Ioi_mem_nhds hs] with τ hτ
    exact if_neg (not_lt.2 (le_of_lt hτ))

/-- **(9.39) from a regular family agreeing with a global solution of (10.1)** (the steps of
`isSystemOn_of_augmented`, on `[0, ∞)`): if the rotation-invariant regular family `G` agrees with
`F̃` on `[0, ∞)` (and near each `s > 0`), where `F̃` solves (10.1) (`g = 1`, input `Ŵ₁`) on every
`[0, T)` from the datum `F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))`, then `W₁ = F_E(G) − A₂(Ŵ₁)`,
`F̃_m = P_m G` solve (9.39) globally with these data. Uses the framework helpers `rf_FE_family`,
`rf_projMicro_family`, `rf_projMicro_residual_exact` (`Reformulation.lean`). -/
theorem aug_isSystem_of_family {δ : ℝ} (hR : 1 ≤ δ ^ (-ellR γ B.r))
    {W1in : MacroField} {Fmin : PhaseFn} (hFr : IsPhaseRegular (etaBar B.r) Fmin)
    (hFmic : (B.atScale (landau γ hγ hc ht) δ hR).projMicro 0 Fmin = Fmin)
    {W1hat : ℝ → MacroField} (hW1hat : IsMacroFamily (etaBar B.r) W1hat) {Ft : ℝ → PhaseFn}
    (hsol : ∀ T, 0 < T →
      IsAugmentedSolutionOn H (B.atScale (landau γ hγ hc ht) δ hR) δ 1 W1hat T Ft)
    (hFt0 : Ft 0 = fun X V =>
      Fmin X V + (B.atScale (landau γ hγ hc ht) δ hR).FM 0 (W1in + H.A2 W1hat 0) X V)
    {G : ℝ → PhaseFn} (hG : IsRegularFamily (etaBar B.r) G) (hGrot : ∀ s, IsRotInvariant (G s))
    (hGF : ∀ s, 0 ≤ s → G s = Ft s) (hGev : ∀ s, 0 < s → ∀ᶠ τ in 𝓝 s, G τ = Ft τ) :
    let B' := B.atScale (landau γ hγ hc ht) δ hR
    H.IsSystem B' δ W1hat (fun s => B'.FE s (G s) + -H.A2 W1hat s)
        (fun s => B'.projMicro s (G s)) ∧
      B'.FE 0 (G 0) + -H.A2 W1hat 0 = W1in ∧ B'.projMicro 0 (G 0) = Fmin := by
  intro B'
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  obtain ⟨hA2fam, hA2loc, hA2d⟩ := H.A2_solves W1hat hW1hat
  have hFS : ∀ X, IsSchwartzFn (Fmin X) := hFr.schwartzFn
  obtain ⟨hFEfam, hFEloc⟩ := rf_FE_family hB' hG hGrot
  obtain ⟨hPm, hPmrot⟩ := rf_projMicro_family hB' hG hGrot
  have hGS : ∀ τ X, IsSchwartzFn (G τ X) := fun τ X =>
    (hG.isPhaseRegular τ).schwartzFn X
  have hdec : ∀ τ, G τ = fun X V => B'.projMicro τ (G τ) X V + B'.FM τ (B'.FE τ (G τ)) X V := by
    intro τ; funext X V
    rw [B'.FM_FE τ (hGS τ)]; simp only [Background.projMicro]; ring
  set W1 : ℝ → MacroField := fun s => B'.FE s (G s) + -H.A2 W1hat s with hW1def
  have hW1A : ∀ s, W1 s + H.A2 W1hat s = B'.FE s (G s) := fun s => by
    simp only [hW1def]; abel
  have hW1fam : IsMacroFamily (etaBar B.r) W1 := rf_isMacroFamily_add_neg hFEfam hA2fam
  have hW1r : ∀ s, IsMacroRegular (etaBar B.r) (W1 s) := fun s => (hW1fam.2.1 s).1
  refine ⟨⟨hW1fam, hPm,
    fun s _ => ⟨projMicro_projMicro B' s (G s), hPmrot s⟩, fun s hs => ?_,
    hFEloc.add_bs (Implosion.IsMacroFamilyLoc.neg_df hA2loc)⟩, ?_, ?_⟩
  · -- the equations at `s > 0`
    have hsT : s ∈ Ioo 0 (s + 1) := ⟨hs, by linarith⟩
    have hGs : G s = Ft s := hGF s hs.le
    -- the residual of `G` at `s` is the macroscopic forcing of (10.1)
    have hres : B'.residual (landau γ hγ hc ht) δ G s =
        B'.FM s (H.K (W1hat s + H.A2 W1hat s - B'.FE s (Ft s))) := by
      funext X V
      have hd : deriv (fun τ => G τ X V) s = augRHS H B' δ 1 W1hat s (Ft s) X V := by
        rw [← ((hsol (s + 1) (by linarith)).2.2 s hsT X V).deriv]
        exact Filter.EventuallyEq.deriv_eq ((hGev s hs).mono fun τ h => congrFun (congrFun h X) V)
      simp only [Background.residual, hd, hGs, augRHS]
      ring
    refine ⟨fun X => ?_, fun X V => ?_⟩
    · -- (9.39a) from the moment identity (3.11)
      have hmi := H.macro_identity B' hB' δ G hG s hs X
      rw [hres, B'.FE_FM, ← hGs] at hmi
      have hdFE : DifferentiableAt ℝ (fun τ => B'.FE τ (G τ) X) s :=
        ((hFEfam.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) s
      have h := hdFE.hasDerivAt.add (hA2d s hs X).neg
      refine h.congr_deriv ?_
      have hLE : H.LEs B' s (B'.FE s (G s)) X = H.LEs B' s (W1 s) X +
          H.LEs B' s (H.A2 W1hat s) X := by
        rw [← hW1A s, H.LEs_add_bs hB' hs (hW1r s) (hA2fam.2.1 s).1]; rfl
      have hK : H.K (W1hat s + H.A2 W1hat s - B'.FE s (G s)) X =
          H.K (W1hat s) X - H.K (W1 s) X := by
        rw [← hW1A s, show W1hat s + H.A2 W1hat s - (W1 s + H.A2 W1hat s) = W1hat s - W1 s by
          abel, map_sub]; rfl
      have hderiv : deriv (fun τ => B'.FE τ (G τ) X) s =
          H.K (W1hat s + H.A2 W1hat s - B'.FE s (G s)) X + H.LEs B' s (B'.FE s (G s)) X +
            B'.microForcing s (B'.projMicro s (G s)) X - B'.errorMacro s X := by
        rw [← hmi]; abel
      beta_reduce
      rw [hderiv, hLE, hK]
      abel
    · -- (9.39b) from Lemma 6.2 for families
      have hex := rf_projMicro_residual_exact (landau γ hγ hc ht) hB' (ε₀ := δ)
        hG hs X V
      rw [hres] at hex
      have hpm0 : ∀ k : MacroField, B'.projMicro s (B'.FM s k) X V = 0 := fun k => by
        have h := B'.projMicro_add_FM_bs (g := fun _ _ => 0) (fun _ => ⟨0, rfl⟩)
          (by funext Y U; simp [Background.projMicro, Background.projMacro, pairV]) k (s := s)
        simpa using congrFun (congrFun h X) V
      rw [hpm0] at hex
      have hdP : DifferentiableAt ℝ (fun τ => B'.projMicro τ (G τ) X V) s :=
        ((hPm.1.comp (contDiff_id.prodMk (contDiff_const (c := (X, V))))).differentiable
          (by simp)) s
      refine hdP.hasDerivAt.congr_deriv ?_
      beta_reduce
      rw [hW1A s, ← hdec s, B'.FM_FE s (hGS s)]
      linarith
  · -- `W₁(0) = W₁ⁱⁿ`
    rw [hGF 0 le_rfl, hFt0, B'.FE_add_bs 0 hFS (fun X => B'.isSchwartzFn_FM_rm 0 _ X),
      B'.FE_eq_zero_of_micro_bs 0 hFS hFmic, B'.FE_FM]
    abel
  · -- `F̃_m(0) = F̃_mⁱⁿ`
    rw [hGF 0 le_rfl, hFt0]
    exact B'.projMicro_add_FM_bs hFS hFmic _

end Family

end KineticTheory.Landau.Implosion

end
