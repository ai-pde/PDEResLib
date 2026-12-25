import PDE.FunctionSpaces.SobolevSpace.DifferenceQuotientEstimates
import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp

/-!
# Tangential difference quotients preserve `W₀^{1,p}(U)`; `∂ᵢf ∈ H¹₀` for `f ∈ H¹₀ ∩ H²`

Let `U ⊆ ℝᵈ` be open and invariant under translations in the `k`-th coordinate direction
(`Sobolev.IsTranslationInvariant U k`; e.g. a half-space `{xₙ > 0}` with `k ≠ n`).

* `Sobolev.translateClassU`, `Sobolev.translateWkpU`: the translate `τ_t u = u(· + t eₖ)` of an
  `L¹_loc(U)` class / of `u ∈ W^{m,p}(U)`; weak derivatives commute with the translation
  (`isWeakMultiDerivU_translateClassU`, `weakDeriv_translateWkpU_ae`).
* `Sobolev.diffQuotWkpU h u = h⁻¹ • (τ_h u − u) ∈ W^{m,p}(U)` is the difference quotient
  `D_k^h u` as a Sobolev function (`diffQuotWkpU_coe`, `weakDeriv_diffQuotWkpU_ae`:
  `∂ⱼ(D_k^h u) = D_k^h(∂ⱼu)`).
* `Sobolev.diffQuotWkpU_mem_WkpU0`: **`D_k^h` maps `W₀^{1,p}(U)` into itself** (`h ≠ 0`,
  `1 ≤ p < ∞`): `D_k^h` maps test functions to test functions and is bounded on `W^{1,p}(U)`
  (`‖D_k^h v‖_{L^p} ≤ 2|h|⁻¹ ‖v‖_{L^p}` componentwise), so the closure `W₀^{1,p} = closure C_c^∞(U)`
  is preserved.
* `Sobolev.WkpU.partialElem`: for `f ∈ W^{2,p}(U)` the weak partial `∂ⱼf` as an element of
  `W^{1,p}(U)`, with `∂ₖ(∂ⱼf) = D^{(j,k)} f` (`weakDeriv_partialElem_ae`); mixed second weak
  derivatives are symmetric (`weakDeriv_two_symm_ae`).
* `Sobolev.tendsto_diffQuotWkpU`: `D_k^{1/(n+1)} u → g` in `W^{1,p}(U)` whenever `g` has class
  `∂ₖu` and derivatives `∂ⱼg = ∂ₖ(∂ⱼu)`.
* `Sobolev.partialElem_mem_WkpU0_of_tangential`: **if `f ∈ H¹₀(U) ∩ H²(U)` and `k` is an invariant
  (tangential) direction, then `∂ₖf ∈ H¹₀(U)`** — the difference quotients `D_k^h f` lie in `H¹₀`,
  converge to `∂ₖf` in `H¹`, and `H¹₀` is closed.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {k : Fin d}

/-! ## Translates of `L¹_loc(U)` classes and of Sobolev functions -/

/-- The translate `τ_t f = f(· + t eₖ)` of an `L¹_loc(U)` class, `U` invariant in direction `k`. -/
noncomputable def translateClassU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (f : Lp_locU d 1 U) : Lp_locU d 1 U :=
  ⟨(f : (Fin d → ℝ) →ₘ[μU d U] ℝ).compMeasurePreserving (fun x => x + Pi.single k t)
      (hinv.measurePreserving hU.measurableSet t), by
    intro C hC hCU
    have hae : ⇑((f : (Fin d → ℝ) →ₘ[μU d U] ℝ).compMeasurePreserving (fun x => x + Pi.single k t)
        (hinv.measurePreserving hU.measurableSet t)) =ᵐ[μU d U]
        fun x => (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) :=
      AEEqFun.coeFn_compMeasurePreserving _ _
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) hae)).mpr ?_
    have h := locallyIntegrableOn_comp_add_single hU hinv
      (LplocLocallyIntegU d 1 le_rfl U hU f.prop) t
    rw [locallyIntegrableOn_iff hU.isLocallyClosed] at h
    exact memLp_one_iff_integrable.mpr (h C hCU hC)⟩

theorem translateClassU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (f : Lp_locU d 1 U) :
    ((translateClassU hU hinv t f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) :=
  AEEqFun.coeFn_compMeasurePreserving _ (hinv.measurePreserving hU.measurableSet t)

/-- **Weak derivatives commute with translation** on an invariant open set. -/
theorem isWeakMultiDerivU_translateClassU (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    (t : ℝ) {n : ℕ} (s : Fin n → Fin d) {f Df : Lp_locU d 1 U}
    (hf : IsWeakMultiDerivU U s f Df) :
    IsWeakMultiDerivU U s (translateClassU hU hinv t f) (translateClassU hU hinv t Df) := by
  intro ψ hψ
  have hψ' : (fun y => ψ (y + Pi.single k (-t))) ∈ Cc_inftyU d U :=
    hinv.translate_mem_Cc_inftyU (-t) hψ
  have hD : ∀ y, iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s)
      = iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s) := by
    intro y; rw [iteratedFDeriv_comp_add_right]
  have step1 : ∫ x, ((translateClassU hU hinv t f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x •
        iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d U)
      = ∫ x, (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) • iteratedFDeriv ℝ n ψ x (unitSeq s)
          ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClassU_coe hU hinv t f] with x hx
    rw [hx]
  have step2 : ∫ x, (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) • iteratedFDeriv ℝ n ψ x (unitSeq s)
        ∂(μU d U)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s)
          ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet t
      (fun y => (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s))
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have step3 : ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s)
        ∂(μU d U)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y •
          iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s) ∂(μU d U) := by
    congr 1; funext y; rw [hD]
  have step4 : ∫ y, (f : (Fin d → ℝ) → ℝ) y •
        iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s) ∂(μU d U)
      = (-1 : ℝ) ^ n • ∫ y, ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U) :=
    (isWeakMultiDerivU_iff.mp hf) _ hψ'
  have step5 : ∫ y, ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U)
      = ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + Pi.single k t) ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet t
      (fun y => ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y)
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have step6 : ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + Pi.single k t) ∂(μU d U)
      = ∫ x, ψ x • ((translateClassU hU hinv t Df : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x
          ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClassU_coe hU hinv t Df] with x hx
    rw [hx]
  rw [step1, step2, step3, step4, step5, step6]

variable {m : ℕ} {p : ℝ≥0∞}

/-- The translate `τ_t u = u(· + t eₖ) ∈ W^{m,p}(U)` of `u ∈ W^{m,p}(U)`, `U` invariant. -/
noncomputable def translateWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) : WkpU d m p U hU :=
  ⟨translateClassU hU hinv t u.val, by
    refine ⟨?_, fun n hn s => ?_⟩
    · refine (memLp_congr_ae (translateClassU_coe hU hinv t u.val)).mpr ?_
      exact (WkpU.memLp u).comp_measurePreserving (hinv.measurePreserving hU.measurableSet t)
    · have hIs := isWeakMultiDerivU_translateClassU hU hinv t s
        (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
      refine ⟨⟨_, hIs⟩, ?_⟩
      have huniq := WeakmultiderivU_unique hU s (translateClassU hU hinv t u.val) ⟨_, hIs⟩ _ hIs
      refine (memLp_congr_ae huniq).mpr ?_
      refine (memLp_congr_ae (translateClassU_coe hU hinv t _)).mpr ?_
      exact (WkpU.weakDeriv_memLp u n hn s).comp_measurePreserving
        (hinv.measurePreserving hU.measurableSet t)⟩

theorem translateWkpU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) :
    ⇑(translateWkpU hU hinv t u) =ᵐ[μU d U] fun x => u (x + Pi.single k t) :=
  translateClassU_coe hU hinv t u.val

/-- `D^s (τ_t u) = τ_t (D^s u)` a.e. -/
theorem weakDeriv_translateWkpU_ae (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) (n : ℕ+) (hn : n ≤ m) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (translateWkpU hU hinv t u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) (x + Pi.single k t) := by
  have hIs := isWeakMultiDerivU_translateClassU hU hinv t s
    (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
  have huniq := WeakmultiderivU_unique hU s (translateClassU hU hinv t u.val)
    (WkpU.hasWeakDeriv (translateWkpU hU hinv t u) n hn s) _ hIs
  exact huniq.trans (translateClassU_coe hU hinv t _)

/-! ## The difference quotient as a Sobolev function -/

/-- The difference quotient `D_k^h u = h⁻¹ (τ_h u − u) ∈ W^{m,p}(U)`. -/
noncomputable def diffQuotWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) : WkpU d m p U hU :=
  h⁻¹ • (translateWkpU hU hinv h u - u)

theorem diffQuotWkpU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) :
    ⇑(diffQuotWkpU hU hinv h u) =ᵐ[μU d U] diffQuot h k (u : (Fin d → ℝ) → ℝ) := by
  filter_upwards [WkpU.coeFn_smul h⁻¹ (translateWkpU hU hinv h u - u),
    WkpU.coeFn_sub' (translateWkpU hU hinv h u) u, translateWkpU_coe hU hinv h u] with x h1 h2 h3
  rw [diffQuotWkpU]
  rw [h1, h2, h3]
  rfl

/-- `∂ⱼ(D_k^h u) = D_k^h(∂ⱼu)` a.e. -/
theorem weakDeriv_diffQuotWkpU_ae (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) (n : ℕ+) (hn : n ≤ m) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (diffQuotWkpU hU hinv h u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] diffQuot h k (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) := by
  filter_upwards [WkpU.weakDeriv_smul h⁻¹ (translateWkpU hU hinv h u - u) n hn s,
    WkpU.weakDeriv_sub (translateWkpU hU hinv h u) u n hn s,
    weakDeriv_translateWkpU_ae hU hinv h u n hn s] with x h1 h2 h3
  rw [diffQuotWkpU]
  rw [h1, h2, h3]
  rfl


/-! ## `D_k^h` preserves `W₀^{1,p}(U)` -/

/-- `‖D_k^h v‖_{L^p(U)} ≤ 2‖h⁻¹‖ ‖v‖_{L^p(U)}` on an invariant `U`. -/
theorem eLpNorm_diffQuot_le_const_mul (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    (hp1 : 1 ≤ p) {v : (Fin d → ℝ) → ℝ} (hv : AEStronglyMeasurable v (μU d U)) (h : ℝ) :
    eLpNorm (diffQuot h k v) p (μU d U) ≤ (2 * ‖h⁻¹‖ₑ) * eLpNorm v p (μU d U) := by
  have hmp := hinv.measurePreserving hU.measurableSet h
  have hτ : AEStronglyMeasurable (fun x => v (x + Pi.single k h)) (μU d U) :=
    hv.comp_measurePreserving hmp
  have h1 := eLpNorm_sub_le (f := fun x => v (x + Pi.single k h)) (g := v) (μ := μU d U) (p := p)
    hτ hv hp1
  have h2 := eLpNorm_comp_measurePreserving (p := p) (g := v) hv hmp
  have h3 : eLpNorm (fun x => v (x + Pi.single k h)) p (μU d U) = eLpNorm v p (μU d U) := h2
  rw [h3, ← two_mul] at h1
  have h1' : eLpNorm (fun x => v (x + Pi.single k h) - v x) p (μU d U)
      ≤ 2 * eLpNorm v p (μU d U) := h1
  have h4 : diffQuot h k v = h⁻¹ • (fun x => v (x + Pi.single k h) - v x) := by
    funext x; simp only [diffQuot, Pi.smul_apply, smul_eq_mul]
  rw [h4, eLpNorm_const_smul]
  have h5 : ‖h⁻¹‖ₑ * eLpNorm (fun x => v (x + Pi.single k h) - v x) p (μU d U)
      ≤ ‖h⁻¹‖ₑ * (2 * eLpNorm v p (μU d U)) := mul_le_mul' le_rfl h1'
  rw [mul_left_comm, ← mul_assoc] at h5
  exact h5

/-- **Difference quotients preserve `W₀^{1,p}(U)`** (`U` invariant in direction `k`): if
`u ∈ W₀^{1,p}(U)` then `D_k^h u ∈ W₀^{1,p}(U)`. -/
theorem diffQuotWkpU_mem_WkpU0 (hU : IsOpen U) (hinv : IsTranslationInvariant U k) [Fact (1 ≤ p)]
    (h : ℝ) {u : WkpU d 1 p U hU} (hu : u ∈ WkpU0 d 1 p U hU) :
    diffQuotWkpU hU hinv h u ∈ WkpU0 d 1 p U hU := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hu' : u ∈ closure (WkpU0.baseSet d 1 p U hU) := hu
  obtain ⟨φ, hφb, hφlim⟩ := mem_closure_iff_seq_limit.mp hu'
  choose ψ hψ hφψ using hφb
  have hC : (2 * ‖h⁻¹‖ₑ) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) enorm_ne_top
  show diffQuotWkpU hU hinv h u ∈ closure (WkpU0.baseSet d 1 p U hU)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => diffQuotWkpU hU hinv h (φ n)) ?_
    (Eventually.of_forall fun n => ?_)
  · rw [WkpU.tendsto_iff_all_derivELpNorm] at hφlim ⊢
    intro n s
    have hlim := hφlim n s
    rcases n with ⟨m, hm⟩
    cases m with
    | zero =>
      simp only [WkpU.derivELpNorm] at hlim ⊢
      have hbound : ∀ j, eLpNorm ⇑(diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u) p (μU d U)
          ≤ (2 * ‖h⁻¹‖ₑ) * eLpNorm ⇑(φ j - u) p (μU d U) := by
        intro j
        have e1 : ⇑(diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u) =ᵐ[μU d U]
            diffQuot h k ((φ j : (Fin d → ℝ) → ℝ) - (u : (Fin d → ℝ) → ℝ)) := by
          filter_upwards [WkpU.coeFn_sub' (diffQuotWkpU hU hinv h (φ j)) (diffQuotWkpU hU hinv h u),
            diffQuotWkpU_coe hU hinv h (φ j), diffQuotWkpU_coe hU hinv h u] with x h1 h2 h3
          rw [h1, h2, h3]; simp only [diffQuot, Pi.sub_apply]; ring
        rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae (WkpU.coeFn_sub' (φ j) u)]
        exact eLpNorm_diffQuot_le_const_mul hU hinv hp1
          ((φ j).val.val.aestronglyMeasurable.sub u.val.val.aestronglyMeasurable) h
      have h2 := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
      rw [mul_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) hbound
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [WkpU.derivELpNorm] at hlim ⊢
      split_ifs at hlim ⊢ with hn
      · have hbound : ∀ j, eLpNorm
            ⇑(WkpU.weakDeriv (diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u) ⟨0 + 1, Nat.succ_pos 0⟩ hn s)
              p (μU d U)
            ≤ (2 * ‖h⁻¹‖ₑ) * eLpNorm ⇑(WkpU.weakDeriv (φ j - u) ⟨0 + 1, Nat.succ_pos 0⟩ hn s) p (μU d U) := by
          intro j
          have e1 : ⇑(WkpU.weakDeriv (diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u)
              ⟨0 + 1, Nat.succ_pos 0⟩ hn s) =ᵐ[μU d U]
              diffQuot h k ((WkpU.weakDeriv (φ j) ⟨0 + 1, Nat.succ_pos 0⟩ hn s : (Fin d → ℝ) → ℝ)
                - (WkpU.weakDeriv u ⟨0 + 1, Nat.succ_pos 0⟩ hn s : (Fin d → ℝ) → ℝ)) := by
            filter_upwards [WkpU.weakDeriv_sub (diffQuotWkpU hU hinv h (φ j)) (diffQuotWkpU hU hinv h u)
              ⟨0 + 1, Nat.succ_pos 0⟩ hn s,
              weakDeriv_diffQuotWkpU_ae hU hinv h (φ j) ⟨0 + 1, Nat.succ_pos 0⟩ hn s,
              weakDeriv_diffQuotWkpU_ae hU hinv h u ⟨0 + 1, Nat.succ_pos 0⟩ hn s] with x h1 h2 h3
            rw [h1, h2, h3]; simp only [diffQuot, Pi.sub_apply]; ring
          rw [eLpNorm_congr_ae e1,
            eLpNorm_congr_ae (WkpU.weakDeriv_sub (φ j) u ⟨0 + 1, Nat.succ_pos 0⟩ hn s)]
          exact eLpNorm_diffQuot_le_const_mul hU hinv hp1
            ((WkpU.weakDeriv (φ j) ⟨0 + 1, Nat.succ_pos 0⟩ hn s).aestronglyMeasurable.sub
              (WkpU.weakDeriv u ⟨0 + 1, Nat.succ_pos 0⟩ hn s).aestronglyMeasurable) h
        have h2 := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
        rw [mul_zero] at h2
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) hbound
      · exact tendsto_const_nhds
  · refine ⟨diffQuot h k (ψ n), hinv.diffQuot_mem_Cc_inftyU h (hψ n), ?_⟩
    have h2 : (fun x => (φ n : (Fin d → ℝ) → ℝ) (x + Pi.single k h)) =ᵐ[μU d U]
        fun x => ψ n (x + Pi.single k h) :=
      (hinv.measurePreserving hU.measurableSet h).quasiMeasurePreserving.ae_eq_comp (hφψ n)
    filter_upwards [diffQuotWkpU_coe hU hinv h (φ n), h2, hφψ n] with x hx1 hx2 hx3
    have hx2' : (φ n : (Fin d → ℝ) → ℝ) (x + Pi.single k h) = ψ n (x + Pi.single k h) := hx2
    rw [hx1]
    simp only [diffQuot]
    rw [hx2', hx3]

/-! ## Second-order weak derivatives: `∂ₖ(∂ⱼf)`, symmetry -/

section SecondOrder

variable {hU : IsOpen U}

/-- `∂ₖ(∂ⱼf) = D^{(j,k)} f` weakly, for `f ∈ W^{2,p}(U)`. -/
theorem isWeakMultiDerivU_weakDeriv_weakDeriv (f : WkpU d 2 p U hU) (j k : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => k)
      (WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _))
      (WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl ![j, k])) := by
  rw [isWeakMultiDerivU_iff]
  intro ψ hψ
  set χ : (Fin d → ℝ) → ℝ := fun y => fderiv ℝ ψ y (Pi.single k 1) with hχ
  have e0 : ∀ x, iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => k) = χ x := by
    intro x; simp [iteratedFDeriv_one_apply, unitSeq, hχ]
  have hχmem : χ ∈ Cc_inftyU d U := by
    have := FderivCcinfty (fun _ : Fin 1 => k) hψ
    have e : (fun x => iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => k)) = χ := funext e0
    rwa [e] at this
  have h1 := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _))) χ hχmem
  have h2 := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _))) ψ hψ
  have key : ∀ x, iteratedFDeriv ℝ 2 ψ x (unitSeq ![j, k])
      = iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) := by
    intro x
    rw [iteratedFDeriv_succ_apply_right' hψ.2.2 1 x, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    simp [unitSeq, Fin.init, hχ]
  set Dj := WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _)
    with hDj
  set Djk := WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl ![j, k]) with hDjk
  simp only [e0]
  have e1 : ∫ x, (Dj : (Fin d → ℝ) → ℝ) x • χ x ∂(μU d U)
      = ∫ x, χ x • (Dj : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
    congr 1; funext x; simp only [smul_eq_mul]; ring
  rw [e1]
  have h1' : ∫ x, χ x • (Dj : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = -∫ x, (f : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) ∂(μU d U) := by
    rw [h1]; simp
  rw [h1']
  simp only [key] at h2
  rw [h2]
  simp

/-- **Symmetry of mixed second weak derivatives**: `D^{(j,k)} f = D^{(k,j)} f` a.e. for
`f ∈ W^{2,p}(U)`. -/
theorem weakDeriv_two_symm_ae (f : WkpU d 2 p U hU) (j k : Fin d) :
    ((WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _) : Lp_locU d 1 U) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
    ((WeakmultiderivU U f.val ![k, j] (WkpU.hasWeakDeriv f 2 le_rfl _) : Lp_locU d 1 U) :
      (Fin d → ℝ) → ℝ) := by
  apply WeakDerivUniqU hU (WeakmultiderivU_spec U f.val ![j, k] _)
  rw [isWeakMultiDerivU_iff]
  intro ψ hψ
  have h := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val ![k, j] (WkpU.hasWeakDeriv f 2 le_rfl _))) ψ hψ
  have hψ2 : ContDiff ℝ 2 ψ := hψ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym : ∀ x, iteratedFDeriv ℝ 2 ψ x (unitSeq ![j, k]) = iteratedFDeriv ℝ 2 ψ x (unitSeq ![k, j]) := by
    intro x
    have hs : IsSymmSndFDerivAt ℝ ψ x := hψ2.contDiffAt.isSymmSndFDerivAt (by simp)
    simp only [iteratedFDeriv_two_apply, unitSeq]
    simp
    exact hs _ _
  simp only [hsym]
  exact h

/-- For `f ∈ W^{2,p}(U)`, the weak partial derivative `∂ⱼf` as an element of `W^{1,p}(U)`. -/
noncomputable def WkpU.partialElem (f : WkpU d 2 p U hU) (j : Fin d) : WkpU d 1 p U hU :=
  ⟨WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _), by
    refine ⟨WkpU.weakDeriv_memLp f 1 (by norm_num) (fun _ => j), fun n hn s => ?_⟩
    have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
    subst h1
    set i : Fin ((1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).pos⟩ with hi
    have hs : s = fun _ => s i := by
      funext a; congr 1
      exact Fin.ext (by have := a.isLt; have := i.isLt; omega)
    rw [hs]
    have hIs := isWeakMultiDerivU_weakDeriv_weakDeriv f j (s i)
    refine ⟨⟨_, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => s i) _ ⟨_, hIs⟩ _ hIs
    exact (memLp_congr_ae huniq).mpr (WkpU.weakDeriv_memLp f 2 le_rfl ![j, s i])⟩

theorem WkpU.partialElem_val (f : WkpU d 2 p U hU) (j : Fin d) :
    (WkpU.partialElem f j).val
      = WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _) := rfl

/-- `∂ₖ(∂ⱼf) = D^{(j,k)} f` a.e. -/
theorem WkpU.weakDeriv_partialElem_ae (f : WkpU d 2 p U hU) (j k : Fin d) :
    (WkpU.weakDeriv (WkpU.partialElem f j) 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      ((WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _) : Lp_locU d 1 U) :
        (Fin d → ℝ) → ℝ) :=
  WeakmultiderivU_unique hU _ _ (WkpU.hasWeakDeriv (WkpU.partialElem f j) 1 le_rfl _) _
    (isWeakMultiDerivU_weakDeriv_weakDeriv f j k)

end SecondOrder

/-! ## Convergence `D_k^h u → ∂ₖu` in `W^{1,p}(U)` and the main theorem -/

/-- If `g ∈ W^{1,p}(U)` has class `∂ₖu` and derivatives `∂ⱼg = ∂ₖ(∂ⱼu)` (where `∂ⱼu` is realised by
`e j ∈ W^{1,p}(U)`), then `D_k^{1/(n+1)} u → g` in `W^{1,p}(U)`. -/
theorem tendsto_diffQuotWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (u g : WkpU d 1 p U hU) (e : Fin d → WkpU d 1 p U hU)
    (hg : ⇑g =ᵐ[μU d U] (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ))
    (he : ∀ j, ⇑(e j) =ᵐ[μU d U] (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ))
    (hg' : ∀ j, (WkpU.weakDeriv g 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv (e j) 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ)) :
    Tendsto (fun n : ℕ => diffQuotWkpU hU hinv (1 / ((n : ℝ) + 1)) u) atTop (𝓝 g) := by
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    simp only [mem_compl_iff, mem_singleton_iff]
    positivity
  rw [WkpU.tendsto_iff_all_derivELpNorm]
  intro n s
  rcases n with ⟨m, hm⟩
  cases m with
  | zero =>
    simp only [WkpU.derivELpNorm]
    have h1 := (WkpU.tendsto_eLpNorm_diffQuot_sub hpt hinv u).comp hseq
    refine h1.congr fun n => ?_
    show eLpNorm (fun x => diffQuot (1 / ((n : ℝ) + 1)) k (u : (Fin d → ℝ) → ℝ) x
        - (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) x) p (μU d U)
      = eLpNorm ⇑(diffQuotWkpU hU hinv (1 / ((n : ℝ) + 1)) u - g) p (μU d U)
    refine eLpNorm_congr_ae ?_
    filter_upwards [WkpU.coeFn_sub' (diffQuotWkpU hU hinv (1 / ((n : ℝ) + 1)) u) g,
      diffQuotWkpU_coe hU hinv (1 / ((n : ℝ) + 1)) u, hg] with x h1 h2 h3
    rw [h1, h2, h3]
  | succ m =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [WkpU.derivELpNorm]
    split_ifs with hn
    · have hs : s = fun _ => s 0 := by
        funext a; congr 1
        exact Fin.ext (by have := a.isLt; omega)
      rw [hs]
      show Tendsto (fun n : ℕ => eLpNorm
        ⇑(WkpU.weakDeriv (diffQuotWkpU hU hinv (1 / ((n : ℝ) + 1)) u - g) 1 le_rfl (fun _ => s 0))
        p (μU d U)) atTop (𝓝 0)
      have h1 := (WkpU.tendsto_eLpNorm_diffQuot_sub hpt hinv (e (s 0))).comp hseq
      refine h1.congr fun n => ?_
      show eLpNorm (fun x => diffQuot (1 / ((n : ℝ) + 1)) k (e (s 0) : (Fin d → ℝ) → ℝ) x
          - (WkpU.weakDeriv (e (s 0)) 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) x) p (μU d U)
        = eLpNorm ⇑(WkpU.weakDeriv (diffQuotWkpU hU hinv (1 / ((n : ℝ) + 1)) u - g) 1 le_rfl
            (fun _ => s 0)) p (μU d U)
      refine eLpNorm_congr_ae ?_
      have hτ : (fun x => (e (s 0) : (Fin d → ℝ) → ℝ) (x + Pi.single k (1 / ((n : ℝ) + 1))))
          =ᵐ[μU d U] fun x =>
            (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) (x + Pi.single k (1 / ((n : ℝ) + 1))) :=
        (hinv.measurePreserving hU.measurableSet _).quasiMeasurePreserving.ae_eq_comp (he (s 0))
      filter_upwards [WkpU.weakDeriv_sub (diffQuotWkpU hU hinv (1 / ((n : ℝ) + 1)) u) g 1 le_rfl (fun _ => s 0),
        weakDeriv_diffQuotWkpU_ae hU hinv (1 / ((n : ℝ) + 1)) u 1 le_rfl (fun _ => s 0),
        hg' (s 0), he (s 0), hτ] with x h1 h2 h3 h4 h5
      have h5' : (e (s 0) : (Fin d → ℝ) → ℝ) (x + Pi.single k (1 / ((n : ℝ) + 1)))
          = (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ)
              (x + Pi.single k (1 / ((n : ℝ) + 1))) := h5
      rw [h1, h2, h3]
      simp only [diffQuot]
      rw [h4, h5']
    · exact tendsto_const_nhds

/-- **`∂ₖf ∈ W₀^{1,p}(U)` for `f ∈ W₀^{1,p}(U) ∩ W^{2,p}(U)` and an invariant (tangential) direction
`k`** (`1 ≤ p < ∞`). Here `f₂ ∈ W^{2,p}(U)` and `f₁ ∈ W₀^{1,p}(U)` are the same function
(`f₁.val = f₂.val`), and `∂ₖf = WkpU.partialElem f₂ k`. -/
theorem partialElem_mem_WkpU0_of_tangential (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (f₂ : WkpU d 2 p U hU) (f₁ : WkpU d 1 p U hU)
    (hval : f₁.val = f₂.val) (hf₁ : f₁ ∈ WkpU0 d 1 p U hU) :
    WkpU.partialElem f₂ k ∈ WkpU0 d 1 p U hU := by
  have hcoe : ∀ j, ⇑(WkpU.partialElem f₂ j) =ᵐ[μU d U]
      (WkpU.weakDeriv f₁ 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) := by
    intro j
    have hspec : IsWeakMultiDerivU U (fun _ : Fin 1 => j) f₁.val
        (WeakmultiderivU U f₂.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f₂ 1 (by norm_num) _)) := by
      rw [hval]; exact WeakmultiderivU_spec U f₂.val _ _
    exact (WeakmultiderivU_unique hU _ f₁.val (WkpU.hasWeakDeriv f₁ 1 le_rfl _) _ hspec).symm
  have hlim := tendsto_diffQuotWkpU hU hinv hpt f₁ (WkpU.partialElem f₂ k)
    (fun j => WkpU.partialElem f₂ j) (hcoe k) hcoe (fun j =>
      ((WkpU.weakDeriv_partialElem_ae f₂ k j).trans (weakDeriv_two_symm_ae f₂ k j)).trans
        (WkpU.weakDeriv_partialElem_ae f₂ j k).symm)
  have hclosed : IsClosed (WkpU0 d 1 p U hU : Set (WkpU d 1 p U hU)) := isClosed_closure
  exact hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => diffQuotWkpU_mem_WkpU0 hU hinv _ hf₁)

end Sobolev
