import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Translation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz

/-!
# Smooth multipliers on `W^{s,p}(Ω)` for every real `s ≥ 0`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F` a real Banach space, `1 ≤ p < ∞`, and `s ≥ 0` real, `s = k + σ` with `k = ⌊s⌋₊` and
`σ = Int.fract s`. For `f ∈ W^{s,p}(Ω; F)` and a scalar multiplier `ψ`, the Leibniz formula
`D^k (ψ f) = Σ_{S ⊆ Fin k} D^{|S|} ψ ⊗ D^{|Sᶜ|} f` (`Sobolev/Calculus/Leibniz`) reduces the
top-order Gagliardo seminorm of `ψ f` to the seminorms `[D^{|S|} ψ ⊗ D^j f]_{W^{σ,p}(Ω)}`, `j ≤ k`,
which a bilinear Lipschitz-multiplier bound controls by `[D^j f]_{W^{σ,p}(Ω)}` and
`‖D^j f‖_{Lᵖ(Ω)}`.

## Main results

* `fracDiffENorm_bilin_le_of_lipschitzOnWith`: for a continuous bilinear map `Φ`, a multiplier `φ`
  `L`-Lipschitz and bounded by `M` on `Ω`, and `g` a.e. strongly measurable on `Ω`,
  `[Φ(φ, g)]_{W^{s,p}(Ω)} ≤ ‖Φ‖ (M [g]_{W^{s,p}(Ω)} + ‖κ_{L,2M}‖_{Lᵖ} ‖g‖_{Lᵖ(Ω)})`;
  finiteness `fracDiffENorm_bilin_lt_top_of_lipschitzOnWith` (`0 < s < 1`).
* **`MemWsp.contDiffOn_smul`**: `ψ f ∈ W^{s,p}(Ω)` for `f ∈ W^{s,p}(Ω)` and `ψ ∈ C^k(Ω)` whose
  derivatives `D^i ψ`, `i ≤ k`, are bounded and Lipschitz on `Ω`, provided the lower-order
  differentials `D^j f`, `j < k`, have finite Gagliardo seminorm of order `σ` on `Ω` (automatic
  for `s < 1`, on `E`, and on domains with `W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)`).
* `MemWsp.contDiff_smul_of_isBounded`: the same on a bounded `Ω` for every `ψ ∈ C^{k+1}(E)`.
* **`MemWsp.contDiff_smul`**: on the whole space, `ψ f ∈ W^{s,p}(E)` for `f ∈ W^{s,p}(E)` and
  `ψ ∈ C^{k+1}(E)` with bounded derivatives up to order `k + 1` (no further hypothesis).

## Implementation notes

* The lower-order hypothesis is needed on general open sets: `D (ψ f)` contains `Dψ ⊗ f`, and
  `f ∈ W^{1,p}(Ω)` need not have `[f]_{W^{σ,p}(Ω)} < ∞` without some regularity of `Ω`. On the
  whole space it follows from `MemWkp.fracDiffENorm_lt_top` (`W^{1,p}(E) ⊆ W^{σ,p}(E)`).
* The bilinear bound repeats the proof of the scalar bound
  `fracDiffENorm_smul_le_of_lipschitzOnWith` (`Sobolev/Fractional/Calculus/Multiplier.lean`), with
  `φ x • g x` replaced by `Φ (φ x) (g x)`.
-/

open MeasureTheory TopologicalSpace Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Bilinear Lipschitz multipliers -/

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G₁ G₂ G₃ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
  [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- **Pointwise bilinear product bound**: `‖Q_{Φ(φ, g)}(x, y)‖ ≤
‖Φ‖ (‖φ x‖ ‖Q_g(x, y)‖ + ‖g y‖ ‖x - y‖^{-(s+n/p)} ‖φ x - φ y‖)`. -/
theorem norm_fracDiffQuot_bilin_le (Φ : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (φ : E → G₁) (g : E → G₂)
    (z : E × E) :
    ‖fracDiffQuot p s (fun x => Φ (φ x) (g x)) z‖ ≤ ‖Φ‖ * (‖φ z.1‖ * ‖fracDiffQuot p s g z‖ +
      ‖g z.2‖ * (‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) * ‖φ z.1 - φ z.2‖)) := by
  have hr : 0 ≤ ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) := Real.rpow_nonneg (norm_nonneg _) _
  simp only [fracDiffQuot_apply, norm_smul, Real.norm_of_nonneg hr]
  have h : Φ (φ z.1) (g z.1) - Φ (φ z.2) (g z.2) =
      Φ (φ z.1) (g z.1 - g z.2) + Φ (φ z.1 - φ z.2) (g z.2) := by
    rw [map_sub, map_sub, sub_apply, sub_add_sub_cancel]
  rw [h]
  calc ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) *
        ‖Φ (φ z.1) (g z.1 - g z.2) + Φ (φ z.1 - φ z.2) (g z.2)‖
      ≤ ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) *
          (‖Φ‖ * ‖φ z.1‖ * ‖g z.1 - g z.2‖ + ‖Φ‖ * ‖φ z.1 - φ z.2‖ * ‖g z.2‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (Φ.le_opNorm₂ _ _) (Φ.le_opNorm₂ _ _))
    _ = _ := by ring

/-- **Bilinear Lipschitz multipliers on a set**: for a continuous bilinear map `Φ`, `φ`
`L`-Lipschitz on `Ω` with `‖φ‖ ≤ M` on `Ω` (`Ω` null-measurable), `1 ≤ p < ∞` and `g` a.e.
strongly measurable on `Ω`,
`[Φ(φ, g)]_{W^{s,p}(Ω)} ≤ ‖Φ‖ (M [g]_{W^{s,p}(Ω)} + ‖κ_{L,2M}‖_{Lᵖ} ‖g‖_{Lᵖ(Ω)})`, with the
kernel `κ_{L,2M} = PDEResLib.fracLipKernel p s L (2M)`. -/
theorem fracDiffENorm_bilin_le_of_lipschitzOnWith (Φ : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) {φ : E → G₁} {L M : ℝ≥0}
    (hφL : LipschitzOnWith L φ Ω) (hφM : ∀ x ∈ Ω, ‖φ x‖ ≤ M) {g : E → G₂}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x => Φ (φ x) (g x)) ≤ ‖Φ‖ₑ * (M * fracDiffENorm μ Ω p s g +
      eLpNorm (fracLipKernel p s L (2 * M)) p μ * eLpNorm g p (μ.restrict Ω)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set k := fracLipKernel (E := E) p s L (2 * M)
  have hk : StronglyMeasurable k := (measurable_fracLipKernel _ _ _ _).stronglyMeasurable
  have hΩV : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem₀ hΩ
  have hae : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), z.1 ∈ Ω ∧ z.2 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst.ae hΩV).and (Measure.quasiMeasurePreserving_snd.ae hΩV)
  have hpt : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      ‖fracDiffQuot p s (fun x => Φ (φ x) (g x)) z‖ ≤ (‖Φ‖ • ((M : ℝ) • (fun z =>
        ‖fracDiffQuot p s g z‖) + fun z : E × E => ‖g z.2‖ * ‖k (z.1 - z.2)‖)) z := by
    filter_upwards [hae] with z ⟨h₁, h₂⟩
    refine (norm_fracDiffQuot_bilin_le Φ φ g z).trans (mul_le_mul_of_nonneg_left
      (add_le_add ?_ ?_) Φ.opNorm_nonneg)
    · exact mul_le_mul_of_nonneg_right (hφM _ h₁) (norm_nonneg _)
    · refine mul_le_mul_of_nonneg_left ((rpow_mul_le_fracLipKernel (hφL.norm_sub_le h₁ h₂)
        ?_).trans (Real.le_norm_self _)) (norm_nonneg _)
      calc ‖φ z.1 - φ z.2‖ ≤ ‖φ z.1‖ + ‖φ z.2‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hφM _ h₁) (hφM _ h₂)
        _ = ((2 * M : ℝ≥0) : ℝ) := by push_cast; ring
  have hgm := hg.fracDiffQuot p s
  have h₁ : AEStronglyMeasurable ((M : ℝ) • fun z => ‖fracDiffQuot p s g z‖)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := hgm.norm.const_smul _
  have h₂ : AEStronglyMeasurable (fun z : E × E => ‖g z.2‖ * ‖k (z.1 - z.2)‖)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    hg.comp_snd.norm.mul (hk.comp_measurable
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.norm
  rw [fracDiffENorm, fracDiffENorm]
  have hm : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      ‖fracDiffQuot p s (fun x => Φ (φ x) (g x)) z‖ₑ ≤
        ‖(‖Φ‖ • ((M : ℝ) • (fun z => ‖fracDiffQuot p s g z‖) +
          fun z : E × E => ‖g z.2‖ * ‖k (z.1 - z.2)‖)) z‖ₑ := hpt.mono fun z hz => by
    rw [← ofReal_norm, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hz.trans (le_abs_self _))
  have hφm : AEStronglyMeasurable φ (μ.restrict Ω) :=
    hφL.continuousOn.aestronglyMeasurable_of_ae_mem hΩV
  refine (eLpNorm_mono_eNorm_ae
    ((Φ.aestronglyMeasurable_comp₂ hφm hg).fracDiffQuot p s) hm).trans ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg Φ), ofReal_norm]
  gcongr
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_const_smul, eLpNorm_norm _ hgm, Real.enorm_eq_ofReal M.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  · rw [mul_comm]
    exact eLpNorm_prod_le_of_le_mul hp₀ hp' (ν₀ := μ) Measure.restrict_le_self (by fun_prop) hg hk
      (ae_of_all _ fun z => by rw [norm_mul, norm_norm, norm_norm])

/-- **Bilinear Lipschitz multipliers, finiteness**: under the hypotheses of
`fracDiffENorm_bilin_le_of_lipschitzOnWith`, for `0 < s < 1`, `[g]_{W^{s,p}(Ω)} < ∞` and
`g ∈ Lᵖ(Ω)` give `[Φ(φ, g)]_{W^{s,p}(Ω)} < ∞`. -/
theorem fracDiffENorm_bilin_lt_top_of_lipschitzOnWith (Φ : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    {φ : E → G₁} {L M : ℝ≥0} (hφL : LipschitzOnWith L φ Ω) (hφM : ∀ x ∈ Ω, ‖φ x‖ ≤ M)
    {g : E → G₂} (hg : AEStronglyMeasurable g (μ.restrict Ω))
    (hgs : fracDiffENorm μ Ω p s g < ⊤) (hg₂ : eLpNorm g p (μ.restrict Ω) < ⊤) :
    fracDiffENorm μ Ω p s (fun x => Φ (φ x) (g x)) < ⊤ := by
  refine (fracDiffENorm_bilin_le_of_lipschitzOnWith Φ hp hp' hΩ hφL hφM hg).trans_lt ?_
  refine ENNReal.mul_lt_top enorm_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hgs, ENNReal.mul_lt_top ?_ hg₂⟩)
  exact eLpNorm_fracLipKernel_lt_top μ (zero_lt_one.trans_le hp).ne' hp' hs₀ hs₁ L.coe_nonneg
    (2 * M).coe_nonneg

end Bilinear

/-! ### Smooth multipliers -/

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {f : E → F} {ψ : E → ℝ}

/-- **Smooth multipliers on `W^{s,p}(Ω)`**, `s = k + σ ≥ 0` real, `1 ≤ p < ∞`: if
`f ∈ W^{s,p}(Ω; F)`, `ψ ∈ C^k(Ω)` and each `D^i ψ`, `i ≤ k`, is bounded and Lipschitz on `Ω`, and
the lower-order differentials `D^j f`, `j < k`, have finite Gagliardo seminorm of order `σ` on
`Ω`, then `ψ f ∈ W^{s,p}(Ω; F)`. The last hypothesis is void for `s < 1` and holds on the whole
space (`MemWsp.contDiff_smul`) and on domains with `W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)`. -/
theorem MemWsp.contDiffOn_smul (hf : MemWsp μ Ω p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hψ : ContDiffOn ℝ ⌊s⌋₊ ψ Ω)
    (hM : ∀ i ≤ ⌊s⌋₊, ∃ M, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M)
    (hL : ∀ i ≤ ⌊s⌋₊, ∃ L, LipschitzOnWith L (iteratedFDeriv ℝ i ψ) Ω)
    (hlow : ∀ j < ⌊s⌋₊, fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω j f) < ⊤) :
    MemWsp μ Ω p s (fun x => ψ x • f x) := by
  obtain ⟨M, hM'⟩ := exists_bound_iteratedFDeriv (S := (Ω : Set E)) hM
  refine ⟨hf.1.contDiffOn_smul hψ hM', fun hσ => ?_⟩
  have hσ0 : 0 < Int.fract s := (Int.fract_nonneg s).lt_of_ne' hσ
  have hg : ∀ j ≤ ⌊s⌋₊,
      fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω j f) < ⊤ := by
    intro j hj
    rcases hj.lt_or_eq with h | rfl
    exacts [hlow j h, hf.2 hσ]
  rw [fracDiffENorm_congr_ae (hf.1.weakIteratedFDeriv_contDiffOn_smul hψ le_rfl)]
  simp_rw [leibniz_eq_sum]
  refine (fracDiffENorm_sum_le _ hp fun S _ => ?_).trans_lt
    (ENNReal.sum_lt_top.2 fun S _ => ?_)
  · obtain ⟨L, hLS⟩ := hL #S (card_finset_fin_le S)
    exact (leibnizTermCLM E F S).aestronglyMeasurable_comp₂
      (hLS.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      (hf.1.memLp_weakIteratedFDeriv (card_finset_fin_le Sᶜ)).aestronglyMeasurable
  · obtain ⟨L, hLS⟩ := hL #S (card_finset_fin_le S)
    have hmem := hf.1.memLp_weakIteratedFDeriv (card_finset_fin_le Sᶜ)
    exact fracDiffENorm_bilin_lt_top_of_lipschitzOnWith (leibnizTermCLM E F S) hp hp' hσ0
      (Int.fract_lt_one s) Ω.isOpen.measurableSet.nullMeasurableSet hLS
      (fun x hx => (hM' _ (card_finset_fin_le S) x hx).trans (Real.le_coe_toNNReal M)) hmem.aestronglyMeasurable
      (hg _ (card_finset_fin_le Sᶜ)) hmem.eLpNorm_lt_top

/-- **Smooth multipliers on bounded sets**: for a bounded open `Ω`, `ψ ∈ C^{k+1}(E)`,
`k = ⌊s⌋₊`, and `f ∈ W^{s,p}(Ω; F)` whose lower-order differentials `D^j f`, `j < k`, have
finite Gagliardo seminorm of order `σ = Int.fract s` on `Ω`, `ψ f ∈ W^{s,p}(Ω; F)`
(`1 ≤ p < ∞`). -/
theorem MemWsp.contDiff_smul_of_isBounded (hf : MemWsp μ Ω p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hb : Bornology.IsBounded (Ω : Set E)) (hψ : ContDiff ℝ (⌊s⌋₊ + 1) ψ)
    (hlow : ∀ j < ⌊s⌋₊, fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω j f) < ⊤) :
    MemWsp μ Ω p s (fun x => ψ x • f x) := by
  refine hf.contDiffOn_smul hp hp' (hψ.of_le (by exact_mod_cast Nat.le_succ _)).contDiffOn
    (fun i hi => ?_) (fun i hi => ?_) hlow
  · obtain ⟨M, hM⟩ := exists_norm_le_of_isBounded hb.closure
      (hψ.continuous_iteratedFDeriv (by exact_mod_cast hi.trans (Nat.le_succ _))).continuousOn
    exact ⟨M, fun x hx => hM x (subset_closure hx)⟩
  · exact exists_lipschitzOnWith_of_isBounded hb
      (hψ.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + i ≤ ⌊s⌋₊ + 1)))

/-- **Smooth multipliers on the whole space**: for `ψ ∈ C^{k+1}(E)`, `k = ⌊s⌋₊`, with bounded
derivatives up to order `k + 1`, and `f ∈ W^{s,p}(E; F)`, `ψ f ∈ W^{s,p}(E; F)` (`1 ≤ p < ∞`,
every real `s ≥ 0`). -/
theorem MemWsp.contDiff_smul (hf : MemWsp μ ⊤ p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hψ : ContDiff ℝ (⌊s⌋₊ + 1) ψ)
    (hM : ∀ i ≤ ⌊s⌋₊ + 1, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    MemWsp μ ⊤ p s (fun x => ψ x • f x) := by
  by_cases hσ : Int.fract s = 0
  · exact (memWsp_iff_of_fract_eq_zero hσ).2 ((memWsp_iff_of_fract_eq_zero hσ).1 hf
      |>.contDiffOn_smul (hψ.of_le (by exact_mod_cast Nat.le_succ _)).contDiffOn
        (exists_bound_iteratedFDeriv fun i hi => let ⟨M, hM⟩ := hM i (hi.trans (Nat.le_succ _))
          ⟨M, fun x _ => hM x⟩).choose_spec)
  have hσ0 : 0 < Int.fract s := (Int.fract_nonneg s).lt_of_ne' hσ
  refine hf.contDiffOn_smul hp hp' (hψ.of_le (by exact_mod_cast Nat.le_succ _)).contDiffOn
    (fun i hi => ?_) (fun i hi => ?_) (fun j hj => ?_)
  · obtain ⟨M, hM⟩ := hM i (hi.trans (Nat.le_succ _))
    exact ⟨M, fun x _ => hM x⟩
  · obtain ⟨M, hM⟩ := hM (i + 1) (Nat.add_le_add_right hi 1)
    refine ⟨M.toNNReal, (lipschitzWith_of_nnnorm_fderiv_le
      (hψ.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_of_le hi))
      fun x => ?_).lipschitzOnWith⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
    exact (hM x).trans (Real.le_coe_toNNReal M)
  · have h := (hf.1.weakIteratedFDeriv_memWkp (show j + 1 ≤ ⌊s⌋₊ from hj)).fracDiffENorm_lt_top
      hp hp' hσ0 (Int.fract_lt_one s)
    simpa only [Opens.coe_top] using h

end Multiplier

end PDEResLib
