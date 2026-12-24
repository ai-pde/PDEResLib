import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# The Gagliardo–Nirenberg inequality on `W₀^{1,2}`

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`. There is a
constant `C = C(E, μ)` such that for every open `Ω` and every `v ∈ W₀^{1,2}(Ω)`,

`‖v‖_{L^{2(n+2)/n}(Ω)} ≤ C ‖v‖_{L²(Ω)}^{2/(n+2)} ‖Dv‖_{L²(Ω)}^{n/(n+2)}`

(Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, (3.4) on a time slice). This is the spatial
ingredient of the parabolic embedding `V₂ ⊂ L^{2(n+2)/n}`.

## Main results

* `PDEResLib.MemWkpZero.eLpNorm_le_mul_rpow_of_forall_testFunction`: a multiplicative bound
  `‖φ‖_{L^q} ≤ C ‖φ‖_{Lᵖ}^a ‖Dφ‖_{Lᵖ}^b` for all test functions `φ ∈ 𝓓(Ω, F)` extends to
  `W₀^{1,p}(Ω; F)`, `1 ≤ p` (the left side by Fatou along an a.e. convergent subsequence).
* `PDEResLib.exists_eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_weakFDeriv_rpow`: the Gagliardo–Nirenberg
  inequality, with
  `C` independent of `Ω`. For `n ≥ 3`: Hölder between `L²` and `L^{2*}`
  (`Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`) and the Sobolev inequality on
  `W₀^{1,2}`.
  For `n = 2` (Ladyzhenskaya): the endpoint Sobolev inequality applied to `φ²`,
  `‖φ‖₄² = ‖φ²‖₂ ≤ K ‖D(φ²)‖₁ ≤ 2K ‖φ‖₂ ‖Dφ‖₂`. For `n = 1`: `‖φ‖_∞² ≤ C ‖(φ²)'‖₁ ≤ 2C ‖φ‖₂ ‖φ'‖₂`
  and `‖φ‖₆ ≤ ‖φ‖₂^{1/3} ‖φ‖_∞^{2/3}`; then density.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Module Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}

omit [μ.IsAddHaarMeasure] in
/-- **Multiplicative bounds for test functions extend to `W₀^{1,p}(Ω; F)`**, `1 ≤ p`: if
`‖φ‖_{L^q(Ω)} ≤ C ‖φ‖_{Lᵖ(Ω)}^a ‖Dφ‖_{Lᵖ(Ω)}^b` for every `φ ∈ 𝓓(Ω, F)` (`a, b ≥ 0`), then the same
holds for every `v ∈ W₀^{1,p}(Ω; F)` with its weak differential. -/
theorem MemWkpZero.eLpNorm_le_mul_rpow_of_forall_testFunction {p q : ℝ≥0∞} {v : E → F}
    (hv : MemWkpZero μ Ω p 1 v) (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (h : ∀ φ : 𝓓(Ω, F), eLpNorm φ q (μ.restrict Ω) ≤
      C * eLpNorm φ p (μ.restrict Ω) ^ a * eLpNorm (fderiv ℝ φ) p (μ.restrict Ω) ^ b) :
    eLpNorm v q (μ.restrict Ω) ≤
      C * eLpNorm v p (μ.restrict Ω) ^ a * eLpNorm (weakFDeriv μ Ω v) p (μ.restrict Ω) ^ b := by
  set ν := μ.restrict (Ω : Set E)
  obtain ⟨φ, hφ⟩ := hv.2
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hvm : AEStronglyMeasurable v ν := hv.memLp.aestronglyMeasurable
  have hDvm : AEStronglyMeasurable (weakFDeriv μ Ω v) ν :=
    (hv.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hm (j m : ℕ) (hj : j ≤ 1) : AEStronglyMeasurable (fun x =>
      iteratedFDeriv ℝ j (φ m) x - weakIteratedFDeriv μ Ω j v x) ν :=
    ((φ m).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable.sub
      (hv.1.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
  have hφm : ∀ m, AEStronglyMeasurable (φ m) ν := fun m => (φ m).continuous.aestronglyMeasurable
  have hDφm : ∀ m, AEStronglyMeasurable (fderiv ℝ (φ m)) ν := fun m =>
    ((φ m).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
  -- convergence of the functions and of their differentials
  have h0 : Tendsto (fun m => eLpNorm (fun x => φ m x - v x) p ν) atTop (𝓝 0) := by
    refine (hφ 0 (Nat.zero_le 1)).congr fun m => eLpNorm_congr_norm_ae (hm 0 m zero_le_one)
      ((hφm m).sub hvm) (ae_of_all _ fun x => ?_)
    rw [weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map]
  have h1 : Tendsto (fun m => eLpNorm (fun x => fderiv ℝ (φ m) x - weakFDeriv μ Ω v x) p ν)
      atTop (𝓝 0) := by
    refine (hφ 1 le_rfl).congr fun m => eLpNorm_congr_norm_ae (hm 1 m le_rfl)
      ((hDφm m).sub hDvm) (ae_of_all _ fun x => ?_)
    have e : iteratedFDeriv ℝ 1 (φ m) x - weakIteratedFDeriv μ Ω 1 v x =
        (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ (φ m) x - weakFDeriv μ Ω v x) := by
      ext m'
      simp [weakIteratedFDeriv_one_eq]
    rw [e, LinearIsometryEquiv.norm_map]
  -- upper bounds for the right-hand sides
  set U : ℕ → ℝ≥0∞ := fun m => C * (eLpNorm v p ν + eLpNorm (fun x => φ m x - v x) p ν) ^ a *
    (eLpNorm (weakFDeriv μ Ω v) p ν +
      eLpNorm (fun x => fderiv ℝ (φ m) x - weakFDeriv μ Ω v x) p ν) ^ b
  have hU : ∀ m, eLpNorm (φ m) q ν ≤ U m := by
    intro m
    refine (h (φ m)).trans ?_
    have e1 : eLpNorm (φ m) p ν ≤ eLpNorm v p ν + eLpNorm (fun x => φ m x - v x) p ν := by
      have : (φ m : E → F) = v + fun x => φ m x - v x := by ext x; simp
      conv_lhs => rw [this]
      exact eLpNorm_add_le (μ := ν) hp
    have e2 : eLpNorm (fderiv ℝ (φ m)) p ν ≤ eLpNorm (weakFDeriv μ Ω v) p ν +
        eLpNorm (fun x => fderiv ℝ (φ m) x - weakFDeriv μ Ω v x) p ν := by
      calc eLpNorm (fderiv ℝ (φ m)) p ν
          ≤ eLpNorm (fun x => ‖weakFDeriv μ Ω v x‖ +
              ‖fderiv ℝ (φ m) x - weakFDeriv μ Ω v x‖) p ν :=
            eLpNorm_mono (hDφm m) fun x => by
              rw [Real.norm_of_nonneg (by positivity)]; exact norm_le_norm_add_norm_sub' _ _
        _ ≤ eLpNorm (fun x => ‖weakFDeriv μ Ω v x‖) p ν +
              eLpNorm (fun x => ‖fderiv ℝ (φ m) x - weakFDeriv μ Ω v x‖) p ν :=
            eLpNorm_add_le (μ := ν) hp
        _ = _ := by
          have hm' : AEStronglyMeasurable (fun x => fderiv ℝ (φ m) x - weakFDeriv μ Ω v x)
              ν := (hDφm m).sub hDvm
          rw [eLpNorm_norm _ hDvm, eLpNorm_norm _ hm']
    exact mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow e1 ha) _)
      (ENNReal.rpow_le_rpow e2 hb)
  have hUlim : Tendsto U atTop
      (𝓝 (C * eLpNorm v p ν ^ a * eLpNorm (weakFDeriv μ Ω v) p ν ^ b)) := by
    have hv1 : eLpNorm v p ν ≠ ⊤ := hv.memLp.eLpNorm_ne_top
    have hv2 : eLpNorm (weakFDeriv μ Ω v) p ν ≠ ⊤ := (hv.1.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
    have t1 : Tendsto (fun m => (eLpNorm v p ν + eLpNorm (fun x => φ m x - v x) p ν) ^ a) atTop
        (𝓝 (eLpNorm v p ν ^ a)) := by
      have := ((ENNReal.continuous_rpow_const (y := a)).tendsto _).comp
        (tendsto_const_nhds.add h0 : Tendsto _ atTop (𝓝 (eLpNorm v p ν + 0)))
      simpa [Function.comp_def] using this
    have t2 : Tendsto (fun m => (eLpNorm (weakFDeriv μ Ω v) p ν +
        eLpNorm (fun x => fderiv ℝ (φ m) x - weakFDeriv μ Ω v x) p ν) ^ b) atTop
        (𝓝 (eLpNorm (weakFDeriv μ Ω v) p ν ^ b)) := by
      have := ((ENNReal.continuous_rpow_const (y := b)).tendsto _).comp
        (tendsto_const_nhds.add h1 : Tendsto _ atTop (𝓝 (eLpNorm (weakFDeriv μ Ω v) p ν + 0)))
      simpa [Function.comp_def] using this
    exact ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul t1 (Or.inr hC))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb hv2)) t2
      (Or.inr (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg ha hv1)))
  -- an a.e. convergent subsequence and Fatou
  have hmeas : TendstoInMeasure ν (fun m => (φ m : E → F)) atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (by simpa [Pi.sub_def] using h0)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  calc eLpNorm v q ν ≤ liminf (fun i => eLpNorm (φ (ns i)) q ν) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => hφm (ns i)) v hvm hae
    _ ≤ liminf (fun i => U (ns i)) atTop := liminf_le_liminf (Eventually.of_forall fun i => hU _)
    _ = _ := (hUlim.comp hns.tendsto_atTop).liminf_eq

/-! ### Test functions in low dimension -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- `‖φ²‖_{Lᵖ} = ‖φ‖_{L^{2p}}²`. -/
theorem eLpNorm_mul_self (φ : E → ℝ) (p : ℝ≥0∞) :
    eLpNormWithoutMeasurability (fun x => φ x * φ x) p μ =
      eLpNormWithoutMeasurability φ (p * 2) μ ^ (2 : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [ENNReal.top_mul two_ne_zero, eLpNormWithoutMeasurability_top,
      eLpNormWithoutMeasurability_top]
    simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_mul]
    simp_rw [← sq (‖φ _‖ₑ), ← ENNReal.rpow_two]
    let iso := (ENNReal.strictMono_rpow_of_pos two_pos).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective (by norm_num : (2 : ℝ) ≠ 0)).2
    exact (iso.essSup_apply (fun x => ‖φ x‖ₑ) μ).symm
  have h2p : p * 2 ≠ 0 := mul_ne_zero hp0 two_ne_zero
  have h2t : p * 2 ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top hpt ENNReal.ofNat_ne_top
  have he : (fun x => φ x * φ x) = fun x => ‖φ x‖ ^ (2 : ℝ) := by
    funext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  rw [he, eLpNormWithoutMeasurability, if_neg hp0, if_neg hpt,
    eLpNormWithoutMeasurability, if_neg h2p, if_neg h2t, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact eLpNorm'_norm_rpow φ p.toReal 2 two_pos

omit [μ.IsAddHaarMeasure] in
/-- `‖D(φ²)‖_{L¹} ≤ 2 ‖φ‖_{L²} ‖Dφ‖_{L²}` for `φ ∈ C¹(E)`. -/
theorem eLpNorm_fderiv_mul_self_le {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    eLpNorm (fderiv ℝ fun x => φ x * φ x) 1 μ ≤
      2 * eLpNorm φ 2 μ * eLpNorm (fderiv ℝ φ) 2 μ := by
  have hd : ∀ x, fderiv ℝ (fun x => φ x * φ x) x = (2 * φ x) • fderiv ℝ φ x := fun x => by
    have h1 := (hφ.differentiable one_ne_zero x).hasFDerivAt
    rw [show (fun x => φ x * φ x) = φ * φ from rfl, (h1.mul h1).fderiv, ← add_smul, two_mul]
  have e : (fderiv ℝ fun x => φ x * φ x) = (fun x => 2 * φ x) • fderiv ℝ φ := funext hd
  rw [e]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2)
    (continuous_const.mul hφ.continuous).aestronglyMeasurable
    (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable).trans (le_of_eq ?_)
  have e2 : ((fun _ => (2 : ℝ)) * φ) = (2 : ℝ) • φ := rfl
  rw [e2, eLpNorm_const_smul, Real.enorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]

/-- **Ladyzhenskaya's inequality**, `n = 2`: `‖φ‖₄ ≤ C ‖φ‖₂^{1/2} ‖Dφ‖₂^{1/2}` on `C¹_c(E)`. -/
theorem exists_eLpNorm_four_le_of_finrank_eq_two (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) :
    ∃ C : ℝ≥0, ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ 4 μ ≤ C * eLpNorm φ 2 μ ^ (1 / 2 : ℝ) * eLpNorm (fderiv ℝ φ) 2 μ ^ (1 / 2 : ℝ) := by
  set K := eLpNormLESNormFDerivOneConst μ 2
  refine ⟨(2 * K) ^ (1 / 2 : ℝ), fun φ hφ hc => ?_⟩
  have hconj : NNReal.HolderConjugate (finrank ℝ E) 2 := by
    rw [hE]; exact NNReal.HolderConjugate.two_two
  have hψ : ContDiff ℝ 1 fun x => φ x * φ x := hφ.mul hφ
  have hψc : HasCompactSupport fun x => φ x * φ x := hc.mul_right
  have h : eLpNorm (fun x => φ x * φ x) 2 μ ≤ K * eLpNorm (fderiv ℝ fun x => φ x * φ x) 1 μ :=
    eLpNorm_le_eLpNorm_fderiv_one μ hψ hψc hconj
  rw [← eLpNormWithoutMeasurability_eq hψ.continuous.aestronglyMeasurable, eLpNorm_mul_self,
    eLpNormWithoutMeasurability_eq hφ.continuous.aestronglyMeasurable] at h
  have h2 := h.trans (mul_le_mul_right (eLpNorm_fderiv_mul_self_le (μ := μ) hφ) _)
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at h3
  refine h3.trans (le_of_eq ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num), ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ (show (0 : ℝ) ≤ 1 / 2 by norm_num), ENNReal.coe_ofNat]
  ring

/-- The Gagliardo–Nirenberg inequality in dimension one on test functions:
`‖φ‖₆ ≤ C ‖φ‖₂^{2/3} ‖Dφ‖₂^{1/3}` on `C¹_c(E)`, `dim E = 1`. -/
theorem exists_eLpNorm_six_le_of_finrank_eq_one (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ 6 μ ≤ C * eLpNorm φ 2 μ ^ (2 / 3 : ℝ) * eLpNorm (fderiv ℝ φ) 2 μ ^ (1 / 3 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_top_le_eLpNorm_fderiv_of_finrank_eq_one (F := ℝ) μ hE
  refine ⟨(2 * C₁) ^ (1 / 3 : ℝ), fun φ hφ hc => ?_⟩
  have hψ : ContDiff ℝ 1 fun x => φ x * φ x := hφ.mul hφ
  have hψc : HasCompactSupport fun x => φ x * φ x := hc.mul_right
  -- `‖φ‖_∞² ≤ 2 C₁ ‖φ‖₂ ‖Dφ‖₂`
  have h := (hC₁ _ hψ hψc).trans (mul_le_mul_right (eLpNorm_fderiv_mul_self_le (μ := μ) hφ) _)
  rw [← eLpNormWithoutMeasurability_eq hψ.continuous.aestronglyMeasurable, eLpNorm_mul_self,
    eLpNormWithoutMeasurability_eq hφ.continuous.aestronglyMeasurable, ENNReal.top_mul two_ne_zero] at h
  -- interpolation between `L²` and `L^∞`
  have hI := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := μ) (r := 6)
    hφ.continuous.aestronglyMeasurable (p := 2) (q := ⊤) two_ne_zero ENNReal.top_ne_zero
    (a := 1 / 3) (by norm_num) (by norm_num) (by
      rw [ENNReal.inv_top, mul_zero, add_zero, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num)
  have h3 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 3) = 1 - 1 / 3 by norm_num] at h3
  refine hI.trans ((mul_le_mul_right h3 _).trans (le_of_eq ?_))
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 3 by norm_num), ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ (show (0 : ℝ) ≤ 1 / 3 by norm_num), ENNReal.coe_ofNat]
  have e : eLpNorm φ 2 μ ^ (2 / 3 : ℝ) = eLpNorm φ 2 μ ^ (1 / 3 : ℝ) *
      eLpNorm φ 2 μ ^ (1 / 3 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  rw [e]
  ring

/-! ### The Gagliardo–Nirenberg inequality -/

/-- **The Gagliardo–Nirenberg inequality on `W₀^{1,2}(Ω)`** (Ladyzhenskaya–Solonnikov–Ural'tseva,
Ch. II, (3.4)): for `n = dim E ≥ 1` there is `C = C(E, μ)` such that
`‖v‖_{L^{2(n+2)/n}(Ω)} ≤ C ‖v‖_{L²(Ω)}^{2/(n+2)} ‖Dv‖_{L²(Ω)}^{n/(n+2)}` for every open `Ω` and
every `v ∈ W₀^{1,2}(Ω)`. -/
theorem exists_eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_weakFDeriv_rpow (μ : Measure E)
    [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (Ω : Opens E) (v : E → ℝ), MemWkpZero μ Ω 2 1 v →
      eLpNorm v (ENNReal.ofReal (2 * ((finrank ℝ E : ℝ) + 2) / finrank ℝ E)) (μ.restrict Ω) ≤
        C * eLpNorm v 2 (μ.restrict Ω) ^ (2 / ((finrank ℝ E : ℝ) + 2)) *
          eLpNorm (weakFDeriv μ Ω v) 2 (μ.restrict Ω) ^
            ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 2)) := by
  set n := finrank ℝ E with hn_def
  -- test-function bounds transfer to `W₀^{1,2}`
  have htr : ∀ {q : ℝ≥0∞} {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ C : ℝ≥0,
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        eLpNorm φ q μ ≤ C * eLpNorm φ 2 μ ^ a * eLpNorm (fderiv ℝ φ) 2 μ ^ b) →
      ∀ (Ω : Opens E) (v : E → ℝ), MemWkpZero μ Ω 2 1 v →
        eLpNorm v q (μ.restrict Ω) ≤ C * eLpNorm v 2 (μ.restrict Ω) ^ a *
          eLpNorm (weakFDeriv μ Ω v) 2 (μ.restrict Ω) ^ b := by
    intro q a b ha hb C hC Ω v hv
    refine hv.eLpNorm_le_mul_rpow_of_forall_testFunction one_le_two ha hb C
      ENNReal.coe_ne_top fun φ => ?_
    rw [eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset),
      eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset),
      ← eLpNormWithoutMeasurability_eq
        ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable (μ := μ.restrict Ω)),
      eLpNorm_fderiv_restrict_eq_of_tsupport_subset φ.tsupport_subset,
      eLpNormWithoutMeasurability_eq ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
        (μ := μ))]
    exact hC φ (φ.contDiff.of_le (by exact_mod_cast le_top)) φ.hasCompactSupport
  rcases (Nat.one_le_iff_ne_zero.2 hn.ne').eq_or_lt with hn1 | hn2
  · -- `n = 1`
    obtain ⟨C, hC⟩ := exists_eLpNorm_six_le_of_finrank_eq_one μ hn1.symm
    refine ⟨C, fun Ω v hv => ?_⟩
    have e : ((n : ℝ)) = 1 := by rw [← hn1]; simp
    rw [e]
    convert htr (q := 6) (by norm_num) (by norm_num) C hC Ω v hv using 3 <;> norm_num
  rcases (Nat.succ_le_iff.2 hn2).eq_or_lt with hn2' | hn3
  · -- `n = 2`
    obtain ⟨C, hC⟩ := exists_eLpNorm_four_le_of_finrank_eq_two μ hn2'.symm
    refine ⟨C, fun Ω v hv => ?_⟩
    have e : ((n : ℝ)) = 2 := by rw [← hn2']; simp
    rw [e]
    convert htr (q := 4) (by norm_num) (by norm_num) C hC Ω v hv using 3 <;> norm_num
  · -- `n ≥ 3`: Hölder between `L²` and `L^{2*}`
    have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have h2n : (2 : ℝ≥0) < n := by exact_mod_cast hn3
    set K := SNormLESNormFDerivOfEqConst ℝ μ 2
    refine ⟨K ^ ((n : ℝ) / (n + 2)), fun Ω v hv => ?_⟩
    set ν := μ.restrict (Ω : Set E)
    have hS := hv.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate one_le_two h2n
    rw [← eLpNormWithoutMeasurability_eq
      (hv.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable, ← eLpNorm_weakFDeriv,
      eLpNormWithoutMeasurability_eq (hv.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable] at hS
    set q := sobolevConjugate n 2
    have hq : ((q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (n * 2 / (n - 2)) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_sobolevConjugate h2n]; norm_num
    have hq0 : ((q : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (sobolevConjugate_pos (by norm_num) h2n).ne'
    have hnR : (0 : ℝ) < n := by linarith
    have ha1 : 1 - 2 / ((n : ℝ) + 2) = n / (n + 2) := by field_simp; ring
    have hr : (ENNReal.ofReal (2 * ((n : ℝ) + 2) / n))⁻¹ = ENNReal.ofReal (2 / ((n : ℝ) + 2)) *
        (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 - 2 / ((n : ℝ) + 2)) * ((q : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      have hn2 : (0 : ℝ) < n - 2 := by linarith
      rw [hq, h2, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by rw [ha1]; positivity),
        ← ENNReal.ofReal_add (by positivity) (by rw [ha1]; positivity), ha1]
      congr 1
      field_simp
      ring
    have hI := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := ν) hv.memLp.aestronglyMeasurable
      (p := 2) (q := q) two_ne_zero hq0 (a := 2 / ((n : ℝ) + 2)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)) hr
    rw [ha1] at hI
    calc eLpNorm v (ENNReal.ofReal (2 * ((n : ℝ) + 2) / n)) ν
        ≤ eLpNorm v 2 ν ^ (2 / ((n : ℝ) + 2)) * eLpNorm v q ν ^ ((n : ℝ) / (n + 2)) := hI
      _ ≤ eLpNorm v 2 ν ^ (2 / ((n : ℝ) + 2)) *
          (K * eLpNorm (weakFDeriv μ Ω v) 2 ν) ^ ((n : ℝ) / (n + 2)) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hS (by positivity)) _
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.coe_rpow_of_nonneg _ (by positivity)]
        ring

end PDEResLib
