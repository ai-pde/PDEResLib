import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.MeyersSerrin
import PDEResLib.Toolkit.PDE.WeakLimits.Minors.Identity
import PDEResLib.Toolkit.PDE.WeakLimits.Minors.ProductConvergence

/-!
# Weak continuity of the minors of a gradient

Let `uₖ → u` in `Lᵖ_loc(Ω; ℝᵐ)` with `(Duₖ)` bounded in `Lᵖ_loc(Ω)`, `m ≤ p < ∞`. Then every minor
of order `m` of the gradient converges in the sense of distributions: `∫ φ det (Duₖⁱ(aⱼ)) → ∫ φ det
(Duⁱ(aⱼ))`, although `Duₖ` converges only weakly and the determinant is not linear (Reshetnyak,
Ball).

## Main results

* `PDEResLib.integral_mul_minor_eq_neg_of_hasWeakFDeriv`: the integration by parts for minors, for
  functions of `W^{1,m}(Ω)`.
* `PDEResLib.tendsto_integral_mul_minor`: weak continuity of minors on a set of finite measure.
* `PDEResLib.tendsto_integral_mul_minor_local`: **weak continuity of minors**, with local
  hypotheses, for minors of every order `m ≤ p` and on every open set.

## Implementation notes

By induction on the order: `∫ φ det (Du⁰, …, Duⁿ) = -Σⱼ (-1)ʲ ∫ ∂_{aⱼ}φ u⁰ Mⱼ`, where the minors
`Mⱼ` of order `n` converge weakly by induction, are bounded in `L^{(n+1)/n}`, and `uₖ⁰` converges
strongly in `L^{n+1}`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal NNReal Distributions ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-! ### Products of a strongly and a weakly convergent sequence -/

/-- `|∫ ψ f M| ≤ C ‖f‖_s ‖M‖_r` for `|ψ| ≤ C` and conjugate `s`, `r`. -/
private theorem enorm_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s r : ℝ≥0∞} [ENNReal.HolderTriple s r 1] {ψ f M : α → ℝ} {C : ℝ≥0} (hψ : ∀ x, ‖ψ x‖ ≤ C)
    (hf : AEStronglyMeasurable f ν) (hM : AEStronglyMeasurable M ν) :
    ‖∫ x, ψ x * (f x * M x) ∂ν‖ₑ ≤ C * (eLpNorm f s ν * eLpNorm M r ν) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := s) (q := r) (r := 1) hf hM
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hM)] at h1
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [eNorm_mul]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hψ x)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Strong times weak convergence**: if `gₖ → g` in `Lˢ`, `(Mₖ)` is bounded in `Lʳ`, `s` and `r`
conjugate, `∫ ψ Mₖ → ∫ ψ M` for all test functions, and `g` is a limit in `Lˢ` of smooth functions,
then `∫ ψ gₖ Mₖ → ∫ ψ g M`. -/
private theorem tendsto_integral_strong_mul_weak {s r : ℝ≥0∞} [hsr : ENNReal.HolderTriple s r 1]
    {g : ℕ → E → ℝ} {g₀ : E → ℝ} {M : ℕ → E → ℝ} {M₀ : E → ℝ}
    (hg : ∀ k, MemLp (g k) s (μ.restrict Ω)) (hg₀ : MemLp g₀ s (μ.restrict Ω))
    (hgc : Tendsto (fun k ↦ eLpNorm (fun x ↦ g k x - g₀ x) s (μ.restrict Ω)) atTop (𝓝 0))
    {h : ℕ → E → ℝ} (hh : ∀ n, ContDiffOn ℝ ∞ (h n) Ω) (hhm : ∀ n, MemLp (h n) s (μ.restrict Ω))
    (hhc : Tendsto (fun n ↦ eLpNorm (fun x ↦ h n x - g₀ x) s (μ.restrict Ω)) atTop (𝓝 0))
    {B : ℝ≥0} (hM : ∀ k, MemLp (M k) r (μ.restrict Ω))
    (hMB : ∀ k, eLpNorm (M k) r (μ.restrict Ω) ≤ B) (hM₀ : MemLp M₀ r (μ.restrict Ω))
    (hMc : ∀ ψ : 𝓓(Ω, ℝ), Tendsto (fun k ↦ ∫ x in Ω, ψ x * M k x ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x * M₀ x ∂μ))) (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x in Ω, ψ x * (g k x * M k x) ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x * (g₀ x * M₀ x) ∂μ)) := by
  obtain ⟨C', hC'⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ x, ‖ψ x‖ ≤ C :=
    ⟨C'.toNNReal, fun x ↦ (hC' x).trans (Real.le_coe_toNNReal C')⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ≥0, eLpNorm M₀ r (μ.restrict Ω) ≤ B₀ :=
    ⟨_, (ENNReal.coe_toNNReal hM₀.eLpNorm_lt_top.ne).ge⟩
  have hint {f M : E → ℝ} (hf : MemLp f s (μ.restrict Ω)) (hM : MemLp M r (μ.restrict Ω)) :
      Integrable (fun x ↦ ψ x * (f x * M x)) (μ.restrict Ω) :=
    (memLp_one_iff_integrable.1 (hf.smul hM)).bdd_mul ψ.continuous.aestronglyMeasurable
      (ae_of_all _ hC)
  -- replacing `f` by `f'` changes the integral by at most `C ‖f - f'‖ ‖M‖`
  have hdiff {f f' M : E → ℝ} (hf : MemLp f s (μ.restrict Ω)) (hf' : MemLp f' s (μ.restrict Ω))
      (hM : MemLp M r (μ.restrict Ω)) {D : ℝ≥0} (hD : eLpNorm M r (μ.restrict Ω) ≤ D) :
      edist (∫ x in Ω, ψ x * (f x * M x) ∂μ) (∫ x in Ω, ψ x * (f' x * M x) ∂μ) ≤
        C * D * eLpNorm (fun x ↦ f x - f' x) s (μ.restrict Ω) := by
    rw [eDist_eq_eNorm_sub, ← integral_sub (hint hf hM) (hint hf' hM)]
    have e : (fun x ↦ ψ x * (f x * M x) - ψ x * (f' x * M x)) =
        fun x ↦ ψ x * ((f x - f' x) * M x) := by
      funext x
      ring
    rw [e]
    refine (enorm_integral_mul_le (s := s) (r := r) hC (hf.sub hf').aestronglyMeasurable
      hM.aestronglyMeasurable).trans ?_
    rw [mul_assoc, mul_comm (D : ℝ≥0∞)]
    exact mul_le_mul_right (mul_le_mul_right hD _) _
  have hz (D : ℝ≥0) {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
      ∀ᶠ n in atTop, C * D * b n ≤ ε := by
    have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * D) hb
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
    rw [mul_zero] at h1
    exact ENNReal.tendsto_nhds_zero.1 h1 ε hε
  rw [tendsto_iff_edist_tendsto_0, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨n, hn1, hn2⟩ := ((hz B hhc hε4).and (hz B₀ hhc hε4)).exists
  have h3 : Tendsto (fun k ↦ ∫ x in Ω, ψ x * (h n x * M k x) ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x * (h n x * M₀ x) ∂μ)) := by
    simpa only [testFunctionMul_apply, mul_assoc] using hMc (testFunctionMul ψ (hh n))
  rw [tendsto_iff_edist_tendsto_0, ENNReal.tendsto_nhds_zero] at h3
  filter_upwards [hz B hgc hε4, h3 _ hε4] with k hk1 hk2
  have e : ε = ε / 4 + ε / 4 + (ε / 4 + ε / 4) := by
    rw [show ε / 4 + ε / 4 + (ε / 4 + ε / 4) = ε / 4 * 4 by ring]
    exact (ENNReal.div_mul_cancel (by simp) (by simp)).symm
  rw [e]
  refine (edist_triangle _ (∫ x in Ω, ψ x * (h n x * M k x) ∂μ) _).trans (add_le_add
    ((edist_triangle _ (∫ x in Ω, ψ x * (g₀ x * M k x) ∂μ) _).trans (add_le_add ?_ ?_))
    ((edist_triangle _ (∫ x in Ω, ψ x * (h n x * M₀ x) ∂μ) _).trans (add_le_add hk2 ?_)))
  · exact (hdiff (hg k) hg₀ (hM k) (hMB k)).trans hk1
  · rw [edist_comm]
    exact (hdiff (hhm n) hg₀ (hM k) (hMB k)).trans hn1
  · exact (hdiff (hhm n) hg₀ hM₀ hB₀).trans hn2

/-! ### The integration by parts for minors of weak gradients -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Composition with a linear isometry does not change the `Lᵖ` norm. -/
private theorem eLpNorm_eq_of_ae_eq_isometry {ν : Measure E} {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] (A : G ≃ₗᵢ[ℝ] H) {w : E → G}
    {z : E → H} (hw : AEStronglyMeasurable w ν) (hz : ∀ᵐ x ∂ν, z x = A (w x)) {p : ℝ≥0∞} :
    eLpNorm z p ν = eLpNorm w p ν := by
  have h1 : AEStronglyMeasurable (fun x ↦ A (w x)) ν := A.continuous.comp_aestronglyMeasurable hw
  rw [eLpNorm_congr_ae hz]
  exact eLpNorm_congr_norm_ae h1 hw (ae_of_all _ fun x ↦ A.norm_map _)

/-- Smooth approximation of a function with weak gradient in `Lᵖ(Ω)`. -/
private theorem exists_smooth_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {u : E → ℝ}
    {Du : E → E →L[ℝ] ℝ} (hu : MemLp u p (μ.restrict Ω)) (hDu : MemLp Du p (μ.restrict Ω))
    (h : HasWeakFDeriv μ Ω u Du) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiffOn ℝ ∞ (g n) Ω) ∧ (∀ n, MemLp (g n) p (μ.restrict Ω)) ∧
      (∀ n, MemLp (fderiv ℝ (g n)) p (μ.restrict Ω)) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - u x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (g n) x - Du x) p (μ.restrict Ω)) atTop
        (𝓝 0) := by
  have hm : MemWkp μ Ω p 1 u := memWkp_one_iff.2 ⟨hu, Du, h, hDu⟩
  obtain ⟨g, hg, hc⟩ := hm.exists_contDiffOn_tendsto hp1 hpt
  have e (n) : weakFDeriv μ Ω (g n) =ᵐ[μ.restrict Ω] fderiv ℝ (g n) :=
    weakFDeriv_ae_eq_fderiv ((hg n).1.of_le (by simp))
  refine ⟨g, fun n ↦ (hg n).1, fun n ↦ (hg n).2.memLp,
    fun n ↦ ((hg n).2.memLp_weakFDeriv le_rfl).ae_eq (e n), ?_, ?_⟩
  · refine (hc 0 (Nat.zero_le _)).congr fun n ↦ eLpNorm_eq_of_ae_eq_isometry
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm
      ((hg n).2.memLp.aestronglyMeasurable.sub hu.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub]
    rfl
  · refine (hc 1 le_rfl).congr fun n ↦ eLpNorm_eq_of_ae_eq_isometry
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm
      ((((hg n).2.memLp_weakFDeriv le_rfl).ae_eq (e n)).aestronglyMeasurable.sub
        hDu.aestronglyMeasurable) ?_
    filter_upwards [h.weakFDeriv_ae_eq] with x hx
    have h1 : iteratedFDeriv ℝ 1 (g n) x =
        (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ (g n) x) := by
      ext v
      rw [iteratedFDeriv_one_apply]
      rfl
    rw [weakIteratedFDeriv_one_eq, h1, ← map_sub, hx]
    rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `‖x ↦ L x a‖_p ≤ |a| ‖L‖_p`. -/
private theorem eLpNorm_apply_le {ν : Measure E} {L : E → E →L[ℝ] ℝ}
    (hL : AEStronglyMeasurable L ν) (p : ℝ≥0∞) (a : E) :
    eLpNorm (fun x ↦ L x a) p ν ≤ ENNReal.ofReal ‖a‖ * eLpNorm L p ν := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hL.apply_continuousLinearMap a)
    (ae_of_all _ fun x ↦ ?_) p
  rw [mul_comm]
  exact (L x).le_opNorm a

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Convergence of `Lₖ → L` in `Lᵖ` gives the convergence of `Lₖ(a) → L(a)`. -/
private theorem tendsto_eLpNorm_apply {ν : Measure E} {p : ℝ≥0∞} {L : ℕ → E → E →L[ℝ] ℝ}
    {L₀ : E → E →L[ℝ] ℝ} (hL : ∀ k, MemLp (L k) p ν) (hL₀ : MemLp L₀ p ν)
    (h : Tendsto (fun k ↦ eLpNorm (fun x ↦ L k x - L₀ x) p ν) atTop (𝓝 0)) (a : E) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ L k x a - L₀ x a) p ν) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖a‖) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun k ↦ eLpNorm_apply_le ((hL k).sub hL₀).aestronglyMeasurable p a

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `x ↦ L x a` is in `Lᵖ` if `L` is. -/
private theorem memLp_apply {ν : Measure E} {p : ℝ≥0∞} {L : E → E →L[ℝ] ℝ} (hL : MemLp L p ν)
    (a : E) : MemLp (fun x ↦ L x a) p ν :=
  hL.of_le_mul (c := ‖a‖) (hL.aestronglyMeasurable.apply_continuousLinearMap a)
    (ae_of_all _ fun x ↦ (L x).le_opNorm_of_le le_rfl |>.trans_eq (mul_comm _ _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a test function in a direction is bounded and continuous. -/
private theorem exists_bound_fderiv (φ : 𝓓(Ω, ℝ)) (a : E) :
    Continuous (fun x ↦ fderiv ℝ φ x a) ∧ ∃ C : ℝ, ∀ x, ‖fderiv ℝ φ x a‖ ≤ C := by
  have hc : Continuous (fun x ↦ fderiv ℝ φ x a) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨hc, (φ.hasCompactSupport.fderiv_apply ℝ a).exists_bound_of_continuous hc⟩

/-- **Integration by parts for minors** of weak gradients: for `v₀, …, vₙ ∈ W^{1,n+1}(Ω)` and a test
function `φ`, `∫_Ω φ det (Dv₀, …, Dvₙ) = -∫_Ω det (v₀ Dφ, Dv₁, …, Dvₙ)`, where the minors are taken
on the vectors `a₀, …, aₙ`. -/
theorem integral_mul_minor_eq_neg_of_hasWeakFDeriv {n : ℕ} {v : Fin (n + 1) → E → ℝ}
    {Dv : Fin (n + 1) → E → E →L[ℝ] ℝ} (hv : ∀ i, MemLp (v i) (n + 1 : ℕ) (μ.restrict Ω))
    (hDv : ∀ i, MemLp (Dv i) (n + 1 : ℕ) (μ.restrict Ω)) (h : ∀ i, HasWeakFDeriv μ Ω (v i) (Dv i))
    (φ : 𝓓(Ω, ℝ)) (a : Fin (n + 1) → E) :
    ∫ x in Ω, φ x * minor (fun i ↦ Dv i x) a ∂μ =
      -∫ x in Ω, minor (Fin.cons (v 0 x • fderiv ℝ φ x) fun i ↦ Dv i.succ x) a ∂μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  choose g hg hgm hDgm hgc hDgc using fun i ↦
    exists_smooth_approx hp1 (ENNReal.natCast_ne_top _) (hv i) (hDv i) (h i)
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  -- the left-hand side
  have h1 : Tendsto (fun k ↦ ∫ x in Ω, φ x * minor (fun i ↦ fderiv ℝ (g i k) x) a ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * minor (fun i ↦ Dv i x) a ∂μ)) :=
    tendsto_integral_mul_det (s := n + 1) n.succ_ne_zero (A := fun i j x ↦ Dv i x (a j))
      (B := fun k i j x ↦ fderiv ℝ (g i k) x (a j)) (fun i j ↦ memLp_apply (hDv i) _)
      (fun k i j ↦ memLp_apply (hDgm i k) _)
      (fun i j ↦ tendsto_eLpNorm_apply (hDgm i) (hDv i) (hDgc i) _)
      φ.continuous.aestronglyMeasurable hC
  -- the right-hand side
  have hrow {w : E → ℝ} (hw : MemLp w (n + 1 : ℕ) (μ.restrict Ω)) (j) :
      MemLp (fun x ↦ (w x • fderiv ℝ φ x) (a j)) (n + 1 : ℕ) (μ.restrict Ω) := by
    obtain ⟨hc, K, hK⟩ := exists_bound_fderiv φ (a j)
    refine hw.of_le_mul (c := K) (hw.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [smul_apply, smul_eq_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  have h2 : Tendsto (fun k ↦ ∫ x in Ω, (1 : ℝ) * minor (Fin.cons (g 0 k x • fderiv ℝ φ x)
      fun i ↦ fderiv ℝ (g i.succ k) x) a ∂μ) atTop
      (𝓝 (∫ x in Ω, (1 : ℝ) * minor (Fin.cons (v 0 x • fderiv ℝ φ x)
        fun i ↦ Dv i.succ x) a ∂μ)) := by
    refine tendsto_integral_mul_det (s := n + 1) n.succ_ne_zero
      (A := fun i j x ↦ (Fin.cons (v 0 x • fderiv ℝ φ x) (fun i ↦ Dv i.succ x) :
        Fin (n + 1) → E →L[ℝ] ℝ) i (a j))
      (B := fun k i j x ↦ (Fin.cons (g 0 k x • fderiv ℝ φ x) (fun i ↦ fderiv ℝ (g i.succ k) x) :
        Fin (n + 1) → E →L[ℝ] ℝ) i (a j)) (fun i j ↦ ?_) (fun k i j ↦ ?_) (fun i j ↦ ?_)
      (φ := fun _ ↦ 1) aestronglyMeasurable_const (C := 1) (fun x ↦ by simp)
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa only [Fin.cons_zero] using hrow (hv 0) j
      · simpa only [Fin.cons_succ] using memLp_apply (hDv i.succ) (a j)
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa only [Fin.cons_zero] using hrow (hgm 0 k) j
      · simpa only [Fin.cons_succ] using memLp_apply (hDgm i.succ k) (a j)
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp only [Fin.cons_zero]
        obtain ⟨hc, K, hK⟩ := exists_bound_fderiv φ (a j)
        have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (hgc 0)
          (Or.inr ENNReal.ofReal_ne_top)
        rw [mul_zero] at h3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
          fun k ↦ eLpNorm_le_mul_eLpNorm_of_ae_le_mul
            ((hrow (hgm 0 k) j).sub (hrow (hv 0) j)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_) _
        have h4 : (g 0 k x • fderiv ℝ φ x) (a j) - (v 0 x • fderiv ℝ φ x) (a j) =
            fderiv ℝ φ x (a j) * (g 0 k x - v 0 x) := by
          rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rw [Pi.sub_apply, h4, norm_mul]
        exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
      · simpa only [Fin.cons_succ] using
          tendsto_eLpNorm_apply (hDgm i.succ) (hDv i.succ) (hDgc i.succ) (a j)
  simp only [one_mul] at h2
  refine tendsto_nhds_unique h1 (h2.neg.congr fun k ↦ ?_)
  exact (integral_mul_minor_eq_neg (fun i ↦ (hg i k).of_le (by norm_cast)) φ a).symm

/-! ### Weak continuity -/

/-- `∂_a φ` as a test function. -/
private def dirTest (φ : 𝓓(Ω, ℝ)) (a : E) : 𝓓(Ω, ℝ) :=
  ⟨fun x ↦ fderiv ℝ φ x a, (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const,
    φ.hasCompactSupport.fderiv_apply ℝ a,
    (tsupport_fderiv_apply_subset ℝ a).trans φ.tsupport_subset⟩

/-- The Hölder triple `(n+1, (n+1)/n, 1)`. -/
private theorem holderTriple_succ (n : ℕ) :
    ENNReal.HolderTriple ((n + 1 : ℕ) : ℝ≥0∞) (((n + 1 : ℕ) : ℝ≥0∞) / n) 1 := by
  have h := holderTriple_div n.succ_ne_zero n
  rwa [ENNReal.div_self (by simp) (ENNReal.natCast_ne_top _)] at h

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The expansion of `∫ det (v₀ Dφ, Dv₁, …, Dvₙ)` along its first row. -/
private theorem integral_minor_cons_eq_sum {n : ℕ} {w : E → ℝ} {L : Fin n → E → E →L[ℝ] ℝ}
    (hw : MemLp w (n + 1 : ℕ) (μ.restrict Ω)) (hL : ∀ i, MemLp (L i) (n + 1 : ℕ) (μ.restrict Ω))
    (φ : 𝓓(Ω, ℝ)) (a : Fin (n + 1) → E) :
    ∫ x in Ω, minor (Fin.cons (w x • fderiv ℝ φ x) fun i ↦ L i x) a ∂μ =
      ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * ∫ x in Ω, dirTest φ (a j) x *
        (w x * minor (fun i ↦ L i x) fun l ↦ a (j.succAbove l)) ∂μ := by
  have hT := holderTriple_succ n
  have hi (j : Fin (n + 1)) : Integrable (fun x ↦ dirTest φ (a j) x *
      (w x * minor (fun i ↦ L i x) fun l ↦ a (j.succAbove l))) (μ.restrict Ω) := by
    have hM := (memLp_det_and_eLpNorm_le n.succ_ne_zero n.le_succ
      (A := fun i l x ↦ L i x (a (j.succAbove l))) (fun i l ↦ memLp_apply (hL i) _)
      (K := ⊤) fun _ _ ↦ le_top).1
    obtain ⟨C, hC⟩ := (dirTest φ (a j)).hasCompactSupport.exists_bound_of_continuous
      (dirTest φ (a j)).continuous
    exact (memLp_one_iff_integrable.1 (hw.smul hM)).bdd_mul
      (dirTest φ (a j)).continuous.aestronglyMeasurable (ae_of_all _ hC)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ ↦ (hi j).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [minor_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.cons_zero, Fin.cons_succ, smul_apply, smul_eq_mul]
  change _ = (-1) ^ (j : ℕ) * (fderiv ℝ φ x (a j) * _)
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The embedding `Lᵖ ⊆ Lˢ` for `s ≤ p` on a set of finite measure. -/
private theorem exists_eLpNorm_le_mul {ν : Measure E} [IsFiniteMeasure ν] {s p : ℝ≥0∞}
    (hs : s ≠ 0) (hsp : s ≤ p) (G : Type*) [NormedAddCommGroup G] :
    ∃ D : ℝ≥0, ∀ f : E → G, eLpNorm f s ν ≤ eLpNorm f p ν * D := by
  have h1 : 0 ≤ 1 / s.toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · simp
    · exact sub_nonneg.2 (one_div_le_one_div_of_le
        (ENNReal.toReal_pos hs (ne_top_of_le_ne_top hp hsp)) (ENNReal.toReal_mono hp hsp))
  have h2 := ENNReal.rpow_ne_top_of_nonneg h1 (measure_ne_top ν univ)
  refine ⟨_, fun f ↦ (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hsp
    (pos_iff_ne_zero.2 hs)).trans_eq (by rw [ENNReal.coe_toNNReal h2])⟩

/-- One term of the expansion: `∫ ψ uₖ Mₖ → ∫ ψ u M`, where `uₖ → u` in `L^{n+1}` and the minors
`Mₖ` of order `n` converge in the sense of distributions, with gradients bounded in `L^{n+1}`. -/
private theorem tendsto_integral_mul_mul_minor {n : ℕ} {v : ℕ → E → ℝ} {v₀ : E → ℝ}
    {Dv₀ : E → E →L[ℝ] ℝ} {L : ℕ → Fin n → E → E →L[ℝ] ℝ} {L₀ : Fin n → E → E →L[ℝ] ℝ}
    (hv : ∀ k, MemLp (v k) (n + 1 : ℕ) (μ.restrict Ω)) (hv₀ : MemLp v₀ (n + 1 : ℕ) (μ.restrict Ω))
    (hDv₀ : MemLp Dv₀ (n + 1 : ℕ) (μ.restrict Ω)) (h₀ : HasWeakFDeriv μ Ω v₀ Dv₀)
    (hc : Tendsto (fun k ↦ eLpNorm (fun x ↦ v k x - v₀ x) (n + 1 : ℕ) (μ.restrict Ω)) atTop (𝓝 0))
    (hL : ∀ k i, MemLp (L k i) (n + 1 : ℕ) (μ.restrict Ω))
    (hL₀ : ∀ i, MemLp (L₀ i) (n + 1 : ℕ) (μ.restrict Ω)) {K : ℝ≥0}
    (hK : ∀ k i, eLpNorm (L k i) (n + 1 : ℕ) (μ.restrict Ω) ≤ K) (b : Fin n → E)
    (hw : ∀ ψ : 𝓓(Ω, ℝ), Tendsto (fun k ↦ ∫ x in Ω, ψ x * minor (fun i ↦ L k i x) b ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x * minor (fun i ↦ L₀ i x) b ∂μ))) (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x in Ω, ψ x * (v k x * minor (fun i ↦ L k i x) b) ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x * (v₀ x * minor (fun i ↦ L₀ i x) b) ∂μ)) := by
  have hT := holderTriple_succ n
  have hs1 : (1 : ℝ≥0∞) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  obtain ⟨g, hg, hgm, -, hgc, -⟩ := exists_smooth_approx hs1 (ENNReal.natCast_ne_top _)
    hv₀ hDv₀ h₀
  let A : ℝ≥0 := ∑ l, ‖b l‖₊
  have hb (k) (i l : Fin n) :
      eLpNorm (fun x ↦ L k i x (b l)) (n + 1 : ℕ) (μ.restrict Ω) ≤ (A * K : ℝ≥0) := by
    refine (eLpNorm_apply_le (hL k i).aestronglyMeasurable _ _).trans ?_
    rw [ofReal_norm, eNorm_eq_nnNorm, ENNReal.coe_mul]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) (hK k i)
    exact Finset.single_le_sum (f := fun l ↦ ‖b l‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ _)
  have hM (k) := memLp_det_and_eLpNorm_le n.succ_ne_zero n.le_succ
    (A := fun (i l : Fin n) x ↦ L k i x (b l)) (fun i l ↦ memLp_apply (hL k i) _) (hb k)
  have hM₀ := (memLp_det_and_eLpNorm_le n.succ_ne_zero n.le_succ
    (A := fun (i l : Fin n) x ↦ L₀ i x (b l)) (fun i l ↦ memLp_apply (hL₀ i) _) (K := ⊤)
    fun _ _ ↦ le_top).1
  refine tendsto_integral_strong_mul_weak (s := (n + 1 : ℕ)) (r := ((n + 1 : ℕ) : ℝ≥0∞) / n)
    hv hv₀ hc hg hgm hgc (B := n.factorial * (A * K) ^ n) (fun k ↦ (hM k).1) (fun k ↦ ?_) hM₀ hw ψ
  refine (hM k).2.trans_eq ?_
  push_cast
  rfl

/-- **Weak continuity of the minors of a gradient** on a set of finite measure: let `m ≤ p < ∞`,
`uₖⁱ → uⁱ` in `Lᵖ(Ω)` for `i < m`, with `(Duₖⁱ)` bounded in `Lᵖ(Ω)`. Then
`∫_Ω φ det (Duₖⁱ(aⱼ)) → ∫_Ω φ det (Duⁱ(aⱼ))` for all test functions `φ`. -/
theorem tendsto_integral_mul_minor [IsFiniteMeasure (μ.restrict Ω)] {p : ℝ≥0∞}
    {m : ℕ} (hmp : (m : ℝ≥0∞) ≤ p) {u : ℕ → Fin m → E → ℝ} {Du : ℕ → Fin m → E → E →L[ℝ] ℝ}
    {u₀ : Fin m → E → ℝ} {Du₀ : Fin m → E → E →L[ℝ] ℝ}
    (h : ∀ k i, HasWeakFDeriv μ Ω (u k i) (Du k i)) (h₀ : ∀ i, HasWeakFDeriv μ Ω (u₀ i) (Du₀ i))
    (hu : ∀ k i, MemLp (u k i) p (μ.restrict Ω)) (hu₀ : ∀ i, MemLp (u₀ i) p (μ.restrict Ω))
    (hDu : ∀ k i, MemLp (Du k i) p (μ.restrict Ω)) (hDu₀ : ∀ i, MemLp (Du₀ i) p (μ.restrict Ω))
    {K : ℝ≥0} (hK : ∀ k i, eLpNorm (Du k i) p (μ.restrict Ω) ≤ K)
    (hc : ∀ i, Tendsto (fun k ↦ eLpNorm (fun x ↦ u k i x - u₀ i x) p (μ.restrict Ω)) atTop (𝓝 0))
    (a : Fin m → E) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * minor (fun i ↦ Du k i x) a ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * minor (fun i ↦ Du₀ i x) a ∂μ)) := by
  induction m generalizing φ with
  | zero => simp [minor]
  | succ n ih =>
    have hs0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    obtain ⟨D, hD⟩ := exists_eLpNorm_le_mul (ν := μ.restrict Ω) hs0 hmp ℝ
    obtain ⟨D', hD'⟩ := exists_eLpNorm_le_mul (ν := μ.restrict Ω) hs0 hmp (E →L[ℝ] ℝ)
    have hus (k i) := (hu k i).mono_exponent hmp
    have hus₀ (i) := (hu₀ i).mono_exponent hmp
    have hDus (k i) := (hDu k i).mono_exponent hmp
    have hDus₀ (i) := (hDu₀ i).mono_exponent hmp
    have hc0 : Tendsto (fun k ↦ eLpNorm (fun x ↦ u k 0 x - u₀ 0 x) (n + 1 : ℕ) (μ.restrict Ω))
        atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul_const (b := (D : ℝ≥0∞)) (hc 0) (Or.inr ENNReal.coe_ne_top)
      rw [zero_mul] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
        fun k ↦ hD _
    have hK' (k) (i : Fin n) :
        eLpNorm (Du k i.succ) (n + 1 : ℕ) (μ.restrict Ω) ≤ (K * D' : ℝ≥0) := by
      rw [ENNReal.coe_mul]
      exact (hD' _).trans (mul_le_mul_left (hK k i.succ) _)
    have hterm (j : Fin (n + 1)) := tendsto_integral_mul_mul_minor (fun k ↦ hus k 0) (hus₀ 0)
      (hDus₀ 0) (h₀ 0) hc0 (fun k i ↦ hDus k i.succ) (fun i ↦ hDus₀ i.succ) hK'
      (fun l ↦ a (j.succAbove l))
      (fun ψ ↦ ih ((Nat.cast_le.2 n.le_succ).trans hmp) (fun k i ↦ h k i.succ)
        (fun i ↦ h₀ i.succ) (fun k i ↦ hu k i.succ) (fun i ↦ hu₀ i.succ) (fun k i ↦ hDu k i.succ)
        (fun i ↦ hDu₀ i.succ) (fun k i ↦ hK k i.succ) (fun i ↦ hc i.succ) _ ψ)
      (dirTest φ (a j))
    have h5 := (tendsto_finsetSum Finset.univ fun j _ ↦
      (hterm j).const_mul ((-1 : ℝ) ^ (j : ℕ))).neg
    rw [← integral_minor_cons_eq_sum (hus₀ 0) (fun i ↦ hDus₀ i.succ) φ a,
      ← integral_mul_minor_eq_neg_of_hasWeakFDeriv hus₀ hDus₀ h₀ φ a] at h5
    refine h5.congr fun k ↦ ?_
    rw [← integral_minor_cons_eq_sum (hus k 0) (fun i ↦ hDus k i.succ) φ a,
      ← integral_mul_minor_eq_neg_of_hasWeakFDeriv (hus k) (hDus k) (h k) φ a]

/-- **Weak continuity of the minors of a gradient** (Reshetnyak, Ball): let `Ω` be open, `m ≤ p` and
`uₖⁱ → uⁱ` in `Lᵖ_loc(Ω)` for `i < m`, with `(Duₖⁱ)` bounded in `Lᵖ_loc(Ω)`. Then
`∫_Ω φ det (Duₖⁱ(aⱼ)) → ∫_Ω φ det (Duⁱ(aⱼ))` for all test functions `φ`. -/
theorem tendsto_integral_mul_minor_local {p : ℝ≥0∞} {m : ℕ} (hmp : (m : ℝ≥0∞) ≤ p)
    {u : ℕ → Fin m → E → ℝ} {Du : ℕ → Fin m → E → E →L[ℝ] ℝ} {u₀ : Fin m → E → ℝ}
    {Du₀ : Fin m → E → E →L[ℝ] ℝ} (h : ∀ k i, HasWeakFDeriv μ Ω (u k i) (Du k i))
    (h₀ : ∀ i, HasWeakFDeriv μ Ω (u₀ i) (Du₀ i))
    (hu : ∀ A ⊆ (Ω : Set E), IsCompact A → ∀ k i, MemLp (u k i) p (μ.restrict A))
    (hu₀ : ∀ A ⊆ (Ω : Set E), IsCompact A → ∀ i, MemLp (u₀ i) p (μ.restrict A))
    (hDu₀ : ∀ A ⊆ (Ω : Set E), IsCompact A → ∀ i, MemLp (Du₀ i) p (μ.restrict A))
    (hK : ∀ A ⊆ (Ω : Set E), IsCompact A → ∃ K : ℝ≥0, ∀ k i,
      eLpNorm (Du k i) p (μ.restrict A) ≤ K)
    (hc : ∀ A ⊆ (Ω : Set E), IsCompact A → ∀ i,
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u k i x - u₀ i x) p (μ.restrict A)) atTop (𝓝 0))
    (a : Fin m → E) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * minor (fun i ↦ Du k i x) a ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * minor (fun i ↦ Du₀ i x) a ∂μ)) := by
  obtain ⟨V, hVo, hφV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure
    φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
  let W : Opens E := ⟨V, hVo⟩
  let ψ : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
  have hWΩ : W ≤ Ω := subset_closure.trans hVΩ
  have hle : μ.restrict W ≤ μ.restrict (closure V) := Measure.restrict_mono subset_closure le_rfl
  have : IsFiniteMeasure (μ.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt
          hVc.measure_lt_top⟩
  have e (M : E → ℝ) : ∫ x in Ω, φ x * M x ∂μ = ∫ x in W, ψ x * M x ∂μ :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hWΩ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hφV h), zero_mul])
  obtain ⟨K, hK⟩ := hK _ hVΩ hVc
  simp only [e]
  refine tendsto_integral_mul_minor hmp (fun k i ↦ (h k i).mono hWΩ) (fun i ↦ (h₀ i).mono hWΩ)
    (fun k i ↦ (hu _ hVΩ hVc k i).mono_measure hle) (fun i ↦ (hu₀ _ hVΩ hVc i).mono_measure hle)
    (fun k i ↦ ?_) (fun i ↦ (hDu₀ _ hVΩ hVc i).mono_measure hle) (K := K) (fun k i ↦ ?_)
    (fun i ↦ ?_) a ψ
  · exact memLp_iff_eLpNorm_of_isFiniteMeasure.2
      (((eLpNorm_mono_measure _ hle).trans (hK k i)).trans_lt ENNReal.coe_lt_top)
  · exact (eLpNorm_mono_measure _ hle).trans (hK k i)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc _ hVΩ hVc i)
      (fun _ ↦ zero_le) fun k ↦ eLpNorm_mono_measure _ hle

end PDEResLib
