import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.SolutionMap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quasilinear symmetric hyperbolic systems on `ℝⁿ`: local existence

**Theorem** (`quasi_existence`). For `s > n/2 + 1` there is `c > 0` (depending on the coefficients,
`n`, `m`, `s`) such that for every real `u₀ ∈ Hˢ(ℝⁿ; ℝᵐ)` the system
`∂ₜU + Σₖ Aₖ(U)∂ₖU = 0`, `U(0) = u₀` has a solution on `[0, T]`, `T = c / (1 + ‖u₀‖_{Hˢ})`, with
`‖u(t)‖_{Hˢ} ≤ 2‖u₀‖ + 1`, strongly measurable into `Hˢ` and continuous into `L²`.

The `ℝⁿ` counterpart of `FluidEquations/…/Incompressible/LocalExistence/TorusHs`. Proof (Kato's
two-norm scheme, `Hyperbolic/Kato/Basic.lean`): the solution map of the linearized problem (`lin_existence`)
sends `X_{T,R} = Kato.paths T B_R` (`B_R` = image of the closed `Hˢ`-ball of real fields in `L²`,
closed by `isClosed_inclusion_image_realSubmodule_closedBall`) into itself for small `T`, and is a
contraction in `C([0,T]; L²)` by the **difference estimate** (`L²` energy identity, the `L²` bound
`abs_re_inner_quasiOp_L2_le` on `Σₖ Aₖ(v₁)∂ₖ(u₁ − u₂)`, `exists_norm_opVarL2_le` on
`Σₖⱼ Aʲₖ (v₁ − v₂)ⱼ ∂ₖu₂`, and Grönwall). Unlike the incompressible Euler template, the first term
does not cancel exactly; it contributes a Grönwall factor.

Here the Grönwall step is an absorption: with `R = 2‖u₀‖ + 1`,
`c = 1/(4C_E + 8C₁ + 16C₂ + 2)` (`C_E = quasiEnergyConst`, `C₁ = quasiL2Const`,
`C₂ = opVarL2Const`), `T = c/(1 + ‖u₀‖)` and `T' ≤ τ = 1/(2C_E R + 4C₁R + 1)`:
* `e^{(2C_E R + 1)T'} ≤ e < 4`, so the solution map maps `X_{T',R}` into itself
  (`exists_solutionMap_quasi`, `Quasilinear/SolutionMap.lean`);
* `2C₁R T' ≤ 1/2`, so the term `2C₁R ∫₀ᵗ ‖w‖²` of the difference estimate
  (`ae_norm_sq_sub_le_quasi`, `Quasilinear/Difference.lean`) is absorbed and
  `sup ‖Φg₁ − Φg₂‖_{L²} ≤ 4 C₂ R T' sup ‖g₁ − g₂‖_{L²}` (`dist_le_of_ae_norm_sub_sq_le`);
* `T ≤ Kato.lifespan τ (4C₂R)`, and `Kato.exists_fixedPoint_small_time` gives the fixed point.

The inclusion `l2emb` and the space `X_{T,R}` are in `Quasilinear/Space.lean`.
-/

open MeasureTheory Set PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- `u` solves `∂ₜU + Σₖ Aₖ(U)∂ₖU = 0`, `U(0) = u₀` on `[0,T]`: it is bounded in `Hˢ` and solves the
linearized problem (no forcing) with coefficient field `u` itself, i.e.
`u(t) = u₀ − ∫₀ᵗ Σₖ Aₖ(u)∂ₖu` in `H^{s−1}` for a.e. `t ∈ (0,T]`. -/
def IsQuasiSolution (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) (u₀ : 𝐇ᵣ[n, m] s)
    (T : ℝ) (u : ℝ → 𝐇ᵣ[n, m] s) : Prop :=
  IsLinSolution a hs u 0 u₀ T u ∧ ∃ R : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R

/-- `IsLinSolution` only depends on the a.e. class of the solution on `(0,T]`. -/
theorem isLinSolution_congr (hs : (n : ℝ) / 2 + 1 < s) {v f u u' : ℝ → 𝐇ᵣ[n, m] s}
    {u₀ : 𝐇ᵣ[n, m] s} {T : ℝ} (h : IsLinSolution a hs v f u₀ T u)
    (hu : u =ᵐ[volume.restrict (Ioc 0 T)] u') :
    IsLinSolution a hs v f u₀ T u' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : linRhs a hs v f u =ᵐ[volume.restrict (Ioc 0 T)] linRhs a hs v f u' :=
    hu.mono fun t ht => by simp only [linRhs, ht]
  have hr' := (ae_restrict_iff' measurableSet_Ioc).1 hr
  refine ⟨h1.ae_eq hu, h2.congr hr, ?_⟩
  filter_upwards [h3, hu, ae_restrict_mem measurableSet_Ioc] with t h3t hut ht
  rw [← hut, h3t, intervalIntegral.integral_congr_ae _]
  filter_upwards [hr'] with τ hτ hτt
  rw [uIoc_of_le ht.1.le] at hτt
  exact hτ ⟨hτt.1, hτt.2.trans ht.2⟩

/-- **Contraction estimate**: if `2 C₁ R T ≤ 1/2`, then
`sup ‖Φg₁ − Φg₂‖_{L²} ≤ 4 C₂ R T sup ‖g₁ − g₂‖_{L²}`, from the difference estimate
`ae_norm_sq_sub_le_quasi` with coefficient fields `Kato.lift (l2emb n m hs) gᵢ`. -/
private theorem dist_le_quasi (hs : (n : ℝ) / 2 + 1 < s) {T R : ℝ} (hT : 0 < T)
    (hTR : 2 * quasiL2Const a hs * R * T ≤ 1 / 2) {u₀ : 𝐇ᵣ[n, m] s}
    {g₁ g₂ Φ₁ Φ₂ : C(Icc (0 : ℝ) T, 𝐇[n, m] 0)} {u₁ u₂ : ℝ → 𝐇ᵣ[n, m] s}
    (hg₁ : g₁ ∈ Kato.paths T (ballL2 hs R)) (hg₂ : g₂ ∈ Kato.paths T (ballL2 hs R))
    (h₁ : IsLinSolution a hs (Kato.lift (l2emb n m hs) hT.le g₁) 0 u₀ T u₁)
    (h₂ : IsLinSolution a hs (Kato.lift (l2emb n m hs) hT.le g₂) 0 u₀ T u₂)
    (hb₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u₂ t‖ ≤ R)
    (he₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb n m hs (u₁ t) = Φ₁ (projIcc 0 T hT.le t))
    (he₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb n m hs (u₂ t) = Φ₂ (projIcc 0 T hT.le t)) :
    dist Φ₁ Φ₂ ≤ 2 * (2 * opVarL2Const a hs * R) * T * dist g₁ g₂ := by
  have hl : ∀ {g}, g ∈ Kato.paths T (ballL2 hs R) → ∀ t,
      l2emb n m hs (Kato.lift (l2emb n m hs) hT.le g t) = g (projIcc 0 T hT.le t) :=
    fun hg => Kato.lift_spec _ hT.le fun t => image_subset_range _ _ (hg t)
  have hR : 0 ≤ R := (norm_nonneg _).trans (norm_le_of_mem_ballL2 hT.le hg₁ 0)
  have hC₁ := quasiL2Const_nonneg a hs
  have hC₂ := opVarL2Const_nonneg a hs
  refine dist_le_of_ae_norm_sub_sq_le hT (by positivity) hTR (by positivity) he₁ he₂ ?_
  filter_upwards [ae_norm_sq_sub_le_quasi a hs hT h₁ h₂
    (stronglyMeasurable_lift hs hT.le hg₁).aestronglyMeasurable
    (stronglyMeasurable_lift hs hT.le hg₂).aestronglyMeasurable
    (ae_of_all _ (norm_le_of_mem_ballL2 hT.le hg₁))
    (ae_of_all _ (norm_le_of_mem_ballL2 hT.le hg₂)) hb₂] with t ht
  simpa only [map_sub, hl hg₁, hl hg₂] using ht

/-- Arithmetic for the lifespan: `T = c/(1 + α) ≤ τ = 1/(2 C_E R + 4 C₁ R + 1)`, `R = 2α + 1`. -/
private theorem lifespan_le_aux₁ {CE C₁ C₂ c α : ℝ} (hCE : 0 ≤ CE) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc0 : 0 < c) (hα : 0 ≤ α) (hc : c * (4 * CE + 8 * C₁ + 16 * C₂ + 2) = 1) :
    c / (1 + α) ≤ 1 / (2 * (CE * (2 * α + 1)) + 4 * C₁ * (2 * α + 1) + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcα := congrArg (· * α) hc
  linarith [mul_nonneg hc0.le hCE, mul_nonneg hc0.le hC₁, mul_nonneg hc0.le hC₂,
    mul_nonneg (mul_nonneg hc0.le hC₂) hα, mul_nonneg hc0.le hα]

/-- Arithmetic for the lifespan: `T = c/(1 + α) ≤ 1/(2 (4 C₂ R + 1))`, `R = 2α + 1`. -/
private theorem lifespan_le_aux₂ {CE C₁ C₂ c α : ℝ} (hCE : 0 ≤ CE) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc0 : 0 < c) (hα : 0 ≤ α) (hc : c * (4 * CE + 8 * C₁ + 16 * C₂ + 2) = 1) :
    c / (1 + α) ≤ 1 / (2 * (2 * (2 * C₂ * (2 * α + 1)) + 1)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcα := congrArg (· * α) hc
  linarith [mul_nonneg hc0.le hCE, mul_nonneg hc0.le hC₁, mul_nonneg hc0.le hC₂,
    mul_nonneg (mul_nonneg hc0.le hCE) hα, mul_nonneg (mul_nonneg hc0.le hC₁) hα,
    mul_nonneg hc0.le hα]

/-- **Local existence**, with a lifespan `T = c / (1 + ‖u₀‖_{Hˢ})`. -/
theorem quasi_existence (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u₀ : 𝐇ᵣ[n, m] s, ∃ u : ℝ → 𝐇ᵣ[n, m] s,
      IsQuasiSolution a hs u₀ (c / (1 + ‖u₀‖)) u ∧ StronglyMeasurable u ∧
      (∀ t, ‖u t‖ ≤ 2 * ‖u₀‖ + 1) ∧
      ContinuousOn (fun t => l2emb n m hs (u t)) (Icc 0 (c / (1 + ‖u₀‖))) := by
  set CE := quasiEnergyConst a hs with hCEdef
  set C₁ := quasiL2Const a hs with hC₁def
  set C₂ := opVarL2Const a hs with hC₂def
  have hCE : 0 ≤ CE := quasiEnergyConst_nonneg a hs
  have hC₁ : 0 ≤ C₁ := quasiL2Const_nonneg a hs
  have hC₂ : 0 ≤ C₂ := opVarL2Const_nonneg a hs
  refine ⟨1 / (4 * CE + 8 * C₁ + 16 * C₂ + 2), by positivity, fun u₀ => ?_⟩
  set c := 1 / (4 * CE + 8 * C₁ + 16 * C₂ + 2) with hcdef
  have hc0 : 0 < c := by positivity
  have hc : c * (4 * CE + 8 * C₁ + 16 * C₂ + 2) = 1 := by rw [hcdef]; field_simp
  set α := ‖u₀‖ with hαdef
  have hα : 0 ≤ α := norm_nonneg _
  set R := 2 * α + 1 with hRdef
  have hR : 0 ≤ R := by positivity
  set T := c / (1 + α) with hTdef
  have hT : 0 < T := by positivity
  -- Kato's scheme with `τ = 1/(2 C_E R + 4 C₁ R + 1)` and Lipschitz constant `4 C₂ R`
  set τ := 1 / (2 * (CE * R) + 4 * C₁ * R + 1) with hτdef
  set C := 2 * (2 * C₂ * R) with hCdef
  have hC : 0 ≤ C := by positivity
  have hτ : ∀ T', 0 < T' → T' ≤ τ → (2 * (CE * R) + 4 * C₁ * R + 1) * T' ≤ 1 :=
    fun T' _ hT'τ => by rwa [hτdef, le_div_iff₀ (by positivity), mul_comm] at hT'τ
  -- smallness: the solution map is a self-map for `T' ≤ τ`
  have hexp : ∀ T', 0 < T' → T' ≤ τ →
      Real.exp ((2 * (CE * R) + 1) * T') * ‖u₀‖ ^ 2 ≤ R ^ 2 := fun T' hT' hT'τ => by
    have hx : (2 * (CE * R) + 1) * T' ≤ 1 := by
      have := hτ T' hT' hT'τ
      linarith [mul_nonneg (mul_nonneg hC₁ hR) hT'.le]
    have he : Real.exp ((2 * (CE * R) + 1) * T') ≤ 4 :=
      (Real.exp_le_exp.2 hx).trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    rw [← hαdef, hRdef]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg α)]
  -- absorption: `2 C₁ R T' ≤ 1/2` for `T' ≤ τ`
  have habs : ∀ T', 0 < T' → T' ≤ τ → 2 * C₁ * R * T' ≤ 1 / 2 := fun T' hT' hT'τ => by
    have := hτ T' hT' hT'τ
    linarith [mul_nonneg (mul_nonneg hCE hR) hT'.le]
  -- `T ≤ lifespan τ C`
  have hTl : T ≤ Kato.lifespan τ C := by
    exact le_min (lifespan_le_aux₁ hCE hC₁ hC₂ hc0 hα hc)
      (lifespan_le_aux₂ hCE hC₁ hC₂ hc0 hα hc)
  -- the solution maps
  have hmap := fun (T' : ℝ) (hT' : 0 < T') (hT'τ : T' ≤ τ)
    (g : C(Icc (0 : ℝ) T', 𝐇[n, m] 0)) (hg : g ∈ Kato.paths T' (ballL2 hs R)) =>
    exists_solutionMap_quasi a hn hm hs hT' u₀ (hexp T' hT' hT'τ) hg
  choose! Φ U hΦmem hUsol hUbd hUeq using hmap
  -- `B_R ∋ u₀` is nonempty, `Φ` is a contraction in the sup-`L²` metric: a unique fixed point
  have hu₀R : l2emb n m hs u₀ ∈ ballL2 hs R :=
    ⟨u₀, by rw [Metric.mem_closedBall, dist_zero_right, hRdef]; linarith, rfl⟩
  obtain ⟨g, hg, hfix, -⟩ := Kato.exists_fixedPoint_small_time (isClosed_ballL2 hs R)
    ⟨_, hu₀R⟩ hC Φ (fun T' hT' hT'τ g hg => hΦmem T' hT' hT'τ g hg)
    (fun T' hT' hT'τ g₁ hg₁ g₂ hg₂ => dist_le_quasi a hs hT' (habs T' hT' hT'τ) hg₁ hg₂
      (hUsol T' hT' hT'τ g₁ hg₁) (hUsol T' hT' hT'τ g₂ hg₂) (hUbd T' hT' hT'τ g₂ hg₂)
      (hUeq T' hT' hT'τ g₁ hg₁) (hUeq T' hT' hT'τ g₂ hg₂))
    hT hTl
  have hTτ : T ≤ τ := hTl.trans (min_le_left _ _)
  have hrange : ∀ t, g t ∈ range (l2emb n m hs) := fun t => image_subset_range _ _ (hg t)
  -- the fixed point solves the quasilinear system
  have hug : U T g =ᵐ[volume.restrict (Ioc 0 T)] Kato.lift (l2emb n m hs) hT.le g :=
    Kato.ae_eq_lift _ (l2emb_injective hs) hT.le hrange (by
      filter_upwards [hUeq T hT hTτ g hg] with t ht
      rw [ht, hfix])
  have hb : ∀ t, ‖Kato.lift (l2emb n m hs) hT.le g t‖ ≤ R := norm_le_of_mem_ballL2 hT.le hg
  refine ⟨Kato.lift (l2emb n m hs) hT.le g,
    ⟨isLinSolution_congr a hs (hUsol T hT hTτ g hg) hug, R, ae_of_all _ hb⟩,
    stronglyMeasurable_lift hs hT.le hg, hb, ?_⟩
  rw [show (fun t => l2emb n m hs (Kato.lift (l2emb n m hs) hT.le g t))
    = fun t => g (projIcc 0 T hT.le t) from funext (Kato.lift_spec _ hT.le hrange)]
  exact (g.continuous.comp continuous_projIcc).continuousOn

end HyperbolicEquations.Quasilinear
