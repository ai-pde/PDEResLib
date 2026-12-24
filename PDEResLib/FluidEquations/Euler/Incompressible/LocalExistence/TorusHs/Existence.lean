import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.TorusHs.SolutionMap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Incompressible Euler on `𝕋ᵈ` in `Hˢ`: local existence

Copied from `Galerkin/Tests/Problem105/Existence.lean`; declarations renamed.

**Theorem** (`euler_existence`). For `d ≥ 2`, `s > d/2 + 1` there is `c > 0` (depending only on
`d, s`) such that for every `u₀ ∈ Hˢ_σ` the Euler equations have a solution on `[0, T]`,
`T = c / (1 + ‖u₀‖_{Hˢ})`, with `‖u(t)‖_{Hˢ} ≤ 2‖u₀‖ + 1`, `u` strongly measurable into `Hˢ` and
continuous into `L²`.

Proof (Kato's two-norm scheme, `Hyperbolic/Kato/Basic.lean`): `R = 2‖u₀‖ + 1`, `c = 1/(4C_E + 8C_L + 2)`
(`C_E = transportEnergyConst`, `C_L = l2DriftConst`), `T = c/(1 + ‖u₀‖)`:
* for `T' ≤ τ = 1/(2C_E R + 1)`, `e^{(2C_E R + 1)T'} ≤ e < 4`, hence the solution map `Φ` of the
  linearized problem maps `X_{T',R} = Kato.paths T' B_R` into itself (`exists_solutionMap_euler`);
* by the difference estimate (`ae_norm_sq_sub_le_euler`, `Kato.dist_le_of_ae`)
  `sup ‖Φg₁ − Φg₂‖_{L²} ≤ 2 C_L R T' sup ‖g₁ − g₂‖_{L²}`;
* `T ≤ Kato.lifespan τ (2C_L R)`, so `Kato.exists_fixedPoint_small_time` gives `g = Φg` in
  `X_{T,R}`, and `u = Kato.lift (l2emb hs) g` solves the Euler equations (its linearized
  solution coincides with it a.e., `Kato.ae_eq_lift`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- `IsLinEulerSolution` only depends on the a.e. class of the solution on `(0,T]`. -/
theorem isLinEulerSolution_congr (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {v f u u' : ℝ → Solenoidal d s} {u₀ : Solenoidal d s} {T : ℝ}
    (h : IsLinEulerSolution hs v f u₀ T u) (hu : u =ᵐ[volume.restrict (Ioc 0 T)] u') :
    IsLinEulerSolution hs v f u₀ T u' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : linEulerRhs hs v f u =ᵐ[volume.restrict (Ioc 0 T)] linEulerRhs hs v f u' :=
    hu.mono fun t ht => by simp only [linEulerRhs, ht]
  have hr' := (ae_restrict_iff' measurableSet_Ioc).1 hr
  refine ⟨h1.ae_eq hu, h2.congr hr, ?_⟩
  filter_upwards [h3, hu, ae_restrict_mem measurableSet_Ioc] with t h3t hut ht
  rw [← hut, h3t, intervalIntegral.integral_congr_ae _]
  filter_upwards [hr'] with τ hτ hτt
  rw [uIoc_of_le ht.1.le] at hτt
  exact hτ ⟨hτt.1, hτt.2.trans ht.2⟩

/-- **Contraction estimate**: `sup ‖Φg₁ − Φg₂‖_{L²} ≤ 2 C_L R T sup ‖g₁ − g₂‖_{L²}`, from the
difference estimate `ae_norm_sq_sub_le_euler` with drifts `Kato.lift (l2emb hs) gᵢ`
(`dist_le_of_ae_sq_le`). -/
private theorem dist_le_euler (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {T R : ℝ} (hT : 0 < T)
    {u₀ : Solenoidal d s} {g₁ g₂ Φ₁ Φ₂ : C(Icc (0 : ℝ) T, VectorField d 0)}
        {u₁ u₂ : ℝ → Solenoidal d s}
    (hg₁ : g₁ ∈ eulerSpace hs T R) (hg₂ : g₂ ∈ eulerSpace hs T R)
    (h₁ : IsLinEulerSolution hs (Kato.lift (l2emb hs) hT.le g₁) 0 u₀ T u₁)
    (h₂ : IsLinEulerSolution hs (Kato.lift (l2emb hs) hT.le g₂) 0 u₀ T u₂)
    (hb₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u₂ t‖ ≤ R)
    (he₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb hs (u₁ t) = Φ₁ (projIcc 0 T hT.le t))
    (he₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb hs (u₂ t) = Φ₂ (projIcc 0 T hT.le t)) :
    dist Φ₁ Φ₂ ≤ 2 * l2DriftConst d hs * R * T * dist g₁ g₂ := by
  have hb : ∀ {g}, g ∈ eulerSpace hs T R → ∀ t, ‖Kato.lift (l2emb hs) hT.le g t‖ ≤ R :=
    fun hg t => mem_closedBall_zero_iff.1 (Kato.lift_mem _ (l2emb_injective hs) hT.le hg t)
  have hl : ∀ {g}, g ∈ eulerSpace hs T R → ∀ t,
      l2emb hs (Kato.lift (l2emb hs) hT.le g t) = g (projIcc 0 T hT.le t) :=
    fun hg => Kato.lift_spec _ hT.le fun t => image_subset_range _ _ (hg t)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hb hg₁ 0)
  have hCL := l2DriftConst_nonneg (d := d) hs
  refine dist_le_of_ae_sq_le hT (by positivity) he₁ he₂ ?_
  filter_upwards [ae_norm_sq_sub_le_euler hs hT h₁ h₂
    (stronglyMeasurable_lift hs hT.le hg₁).aestronglyMeasurable
    (stronglyMeasurable_lift hs hT.le hg₂).aestronglyMeasurable
    (ae_of_all _ (hb hg₁)) (ae_of_all _ (hb hg₂)) hb₂] with t ht
  simpa only [map_sub, hl hg₁, hl hg₂] using ht

/-- **Incompressible Euler, local existence**, with a lifespan `T = c / (1 + ‖u₀‖_{Hˢ})`. -/
theorem euler_existence (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u₀ : Solenoidal d s, ∃ u : ℝ → Solenoidal d s,
      IsEulerSolution hs u₀ (c / (1 + ‖u₀‖)) u ∧ StronglyMeasurable u ∧
      (∀ t, ‖u t‖ ≤ 2 * ‖u₀‖ + 1) ∧
      ContinuousOn (fun t => l2emb hs (u t)) (Icc 0 (c / (1 + ‖u₀‖))) := by
  set CE := transportEnergyConst d hs with hCEdef
  set CL := l2DriftConst d hs with hCLdef
  have hCE : 0 ≤ CE := transportEnergyConst_nonneg hs
  have hCL : 0 ≤ CL := l2DriftConst_nonneg hs
  refine ⟨1 / (4 * CE + 8 * CL + 2), by positivity, fun u₀ => ?_⟩
  set c := 1 / (4 * CE + 8 * CL + 2) with hcdef
  have hc0 : 0 < c := by positivity
  have hc : c * (4 * CE + 8 * CL + 2) = 1 := by rw [hcdef]; field_simp
  set a := ‖u₀‖ with hadef
  have ha : 0 ≤ a := norm_nonneg _
  set R := 2 * a + 1 with hRdef
  set T := c / (1 + a) with hTdef
  have hT : 0 < T := by positivity
  -- Kato's scheme with `τ = 1/(2 C_E R + 1)` and Lipschitz constant `2 C_L R`
  set τ := 1 / (2 * (CE * R) + 1) with hτdef
  set C := 2 * CL * R with hCdef
  have hC : 0 ≤ C := by positivity
  -- smallness: the solution map is a self-map for `T' ≤ τ`
  have hexp : ∀ T', 0 < T' → T' ≤ τ →
      Real.exp ((2 * (CE * R) + 1) * T') * ‖u₀‖ ^ 2 ≤ R ^ 2 := fun T' hT' hT'τ => by
    have hx : (2 * (CE * R) + 1) * T' ≤ 1 := by
      rw [hτdef, le_div_iff₀ (by positivity)] at hT'τ; linarith
    have he : Real.exp ((2 * (CE * R) + 1) * T') ≤ 4 :=
      (Real.exp_le_exp.2 hx).trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    rw [← hadef, hRdef]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg a)]
  -- `T ≤ lifespan τ C`
  have hTl : T ≤ Kato.lifespan τ C := by
    refine le_min ?_ ?_
    · rw [hTdef, hτdef, div_le_div_iff₀ (by positivity) (by positivity), hRdef]
      nlinarith [mul_nonneg (mul_nonneg hCE hc0.le) ha, mul_nonneg (mul_nonneg hCL hc0.le) ha,
        mul_nonneg hc0.le ha]
    · rw [hTdef, div_le_div_iff₀ (by positivity) (by positivity), hCdef, hRdef]
      nlinarith [mul_nonneg (mul_nonneg hCE hc0.le) ha, mul_nonneg (mul_nonneg hCL hc0.le) ha,
        mul_nonneg hc0.le ha, mul_nonneg hCE hc0.le]
  -- the solution maps
  have hmap := fun (T' : ℝ) (hT' : 0 < T') (hT'τ : T' ≤ τ) (g : C(Icc (0 : ℝ) T', VectorField d 0))
    (hg : g ∈ eulerSpace hs T' R) => exists_solutionMap_euler hd hs hT' u₀ (hexp T' hT' hT'τ) hg
  choose! Φ U hΦmem hUsol hUbd hUeq using hmap
  -- `B_R ∋ u₀` is nonempty, `Φ` is a contraction in the sup-`L²` metric: a unique fixed point
  have hu₀R : l2emb hs u₀ ∈ ballL2 hs R :=
    ⟨u₀, by rw [Metric.mem_closedBall, dist_zero_right, hRdef]; linarith, rfl⟩
  obtain ⟨g, hg, hfix, -⟩ := Kato.exists_fixedPoint_small_time (isClosed_ballL2 hs R) ⟨_, hu₀R⟩ hC Φ
    (fun T' hT' hT'τ g hg => hΦmem T' hT' hT'τ g hg)
    (fun T' hT' hT'τ g₁ hg₁ g₂ hg₂ => dist_le_euler hs hT' hg₁ hg₂ (hUsol T' hT' hT'τ g₁ hg₁)
      (hUsol T' hT' hT'τ g₂ hg₂) (hUbd T' hT' hT'τ g₂ hg₂) (hUeq T' hT' hT'τ g₁ hg₁)
      (hUeq T' hT' hT'τ g₂ hg₂))
    hT hTl
  have hTτ : T ≤ τ := hTl.trans (min_le_left _ _)
  have hrange : ∀ t, g t ∈ range (l2emb hs) := fun t => image_subset_range _ _ (hg t)
  -- the fixed point solves Euler
  have hug : U T g =ᵐ[volume.restrict (Ioc 0 T)] Kato.lift (l2emb hs) hT.le g :=
    Kato.ae_eq_lift _ (l2emb_injective hs) hT.le hrange (by
      filter_upwards [hUeq T hT hTτ g hg] with t ht
      rw [ht, hfix])
  have hb : ∀ t, ‖Kato.lift (l2emb hs) hT.le g t‖ ≤ R := fun t =>
    mem_closedBall_zero_iff.1 (Kato.lift_mem _ (l2emb_injective hs) hT.le hg t)
  refine ⟨Kato.lift (l2emb hs) hT.le g,
    ⟨isLinEulerSolution_congr hs (hUsol T hT hTτ g hg) hug, R, ae_of_all _ hb⟩,
    stronglyMeasurable_lift hs hT.le hg, hb, ?_⟩
  rw [show (fun t => l2emb hs (Kato.lift (l2emb hs) hT.le g t))
    = fun t => g (projIcc 0 T hT.le t) from funext (Kato.lift_spec _ hT.le hrange)]
  exact (g.continuous.comp continuous_projIcc).continuousOn

end FluidEquations.IncompressibleTorus
