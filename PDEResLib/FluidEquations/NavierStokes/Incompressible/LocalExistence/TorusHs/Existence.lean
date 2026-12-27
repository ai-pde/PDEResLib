import PDEResLib.FluidEquations.NavierStokes.Incompressible.LocalExistence.TorusHs.SolutionMap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Incompressible Navier–Stokes on `𝕋ᵈ` in `Hˢ`: local existence

Copied from `Galerkin/Tests/Problem106/Existence.lean`; declarations renamed.

**Theorem** (`ns_existence`). For `d ≥ 2`, `s > d/2 + 1` there is `c > 0` (depending only on
`d, s`, **not on `ν`**) such that for every `ν > 0` and `u₀ ∈ Hˢ_σ` the Navier–Stokes equations have
a
solution `u ∈ L²(0,T; H^{s+1}_σ)` on `[0, T]`, `T = c/(1 + ‖u₀‖_{Hˢ})`,
with a continuous representative
`uc ∈ C([0,T]; Hˢ_σ)`, `uc(0) = u₀`, `‖uc(t)‖_{Hˢ} ≤ 2‖u₀‖ + 1`.

Proof: as for Euler (`euler_existence`, Kato's two-norm scheme `Hyperbolic/Kato/Basic.lean`), with the
solution map `exists_solutionMap_ns`: `R = 2‖u₀‖ + 1`, `c = 1/(4C_E + 8C_L + 2)`,
`T = c/(1 + ‖u₀‖)`;
for `T' ≤ τ = 1/(2C_E R + 1)`, `e^{2C_E R T'} ≤ e < 4` (self-map),
Lipschitz constant `2 C_L R T'` (`ae_norm_sq_sub_le_ns`, `Kato.dist_le_of_ae`), and
`T ≤ Kato.lifespan τ (2C_L R)`: `Kato.exists_fixedPoint_small_time`. For the fixed point `g = Φg`,
the linear solution `u` with drift `Kato.lift (l2emb hs) g` satisfies `Kato.lift g = ι u` a.e.,
so it solves Navier–Stokes.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- `IsLinNSSolution` only depends on the a.e. class of the drift on `(0,T]` (cf. the Euler
problem's
`isLinEulerSolution_congr`). -/
private theorem isLinNSSolution_congr_drift (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ}
    {v v' : ℝ → Solenoidal d s} {u₀ : Solenoidal d s} {T : ℝ} {u : ℝ → Solenoidal d (s + 1)}
    (h : IsLinNSSolution hs ν v u₀ T u) (hv : v =ᵐ[volume.restrict (Ioc 0 T)] v') :
    IsLinNSSolution hs ν v' u₀ T u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : linNSRhs hs ν v u =ᵐ[volume.restrict (Ioc 0 T)] linNSRhs hs ν v' u :=
    hv.mono fun t ht => by simp only [linNSRhs, ht]
  have hr' := (ae_restrict_iff' measurableSet_Ioc).1 hr
  refine ⟨h1, h2.congr hr, ?_⟩
  filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with t h3t ht
  rw [h3t, intervalIntegral.integral_congr_ae _]
  filter_upwards [hr'] with τ hτ hτt
  rw [uIoc_of_le ht.1.le] at hτt
  exact hτ ⟨hτt.1, hτt.2.trans ht.2⟩

/-- **Contraction estimate** (as the Euler problem's `dist_le_euler`, with `ae_norm_sq_sub_le_ns`):
`sup ‖Φg₁ − Φg₂‖_{L²} ≤ 2 C_L R T sup ‖g₁ − g₂‖_{L²}`. -/
private theorem dist_le_ns (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    {T R : ℝ} (hT : 0 < T)
    {u₀ : Solenoidal d s} {g₁ g₂ Φ₁ Φ₂ : C(Icc (0 : ℝ) T, VectorField d 0)}
    {u₁ u₂ : ℝ → Solenoidal d (s + 1)}
    (hg₁ : g₁ ∈ eulerSpace hs T R) (hg₂ : g₂ ∈ eulerSpace hs T R)
    (h₁ : IsLinNSSolution hs ν (Kato.lift (l2emb hs) hT.le g₁) u₀ T u₁)
    (h₂ : IsLinNSSolution hs ν (Kato.lift (l2emb hs) hT.le g₂) u₀ T u₂)
    (hb₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₂ t)‖ ≤ R)
    (he₁ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₁ t)) = Φ₁
          (projIcc 0 T hT.le t))
    (he₂ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u₂ t)) = Φ₂
          (projIcc 0 T hT.le t)) :
    dist Φ₁ Φ₂ ≤ 2 * l2DriftConst d hs * R * T * dist g₁ g₂ := by
  have hb : ∀ {g}, g ∈ eulerSpace hs T R → ∀ t, ‖Kato.lift (l2emb hs) hT.le g t‖ ≤ R :=
    fun hg t => mem_closedBall_zero_iff.1 (Kato.lift_mem _ (l2emb_injective hs) hT.le hg t)
  have hl : ∀ {g}, g ∈ eulerSpace hs T R → ∀ t,
      l2emb hs (Kato.lift (l2emb hs) hT.le g t) = g (projIcc 0 T hT.le t) :=
    fun hg => Kato.lift_spec _ hT.le fun t => image_subset_range _ _ (hg t)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hb hg₁ 0)
  have hCL := l2DriftConst_nonneg (d := d) hs
  refine dist_le_of_ae_sq_le hT (by positivity) he₁ he₂ ?_
  filter_upwards [ae_norm_sq_sub_le_ns hs hν hT h₁ h₂
    (stronglyMeasurable_lift hs hT.le hg₁).aestronglyMeasurable
    (stronglyMeasurable_lift hs hT.le hg₂).aestronglyMeasurable
    (ae_of_all _ (hb hg₁)) (ae_of_all _ (hb hg₂)) hb₂] with t ht
  simpa only [map_sub, hl hg₁, hl hg₂] using ht

/-- **Navier–Stokes, local existence** for Navier–Stokes,
with lifespan `c/(1 + ‖u₀‖)` uniform in `ν`. -/
theorem ns_existence (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ u₀ : Solenoidal d s,
      ∃ u : ℝ → Solenoidal d (s + 1), IsNSSolution hs ν u₀ (c / (1 + ‖u₀‖)) u ∧
        ∃ uc : ℝ → Solenoidal d s, ContinuousOn uc (Icc 0 (c / (1 + ‖u₀‖))) ∧
          (∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖u₀‖)))),
            uc t = TorusSobolev.Solenoidal.inclusion (by linarith) (u t)) ∧
          uc 0 = u₀ ∧ ∀ t ∈ Icc 0 (c / (1 + ‖u₀‖)), ‖uc t‖ ≤ 2 * ‖u₀‖ + 1 := by
  set CE := transportEnergyConst d hs with hCEdef
  set CL := l2DriftConst d hs with hCLdef
  have hCE : 0 ≤ CE := transportEnergyConst_nonneg hs
  have hCL : 0 ≤ CL := l2DriftConst_nonneg hs
  refine ⟨1 / (4 * CE + 8 * CL + 2), by positivity, fun ν hν u₀ => ?_⟩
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
      Real.exp (2 * (CE * R) * T') * ‖u₀‖ ^ 2 ≤ R ^ 2 := fun T' hT' hT'τ => by
    have hx : 2 * (CE * R) * T' ≤ 1 := by
      rw [hτdef, le_div_iff₀ (by positivity)] at hT'τ; linarith
    have he : Real.exp (2 * (CE * R) * T') ≤ 4 :=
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
    (hg : g ∈ eulerSpace hs T' R) => exists_solutionMap_ns hd hs hν hT' u₀ (hexp T' hT' hT'τ) hg
  choose! Φ U UC hΦmem hUsol hUcont hUeq hU0 hUbd hUb hUe using hmap
  -- `B_R ∋ u₀` is nonempty, `Φ` is a contraction in the sup-`L²` metric: a unique fixed point
  have hu₀R : l2emb hs u₀ ∈ ballL2 hs R :=
    ⟨u₀, by rw [Metric.mem_closedBall, dist_zero_right, hRdef]; linarith, rfl⟩
  obtain ⟨g, hg, hfix, -⟩ := Kato.exists_fixedPoint_small_time (isClosed_ballL2 hs R) ⟨_, hu₀R⟩ hC Φ
    (fun T' hT' hT'τ g hg => hΦmem T' hT' hT'τ g hg)
    (fun T' hT' hT'τ g₁ hg₁ g₂ hg₂ => dist_le_ns hs hν.le hT' hg₁ hg₂
      (hUsol T' hT' hT'τ g₁ hg₁) (hUsol T' hT' hT'τ g₂ hg₂) (hUb T' hT' hT'τ g₂ hg₂)
      (hUe T' hT' hT'τ g₁ hg₁) (hUe T' hT' hT'τ g₂ hg₂))
    hT hTl
  have hTτ : T ≤ τ := hTl.trans (min_le_left _ _)
  -- the fixed point: the drift `Kato.lift g` coincides a.e. with `ι u`
  have hug : (fun t => TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (U T g t))
      =ᵐ[volume.restrict (Ioc 0 T)] Kato.lift (l2emb hs) hT.le g :=
    Kato.ae_eq_lift _ (l2emb_injective hs) hT.le (fun t => image_subset_range _ _ (hg t)) (by
      filter_upwards [hUe T hT hTτ g hg] with t ht
      rw [ht, hfix])
  exact ⟨U T g, ⟨isLinNSSolution_congr_drift hs (hUsol T hT hTτ g hg) hug.symm, R,
      hUb T hT hTτ g hg⟩,
    UC T g, hUcont T hT hTτ g hg, hUeq T hT hTτ g hg, hU0 T hT hTτ g hg, hUbd T hT hTτ g hg⟩

end FluidEquations.IncompressibleTorus
