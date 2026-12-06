import PDEResearchLib.FluidEquations.NavierStokes.Incompressible.SpectralMethod.FourierGalerkinTorus.Error

/-!
# Spectral convergence of the Fourier–Galerkin method for Navier–Stokes on `𝕋ᵈ`

Copied from `Galerkin/Tests/Problem107/Main.lean`; declarations renamed.

**Theorem** (`fourierGalerkin_convergence`). Let `d ≥ 2`,
`s > d/2 + 1`. There are `c > 0` and `C : ℝ → ℝ` (depending
only on `d, s`) such that for every viscosity `ν > 0` and `u₀ ∈ Hˢ_σ`, with `T = c/(1 + ‖u₀‖_{Hˢ})`:

* the Navier–Stokes equations have a unique solution `u` on `[0,T]` (the Navier–Stokes problem);
* for every `N ≥ 1` the Fourier–Galerkin scheme
  `u_N' = P_N[νΔu_N − ℙ((u_N·∇)u_N)]`, `u_N(0) = P_N u₀`, on `V_N = P_N Hˢ_σ`
  has a solution on `[0,T]` with `‖u_N(t)‖_{Hˢ} ≤ 2‖u₀‖_{Hˢ}`;
* **spectral convergence**: `‖u(t) − u_N(t)‖_{L²} ≤ C(‖u₀‖_{Hˢ}) · N^{1−s}` for a.e. `t ∈ (0,T]`.

`c` and `C` do not depend on `ν` or `N`. Proof: `c = min c₁₀₆ (1/(4C_E + 2))` makes the Galerkin
a priori bound (`exists_galerkinSolution`) hold on `[0,T]`; the Navier–Stokes problem's solution is
restricted to
`[0,T]` (`IsNSSolution.mono`); then `ae_norm_sq_err_le` with `R = 2‖u₀‖ + 1`, the tail estimate
for `(I − P_N)u₀`, and `(1 + N²)^{(1−s)/2} ≤ N^{1−s}`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- A solution of the linearized problem on `[0,T]` solves it on `[0,T']`, `T' ≤ T`. -/
theorem IsLinNSSolution.mono {hs : (Fintype.card d : ℝ) / 2 + 1 < s} {ν : ℝ} {v : ℝ → Solenoidal d
    s}
    {u₀ : Solenoidal d s} {T : ℝ} {u : ℝ → Solenoidal d (s + 1)} (h : IsLinNSSolution hs ν v u₀ T u)
    {T' : ℝ} (hT' : T' ≤ T) : IsLinNSSolution hs ν v u₀ T' u :=
  ⟨h.1.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hT') le_rfl),
    h.2.1.mono_set (Ioc_subset_Ioc_right hT'),
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT') h.2.2⟩

/-- A Navier–Stokes solution on `[0,T]` is one on `[0,T']`, `T' ≤ T`. -/
theorem IsNSSolution.mono {hs : (Fintype.card d : ℝ) / 2 + 1 < s} {ν : ℝ} {u₀ : Solenoidal d s}
    {T : ℝ} {u : ℝ → Solenoidal d (s + 1)} (h : IsNSSolution hs ν u₀ T u) {T' : ℝ}
    (hT' : T' ≤ T) : IsNSSolution hs ν u₀ T' u :=
  ⟨IsLinNSSolution.mono h.1 hT',
    h.2.imp fun _ hR => ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT') hR⟩

omit [Fintype d] [DecidableEq d] in
/-- `(1 + N²)^{x/2} ≤ N^x` for `N ≥ 1`, `x ≤ 0`. -/
theorem rpow_one_add_sq_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ≤ 0) :
    (1 + (N : ℝ) ^ 2) ^ (x / 2) ≤ (N : ℝ) ^ x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc (1 + (N : ℝ) ^ 2) ^ (x / 2) ≤ ((N : ℝ) ^ 2) ^ (x / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (N : ℝ) ^ x := by
        rw [← Real.rpow_two, ← Real.rpow_mul hN0.le]
        congr 1
        ring

/-- **Spectral convergence of the Fourier–Galerkin method for the incompressible
Navier–Stokes equations** on `𝕋ᵈ`, `d ≥ 2`, `s > d/2 + 1`: the `L²` error is `O(N^{1−s})` on the
lifespan `[0, c/(1 + ‖u₀‖_{Hˢ})]`, uniformly in the viscosity `ν > 0`. -/
theorem fourierGalerkin_convergence (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 <
    s) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ → ℝ, ∀ ν : ℝ, 0 < ν → ∀ u₀ : Solenoidal d s,
      ∃ u : ℝ → Solenoidal d (s + 1), IsNSSolution hs ν u₀ (c / (1 + ‖u₀‖)) u ∧
        (∀ u', IsNSSolution hs ν u₀ (c / (1 + ‖u₀‖)) u' →
          ∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖u₀‖)))), u' t = u t) ∧
        ∀ N : ℕ, 1 ≤ N → ∃ uN : ℝ → GalSpace d s N,
          IsGalerkinSolution hs ν N u₀ (c / (1 + ‖u₀‖)) uN ∧
          (∀ t ∈ Icc 0 (c / (1 + ‖u₀‖)), ‖uN t‖ ≤ 2 * ‖u₀‖) ∧
          ∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖u₀‖)))),
            ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u t) -
                GalSpace.toSol N (uN t))‖
              ≤ C ‖u₀‖ * (N : ℝ) ^ (1 - s) := by
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  have h0s : (0 : ℝ) ≤ s := by linarith
  obtain ⟨c₁, hc₁, hNS⟩ := ns_existence (d := d) hd hs
  set CE := transportEnergyConst d hs with hCEdef
  set CL := l2DriftConst d hs with hCLdef
  set CT := transportConst d (s - 1) with hCTdef
  have hCE : 0 ≤ CE := transportEnergyConst_nonneg hs
  have hCL : 0 ≤ CL := l2DriftConst_nonneg hs
  have hCT : 0 ≤ CT := transportConst_nonneg _
  set c := min c₁ (1 / (4 * CE + 2)) with hcdef
  have hc : 0 < c := lt_min hc₁ (by positivity)
  have hc4 : (4 * CE + 2) * c ≤ 1 := by
    have := min_le_right c₁ (1 / (4 * CE + 2))
    rw [← hcdef, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨c, hc, fun a => Real.sqrt ((a ^ 2 + (CT * (2 * a + 1) ^ 2) ^ 2 * c)
    * (1 + (2 * CL * (2 * a + 1) + 1) * c * Real.exp ((2 * CL * (2 * a + 1) + 1) * c))),
    fun ν hν u₀ => ?_⟩
  set a := ‖u₀‖ with hadef
  have ha : 0 ≤ a := norm_nonneg _
  set T := c / (1 + a) with hTdef
  set R := 2 * a + 1 with hRdef
  have hT : 0 < T := by positivity
  have hTc : T ≤ c := div_le_self hc.le (by linarith)
  have hT1 : T ≤ c₁ / (1 + a) :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  obtain ⟨u, hu, uc, -, hae, -, hbd⟩ := hNS ν hν u₀
  have huT := hu.mono hT1
  have huR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u t)‖ ≤ R := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT1) hae,
      ae_restrict_mem measurableSet_Ioc] with t ht htI
    rw [← ht]
    exact hbd t ⟨htI.1.le, htI.2.trans hT1⟩
  have hsmall : 2 * CE * (2 * a + 1) * T ≤ 1 := by
    have h1 : (2 * a + 1) * T ≤ 2 * c := by
      rw [hTdef, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 2 * CE * ((2 * a + 1) * T) ≤ 2 * CE * (2 * c) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  refine ⟨u, huT, fun u' hu' => ns_uniqueness hs hν.le hu' huT, fun N hN => ?_⟩
  obtain ⟨uN, huN, huNb⟩ := exists_galerkinSolution hs hν.le N u₀ hT.le hsmall
  refine ⟨uN, huN, huNb, ?_⟩
  have herr := ae_norm_sq_err_le hs hν.le N hT huT.1 (R := R) (by positivity) huR huN
    (fun t ht => (huNb t ht).trans (by linarith))
  filter_upwards [herr] with t ht
  -- the rate `q = (1 + N²)^{(1−s)/2} ≤ N^{1−s}`
  set q := (1 + (N : ℝ) ^ 2) ^ ((1 - s) / 2) with hqdef
  have hN1 : (1 : ℝ) ≤ 1 + (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ (N : ℝ) ^ (1 - s) := rpow_one_add_sq_le hN (by linarith)
  have hA : (1 + (N : ℝ) ^ 2) ^ (-(s - 1) / 2) = q := by rw [hqdef]; congr 1; ring
  -- the initial error `‖(I − P_N)u₀‖ ≤ q ‖u₀‖`
  have hy₀ : ‖(VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s) : VectorField d 0)
      - proj N (VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s))‖ ^ 2 ≤ q ^ 2 * a ^ 2 :=
          by
    have h1 := norm_incl_sub_proj_le h0s N (u₀ : VectorField d s)
    have h2 : (1 + (N : ℝ) ^ 2) ^ (-s / 2) ≤ q :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h3 : ‖(VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s) : VectorField d 0)
        - proj N (VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s))‖ ≤ q * a :=
      h1.trans (mul_le_mul_of_nonneg_right h2 ha)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  -- monotonicity in `T ≤ c`
  set K := 2 * CL * R + 1 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hexp : 1 + K * T * Real.exp (K * T) ≤ 1 + K * c * Real.exp (K * c) := by
    have h1 : K * T ≤ K * c := mul_le_mul_of_nonneg_left hTc hK0
    have h2 := Real.exp_le_exp.2 h1
    have := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    linarith
  set B := (a ^ 2 + (CT * R ^ 2) ^ 2 * c) * (1 + K * c * Real.exp (K * c)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsq : ‖l2emb hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u t) -
      GalSpace.toSol N (uN t))‖ ^ 2
      ≤ ((N : ℝ) ^ (1 - s)) ^ 2 * B := by
    refine ht.trans ?_
    rw [hA]
    have hfirst : ‖(VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s) : VectorField d 0)
        - proj N (VectorField.inclusion (t := 0) h0s (u₀ : VectorField d s))‖ ^ 2 +
            (q * (CT * R ^ 2)) ^ 2 * T
        ≤ q ^ 2 * (a ^ 2 + (CT * R ^ 2) ^ 2 * c) := by
      have : (q * (CT * R ^ 2)) ^ 2 * T ≤ q ^ 2 * ((CT * R ^ 2) ^ 2 * c) := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTc (sq_nonneg _))
          (sq_nonneg _)
      have e : q ^ 2 * (a ^ 2 + (CT * R ^ 2) ^ 2 * c) = q ^ 2 * a ^ 2 + q ^ 2 * ((CT * R ^ 2) ^ 2 *
          c) :=
        by ring
      linarith
    have hq2 : q ^ 2 ≤ ((N : ℝ) ^ (1 - s)) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    calc _ ≤ q ^ 2 * (a ^ 2 + (CT * R ^ 2) ^ 2 * c) * (1 + K * c * Real.exp (K * c)) :=
          mul_le_mul hfirst hexp (by positivity) (by positivity)
      _ = q ^ 2 * B := by rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hB0
  have hN0 : 0 ≤ (N : ℝ) ^ (1 - s) := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN0)
    two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hB0]
  exact hsq.trans (le_of_eq (mul_comm _ _))

end FluidEquations.IncompressibleTorus
