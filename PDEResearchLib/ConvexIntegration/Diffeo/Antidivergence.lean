import PDEResearchLib.ConvexIntegration.Diffeo.Pullback
import PDEResearchLib.ConvexIntegration.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Transport.SmoothFamilies

/-!
# The improved antidivergence composed with a diffeomorphism (Lemma 3.6)

For `Φ : SDiff (Fin d)` with inverse `Ψ`, a slowly varying `f` and `h` with `∫ h = 0` (a fast
oscillation `h = g(n ·)` in applications), Lemma 3.6 of Modena–Székelyhidi (2019) asks for a
vector field `u` with

  `div u = f · h(Φ) − ∫ f · h(Φ)`,   `‖u‖_{L^p} ≲ n⁻¹ ‖f‖_{C¹} ‖g‖_{L^p}`  (for `h = g(n ·)`).

We take

  `SDiff.bilinearAntidiv Φ f h = Φ^* (bilinearAntidiv (f ∘ Ψ) h)`,

the pullback (`Diffeo/Pullback.lean`) of the library's bilinear antidivergence
(`Operators/BilinearAntidivergence.lean`) applied to `f ∘ Ψ`. Lemma 3.2 (`SDiff.div_pullback`)
transports the divergence identity, and the library bound for `bilinearAntidiv` together with
`‖Φ^* G‖_{L^p} ≤ ‖DΨ‖_∞ ‖G‖_{L^p}` gives the estimate. (The paper's construction
`f H − ∇Δ⁻¹(∇f · H − ⨍ ∇f · H)` with `H = λ⁻¹ (DΦ)⁻¹ (∇Δ⁻¹ g)_λ(Φ)` is the same idea in the opposite
order; pulling back last is what makes the reduction to the `Φ = id` case immediate.)

* `Torus.div_bilinearAntidiv_eq_sub_integral`: `div (bilinearAntidiv f h) = f h − ∫ f h` whenever
  `∫ h = 0` (the library version assumes `∫ f h = 0`);
* `SDiff.div_bilinearAntidiv` — the divergence identity (32);
* `SDiff.c1Norm_comp_le` — `‖f ∘ Φ‖_{C¹} ≤ (1 + d ‖DΦ‖_∞) ‖f‖_{C¹}`;
* `SDiff.eLpNorm_bilinearAntidiv_nsmul_le`, `SDiff.eLpNorm_bilinearAntidiv_nsmul_le'` — the
  bound (33) for `k = 0` (the only case used in the paper, in Lemmas 6.4 and 6.5).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Torus

/-- **The bilinear antidivergence equation with mean**: `div (bilinearAntidiv f h) = f h − ∫ f h`
when `∫ h = 0` (`f ∈ C²`, `h ∈ C¹`, both periodic). -/
theorem div_bilinearAntidiv_eq_sub_integral {n : ℕ} {f h : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hfc : ContDiff ℝ 2 f) (hh : IsPeriodic h) (hhc : ContDiff ℝ 1 h)
    (hh0 : ∫ x, h x ∂(vol (Fin (n + 1))) = 0) :
    div (bilinearAntidiv f h) = fun x => f x * h x - ∫ y, f y * h y ∂(vol (Fin (n + 1))) := by
  have hfc1 : ContDiff ℝ 1 f := hfc.of_le (by norm_num)
  have hR : IsPeriodic (antidiv h) := hh.antidiv hhc.continuous
  have hRc : ContDiff ℝ 1 (antidiv h) := contDiff_antidiv hhc
  set w := fun y => dotProduct (grad f y) (antidiv h y) with hwdef
  have hw : IsPeriodic w := hf.dotProduct_grad hR
  have hwc : ContDiff ℝ 1 w := contDiff_dotProduct_grad hfc (by norm_num) hRc
  have hw0 : ∫ x, w x ∂(vol (Fin (n + 1))) = - ∫ y, f y * h y ∂(vol (Fin (n + 1))) := by
    simp only [hwdef]
    rw [integral_dotProduct_grad hfc1 hRc hf hR, div_antidiv_of_integral_eq_zero hh hhc hh0]
  have hfd : Differentiable ℝ f := hfc1.differentiable one_ne_zero
  have hRd : Differentiable ℝ (antidiv h) := hRc.differentiable one_ne_zero
  show div ((fun x => f x • antidiv h x) - antidiv w) = _
  rw [div_sub (F := fun x => f x • antidiv h x) (hfd.smul hRd)
    ((contDiff_antidiv hwc).differentiable one_ne_zero), div_smul hfd hRd, div_antidiv hw hwc,
    div_antidiv_of_integral_eq_zero hh hhc hh0, hw0]
  funext x
  simp only [Pi.sub_apply, hwdef]
  ring

namespace SDiff

variable {d : ℕ} (Φ : SDiff (Fin d))

/-- **The improved antidivergence with a diffeomorphism** (Lemma 3.6):
`R(f · h(Φ)) = Φ^* (bilinearAntidiv (f ∘ Ψ) h)`. -/
noncomputable def bilinearAntidiv (f h : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → Fin d → ℝ :=
  Φ.pullback (Torus.bilinearAntidiv (fun y => f (Φ.invFun y)) h)

/-- Assume `f` is periodic, `f` is continuously differentiable, `h` is periodic, and `h` is
continuous. Then `Φ.bilinearAntidiv f h` is periodic. -/
theorem isPeriodic_bilinearAntidiv {f h : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hh : IsPeriodic h) (hhc : Continuous h) :
    IsPeriodic (Φ.bilinearAntidiv f h) :=
  Φ.isPeriodic_pullback ((Φ.symm.isPeriodic_comp hf).bilinearAntidiv
    (hfc.comp (Φ.contDiff_invFun.of_le (by exact_mod_cast le_top))) hh hhc)

/-- If `f` is smooth and `h` is smooth, then `Φ.bilinearAntidiv f h` is smooth. -/
theorem contDiff_bilinearAntidiv {f h : (Fin d → ℝ) → ℝ} (hfc : ContDiff ℝ ∞ f)
    (hhc : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (Φ.bilinearAntidiv f h) :=
  Φ.contDiff_pullback_smooth (contDiff_bilinearAntidiv_smooth (hfc.comp Φ.contDiff_invFun) hhc)

/-- With `Φ = id` the construction is the library's bilinear antidivergence. -/
@[simp] theorem refl_bilinearAntidiv (f h : (Fin d → ℝ) → ℝ) :
    (SDiff.refl (Fin d)).bilinearAntidiv f h = Torus.bilinearAntidiv f h := by
  simp [bilinearAntidiv]

/-- **The divergence identity (32)**: `div R(f · h(Φ)) = f · h(Φ) − ∫ f · h(Φ)` for smooth
periodic `f`, `h` with `∫ h = 0`. -/
theorem div_bilinearAntidiv {n : ℕ} (Φ : SDiff (Fin (n + 1))) {f h : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hfc : ContDiff ℝ ∞ f) (hh : IsPeriodic h) (hhc : ContDiff ℝ ∞ h)
    (hh0 : ∫ x, h x ∂(vol (Fin (n + 1))) = 0) :
    div (Φ.bilinearAntidiv f h)
      = fun x => f x * h (Φ x) - ∫ y, f y * h (Φ y) ∂(vol (Fin (n + 1))) := by
  set ft : (Fin (n + 1) → ℝ) → ℝ := fun y => f (Φ.invFun y) with hft
  have hftp : IsPeriodic ft := Φ.symm.isPeriodic_comp hf
  have hftc : ContDiff ℝ ∞ ft := hfc.comp Φ.contDiff_invFun
  have hB : IsPeriodic (Torus.bilinearAntidiv ft h) :=
    hftp.bilinearAntidiv (hftc.of_le (by exact_mod_cast le_top)) hh hhc.continuous
  have hBc : ContDiff ℝ ∞ (Torus.bilinearAntidiv ft h) := contDiff_bilinearAntidiv_smooth hftc hhc
  have hdiv := div_bilinearAntidiv_eq_sub_integral hftp (hftc.of_le (WithTop.coe_le_coe.2 le_top)) hh
    (hhc.of_le (by exact_mod_cast le_top)) hh0
  have hmean : ∫ y, ft y * h y ∂(vol (Fin (n + 1))) = ∫ y, f y * h (Φ y) ∂(vol (Fin (n + 1))) :=
    (Φ.integral_mul_comp hf hh).symm
  unfold bilinearAntidiv
  rw [Φ.div_pullback hB hBc, hdiv, hmean]
  funext x
  simp [hft]

/-! ### The `C¹` norm of a composition -/

/-- `|∂ᵢ (f ∘ Φ)(y)| ≤ ‖DΦ‖_∞ Σⱼ ‖∂ⱼ f‖_∞`. -/
theorem abs_pd_comp_le {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f)
    (i : Fin d) (y : Fin d → ℝ) :
    |pd i (fun x => f (Φ x)) y| ≤ Φ.normD * ∑ j, supNorm (pd j f) := by
  have hd : Differentiable ℝ f := hfc.differentiable one_ne_zero
  set v := fderiv ℝ Φ y (Pi.single i 1) with hv
  have hvn : ‖v‖ ≤ Φ.normD := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact Φ.norm_fderiv_le y
  have e : pd i (fun x => f (Φ x)) y = ∑ j, v j * pd j f (Φ y) := by
    rw [pd_apply, Φ.fderiv_comp_apply hd y, ContinuousLinearMap.comp_apply, ← hv,
      fderiv_apply_eq_sum_pd]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h1 : |v j| ≤ Φ.normD := (norm_le_pi_norm v j).trans hvn
  have h2 : |pd j f (Φ y)| ≤ supNorm (pd j f) :=
    (hf.pd j).norm_le_supNorm (continuous_pd hfc le_rfl j) (Φ y)
  exact mul_le_mul h1 h2 (abs_nonneg _) Φ.normD_nonneg

/-- `‖f ∘ Φ‖_{C¹} ≤ (1 + d ‖DΦ‖_∞) ‖f‖_{C¹}`. -/
theorem c1Norm_comp_le {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) :
    c1Norm (fun x => f (Φ x)) ≤ (1 + d * Φ.normD) * c1Norm f := by
  have hS : ∑ j, supNorm (pd j f) ≤ c1Norm f := sum_supNorm_pd_le_c1Norm f
  have hC : 0 ≤ Φ.normD * ∑ j, supNorm (pd j f) :=
    mul_nonneg Φ.normD_nonneg (Finset.sum_nonneg fun _ _ => supNorm_nonneg _)
  have hi : ∀ i, supNorm (pd i fun x => f (Φ x)) ≤ Φ.normD * ∑ j, supNorm (pd j f) := fun i =>
    supNorm_le hC fun y => by
      rw [Real.norm_eq_abs]; exact Φ.abs_pd_comp_le hf hfc i y
  have e : c1Norm (fun x => f (Φ x)) = supNorm f + ∑ i, supNorm (pd i fun x => f (Φ x)) := by
    rw [c1Norm, Φ.supNorm_comp f]
  rw [e]
  have hsum : ∑ i, supNorm (pd i fun x => f (Φ x)) ≤ d * (Φ.normD * c1Norm f) := by
    calc ∑ i, supNorm (pd i fun x => f (Φ x))
        ≤ ∑ _i : Fin d, Φ.normD * ∑ j, supNorm (pd j f) := Finset.sum_le_sum fun i _ => hi i
      _ = d * (Φ.normD * ∑ j, supNorm (pd j f)) := by simp
      _ ≤ d * (Φ.normD * c1Norm f) := by gcongr; exact Φ.normD_nonneg
  have h0 : supNorm f ≤ c1Norm f := supNorm_le_c1Norm f
  have := c1Norm_nonneg f
  nlinarith

/-! ### The bound (33) for `k = 0` -/

/-- **Estimate (33), `k = 0`**: `‖R(f · g(nΦ))‖_{L^p} ≤ 4 d ‖DΨ‖_∞ ‖f ∘ Ψ‖_{C¹} n⁻¹ ‖g‖_{L^p}`. -/
theorem eLpNorm_bilinearAntidiv_nsmul_le {f g : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hg : IsPeriodic g) (hgc : Continuous g) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (Φ.bilinearAntidiv f fun y => g ((n : ℝ) • y)) p (vol (Fin d))
      ≤ ENNReal.ofReal (4 * d * Φ.normDinv * c1Norm (fun y => f (Φ.invFun y)))
        * ((n : ℝ≥0∞)⁻¹ * eLpNorm g p (vol (Fin d))) := by
  set ft : (Fin d → ℝ) → ℝ := fun y => f (Φ.invFun y) with hft
  have hftp : IsPeriodic ft := Φ.symm.isPeriodic_comp hf
  have hftc : ContDiff ℝ 1 ft := hfc.comp (Φ.contDiff_invFun.of_le (by exact_mod_cast le_top))
  set h : (Fin d → ℝ) → ℝ := fun y => g ((n : ℝ) • y) with hh
  have hhp : IsPeriodic h := hg.nsmul n
  have hhc : Continuous h := hgc.comp (continuous_const_smul _)
  set B := Torus.bilinearAntidiv ft h with hBdef
  have hB : IsPeriodic B := hftp.bilinearAntidiv hftc hhp hhc
  have hBc : Continuous B := continuous_bilinearAntidiv hftc hhc
  set X := (n : ℝ≥0∞)⁻¹ * eLpNorm g p (vol (Fin d)) with hX
  have hc0 : 0 ≤ c1Norm ft := c1Norm_nonneg ft
  have hN0 := Φ.normDinv_nonneg
  have hBj : ∀ j, eLpNorm (fun x => B x j) p (vol (Fin d)) ≤ ENNReal.ofReal (4 * c1Norm ft) * X :=
    fun j => _root_.Torus.eLpNorm_bilinearAntidiv_nsmul_le hftp hftc hg hgc hp hp' hn j
  calc eLpNorm (Φ.pullback B) p (vol (Fin d))
      ≤ ENNReal.ofReal Φ.normDinv * eLpNorm B p (vol (Fin d)) := Φ.eLpNorm_pullback_le hB hp'
    _ ≤ ENNReal.ofReal Φ.normDinv * ∑ j, eLpNorm (fun x => B x j) p (vol (Fin d)) := by
        gcongr; exact eLpNorm_le_sum_eLpNorm_apply hBc hp
    _ ≤ ENNReal.ofReal Φ.normDinv * ∑ _j : Fin d, ENNReal.ofReal (4 * c1Norm ft) * X := by
        gcongr with j; exact hBj j
    _ = ENNReal.ofReal (4 * d * Φ.normDinv * c1Norm ft) * X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show 4 * (d : ℝ) * Φ.normDinv * c1Norm ft = Φ.normDinv * ((d : ℝ) * (4 * c1Norm ft)) by ring,
          ENNReal.ofReal_mul hN0, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        ring

/-- **Estimate (33), `k = 0`**, in terms of `‖f‖_{C¹}`:
`‖R(f · g(nΦ))‖_{L^p} ≤ 4 d ‖DΨ‖_∞ (1 + d ‖DΨ‖_∞) ‖f‖_{C¹} n⁻¹ ‖g‖_{L^p}`. -/
theorem eLpNorm_bilinearAntidiv_nsmul_le' {f g : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hg : IsPeriodic g) (hgc : Continuous g) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (Φ.bilinearAntidiv f fun y => g ((n : ℝ) • y)) p (vol (Fin d))
      ≤ ENNReal.ofReal (4 * d * Φ.normDinv * ((1 + d * Φ.normDinv) * c1Norm f))
        * ((n : ℝ≥0∞)⁻¹ * eLpNorm g p (vol (Fin d))) := by
  refine (Φ.eLpNorm_bilinearAntidiv_nsmul_le hf hfc hg hgc hp hp' hn).trans ?_
  have h : c1Norm (fun y => f (Φ.invFun y)) ≤ (1 + d * Φ.normDinv) * c1Norm f :=
    Φ.symm.c1Norm_comp_le hf hfc
  have hN0 := Φ.normDinv_nonneg
  gcongr

end SDiff

end Torus
