import PDEResLib.ConvexIntegration.Diffeo.Integral
import PDEResLib.ConvexIntegration.Torus.Integration

/-!
# Pullback of vector fields and the divergence identity (Lemma 3.2)

For `Φ : SDiff ι` with inverse `Ψ` the **pullback** of a vector field `G` is

  `Φ^* G (x) = (DΦ(x))⁻¹ G(Φ x) = DΨ(Φ x) G(Φ x)`

(`SDiff.pullback`; we use `(DΦ(x))⁻¹ = DΨ(Φ x)`, `SDiff.fderiv_invFun_comp_fderiv`, so no matrix
inverses appear). This is the field `(DΦ)⁻¹ G(Φ)` of Lemma 3.2 of Modena–Székelyhidi (2019), and
the Mikado fields of their perturbation (55) are pulled back in exactly this way.

* `SDiff.fderiv_apply_pullback`: `Df(x)[Φ^* G (x)] = D(f ∘ Ψ)(Φ x)[G(Φ x)]`, the chain-rule identity
  behind everything;
* `SDiff.isPeriodic_pullback`, `SDiff.contDiff_pullback`, `SDiff.pullback_refl`;
* `SDiff.norm_pullback_le`, `SDiff.eLpNorm_pullback_le`: `‖Φ^* G‖_{L^p} ≤ ‖DΨ‖_{C⁰} ‖G‖_{L^p}`;
* `SDiff.integral_mul_div_pullback`: the weak form `∫ f div(Φ^* G) = ∫ f (div G) ∘ Φ`;
* `SDiff.div_pullback` (**Lemma 3.2**): `div (Φ^* G) = (div G) ∘ Φ` for smooth periodic `G`. In
  particular pullbacks of divergence-free fields are divergence free.

The proof of Lemma 3.2 is the paper's: test against a smooth periodic `f`, use the chain-rule
identity and the change of variables of `Diffeo/Integral.lean`, then integrate by parts with the
library's `Torus.integral_mul_div`. To pass from the weak to the pointwise identity we test with
the difference itself (`eq_zero_of_integral_mul_self_eq_zero`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Pointwise

namespace Torus

/-- `Df(x)[v] = Σᵢ vᵢ ∂ᵢ f(x)`. -/
theorem fderiv_apply_eq_sum_pd {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (x v : ι → ℝ) : fderiv ℝ f x v = ∑ i, v i * pd i f x := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, pd_apply]

/-- A continuous periodic function with `∫_{𝕋} h² = 0` vanishes identically. -/
theorem eq_zero_of_integral_mul_self_eq_zero {ι : Type*} [Fintype ι] {h : (ι → ℝ) → ℝ}
    (hp : IsPeriodic h) (hc : Continuous h) (H : ∫ x, h x * h x ∂(vol ι) = 0) : h = 0 := by
  have hint : Integrable (fun x => h x * h x) (vol ι) := integrable_vol_of_continuous (hc.mul hc)
  have hae : (fun x => h x * h x) =ᵐ[vol ι] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (h x)) hint).1 H
  set t : Set (ι → ℝ) := {x | h x ≠ 0} with ht
  have htopen : IsOpen t := isOpen_ne_fun hc continuous_const
  have h1 : vol ι t = 0 := by
    have := ae_iff.1 hae
    have e : {x | ¬ (fun x => h x * h x) x = (0 : (ι → ℝ) → ℝ) x} = t := by
      ext x; simp [ht]
    rwa [e] at this
  rw [Measure.restrict_apply htopen.measurableSet] at h1
  have hinv : ∀ z : lattice ι, z +ᵥ t = t := fun z => by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [ht, hp.lattice_vadd]
  have h2 := isAddFundamentalDomain_cube.measure_zero_of_invariant t hinv h1
  have h3 : t = ∅ := (htopen.measure_eq_zero_iff volume).1 h2
  funext x
  by_contra hx
  have : x ∈ t := hx
  rw [h3] at this
  exact this

namespace SDiff

variable {ι : Type*} [Fintype ι] (Φ : SDiff ι)

/-- The pullback `Φ^* G (x) = DΨ(Φ x) G(Φ x) = (DΦ(x))⁻¹ G(Φ x)`. -/
noncomputable def pullback (G : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fderiv ℝ Φ.invFun (Φ x) (G (Φ x))

/-- `Φ.pullback G x` equals `fderiv ℝ Φ.invFun (Φ x) (G (Φ x))`. -/
theorem pullback_apply (G : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    Φ.pullback G x = fderiv ℝ Φ.invFun (Φ x) (G (Φ x)) := rfl

/-- `DΦ(x) (Φ^* G (x)) = G(Φ x)`: the pullback is the inverse of the push-forward. -/
theorem fderiv_apply_pullback_self (G : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    fderiv ℝ Φ x (Φ.pullback G x) = G (Φ x) := by
  have := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => L (G (Φ x)))
    (Φ.fderiv_comp_fderiv_invFun (Φ x))
  simpa [pullback] using this

/-- Pulling back by the identity does nothing. -/
@[simp] theorem pullback_refl (G : (ι → ℝ) → ι → ℝ) : (SDiff.refl ι).pullback G = G := by
  funext x
  simp [pullback, SDiff.refl]

/-- **The chain-rule identity**: `Df(x)[Φ^* G (x)] = D(f ∘ Ψ)(Φ x)[G(Φ x)]`. -/
theorem fderiv_apply_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → E} (hf : Differentiable ℝ f) (G : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    fderiv ℝ f x (Φ.pullback G x) = fderiv ℝ (fun y => f (Φ.invFun y)) (Φ x) (G (Φ x)) := by
  have h : fderiv ℝ (fun y => f (Φ.invFun y)) (Φ x)
      = (fderiv ℝ f (Φ.invFun (Φ x))).comp (fderiv ℝ Φ.invFun (Φ x)) :=
    fderiv_comp (Φ x) (hf _) (Φ.differentiable_invFun (Φ x))
  rw [h, Φ.invFun_apply]
  rfl

/-- If `G` is periodic, then `Φ.pullback G` is periodic. -/
theorem isPeriodic_pullback {G : (ι → ℝ) → ι → ℝ} (hG : IsPeriodic G) :
    IsPeriodic (Φ.pullback G) := fun m x => by
  simp only [pullback, Φ.apply_add_latticePt, hG m]
  rw [show fderiv ℝ Φ.invFun (Φ x + latticePt m) = fderiv ℝ Φ.invFun (Φ x) from
    Φ.symm.isPeriodic_fderiv m (Φ x)]

/-- The Fréchet derivative of `Φ.invFun` is smooth. -/
theorem contDiff_fderiv_invFun : ContDiff ℝ ∞ (fderiv ℝ Φ.invFun) :=
  Φ.contDiff_invFun.fderiv_right (by simp)

/-- If `G` is of differentiability order `k`, then `Φ.pullback G` is of differentiability order
`k`. -/
theorem contDiff_pullback {k : ℕ} {G : (ι → ℝ) → ι → ℝ} (hG : ContDiff ℝ k G) :
    ContDiff ℝ k (Φ.pullback G) :=
  ((Φ.contDiff_fderiv_invFun.of_le (by exact_mod_cast le_top)).comp
    (Φ.contDiff.of_le (by exact_mod_cast le_top))).clm_apply
    (hG.comp (Φ.contDiff.of_le (by exact_mod_cast le_top)))

/-- If `G` is smooth, then `Φ.pullback G` is smooth. -/
theorem contDiff_pullback_smooth {G : (ι → ℝ) → ι → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (Φ.pullback G) :=
  (Φ.contDiff_fderiv_invFun.comp Φ.contDiff).clm_apply (hG.comp Φ.contDiff)

/-- `‖D²Ψ‖_{C⁰}`. -/
noncomputable def normD2inv : ℝ := supNorm (fderiv ℝ (fderiv ℝ Φ.invFun))

/-- `Φ.normD2inv` is nonnegative. -/
theorem normD2inv_nonneg : 0 ≤ Φ.normD2inv := supNorm_nonneg _

/-- The norm of `fderiv ℝ (fderiv ℝ Φ.invFun) y` is bounded above by `Φ.normD2inv`. -/
theorem norm_fderiv_fderiv_invFun_le (y : ι → ℝ) :
    ‖fderiv ℝ (fderiv ℝ Φ.invFun) y‖ ≤ Φ.normD2inv :=
  Φ.symm.isPeriodic_fderiv.fderiv.norm_le_supNorm
    (Φ.contDiff_fderiv_invFun.continuous_fderiv (by simp)) y

/-- If `G` is continuous, then `Φ.pullback G` is continuous. -/
theorem continuous_pullback {G : (ι → ℝ) → ι → ℝ} (hG : Continuous G) :
    Continuous (Φ.pullback G) :=
  (Φ.contDiff_fderiv_invFun.continuous.comp Φ.continuous).clm_apply (hG.comp Φ.continuous)

/-- `|Φ^* G (x)| ≤ ‖DΨ‖_{C⁰} |G(Φ x)|`. -/
theorem norm_pullback_le (G : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    ‖Φ.pullback G x‖ ≤ Φ.normDinv * ‖G (Φ x)‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (Φ.norm_fderiv_invFun_le _) (norm_nonneg _))

/-- `‖Φ^* G‖_{L^p} ≤ ‖DΨ‖_{C⁰} ‖G‖_{L^p}` for periodic `G`, `p < ∞`. -/
theorem eLpNorm_pullback_le {G : (ι → ℝ) → ι → ℝ} (hG : IsPeriodic G) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    PDEResLib.eLpNormWithoutMeasurability (Φ.pullback G) p (vol ι) ≤
      ENNReal.ofReal Φ.normDinv * PDEResLib.eLpNormWithoutMeasurability G p (vol ι) := by
  have h := PDEResLib.eLpNormWithoutMeasurability_le_mul_of_ae_le_mul (μ := vol ι) (p := p)
    (Eventually.of_forall fun x => Φ.norm_pullback_le G x)
  rwa [Φ.eLpNorm_comp hG hp] at h

/-- The pullback estimate using the Mathlib seminorm of a continuous periodic field. -/
theorem eLpNorm_pullback_le_of_continuous {G : (ι → ℝ) → ι → ℝ} (hG : IsPeriodic G)
    (hc : Continuous G) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (Φ.pullback G) p (vol ι) ≤ ENNReal.ofReal Φ.normDinv * eLpNorm G p (vol ι) := by
  simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hc.aestronglyMeasurable,
    PDEResLib.eLpNormWithoutMeasurability_eq (Φ.continuous_pullback hc).aestronglyMeasurable] using
    Φ.eLpNorm_pullback_le hG hp

/-! ### The divergence of a pullback -/

section divergence

variable {n : ℕ} (Φ : SDiff (Fin (n + 1)))

/-- `Σᵢ ∂ᵢ f(x) (Φ^* G)ᵢ(x) = (Σⱼ ∂ⱼ(f ∘ Ψ) Gⱼ)(Φ x)`. -/
theorem sum_pd_mul_pullback {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (G : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    ∑ i, pd i f x * Φ.pullback G x i
      = ∑ j, pd j (fun y => f (Φ.invFun y)) (Φ x) * G (Φ x) j := by
  have h := Φ.fderiv_apply_pullback hf G x
  rw [fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd] at h
  simp only [mul_comm (pd _ _ _)] at h ⊢
  exact h

/-- **Weak form of Lemma 3.2**: `∫ f div(Φ^* G) = ∫ f (div G) ∘ Φ` for `C¹` periodic `f`, `G`. -/
theorem integral_mul_div_pullback {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) {G : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hG : IsPeriodic G)
    (hGc : ContDiff ℝ 1 G) :
    ∫ x, f x * div (Φ.pullback G) x ∂(vol (Fin (n + 1)))
      = ∫ x, f x * div G (Φ x) ∂(vol (Fin (n + 1))) := by
  set ft : (Fin (n + 1) → ℝ) → ℝ := fun y => f (Φ.invFun y) with hft
  have hftp : IsPeriodic ft := Φ.symm.isPeriodic_comp hf
  have hftc : ContDiff ℝ 1 ft := hfc.comp (Φ.contDiff_invFun.of_le (by exact_mod_cast le_top))
  have hHc : ContDiff ℝ 1 (Φ.pullback G) := by exact_mod_cast Φ.contDiff_pullback (k := 1) hGc
  set K : (Fin (n + 1) → ℝ) → ℝ := fun y => ∑ j, pd j ft y * G y j with hK
  have hKp : IsPeriodic K :=
    IsPeriodic.sum Finset.univ fun j _ => (hftp.pd j).mul (hG.apply j)
  -- the left side
  have hL : ∫ x, f x * div (Φ.pullback G) x ∂(vol (Fin (n + 1)))
      = - ∫ y, K y ∂(vol (Fin (n + 1))) := by
    rw [integral_mul_div hfc hHc hf (Φ.isPeriodic_pullback hG), ← Φ.integral_comp hKp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact Φ.sum_pd_mul_pullback (hfc.differentiable one_ne_zero) G x
  -- the right side
  have hR : ∫ x, f x * div G (Φ x) ∂(vol (Fin (n + 1)))
      = ∫ y, ft y * div G y ∂(vol (Fin (n + 1))) := by
    have h := Φ.integral_comp (hftp.mul hG.div)
    simpa [hft] using h
  rw [hL, hR, integral_mul_div hftc hGc hftp hG]

/-- **Lemma 3.2**: `div (Φ^* G) = (div G) ∘ Φ` for smooth periodic `G`. -/
theorem div_pullback {G : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hG : IsPeriodic G)
    (hGc : ContDiff ℝ ∞ G) : div (Φ.pullback G) = fun x => div G (Φ x) := by
  set h : (Fin (n + 1) → ℝ) → ℝ := fun x => div (Φ.pullback G) x - div G (Φ x) with hh
  have hHs : ContDiff ℝ ∞ (Φ.pullback G) := Φ.contDiff_pullback_smooth hGc
  have hhc : ContDiff ℝ ∞ h := (contDiff_div_smooth hHs).sub ((contDiff_div_smooth hGc).comp Φ.contDiff)
  have hhp : IsPeriodic h := (Φ.isPeriodic_pullback hG).div.sub (Φ.isPeriodic_comp hG.div)
  have hhc1 : ContDiff ℝ 1 h := hhc.of_le (by exact_mod_cast le_top)
  have hGc1 : ContDiff ℝ 1 G := hGc.of_le (by exact_mod_cast le_top)
  have hHc1 : ContDiff ℝ 1 (Φ.pullback G) := hHs.of_le (by exact_mod_cast le_top)
  have i1 : Integrable (fun x => h x * div (Φ.pullback G) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (hhc.continuous.mul (continuous_div hHc1))
  have i2 : Integrable (fun x => h x * div G (Φ x)) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (hhc.continuous.mul ((continuous_div hGc1).comp Φ.continuous))
  have H : ∫ x, h x * h x ∂(vol (Fin (n + 1))) = 0 := by
    have e : (fun x => h x * h x)
        = fun x => h x * div (Φ.pullback G) x - h x * div G (Φ x) := by
      funext x; simp only [hh]; ring
    rw [e, integral_sub i1 i2, Φ.integral_mul_div_pullback hhp hhc1 hG hGc1, sub_self]
  have h0 := eq_zero_of_integral_mul_self_eq_zero hhp hhc.continuous H
  funext x
  have := congrFun h0 x
  simp only [hh, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- Pullbacks of divergence-free fields are divergence free. -/
theorem div_pullback_eq_zero {G : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hG : IsPeriodic G)
    (hGc : ContDiff ℝ ∞ G) (hdiv : div G = 0) : div (Φ.pullback G) = 0 := by
  rw [Φ.div_pullback hG hGc, hdiv]
  rfl

end divergence

end SDiff

end Torus
