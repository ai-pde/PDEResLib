import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Resolvent
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.Closed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The generator's spectrum and resolvent (complex scalars)

For a `C₀`-semigroup `T` on a complex Banach space with `‖T t‖ ≤ M e^{ωt}`, every `z` with
`Re z > ω` lies in the resolvent set of the generator `A` (in the sense of
`Toolkit/SpectralTheory`), and

  `R(z) x = ∫₀^∞ e^{−zt} T t x dt`,   `‖R(z)‖ ≤ M/(Re z − ω)`.

For real `z = λ` this is batch 1's `resolventCLM`.

## Main statements

* `integrableOn_complexResolvent`, `mem_resolventSet_generator`, `resolvent_generator_apply`;
* `resolvent_generator_ofReal`: agreement with `resolventCLM`;
* `norm_resolvent_generator_le`;
* `spectrum_generator_subset`: `σ(A) ⊆ {Re z ≤ ω}` (spectral bound ≤ growth bound).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace C0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The complex Laplace transform `∫₀^∞ e^{−zt} T t x dt`. -/
def complexResolvent (T : C0Semigroup ℂ X) (z : ℂ) (x : X) : X :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • T t x

variable {T : C0Semigroup ℂ X} {M ω : ℝ} {z : ℂ}

/-! ### Complex rescaling -/

omit [CompleteSpace X] in
/-- The complex rescaling `t ↦ e^{−zt} T t`, a `C₀`-semigroup with generator `A − z`. -/
def cRescale (T : C0Semigroup ℂ X) (z : ℂ) : C0Semigroup ℂ X where
  toFun s := Complex.exp (-(z * (s : ℂ))) • T s
  map_zero' := by simp
  map_add' s t hs ht := by
    rw [T.map_add hs ht, smul_mul_smul_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  continuousOn_apply' x := by
    have h : ContinuousOn (fun s : ℝ ↦ Complex.exp (-(z * (s : ℂ)))) (Ici 0) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).continuousOn
    exact (h.smul (T.continuousOn_apply x)).congr fun s _ ↦ rfl

omit [CompleteSpace X] in
/-- `T.cRescale z s x` equals `Complex.exp (-(z * (s : ℂ))) • T s x`. -/
theorem cRescale_apply (T : C0Semigroup ℂ X) (z : ℂ) (s : ℝ) (x : X) :
    T.cRescale z s x = Complex.exp (-(z * (s : ℂ))) • T s x := rfl

omit [CompleteSpace X] in
/-- Rescaling the semigroup by a scalar exponential shifts its exponential growth bound. -/
theorem IsBound.cRescale (hT : T.IsBound M ω) (z : ℂ) :
    (T.cRescale z).IsBound M (ω - z.re) := by
  intro t ht
  change ‖Complex.exp (-(z * (t : ℂ))) • T t‖ ≤ _
  rw [norm_smul, Complex.norm_exp]
  have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
  rw [hre]
  calc Real.exp (-(z.re * t)) * ‖T t‖ ≤ Real.exp (-(z.re * t)) * (M * Real.exp (ω * t)) :=
        mul_le_mul_of_nonneg_left (hT t ht) (Real.exp_pos _).le
    _ = M * Real.exp ((ω - z.re) * t) := by
        rw [show (ω - z.re) * t = -(z.re * t) + ω * t by ring, Real.exp_add]; ring

/-- `(fun h : ℝ ↦ Complex.exp (c * (h : ℂ)))` converges to `1` along `𝓝[>] 0`. -/
private theorem cr_cexp_tendsto_one (c : ℂ) :
    Tendsto (fun h : ℝ ↦ Complex.exp (c * (h : ℂ))) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun h : ℝ ↦ Complex.exp (c * (h : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using this

/-- `(fun h : ℝ ↦ h⁻¹ • (Complex.exp (-(z * (h : ℂ))) - 1))` converges to `-z` along `𝓝[>] 0`. -/
private theorem cr_cexp_slope (z : ℂ) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (Complex.exp (-(z * (h : ℂ))) - 1)) (𝓝[>] 0) (𝓝 (-z)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z * (s : ℂ)))) (-z) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul z).neg).cexp
  simpa using hd.tendsto_slope_zero_right

omit [CompleteSpace X] in
/-- The difference quotients of `cRescale` and of `T`. -/
private theorem cr_quot_eq (T : C0Semigroup ℂ X) (z : ℂ) (x : X) (h : ℝ) :
    h⁻¹ • (T.cRescale z h x - x) = Complex.exp (-(z * (h : ℂ))) • (h⁻¹ • (T h x - x)) +
      (h⁻¹ • (Complex.exp (-(z * (h : ℂ))) - 1)) • x := by
  rw [cRescale_apply, smul_assoc, smul_comm (Complex.exp _) h⁻¹, ← smul_add]
  simp [smul_sub, sub_smul, one_smul]

omit [CompleteSpace X] in
/-- If `A x = y`, the generator of `T.cRescale z` sends `x` to `y − z x`. -/
theorem hasGenAt_cRescale {x y : X} (h : T.HasGenAt x y) :
    (T.cRescale z).HasGenAt x (y - z • x) := by
  have h3 := ((cr_cexp_tendsto_one (-z)).smul h).add ((cr_cexp_slope z).smul_const x)
  rw [one_smul, neg_smul, ← sub_eq_add_neg] at h3
  refine h3.congr' (Eventually.of_forall fun r ↦ ?_)
  change _ = r⁻¹ • (T.cRescale z r x - x)
  rw [cr_quot_eq T z x r, neg_mul]

omit [CompleteSpace X] in
/-- If the generator of `T.cRescale z` sends `x` to `u`, then `A x = u + z x`. -/
theorem hasGenAt_of_cRescale {x u : X} (h : (T.cRescale z).HasGenAt x u) :
    T.HasGenAt x (u + z • x) := by
  have h1 := (cr_cexp_tendsto_one z).smul (h.sub ((cr_cexp_slope z).smul_const x))
  rw [one_smul, neg_smul, sub_neg_eq_add] at h1
  refine h1.congr' (Eventually.of_forall fun r ↦ ?_)
  rw [cr_quot_eq T z x r, add_sub_cancel_right, smul_smul, ← Complex.exp_add,
    show z * (r : ℂ) + -(z * (r : ℂ)) = 0 by ring, Complex.exp_zero, one_smul]

omit [CompleteSpace X] in
/-- `T.cRescale z` and `T` have the same generator domain. -/
theorem mem_domain_cRescale_iff {x : X} :
    x ∈ (T.cRescale z).generator.domain ↔ x ∈ T.generator.domain :=
  ⟨fun hx ↦ T.mem_domain_of_hasGenAt
      (hasGenAt_of_cRescale ((T.cRescale z).hasGenAt_generator ⟨x, hx⟩)),
    fun hx ↦ (T.cRescale z).mem_domain_of_hasGenAt
      (hasGenAt_cRescale (T.hasGenAt_generator ⟨x, hx⟩))⟩

omit [CompleteSpace X] in
/-- The generator of `T.cRescale z` is `A − z`. -/
theorem cRescale_generator_apply {x : X} (hx : x ∈ T.generator.domain) :
    (T.cRescale z).generator ⟨x, mem_domain_cRescale_iff.2 hx⟩ =
      T.generator ⟨x, hx⟩ - z • x :=
  (T.cRescale z).generator_eq_of_hasGenAt _ (hasGenAt_cRescale (T.hasGenAt_generator ⟨x, hx⟩))

omit [CompleteSpace X] in
/-- `r • y` equals `((r : ℂ)) • y`. -/
private theorem sb_rsmul (r : ℝ) (y : X) : r • y = ((r : ℂ)) • y :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) r y

/-! ### The Laplace transform through the rotation `e^{−i Im z t} T t` -/

/-- The rotation by the imaginary part. -/
private abbrev sbRot (T : C0Semigroup ℂ X) (b : ℝ) : C0Semigroup ℂ X :=
  T.cRescale ((b : ℂ) * Complex.I)

omit [CompleteSpace X] in
/-- The rotated semigroup satisfies the stated exponential bound. -/
private theorem sbRot_isBound (hT : T.IsBound M ω) (b : ℝ) : (sbRot T b).IsBound M ω := by
  simpa using hT.cRescale ((b : ℂ) * Complex.I)

omit [CompleteSpace X] in
/-- The integrand of the complex resolvent, written with the rotated semigroup. -/
private theorem sb_integrand (t : ℝ) (y : X) :
    Real.exp (-(z.re * t)) • sbRot T z.im t y = Complex.exp (-(z * (t : ℂ))) • T t y := by
  rw [cRescale_apply, sb_rsmul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast
  ring

omit [CompleteSpace X] in
/-- The complex resolvent at `z` is the real resolvent of the rotated semigroup at `re z`. -/
private theorem sb_complexResolvent_eq (y : X) :
    T.complexResolvent z y = (sbRot T z.im).resolvent z.re y := by
  unfold complexResolvent resolvent
  congr 1
  funext t
  exact (sb_integrand t y).symm

omit [CompleteSpace X] in
/-- The integrand of the complex resolvent is integrable for `re z > ω`. -/
theorem integrableOn_complexResolvent (hT : T.IsBound M ω) (hz : ω < z.re) (x : X) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • T t x) (Ioi 0) := by
  have h := integrableOn_resolvent (sbRot_isBound hT z.im) hz x
  exact h.congr_fun (fun t _ ↦ sb_integrand t x) measurableSet_Ioi

/-- The semigroup bound gives a resolvent at the indicated spectral parameter. -/
private theorem sb_hasResolventAt (hT : T.IsBound M ω) (hz : ω < z.re) :
    Spectral.HasResolventAt T.generator z
      ((sbRot T z.im).resolventCLM (sbRot_isBound hT z.im) hz) := by
  set U := sbRot T z.im with hU
  have hUb := sbRot_isBound hT z.im
  have hzs : z - (z.im : ℂ) * Complex.I = (z.re : ℂ) := by
    apply Complex.ext <;> simp
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have hm := U.resolvent_mem_domain hUb hz y
    have hm' : U.resolvent z.re y ∈ T.generator.domain := mem_domain_cRescale_iff.1 hm
    have hgen : U.generator ⟨_, hm⟩ = _ :=
      cRescale_generator_apply (z := (z.im : ℂ) * Complex.I) hm'
    have hspec := U.smul_sub_generator_resolvent hUb hz y
    rw [sb_rsmul, ← hzs] at hspec
    refine ⟨hm', ?_⟩
    change z • U.resolvent z.re y - T.generator ⟨U.resolvent z.re y, hm'⟩ = y
    linear_combination (norm := module) hspec + hgen
  · have hxU : (x : X) ∈ U.generator.domain := mem_domain_cRescale_iff.2 x.property
    have hgen : U.generator ⟨x, hxU⟩ = T.generator x - _ :=
      cRescale_generator_apply (z := (z.im : ℂ) * Complex.I) x.property
    have hspec := U.resolvent_smul_sub_generator hUb hz ⟨x, hxU⟩
    rw [hgen, sb_rsmul, ← hzs] at hspec
    change U.resolvent z.re (z • (x : X) - T.generator x) = x
    convert hspec using 2
    module

/-- If `T.IsBound M ω` and `ω < z.re`, then `z` belongs to `Spectral.resolventSet T.generator`. -/
theorem mem_resolventSet_generator (hT : T.IsBound M ω) (hz : ω < z.re) :
    z ∈ Spectral.resolventSet T.generator :=
  ⟨_, sb_hasResolventAt hT hz⟩

/-- The spectral resolvent of the generator is the Laplace transform of the semigroup. -/
theorem resolvent_generator_apply (hT : T.IsBound M ω) (hz : ω < z.re) (x : X) :
    Spectral.resolvent T.generator z x = T.complexResolvent z x := by
  rw [(sb_hasResolventAt hT hz).resolvent_eq, resolventCLM_apply, sb_complexResolvent_eq]

/-- At real points the spectral resolvent is the resolvent of the semigroup. -/
theorem resolvent_generator_ofReal (hT : T.IsBound M ω) {lam : ℝ} (hlam : ω < lam) :
    Spectral.resolvent T.generator (lam : ℂ) = T.resolventCLM hT hlam := by
  have hz : ω < (lam : ℂ).re := by simpa using hlam
  ext x
  rw [resolvent_generator_apply hT hz, resolventCLM_apply]
  unfold complexResolvent resolvent
  simp [sb_rsmul, Complex.ofReal_exp]

/-- If `T.IsBound M ω` and `ω < z.re`, then the norm of `Spectral.resolvent T.generator z` is
bounded above by `M / (z.re - ω)`. -/
theorem norm_resolvent_generator_le (hT : T.IsBound M ω) (hz : ω < z.re) :
    ‖Spectral.resolvent T.generator z‖ ≤ M / (z.re - ω) := by
  rw [(sb_hasResolventAt hT hz).resolvent_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hT.nonneg (sub_pos.2 hz).le) fun x ↦ ?_
  simpa using norm_resolvent_le (sbRot_isBound hT z.im) hz x

/-- The spectral bound is at most the growth bound: `σ(A) ⊆ {Re z ≤ ω}`. -/
theorem spectrum_generator_subset (hT : T.IsBound M ω) :
    Spectral.spectrum T.generator ⊆ {z : ℂ | z.re ≤ ω} := by
  intro w hw
  by_contra h
  exact hw (mem_resolventSet_generator hT (not_le.1 h))

end C0Semigroup
