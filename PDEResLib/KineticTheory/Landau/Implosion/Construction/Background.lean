import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Holder
import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95Base
import PDEResLib.KineticTheory.Landau.Implosion.MicroCollision

/-!
# Construction (BCGJVY §9.3): the background and the positive micro-perturbation

`stdCutoff`, `stdBackground`; `FmRaw`, `FmPos` ((9.15)) and their regularity, micro and rotation
properties; the micro projection is idempotent; the explicit form of `F_{m,pos}`; Schwartz
functions in `V` and velocity moments.
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket)
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-! ### The background -/

/-- The far-field cutoff `χ(X) = ψ((4 − |X|²)/3)`: smooth, radial, `χ = 1` on `B₁`, `χ = 0` off
`B₂` (BCGJVY §2.2.2). -/
def stdCutoff (X : Vel 3) : ℝ := Real.smoothTransition ((4 - ‖X‖ ^ 2) / 3)

/-- `stdCutoff` is smooth. -/
theorem contDiff_stdCutoff : ContDiff ℝ ∞ stdCutoff := by
  have h1 : ContDiff ℝ ∞ fun X : Vel 3 => (4 - ‖X‖ ^ 2) / 3 :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp h1

/-- **The background** of BCGJVY §2.2 for the profile `P`, with `R₀ = 1`. -/
def stdBackground (P : ImplodingProfile) : Background where
  P := P
  χ := stdCutoff
  contDiff_χ := contDiff_stdCutoff
  χ_radial := fun X Y h => by simp only [stdCutoff, h]
  χ_nonneg := fun X => Real.smoothTransition.nonneg _
  χ_le_one := fun X => Real.smoothTransition.le_one _
  χ_eq_one := fun X hX => Real.smoothTransition.one_of_one_le (by
    have : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    linarith)
  χ_eq_zero := fun X hX => Real.smoothTransition.zero_of_nonpos (by
    have : 4 ≤ ‖X‖ ^ 2 := by nlinarith [norm_nonneg X]
    linarith)
  R0 := 1
  one_le_R0 := le_rfl

/-- `(stdBackground P).r` equals `P.r`. -/
@[simp] theorem stdBackground_r (P : ImplodingProfile) : (stdBackground P).r = P.r := rfl

/-- The background at the chosen scale satisfies the sibling-background conditions. -/
theorem sibling_atScale (B : Background) (Q : CollisionOperator) {δ : ℝ}
    (h : 1 ≤ δ ^ (-ellR Q.γ B.r)) : B.Sibling (B.atScale Q δ h) := ⟨rfl, rfl⟩

/-- `√3 < γ` gives `0 ≤ γ`. -/
theorem nonneg_of_sqrt3_lt {γ : ℝ} (h : √3 < γ) : 0 ≤ γ := le_trans (Real.sqrt_nonneg 3) h.le

/-! ### The positive micro-perturbation (9.15) -/

/-- The raw positive profile `⟨X⟩^{−l} C̄_s^{−3/2} µ(V̊)^{1/4}` at `s = 0` (BCGJVY (9.15a) with
`µ(V̊)^{1/4}` in place of `⟨V̊⟩^{−2}`, see the module docstring). -/
def FmRaw (B' : Background) (l : ℝ) : PhaseFn := fun X V =>
  bracket X ^ (-l) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * mu (B'.Vring 0 X V) ^ (1 / 4 : ℝ)

/-- `F_{m,pos} = P_m F_raw` (the constants `c₁, c₂` of (9.15b) are the coefficients of `Φ₀, Φ₄`
removed by `P_m`; the momentum coefficients vanish by symmetry). -/
def FmPos (B' : Background) (l : ℝ) : PhaseFn := B'.projMicro 0 (FmRaw B' l)

/-- `P_m` commutes with constant multiples. -/
theorem projMicro_smul (B' : Background) (s c : ℝ) (g : PhaseFn) :
    B'.projMicro s (c • g) = c • B'.projMicro s g := by
  funext X V
  simp only [Background.projMicro, Background.projMacro, pairV, Pi.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul, Finset.mul_sum, mul_sub]

/-- If `g` is rotation invariant, then `c • g` is rotation invariant. -/
theorem isRotInvariant_smul {g : PhaseFn} (hg : IsRotInvariant g) (c : ℝ) :
    IsRotInvariant (c • g) := fun R X V => by simp only [Pi.smul_apply, hg R X V]

/-- `pdX i` preserves scalar multiplication. -/
theorem pdX_smul (i : Fin 3) (c : ℝ) (g : PhaseFn) : pdX i (c • g) = c • pdX i g := by
  funext X V
  simp only [pdX, Pi.smul_apply, smul_eq_mul]
  rw [show (fun Y => c * g Y V) = c • (fun Y => g Y V) from rfl, fderiv_const_smul_field]
  rfl

/-- `pdV i` preserves scalar multiplication. -/
theorem pdV_smul (i : Fin 3) (c : ℝ) (g : PhaseFn) : pdV i (c • g) = c • pdV i g := by
  funext X V
  simp only [pdV, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_const_smul_field]
  rfl

/-- If `∀ (c : ℝ) g, D (c • g) = c • D g`, then `D^[n] (c • g)` equals `c • D^[n] g`. -/
theorem iterate_smul {D : PhaseFn → PhaseFn} (hD : ∀ (c : ℝ) g, D (c • g) = c • D g) (n : ℕ)
    (c : ℝ) (g : PhaseFn) : D^[n] (c • g) = c • D^[n] g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, ih]

/-- `pdXV α β` preserves scalar multiplication. -/
theorem pdXV_smul (α β : MI) (c : ℝ) (g : PhaseFn) : pdXV α β (c • g) = c • pdXV α β g := by
  simp only [pdXV, iterate_smul (pdX_smul _) , iterate_smul (pdV_smul _)]

/-- Phase regularity is preserved by constant multiples. -/
theorem IsPhaseRegular.const_smul {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (c : ℝ) :
    IsPhaseRegular η (c • g) := by
  refine ⟨?_, fun α β m => ?_⟩
  · have : (fun p : Vel 3 × Vel 3 => (c • g) p.1 p.2) =
        fun p => c • (fun p : Vel 3 × Vel 3 => g p.1 p.2) p := rfl
    rw [this]
    exact hg.1.const_smul c
  · have h := hg.2 α β m
    rw [pdXV_smul]
    have heq : ∀ (X : Vel 3) (V : Vel 3), ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) *
        bracket V ^ m *
        (c • pdXV α β g) X V ^ 2) = ENNReal.ofReal (c ^ 2) *
          ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m * pdXV α β g X V ^ 2) := by
      intro X V
      rw [← ENNReal.ofReal_mul (sq_nonneg c)]
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- `B'.Dab Wt s α β` preserves scalar multiplication. -/
theorem Dab_smul (B' : Background) (Wt : SpatialWeight) (s : ℝ) (α β : MI) (c : ℝ)
    (g : PhaseFn) :
    B'.Dab Wt s α β (c • g) = c • B'.Dab Wt s α β g := by
  funext X V
  simp only [Background.Dab, pdXV_smul, Pi.smul_apply, smul_eq_mul]
  ring
/-- `YNormSq η (c • f)` equals `ENNReal.ofReal (c ^ 2) * YNormSq η f`. -/
theorem YNormSq_smul (η c : ℝ) (f : PhaseFn) :
    YNormSq η (c • f) = ENNReal.ofReal (c ^ 2) * YNormSq η f := by
  unfold YNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun X => ?_
  have : ∫⁻ V, ENNReal.ofReal ((c • f) X V ^ 2) =
      ENNReal.ofReal (c ^ 2) * ∫⁻ V, ENNReal.ofReal (f X V ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring_nf
  rw [this]; ring
/-- `B'.YkNormSq Wt s ν k η (c • g)` equals `ENNReal.ofReal (c ^ 2) * B'.YkNormSq Wt s ν k η g`.
-/
theorem YkNormSq_smul (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) (η c : ℝ)
    (g : PhaseFn) :
    B'.YkNormSq Wt s ν k η (c • g) = ENNReal.ofReal (c ^ 2) * B'.YkNormSq Wt s ν k η g := by
  unfold Background.YkNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Dab_smul, YNormSq_smul]; ring
/-- If `η ≤ η'`, then `B'.YkNormSq Wt s ν k η g` is bounded above by `B'.YkNormSq Wt s ν k η' g`.
-/
theorem YkNormSq_mono_eta (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) {η η' : ℝ}
    (h : η ≤ η') (g : PhaseFn) : B'.YkNormSq Wt s ν k η g ≤ B'.YkNormSq Wt s ν k η' g := by
  unfold Background.YkNormSq YNormSq
  refine Finset.sum_le_sum fun p _ => mul_le_mul_right (lintegral_mono fun X => ?_) _
  have h1 : 1 ≤ bracket X := by unfold bracket; rw [Real.one_le_sqrt]; nlinarith [norm_nonneg X]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1 h)) _

/-! ### The micro projection is idempotent -/

/-- `⟨P_m g, Φⱼ⟩_V = 0` for every `g` (no integrability needed: if `g Φⱼ ∉ L¹`, both the
coefficient `⟨g, Φⱼ⟩` and `⟨P_m g, Φⱼ⟩` vanish by convention). -/
theorem pairV_projMicro_basis (B' : Background) (s : ℝ) (g : PhaseFn) (X : Vel 3) (j : Fin 5) :
    pairV (B'.projMicro s g X) (B'.basis j s X) = 0 := by
  set c : Fin 5 → ℝ := fun i => pairV (g X) (B'.basis i s X) with hc
  have hsum : Integrable (fun V => (∑ i, c i * B'.basis i s X V) * B'.basis j s X V) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun i _ => (B'.integrable_basis_mul i j s X).const_mul _
  have hsb : ∫ V, (∑ i, c i * B'.basis i s X V) * B'.basis j s X V = c j :=
    B'.pairV_sum_basis c s X j
  have hfun : B'.projMicro s g X = fun V => g X V - ∑ i, c i * B'.basis i s X V := rfl
  rw [hfun]
  unfold pairV
  simp_rw [sub_mul]
  by_cases hint : Integrable (fun V => g X V * B'.basis j s X V)
  · rw [integral_sub hint hsum, hsb]
    show pairV (g X) (B'.basis j s X) - c j = 0
    simp [hc]
  · have hcj : c j = 0 := integral_undef hint
    refine integral_undef fun h => hint ?_
    refine (h.add hsum).congr (Eventually.of_forall fun V => ?_)
    simp

/-- `P_M P_m = 0`. -/
theorem projMacro_projMicro (B' : Background) (s : ℝ) (g : PhaseFn) :
    B'.projMacro s (B'.projMicro s g) = 0 := by
  funext X V
  simp [Background.projMacro, pairV_projMicro_basis]

/-- `P_m² = P_m`. -/
theorem projMicro_projMicro (B' : Background) (s : ℝ) (g : PhaseFn) :
    B'.projMicro s (B'.projMicro s g) = B'.projMicro s g := by
  funext X V
  show B'.projMicro s g X V - B'.projMacro s (B'.projMicro s g) X V = _
  rw [projMacro_projMicro]
  simp

/-! ### The explicit form of `F_{m,pos}` -/

/-- `M₁^{1/2} = C̄_s^{−3/2} µ(V̊)^{1/2}`. -/
theorem sqrt_M1_eq (B' : Background) (s : ℝ) (X V : Vel 3) :
    √(B'.M1 s X V) = B'.Cs s X ^ (-(3 / 2 : ℝ)) * √(mu (B'.Vring s X V)) := by
  have hC := B'.Cs_pos s X
  rw [B'.M1_eq_mu, Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hC.le,
    ← Real.rpow_mul hC.le]
  norm_num

/-- The change of variables `V = Ū + C̄_s W`: `∫ h(V̊) dV = C̄_s³ ∫ h`. -/
theorem integral_comp_Vring (B' : Background) (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) :
    ∫ V, h (B'.Vring s X V) = B'.Cs s X ^ 3 * ∫ W, h W := by
  unfold Background.Vring
  rw [integral_sub_right_eq_self (fun V => h ((B'.Cs s X)⁻¹ • V)) (B'.Ubar X),
    Measure.integral_comp_inv_smul_of_nonneg volume h (B'.Cs_pos s X).le]
  simp [finrank_euclideanSpace]

/-- The coefficients `Aᵢ = ∫ µ^{1/4} Φᵢ^µ` of the macro part of `µ^{1/4}`. -/
def Apos (i : Fin 5) : ℝ := ∫ W, mu W ^ (1 / 4 : ℝ) * refBasis i W

/-- The profile `G = P_m^µ µ^{1/4} = µ^{1/4} − Σᵢ Aᵢ Φᵢ^µ`. -/
def Gpos (W : Vel 3) : ℝ := mu W ^ (1 / 4 : ℝ) - ∑ i, Apos i * refBasis i W

/-- `⟨F_raw, Φᵢ⟩_V = ⟨X⟩^{−l} Aᵢ`. -/
theorem pairV_FmRaw_basis (B' : Background) (l : ℝ) (X : Vel 3) (i : Fin 5) :
    pairV (FmRaw B' l X) (B'.basis i 0 X) = bracket X ^ (-l) * Apos i := by
  have hC := B'.Cs_pos 0 X
  have h : ∀ V, FmRaw B' l X V * B'.basis i 0 X V = bracket X ^ (-l) * (B'.Cs 0 X ^ 3)⁻¹ *
      (mu (B'.Vring 0 X V) ^ (1 / 4 : ℝ) * refBasis i (B'.Vring 0 X V)) := by
    intro V
    rw [Implosion.SymCalcT.basis_eq_rpow, FmRaw]
    have : B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) = (B'.Cs 0 X ^ 3)⁻¹ := by
      rw [← Real.rpow_add hC, ← Real.rpow_natCast, ← Real.rpow_neg hC.le]; norm_num
    linear_combination (bracket X ^ (-l) * mu (B'.Vring 0 X V) ^ (1 / 4 : ℝ) *
      refBasis i (B'.Vring 0 X V)) * this
  unfold pairV
  simp_rw [h]
  rw [integral_const_mul, integral_comp_Vring (h := fun W => mu W ^ (1 / 4 : ℝ) * refBasis i W),
    Apos]
  field_simp

/-- **The explicit form of `F_{m,pos}`**: `F_{m,pos} = ⟨X⟩^{−l} C̄_s^{−3/2} G(V̊)`. -/
theorem FmPos_eq (B' : Background) (l : ℝ) (X V : Vel 3) :
    FmPos B' l X V = bracket X ^ (-l) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * Gpos (B'.Vring 0 X V) := by
  simp only [FmPos, Background.projMicro, Background.projMacro, pairV_FmRaw_basis,
    Implosion.SymCalcT.basis_eq_rpow, FmRaw, Gpos, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `µ` is rotation invariant. -/
theorem mu_rot (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (W : Vel 3) : mu (R W) = mu W := by
  simp [mu, maxwellian]

/-- The odd moments `A₁ = A₂ = A₃ = 0`. -/
theorem Apos_odd (i : Fin 5) (hi : i ≠ 0) (hi4 : i ≠ 4) : Apos i = 0 := by
  have hodd : ∀ W, mu (-W) ^ (1 / 4 : ℝ) * refBasis i (-W) =
      -(mu W ^ (1 / 4 : ℝ) * refBasis i W) := by
    intro W
    have hm : mu (-W) = mu W := by simp [mu, maxwellian]
    fin_cases i <;> simp_all [refBasis, refPoly]
  have h := integral_neg_eq_self (fun W => mu W ^ (1 / 4 : ℝ) * refBasis i W) volume
  simp_rw [hodd, integral_neg] at h
  unfold Apos
  linarith

/-- `G` is rotation invariant. -/
theorem Gpos_rot (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (W : Vel 3) : Gpos (R W) = Gpos W := by
  have h1 : Apos 1 = 0 := Apos_odd 1 (by decide) (by decide)
  have h2 : Apos 2 = 0 := Apos_odd 2 (by decide) (by decide)
  have h3 : Apos 3 = 0 := Apos_odd 3 (by decide) (by decide)
  simp [Gpos, Fin.sum_univ_five, h1, h2, h3, refBasis, refPoly, mu_rot]

/-- `Ū(RX) = R Ū(X)`. -/
theorem Ubar_rot (B' : Background) (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (X : Vel 3) :
    B'.Ubar (R X) = R (B'.Ubar X) := by
  simp [Background.Ubar, ImplodingProfile.vel, velField, map_smul]

/-- `C̄_s(RX) = C̄_s(X)`. -/
theorem Cs_rot (B' : Background) (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (s : ℝ) (X : Vel 3) :
    B'.Cs s (R X) = B'.Cs s X := by
  have h : B'.χ ((B'.Rs s)⁻¹ • R X) = B'.χ ((B'.Rs s)⁻¹ • X) :=
    B'.χ_radial _ _ (by simp [norm_smul])
  simp [Background.Cs, soundField, h]

/-- `V̊(RX, RV) = R V̊(X, V)`. -/
theorem Vring_rot (B' : Background) (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (s : ℝ) (X V : Vel 3) :
    B'.Vring s (R X) (R V) = R (B'.Vring s X V) := by
  simp [Background.Vring, Cs_rot, Ubar_rot, map_smul, map_sub]

/-! ### Schwartz functions in `V` and velocity moments -/

/-- If `∀ i ∈ s, IsSchwartzFn (f i)`, then `(fun w => ∑ i ∈ s, f i w)` is a Schwartz function. -/
theorem isSchwartzFn_sum' {ι : Type*} (s : Finset ι) {f : ι → Vel 3 → ℝ}
    (hf : ∀ i ∈ s, IsSchwartzFn (f i)) : IsSchwartzFn (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by funext w; simp⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Background.FMAux.isSchwartzFn_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Multiplication by a function of temperate growth preserves Schwartz functions. -/
theorem isSchwartzFn_tg_mul {p : Vel 3 → ℝ} (hp : p.HasTemperateGrowth) {h : Vel 3 → ℝ}
    (hh : IsSchwartzFn h) : IsSchwartzFn (fun w => p w * h w) := by
  obtain ⟨ψ, rfl⟩ := hh
  refine ⟨SchwartzMap.smulLeftCLM ℝ p ψ, ?_⟩
  funext w
  rw [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul]

/-- Schwartz functions are bounded. -/
theorem bounded_of_isSchwartzFn {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    ∃ C, 0 ≤ C ∧ ∀ w, |f w| ≤ C := by
  obtain ⟨φ, rfl⟩ := hf
  exact ⟨_, (apply_nonneg _ _), fun w => by
    simpa using φ.norm_le_seminorm ℝ w⟩

/-- `mu w ^ (1 / 4 : ℝ)` equals `((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) ^ (1 / 4 : ℝ) * gauss (5 /
24) w`. -/
theorem mu_rpow_quarter (w : Vel 3) :
    mu w ^ (1 / 4 : ℝ) = ((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) ^ (1 / 4 : ℝ) * gauss (5 / 24) w := by
  rw [mu_eq_gauss]
  beta_reduce
  rw [gauss, gauss, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

/-- `Gpos` is a Schwartz function. -/
theorem isSchwartzFn_Gpos : IsSchwartzFn Gpos := by
  have h1 : IsSchwartzFn (fun w => mu w ^ (1 / 4 : ℝ)) := by
    simp_rw [mu_rpow_quarter]
    exact isSchwartzFn_const_mul (isSchwartzFn_gauss (by norm_num)) _
  exact Implosion.isSchwartzFn_sub_mc h1 (isSchwartzFn_sum' _ fun i _ =>
    isSchwartzFn_const_mul (Implosion.isSchwartzFn_refBasis_lb i) _)

/-- `h(V̊)` is Schwartz in `V` for Schwartz `h`. -/
theorem isSchwartzFn_comp_Vring (B' : Background) (s : ℝ) (X : Vel 3) {h : Vel 3 → ℝ}
    (hh : IsSchwartzFn h) : IsSchwartzFn (fun V => h (B'.Vring s X V)) := by
  have h1 := isSchwartzFn_comp_add (isSchwartzFn_comp_smul hh
    (inv_pos.mpr (B'.Cs_pos s X)).ne') (-B'.Ubar X)
  convert h1 using 1
  funext V; simp [Background.Vring, sub_eq_add_neg, smul_add]

/-- `FmPos B' l X` is a Schwartz function. -/
theorem isSchwartzFn_FmPos (B' : Background) (l : ℝ) (X : Vel 3) : IsSchwartzFn (FmPos B' l X) := by
  have h := isSchwartzFn_const_mul (isSchwartzFn_comp_Vring B' 0 X isSchwartzFn_Gpos)
    (bracket X ^ (-l) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)))
  convert h using 1
  funext V; rw [FmPos_eq]

/-- Schwartz functions times polynomially bounded continuous functions are integrable. -/
theorem integrable_schwartz_smul {G : Vel 3 → ℝ} (hG : IsSchwartzFn G) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Vel 3 → E} (hw : Continuous w) {K : ℝ}
    (hK : ∀ V, ‖w V‖ ≤ K * (1 + ‖V‖ ^ 2)) : Integrable (fun V => G V • w V) := by
  obtain ⟨φ, rfl⟩ := hG
  have hK0 : 0 ≤ K := by
    have := hK 0; have h1 : (0 : ℝ) < 1 + ‖(0 : Vel 3)‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (w 0)]
  refine Integrable.mono' ((φ.integrable.norm.add (φ.integrable_pow_mul volume 2)).const_mul K)
    (φ.continuous.smul hw).aestronglyMeasurable (Eventually.of_forall fun V => ?_)
  rw [norm_smul]
  calc ‖φ V‖ * ‖w V‖ ≤ ‖φ V‖ * (K * (1 + ‖V‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hK V) (norm_nonneg _)
    _ = K * (‖φ V‖ + ‖V‖ ^ 2 * ‖φ V‖) := by ring

/-- `x` is bounded above by `1 + x ^ 2`. -/
theorem norm_le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

/-- `V = Ū + C̄_s V̊`. -/
theorem V_eq_Vring (B' : Background) (s : ℝ) (X V : Vel 3) :
    V = B'.Ubar X + B'.Cs s X • B'.Vring s X V := by
  rw [Background.Vring, smul_smul, mul_inv_cancel₀ (B'.Cs_pos s X).ne', one_smul]; abel

/-- The map `fun V => B'.Vring s X V` is continuous. -/
theorem continuous_Vring (B' : Background) (s : ℝ) (X : Vel 3) :
    Continuous (fun V => B'.Vring s X V) := by
  unfold Background.Vring; fun_prop

/-- The norm of `B'.Vring s X V` is bounded above by `(B'.Cs s X)⁻¹ * (1 + ‖B'.Ubar X‖) * (1 + ‖V‖
^ 2)`. -/
theorem norm_Vring_le (B' : Background) (s : ℝ) (X V : Vel 3) :
    ‖B'.Vring s X V‖ ≤ (B'.Cs s X)⁻¹ * (1 + ‖B'.Ubar X‖) * (1 + ‖V‖ ^ 2) := by
  have hC := B'.Cs_pos s X
  rw [Background.Vring, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hC).le
  have := norm_le_one_add_sq ‖V‖
  calc ‖V - B'.Ubar X‖ ≤ ‖V‖ + ‖B'.Ubar X‖ := norm_sub_le _ _
    _ ≤ (1 + ‖B'.Ubar X‖) * (1 + ‖V‖ ^ 2) := by nlinarith [norm_nonneg V, norm_nonneg (B'.Ubar X)]

/-- **Velocity moments of `M₁^{1/2} g`** in terms of `F_E(g) = (Ũ, P̃, B̃)`: mass `P̃ + B̃`,
momentum `(P̃ + B̃)Ū + C̄_s Ũ`, energy `(P̃ + B̃)|Ū|² + 2C̄_s Ū·Ũ + 3C̄_s² P̃`. -/
theorem moments_sqrtM1 (B' : Background) (s : ℝ) (X : Vel 3) (g : PhaseFn)
    (hg : IsSchwartzFn (g X)) :
    ∫ V, √(B'.M1 s X V) * g X V = (B'.FE s g X).2.1 + (B'.FE s g X).2.2 ∧
    ∫ V, (√(B'.M1 s X V) * g X V) • V =
      ((B'.FE s g X).2.1 + (B'.FE s g X).2.2) • B'.Ubar X + B'.Cs s X • (B'.FE s g X).1 ∧
    ∫ V, ‖V‖ ^ 2 * (√(B'.M1 s X V) * g X V) =
      ((B'.FE s g X).2.1 + (B'.FE s g X).2.2) * ‖B'.Ubar X‖ ^ 2 +
        2 * B'.Cs s X * ⟪B'.Ubar X, (B'.FE s g X).1⟫ + 3 * B'.Cs s X ^ 2 * (B'.FE s g X).2.1 := by
  set G : Vel 3 → ℝ := fun V => √(B'.M1 s X V) * g X V with hGdef
  have hG : IsSchwartzFn G := B'.isSchwartzFn_sqrtM1_mul s X hg
  set C := B'.Cs s X with hCdef
  set U := B'.Ubar X with hUdef
  have hC := B'.Cs_pos s X
  set K1 := C⁻¹ * (1 + ‖U‖) with hK1def
  set K2 := 2 * C⁻¹ ^ 2 * (1 + ‖U‖ ^ 2) with hK2def
  have hvr : ∀ V, ‖B'.Vring s X V‖ ≤ K1 * (1 + ‖V‖ ^ 2) := fun V => norm_Vring_le B' s X V
  have hvr2 : ∀ V, ‖B'.Vring s X V‖ ^ 2 ≤ K2 * (1 + ‖V‖ ^ 2) := fun V => by
    have hn : ‖B'.Vring s X V‖ = C⁻¹ * ‖V - U‖ := by
      rw [Background.Vring, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
    have h1 : ‖V - U‖ ≤ ‖V‖ + ‖U‖ := norm_sub_le _ _
    have h2 : ‖V - U‖ ^ 2 ≤ 2 * (‖V‖ ^ 2 + ‖U‖ ^ 2) := by
      nlinarith [norm_nonneg (V - U), norm_nonneg V, norm_nonneg U, sq_nonneg (‖V‖ - ‖U‖)]
    rw [hn, mul_pow, hK2def]
    have h3 : 0 ≤ C⁻¹ ^ 2 := by positivity
    have h4 : ‖V‖ ^ 2 + ‖U‖ ^ 2 ≤ (1 + ‖U‖ ^ 2) * (1 + ‖V‖ ^ 2) := by
      nlinarith [sq_nonneg ‖V‖, sq_nonneg ‖U‖, mul_nonneg (sq_nonneg ‖V‖) (sq_nonneg ‖U‖)]
    nlinarith [mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left h4 h3]
  have hK2 : 0 ≤ K2 := by positivity
  have hcV : Continuous (fun V => B'.Vring s X V) := continuous_Vring B' s X
  have hVe : ∀ V, V = U + C • B'.Vring s X V := fun V => V_eq_Vring B' s X V
  obtain ⟨φG, hφG⟩ := hG
  have i1 : Integrable G := by rw [← hφG]; exact φG.integrable
  have i2 : Integrable (fun V => G V * (‖B'.Vring s X V‖ ^ 2 / 3)) := by
    have := integrable_schwartz_smul ⟨φG, hφG⟩ (w := fun V => ‖B'.Vring s X V‖ ^ 2 / 3)
      ((hcV.norm.pow 2).div_const 3) (K := K2) (fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hvr2 V, sq_nonneg ‖B'.Vring s X V‖])
    simpa [smul_eq_mul] using this
  have i2' : Integrable (fun V => G V * (1 - ‖B'.Vring s X V‖ ^ 2 / 3)) :=
    (i1.sub i2).congr (Eventually.of_forall fun V => by simp only [Pi.sub_apply]; ring)
  have i3 : Integrable (fun V => G V • B'.Vring s X V) :=
    integrable_schwartz_smul ⟨φG, hφG⟩ hcV hvr
  have i4 : Integrable (fun V => G V * ⟪U, B'.Vring s X V⟫) := by
    have := integrable_schwartz_smul ⟨φG, hφG⟩ (w := fun V => ⟪U, B'.Vring s X V⟫)
      (continuous_const.inner hcV) (K := ‖U‖ * K1) (fun V => by
        rw [Real.norm_eq_abs, mul_assoc]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hvr V) (norm_nonneg _)))
    simpa [smul_eq_mul] using this
  have hmass : ∫ V, G V = (B'.FE s g X).2.1 + (B'.FE s g X).2.2 := by
    have e1 : (B'.FE s g X).2.1 = ∫ V, G V * (‖B'.Vring s X V‖ ^ 2 / 3) := rfl
    have e2 : (B'.FE s g X).2.2 = ∫ V, G V * (1 - ‖B'.Vring s X V‖ ^ 2 / 3) := rfl
    rw [e1, e2, ← integral_add i2 i2']
    congr 1; funext V; ring
  refine ⟨hmass, ?_, ?_⟩
  · have hpt : ∀ V, G V • V = G V • U + C • (G V • B'.Vring s X V) := fun V => by
      have e : G V • V = G V • (U + C • B'.Vring s X V) := by rw [← hVe V]
      rw [e, smul_add, smul_comm]
    show ∫ V, G V • V = _
    simp_rw [hpt]
    rw [integral_add (f := fun V => G V • U) (g := fun V => C • (G V • B'.Vring s X V))
      (i1.smul_const U) (i3.smul C), integral_smul_const, integral_smul, hmass]
    rfl
  · have hpt : ∀ V, ‖V‖ ^ 2 * G V = ‖U‖ ^ 2 * G V + 2 * C * (G V * ⟪U, B'.Vring s X V⟫) +
        3 * C ^ 2 * (G V * (‖B'.Vring s X V‖ ^ 2 / 3)) := fun V => by
      have e : ‖V‖ ^ 2 * G V = ‖U + C • B'.Vring s X V‖ ^ 2 * G V := by rw [← hVe V]
      rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    show ∫ V, ‖V‖ ^ 2 * G V = _
    simp_rw [hpt]
    have ia : Integrable (fun V => ‖U‖ ^ 2 * G V) := i1.const_mul (‖U‖ ^ 2)
    have ib : Integrable (fun V => 2 * C * (G V * ⟪U, B'.Vring s X V⟫)) := i4.const_mul (2 * C)
    have ic : Integrable (fun V => (3 * C ^ 2) * (G V * (‖B'.Vring s X V‖ ^ 2 / 3))) :=
      i2.const_mul (3 * C ^ 2)
    have iab : Integrable (fun V => ‖U‖ ^ 2 * G V + 2 * C * (G V * ⟪U, B'.Vring s X V⟫)) :=
      ia.add ib
    rw [integral_add iab ic, integral_add ia ib, integral_const_mul, integral_const_mul,
      integral_const_mul, hmass]
    have h4 : ∫ V, G V * ⟪U, B'.Vring s X V⟫ = ⟪U, (B'.FE s g X).1⟫ := by
      rw [show (B'.FE s g X).1 = ∫ V, G V • B'.Vring s X V from rfl, ← integral_inner i3]
      congr 1; funext V; rw [real_inner_smul_right]
    rw [h4, show ∫ V, G V * (‖B'.Vring s X V‖ ^ 2 / 3) = (B'.FE s g X).2.1 from rfl]
    ring

/-- If `G` is a Schwartz function, then `G` is integrable and `fun V => G V • V` is integrable and
`fun V => ‖V‖ ^ 2 * G V` is integrable. -/
theorem integrable_moments {G : Vel 3 → ℝ} (hG : IsSchwartzFn G) :
    Integrable G ∧ Integrable (fun V => G V • V) ∧ Integrable (fun V => ‖V‖ ^ 2 * G V) := by
  refine ⟨?_, integrable_schwartz_smul hG continuous_id (K := 1) fun V => by
    simpa using norm_le_one_add_sq ‖V‖, ?_⟩
  · obtain ⟨φ, rfl⟩ := hG; exact φ.integrable
  · have := integrable_schwartz_smul hG (w := fun V => ‖V‖ ^ 2) (continuous_norm.pow 2) (K := 1)
      fun V => by simp
    simpa [smul_eq_mul, mul_comm] using this

/-- The macro fields of `M` itself: `M = M₁^{1/2} F_M(0, (3/5)C̄_s³, (2/5)C̄_s³)`. -/
def WMac (B' : Background) (s : ℝ) : MacroField :=
  fun Y => (0, 3 / 5 * B'.Cs s Y ^ 3, 2 / 5 * B'.Cs s Y ^ 3)

/-- `B'.M s X V` equals `√(B'.M1 s X V) * B'.FM s (WMac B' s) X V`. -/
theorem M_eq_sqrtM1_FM (B' : Background) (s : ℝ) (X V : Vel 3) :
    B'.M s X V = √(B'.M1 s X V) * B'.FM s (WMac B' s) X V := by
  have hM : B'.M s X V = B'.Cs s X ^ 3 * B'.M1 s X V := by
    unfold Background.M Background.M1 Background.rhoS maxwellian; ring
  have hsq := Real.mul_self_sqrt (B'.M1_pos s X V).le
  simp only [Background.FM, WMac, Background.basis, refPoly]
  rw [hM]
  simp only [PiLp.zero_apply]
  linear_combination (-(B'.Cs s X ^ 3)) * hsq

/-- `F_E g = 0` for `g` orthogonal to the `Φⱼ`. -/
theorem FE_eq_zero_of_perp (B' : Background) (s : ℝ) (g : PhaseFn) (X : Vel 3)
    (hgS : IsSchwartzFn (g X)) (hgm : ∀ j, pairV (g X) (B'.basis j s X) = 0) :
    B'.FE s g X = 0 := by
  rw [B'.FE_eq_coords s g X (fun j => B'.integrable_mul_basis_of_schwartz hgS j s X)]
  simp [hgm]

/-- **Velocity moments of `M + M₁^{1/2}(g + F_M(W))`** for a micro `g`: mass
`m = C̄_s³ + P + B`, momentum `m Ū + C̄_s U`, energy `m|Ū|² + 2C̄_s Ū·U + 3C̄_s²(P + (3/5)C̄_s³)`,
where `(U, P, B) = W(X)`. -/
theorem moments_solF (B' : Background) (s : ℝ) (X : Vel 3) (g : PhaseFn)
    (hgS : IsSchwartzFn (g X)) (hgm : ∀ j, pairV (g X) (B'.basis j s X) = 0) (W : MacroField) :
    ∫ V, (B'.M s X V + √(B'.M1 s X V) * (g X V + B'.FM s W X V)) =
      B'.Cs s X ^ 3 + (W X).2.1 + (W X).2.2 ∧
    ∫ V, (B'.M s X V + √(B'.M1 s X V) * (g X V + B'.FM s W X V)) • V =
      (B'.Cs s X ^ 3 + (W X).2.1 + (W X).2.2) • B'.Ubar X + B'.Cs s X • (W X).1 ∧
    ∫ V, ‖V‖ ^ 2 * (B'.M s X V + √(B'.M1 s X V) * (g X V + B'.FM s W X V)) =
      (B'.Cs s X ^ 3 + (W X).2.1 + (W X).2.2) * ‖B'.Ubar X‖ ^ 2 +
        2 * B'.Cs s X * ⟪B'.Ubar X, (W X).1⟫ +
          3 * B'.Cs s X ^ 2 * ((W X).2.1 + 3 / 5 * B'.Cs s X ^ 3) := by
  set Gg : Vel 3 → ℝ := fun V => √(B'.M1 s X V) * g X V with hGg
  set GW : Vel 3 → ℝ := fun V => √(B'.M1 s X V) * B'.FM s W X V with hGW
  set GM : Vel 3 → ℝ := fun V => √(B'.M1 s X V) * B'.FM s (WMac B' s) X V with hGM
  have hF : ∀ V, B'.M s X V + √(B'.M1 s X V) * (g X V + B'.FM s W X V) =
      Gg V + (GW V + GM V) := fun V => by
    rw [M_eq_sqrtM1_FM]; simp only [hGg, hGW, hGM]; ring
  obtain ⟨g1, g2, g3⟩ := moments_sqrtM1 B' s X g hgS
  obtain ⟨w1, w2, w3⟩ := moments_sqrtM1 B' s X (B'.FM s W) (Implosion.Background.isSchwartzFn_FM_rm
      B' s W X)
  obtain ⟨m1, m2, m3⟩ := moments_sqrtM1 B' s X (B'.FM s (WMac B' s))
    (Implosion.Background.isSchwartzFn_FM_rm B' s _ X)
  have hFE0 := FE_eq_zero_of_perp B' s g X hgS hgm
  rw [hFE0] at g1 g2 g3
  rw [B'.FE_FM] at w1 w2 w3 m1 m2 m3
  obtain ⟨ig1, ig2, ig3⟩ := integrable_moments (B'.isSchwartzFn_sqrtM1_mul s X hgS)
  obtain ⟨iw1, iw2, iw3⟩ :=
    integrable_moments (B'.isSchwartzFn_sqrtM1_mul s X (Implosion.Background.isSchwartzFn_FM_rm B'
        s W X))
  obtain ⟨im1, im2, im3⟩ :=
    integrable_moments (B'.isSchwartzFn_sqrtM1_mul s X (Implosion.Background.isSchwartzFn_FM_rm B'
        s (WMac B' s) X))
  simp_rw [hF]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_add (f := Gg) (g := fun V => GW V + GM V) ig1 (iw1.add im1),
      integral_add (f := GW) (g := GM) iw1 im1]
    simp only [hGg, hGW, hGM]
    rw [g1, w1, m1]; simp [WMac]; ring
  · simp_rw [add_smul]
    rw [integral_add (f := fun V => Gg V • V) (g := fun V => GW V • V + GM V • V) ig2
      (iw2.add im2), integral_add (f := fun V => GW V • V) (g := fun V => GM V • V) iw2 im2]
    simp only [hGg, hGW, hGM]
    rw [g2, w2, m2]
    simp only [WMac, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, zero_smul]
    module
  · simp_rw [mul_add]
    have iWM : Integrable (fun V => ‖V‖ ^ 2 * GW V + ‖V‖ ^ 2 * GM V) := iw3.add im3
    rw [integral_add ig3 iWM, integral_add iw3 im3, g3, w3, m3]
    simp only [WMac, Prod.fst_zero, Prod.snd_zero, inner_zero_right]
    ring

end KineticTheory.Landau.Implosion
