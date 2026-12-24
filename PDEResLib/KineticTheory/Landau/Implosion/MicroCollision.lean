import PDEResLib.KineticTheory.Landau.Implosion.Instance
import PDEResLib.KineticTheory.Implosion.MicroLinear
import PDEResLib.KineticTheory.Landau.Conservation
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroRegular
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The linearized Landau operator in the energy space (BCGJVY §6.2)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

* `linColl_eq_nonlinColl` (proved): `L_M g = N(ρ̄_s M₁^{1/2}, g) + N(g, ρ̄_s M₁^{1/2})` (the form of
  `L_M` used in the commutator estimates of the proof of Lemma 6.5); holds for any collision
  operator.
* `linColl_coercive_local` (proved from `LandauCoercive` and the framework's `scaledLin_eq`):
  BCGJVY Lemma 6.4 at every `(s, X)`, by the change of variables `V = Ū + C̄_s V̊`
  (`integral_comp_ring`, `projMicro_rescale`).
* Helpers: `isPhaseRegular_projMacro` (proved, `PMReg.isPhaseRegular_projMacro'` in
  `CollisionEnergy/ProjMacroRegular.lean`: `P_M` preserves phase regularity),
  `measurable_sigmaNormSq_landau` (`X ↦ ‖G(X)‖²_σ` is measurable for smooth `G`),
  `sigmaNormSq_add_le_mc` (`‖f + h‖²_σ ≤ (1 + t)‖f‖²_σ + (1 + 1/t)‖h‖²_σ`),
  `YLamNormSq_add_le_mc`, `YLamNormSq_sub_le_mc`, `yCoeff_le_fact_mc`.
* `Dab_weightedH1_lt_top` (proved): weighted `H¹_V` finiteness of `D_{α,β} g`.
* `YkLamNormSq_pred_le` (proved): `‖g‖²_{Y^{k−1}_{Λ,η}} ≤ ν ‖g‖²_{Y^k_{Λ,η}}`;
  `YkLamNormSq_lt_top` (proved): finiteness (8.6).

The rest of §6.2 — (6.11) `Dab_linColl_estimate`, Lemma 6.5 `linColl_Yk_estimate` and
`landau_hk_coercive` — is in `CollisionEnergy/Lemma65.lean` (moved there 2026-11-16, since (6.11)
uses the Lemma 5.5 cores `L55.comm_right_core`, `L55.comm_left_core`, which are downstream of this
file).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos contDiff_bracket_rpow continuous_bracket
  measurable_ofReal_bracket one_le_bracket)

/-! ### Multi-index bookkeeping -/

/-- If `0 < ν` and `1 ≤ k`, then `Background.yCoeff ν (k - 1) α β` equals `ν * Background.yCoeff ν
k α β`. -/
theorem yCoeff_pred {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : 1 ≤ k) (α β : MI) :
    Background.yCoeff ν (k - 1) α β = ν * Background.yCoeff ν k α β := by
  unfold Background.yCoeff
  have : ((α.abs + β.abs : ℤ) - ((k - 1 : ℕ) : ℤ)) = ((α.abs + β.abs : ℤ) - k) + 1 := by
    push_cast [Nat.cast_sub hk]; ring
  rw [this, zpow_add_one₀ hν.ne']
  ring

/-- `‖g‖²_{Y^{k−1}_{Λ,η}} ≤ ν ‖g‖²_{Y^k_{Λ,η}}` (the coefficients `ν^{|α|+|β|−k}`; BCGJVY, end of
the proof of Lemma 6.5). -/
theorem YkLamNormSq_pred_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (s : ℝ) {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : 1 ≤ k) (η : ℝ) (g : PhaseFn) :
    B.YkLamNormSq Q Wt s ν (k - 1) η g ≤ ENNReal.ofReal ν * B.YkLamNormSq Q Wt s ν k η g := by
  unfold Background.YkLamNormSq
  rw [Finset.mul_sum]
  calc ∑ p ∈ miPairs (k - 1), ENNReal.ofReal (Background.yCoeff ν (k - 1) p.1 p.2) *
          B.YLamNormSq Q s η (B.Dab Wt s p.1 p.2 g)
      = ∑ p ∈ miPairs (k - 1), ENNReal.ofReal ν * (ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
          B.YLamNormSq Q s η (B.Dab Wt s p.1 p.2 g)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hν.le, yCoeff_pred hν hk]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Implosion.Background.FMAux.miPairs_mono (Nat.sub_le k 1))

/-! ### `L_M` through `N` -/

/-- `L_M g = N(ρ̄_s M₁^{1/2}, g) + N(g, ρ̄_s M₁^{1/2})` (since `M = ρ̄_s M₁`); BCGJVY proof of
Lemma 6.5. -/
theorem linColl_eq_nonlinColl (B : Background) (Q : CollisionOperator) (s : ℝ) (g : PhaseFn)
    (X V : Vel 3) :
    B.linColl Q s g X V =
      B.nonlinColl Q s (fun Y W => B.rhoS s Y * √(B.M1 s Y W)) g X V +
        B.nonlinColl Q s g (fun Y W => B.rhoS s Y * √(B.M1 s Y W)) X V := by
  have hM : (fun W => √(B.M1 s X W) * (B.rhoS s X * √(B.M1 s X W))) = B.M s X := by
    funext W
    have h0 : 0 ≤ B.M1 s X W := by
      unfold Background.M1 Background.thetaS maxwellian; positivity
    rw [mul_left_comm, Real.mul_self_sqrt h0]
    unfold Background.M Background.M1 maxwellian; ring
  unfold Background.linColl Background.nonlinColl
  rw [hM, mul_add]

/-! ### Rescaling to the reference Gaussian -/

/-- The change of variables `V = Ū + C̄_s V̊`: `∫ F(V̊) dV = C̄_s³ ∫ F`. -/
theorem integral_comp_ring (C : ℝ) (hC : 0 < C) (U : Vel 3) (F : Vel 3 → ℝ) :
    ∫ V, F (C⁻¹ • (V - U)) = C ^ 3 * ∫ W, F W := by
  rw [integral_sub_right_eq_self (fun V => F (C⁻¹ • V)) U,
    Measure.integral_comp_smul (μ := (volume : Measure (Vel 3))) F C⁻¹,
    finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [abs_of_pos (by positivity), inv_pow, inv_inv]

/-- If `0 < C`, then `U + C • (C⁻¹ • (V - U))` equals `V`. -/
theorem ring_cancel {C : ℝ} (hC : 0 < C) (U V : Vel 3) : U + C • (C⁻¹ • (V - U)) = V := by
  rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul, add_sub_cancel]

/-- `Φᵢ = C̄_s^{−3/2} Φᵢ^µ(V̊)` ((2.17b), (2.20)). -/
theorem basis_eq_refBasis (B : Background) (s : ℝ) (X V : Vel 3) (i : Fin 5) :
    B.basis i s X V = √((B.Cs s X)⁻¹ ^ 3) * refBasis i (B.Vring s X V) := by
  have hC := B.Cs_pos s X
  unfold Background.basis refBasis
  rw [B.M1_eq_mu, Real.sqrt_mul (by positivity)]
  ring

/-- `(P_m g)(Ū + C̄_s ·) = P_m^µ g̊`. -/
theorem projMicro_rescale (B : Background) (s : ℝ) (g : PhaseFn) (X : Vel 3) :
    (fun W => B.projMicro s g X (B.Ubar X + B.Cs s X • W)) =
      refProjMicro (fun W => g X (B.Ubar X + B.Cs s X • W)) := by
  have hC := B.Cs_pos s X
  set C := B.Cs s X with hCdef
  set U := B.Ubar X
  funext W
  have hV : B.Vring s X (U + C • W) = W := by
    unfold Background.Vring; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  have hpair : ∀ i, pairV (g X) (B.basis i s X) =
      √(C⁻¹ ^ 3) * C ^ 3 * ∫ w, g X (U + C • w) * refBasis i w := by
    intro i
    unfold pairV
    simp_rw [basis_eq_refBasis B]
    have : (fun V => g X V * (√(C⁻¹ ^ 3) * refBasis i (B.Vring s X V))) =
        fun V => √(C⁻¹ ^ 3) * (fun w => g X (U + C • w) * refBasis i w) (C⁻¹ • (V - U)) := by
      funext V
      simp only [Background.Vring, ring_cancel hC]
      ring
    rw [this, integral_const_mul,
      integral_comp_ring C hC U (fun w => g X (U + C • w) * refBasis i w), mul_assoc]
  have hsq : √(C⁻¹ ^ 3) * C ^ 3 * √(C⁻¹ ^ 3) = 1 := by
    rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (by positivity), inv_pow,
      inv_mul_cancel₀ (by positivity)]
  unfold Background.projMicro Background.projMacro refProjMicro refProjMacro
  refine congrArg (fun t : ℝ => g X (U + C • W) - t) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpair, basis_eq_refBasis B, hV]
  calc √(C⁻¹ ^ 3) * C ^ 3 * (∫ w, g X (U + C • w) * refBasis i w) *
        (√(C⁻¹ ^ 3) * refBasis i W)
      = (√(C⁻¹ ^ 3) * C ^ 3 * √(C⁻¹ ^ 3)) * ((∫ w, g X (U + C • w) * refBasis i w) *
          refBasis i W) := by ring
    _ = _ := by rw [hsq, one_mul]

/-! ### Helpers for Lemma 6.5 -/

/-- **Helper (part-C bookkeeping)**: the macroscopic projection of a phase-regular
function is phase-regular, `P_M g = Σᵢ ⟨g, Φᵢ⟩ Φᵢ`, at every time `s ≥ 0`. (Proof sketch: the
pairings `cᵢ(X) = ∫ g(X, V) Φᵢ(X, V) dV` are smooth in `X` by differentiation under the integral
(`IsPhaseRegular.locUnif` gives the domination); `∂^{α'}_X Φᵢ` is a polynomial in `V̊` times
`C̄_s^{−3/2} µ(V̊)^{1/2}` with coefficients `O(⟨X⟩^{−|α'|})` (symbol bounds on `C̄_s`, `Ū`), and
`∂^β_V` brings `C̄_s^{−|β|}`, bounded for fixed `s` since `C̄_s ≳ R_s^{1−r}` (`Cs_comparable`);
hence `∫ ⟨X⟩^{η+2|α|} ⟨V⟩^m |∂^α_X ∂^β_V P_M g|² ≲ Σ_{α'' ≤ α} ∫ ⟨X⟩^{η+2|α''|}
‖∂^{α''}_X g(X)‖²_{L²_V} < ∞`.) -/
theorem isPhaseRegular_projMacro {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (B' : Background) {s : ℝ} (hs : 0 ≤ s) : IsPhaseRegular η (B'.projMacro s g) := by
  exact PMReg.isPhaseRegular_projMacro' hg B' hs

/-- If `f` is a Schwartz function and `h` is a Schwartz function, then the map `fun V => f V - h
V` is a Schwartz function. -/
theorem isSchwartzFn_sub_mc {f h : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hh : IsSchwartzFn h) :
    IsSchwartzFn fun V => f V - h V := by
  obtain ⟨φ, rfl⟩ := hf; obtain ⟨ψ, rfl⟩ := hh
  exact ⟨φ - ψ, by funext V; simp⟩

/-- If `h` is a Schwartz function, then the map `fun V => -h V` is a Schwartz function. -/
theorem isSchwartzFn_neg_mc {h : Vel 3 → ℝ} (hh : IsSchwartzFn h) : IsSchwartzFn fun V => -h V := by
  obtain ⟨ψ, rfl⟩ := hh
  exact ⟨-ψ, by funext V; simp⟩

/-- If `k` is a Schwartz function, then the map `fun W => k (B'.Ubar X + B'.Cs s X • W)` is a
Schwartz function. -/
theorem isSchwartzFn_rescale_mc (B' : Background) (s : ℝ) (X : Vel 3) {k : Vel 3 → ℝ}
    (hk : IsSchwartzFn k) : IsSchwartzFn fun W => k (B'.Ubar X + B'.Cs s X • W) := by
  have h1 := isSchwartzFn_comp_smul (isSchwartzFn_comp_add hk (B'.Ubar X)) (B'.Cs_pos s X).ne'
  simpa [add_comm] using h1

/-- `(√a + √b)² ≤ (1 + t) a + (1 + 1/t) b`. -/
theorem sq_sqrt_add_le_mc {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) :
    (√A + √B) ^ 2 ≤ (1 + t) * A + (1 + t⁻¹) * B := by
  have e : t * √A ^ 2 + t⁻¹ * √B ^ 2 - 2 * √A * √B = t⁻¹ * (t * √A - √B) ^ 2 := by
    field_simp; ring
  have h0 : 0 ≤ t⁻¹ * (t * √A - √B) ^ 2 := by positivity
  rw [Real.sq_sqrt hA, Real.sq_sqrt hB] at e
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- The local σ-norm of a sum: `‖f + h‖²_σ ≤ (1 + t)‖f‖²_σ + (1 + 1/t)‖h‖²_σ` (Schwartz `f`, `h`;
the triangle inequality `CollisionOperator.dissNorm_add_le`). -/
theorem sigmaNormSq_add_le_mc (B' : Background) (Q : CollisionOperator) (s : ℝ) (X : Vel 3)
    {f h : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hh : IsSchwartzFn h) {t : ℝ} (ht : 0 < t) :
    B'.sigmaNormSq Q s X (fun V => f V + h V) ≤
      ENNReal.ofReal (1 + t) * B'.sigmaNormSq Q s X f +
        ENNReal.ofReal (1 + t⁻¹) * B'.sigmaNormSq Q s X h := by
  set F : Vel 3 → ℝ := fun W => f (B'.Ubar X + B'.Cs s X • W) with hFdef
  set H : Vel 3 → ℝ := fun W => h (B'.Ubar X + B'.Cs s X • W) with hHdef
  have hF := isSchwartzFn_rescale_mc B' s X hf
  have hH := isSchwartzFn_rescale_mc B' s X hh
  have htri := Q.dissNorm_add_le hF hH
  have hFt := Q.dissNormSq_lt_top hF
  have hHt := Q.dissNormSq_lt_top hH
  have heq : (fun W => (fun V => f V + h V) (B'.Ubar X + B'.Cs s X • W)) = F + H := rfl
  unfold Background.sigmaNormSq
  rw [heq, ← hFdef, ← hHdef]
  set A := (Q.dissNormSq F).toReal
  set B₀ := (Q.dissNormSq H).toReal
  have hA : Q.dissNormSq F = ENNReal.ofReal A := (ENNReal.ofReal_toReal hFt.ne).symm
  have hB : Q.dissNormSq H = ENNReal.ofReal B₀ := (ENNReal.ofReal_toReal hHt.ne).symm
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B₀ := ENNReal.toReal_nonneg
  have hFH : Q.dissNormSq (F + H) ≤
      ENNReal.ofReal (1 + t) * Q.dissNormSq F + ENNReal.ofReal (1 + t⁻¹) * Q.dissNormSq H := by
    have hsq := ENNReal.rpow_le_rpow htri (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    refine hsq.trans ?_
    rw [hA, hB, ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_sqrt_add_le_mc hA0 hB0 ht)
  calc ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 6)) * Q.dissNormSq (F + H)
      ≤ ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 6)) * (ENNReal.ofReal (1 + t) * Q.dissNormSq F +
          ENNReal.ofReal (1 + t⁻¹) * Q.dissNormSq H) := mul_le_mul_right hFH _
    _ = _ := by ring

/-- `B'.sigmaNormSq Q s X (fun V => -h V)` equals `B'.sigmaNormSq Q s X h`. -/
theorem sigmaNormSq_neg_mc (B' : Background) (Q : CollisionOperator) (s : ℝ) (X : Vel 3)
    (h : Vel 3 → ℝ) : B'.sigmaNormSq Q s X (fun V => -h V) = B'.sigmaNormSq Q s X h := by
  unfold Background.sigmaNormSq
  have e : (fun W => (fun V => -h V) (B'.Ubar X + B'.Cs s X • W)) =
      (-1 : ℝ) • fun W => h (B'.Ubar X + B'.Cs s X • W) := by
    funext W; simp
  rw [e, Q.dissNormSq_smul]
  norm_num

/-- `Sm` and Schwartz slices: the class of functions for which the `Y_{Λ,η}` quadratic
inequalities are proved. -/
def SmS (f : PhaseFn) : Prop := PhaseCalc.Sm f ∧ ∀ X, IsSchwartzFn (f X)

/-- Weighted phase regularity implies the slice smoothness required by `SmS`. -/
theorem SmS.of_phaseRegular {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) : SmS f :=
  ⟨hf.1, hf.schwartzFn⟩

/-- The class of smooth phase families is closed under subtraction. -/
theorem SmS.sub {f h : PhaseFn} (hf : SmS f) (hh : SmS h) : SmS fun X V => f X V - h X V :=
  ⟨hf.1.sub hh.1, fun X => isSchwartzFn_sub_mc (hf.2 X) (hh.2 X)⟩

/-- `‖g‖²_{Yᵏ_{Λ,η}}` as a real sum (finite terms). -/
theorem YkLamNormSq_toReal_mc (B' : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (s : ℝ) {ν : ℝ} (hν : 0 < ν) (k : ℕ) (η : ℝ) {h : PhaseFn}
    (hfin : ∀ p ∈ miPairs k, B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 h) < ⊤) :
    (B'.YkLamNormSq Q Wt s ν k η h).toReal = ∑ p ∈ miPairs k,
      Background.yCoeff ν k p.1 p.2 * (B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 h)).toReal := by
  unfold Background.YkLamNormSq
  rw [ENNReal.toReal_sum fun p hp => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin p hp).ne]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Implosion.Background.yCoeff_nonneg_ml hν k p.1
      p.2)]

/-- `ν^{|α|+|β|−k}|α|!/α! ≤ k! ν^{|α'|+|β'|−(k−1)}|α'|!/α'!` for `|α'|+|β'| < |α|+|β| ≤ k`,
`ν ≤ 1`. -/
theorem yCoeff_le_fact_mc {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k : ℕ} {p q : MI × MI}
    (hp : p.1.abs + p.2.abs ≤ k) (hq : q.1.abs + q.2.abs < p.1.abs + p.2.abs) :
    Background.yCoeff ν k p.1 p.2 ≤ (k.factorial : ℝ) * Background.yCoeff ν (k - 1) q.1 q.2 := by
  unfold Background.yCoeff
  have hk : 1 ≤ k := by omega
  have hf1 : (p.1.abs.factorial : ℝ) / p.1.fact ≤ k.factorial := by
    have h0 : (1 : ℝ) ≤ p.1.fact := by
      unfold MI.fact; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (p.1.abs.factorial : ℝ) / p.1.fact ≤ p.1.abs.factorial :=
          div_le_self (by positivity) h0
      _ ≤ k.factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have hf2 : (1 : ℝ) ≤ (q.1.abs.factorial : ℝ) / q.1.fact := by
    rw [le_div_iff₀ (by unfold MI.fact; positivity), one_mul]
    exact_mod_cast Nat.prod_factorial_dvd_factorial_sum Finset.univ q.1 |> Nat.le_of_dvd
      (Nat.factorial_pos _)
  have hz : ν ^ ((p.1.abs + p.2.abs : ℤ) - k) ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - ((k - 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right_of_le_one₀ hν hν1 (by push_cast [Nat.cast_sub hk]; omega)
  have hz0 : 0 ≤ ν ^ ((p.1.abs + p.2.abs : ℤ) - k) := zpow_nonneg hν.le _
  calc ν ^ ((p.1.abs + p.2.abs : ℤ) - k) * ((p.1.abs.factorial : ℝ) / p.1.fact)
      ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - ((k - 1 : ℕ) : ℤ)) * k.factorial :=
        mul_le_mul hz hf1 (by positivity) (zpow_nonneg hν.le _)
    _ ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - ((k - 1 : ℕ) : ℤ)) * k.factorial *
          ((q.1.abs.factorial : ℝ) / q.1.fact) :=
        le_mul_of_one_le_right (by positivity) hf2
    _ = _ := by ring


section Landau

variable {γ : ℝ} (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)

include hγ in
/-- Measurability of `X ↦ ‖G(X)‖²_σ` for jointly smooth `G` (the σ-integrand is jointly
continuous in `(X, W)`). -/
theorem measurable_sigmaNormSq_landau (B' : Background) (s : ℝ) {G : PhaseFn}
    (hG : PhaseCalc.Sm G) :
    Measurable fun X => B'.sigmaNormSq (landau γ hγ hc ht) s X (G X) := by
  have hCc : ContDiff ℝ ∞ fun X => B'.Cs s X := Background.SpAux.contDiff_Cs B' s
  have hUc : ContDiff ℝ ∞ B'.Ubar := B'.contDiff_Ubar
  set H : Vel 3 × Vel 3 → Vel 3 → ℝ := fun p W => G p.1 (B'.Ubar p.1 + B'.Cs s p.1 • W)
    with hH
  have hHc : ContDiff ℝ ∞ (Function.uncurry H) := by
    have : Function.uncurry H = (PhaseCalc.jt G) ∘ fun q : (Vel 3 × Vel 3) × Vel 3 =>
        (q.1.1, B'.Ubar q.1.1 + B'.Cs s q.1.1 • q.2) := rfl
    rw [this]
    exact hG.comp (contDiff_fst.fst.prodMk ((hUc.comp contDiff_fst.fst).add
      ((hCc.comp contDiff_fst.fst).smul contDiff_snd)))
  have hD : Continuous fun p : Vel 3 × Vel 3 => fderiv ℝ (H p) p.2 :=
    (hHc.fderiv (n := 0) contDiff_snd (by simp)).continuous
  have hgr : Continuous fun p : Vel 3 × Vel 3 => gradient (H p) p.2 :=
    (InnerProductSpace.toDual ℝ (Vel 3)).symm.continuous.comp hD
  obtain ⟨μS, hμS⟩ := isSchwartzFn_mu
  have hA := (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) μS).1.continuous
  have e : ∀ v ξ, diffMatrix γ mu v ξ = diffCLM γ μS v ξ := fun v ξ => by
    rw [← hμS]; exact diffMatrix_eq_diffCLM (by linarith) μS v ξ
  have hHp : Continuous fun p : Vel 3 × Vel 3 => H p p.2 :=
    hHc.continuous.comp (continuous_id.prodMk continuous_snd)
  have hF : Continuous fun p : Vel 3 × Vel 3 =>
      ⟪diffMatrix γ mu p.2 (gradient (H p) p.2), gradient (H p) p.2⟫ +
        kappa2 ^ 2 * ⟪diffMatrix γ mu p.2 p.2, p.2⟫ * H p p.2 ^ 2 := by
    simp only [e]
    exact (((hA.comp continuous_snd).clm_apply hgr).inner hgr).add ((continuous_const.mul
      (((hA.comp continuous_snd).clm_apply continuous_snd).inner continuous_snd)).mul
      (hHp.pow 2))
  have hm := hF.measurable.ennreal_ofReal.lintegral_prod_right' (ν := volume)
  unfold Background.sigmaNormSq
  rw [landau_dissNormSq]
  exact (hCc.continuous.measurable.pow_const _).ennreal_ofReal.mul hm

include hγ in
/-- `‖f + h‖²_{Y_{Λ,η}} ≤ (1 + t)‖f‖²_{Y_{Λ,η}} + (1 + 1/t)‖h‖²_{Y_{Λ,η}}`. -/
theorem YLamNormSq_add_le_mc (B' : Background) (s η : ℝ) {f h : PhaseFn} (hf : SmS f)
    (hh : SmS h) {t : ℝ} (ht0 : 0 < t) :
    B'.YLamNormSq (landau γ hγ hc ht) s η (fun X V => f X V + h X V) ≤
      ENNReal.ofReal (1 + t) * B'.YLamNormSq (landau γ hγ hc ht) s η f +
        ENNReal.ofReal (1 + t⁻¹) * B'.YLamNormSq (landau γ hγ hc ht) s η h := by
  unfold Background.YLamNormSq
  have hm : ∀ {G : PhaseFn}, SmS G → Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      B'.sigmaNormSq (landau γ hγ hc ht) s X (G X) := fun hG =>
    (measurable_ofReal_bracket η).mul (measurable_sigmaNormSq_landau hγ hc ht B' s hG.1)
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        B'.sigmaNormSq (landau γ hγ hc ht) s X (fun V => f X V + h X V)
      ≤ ∫⁻ X, (ENNReal.ofReal (1 + t) * (ENNReal.ofReal (bracket X ^ η) *
          B'.sigmaNormSq (landau γ hγ hc ht) s X (f X)) + ENNReal.ofReal (1 + t⁻¹) *
          (ENNReal.ofReal (bracket X ^ η) * B'.sigmaNormSq (landau γ hγ hc ht) s X (h X))) := by
        refine lintegral_mono fun X => ?_
        refine (mul_le_mul_right (sigmaNormSq_add_le_mc B' _ s X (hf.2 X) (hh.2 X) ht0) _).trans
          (le_of_eq ?_)
        ring
    _ = _ := by
        rw [lintegral_add_left ((hm hf).const_mul _), lintegral_const_mul _ (hm hf),
          lintegral_const_mul _ (hm hh)]

include hγ in
/-- Assume `0 < t`, `SmS f`, and `SmS h`. Then `B'.YLamNormSq (landau γ hγ hc ht) s η (fun X V =>
f X V - h X V)` is bounded above by `ENNReal.ofReal (1 + t) * B'.YLamNormSq (landau γ hγ hc ht) s
η f + ENNReal.ofReal (1 + t⁻¹) * B'.YLamNormSq (landau γ hγ hc ht) s η h`. -/
theorem YLamNormSq_sub_le_mc (B' : Background) (s η : ℝ) {f h : PhaseFn} (hf : SmS f)
    (hh : SmS h) {t : ℝ} (ht0 : 0 < t) :
    B'.YLamNormSq (landau γ hγ hc ht) s η (fun X V => f X V - h X V) ≤
      ENNReal.ofReal (1 + t) * B'.YLamNormSq (landau γ hγ hc ht) s η f +
        ENNReal.ofReal (1 + t⁻¹) * B'.YLamNormSq (landau γ hγ hc ht) s η h := by
  have hn : SmS fun X V => -h X V :=
    ⟨hh.1.neg, fun X => isSchwartzFn_neg_mc (hh.2 X)⟩
  have e1 : (fun X V => f X V - h X V) = fun X V => f X V + (fun X V => -h X V) X V := by
    funext X V; ring
  have e2 : B'.YLamNormSq (landau γ hγ hc ht) s η (fun X V => -h X V) =
      B'.YLamNormSq (landau γ hγ hc ht) s η h := by
    unfold Background.YLamNormSq
    simp_rw [sigmaNormSq_neg_mc]
  rw [e1, ← e2]
  exact YLamNormSq_add_le_mc hγ hc ht B' s η hf hn ht0

end Landau

/-! ### Lemma 6.4 and Lemma 6.5 for Landau -/

section Landau

variable {γ : ℝ} (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
  (B : Background) (Wt : SpatialWeight)

/-- **BCGJVY Lemma 6.4** (local form): at every `(s, X)`,
`∫ L_M g · g dV ≤ −C̄_γ ‖P_m g‖²_σ`, with the constant of Guo's estimate at `µ`. (Proof: the change
of variables `V = Ū + C̄_s V̊`, `scaledLin_eq`, and `P_m g(Ū + C̄_s ·) = P_m^µ g̊`.) -/
theorem linColl_coercive_local (s : ℝ) (g : PhaseFn) (X : Vel 3) (hg : ∀ X, IsSchwartzFn (g X)) :
    ∫ V, B.linColl (landau γ hγ hc ht) s g X V * g X V ≤
      -hc.const * (B.sigmaNormSq (landau γ hγ hc ht) s X (B.projMicro s g X)).toReal := by
  have hC := B.Cs_pos s X
  set C := B.Cs s X with hCdef
  set U := B.Ubar X with hUdef
  set gr : Vel 3 → ℝ := fun W => g X (U + C • W) with hgr
  have hgrS : IsSchwartzFn gr := by
    have h1 := isSchwartzFn_comp_smul (isSchwartzFn_comp_add (hg X) U) hC.ne'
    have : (fun w => g X (C • w + U)) = gr := by funext w; simp only [hgr, add_comm]
    simpa [this] using h1
  have hint : ∀ V, B.linColl (landau γ hγ hc ht) s g X V * g X V =
      C ^ (γ + 3) * (fun W => (landau γ hγ hc ht).refLin gr W * gr W) (C⁻¹ • (V - U)) := by
    intro V
    rw [B.scaledLin_eq _ s hg X V, landau_γ]
    simp only [hgr, Background.Vring, ring_cancel hC]
    ring
  simp_rw [hint]
  rw [integral_const_mul,
    integral_comp_ring C hC U (fun W => (landau γ hγ hc ht).refLin gr W * gr W)]
  have hcoer := hc.spec gr hgrS
  have hD : (B.sigmaNormSq (landau γ hγ hc ht) s X (B.projMicro s g X)).toReal =
      C ^ (γ + 6) * (landauDissNormSq γ (refProjMicro gr)).toReal := by
    rw [Background.sigmaNormSq, ← hCdef, ← hUdef, projMicro_rescale B, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hD]
  have h6 : C ^ (γ + 6) = C ^ (γ + 3) * C ^ 3 := by
    rw [show γ + 6 = (γ + 3) + ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add_natCast hC.ne']
  rw [h6]
  have hpos : 0 < C ^ (γ + 3) * C ^ 3 := by positivity
  have hcoer' : ∫ W, (landau γ hγ hc ht).refLin gr W * gr W ≤
      -hc.const * (landauDissNormSq γ (refProjMicro gr)).toReal := hcoer
  nlinarith

/-! ### Finiteness of the `Y^k_{Λ,η}` norms -/

/-- `∫⁻ F(U + C W) dW = C^{−3} ∫⁻ F`. -/
theorem lintegral_comp_add_smul (U : Vel 3) {C : ℝ} (hC : 0 < C) (G : Vel 3 → ℝ≥0∞) :
    ∫⁻ W, G (U + C • W) = ENNReal.ofReal ((C ^ 3)⁻¹) * ∫⁻ V, G V := by
  let e : Vel 3 ≃ᵐ Vel 3 := (Homeomorph.smulOfNeZero C hC.ne').toMeasurableEquiv
  have he : (Measure.map e volume : Measure (Vel 3)) = Measure.map (C • ·) volume := rfl
  have h1 : ∫⁻ W, G (U + C • W) = ∫⁻ y, G (U + y) ∂(Measure.map e volume) :=
    (lintegral_map_equiv (fun y => G (U + y)) e).symm
  rw [h1, he, Measure.map_addHaar_smul volume hC.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self (fun y => G y) U, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity)]
  rfl

/-- `‖g‖²_{σ,µ} ≲ ∫ (1 + |v|)^{γ+2}(g² + |Dg|²)` for every `g` (pointwise bound of the integrand,
`Landau.exists_inner_diffMatrix_maxwellian_le`). -/
theorem landauDissNormSq_le_weight {γ : ℝ} (hγ : 0 ≤ γ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ g : Vel 3 → ℝ,
    landauDissNormSq γ g ≤ ENNReal.ofReal C₁ *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (γ + 2) * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_inner_diffMatrix_maxwellian_le (d := 3) hγ (θ := 3 / 5)
    (by norm_num)
  refine ⟨C₀ * (1 + kappa2 ^ 2), by positivity, fun g => ?_⟩
  unfold landauDissNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg : ‖gradient g v‖ = ‖fderiv ℝ g v‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
  obtain ⟨h1, h2⟩ := h v (gradient g v)
  rw [hg] at h1
  have hk : 0 ≤ kappa2 ^ 2 := sq_nonneg _
  have hv : 0 ≤ (1 + ‖v‖) ^ (γ + 2) := by positivity
  have h2' : kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * g v ^ 2 ≤
      kappa2 ^ 2 * (C₀ * (1 + ‖v‖) ^ (γ + 2)) * g v ^ 2 := by
    gcongr; exact h2
  have h1' : ⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ ≤
      C₀ * (1 + ‖v‖) ^ (γ + 2) * ‖fderiv ℝ g v‖ ^ 2 := h1
  nlinarith [mul_nonneg (mul_nonneg hC₀.le hv) (sq_nonneg (g v)),
    mul_nonneg (mul_nonneg hC₀.le hv) (sq_nonneg ‖fderiv ℝ g v‖),
    mul_nonneg (mul_nonneg (mul_nonneg hk hC₀.le) hv) (sq_nonneg ‖fderiv ℝ g v‖)]

/-- The norm of `fderiv ℝ (fun W => F (U + C • W)) W` equals `|C| * ‖fderiv ℝ F (U + C • W)‖`. -/
theorem norm_fderiv_comp_affine (F : Vel 3 → ℝ) (U : Vel 3) (C : ℝ) (W : Vel 3) :
    ‖fderiv ℝ (fun W => F (U + C • W)) W‖ = |C| * ‖fderiv ℝ F (U + C • W)‖ := by
  have h : fderiv ℝ (fun W => F (U + C • W)) W = C • fderiv ℝ (fun y => F (U + y)) (C • W) :=
    fderiv_comp_smul (f := fun y => F (U + y)) C
  rw [h, fderiv_comp_add_left, norm_smul, Real.norm_eq_abs]


/-- The local σ-norm is dominated by a weighted `H¹_V` norm, with constants depending only on
upper bounds `C̄_s ≤ K`, `|Ū| ≤ M`. -/
theorem sigmaNormSq_le_H1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (B' : Background) (s : ℝ) (X : Vel 3)
    (F : Vel 3 → ℝ) {K M : ℝ}, B'.Cs s X ≤ K → ‖B'.Ubar X‖ ≤ M →
    B'.sigmaNormSq (landau γ hγ hc ht) s X F ≤
      ENNReal.ofReal (C₁ * K * (K + M + 1) ^ (γ + 2) * (1 + K ^ 2)) *
        ∫⁻ V, ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) * (F V ^ 2 + ‖fderiv ℝ F V‖ ^ 2)) := by
  obtain ⟨C₁, hC₁, hH1⟩ := landauDissNormSq_le_weight hγ
  refine ⟨C₁, hC₁, fun B' s X F K M hK hM => ?_⟩
  have hC := B'.Cs_pos s X
  set C := B'.Cs s X with hCdef
  set U := B'.Ubar X with hUdef
  have hK0 : 0 < K := hC.trans_le hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set L := K + M + 1 with hL
  set H : Vel 3 → ℝ≥0∞ := fun V =>
    ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) * (F V ^ 2 + ‖fderiv ℝ F V‖ ^ 2)) with hH
  -- pointwise bound
  have hpt : ∀ W : Vel 3, ENNReal.ofReal ((1 + ‖W‖) ^ (γ + 2) * (F (U + C • W) ^ 2 +
      ‖fderiv ℝ (fun W => F (U + C • W)) W‖ ^ 2)) ≤
      ENNReal.ofReal ((C ^ (γ + 2))⁻¹ * L ^ (γ + 2) * (1 + K ^ 2)) * H (U + C • W) := by
    intro W
    rw [hH, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_fderiv_comp_affine, abs_of_pos hC]
    set V := U + C • W
    have hW : C * (1 + ‖W‖) ≤ L * (1 + ‖V‖) := by
      have : ‖C • W‖ ≤ ‖V‖ + ‖U‖ := by
        calc ‖C • W‖ = ‖V - U‖ := by simp [V]
          _ ≤ ‖V‖ + ‖U‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC] at this
      nlinarith [norm_nonneg V]
    have hW' : (1 + ‖W‖) ^ (γ + 2) ≤ (C ^ (γ + 2))⁻¹ * (L ^ (γ + 2) * (1 + ‖V‖) ^ (γ + 2)) := by
      rw [← mul_rpow (by positivity) (by positivity), le_inv_mul_iff₀ (by positivity),
        ← mul_rpow hC.le (by positivity)]
      exact rpow_le_rpow (by positivity) hW (by linarith)
    have hF : F V ^ 2 + (C * ‖fderiv ℝ F V‖) ^ 2 ≤
        (1 + K ^ 2) * (F V ^ 2 + ‖fderiv ℝ F V‖ ^ 2) := by
      have : C ^ 2 ≤ K ^ 2 := by gcongr
      nlinarith [sq_nonneg (F V), sq_nonneg ‖fderiv ℝ F V‖,
        mul_le_mul_of_nonneg_right this (sq_nonneg ‖fderiv ℝ F V‖)]
    calc (1 + ‖W‖) ^ (γ + 2) * (F V ^ 2 + (C * ‖fderiv ℝ F V‖) ^ 2)
        ≤ ((C ^ (γ + 2))⁻¹ * (L ^ (γ + 2) * (1 + ‖V‖) ^ (γ + 2))) *
          ((1 + K ^ 2) * (F V ^ 2 + ‖fderiv ℝ F V‖ ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hlt : B'.sigmaNormSq (landau γ hγ hc ht) s X F ≤
      ENNReal.ofReal (C ^ (γ + 6)) * (ENNReal.ofReal C₁ *
        (ENNReal.ofReal ((C ^ (γ + 2))⁻¹ * L ^ (γ + 2) * (1 + K ^ 2)) *
          (ENNReal.ofReal ((C ^ 3)⁻¹) * ∫⁻ V, H V))) := by
    unfold Background.sigmaNormSq
    rw [landau_dissNormSq]
    refine mul_le_mul_right ((hH1 _).trans (mul_le_mul_right ?_ _)) _
    rw [← lintegral_comp_add_smul U hC H, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun W => hpt W
  have hC2 : 0 < C ^ (γ + 2) := by positivity
  calc B'.sigmaNormSq (landau γ hγ hc ht) s X F ≤ _ := hlt
    _ = ENNReal.ofReal (C₁ * C * L ^ (γ + 2) * (1 + K ^ 2)) * ∫⁻ V, H V := by
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h6 : C ^ (γ + 6) = C ^ (γ + 2) * C ^ 3 * C := by
          rw [show γ + 6 = (γ + 2) + ((3 : ℕ) : ℝ) + 1 by push_cast; ring, rpow_add hC,
            rpow_add hC, rpow_natCast, rpow_one]
        rw [h6]
        field_simp
    _ ≤ _ := by gcongr

/-- **Weighted `H¹_V` finiteness of `D_{α,β} g`** (part-C bookkeeping): for phase-regular `g` and
`s ≥ 0`, `C̄_s ≤ K`, `|Ū| ≤ M` uniformly in `X`, and
`∫ ⟨X⟩^η ∫ (1 + |V|)^{γ+2} (|D_{α,β} g|² + |∇_V D_{α,β} g|²) < ∞`. From `IsPhaseRegular` (with the
multi-indices `(α, β)` and `(α, β + eᵢ)`), `φ₁ ≲ ⟨X⟩`, the upper bounds on `C̄_s`, `Ū`
(`Cs_bounds`, `Ubar_le`) and `∂_{Vᵢ} ∂^α_X ∂^β_V = ∂^α_X ∂^{β+eᵢ}_V` (`ddL_eV_pdXV`). -/
theorem Dab_weightedH1_lt_top {γ η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (B' : Background)
    {s : ℝ} (hs : 0 ≤ s) (α β : MI) : ∃ K M : ℝ,
    (∀ X, B'.Cs s X ≤ K ∧ ‖B'.Ubar X‖ ≤ M) ∧
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) *
      (B'.Dab Wt s α β g X V ^ 2 + ‖fderiv ℝ (B'.Dab Wt s α β g X) V‖ ^ 2)) < ⊤ := by
  obtain ⟨c0, Kc, hc0, hKc, hb⟩ := Background.SpAux.Cs_bounds B'
  obtain ⟨KU, hKU0, hU⟩ := Background.SpAux.Ubar_le B'
  have hsib : B'.Sibling B' := ⟨rfl, rfl⟩
  have hCs : ∀ X, B'.Cs s X ≤ Kc := fun X => (hb B' hsib s X).2 hs
  refine ⟨Kc, KU * Kc, fun X => ⟨hCs X, (hU B' hsib s X).trans
    (mul_le_mul_of_nonneg_left (hCs X) hKU0)⟩, ?_⟩
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  have hSm : PhaseCalc.Sm g := hg.1
  have hSmP : ∀ β' : MI, PhaseCalc.Sm (pdXV α β' g) := fun β' => by
    rw [PhaseCalc.pdXV_eq hSm]; exact hSm.ddLs _
  have hcont : ∀ β' : MI, Continuous fun p : Vel 3 × Vel 3 => pdXV α β' g p.1 p.2 :=
    fun β' => (hSmP β').continuous
  have hdiff : ∀ (β' : MI) (X : Vel 3), Differentiable ℝ (pdXV α β' g X) := fun β' X =>
    ((hSmP β').comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hpdV : ∀ i : Fin 3, pdV i (pdXV α β g) = pdXV α (β + Pi.single i 1) g := by
    intro i
    have h := PhaseCalc.ddL_eV_pdXV hSm [i] α β
    rw [PhaseCalc.pdV_eq (hSmP β)]
    simpa [PhaseCalc.ddL, PhaseCalc.cnt_cons, PhaseCalc.cnt_nil] using h
  set n := α.abs
  set m : ℕ := ⌈max (γ + 2) 0⌉₊
  set M₀ : ℝ := |Cφ| ^ n * Kc ^ β.abs
  set C : ℝ := 3 * 2 ^ m * M₀ ^ 2
  set F : MI → Vel 3 → Vel 3 → ℝ≥0∞ := fun β' X V =>
    ENNReal.ofReal (bracket X ^ (η + 2 * n) * bracket V ^ m * pdXV α β' g X V ^ 2) with hF
  have hFm : ∀ β', Measurable (Function.uncurry (F β')) := fun β' =>
    ENNReal.measurable_ofReal.comp (((((contDiff_bracket_rpow _).continuous.comp
      continuous_fst).mul ((continuous_bracket.comp continuous_snd).pow m)).mul
      ((hcont β').pow 2)).measurable)
  -- the pointwise bound
  have key : ∀ (X : Vel 3) V, ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) *
      (B'.Dab Wt s α β g X V ^ 2 + ‖fderiv ℝ (B'.Dab Wt s α β g X) V‖ ^ 2)) ≤
      ENNReal.ofReal C * (F β X V + ∑ i : Fin 3, F (β + Pi.single i 1) X V) := by
    intro X V
    have hJ := bracket_pos X
    have hJV := bracket_pos V
    set A := Wt.φ X ^ n * B'.Cs s X ^ β.abs with hA
    have hDab : B'.Dab Wt s α β g X = fun V => A * pdXV α β g X V := rfl
    have hfd : ‖fderiv ℝ (B'.Dab Wt s α β g X) V‖ = |A| * ‖fderiv ℝ (pdXV α β g X) V‖ := by
      rw [hDab, fderiv_const_mul (hdiff β X V), norm_smul, Real.norm_eq_abs]
    have hN := norm_clm_sq_le (fderiv ℝ (pdXV α β g X) V)
    have hPi : ∀ i : Fin 3, fderiv ℝ (pdXV α β g X) V (EuclideanSpace.single i 1) =
        pdXV α (β + Pi.single i 1) g X V := fun i => by rw [← hpdV i]; rfl
    simp only [hPi] at hN
    have hφX : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ hJ) (hφ X).1
    have hA2 : A ^ 2 ≤ M₀ ^ 2 * (bracket X ^ n) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by rw [hA]; have := B'.Cs_pos s X; positivity) ?_ 2
      calc A ≤ (|Cφ| * bracket X) ^ n * Kc ^ β.abs := by
            rw [hA]
            have := B'.Cs_pos s X
            gcongr
            · exact (hφ X).2.trans (by gcongr; exact le_abs_self _)
            · exact hCs X
        _ = M₀ * bracket X ^ n := by rw [mul_pow]; ring
    have hw : (1 + ‖V‖) ^ (γ + 2) ≤ 2 ^ m * bracket V ^ m := by
      have h1 : (1 : ℝ) ≤ 1 + ‖V‖ := by linarith [norm_nonneg V]
      have h2 : (1 + ‖V‖) ^ (γ + 2) ≤ (1 + ‖V‖) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 ((le_max_left _ _).trans (Nat.le_ceil _))
      rw [Real.rpow_natCast] at h2
      refine h2.trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have := one_le_bracket V
      have : ‖V‖ ≤ bracket V := by
        unfold bracket; exact Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have e2 : bracket X ^ η * (bracket X ^ n) ^ 2 = bracket X ^ (η + 2 * n) := by
      rw [Real.rpow_add hJ, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
    rw [← ENNReal.ofReal_mul (by positivity)]
    simp only [hF]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hfd, show B'.Dab Wt s α β g X V = A * pdXV α β g X V from rfl]
    set P0 := pdXV α β g X V
    set S := ∑ i : Fin 3, pdXV α (β + Pi.single i 1) g X V ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsum : ∑ i : Fin 3, bracket X ^ (η + 2 * n) * bracket V ^ m *
        pdXV α (β + Pi.single i 1) g X V ^ 2 = bracket X ^ (η + 2 * n) * bracket V ^ m * S := by
      rw [Finset.mul_sum]
    rw [hsum]
    have hJη : 0 ≤ bracket X ^ η := by positivity
    calc bracket X ^ η * ((1 + ‖V‖) ^ (γ + 2) * ((A * P0) ^ 2 +
          (|A| * ‖fderiv ℝ (pdXV α β g X) V‖) ^ 2))
        = bracket X ^ η * ((1 + ‖V‖) ^ (γ + 2) * (A ^ 2 * (P0 ^ 2 +
          ‖fderiv ℝ (pdXV α β g X) V‖ ^ 2))) := by
          rw [show (|A| * ‖fderiv ℝ (pdXV α β g X) V‖) ^ 2 =
            A ^ 2 * ‖fderiv ℝ (pdXV α β g X) V‖ ^ 2 by rw [mul_pow, sq_abs]]
          ring
      _ ≤ bracket X ^ η * ((2 ^ m * bracket V ^ m) * ((M₀ ^ 2 * (bracket X ^ n) ^ 2) *
          (P0 ^ 2 + 3 * S))) := by gcongr
      _ ≤ bracket X ^ η * ((2 ^ m * bracket V ^ m) * ((M₀ ^ 2 * (bracket X ^ n) ^ 2) *
          (3 * (P0 ^ 2 + S)))) := by gcongr; nlinarith [sq_nonneg P0]
      _ = C * (bracket X ^ η * (bracket X ^ n) ^ 2 * bracket V ^ m * P0 ^ 2 +
          bracket X ^ η * (bracket X ^ n) ^ 2 * bracket V ^ m * S) := by ring
      _ = _ := by rw [e2]
  -- integration
  have hin : ∀ β' X, Measurable (F β' X) := fun β' X => (hFm β').of_uncurry_left
  have hout : ∀ β', Measurable fun X => ∫⁻ V, F β' X V := fun β' =>
    (hFm β').lintegral_prod_right
  have hfin : ∀ β', ∫⁻ X, ∫⁻ V, F β' X V < ⊤ := fun β' => hg.2 α β' m
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) *
        (B'.Dab Wt s α β g X V ^ 2 + ‖fderiv ℝ (B'.Dab Wt s α β g X) V‖ ^ 2))
      ≤ ∫⁻ X, ∫⁻ V, ENNReal.ofReal C * (F β X V + ∑ i : Fin 3, F (β + Pi.single i 1) X V) := by
        refine lintegral_mono fun X => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun V => key X V
    _ = ENNReal.ofReal C * ((∫⁻ X, ∫⁻ V, F β X V) +
          ∑ i : Fin 3, ∫⁻ X, ∫⁻ V, F (β + Pi.single i 1) X V) := by
        have e : ∀ X, ∫⁻ V, ENNReal.ofReal C * (F β X V +
            ∑ i : Fin 3, F (β + Pi.single i 1) X V) = ENNReal.ofReal C *
            ((∫⁻ V, F β X V) + ∑ i : Fin 3, ∫⁻ V, F (β + Pi.single i 1) X V) := fun X => by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hin β X),
            lintegral_finsetSum _ fun i _ => hin _ X]
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hout β),
          lintegral_finsetSum _ fun i _ => hout _]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hfin β,
        ENNReal.sum_lt_top.2 fun i _ => hfin _⟩)

/-- The `Y^k_{Λ,η}` norms of phase-regular functions are finite (`‖·‖²_σ ≲ ∫ Λ(g² + |C̄_s∇_V g|²)`,
(8.6), and `Λ ≲ ⟨V⟩^{γ+2}`). -/
theorem YkLamNormSq_lt_top {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (B' : Background)
    {s : ℝ} (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) :
    B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g < ⊤ := by
  unfold Background.YkLamNormSq
  refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  obtain ⟨K, M, hKM, hfin⟩ := Dab_weightedH1_lt_top Wt hg B' hs p.1 p.2 (γ := γ)
  obtain ⟨C₁, hC₁, hσ⟩ := sigmaNormSq_le_H1 hγ hc ht
  set D := C₁ * K * (K + M + 1) ^ (γ + 2) * (1 + K ^ 2)
  unfold Background.YLamNormSq
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        B'.sigmaNormSq (landau γ hγ hc ht) s X (B'.Dab Wt s p.1 p.2 g X)
      ≤ ∫⁻ X, ENNReal.ofReal D * (ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) * (B'.Dab Wt s p.1 p.2 g X V ^ 2 +
            ‖fderiv ℝ (B'.Dab Wt s p.1 p.2 g X) V‖ ^ 2))) := by
        refine lintegral_mono fun X => ?_
        rw [mul_left_comm]
        exact mul_le_mul_right (hσ B' s X _ (hKM X).1 (hKM X).2) _
    _ = ENNReal.ofReal D * ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal ((1 + ‖V‖) ^ (γ + 2) * (B'.Dab Wt s p.1 p.2 g X V ^ 2 +
            ‖fderiv ℝ (B'.Dab Wt s p.1 p.2 g X) V‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end Landau

end KineticTheory.Landau.Implosion

end
