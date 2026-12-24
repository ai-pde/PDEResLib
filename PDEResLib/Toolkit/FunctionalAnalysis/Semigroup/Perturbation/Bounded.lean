import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Resolvent
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent
import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities

/-!
# Bounded perturbations

If `A` generates a `C₀`-semigroup `T` with `‖T t‖ ≤ M e^{ωt}` and `B` is bounded, then `A + B`
(with domain `D(A)`) generates a `C₀`-semigroup `S` with `‖S t‖ ≤ M e^{(ω + M‖B‖)t}`, and `S`
solves the variation-of-constants equation

  `S t x = T t x + ∫₀ᵗ T (t − s) B S s x ds`.

## Main definitions and statements

* `C0Semigroup.addBounded A B`: the partial linear map `A + B` on `D(A)`;
* `C0Semigroup.exists_perturbation`: the perturbation theorem.

## Proof

For each `x`, the variation-of-constants equation `u(t) = T t x + ∫₀ᵗ T (t − s) B u(s) ds` has a
unique continuous solution on every `[0, τ]`: existence and uniqueness are pde_ai's Picard–Duhamel
theorems `Duhamel.TimeDependent.exists_mildSolution_td` and `eqOn_of_eq_add_integral`, applied to
the
clamped, rescaled family `s ↦ K⁻¹ T (clamp s)`. Uniqueness gives linearity, the semigroup law (by a
time shift) and consistency between intervals; Grönwall (`Gronwall.le_mul_exp_of_hasDerivAt_le_Icc`)
gives the bound `M e^{(ω + M‖B‖)t}`. Finally
`h⁻¹ (S h x − x) − h⁻¹ (T h x − x) = h⁻¹ ∫₀ʰ T (h − s) B S s x ds → B x`, so `S` and `T` have the
same generator domain and `A_S = A_T + B`.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- `A + B` with domain `D(A)`, for a partial linear map `A` and a bounded operator `B`. -/
def addBounded (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) : X →ₗ.[𝕜] X where
  domain := A.domain
  toFun := A.toFun + (B : X →ₗ[𝕜] X).comp A.domain.subtype

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `(addBounded A B).domain` equals `A.domain`. -/
@[simp] theorem addBounded_domain (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) :
    (addBounded A B).domain = A.domain := rfl

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `addBounded A B x` equals `A x + B x`. -/
theorem addBounded_apply (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) (x : (addBounded A B).domain) :
    addBounded A B x = A x + B x := rfl

variable [CompleteSpace X]

/-! ### Auxiliary lemmas -/

section Aux

variable (T : C0Semigroup 𝕜 X) (B : X →L[𝕜] X)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- A bound for `‖T s‖` on `[0, τ]`. -/
private theorem pert_bound (τ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc (0 : ℝ) τ, ‖T s‖ ≤ K := by
  obtain ⟨M, ω, hM, hω, hT⟩ := T.exists_isBound
  refine ⟨M * Real.exp (ω * τ), mul_pos (by linarith) (Real.exp_pos _), fun s hs => ?_⟩
  refine (hT s hs.1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hω)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Continuity of `r ↦ T (a r) (f r)` when `a ≥ 0`. -/
private theorem pert_continuousOn_apply {a : ℝ → ℝ} {f : ℝ → X} {s : Set ℝ}
    (ha : ContinuousOn a s) (hf : ContinuousOn f s) (has : ∀ r ∈ s, 0 ≤ a r) :
    ContinuousOn (fun r => T (a r) (f r)) s :=
  T.continuousOn_uncurry.comp (ha.prodMk hf) fun r hr => ⟨has r hr, mem_univ _⟩

/-- The clamped, rescaled real family `s ↦ K⁻¹ T (clamp_{[0,τ]} s)`. -/
private def pertClamp (τ K s : ℝ) : X →L[ℝ] X :=
  (K⁻¹ : ℝ) • (T (max 0 (min s τ))).restrictScalars ℝ

/-- `fun p : ℝ × X => pertClamp T τ K p.1 p.2` is continuous. -/
private theorem pertClamp_continuous (τ K : ℝ) :
    Continuous fun p : ℝ × X => pertClamp T τ K p.1 p.2 := by
  have h : Continuous fun p : ℝ × X => T (max 0 (min p.1 τ)) p.2 :=
    T.continuousOn_uncurry.comp_continuous
      (((continuous_const.max (continuous_fst.min continuous_const))).prodMk continuous_snd)
      fun p => ⟨by simp, mem_univ _⟩
  exact h.const_smul (K⁻¹ : ℝ)

omit [CompleteSpace X] in
/-- Assume `0 < K`, `∀ s ∈ Icc (0 : ℝ) τ, ‖T s‖ ≤ K`, and `0 ≤ τ`. Then the norm of `pertClamp T τ
K s` is bounded above by `1`. -/
private theorem pertClamp_norm_le {τ K : ℝ} (hK : 0 < K) (hT : ∀ s ∈ Icc (0 : ℝ) τ, ‖T s‖ ≤ K)
    (hτ : 0 ≤ τ) (s : ℝ) : ‖pertClamp T τ K s‖ ≤ 1 := by
  rw [pertClamp, norm_smul, ContinuousLinearMap.norm_restrictScalars, Real.norm_eq_abs,
    abs_inv, abs_of_pos hK, inv_mul_le_iff₀ hK, mul_one]
  exact hT _ ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩

omit [CompleteSpace X] in
/-- If `0 ≤ s` and `s ≤ τ`, then `pertClamp T τ K s y` equals `(K⁻¹ : ℝ) • T s y`. -/
private theorem pertClamp_apply {τ K s : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ) (y : X) :
    pertClamp T τ K s y = (K⁻¹ : ℝ) • T s y := by
  simp [pertClamp, min_eq_left hsτ, max_eq_right hs0]

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- The rescaled nonlinearity `K B` is `K ‖B‖`-Lipschitz. -/
private theorem pert_lip {K : ℝ} (hK : 0 < K) (a b : X) :
    ‖K • B a - K • B b‖ ≤ K * ‖B‖ * ‖a - b‖ := by
  rw [← smul_sub, ← _root_.map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hK, mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.le_opNorm _) hK.le

omit [CompleteSpace X] in
/-- If `0 < K` and `t ∈ Icc 0 τ`, then `∫ r in (0 : ℝ)..t, pertClamp T τ K (t - r) (K • B (u r))`
is the integral `∫ r in (0 : ℝ)..t, T (t - r) (B (u r))`. -/
private theorem pert_conv {τ K t : ℝ} (hK : 0 < K) (ht : t ∈ Icc 0 τ) (u : ℝ → X) :
    ∫ r in (0 : ℝ)..t, pertClamp T τ K (t - r) (K • B (u r)) =
      ∫ r in (0 : ℝ)..t, T (t - r) (B (u r)) := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht.1] at hr
  rw [pertClamp_apply T (sub_nonneg.2 hr.2) (by linarith [hr.1, ht.2]),
    ContinuousLinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ hK.ne', one_smul]

/-- `u` solves the variation-of-constants equation for `T` and `B` on `[0, τ]`. -/
private def PertSol (x : X) (τ : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ, u t = T t x + ∫ s in (0 : ℝ)..t, T (t - s) (B (u s))

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- If `u` is continuous on `Icc 0 τ` and `t ∈ Icc 0 τ`, then `fun r => T (t - r) (B (u r))` is
continuous on `Icc 0 t`. -/
private theorem pert_contOn {τ : ℝ} {u : ℝ → X} (hu : ContinuousOn u (Icc 0 τ)) {t : ℝ}
    (ht : t ∈ Icc 0 τ) : ContinuousOn (fun r => T (t - r) (B (u r))) (Icc 0 t) :=
  pert_continuousOn_apply T (continuousOn_const.sub continuousOn_id)
    (B.continuous.comp_continuousOn (hu.mono (Icc_subset_Icc le_rfl ht.2)))
    fun r hr => show (0 : ℝ) ≤ t - r by linarith [hr.2]

/-- If `u` is continuous on `Icc 0 τ` and `t ∈ Icc 0 τ`, then the map `fun r => pertClamp T τ K (t
- r) (K • B (u r))` is integrable between `0` and `t` with respect to `volume`. -/
private theorem pert_int_clamp {τ K : ℝ} {u : ℝ → X} (hu : ContinuousOn u (Icc 0 τ)) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    IntervalIntegrable (fun r => pertClamp T τ K (t - r) (K • B (u r))) volume 0 t :=
  ((pertClamp_continuous T τ K).comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
    ((B.continuous.comp_continuousOn (hu.mono (Icc_subset_Icc le_rfl ht.2))).const_smul K))
    ).intervalIntegrable_of_Icc ht.1

/-- If `0 ≤ τ`, then there exists `u` such that `PertSol T B x τ u`. -/
private theorem pert_exists (x : X) {τ : ℝ} (hτ : 0 ≤ τ) : ∃ u, PertSol T B x τ u := by
  obtain ⟨K, hK, hTK⟩ := pert_bound T τ
  obtain ⟨u, huc, -, hu⟩ := Duhamel.TimeDependent.exists_mildSolution_td (M := K * ‖B‖) hτ
    (pertClamp T τ K) (pertClamp_continuous T τ K) (fun _ y => K • B y)
    (continuous_const.smul (B.continuous.comp continuous_snd)) (fun _ a b => pert_lip B hK a b)
    (fun t => T t x) ((T.continuousOn_apply x).mono fun _ h => h.1)
    (pertClamp_norm_le T hK hTK hτ) (mul_nonneg hK.le (norm_nonneg _))
  refine ⟨u, huc.continuousOn, fun t ht => ?_⟩
  rw [hu t ht]
  exact congrArg _ (pert_conv T B hK ht u)

/-- If `PertSol T B x τ u` and `PertSol T B x τ v`, then for every `t ∈ Icc 0 τ`, `u t` equals `v
t`. -/
private theorem pert_unique {x : X} {τ : ℝ} {u v : ℝ → X} (hu : PertSol T B x τ u)
    (hv : PertSol T B x τ v) : ∀ t ∈ Icc 0 τ, u t = v t := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hτ)
  obtain ⟨K, hK, hTK⟩ := pert_bound T τ
  have heq : ∀ {w : ℝ → X}, PertSol T B x τ w → ∀ t ∈ Icc 0 τ,
      w t = T t x + ∫ r in (0 : ℝ)..t, pertClamp T τ K (t - r) ((fun _ y => K • B y) r (w r)) :=
    fun hw t ht => by rw [hw.2 t ht]; exact congrArg _ (pert_conv T B hK ht _).symm
  exact Duhamel.TimeDependent.eqOn_of_eq_add_integral (mul_nonneg hK.le (norm_nonneg _))
    (pertClamp T τ K) (pertClamp_norm_le T hK hTK hτ) (fun _ y => K • B y)
    (fun _ a b => pert_lip B hK a b) (fun t => T t x) hu.1 hv.1
    (fun t ht => pert_int_clamp T B hu.1 ht) (fun t ht => pert_int_clamp T B hv.1 ht)
    (heq hu) (heq hv)

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A solution of the perturbed integral equation remains a solution on a shorter interval. -/
private theorem pertSol_mono {x : X} {τ τ' : ℝ} {u : ℝ → X} (hu : PertSol T B x τ u)
    (h : τ' ≤ τ) : PertSol T B x τ' u :=
  ⟨hu.1.mono (Icc_subset_Icc le_rfl h), fun t ht => hu.2 t ⟨ht.1, ht.2.trans h⟩⟩

/-- The chosen solution on `[0, τ]` (zero for `τ < 0`). -/
private def pertSol (x : X) (τ : ℝ) : ℝ → X :=
  if h : 0 ≤ τ then Classical.choose (pert_exists T B x h) else fun _ => 0

/-- The constructed perturbed trajectory satisfies the perturbed integral equation. -/
private theorem pertSol_spec (x : X) {τ : ℝ} (h : 0 ≤ τ) : PertSol T B x τ (pertSol T B x τ) := by
  rw [pertSol, dif_pos h]; exact Classical.choose_spec (pert_exists T B x h)

/-- `S t x`, the value at `t` of the solution on `[0, t]`. -/
private def pertFun (t : ℝ) (x : X) : X := pertSol T B x t t

/-- If `t < 0`, then `pertFun T B t x` vanishes. -/
private theorem pertFun_neg {t : ℝ} (h : t < 0) (x : X) : pertFun T B t x = 0 := by
  rw [pertFun, pertSol, dif_neg (not_le.2 h)]

/-- If `0 ≤ t` and `t ≤ τ`, then `pertFun T B t x` equals `pertSol T B x τ t`. -/
private theorem pertFun_eq (x : X) {t τ : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) :
    pertFun T B t x = pertSol T B x τ t :=
  pert_unique T B (pertSol_spec T B x ht) (pertSol_mono T B (pertSol_spec T B x (ht.trans htτ))
    htτ) t ⟨ht, le_rfl⟩

/-- The variation-of-constants equation for `pertFun`. -/
private theorem pertFun_eqn {t : ℝ} (ht : 0 ≤ t) (x : X) :
    pertFun T B t x = T t x + ∫ s in (0 : ℝ)..t, T (t - s) (B (pertFun T B s x)) := by
  have h := (pertSol_spec T B x ht).2 t ⟨ht, le_rfl⟩
  rw [show pertFun T B t x = pertSol T B x t t from rfl, h]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [pertFun_eq T B x hs.1 hs.2]

/-- `fun t => pertFun T B t x` is continuous on `Ici 0`. -/
private theorem pertFun_continuousOn (x : X) :
    ContinuousOn (fun t => pertFun T B t x) (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  have hc : ContinuousOn (fun s => pertFun T B s x) (Icc 0 (t + 1)) :=
    (pertSol_spec T B x (by linarith : (0 : ℝ) ≤ t + 1)).1.congr fun s hs =>
      pertFun_eq T B x hs.1 hs.2
  exact (hc t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun y hy => ⟨hy.2, hy.1.le⟩⟩)

/-- `pertFun T B t` preserves addition. -/
private theorem pertFun_add (t : ℝ) (x y : X) :
    pertFun T B t (x + y) = pertFun T B t x + pertFun T B t y := by
  rcases lt_or_ge t 0 with h | ht
  · simp only [pertFun_neg T B h, add_zero]
  have hu := pertSol_spec T B x ht
  have hv := pertSol_spec T B y ht
  have hw : PertSol T B (x + y) t (pertSol T B x t + pertSol T B y t) := by
    refine ⟨hu.1.add hv.1, fun s hs => ?_⟩
    have hint : ∫ r in (0 : ℝ)..s, T (s - r) (B ((pertSol T B x t + pertSol T B y t) r)) =
        (∫ r in (0 : ℝ)..s, T (s - r) (B (pertSol T B x t r))) +
          ∫ r in (0 : ℝ)..s, T (s - r) (B (pertSol T B y t r)) := by
      rw [← intervalIntegral.integral_add ((pert_contOn T B hu.1 hs).intervalIntegrable_of_Icc
        hs.1) ((pert_contOn T B hv.1 hs).intervalIntegrable_of_Icc hs.1)]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [Pi.add_apply, _root_.map_add]
    rw [hint, Pi.add_apply, hu.2 s hs, hv.2 s hs, _root_.map_add]
    abel
  exact pert_unique T B (pertSol_spec T B (x + y) ht) hw t ⟨ht, le_rfl⟩

/-- `pertFun T B t` preserves scalar multiplication. -/
private theorem pertFun_smul (t : ℝ) (c : 𝕜) (x : X) :
    pertFun T B t (c • x) = c • pertFun T B t x := by
  rcases lt_or_ge t 0 with h | ht
  · simp only [pertFun_neg T B h, smul_zero]
  have hu := pertSol_spec T B x ht
  have hw : PertSol T B (c • x) t (c • pertSol T B x t) := by
    refine ⟨hu.1.const_smul c, fun s hs => ?_⟩
    have hint : ∫ r in (0 : ℝ)..s, T (s - r) (B ((c • pertSol T B x t) r)) =
        c • ∫ r in (0 : ℝ)..s, T (s - r) (B (pertSol T B x t r)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [Pi.smul_apply, _root_.map_smul]
    rw [hint, Pi.smul_apply, hu.2 s hs, _root_.map_smul, smul_add]
  exact pert_unique T B (pertSol_spec T B (c • x) ht) hw t ⟨ht, le_rfl⟩

omit [IsScalarTower ℝ 𝕜 X] in
/-- Splitting `[0, r + t]` at `t` and shifting `[t, r + t]` to `[0, r]`. -/
private theorem pert_split {g : ℝ → X} {τ : ℝ} (hg : ContinuousOn g (Icc 0 τ)) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r + t ≤ τ) :
    ∫ σ in (0 : ℝ)..r + t, T (r + t - σ) (g σ) =
      T r (∫ σ in (0 : ℝ)..t, T (t - σ) (g σ)) + ∫ σ in (0 : ℝ)..r, T (r - σ) (g (σ + t)) := by
  have hc : ContinuousOn (fun σ => T (r + t - σ) (g σ)) (Icc 0 (r + t)) :=
    pert_continuousOn_apply T (continuousOn_const.sub continuousOn_id)
      (hg.mono (Icc_subset_Icc le_rfl hrt)) fun σ hσ =>
        show (0 : ℝ) ≤ r + t - σ by linarith [hσ.2]
  have i1 : IntervalIntegrable (fun σ => T (r + t - σ) (g σ)) volume 0 t :=
    (hc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc ht
  have i2 : IntervalIntegrable (fun σ => T (r + t - σ) (g σ)) volume t (r + t) :=
    (hc.mono (Icc_subset_Icc ht le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have i3 : IntervalIntegrable (fun σ => T (t - σ) (g σ)) volume 0 t :=
    (pert_continuousOn_apply T (continuousOn_const.sub continuousOn_id)
      (hg.mono (Icc_subset_Icc le_rfl (by linarith))) fun σ hσ =>
        show (0 : ℝ) ≤ t - σ by linarith [hσ.2]).intervalIntegrable_of_Icc ht
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (T r) i3]
  congr 1
  · refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le ht] at hσ
    rw [show r + t - σ = r + (t - σ) by ring, T.map_add_apply hr (sub_nonneg.2 hσ.2)]
  · have h := intervalIntegral.integral_comp_add_right (fun σ => T (r + t - σ) (g σ)) t
      (a := 0) (b := r)
    rw [zero_add] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [show r + t - (σ + t) = r - σ by ring]

/-- The semigroup law for `pertFun`. -/
private theorem pertFun_add_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    pertFun T B (s + t) x = pertFun T B s (pertFun T B t x) := by
  have hst : 0 ≤ s + t := add_nonneg hs ht
  have hu := pertSol_spec T B x hst
  set u := pertSol T B x (s + t) with hudef
  have hut : pertFun T B t x = u t := pertFun_eq T B x ht (by linarith)
  have hw : PertSol T B (u t) s (fun r => u (r + t)) := by
    refine ⟨hu.1.comp (continuousOn_id.add continuousOn_const) fun r hr =>
      ⟨show (0 : ℝ) ≤ r + t by linarith [hr.1], show r + t ≤ s + t by linarith [hr.2]⟩,
      fun r hr => ?_⟩
    have hrt : r + t ∈ Icc 0 (s + t) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have htm : t ∈ Icc 0 (s + t) := ⟨ht, by linarith⟩
    have hsp := pert_split T (g := fun σ => B (u σ)) (B.continuous.comp_continuousOn hu.1) hr.1 ht
      hrt.2
    beta_reduce at hsp
    show u (r + t) = T r (u t) + ∫ σ in (0 : ℝ)..r, T (r - σ) (B (u (σ + t)))
    rw [hu.2 (r + t) hrt, hsp, hu.2 t htm, _root_.map_add, T.map_add_apply hr.1 ht]
    abel
  rw [hut]
  exact (pert_unique T B (pertSol_spec T B (u t) hs) hw s ⟨hs, le_rfl⟩).symm

omit [IsScalarTower ℝ 𝕜 X] in
/-- **Grönwall bound** for solutions of the variation-of-constants equation. -/
private theorem pert_norm_le {M ω : ℝ} (hT : T.IsBound M ω) (x : X) {τ : ℝ} (hτ : 0 ≤ τ)
    {u : ℝ → X} (hu : PertSol T B x τ u) :
    ‖u τ‖ ≤ M * Real.exp ((ω + M * ‖B‖) * τ) * ‖x‖ := by
  have hM : 0 ≤ M := hT.nonneg
  set c : ℝ := M * ‖B‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg hM (norm_nonneg _)
  set ψ : ℝ → ℝ := fun σ => Real.exp (-(ω * σ)) * ‖u σ‖ with hψ
  have hψc : ContinuousOn ψ (Icc 0 τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      hu.1.norm
  have hineq : ∀ σ ∈ Icc 0 τ, ψ σ ≤ M * ‖x‖ + c * ∫ r in (0 : ℝ)..σ, ψ r := by
    intro σ hσ
    have hcont := pert_contOn T B hu.1 hσ
    have hrhs : IntervalIntegrable (fun r => M * Real.exp (ω * (σ - r)) * (‖B‖ * ‖u r‖))
        volume 0 σ :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id)))).continuousOn.mul
        (continuousOn_const.mul (hu.1.mono (Icc_subset_Icc le_rfl hσ.2)).norm)
        ).intervalIntegrable_of_Icc hσ.1
    have h1 : ‖u σ‖ ≤ M * Real.exp (ω * σ) * ‖x‖ +
        ∫ r in (0 : ℝ)..σ, M * Real.exp (ω * (σ - r)) * (‖B‖ * ‖u r‖) := by
      rw [hu.2 σ hσ]
      refine (norm_add_le _ _).trans (add_le_add (hT.norm_apply_le hσ.1 x) ?_)
      refine (intervalIntegral.norm_integral_le_integral_norm hσ.1).trans ?_
      refine intervalIntegral.integral_mono_on hσ.1 (hcont.norm.intervalIntegrable_of_Icc hσ.1)
        hrhs fun r hr => ?_
      calc ‖T (σ - r) (B (u r))‖ ≤ M * Real.exp (ω * (σ - r)) * ‖B (u r)‖ :=
            hT.norm_apply_le (sub_nonneg.2 hr.2) _
        _ ≤ M * Real.exp (ω * (σ - r)) * (‖B‖ * ‖u r‖) :=
            mul_le_mul_of_nonneg_left (B.le_opNorm _) (mul_nonneg hM (Real.exp_pos _).le)
    have h2 : ∫ r in (0 : ℝ)..σ, M * Real.exp (ω * (σ - r)) * (‖B‖ * ‖u r‖) =
        Real.exp (ω * σ) * (c * ∫ r in (0 : ℝ)..σ, ψ r) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hψ, hc]
      rw [show ω * (σ - r) = ω * σ + -(ω * r) by ring, Real.exp_add]
      ring
    rw [h2] at h1
    have he : Real.exp (-(ω * σ)) * Real.exp (ω * σ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ψ σ = Real.exp (-(ω * σ)) * ‖u σ‖ := rfl
      _ ≤ Real.exp (-(ω * σ)) * (M * Real.exp (ω * σ) * ‖x‖ +
          Real.exp (ω * σ) * (c * ∫ r in (0 : ℝ)..σ, ψ r)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp (-(ω * σ)) * Real.exp (ω * σ)) *
          (M * ‖x‖ + c * ∫ r in (0 : ℝ)..σ, ψ r) := by ring
      _ = M * ‖x‖ + c * ∫ r in (0 : ℝ)..σ, ψ r := by rw [he, one_mul]
  set E : ℝ → ℝ := fun σ => M * ‖x‖ + c * ∫ r in (0 : ℝ)..σ, ψ r with hE
  have hEc : ContinuousOn E (Icc 0 τ) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := τ)
      (f := ψ) (by rw [uIcc_of_le hτ]; exact hψc.integrableOn_Icc)
    rw [uIcc_of_le hτ] at hp
    exact continuousOn_const.add (continuousOn_const.mul hp)
  have hEd : ∀ σ ∈ Ioo 0 τ, HasDerivAt E (c * ψ σ) σ := by
    intro σ hσ
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hψc.mono (Icc_subset_Icc le_rfl hσ.2.le)).intervalIntegrable_of_Icc hσ.1.le)
      ((hψc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo σ hσ)
      ((hψc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hσ))
    exact (hd.const_mul c).const_add _
  have hgr := Gronwall.le_mul_exp_of_hasDerivAt_le_Icc (C := c) hEc hEd
    (fun σ hσ => mul_le_mul_of_nonneg_left (hineq σ (Ioo_subset_Icc_self hσ)) hc0)
    (t := τ) ⟨hτ, le_rfl⟩
  have hE0 : E 0 = M * ‖x‖ := by simp [hE]
  rw [hE0] at hgr
  have hψτ : ψ τ ≤ M * ‖x‖ * Real.exp (c * τ) := (hineq τ ⟨hτ, le_rfl⟩).trans hgr
  calc ‖u τ‖ = Real.exp (ω * τ) * ψ τ := by
        simp only [hψ]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (ω * τ) * (M * ‖x‖ * Real.exp (c * τ)) :=
        mul_le_mul_of_nonneg_left hψτ (Real.exp_pos _).le
    _ = M * Real.exp ((ω + c) * τ) * ‖x‖ := by rw [add_mul, Real.exp_add]; ring

/-- If `T.IsBound M ω`, then the norm of `pertFun T B t x` is bounded above by `M * Real.exp ((ω +
M * ‖B‖) * t) * ‖x‖`. -/
private theorem pertFun_norm_le {M ω : ℝ} (hT : T.IsBound M ω) (t : ℝ) (x : X) :
    ‖pertFun T B t x‖ ≤ M * Real.exp ((ω + M * ‖B‖) * t) * ‖x‖ := by
  rcases lt_or_ge t 0 with h | ht
  · rw [pertFun_neg T B h, norm_zero]
    exact mul_nonneg (mul_nonneg hT.nonneg (Real.exp_pos _).le) (norm_nonneg _)
  exact pert_norm_le T B hT x ht (pertSol_spec T B x ht)

/-- `pertFun T B t` as a linear map. -/
private def pertLin (t : ℝ) : X →ₗ[𝕜] X where
  toFun := pertFun T B t
  map_add' := pertFun_add T B t
  map_smul' c x := by rw [RingHom.id_apply]; exact pertFun_smul T B t c x

/-- `pertFun T B t` as a bounded operator. -/
private def pertCLM (t : ℝ) : X →L[𝕜] X :=
  (pertLin T B t).mkContinuousOfExistsBound (by
    obtain ⟨M, ω, -, -, hT⟩ := T.exists_isBound
    exact ⟨_, pertFun_norm_le T B hT t⟩)

/-- The perturbed semigroup. -/
private def pertSemigroup : C0Semigroup 𝕜 X where
  toFun := pertCLM T B
  map_zero' := by
    ext x
    show pertFun T B 0 x = x
    have h := pertFun_eqn T B le_rfl x
    simpa using h
  map_add' s t hs ht := by
    ext x
    exact pertFun_add_time T B hs ht x
  continuousOn_apply' x := pertFun_continuousOn T B x

/-- Averages over `[0, h]` converge as `h ↓ 0` under a uniform closeness condition. -/
private theorem pert_avg {φ : ℝ → ℝ → X} {L : X}
    (hφ : ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ s ∈ Icc 0 h, ‖φ h s - L‖ ≤ ε)
    (hint : ∀ h, 0 < h → IntervalIntegrable (φ h) volume 0 h) :
    Tendsto (fun h => h⁻¹ • ∫ s in (0 : ℝ)..h, φ h s) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hφ (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun h hh hhd => ?_⟩
  have h0 : (0 : ℝ) < h := hh
  have hδ' : h < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos h0] at hhd
  have hconst : ∫ _ in (0 : ℝ)..h, L = h • L := by
    rw [intervalIntegral.integral_const, sub_zero]
  have heq : h⁻¹ • (∫ s in (0 : ℝ)..h, φ h s) - L = h⁻¹ • ∫ s in (0 : ℝ)..h, (φ h s - L) := by
    rw [intervalIntegral.integral_sub (hint h h0) intervalIntegrable_const, hconst, smul_sub,
      smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  have hmem : ∀ s ∈ uIoc 0 h, s ∈ Icc 0 h := fun s hs => by
    rw [uIoc_of_le h0.le] at hs; exact ⟨hs.1.le, hs.2⟩
  have hb : ‖∫ s in (0 : ℝ)..h, (φ h s - L)‖ ≤ ε / 2 * |h - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => H h h0 hδ' s (hmem s hs)
  rw [sub_zero, abs_of_pos h0] at hb
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h0]
  calc h⁻¹ * ‖∫ s in (0 : ℝ)..h, (φ h s - L)‖ ≤ h⁻¹ * (ε / 2 * h) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 h0.le)
    _ = ε / 2 := by rw [mul_comm (ε / 2) h, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
    _ < ε := by linarith

/-- `h⁻¹ ∫₀ʰ T (h − σ) B S σ x dσ → B x`. -/
private theorem pert_tendsto_D (x : X) :
    Tendsto (fun h => h⁻¹ • ∫ σ in (0 : ℝ)..h, T (h - σ) (B (pertFun T B σ x))) (𝓝[>] 0)
      (𝓝 (B x)) := by
  have hS0 : pertFun T B 0 x = x := by simpa using pertFun_eqn T B le_rfl x
  have hΨ : ContinuousOn (fun p : ℝ × ℝ => T p.1 (B (pertFun T B p.2 x))) (Ici 0 ×ˢ Ici 0) :=
    T.continuousOn_uncurry.comp (continuousOn_fst.prodMk (B.continuous.comp_continuousOn
      ((pertFun_continuousOn T B x).comp continuousOn_snd
        fun p (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) => hp.2)))
      fun p (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) => ⟨hp.1, mem_univ _⟩
  refine pert_avg (fun ε hε => ?_) (fun h hh => ?_)
  · obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1
      (hΨ (0, 0) ⟨mem_Ici.2 le_rfl, mem_Ici.2 le_rfl⟩) ε hε
    refine ⟨δ, hδ, fun h _ hhδ σ hσ => ?_⟩
    have := H (x := (h - σ, σ)) ⟨show (0 : ℝ) ≤ h - σ by linarith [hσ.2], hσ.1⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      refine max_lt ?_ ?_
      · rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2]
      · rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2])
    rw [dist_eq_norm] at this
    simp only [hS0, T.map_zero_apply] at this
    exact this.le
  · exact (hΨ.comp ((continuousOn_const.sub continuousOn_id).prodMk continuousOn_id)
      fun σ (hσ : σ ∈ Icc 0 h) => ⟨show (0 : ℝ) ≤ h - σ by linarith [hσ.2], hσ.1⟩).intervalIntegrable_of_Icc
      hh.le

/-- If `0 ≤ h`, then `h⁻¹ • (pertSemigroup T B h x - x)` equals `h⁻¹ • (T h x - x) + h⁻¹ • ∫ σ in
(0 : ℝ)..h, T (h - σ) (B (pertFun T B σ x))`. -/
private theorem pert_quot (x : X) {h : ℝ} (hh : 0 ≤ h) :
    h⁻¹ • (pertSemigroup T B h x - x) = h⁻¹ • (T h x - x) +
      h⁻¹ • ∫ σ in (0 : ℝ)..h, T (h - σ) (B (pertFun T B σ x)) := by
  show h⁻¹ • (pertFun T B h x - x) = _
  rw [pertFun_eqn T B hh x, ← smul_add]
  congr 1
  abel

/-- The infinitesimal generator takes `x` to `y` if and only if the infinitesimal generator takes
`x` to `y - B x`. -/
private theorem pert_hasGenAt_iff (x y : X) :
    (pertSemigroup T B).HasGenAt x y ↔ T.HasGenAt x (y - B x) := by
  unfold HasGenAt
  constructor
  · intro hy
    refine (hy.sub (pert_tendsto_D T B x)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [pert_quot T B x (le_of_lt hh)]
    abel
  · intro hy
    have := hy.add (pert_tendsto_D T B x)
    rw [sub_add_cancel] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [pert_quot T B x (le_of_lt hh)]

/-- `(pertSemigroup T B).generator` equals `addBounded T.generator B`. -/
private theorem pert_generator : (pertSemigroup T B).generator = addBounded T.generator B := by
  have hdom : (pertSemigroup T B).generator.domain = (addBounded T.generator B).domain := by
    ext x
    rw [mem_domain_iff, addBounded_domain, mem_domain_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, (pert_hasGenAt_iff T B x y).1 hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y + B x, (pert_hasGenAt_iff T B x (y + B x)).2 (by rwa [add_sub_cancel_right])⟩
  refine LinearPMap.ext hdom fun x hx hx' => ?_
  have h1 := (pert_hasGenAt_iff T B x _).1 ((pertSemigroup T B).hasGenAt_generator ⟨x, hx⟩)
  have h3 := T.generator_eq_of_hasGenAt hx' h1
  exact sub_eq_iff_eq_add.1 h3.symm

end Aux

/-- **Bounded perturbation theorem.** -/
theorem exists_perturbation (T : C0Semigroup 𝕜 X) {M ω : ℝ} (hT : T.IsBound M ω)
    (B : X →L[𝕜] X) :
    ∃ S : C0Semigroup 𝕜 X, S.generator = addBounded T.generator B ∧
      S.IsBound M (ω + M * ‖B‖) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, S t x = T t x + ∫ s in (0 : ℝ)..t, T (t - s) (B (S s x)) := by
  refine ⟨pertSemigroup T B, pert_generator T B, fun t _ => ?_, fun t ht x => pertFun_eqn T B ht x⟩
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hT.nonneg (Real.exp_pos _).le) fun x => pertFun_norm_le T B hT t x

end C0Semigroup
