import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Solution

/-!
# Construction: Gaussian decay in velocity of the constructed solution

BCGJVY (10.11), Remark 10.3: `F = M + M₁^{1/2} F̃` with `F̃` bounded (weighted Sobolev embedding,
`phase_pointwise_le`, and the bound (9.13), `constructed_Yn_le`) gives
`F(s, X, V) ≲ µ(V̊)^{1/2} ≲ e^{−κ|V|²}` uniformly in `s ≥ 0` and `X` (`C̄_s ≤ K`, `|Ū| ≲ C̄_s`).
In physical variables `V = (1 − t)^{1−1/r} v`, so the Gaussian rate is uniform on `[0, T]`, `T < 1`.

A standalone corollary about the constructed solution (user decision 2026-11-18): it is not part
of the headline `landau_implosion`, which matches BCGJVY Theorem 1.1 (the paper states this decay in
§10, not in Theorem 1.1).

## Main statements

* `constructed_gaussian_of_two_le`: `F(s, X, V) ≤ c e^{−κ|V|²}` for `s ≥ 0`;
* `solf_gaussian_of_two_le`: `f(t, x, v) ≤ c e^{−K|v|²}` for `t ∈ [0, T]`, `T < 1`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-- `µ(w) ≤ e^{−(5/6)|w|²}`. -/
theorem mu_le_exp_gaussianDecay (w : Vel 3) : mu w ≤ Real.exp (-(5 / 6) * ‖w‖ ^ 2) := by
  rw [mu_eq_gauss]
  have h1 : (2 * π * (3 / 5) : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)
  have h3 : 0 ≤ gauss (5 / 6) w := (Real.exp_pos _).le
  calc _ ≤ 1 * gauss (5 / 6) w := mul_le_mul_of_nonneg_right h1 h3
    _ = _ := by rw [one_mul]; rfl

/-- **`µ(V̊)^{1/2}` is a Gaussian in `V`**, uniformly over siblings, `s ≥ 0` and `X`
(`C̄_s ≤ K` for `s ≥ 0`, `|Ū| ≤ K_U C̄_s`). -/
theorem sqrt_mu_Vring_le (B : Background) : ∃ c κ : ℝ, 0 < κ ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X V, √(mu (B'.Vring s X V)) ≤ c * Real.exp (-κ * ‖V‖ ^ 2) := by
  obtain ⟨cb, Kb, hcb, hKb, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨KU, hKU0, hKU⟩ := Background.SpAux.Ubar_le B
  refine ⟨Real.exp (5 / 12 * KU ^ 2), 5 / (24 * Kb ^ 2), by positivity,
    fun B' hB s hs X V => ?_⟩
  have hC := B'.Cs_pos s X
  have hCK : B'.Cs s X ≤ Kb := (hb B' hB s X).2 hs
  have hU := hKU B' hB s X
  -- `|V̊| ≥ |V|/K − K_U`
  have hVr : ‖V‖ / Kb - KU ≤ ‖B'.Vring s X V‖ := by
    unfold Background.Vring
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
    have h1 : ‖V‖ - ‖B'.Ubar X‖ ≤ ‖V - B'.Ubar X‖ := norm_sub_norm_le _ _
    have h2 : ‖V‖ / Kb ≤ ‖V‖ / B'.Cs s X := div_le_div_of_nonneg_left (norm_nonneg _) hC hCK
    have h3 : ‖B'.Ubar X‖ / B'.Cs s X ≤ KU := by rw [div_le_iff₀ hC]; linarith
    calc ‖V‖ / Kb - KU ≤ ‖V‖ / B'.Cs s X - ‖B'.Ubar X‖ / B'.Cs s X := by linarith
      _ = (B'.Cs s X)⁻¹ * (‖V‖ - ‖B'.Ubar X‖) := by field_simp
      _ ≤ (B'.Cs s X)⁻¹ * ‖V - B'.Ubar X‖ :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hC).le
  have hsq : (‖V‖ / Kb) ^ 2 / 2 - KU ^ 2 ≤ ‖B'.Vring s X V‖ ^ 2 := by
    have ha : 0 ≤ ‖V‖ / Kb := div_nonneg (norm_nonneg _) hKb.le
    have hy : 0 ≤ ‖B'.Vring s X V‖ := norm_nonneg _
    rcases le_total 0 (‖V‖ / Kb - KU) with h | h
    · have h4 := pow_le_pow_left₀ h hVr 2
      nlinarith [sq_nonneg (‖V‖ / Kb - 2 * KU)]
    · nlinarith
  have hexp : Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2) =
      Real.exp (-(5 / 12) * ‖B'.Vring s X V‖ ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc √(mu (B'.Vring s X V)) ≤ √(Real.exp (-(5 / 6) * ‖B'.Vring s X V‖ ^ 2)) :=
        Real.sqrt_le_sqrt (mu_le_exp_gaussianDecay _)
    _ = Real.exp (-(5 / 12) * ‖B'.Vring s X V‖ ^ 2) := by
        rw [hexp, Real.sqrt_sq (Real.exp_pos _).le]
    _ ≤ Real.exp (-(5 / 12) * ((‖V‖ / Kb) ^ 2 / 2 - KU ^ 2)) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (5 / 12 * KU ^ 2) * Real.exp (-(5 / (24 * Kb ^ 2)) * ‖V‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring

section Construction

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- **Gaussian decay of the constructed solution for `k ≥ 2`** (BCGJVY (10.11)): as in
`constructed_bounded_of_two_le`, `M₁^{1/2}|F̃| ≲ µ(V̊)^{1/2}` (now keeping the factor
`µ(V̊)` of `M₁ = C̄_s^{−3}µ(V̊)`), `M = µ(V̊) ≤ µ(V̊)^{1/2}`, and `sqrt_mu_Vring_le`. -/
theorem constructed_gaussian_of_two_le (h2 : 2 ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)}
    {C : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∃ c κ : ℝ, 0 < κ ∧ ∀ s, 0 ≤ s → ∀ X V,
      solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm s X V ≤
        c * Real.exp (-κ * ‖V‖ ^ 2) := by
  obtain ⟨Cp, hCp0, hCp⟩ := phase_pointwise_le B Wt (etaBar B.r) Par.ν_pos Par.ν_le_one
    (k := 2 * Par.k + 2) (by omega)
  obtain ⟨K, hK0, hK⟩ := constructed_Yn_le H C
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨cg, κ, hκ, hg⟩ := sqrt_mu_Vring_le B
  refine ⟨(1 + √Cp * (cb ^ 3)⁻¹ * K) * cg, κ, hκ, fun s hs X V => ?_⟩
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hfam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hA2 := (H.A2_solves W1 hfam).1
  have hWr : IsMacroRegular (etaBar B.r) (W1 s + H.A2 W1 s) :=
    Background.isMacroRegular_add_bs (hfam.2.1 s).1 (hA2.2.1 s).1
  have hsmG : PhaseCalc.Sm (fun X V => Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V) :=
    (hcon.system.2.1.isPhaseRegular s).1.add (Background.FMAux.sm_FM B' s hWr.1)
  obtain ⟨G, hG⟩ : ∃ G, G = Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V := ⟨_, rfl⟩
  have hδ := hcon.delta_pos
  have hδl : δ ^ ell ≤ 1 := Real.rpow_le_one hδ.le hcon.delta_le ell_pos.le
  have hδl0 : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ.le _
  have hj := bracket_pos X
  have hC := B'.Cs_pos s X
  obtain ⟨a, ha⟩ : ∃ a, a = (B'.Cs s X ^ 3)⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨J, hJ⟩ : ∃ J, J = bracket X ^ (3 * (B.r - 1)) := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; exact Real.rpow_pos_of_pos hj _
  -- `a ≤ c⁻³ J`
  have haJ : a ≤ (cb ^ 3)⁻¹ * J := by
    have h1 : cb * bracket X ^ (-B.r + 1) ≤ B'.Cs s X := (hb B' hB s X).1
    have hp : 0 < cb * bracket X ^ (-B.r + 1) := mul_pos hcb (Real.rpow_pos_of_pos hj _)
    have h3 : (B'.Cs s X ^ 3)⁻¹ ≤ ((cb * bracket X ^ (-B.r + 1)) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le h1 3)
    rw [ha]
    refine h3.trans (le_of_eq ?_)
    rw [mul_pow, mul_inv, hJ, ← Real.rpow_natCast (bracket X ^ (-B.r + 1)) 3,
      ← Real.rpow_mul hj.le, ← Real.rpow_neg hj.le]
    congr 2; push_cast; ring
  have hjJ : bracket X ^ (-(etaBar B.r + 3)) * J ^ 2 = 1 := by
    rw [hJ, ← Real.rpow_natCast, ← Real.rpow_mul hj.le, ← Real.rpow_add hj]
    unfold etaBar; push_cast; ring_nf; exact Real.rpow_zero _
  -- the pointwise bound on `F̃`
  have h1 := (hCp B' hB s hs _ hsmG X V).trans
    (mul_le_mul' le_rfl (hK δ hR W1 Fm hcon s hs))
  have hjη := Real.rpow_nonneg hj.le (-(etaBar B.r + 3))
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  -- `M₁ = a µ(V̊)`, `M = µ(V̊)`
  obtain ⟨m, hm⟩ : ∃ m, m = mu (B'.Vring s X V) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact (Implosion.mu_pos_lb _).le
  have hm1 : m ≤ 1 := by rw [hm]; exact lwp_mu_le_one _
  have hM1 : B'.M1 s X V = a * m := by rw [B'.M1_eq_mu, ha, hm, inv_pow]
  have hM1' : 0 ≤ B'.M1 s X V := by rw [hM1]; positivity
  set c' := √Cp * (cb ^ 3)⁻¹ * K with hc'
  have hc'0 : 0 ≤ c' := by positivity
  have hsq : (√(B'.M1 s X V) * G) ^ 2 ≤ c' ^ 2 * m := by
    rw [mul_pow, Real.sq_sqrt hM1', hM1]
    have hG2 : G ^ 2 ≤ Cp * bracket X ^ (-(etaBar B.r + 3)) * a * (K * δ ^ ell) ^ 2 := by
      rw [hG, ha]; exact h1
    have hKd : (K * δ ^ ell) ^ 2 ≤ K ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδl hK0
      nlinarith [mul_nonneg hK0 hδl0]
    calc a * m * G ^ 2 ≤ a * m * (Cp * bracket X ^ (-(etaBar B.r + 3)) * a * K ^ 2) := by
          gcongr
          exact hG2.trans (mul_le_mul_of_nonneg_left hKd (by positivity))
      _ = m * (Cp * bracket X ^ (-(etaBar B.r + 3)) * a ^ 2 * K ^ 2) := by ring
      _ ≤ m * (Cp * bracket X ^ (-(etaBar B.r + 3)) * ((cb ^ 3)⁻¹ * J) ^ 2 * K ^ 2) := by
          gcongr
      _ = c' ^ 2 * m * (bracket X ^ (-(etaBar B.r + 3)) * J ^ 2) := by
          rw [hc', mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCp0]; ring
      _ = c' ^ 2 * m := by rw [hjJ, mul_one]
  have hlin : √(B'.M1 s X V) * G ≤ c' * √m := by
    calc √(B'.M1 s X V) * G ≤ |√(B'.M1 s X V) * G| := le_abs_self _
      _ = √((√(B'.M1 s X V) * G) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(c' ^ 2 * m) := Real.sqrt_le_sqrt hsq
      _ = c' * √m := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc'0]
  have hM : B'.M s X V ≤ √m := by
    rw [B'.M_eq_mu, ← hm]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hgm : √m ≤ cg * Real.exp (-κ * ‖V‖ ^ 2) := by rw [hm]; exact hg B' hB s hs X V
  have e : solF H B' W1 Fm s X V = B'.M s X V + √(B'.M1 s X V) * G := by rw [hG]; rfl
  rw [e]
  have hs0 : 0 ≤ √m := Real.sqrt_nonneg _
  calc B'.M s X V + √(B'.M1 s X V) * G ≤ (1 + c') * √m := by linarith
    _ ≤ (1 + c') * (cg * Real.exp (-κ * ‖V‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hgm (by linarith)
    _ = _ := by rw [hc']; ring

/-- **Gaussian decay in physical variables**: for `T < 1`, `f(t, x, v) ≤ c e^{−K|v|²}` on
`[0, T] × ℝ³ × ℝ³` (`V = (1 − t)^{1−1/r} v` with `(1 − t)^{1−1/r} ≥ (1 − T)^{1−1/r}`). -/
theorem solf_gaussian_of_two_le (h2 : 2 ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)}
    {C : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∀ T < (1 : ℝ), ∃ c K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 T, ∀ x v,
      solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm t x v ≤
        c * Real.exp (-K * ‖v‖ ^ 2) := by
  obtain ⟨c, κ, hκ, hF⟩ := constructed_gaussian_of_two_le H h2 hcon
  intro T hT
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hT1 : 0 < 1 - T := by linarith
  have hcv : 0 < -B'.cv := by
    have h1 : 1 < B'.r := B'.P.one_lt_r
    have : 1 / B'.r < 1 := (div_lt_one (by linarith)).mpr h1
    simp only [Background.cv]; linarith
  refine ⟨max c 0, κ * ((1 - T) ^ (-B'.cv)) ^ 2,
    mul_pos hκ (pow_pos (Real.rpow_pos_of_pos hT1 _) 2), fun t ht x v => ?_⟩
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have hs : 0 ≤ -Real.log (1 - t) :=
    neg_nonneg.mpr (Real.log_nonpos h1.le (by linarith [ht.1]))
  have hlo : (1 - T) ^ (-B'.cv) ≤ (1 - t) ^ (-B'.cv) :=
    Real.rpow_le_rpow hT1.le (by linarith [ht.2]) hcv.le
  have hpos := Real.rpow_pos_of_pos hT1 (-B'.cv)
  have hF' := hF _ hs ((1 - t) ^ (-B'.cx) • x) ((1 - t) ^ (-B'.cv) • v)
  simp only [solf, ssLift, Real.rpow_zero, one_mul]
  refine hF'.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h1 _)]
  have hE : Real.exp (-κ * ((1 - t) ^ (-B'.cv) * ‖v‖) ^ 2) ≤
      Real.exp (-(κ * ((1 - T) ^ (-B'.cv)) ^ 2) * ‖v‖ ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have := pow_le_pow_left₀ hpos.le hlo 2
    have hv := sq_nonneg ‖v‖
    nlinarith [mul_le_mul_of_nonneg_right this hv]
  calc c * Real.exp (-κ * ((1 - t) ^ (-B'.cv) * ‖v‖) ^ 2) ≤
        max c 0 * Real.exp (-κ * ((1 - t) ^ (-B'.cv) * ‖v‖) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (le_max_right _ _)

end Construction

end KineticTheory.Landau.Implosion

end
