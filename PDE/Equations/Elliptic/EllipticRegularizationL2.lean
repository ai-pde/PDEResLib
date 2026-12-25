import PDE.Equations.Elliptic.PoissonWeakSolution
import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDense

/-!
# Elliptic regularization `−εΔu_ε + u_ε = f` on `H¹₀(U)` and the limit `ε ↓ 0`

For an open set `U ⊆ ℝᵈ` (no boundedness needed), `f ∈ L²(U)` and `ε > 0`, the weak formulation
of `−εΔu + u = f` in `U`, `u = 0` on `∂U`, is

  `ε ∫_U Du·Dv + ∫_U u v = ∫_U f v`  for all `v ∈ H¹₀(U)`   (`IsWeakSolutionReg ε f u`).

* `existsUnique_weakSolutionReg`: Lax–Milgram — the form `B_ε(v,v) = ε∫|Dv|² + ∫v²` is coercive
  with constant `min ε 1` for the full `H¹` norm (Poincaré-free).
* `IsWeakSolutionReg.norm_toLp_le`: the **`L²` contraction** `‖u_ε‖_{L²} ≤ ‖f‖_{L²}` (and, by
  linearity `IsWeakSolutionReg.sub`, `‖T_ε f₁ − T_ε f₂‖ ≤ ‖f₁ − f₂‖`).
* `IsWeakSolutionReg.norm_sub_sq_le`: for data `g ∈ H¹₀(U)`, `‖u_ε − g‖²_{L²} ≤ (ε/2) ∫|Dg|²`
  (test with `u_ε − g` and use Young).
* `tendsto_weakSolutionReg`: **`u_ε → f` strongly in `L²(U)` as `ε ↓ 0`**, by density of
  `C_c^∞(U) ⊆ H¹₀(U)` in `L²(U)` (`Sobolev.exists_test_eLpNorm_sub_le`) and the contraction.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The `L²` pairing `(u, v) ↦ ⟪u, v⟫_{L²}` as a continuous bilinear map on `H¹₀(U)`. -/
noncomputable def l2PairingH1CLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (WkpU.toLpCLM.comp (WkpU0 d 1 2 U hU).subtypeL)
    (WkpU.toLpCLM.comp (WkpU0 d 1 2 U hU).subtypeL)

theorem l2PairingH1CLM_apply (u v : H1U0 d U hU) :
    l2PairingH1CLM (hU := hU) u v = ⟪WkpU.toLp u.val, WkpU.toLp v.val⟫_ℝ := rfl

/-- The form `B_ε(u,v) = ε ∫ Du·Dv + ∫ uv` of `−εΔ + 1` on `H¹₀(U)`. -/
noncomputable def regFormCLM (ε : ℝ) : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  ε • dirichletFormCLM (hU := hU) + l2PairingH1CLM (hU := hU)

theorem regFormCLM_apply (ε : ℝ) (u v : H1U0 d U hU) :
    regFormCLM (hU := hU) ε u v
      = ε * dirichletForm u.val v.val + ⟪WkpU.toLp u.val, WkpU.toLp v.val⟫_ℝ := by
  rw [regFormCLM, add_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul,
    dirichletFormCLM_apply, l2PairingH1CLM_apply]

/-- **Weak solution of `−εΔu + u = f`, `u = 0` on `∂U`**: `u ∈ H¹₀(U)` with
`ε ∫ Du·Dv + ∫ uv = ∫ f v` for all `v ∈ H¹₀(U)`. -/
def IsWeakSolutionReg (ε : ℝ) (f : Lp ℝ 2 (μU d U)) (u : H1U0 d U hU) : Prop :=
  ∀ v : H1U0 d U hU,
    ε * dirichletForm u.val v.val + ⟪WkpU.toLp u.val, WkpU.toLp v.val⟫_ℝ = ⟪f, WkpU.toLp v.val⟫_ℝ

/-- `‖v‖²_{H¹} = ‖v‖²_{L²} + ∫|Dv|²`. -/
theorem norm_sq_eq_toLp_add_dirichletEnergy_H1U0 (v : H1U0 d U hU) :
    ‖v‖ ^ 2 = ‖WkpU.toLp v.val‖ ^ 2 + dirichletEnergy v.val := by
  rw [H1_norm_sq_split v, ← dirichletEnergy_eq_sum_multiIndex]

/-- **Coercivity of `B_ε`** (Poincaré-free): `B_ε(v,v) ≥ min(ε,1) ‖v‖²_{H¹}`. -/
theorem regForm_coercive_bound (ε : ℝ) (v : H1U0 d U hU) :
    min ε 1 * ‖v‖ ^ 2 ≤ regFormCLM (hU := hU) ε v v := by
  rw [regFormCLM_apply, dirichletForm_self, real_inner_self_eq_norm_sq,
    norm_sq_eq_toLp_add_dirichletEnergy_H1U0]
  have hE := dirichletEnergy_nonneg v.val
  have hL : 0 ≤ ‖WkpU.toLp v.val‖ ^ 2 := sq_nonneg _
  have h1 : min ε 1 * dirichletEnergy v.val ≤ ε * dirichletEnergy v.val :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hE
  have h2 : min ε 1 * ‖WkpU.toLp v.val‖ ^ 2 ≤ 1 * ‖WkpU.toLp v.val‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hL
  linarith

/-- **Existence and uniqueness** of the weak solution of `−εΔu + u = f`, `u = 0` on `∂U`, for
`ε > 0` and `f ∈ L²(U)` (Lax–Milgram). -/
theorem existsUnique_weakSolutionReg {ε : ℝ} (hε : 0 < ε) (f : Lp ℝ 2 (μU d U)) :
    ∃! u : H1U0 d U hU, IsWeakSolutionReg ε f u := by
  have h := laxMilgram_of_coercive (regFormCLM (hU := hU) ε) (lt_min hε one_pos)
    (regForm_coercive_bound ε) (L2ToHinvCLM f)
  refine (existsUnique_congr fun u => forall_congr' fun v => ?_).mp h
  rw [regFormCLM_apply, L2ToHinvCLM_apply]

/-- **`L²` contraction**: `‖u_ε‖_{L²} ≤ ‖f‖_{L²}`. -/
theorem IsWeakSolutionReg.norm_toLp_le {ε : ℝ} (hε : 0 ≤ ε) {f : Lp ℝ 2 (μU d U)}
    {u : H1U0 d U hU} (hu : IsWeakSolutionReg ε f u) : ‖WkpU.toLp u.val‖ ≤ ‖f‖ := by
  have h := hu u
  rw [dirichletForm_self, real_inner_self_eq_norm_sq] at h
  have hE := dirichletEnergy_nonneg u.val
  have hcs := real_inner_le_norm f (WkpU.toLp u.val)
  by_cases h0 : ‖WkpU.toLp u.val‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖WkpU.toLp u.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hεE : 0 ≤ ε * dirichletEnergy u.val := mul_nonneg hε hE
    have : ‖WkpU.toLp u.val‖ * ‖WkpU.toLp u.val‖ ≤ ‖f‖ * ‖WkpU.toLp u.val‖ := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos

theorem toLp_sub_H1U0 (u u' : H1U0 d U hU) :
    WkpU.toLp (u - u').val = WkpU.toLp u.val - WkpU.toLp u'.val := by
  rw [Submodule.coe_sub]
  exact map_sub WkpU.toLpCLM u.val u'.val

theorem dirichletForm_sub_left_H1U0 (u u' v : H1U0 d U hU) :
    dirichletForm (u - u').val v.val = dirichletForm u.val v.val - dirichletForm u'.val v.val := by
  rw [← dirichletFormCLM_apply, map_sub, sub_apply, dirichletFormCLM_apply,
    dirichletFormCLM_apply]

/-- **Linearity**: the difference of two weak solutions solves the problem with the difference of
the data. -/
theorem IsWeakSolutionReg.sub {ε : ℝ} {f g : Lp ℝ 2 (μU d U)} {u u' : H1U0 d U hU}
    (hu : IsWeakSolutionReg ε f u) (hu' : IsWeakSolutionReg ε g u') :
    IsWeakSolutionReg ε (f - g) (u - u') := by
  intro v
  have h1 := hu v
  have h2 := hu' v
  rw [dirichletForm_sub_left_H1U0, toLp_sub_H1U0, inner_sub_left, inner_sub_left]
  linarith

/-- **Convergence for `H¹₀` data**: if `u_ε` solves the problem with datum `g ∈ H¹₀(U)`, then
`‖u_ε − g‖²_{L²} ≤ (ε/2) ∫|Dg|²`. -/
theorem IsWeakSolutionReg.norm_sub_sq_le {ε : ℝ} (hε : 0 < ε) (g : H1U0 d U hU)
    {u : H1U0 d U hU} (hu : IsWeakSolutionReg ε (WkpU.toLp g.val) u) :
    ‖WkpU.toLp u.val - WkpU.toLp g.val‖ ^ 2 ≤ ε / 2 * dirichletEnergy g.val := by
  set w := u - g with hw_def
  -- the equation for `w = u − g`: `ε a(w,v) + ⟪w,v⟫ = −ε a(g,v)`
  have hw : ∀ v : H1U0 d U hU,
      ε * dirichletForm w.val v.val + ⟪WkpU.toLp w.val, WkpU.toLp v.val⟫_ℝ
        = -(ε * dirichletForm g.val v.val) := by
    intro v
    have h := hu v
    rw [hw_def, dirichletForm_sub_left_H1U0, toLp_sub_H1U0, inner_sub_left]
    linarith
  have h := hw w
  rw [dirichletForm_self, real_inner_self_eq_norm_sq] at h
  have hcs := sq_dirichletForm_le g.val w.val
  have hEg := dirichletEnergy_nonneg g.val
  have hEw := dirichletEnergy_nonneg w.val
  -- `|a(g,w)| ≤ (E(g) + E(w))/2`
  have hsq : dirichletForm g.val w.val ^ 2 ≤ ((dirichletEnergy g.val + dirichletEnergy w.val) / 2) ^ 2 := by
    refine hcs.trans ?_
    nlinarith [sq_nonneg (dirichletEnergy g.val - dirichletEnergy w.val)]
  have hB0 : 0 ≤ (dirichletEnergy g.val + dirichletEnergy w.val) / 2 := by positivity
  have hneg : -(dirichletForm g.val w.val) ≤ (dirichletEnergy g.val + dirichletEnergy w.val) / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hmul : ε * (-(dirichletForm g.val w.val))
      ≤ ε * ((dirichletEnergy g.val + dirichletEnergy w.val) / 2) :=
    mul_le_mul_of_nonneg_left hneg hε.le
  have hεEw : 0 ≤ ε * dirichletEnergy w.val := mul_nonneg hε.le hEw
  have hwL : ‖WkpU.toLp w.val‖ ^ 2 ≤ ε / 2 * dirichletEnergy g.val := by nlinarith
  rw [hw_def, toLp_sub_H1U0] at hwL
  exact hwL

/-- **Strong `L²` convergence `u_ε → f` as `ε ↓ 0`**: if `u_ε ∈ H¹₀(U)` is the weak solution of
`−εΔu_ε + u_ε = f` for every `ε > 0`, then `u_ε → f` in `L²(U)`. -/
theorem tendsto_weakSolutionReg (f : Lp ℝ 2 (μU d U)) (u : ℝ → H1U0 d U hU)
    (hu : ∀ ε : ℝ, 0 < ε → IsWeakSolutionReg ε f (u ε)) :
    Tendsto (fun ε => WkpU.toLp (u ε).val) (𝓝[>] 0) (𝓝 f) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  -- approximate `f` in `L²` by a test function `ψ ∈ C_c^∞(U) ⊆ H¹₀(U)`
  obtain ⟨ψ, hψ, hψf⟩ := Sobolev.exists_test_eLpNorm_sub_le hU (p := 2) one_le_two
    ENNReal.ofNat_ne_top (Lp.memLp f) (η := ENNReal.ofReal (δ / 3))
    (ENNReal.ofReal_pos.mpr hδ3).ne'
  set g : H1U0 d U hU := ⟨testFn hψ, testFn_mem_WkpU0 hψ⟩ with hg_def
  have hg_coe : ⇑(WkpU.toLp g.val) =ᵐ[μU d U] ψ :=
    (WkpU.memLp g.val).coeFn_toLp.trans (ccClass_coe hψ.2.2.continuous hψ.1)
  have hfg : ‖f - WkpU.toLp g.val‖ ≤ δ / 3 := by
    rw [Lp.norm_def]
    have hcongr : eLpNorm (⇑(f - WkpU.toLp g.val)) 2 (μU d U)
        = eLpNorm (fun x => f x - ψ x) 2 (μU d U) := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub f (WkpU.toLp g.val), hg_coe] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [hcongr]
    exact ENNReal.toReal_le_of_le_ofReal hδ3.le hψf
  set Eg := dirichletEnergy g.val with hEg_def
  have hEg0 : 0 ≤ Eg := dirichletEnergy_nonneg _
  refine ⟨2 * (δ / 3) ^ 2 / (Eg + 1), by positivity, fun ε hε hεδ => ?_⟩
  have hε' : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε'] at hεδ
  obtain ⟨ug, hug, -⟩ := existsUnique_weakSolutionReg (hU := hU) hε' (WkpU.toLp g.val)
  -- contraction: `‖u_ε(f) − u_ε(g)‖ ≤ ‖f − g‖`
  have h1 : ‖WkpU.toLp (u ε).val - WkpU.toLp ug.val‖ ≤ ‖f - WkpU.toLp g.val‖ := by
    have hsub := (hu ε hε').sub hug
    have := hsub.norm_toLp_le hε'.le
    rwa [toLp_sub_H1U0] at this
  -- `‖u_ε(g) − g‖ < δ/3`
  have h2 : ‖WkpU.toLp ug.val - WkpU.toLp g.val‖ < δ / 3 := by
    have hsq := hug.norm_sub_sq_le hε' g
    have hlt : ε / 2 * Eg < (δ / 3) ^ 2 := by
      have hEg1 : 0 < Eg + 1 := by linarith
      have h := (lt_div_iff₀ hEg1).mp hεδ
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hδ3.le (hsq.trans_lt hlt)
  calc dist (WkpU.toLp (u ε).val) f = ‖WkpU.toLp (u ε).val - f‖ := dist_eq_norm _ _
    _ ≤ ‖WkpU.toLp (u ε).val - WkpU.toLp ug.val‖ + ‖WkpU.toLp ug.val - f‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖WkpU.toLp (u ε).val - WkpU.toLp ug.val‖
        + (‖WkpU.toLp ug.val - WkpU.toLp g.val‖ + ‖WkpU.toLp g.val - f‖) := by
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ / 3 + (δ / 3 + δ / 3) := by
        have h3 : ‖WkpU.toLp g.val - f‖ ≤ δ / 3 := by rw [norm_sub_rev]; exact hfg
        linarith [h1.trans hfg]
    _ = δ := by ring

end Elliptic
