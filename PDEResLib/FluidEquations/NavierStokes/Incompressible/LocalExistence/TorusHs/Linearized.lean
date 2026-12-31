import PDEResLib.Galerkin.Parabolic.EnergyBound
import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.TorusHs.Space

/-!
# The linearized Navier–Stokes equations on `𝕋ᵈ` in `Hˢ`

Copied from `Galerkin/Tests/Problem106/Linear.lean`; declarations renamed.

For `d ≥ 2`, `s > d/2 + 1`, viscosity `ν > 0`, a real divergence-free drift `v : ℝ → Hˢ_σ`
(strongly measurable, `‖v(t)‖_{Hˢ} ≤ K`) and `u₀ ∈ Hˢ_σ`:

  `∂ₜu + ℙ((v·∇)u) = νΔu`,  `div u = 0`,  `u(0) = u₀`.

**Theorem** (`linNS_existence`). There is `u ∈ L²(0,T; H^{s+1}_σ)` solving
`u(t) = u₀ − ∫₀ᵗ (ℙ((v·∇)u) − νΔu)` in `H^{s−1}` for a.e. `t` (`IsLinNSSolution`), with a continuous
representative `uc ∈ C([0,T]; Hˢ_σ)`, `uc(0) = u₀`, and `‖uc(t)‖²_{Hˢ} ≤ e^{2CKT} ‖u₀‖²`
(`C = transportEnergyConst d hs`, **independent of `ν`**).

Proof: the Gelfand triple `H^{s+1}_σ ⊂ Hˢ_σ` and basis of the linearized Euler problem
(`solenoidalTriple`, `exists_solenoidalBasis`);
the form `a(t; u, w) = ν⟨∇u, ∇w⟩_{Hˢ} + Re⟨(v(t)·∇)u, w⟩_{Hˢ}` (`linNSForm`) is a `ParabolicForm`
(`parabolicForm_linNS`: Gårding from `sum_norm_partialDeriv_sq` and `re_inner_transport_ge`) with
`a(t; w, w) ≥ −CK‖w‖²_{Hˢ}` (`linNSForm_lower`); the abstract theorem
`exists_unique_pointwiseSolution`, the energy bound `norm_sq_le_of_lower` and the primitive identity
`exists_primitive` (Galerkin/Parabolic/EnergyBound.lean); pointwise ⇒ strong as in
the linearized Euler problem (`isLinEulerSolution_of_pointwise`: `inner_eq_rpair_linEuler`,
`rpair_leray`,
`intervalIntegral_mem_sigma`, `eq_zero_of_re_pair`) with `pair_inclusion_laplacian` for the viscous
term.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

section LinNSForm

variable {d : Type*} [Fintype d] {s : ℝ}

variable (d s) in
/-- The viscous form `⟨∇u, ∇w⟩_{Hˢ} = Σⱼ Re⟨∂ⱼu, ∂ⱼw⟩_{Hˢ}` on `H^{s+1}_σ`. -/
noncomputable def viscForm : Solenoidal d (s + 1) →L[ℝ] Solenoidal d (s + 1) →L[ℝ] ℝ :=
  ∑ j : d, (innerSL ℝ (E := VectorField d (s + 1 - 1))).bilinearComp
    (((partialDeriv (d := d) (s := s + 1) j).restrictScalars ℝ).comp
        (solenoidal d (s + 1)).subtypeL)
    (((partialDeriv (d := d) (s := s + 1) j).restrictScalars ℝ).comp
        (solenoidal d (s + 1)).subtypeL)

/-- The transport form `Re⟨(v·∇)u, w⟩_{Hˢ}` on `H^{s+1}_σ`. -/
noncomputable def transportForm (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (v : Solenoidal d s) :
    Solenoidal d (s + 1) →L[ℝ] Solenoidal d (s + 1) →L[ℝ] ℝ :=
  (innerSL ℝ (E := VectorField d s)).bilinearComp
    (((transport (r := s) (by linarith) le_rfl (v : VectorField d s)).restrictScalars ℝ).comp
      (solenoidal d (s + 1)).subtypeL)
    (((VectorField.inclusion (d := d) (t := s) (s := s + 1) (by linarith)).restrictScalars ℝ).comp
      (solenoidal d (s + 1)).subtypeL)

/-- The form `a(t; u, w) = ν⟨∇u, ∇w⟩_{Hˢ} + Re⟨(v(t)·∇)u, w⟩_{Hˢ}`. -/
noncomputable def linNSForm (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (v : ℝ → Solenoidal d s)
    (t : ℝ) : Solenoidal d (s + 1) →L[ℝ] Solenoidal d (s + 1) →L[ℝ] ℝ :=
  ν • viscForm d s + transportForm hs (v t)

/-- Inclusions between equal exponents are isometric and preserve inner products. -/
private theorem incl_of_eq {t t' : ℝ} (e : t = t') (h : t ≤ t') (x : VectorField d t') :
    ‖(VectorField.inclusion h x : VectorField d t)‖ = ‖x‖ ∧
      ∀ y : VectorField d t', ⟪(VectorField.inclusion h x : VectorField d t), VectorField.inclusion
          h y⟫_ℂ = ⟪x, y⟫_ℂ := by
  subst e
  have hid : ∀ z : VectorField d t, VectorField.inclusion h z = z := fun z ↦ ext_coeff fun i k ↦
      coeff_inclusion h z i k
  exact ⟨by rw [hid], fun y ↦ by rw [hid, hid]⟩

/-- `viscForm d s u w` expands as the sum `∑ j, (⟪partialDeriv (s := s + 1) j (u : VectorField d
(s + 1)), partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re`. -/
private theorem viscForm_apply (u w : Solenoidal d (s + 1)) :
    viscForm d s u w = ∑ j, (⟪partialDeriv (s := s + 1) j (u : VectorField d (s + 1)),
      partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re := by
  rw [viscForm, sum_apply, sum_apply]
  rfl

/-- The real transport form is the real part of the Sobolev inner product of the transported field
with the test field. -/
private theorem transportForm_apply (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (x : Solenoidal d s)
    (u w : Solenoidal d (s + 1)) :
    transportForm hs x u w = (⟪transport (r := s) (by linarith) le_rfl (x : VectorField d s)
      (u : VectorField d (s + 1)), VectorField.inclusion (t := s) (by linarith)
          (w : VectorField d (s + 1))⟫_ℂ).re := rfl

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `linNSForm hs ν v t u w` equals `ν * ∑ j,
(⟪partialDeriv (s := s + 1) j (u : VectorField d (s + 1)), partialDeriv (s := s + 1) j (w :
VectorField d (s + 1))⟫_ℂ).re + transportForm hs (v t) u w`. -/
private theorem linNSForm_apply (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ)
    (v : ℝ → Solenoidal d s) (t : ℝ) (u w : Solenoidal d (s + 1)) :
    linNSForm hs ν v t u w = ν * ∑ j, (⟪partialDeriv (s := s + 1) j (u : VectorField d (s + 1)),
      partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re + transportForm hs (v t) u w :=
          by
  rw [linNSForm, add_apply, add_apply,
    smul_apply, smul_apply, viscForm_apply, smul_eq_mul]

/-- `Σⱼ ‖∂ⱼu‖² ≤ (2π‖u‖)²` (from `sum_norm_partialDeriv_sq`). -/
private theorem sum_norm_pderiv_le (u : VectorField d (s + 1)) :
    ∑ j, ‖partialDeriv j u‖ ^ 2 ≤ (2 * Real.pi * ‖u‖) ^ 2 := by
  rw [sum_norm_partialDeriv_sq]
  have key : ∀ a b : ℝ, 4 * Real.pi ^ 2 * (a ^ 2 - b ^ 2) ≤ (2 * Real.pi * a) ^ 2 := fun a b ↦ by
    nlinarith [mul_nonneg (sq_nonneg Real.pi) (sq_nonneg b)]
  exact key _ _

/-- The viscous form is bounded: `|Σⱼ Re⟨∂ⱼu, ∂ⱼw⟩| ≤ 4π² ‖u‖ ‖w‖`. -/
private theorem abs_visc_le (u w : VectorField d (s + 1)) :
    |∑ j, (⟪partialDeriv j u, partialDeriv j w⟫_ℂ).re| ≤ 4 * Real.pi ^ 2 * ‖u‖ * ‖w‖ := by
  have h1 : |∑ j, (⟪partialDeriv j u, partialDeriv j w⟫_ℂ).re| ≤ ∑ j, ‖partialDeriv j u‖ *
      ‖partialDeriv j w‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖partialDeriv j u‖)
    (fun j ↦ ‖partialDeriv j w‖)
  refine h1.trans ((pow_le_pow_iff_left₀ (Finset.sum_nonneg fun j _ ↦ by positivity)
    (by positivity) two_ne_zero).1 ?_)
  calc _ ≤ _ := h2
    _ ≤ (2 * Real.pi * ‖u‖) ^ 2 * (2 * Real.pi * ‖w‖) ^ 2 :=
        mul_le_mul (sum_norm_pderiv_le u) (sum_norm_pderiv_le w) (by positivity) (by positivity)
    _ = _ := by ring

/-- `Σⱼ Re⟨∂ⱼw, ∂ⱼw⟩ = 4π²(‖w‖² − ‖ιw‖²)`. -/
private theorem visc_self (w : Solenoidal d (s + 1)) :
    ∑ j, (⟪partialDeriv (s := s + 1) j (w : VectorField d (s + 1)),
        partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re
      = 4 * Real.pi ^ 2 * (‖w‖ ^ 2 - ‖(solenoidalTriple d s).ι w‖ ^ 2) := by
  have h1 : ∀ j, (⟪partialDeriv (s := s + 1) j (w : VectorField d (s + 1)),
      partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re = ‖partialDeriv (s := s + 1) j
          (w : VectorField d (s + 1))‖
          ^ 2 :=
    fun j ↦ by rw [← real_inner_eq, real_inner_self_eq_norm_sq]
  have h2 : ‖(solenoidalTriple d s).ι w‖
      = ‖(VectorField.inclusion (t := s + 1 - 1) (by linarith) (w : VectorField d (s + 1)) :
          VectorField d (s + 1 - 1))‖ := by
    rw [← (incl_of_eq (t := s) (t' := s + 1 - 1) (by ring) (by linarith) _).1,
        VectorField.inclusion_inclusion]
    rfl
  simp only [h1, h2]
  exact sum_norm_partialDeriv_sq _

/-- The linearized Navier–Stokes form is a `ParabolicForm` on `H^{s+1}_σ ⊂ Hˢ_σ`. -/
theorem parabolicForm_linNS (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 < ν)
    {v : ℝ → Solenoidal d s} (hv : StronglyMeasurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) :
    ParabolicForm (solenoidalTriple d s) (linNSForm hs ν v)
      (4 * Real.pi ^ 2 * ν + transportConst d s * K) (4 * Real.pi ^ 2 * ν)
      (4 * Real.pi ^ 2 * ν + transportEnergyConst d hs * K) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hC0 := transportConst_nonneg (d := d) s
  have hE0 := transportEnergyConst_nonneg (d := d) hs
  refine ⟨fun u w ↦ ?_, fun t u w ↦ ?_, fun t w ↦ ?_, by positivity⟩
  · -- measurability: the viscous part is constant in `t`
    have hc : Continuous fun x : Solenoidal d s ↦ transportForm hs x u w := by
      simp only [transportForm_apply]
      fun_prop
    simp only [linNSForm_apply]
    exact measurable_const.add (hc.comp_stronglyMeasurable hv).measurable
  · -- bound
    change _ ≤ _ * ‖(u : VectorField d (s + 1))‖ * ‖(w : VectorField d (s + 1))‖
    rw [linNSForm_apply, transportForm_apply]
    have h1 := abs_visc_le (u : VectorField d (s + 1)) (w : VectorField d (s + 1))
    have h2 : |(⟪transport (r := s) (by linarith) le_rfl (v t : VectorField d s)
        (u : VectorField d (s + 1)),
        VectorField.inclusion (t := s) (by linarith) (w : VectorField d (s + 1))⟫_ℂ).re|
          ≤ transportConst d s * K * ‖(u : VectorField d (s + 1))‖ * ‖(w : VectorField d (s + 1))‖
              :=
      calc _ ≤ ‖⟪transport (r := s) (by linarith) le_rfl (v t : VectorField d s)
              (u : VectorField d (s + 1)),
            VectorField.inclusion (t := s) (by linarith) (w : VectorField d (s + 1))⟫_ℂ‖ :=
                Complex.abs_re_le_norm _
        _ ≤ (transportConst d s * ‖(v t : VectorField d s)‖ * ‖(u : VectorField d (s + 1))‖)
            * ‖(w : VectorField d (s + 1))‖ := (norm_inner_le_norm _ _).trans
              (mul_le_mul (norm_transport_le _ _ _ _) (norm_inclusion_le _ _) (norm_nonneg _)
                (by positivity))
        _ ≤ _ := by
            gcongr
            exact hK t
    calc _ ≤ |ν * ∑ j, (⟪partialDeriv (s := s + 1) j (u : VectorField d (s + 1)),
          partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re| + _ := abs_add_le _ _
      _ ≤ ν * (4 * Real.pi ^ 2 * ‖(u : VectorField d (s + 1))‖ * ‖(w : VectorField d (s + 1))‖)
          + transportConst d s * K * ‖(u : VectorField d (s + 1))‖ * ‖(w : VectorField d (s + 1))‖
              := by
        rw [abs_mul, abs_of_pos hν]
        gcongr
      _ = _ := by ring
  · -- Gårding
    have hvt := mem_solenoidal.mp (v t).property
    have h1 := re_inner_transport_ge hs hvt.1 hvt.2 (w : VectorField d (s + 1))
    have h2 : ‖(solenoidalTriple d s).ι w‖ = ‖(VectorField.inclusion (t := s)
        (by linarith) (w : VectorField d (s + 1)))‖ := rfl
    have h3 : transportEnergyConst d hs * ‖(v t : VectorField d s)‖ ≤ transportEnergyConst d hs * K
        :=
      mul_le_mul_of_nonneg_left (hK t) hE0
    rw [linNSForm_apply, visc_self, transportForm_apply]
    rw [h2] at ⊢
    have := sq_nonneg ‖(VectorField.inclusion (t := s) (by linarith) (w : VectorField d (s + 1)) :
        VectorField d s)‖
    nlinarith

/-- The lower bound `a(t; w, w) ≥ −CK‖w‖²_{Hˢ}`, uniform in `ν ≥ 0`. -/
theorem linNSForm_lower (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν : ℝ} (hν : 0 ≤ ν)
    {v : ℝ → Solenoidal d s} {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) (t : ℝ) (w : Solenoidal d (s + 1)) :
    -((transportEnergyConst d hs * K) * ‖(solenoidalTriple d s).ι w‖ ^ 2) ≤ linNSForm hs ν v t w w
        := by
  have hE0 := transportEnergyConst_nonneg (d := d) hs
  have hvt := mem_solenoidal.mp (v t).property
  have h1 := re_inner_transport_ge hs hvt.1 hvt.2 (w : VectorField d (s + 1))
  have h2 : ‖(solenoidalTriple d s).ι w‖ = ‖(VectorField.inclusion (t := s)
      (by linarith) (w : VectorField d (s + 1)))‖ := rfl
  have h3 : transportEnergyConst d hs * ‖(v t : VectorField d s)‖ ≤ transportEnergyConst d hs * K :=
    mul_le_mul_of_nonneg_left (hK t) hE0
  have h4 : 0 ≤ ν * ∑ j, (⟪partialDeriv (s := s + 1) j (w : VectorField d (s + 1)),
      partialDeriv (s := s + 1) j (w : VectorField d (s + 1))⟫_ℂ).re :=
    mul_nonneg hν (Finset.sum_nonneg fun j _ ↦ by
      rw [← real_inner_eq, real_inner_self_eq_norm_sq]; positivity)
  rw [linNSForm_apply, transportForm_apply, h2]
  have := sq_nonneg ‖(VectorField.inclusion (t := s) (by linarith) (w : VectorField d (s + 1)) :
      VectorField d s)‖
  nlinarith

end LinNSForm

section LinNSTheorem

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- The right-hand side `ℙ((v·∇)u) − νΔu` in `H^{s−1}`, for `u ∈ H^{s+1}_σ`. -/
noncomputable def linNSRhs (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (v : ℝ → Solenoidal d s)
    (u : ℝ → Solenoidal d (s + 1)) (t : ℝ) : VectorField d (s - 1) :=
  leray (drift hs (v t) (TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith)
      (u t)))
    - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
        (laplacian (u t : VectorField d (s + 1)))

/-- `u ∈ L²(0,T; H^{s+1}_σ)` solves `∂ₜu + ℙ((v·∇)u) = νΔu`, `u(0) = u₀` in the strong sense:
`u(t) = u₀ − ∫₀ᵗ (ℙ((v·∇)u) − νΔu)` in `H^{s−1}` for a.e. `t ∈ (0,T]`. -/
def IsLinNSSolution (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ) (v : ℝ → Solenoidal d s)
    (u₀ : Solenoidal d s) (T : ℝ) (u : ℝ → Solenoidal d (s + 1)) : Prop :=
  MemLp u 2 (volume.restrict (Ioc 0 T)) ∧ IntegrableOn (linNSRhs hs ν v u) (Ioc 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith) (u t : VectorField d (s + 1))
        = VectorField.inclusion (t := s - 1)
            (by linarith) (u₀ : VectorField d s) - ∫ τ in (0 : ℝ)..t, linNSRhs hs ν v u τ

omit [Fintype d] [DecidableEq d] in
/-- The zero forcing (stated for an abstract `V`, so that instances are found as in the abstract
theory). -/
private theorem memLp_zero_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) : MemLp (0 : ℝ → StrongDual ℝ V) 2 (volume.restrict (Ioc (0 : ℝ) T)) :=
  memLp_const (0 : StrongDual ℝ V)

omit [DecidableEq d] in
/-- If `t ≤ r`, then the norm of `TorusSobolev.Solenoidal.inclusion h x` is bounded above by the
norm of `x`. -/
private theorem norm_solenoidal_incl_le {t r : ℝ} (h : t ≤ r) (x : Solenoidal d r) :
    ‖TorusSobolev.Solenoidal.inclusion h x‖ ≤ ‖x‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, TorusSobolev.Solenoidal.coe_inclusion]
  exact norm_inclusion_le _ _

omit [DecidableEq d] in
/-- `(v·∇)ιx = ι((v·∇)x)` in `H^{s−1}`, for `x ∈ H^{s+1}_σ` (as in `hyperbolicForm_linEuler`). -/
private theorem drift_incl (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (y : Solenoidal d s)
    (x : Solenoidal d (s + 1)) :
    drift hs y (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) x)
      = VectorField.inclusion (t := s - 1) (by linarith)
          (transport (r := s) (by linarith) le_rfl (y : VectorField d s)
              (x : VectorField d (s + 1))) := by
  rw [incl_transport (by linarith) (by linarith)]
  change transport _ _ _ (VectorField.inclusion _ (VectorField.inclusion _ _)) = _
  rw [VectorField.inclusion_inclusion]
  rfl

/-- `a(τ; x, w) = Re pair(ℙ((v·∇)x) − νΔx, w)`: the form is the pairing with `linNSRhs`. -/
private theorem linNSForm_eq_rpair (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (ν : ℝ)
    (v : ℝ → Solenoidal d s) (τ : ℝ) (x w : Solenoidal d (s + 1)) :
    linNSForm hs ν v τ x w
      = rpair (leray (drift hs (v τ) (TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1)
          (by linarith) x))
          - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
              (laplacian (x : VectorField d (s + 1))))
        (w : VectorField d (s + 1)) := by
  have hw : IsDivFree (w : VectorField d (s + 1)) := (mem_solenoidal.mp w.property).2
  have hv : ∀ j, ⟪(VectorField.inclusion (t := s) (s := s + 1 - 1) (by linarith)
      (partialDeriv j (x : VectorField d (s + 1))) : VectorField d s),
        VectorField.inclusion (t := s) (s := s + 1 - 1) (by linarith)
            (partialDeriv j (w : VectorField d (s + 1)))⟫_ℂ
      = ⟪partialDeriv j (x : VectorField d (s + 1)), partialDeriv j (w : VectorField d (s + 1))⟫_ℂ
          :=
    fun j ↦ (incl_of_eq (by ring) _ _).2 _
  rw [map_sub, map_smul, sub_apply, smul_apply, rpair_leray _ hw, rpair_apply, rpair_apply,
    drift_incl, pair_inclusion_left, pair_inclusion_laplacian, linNSForm_apply, transportForm_apply]
  simp only [hv, Complex.neg_re, Complex.re_sum, smul_eq_mul]
  ring

/-- **Primitive identity ⇒ strong solution** (as `isLinEulerSolution_of_pointwise`). -/
private theorem isLinNSSolution_of_primitive (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {ν T : ℝ}
    {v : ℝ → Solenoidal d s} (hv : AEStronglyMeasurable v (volume.restrict (Set.Ioc 0 T))) {K : ℝ}
    (hK : ∀ t, ‖v t‖ ≤ K)
    (u₀ : Solenoidal d s) {u : ℝ → Solenoidal d (s + 1)} {M θ γ : ℝ} (hT : 0 < T)
    (ha : ParabolicForm (solenoidalTriple d s) (linNSForm hs ν v) M θ γ)
    (hpw : IsPointwiseSolution (solenoidalTriple d s) (linNSForm hs ν v) 0 u₀ T u) :
    IsLinNSSolution hs ν v u₀ T u := by
  obtain ⟨u', hu'L, hu', hprim⟩ := hpw.exists_primitive hT ha (memLp_zero_dual _)
  have hu := hpw.1
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hui : Integrable u (volume.restrict (Ioc 0 T)) := hu.integrable one_le_two
  have hu'i := hu'L.integrable one_le_two
  -- the VectorField.inclusion `Hˢ_σ → H^{s−1}`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Solenoidal d s →L[ℝ] VectorField d (s - 1),
      ∀ x, Φ x = VectorField.inclusion (t := s - 1) (by linarith) (x : VectorField d s) :=
    ⟨((VectorField.inclusion (d := d) (t := s - 1) (s := s) (by linarith)).restrictScalars ℝ).comp
      (solenoidal d s).subtypeL, fun _ ↦ rfl⟩
  have hΦσ : ∀ x, Φ x ∈ solenoidal d (s - 1) := fun x ↦ by
    rw [hΦ]; exact (TorusSobolev.Solenoidal.inclusion (t := s - 1) (by linarith) x).property
  have hΦu : ∀ x : Solenoidal d (s + 1), Φ ((solenoidalTriple d s).ι x)
      = VectorField.inclusion (t := s - 1) (s := s + 1) (by linarith) (x : VectorField d (s + 1)) :=
          fun x ↦ by
    rw [hΦ]; exact VectorField.inclusion_inclusion _ _ _
  -- (i) integrability of the right-hand side
  have hRm : AEStronglyMeasurable (linNSRhs hs ν v u) (volume.restrict (Ioc 0 T)) := by
    have hc : Continuous fun p : Solenoidal d s × Solenoidal d (s + 1) ↦
        leray (drift hs p.1 (TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith)
            p.2))
          - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
            (laplacian (p.2 : VectorField d (s + 1))) := by
      simp only [drift_apply, TorusSobolev.Solenoidal.coe_inclusion]
      fun_prop
    have he : linNSRhs hs ν v u = (fun p : Solenoidal d s × Solenoidal d (s + 1) ↦
        leray (drift hs p.1 (TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith)
            p.2))
          - ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
            (laplacian (p.2 : VectorField d (s + 1)))) ∘ fun t ↦ (v t, u t) := by
      funext t
      simp only [linNSRhs, Function.comp_apply]
    rw [he]
    exact hc.comp_aestronglyMeasurable (hv.prodMk hu.aestronglyMeasurable)
  have hRi : IntegrableOn (linNSRhs hs ν v u) (Ioc 0 T) := by
    obtain ⟨Lc, hL⟩ : ∃ Lc : ℝ, ∀ x : VectorField d (s + 1), ‖laplacian x‖ ≤ Lc * ‖x‖ :=
      ⟨_, (laplacian (d := d) (s := s + 1)).le_opNorm⟩
    refine Integrable.mono' (hui.norm.const_mul (transportConst d (s - 1) * K + ‖ν‖ * Lc)) hRm
      (.of_forall fun t ↦ ?_)
    have := transportConst_nonneg (d := d) (s - 1)
    have hvK := hK t
    have := mul_nonneg this ((norm_nonneg _).trans hvK)
    have hi : ‖TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith) (u t)‖ ≤ ‖u t‖
        :=
      norm_solenoidal_incl_le _ _
    calc ‖linNSRhs hs ν v u t‖
        ≤ ‖leray (drift hs (v t) (TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1)
            (by linarith) (u t)))‖
          + ‖ν • VectorField.inclusion (t := s - 1) (s := s + 1 - 2) (by linarith)
            (laplacian (u t : VectorField d (s + 1)))‖ := norm_sub_le _ _
      _ ≤ transportConst d (s - 1) * ‖v t‖
            * ‖TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith) (u t)‖
          + ‖ν‖ * (Lc * ‖u t‖) := by
        refine add_le_add ((norm_leray_le _).trans (norm_drift_le hs _ _)) ?_
        rw [norm_smul]
        gcongr
        exact (norm_inclusion_le _ _).trans (hL _)
      _ ≤ transportConst d (s - 1) * K * ‖u t‖ + ‖ν‖ * (Lc * ‖u t‖) := by gcongr
      _ = (transportConst d (s - 1) * K + ‖ν‖ * Lc) * ‖u t‖ := by ring
  have hRσ : ∀ τ, linNSRhs hs ν v u τ ∈ solenoidal d (s - 1) := by
    intro τ
    have hvτ := mem_solenoidal.mp (v τ).property
    have huτ := mem_solenoidal.mp (u τ).property
    refine sub_mem (leray_mem_sigma ?_)
      (Submodule.smul_mem _ ν ⟨huτ.1.laplacian.inclusion, huτ.2.laplacian.inclusion⟩)
    rw [drift_apply]
    exact IsReal.transport _ _ hvτ.1
      (mem_solenoidal.mp (TorusSobolev.Solenoidal.inclusion (t := s) (s := s + 1) (by linarith)
          (u τ)).property).1.inclusion
  -- (ii) evaluate the primitive identity at every `w ∈ H^{s+1}_σ`
  refine ⟨hu, hRi, ?_⟩
  filter_upwards [hprim, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have hIoc : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htI.2
  have hRt : IntervalIntegrable (linNSRhs hs ν v u) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hRi.mono_set hIoc)
  have hu't : IntervalIntegrable u' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (IntegrableOn.mono_set hu'i hIoc)
  set z := Φ ((solenoidalTriple d s).ι (u t)) - Φ u₀ + ∫ τ in (0 : ℝ)..t,
      linNSRhs hs ν v u τ with hz_def
  have hzσ : z ∈ solenoidal d (s - 1) :=
    add_mem (sub_mem (hΦσ _) (hΦσ _)) (intervalIntegral_mem_sigma hRσ)
  have hz : z = 0 := eq_zero_of_re_pair hzσ fun w hw ↦ by
    set L : VectorField d (s - 1) →L[ℝ] ℝ := rpair.flip w with hL
    have hLapp : ∀ F, L F = rpair F w := fun F ↦ rfl
    have hgL : ∀ x : Solenoidal d s, (solenoidalTriple d s).j x ⟨w,
        hw⟩ = L (Φ x) := fun x ↦ by
      rw [GelfandTriple.j_apply, hLapp, hΦ, inner_eq_rpair_linEuler]
    have hpt : ∫ τ in (0 : ℝ)..t, u' τ ⟨w, hw⟩
        = ∫ τ in (0 : ℝ)..t, -L (linNSRhs hs ν v u τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h := hu' ⟨w, hw⟩
      rw [ae_restrict_iff' measurableSet_Ioc] at h
      filter_upwards [h] with τ hτ hτt
      rw [uIoc_of_le htI.1.le] at hτt
      have h' := hτ (hIoc hτt)
      rw [Pi.zero_apply, zero_apply, linNSForm_eq_rpair] at h'
      rw [hLapp, linNSRhs]
      linarith
    have h1 := congrArg (fun φ : StrongDual ℝ (Solenoidal d (s + 1)) ↦ φ ⟨w, hw⟩) ht
    simp only [add_apply] at h1
    have hev := (ContinuousLinearMap.apply ℝ ℝ (⟨w,
        hw⟩ : Solenoidal d (s + 1))).intervalIntegral_comp_comm hu't
    simp only [ContinuousLinearMap.apply_apply] at hev
    rw [← hev, hpt, hgL, hgL, intervalIntegral.integral_neg, L.intervalIntegral_comp_comm hRt] at h1
    rw [← rpair_apply, ← hLapp, hz_def, map_add, map_sub, h1]
    ring
  have : Φ ((solenoidalTriple d s).ι (u t)) = Φ u₀ - ∫ τ in (0 : ℝ)..t, linNSRhs hs ν v u τ := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hz, hz_def]
    abel
  rwa [hΦu, hΦ] at this

/-- **Linearized Navier–Stokes**: existence, continuity into `Hˢ`,
and the `ν`-uniform energy bound. -/
theorem linNS_existence (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 < T) {v : ℝ → Solenoidal d s} (hv : StronglyMeasurable v)
    {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) (u₀ : Solenoidal d s) :
    ∃ u : ℝ → Solenoidal d (s + 1), IsLinNSSolution hs ν v u₀ T u ∧
      ∃ uc : ℝ → Solenoidal d s, ContinuousOn uc (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), uc t = TorusSobolev.Solenoidal.inclusion (by linarith)
            (u t)) ∧
        uc 0 = u₀ ∧
        ∀ t ∈ Icc 0 T,
            ‖uc t‖ ^ 2 ≤ Real.exp (2 * (transportEnergyConst d hs * K) * T) * ‖u₀‖ ^ 2 := by
  obtain ⟨B⟩ := exists_solenoidalBasis (s := s) hd
  have ha := parabolicForm_linNS hs hν hv hK
  obtain ⟨⟨u, hu⟩,
      -⟩ := exists_unique_pointwiseSolution (solenoidalTriple d s) B ha hT (memLp_zero_dual _) u₀
  obtain ⟨uc, hc, hae, h0, hbd⟩ :=
    hu.norm_sq_le_of_lower hT ha (β := transportEnergyConst d hs * K) (linNSForm_lower hs hν.le hK)
  have hβ : |transportEnergyConst d hs * K| = transportEnergyConst d hs * K :=
    abs_of_nonneg (mul_nonneg (transportEnergyConst_nonneg hs) ((norm_nonneg _).trans (hK 0)))
  rw [hβ] at hbd
  exact ⟨u, isLinNSSolution_of_primitive hs hv.aestronglyMeasurable hK u₀ hT ha hu, uc, hc,
    hae, h0, hbd⟩

end LinNSTheorem

end FluidEquations.IncompressibleTorus
