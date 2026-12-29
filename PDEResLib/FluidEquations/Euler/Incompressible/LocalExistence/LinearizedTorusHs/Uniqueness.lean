import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.LinearizedTorusHs.Existence
import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.LinearizedTorusHs.EnergyIdentity

/-!
# Linearized incompressible Euler on `𝕋ᵈ` in `Hˢ`: uniqueness

Copied from `Galerkin/Tests/Problem104/Uniqueness.lean`; declarations renamed.

**Theorem** (`linEuler_uniqueness`). Two strong solutions (`IsLinEulerSolution`) with the same
drift,
forcing and data agree a.e. on `(0,T]`.

**Theorem** (`linEuler_wellPosed`). For `d ≥ 2`,
`s > d/2 + 1`: existence (with the `L^∞(0,T; Hˢ)` energy
bound) and uniqueness.

Proof of uniqueness: the difference `w = u₁ − u₂ ∈ L²(0,T; Hˢ_σ)` is the primitive
`w(t) = −∫₀ᵗ ℙ((v·∇)w)` in `H^{s−1}`. The `L²` energy identity (`ae_norm_sq_eq_of_primitive`) gives
`‖w(t)‖²_{L²} = −2 ∫₀ᵗ Re ⟨ℙ((v·∇)w), w⟩_{L²}`, and the integrand vanishes identically
(`re_inner_leray_transport_self`: `ℙ` is self-adjoint, `w` is divergence-free, and
`Re ⟨(v·∇)w, w⟩_{L²} = 0` for real divergence-free `v`). No Grönwall argument and no bound on `v`
are needed.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- **Linearized incompressible Euler, uniqueness.** -/
theorem linEuler_uniqueness (hs : (Fintype.card d : ℝ) / 2 + 1 < s) {T : ℝ}
    {v f : ℝ → Solenoidal d s} {u₀ : Solenoidal d s} {u₁ u₂ : ℝ → Solenoidal d s}
    (h₁ : IsLinEulerSolution hs v f u₀ T u₁) (h₂ : IsLinEulerSolution hs v f u₀ T u₂) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u₁ t = u₂ t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT, Measure.restrict_empty]
    simp
  have hs1 : 1 ≤ s := one_le_of_half_card_add_one_lt hs
  set w : ℝ → VectorField d s := fun t ↦ (u₁ t : VectorField d s) - (u₂ t : VectorField d s) with
      hw_def
  set g : ℝ → VectorField d (s - 1) := fun τ ↦ linEulerRhs hs v f u₁ τ - linEulerRhs hs v f u₂ τ
      with
      hg_def
  have hg : IntegrableOn g (Ioc 0 T) := h₁.2.1.sub h₂.2.1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) :=
    (continuous_subtypeVal.comp_aestronglyMeasurable h₁.1.aestronglyMeasurable).sub
      (continuous_subtypeVal.comp_aestronglyMeasurable h₂.1.aestronglyMeasurable)
  have hprim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      VectorField.inclusion (t := s - 1) (by linarith) (w t)
        = VectorField.inclusion (by linarith) (0 : VectorField d s) - ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hi₁ : IntervalIntegrable (linEulerRhs hs v f u₁) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₁.2.1.mono_set hsub)
    have hi₂ : IntervalIntegrable (linEulerRhs hs v f u₂) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (h₂.2.1.mono_set hsub)
    have hint : (∫ τ in (0 : ℝ)..t, g τ)
        = (∫ τ in (0 : ℝ)..t, linEulerRhs hs v f u₁ τ) - ∫ τ in (0 : ℝ)..t,
            linEulerRhs hs v f u₂ τ :=
      intervalIntegral.integral_sub hi₁ hi₂
    simp only [hw_def, map_sub, map_zero, hint]
    rw [ht₁, ht₂]
    abel
  have hzero : ∀ τ, (⟪(VectorField.inclusion (t := 0) (by linarith) (g τ) : VectorField d 0),
      VectorField.inclusion (t := 0) (by linarith) (w τ)⟫_ℂ).re = 0 := by
    intro τ
    have hgτ : g τ = leray (transport (r := s - 1) (by linarith) (by linarith)
        (v τ : VectorField d s)
        (VectorField.inclusion (by linarith) (w τ))) := by
      simp only [hg_def, linEulerRhs]
      rw [sub_sub_sub_cancel_right, ← map_sub, ← map_sub]
      rfl
    have hv := (mem_solenoidal.mp (v τ).property)
    have hwσ : w τ ∈ solenoidal d s := (u₁ τ - u₂ τ).property
    rw [hgτ]
    exact re_inner_leray_transport_self hs hv.1 hv.2 (mem_solenoidal.mp hwσ).2
  have hE := ae_norm_sq_eq_of_primitive hs1 hT.le hwm 0 hg hprim
  filter_upwards [hE] with t ht
  simp only [hzero, intervalIntegral.integral_zero, mul_zero, sub_zero, map_zero, norm_zero] at ht
  have h0 : VectorField.inclusion (t := 0)
      (by linarith) (w t) = VectorField.inclusion (t := 0) (by linarith) (0 : VectorField d s) := by
    rw [map_zero]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by simpa using ht))
  have hw0 : w t = 0 := VectorField.inclusion_injective (by linarith) h0
  exact Subtype.ext (sub_eq_zero.mp hw0)

/-- **Linearized incompressible Euler**: the linearized incompressible Euler equations
`∂ₜu + ℙ((v·∇)u) = f`, `u(0) = u₀` have a unique strong solution in `L²(0,T; Hˢ_σ)`; it obeys
`‖u(t)‖²_{Hˢ} ≤ e^{(2CK+1)T} (‖u₀‖² + ∫₀ᵀ ‖f‖²)` a.e. -/
theorem linEuler_wellPosed (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {T : ℝ} (hT : 0 < T) {v : ℝ → Solenoidal d s} (hv : StronglyMeasurable v) {K : ℝ}
    (hK : ∀ t, ‖v t‖ ≤ K) {f : ℝ → Solenoidal d s} (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (u₀ : Solenoidal d s) :
    ∃ u, IsLinEulerSolution hs v f u₀ T u ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        ‖u t‖ ^ 2 ≤ Real.exp ((2 * (transportEnergyConst d hs * K) + 1) * T)
          * (‖u₀‖ ^ 2 + ∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2)) ∧
      ∀ u', IsLinEulerSolution hs v f u₀ T u' → ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u' t = u t := by
  obtain ⟨u, hu, hbd⟩ := linEuler_existence hd hs hT hv hK hf u₀
  exact ⟨u, hu, hbd, fun u' hu' ↦ linEuler_uniqueness hs hu' hu⟩

end FluidEquations.IncompressibleTorus
