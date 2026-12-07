import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.EnlargedOperator

/-!
# The explicit form of the splitting (4.3)

AMSY (4.3) defines `K_{δ,ε} = L(µ)_{Φ₁,b₁} + µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} ·)` and
`-Λ_{δ,ε} = L(µ)_{Φ₂,b₁} - µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} ·) + L(µ)_{Φ,b₂}`. Here `K_{δ,ε}` is
defined by the gain/loss formula of §4.2 (`gaussianBoundedPart`) and `-Λ_{δ,ε}` as
`L(µ) - K_{δ,ε}`. This file proves that the two descriptions agree, in the weak form in which
`L(µ)` is defined (its Dirichlet form):

* for a bounded cutoff kernel `J`, `L(µ)_J = K_J - ν_J` with `ν_J(v) = ∫∫ B_J(v - v⋆, σ) µ(v⋆)`
  the loss frequency: `⟪K_J g, ψ⟫ = ⟪ν_J g, ψ⟫ - ¼ ∫ conj(Δg) Δψ dµ_J`
  (`inner_boundedPartOp_sqrtMaxwellian`);
* hence, for `g ∈ D(L(µ))` and `ψ` in the form domain,
  `⟪-Λ_{δ,ε} g, ψ⟫ = -⟪ν_{Φ₁b₁} g, ψ⟫ - ¼ ∫ conj(Δg) Δψ dµ_{Φ₂b₁} - ¼ ∫ conj(Δg) Δψ dµ_{Φb₂}`
  (`inner_gaussianDissipativePart`), which is (4.3) with `L(µ)_{Φ₂,b₁}` and `L(µ)_{Φ,b₂}`
  in their Dirichlet-form (weak) realization.

The proof of the first identity is the classical symmetrization: the pre/post-collisional
exchange gives `∫ conj(Δg) Δψ = -2 ∫ conj(Δg) (µ⋆^{1/2} ψ + µ^{1/2} ψ⋆)`, the exchange of the
particle labels gives `= -4 ∫ conj(Δg) µ⋆^{1/2} ψ`, and detailed balance
`µ^{1/2}(v′) µ^{1/2}(v⋆′) = µ^{1/2}(v) µ^{1/2}(v⋆)` turns `µ⋆^{1/2} Δg` into the integrand of
`K_J` minus `µ⋆ g`.
-/

open MeasureTheory Metric Set PDEResLib FourierMultiplierL2
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- Local notation for `(Vel d × Vel d) × (Vel d × Vel d)`. -/
local notation "P" => (Vel d × Vel d) × (Vel d × Vel d)

/-! ### Square integrability on the collision measure -/

section SquareIntegrable

variable {J : CollisionKernel d} {R : ℝ}

variable (hJ : IsBoundedCutoff J R)
include hJ

end SquareIntegrable

/-! ### The symmetrization -/

variable {J : CollisionKernel d} {R : ℝ} (hJ : IsBoundedCutoff J R)
include hJ

/-! ### Detailed balance and the identity `L_J = K_J - ν_J` -/

/-! ### (4.3) for the non-cutoff kernel -/

omit hJ in
/-- On the form domain, `⟪T g, T ψ⟫ = ¼ ∫ conj(Δg) Δψ dµ_B`. -/
theorem inner_coreCollisionDifferenceOp (K : CollisionKernel d)
    (g ψ : (coreCollisionDifferenceOp K).domain) :
    ⟪coreCollisionDifferenceOp K g, coreCollisionDifferenceOp K ψ⟫_ℂ =
      (1 / 4 : ℂ) * ∫ x, conj (collisionDifference ((g : GaussianVelocitySpace d) : Vel d → ℂ) x) *
        collisionDifference ((ψ : GaussianVelocitySpace d) : Vel d → ℂ) x ∂K.collisionMeasure := by
  have hle := coreCollisionDifferenceOp_le K
  rw [hle.2 (y := ⟨g, hle.1 g.2⟩) rfl, hle.2 (y := ⟨ψ, hle.1 ψ.2⟩) rfl, L2.inner_def,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_collisionDifferenceOp K ⟨g, hle.1 g.2⟩,
    coeFn_collisionDifferenceOp K ⟨ψ, hle.1 ψ.2⟩] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply]
  simp only [map_mul, map_div₀, map_one, map_ofNat]
  ring

omit hJ in
/-- Integrals against the collision measure split along (4.1)–(4.2). -/
theorem integral_collisionMeasure_eq_cutoffKernel_add {K : CollisionKernel d} (χ : SpeedCutoff)
    (ε : ℝ) (hk : Measurable K.kin) (hb : Measurable K.ang) {F : Z → ℂ}
    (hF : Integrable F K.collisionMeasure) :
    ∫ x, F x ∂K.collisionMeasure = ∫ x, F x ∂(cutoffKernel K χ ε).collisionMeasure +
      ∫ x, F x ∂(tailKernel K χ ε).collisionMeasure +
      ∫ x, F x ∂(grazingKernel K ε).collisionMeasure := by
  rw [collisionMeasure_eq_cutoffKernel_add χ ε hk hb] at hF ⊢
  rw [integral_add_measure (hF.mono_measure (Measure.le_add_right le_rfl))
      (hF.mono_measure (Measure.le_add_left le_rfl)),
    integral_add_measure (hF.mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl)))
      (hF.mono_measure (Measure.le_add_right (Measure.le_add_left le_rfl)))]

omit hJ in
/-- **AMSY (4.3), explicit form**: for `g ∈ D(L(µ))` and `ψ` in the form domain,
`⟪-Λ_{δ,ε} g, ψ⟫ = -⟪ν_{Φ₁b₁} g, ψ⟫ - ¼ ∫ conj(Δg) Δψ dµ_{Φ₂b₁} - ¼ ∫ conj(Δg) Δψ dµ_{Φb₂}`,
i.e. `-Λ_{δ,ε} = L(µ)_{Φ₂,b₁} - µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} ·) + L(µ)_{Φ,b₂}` with the two
linearized operators in their Dirichlet-form realization. -/
theorem inner_gaussianDissipativePart {K : CollisionKernel d} {χ : SpeedCutoff} {ε s γ R : ℝ}
    {C : ℝ≥0} (hkm : Measurable K.kin) (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγs : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (hR : ∀ r, R < r → χ r = 0) (g : (gaussianDissipativePart K χ ε).domain)
    (ψ : (coreCollisionDifferenceOp K).domain) :
    ⟪gaussianDissipativePart K χ ε g, (ψ : GaussianVelocitySpace d)⟫_ℂ =
      -(∫ x, (stdMaxwellian d x.1.2 : ℂ) *
          (conj ((g : GaussianVelocitySpace d) x.1.1) * (ψ : GaussianVelocitySpace d) x.1.1)
          ∂(cutoffKernel K χ ε).collisionMeasure) -
        (1 / 4 : ℂ) *
          ∫ x, conj (collisionDifference ((g : GaussianVelocitySpace d) : Vel d → ℂ) x) *
          collisionDifference ((ψ : GaussianVelocitySpace d) : Vel d → ℂ) x
          ∂(tailKernel K χ ε).collisionMeasure -
        (1 / 4 : ℂ) *
          ∫ x, conj (collisionDifference ((g : GaussianVelocitySpace d) : Vel d → ℂ) x) *
          collisionDifference ((ψ : GaussianVelocitySpace d) : Vel d → ℂ) x
          ∂(grazingKernel K ε).collisionMeasure := by
  have hJ := isBoundedCutoff_cutoffKernel hkm h hd hγ hk hε hR
  have hb := h.measurable_ang
  set g₀ : (linearizedOperator K).domain := ⟨g, g.2⟩
  set gT : (coreCollisionDifferenceOp K).domain := ⟨g, linearizedOperator_domain_le K g.2⟩
  have hL := inner_linearizedOperator h hd hs hγs hk g₀ ψ
  rw [inner_coreCollisionDifferenceOp K gT ψ] at hL
  have hle := coreCollisionDifferenceOp_le K
  have hDg : MemLp (collisionDifference ((g : GaussianVelocitySpace d) : Vel d → ℂ)) 2
      K.collisionMeasure := hle.1 gT.2
  have hDψ : MemLp (collisionDifference ((ψ : GaussianVelocitySpace d) : Vel d → ℂ)) 2
      K.collisionMeasure := hle.1 ψ.2
  rw [integral_collisionMeasure_eq_cutoffKernel_add χ ε hkm hb
    (integrable_conj_mul hDg hDψ)] at hL
  have hK := inner_boundedPartOp_sqrtMaxwellian hJ (g : GaussianVelocitySpace d) ψ
  change ⟪linearizedOperator K g₀ + (-(gaussianBoundedPart K χ ε)) g, _⟫_ℂ = _
  rw [inner_add_left, hL, neg_apply, inner_neg_left]
  change _ + -⟪boundedPartOp (cutoffKernel K χ ε) (mulL2CLM (sqrtMaxwellianSymbol d) g), _⟫_ℂ = _
  rw [hK]
  ring

end KineticTheory.Boltzmann.AMSY
