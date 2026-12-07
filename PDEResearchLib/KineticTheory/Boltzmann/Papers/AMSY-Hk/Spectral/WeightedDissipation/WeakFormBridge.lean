import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.SingularChange
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.CutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap

/-!
# From the Dirichlet form of `L(µ)` to AMSY's weak form

The operator `-B_{δ,ε}` of AMSY §4.2 is built (`Spectral/EnlargedOperator`, `CutoffIdentity`)
from the Dirichlet form `¼ ∫ Δg Δψ dµ_B` of the linearized operator in the conjugated variable
`g = µ^{-1/2} f`. AMSY's Propositions 4.6–4.7 compute with the weak form
`⟨L h, W⟩ = ∫ (µ⋆ h + µ h⋆)(W′ - W) dµ_B` of `L h = Q(µ, h) + Q(h, µ)`. This file proves that the
two agree (item 1 of the design note §S4.4):

  `-¼ ∫ Δg Δ(µ^{1/2} W) dµ_J = ∫ (µ⋆ f + µ f⋆)(W′ - W) dµ_J`,  `f = µ^{1/2} g`,

for kernels with integrable angular part (`integral_linearizedDifference_mul_eq`), by the
classical symmetrization: the pre/post exchange, the exchange of the particle labels and
detailed balance `µ^{1/2}(v′) µ^{1/2}(v⋆′) = µ^{1/2}(v) µ^{1/2}(v⋆)`. For the grazing kernel
the right side is the weak form of `weakCollision` (cancellation form) and the identity holds in
the limit of the angular truncations (`GrazingWeighted`).
-/

open MeasureTheory Set PDEResLib Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-- `µ^{1/2}`. -/
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The symmetrized product `Ψ(v, v⋆) = µ^{1/2}(v⋆) ψ(v) + µ^{1/2}(v) ψ(v⋆)` at a pair. -/
def symmetrizedProduct (ψ : V → ℝ) (p : V × V) : ℝ :=
  Real.sqrt (stdMaxwellian 3 p.2) * ψ p.1 + Real.sqrt (stdMaxwellian 3 p.1) * ψ p.2

/-- `linearizedDifference ψ x` equals `symmetrizedProduct ψ (collisionPair x).2 -
symmetrizedProduct ψ (collisionPair x).1`. -/
theorem linearizedDifference_eq_symmetrizedProduct (ψ : V → ℝ) (x : Z) :
    linearizedDifference ψ x =
      symmetrizedProduct ψ (collisionPair x).2 - symmetrizedProduct ψ (collisionPair x).1 := by
  simp only [linearizedDifference, perturbationTest, symmetrizedProduct, collisionPair,
    Prod.swap]

/-- **The symmetrization identity**: for `f = µ^{1/2} g` and `ψ = µ^{1/2} W`,
`∫ Δg Δψ dµ_J = -4 ∫ (µ⋆ f + µ f⋆)(W′ - W) dµ_J`, under integrability. -/
theorem integral_linearizedDifference_mul_eq {J : CollisionKernel 3} (hk : Measurable J.kin)
    (hb : Measurable J.ang) {g W : V → ℝ} (hg : Measurable g) (hW : Measurable W)
    (h₁ : MemLp (linearizedDifference g) 2 J.collisionMeasure)
    (h₂ : MemLp (fun x : Z => Real.sqrt (stdMaxwellian 3 x.1.2) *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1)) 2 J.collisionMeasure)
    (h₃ : MemLp (fun x : Z => Real.sqrt (stdMaxwellian 3 x.1.1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * W x.1.2)) 2 J.collisionMeasure)
    (hA : Integrable (fun x : Z => (stdMaxwellian 3 x.1.2 *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * g x.1.1) + stdMaxwellian 3 x.1.1 *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * g x.1.2)) * W x.1.1) J.collisionMeasure)
    (hB : Integrable (fun x : Z => (stdMaxwellian 3 x.1.2 *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * g x.1.1) + stdMaxwellian 3 x.1.1 *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * g x.1.2)) * W (postVel x.1.1 x.1.2 x.2))
        J.collisionMeasure) :
    ∫ x, linearizedDifference g x *
        linearizedDifference (fun v => Real.sqrt (stdMaxwellian 3 v) * W v) x
        ∂J.collisionMeasure =
      -4 * ∫ x, (stdMaxwellian 3 x.1.2 * (Real.sqrt (stdMaxwellian 3 x.1.1) * g x.1.1) +
          stdMaxwellian 3 x.1.1 * (Real.sqrt (stdMaxwellian 3 x.1.2) * g x.1.2)) *
        (W (postVel x.1.1 x.1.2 x.2) - W x.1.1) ∂J.collisionMeasure := by
  have hq : Measurable fun v : V => Real.sqrt (stdMaxwellian 3 v) :=
    measurable_sqrt_stdMaxwellian
  set ψ : V → ℝ := fun v => Real.sqrt (stdMaxwellian 3 v) * W v
  have hψ : Measurable ψ := hq.mul hW
  set P : V × V → ℝ := symmetrizedProduct g
  set Ψ : V × V → ℝ := symmetrizedProduct ψ
  have hP : Measurable P := by
    unfold P symmetrizedProduct
    exact ((hq.comp measurable_snd).mul (hg.comp measurable_fst)).add
      ((hq.comp measurable_fst).mul (hg.comp measurable_snd))
  have hΨ : Measurable Ψ := by
    unfold Ψ symmetrizedProduct
    exact ((hq.comp measurable_snd).mul (hψ.comp measurable_fst)).add
      ((hq.comp measurable_fst).mul (hψ.comp measurable_snd))
  have hLD (x : Z) := linearizedDifference_eq_symmetrizedProduct g x
  have hLDψ (x : Z) := linearizedDifference_eq_symmetrizedProduct ψ x
  -- step 1: pre/post, `∫ Δg Δψ = -2 ∫ Δg Ψ(v, v⋆)`
  have hΨ₁e (x : Z) : Ψ (collisionPair x).1 = Real.sqrt (stdMaxwellian 3 x.1.2) *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1) + Real.sqrt (stdMaxwellian 3 x.1.1) *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * W x.1.2) := rfl
  have hΨ₁ : MemLp (fun x : Z => Ψ (collisionPair x).1) 2 J.collisionMeasure :=
    (h₂.add h₃).congr_norm ((hΨ.comp (continuous_collisionPair.measurable.fst)
      ).aestronglyMeasurable) (ae_of_all _ fun x => by rw [hΨ₁e]; rfl)
  have hLDg : MemLp (fun x : Z => P (collisionPair x).2 - P (collisionPair x).1) 2
      J.collisionMeasure := h₁.congr_norm ((((hP.comp continuous_collisionPair.measurable.snd)).sub
        (hP.comp continuous_collisionPair.measurable.fst)).aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [hLD])
  have hi₁ := hLDg.integrable_mul hΨ₁
  have hstep1 := integral_collisionPair_sub_mul_eq_half J hk hb hP hΨ hi₁
  have hsum (x : Z) : linearizedDifference g x * linearizedDifference ψ x =
      -2 * ((P (collisionPair x).2 - P (collisionPair x).1) * Ψ (collisionPair x).1) +
        2 * ((P (collisionPair x).2 - P (collisionPair x).1) * Ψ (collisionPair x).1) +
        (P (collisionPair x).2 - P (collisionPair x).1) *
          (Ψ (collisionPair x).2 - Ψ (collisionPair x).1) := by
    rw [hLD, hLDψ]; ring
  have hfull : ∫ x, linearizedDifference g x * linearizedDifference ψ x ∂J.collisionMeasure =
      -2 * ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) * Ψ (collisionPair x).1
        ∂J.collisionMeasure := by
    have e : (fun x => linearizedDifference g x * linearizedDifference ψ x) =
        fun x => -2 * (2⁻¹ * ((P (collisionPair x).2 - P (collisionPair x).1) *
          (Ψ (collisionPair x).1 - Ψ (collisionPair x).2))) := by
      funext x; rw [hLD, hLDψ]; ring
    rw [e, integral_const_mul, integral_const_mul, hstep1]
    norm_num
  -- step 2: exchange of labels, `∫ Δg µ^{1/2} ψ⋆ = ∫ Δg µ⋆^{1/2} ψ`
  have hw : Measurable fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) :=
    (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hsym (x : Z) : ENNReal.ofReal (J.B ((exchangeParticleLabels x).1.1 -
      (exchangeParticleLabels x).1.2) (exchangeParticleLabels x).2) =
      ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) := by
    rcases x with ⟨⟨v, vs⟩, σ⟩
    change ENNReal.ofReal (J.B (vs - v) (-(σ : V))) = _
    simp only [CollisionKernel.B]
    rw [show vs - v = -(v - vs) by abel, norm_neg, inner_neg_neg]
  have hmp : MeasurePreserving (exchangeParticleLabels (d := 3)) J.collisionMeasure
      J.collisionMeasure := measurePreserving_exchangeParticleLabels_withDensity hw hsym
  have hPswap (p : V × V) : P p.swap = P p := by
    simp only [P, symmetrizedProduct, Prod.fst_swap, Prod.snd_swap]; ring
  have hexch : ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * (Real.sqrt (stdMaxwellian 3 x.1.2) * W x.1.2))
        ∂J.collisionMeasure =
      ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1))
        ∂J.collisionMeasure := by
    rw [← hmp.integral_comp' (fun x => (P (collisionPair x).2 - P (collisionPair x).1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [collisionPair_exchangeParticleLabels, hPswap]
    rfl
  have hi₂ : Integrable (fun x : Z => (P (collisionPair x).2 - P (collisionPair x).1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1)))
      J.collisionMeasure := hLDg.integrable_mul h₂
  have hi₃ : Integrable (fun x : Z => (P (collisionPair x).2 - P (collisionPair x).1) *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * (Real.sqrt (stdMaxwellian 3 x.1.2) * W x.1.2)))
      J.collisionMeasure := hLDg.integrable_mul h₃
  have hstep2 : ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) * Ψ (collisionPair x).1
      ∂J.collisionMeasure = 2 * ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1))
        ∂J.collisionMeasure := by
    have e : (fun x => (P (collisionPair x).2 - P (collisionPair x).1) * Ψ (collisionPair x).1) =
        fun x => (P (collisionPair x).2 - P (collisionPair x).1) *
          (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1)) +
          (P (collisionPair x).2 - P (collisionPair x).1) *
          (Real.sqrt (stdMaxwellian 3 x.1.1) * (Real.sqrt (stdMaxwellian 3 x.1.2) * W x.1.2)) := by
      funext x; rw [hΨ₁e]; ring
    rw [e, integral_add hi₂ hi₃, hexch]
    ring
  -- step 3: detailed balance
  set F : V → ℝ := fun v => Real.sqrt (stdMaxwellian 3 v) * g v
  have hdb (x : Z) : (P (collisionPair x).2 - P (collisionPair x).1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1)) =
      (stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2) * F (postVelStar x.1.1 x.1.2 x.2) +
        stdMaxwellian 3 (postVelStar x.1.1 x.1.2 x.2) * F (postVel x.1.1 x.1.2 x.2)) * W x.1.1 -
      (stdMaxwellian 3 x.1.2 * F x.1.1 + stdMaxwellian 3 x.1.1 * F x.1.2) * W x.1.1 := by
    rcases x with ⟨⟨v, vs⟩, σ⟩
    have hσ : ‖(σ : V)‖ = 1 := norm_eq_of_mem_sphere σ
    have hbal : Real.sqrt (stdMaxwellian 3 (postVel v vs σ)) *
        Real.sqrt (stdMaxwellian 3 (postVelStar v vs σ)) =
        Real.sqrt (stdMaxwellian 3 v) * Real.sqrt (stdMaxwellian 3 vs) :=
      sqrt_stdMaxwellian_mul_post v vs σ hσ
    have hsq (y : V) : stdMaxwellian 3 y = Real.sqrt (stdMaxwellian 3 y) ^ 2 :=
      (Real.sq_sqrt (stdMaxwellian_pos y).le).symm
    simp only [P, F, symmetrizedProduct, collisionPair]
    rw [hsq (postVel v vs σ), hsq (postVelStar v vs σ), hsq v, hsq vs]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    linear_combination (-(W v) * (Real.sqrt (stdMaxwellian 3 (postVel v vs σ)) *
      g (postVelStar v vs σ) + Real.sqrt (stdMaxwellian 3 (postVelStar v vs σ)) *
        g (postVel v vs σ))) * hbal
  -- step 4: pre/post on the gain
  have hΦ : Measurable fun p : (V × V) × (V × V) =>
      (stdMaxwellian 3 p.2.1 * F p.2.2 + stdMaxwellian 3 p.2.2 * F p.2.1) * W p.1.1 := by
    have hmu : Measurable (stdMaxwellian 3) := continuous_stdMaxwellian.measurable
    have hF : Measurable F := hq.mul hg
    fun_prop
  have hpp := integral_comp_collisionPair_eq J hk hb hΦ.stronglyMeasurable
  have hgain : Integrable (fun x : Z => (stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2) *
      F (postVelStar x.1.1 x.1.2 x.2) + stdMaxwellian 3 (postVelStar x.1.1 x.1.2 x.2) *
        F (postVel x.1.1 x.1.2 x.2)) * W x.1.1) J.collisionMeasure := by
    have := (integrable_comp_collisionPair_iff J hk hb hΦ.stronglyMeasurable).2
      (hB.congr (ae_of_all _ fun x => by simp only [F, collisionPair, Prod.swap]; ring))
    exact this
  have hstep4 : ∫ x, (P (collisionPair x).2 - P (collisionPair x).1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * (Real.sqrt (stdMaxwellian 3 x.1.1) * W x.1.1))
        ∂J.collisionMeasure =
      ∫ x, (stdMaxwellian 3 x.1.2 * F x.1.1 + stdMaxwellian 3 x.1.1 * F x.1.2) *
        (W (postVel x.1.1 x.1.2 x.2) - W x.1.1) ∂J.collisionMeasure := by
    simp_rw [hdb]
    rw [integral_sub hgain hA]
    have e1 : ∫ x, (stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2) * F (postVelStar x.1.1 x.1.2 x.2) +
        stdMaxwellian 3 (postVelStar x.1.1 x.1.2 x.2) * F (postVel x.1.1 x.1.2 x.2)) * W x.1.1
          ∂J.collisionMeasure =
        ∫ x, (stdMaxwellian 3 x.1.2 * F x.1.1 + stdMaxwellian 3 x.1.1 * F x.1.2) *
          W (postVel x.1.1 x.1.2 x.2) ∂J.collisionMeasure := by
      refine hpp.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      simp only [collisionPair, Prod.swap]; ring
    rw [e1, ← integral_sub hB hA]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [F]; ring
  rw [hfull, hstep2, hstep4]
  ring

/-- **AMSY's `⟨L_{Φ,b₂} h, h ⟨v⟩^{2k}⟩`**, the grazing part of `-B_{δ,ε}`, in the library's weak
form (cancellation form, `weakCollision`): `⟨Q_{b₂}(µ, h) + Q_{b₂}(h, µ), ⟨·⟩^{2k} h⟩`. -/
def grazingPairing (K : CollisionKernel 3) (ε k : ℝ) (f : V → ℝ) : ℝ :=
  weakCollision (grazingKernel K ε) (stdMaxwellian 3) f (fun v => bracket v ^ (2 * k) * f v) +
    weakCollision (grazingKernel K ε) f (stdMaxwellian 3) (fun v => bracket v ^ (2 * k) * f v)

end KineticTheory.Boltzmann.AMSY
