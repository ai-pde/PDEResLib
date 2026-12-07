import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.Enlargement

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

/-- Assume `IsBoundedCutoff J R`, `p` is measurable, and `∀ G : Vel d → ℝ≥0∞, Measurable G → ∫⁻ x,
G (p x) ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v`. Then the map `fun x => g (p x)`
belongs to $L^2$ with respect to `J.collisionMeasure`. -/
theorem memLp_comp_of_law (hJ : IsBoundedCutoff J R) {p : Z → Vel d} (hpm : Measurable p)
    (hp : ∀ G : Vel d → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (p x) ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v)
    (g : GaussianVelocitySpace d) :
    MemLp (fun x => g (p x)) 2 J.collisionMeasure := by
  have hg := (Lp.stronglyMeasurable g).measurable
  refine ⟨(hg.comp hpm).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    hp (fun v => ‖g v‖ₑ ^ (2 : ℝ≥0∞).toReal) (hg.enorm.pow_const _)]
  have hfin := Lp.eLpNorm_lt_top g
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hfin
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).2
    (ENNReal.mul_lt_top hJ.totalCrossSection_ne_top.lt_top hfin)

/-- `µ^{1/2}(w) g(w′)` is square integrable on the collision measure for any two of the four
velocities. -/
theorem memLp_sqrt_mul_comp (hJ : IsBoundedCutoff J R) {p q : Z → Vel d} (hpm : Measurable p)
    (hqm : Measurable q)
    (hp : ∀ G : Vel d → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (p x) ∂J.collisionMeasure = totalCrossSection J * ∫⁻ v, G v)
    (g : GaussianVelocitySpace d) :
    MemLp (fun x => (Real.sqrt (stdMaxwellian d (q x)) : ℂ) * g (p x)) 2 J.collisionMeasure := by
  refine (memLp_comp_of_law hJ hpm hp g).of_le ((Complex.measurable_ofReal.comp
    (continuous_stdMaxwellian.sqrt.measurable.comp hqm)).mul
      ((Lp.stronglyMeasurable g).measurable.comp hpm)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 (stdMaxwellian_le_one _))

variable (hJ : IsBoundedCutoff J R)
include hJ

/-- The incoming part `µ⋆^{1/2} g + µ^{1/2} g⋆` of the collision difference. -/
theorem memLp_incoming (g : GaussianVelocitySpace d) :
    MemLp (fun x : Z => (Real.sqrt (stdMaxwellian d x.1.2) : ℂ) * g x.1.1 +
      (Real.sqrt (stdMaxwellian d x.1.1) : ℂ) * g x.1.2) 2 J.collisionMeasure := by
  have hk := hJ.measurable_kin
  have hb := hJ.measurable_ang
  exact (memLp_sqrt_mul_comp hJ (by fun_prop) (by fun_prop)
    (fun G hG => lintegral_collisionMeasure_comp_fst hk hb hG) g).add
    (memLp_sqrt_mul_comp hJ (by fun_prop) (by fun_prop)
      (fun G hG => lintegral_collisionMeasure_comp_snd hk hb hG) g)

/-- The outgoing part `µ⋆′^{1/2} g′ + µ′^{1/2} g⋆′` of the collision difference. -/
theorem memLp_outgoing (g : GaussianVelocitySpace d) :
    MemLp (fun x : Z =>
      (Real.sqrt (stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2)) : ℂ) *
        g (postVel x.1.1 x.1.2 x.2) +
      (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) : ℂ) *
        g (postVelStar x.1.1 x.1.2 x.2)) 2 J.collisionMeasure := by
  have hk := hJ.measurable_kin
  have hb := hJ.measurable_ang
  exact (memLp_sqrt_mul_comp hJ (by fun_prop) (by fun_prop)
    (fun G hG => lintegral_collisionMeasure_comp_postVel hk hb hG) g).add
    (memLp_sqrt_mul_comp hJ (by fun_prop) (by fun_prop)
      (fun G hG => lintegral_collisionMeasure_comp_postVelStar hk hb hG) g)

/-- `collisionDifference (g : Vel d → ℂ)` belongs to $L^2$ with respect to `J.collisionMeasure`.
-/
theorem memLp_collisionDifference (g : GaussianVelocitySpace d) :
    MemLp (collisionDifference (g : Vel d → ℂ)) 2 J.collisionMeasure :=
  (memLp_outgoing hJ g).sub (memLp_incoming hJ g)

omit hJ in
/-- Assume `f` belongs to $L^2$ with respect to `J.collisionMeasure` and `h` belongs to $L^2$ with
respect to `J.collisionMeasure`. Then `fun x => conj (f x) * h x` is integrable with respect to
`J.collisionMeasure`. -/
theorem integrable_conj_mul {f h : Z → ℂ} (hf : MemLp f 2 J.collisionMeasure)
    (hh : MemLp h 2 J.collisionMeasure) :
    Integrable (fun x => conj (f x) * h x) J.collisionMeasure :=
  hf.star.integrable_mul hh

end SquareIntegrable

/-! ### The symmetrization -/

/-- The collision difference as a function of the colliding pairs `((v, v⋆), (v′, v⋆′))`. -/
def pairCollisionDifference (g : Vel d → ℂ) (p : P) : ℂ :=
  ((Real.sqrt (stdMaxwellian d p.2.2) : ℂ) * g p.2.1 +
      (Real.sqrt (stdMaxwellian d p.2.1) : ℂ) * g p.2.2) -
    ((Real.sqrt (stdMaxwellian d p.1.2) : ℂ) * g p.1.1 +
      (Real.sqrt (stdMaxwellian d p.1.1) : ℂ) * g p.1.2)

/-- `collisionDifference g x` equals `pairCollisionDifference g (collisionPair x)`. -/
theorem collisionDifference_eq_pair (g : Vel d → ℂ) (x : Z) :
    collisionDifference g x = pairCollisionDifference g (collisionPair x) :=
  rfl

/-- If `g` is measurable, then `pairCollisionDifference g` is measurable. -/
theorem measurable_pairCollisionDifference {g : Vel d → ℂ} (hg : Measurable g) :
    Measurable (pairCollisionDifference g) := by
  have hq : Measurable fun w : Vel d => (Real.sqrt (stdMaxwellian d w) : ℂ) :=
    Complex.measurable_ofReal.comp continuous_stdMaxwellian.sqrt.measurable
  unfold pairCollisionDifference
  exact (((hq.comp measurable_snd.snd).mul (hg.comp measurable_snd.fst)).add
    ((hq.comp measurable_snd.fst).mul (hg.comp measurable_snd.snd))).sub
    (((hq.comp measurable_fst.snd).mul (hg.comp measurable_fst.fst)).add
      ((hq.comp measurable_fst.fst).mul (hg.comp measurable_fst.snd)))

/-- `pairCollisionDifference g (p.1.swap, p.2.swap)` equals `pairCollisionDifference g p`. -/
theorem pairCollisionDifference_swap_swap (g : Vel d → ℂ) (p : P) :
    pairCollisionDifference g (p.1.swap, p.2.swap) = pairCollisionDifference g p := by
  simp only [pairCollisionDifference, Prod.fst_swap, Prod.snd_swap]
  ring

variable {J : CollisionKernel d} {R : ℝ} (hJ : IsBoundedCutoff J R)
include hJ

/-- Pre/post exchange: `∫ conj(Δg) Δψ = -2 ∫ conj(Δg) (µ⋆^{1/2} ψ + µ^{1/2} ψ⋆)`. -/
theorem integral_conj_collisionDifference_mul (g ψ : GaussianVelocitySpace d) :
    ∫ x, conj (collisionDifference (g : Vel d → ℂ) x) * collisionDifference (ψ : Vel d → ℂ) x
        ∂J.collisionMeasure =
      -2 * ∫ x, conj (collisionDifference (g : Vel d → ℂ) x) *
        ((Real.sqrt (stdMaxwellian d x.1.2) : ℂ) * ψ x.1.1 +
          (Real.sqrt (stdMaxwellian d x.1.1) : ℂ) * ψ x.1.2) ∂J.collisionMeasure := by
  have hg := (Lp.stronglyMeasurable g).measurable
  have hψ := (Lp.stronglyMeasurable ψ).measurable
  have hq : Measurable fun w : Vel d => (Real.sqrt (stdMaxwellian d w) : ℂ) :=
    Complex.measurable_ofReal.comp continuous_stdMaxwellian.sqrt.measurable
  set D := pairCollisionDifference (g : Vel d → ℂ)
  let I (p : P) : ℂ := (Real.sqrt (stdMaxwellian d p.1.2) : ℂ) * ψ p.1.1 +
    (Real.sqrt (stdMaxwellian d p.1.1) : ℂ) * ψ p.1.2
  let O (p : P) : ℂ := (Real.sqrt (stdMaxwellian d p.2.2) : ℂ) * ψ p.2.1 +
    (Real.sqrt (stdMaxwellian d p.2.1) : ℂ) * ψ p.2.2
  have hΨ : StronglyMeasurable fun p => conj (D p) * I p := by
    refine Measurable.stronglyMeasurable ?_
    exact (Complex.continuous_conj.measurable.comp (measurable_pairCollisionDifference hg)).mul
      (((hq.comp measurable_fst.snd).mul (hψ.comp measurable_fst.fst)).add
        ((hq.comp measurable_fst.fst).mul (hψ.comp measurable_fst.snd)))
  have hex := integral_comp_collisionPair_eq J hJ.measurable_kin hJ.measurable_ang hΨ
  have hswap (p : P) : conj (D p.swap) * I p.swap = -(conj (D p) * O p) := by
    simp only [D, pairCollisionDifference, Prod.fst_swap, Prod.snd_swap, I, O, map_sub]
    ring
  simp only [hswap, integral_neg] at hex
  have hDg := memLp_collisionDifference hJ g
  have hin : Integrable (fun x => conj (D (collisionPair x)) * I (collisionPair x))
      J.collisionMeasure := integrable_conj_mul hDg (memLp_incoming hJ ψ)
  have hout : Integrable (fun x => conj (D (collisionPair x)) * O (collisionPair x))
      J.collisionMeasure := integrable_conj_mul hDg (memLp_outgoing hJ ψ)
  have hsplit : (fun x => conj (collisionDifference (g : Vel d → ℂ) x) *
      collisionDifference (ψ : Vel d → ℂ) x) = fun x =>
      conj (D (collisionPair x)) * O (collisionPair x) -
        conj (D (collisionPair x)) * I (collisionPair x) := by
    funext x
    simp only [collisionDifference_eq_pair, D, pairCollisionDifference, I, O]
    ring
  rw [hsplit, integral_sub hout hin]
  change _ = -2 * ∫ x, conj (D (collisionPair x)) * I (collisionPair x) ∂J.collisionMeasure
  rw [show (∫ x, conj (D (collisionPair x)) * O (collisionPair x) ∂J.collisionMeasure) =
    -∫ x, conj (D (collisionPair x)) * I (collisionPair x) ∂J.collisionMeasure by
      rw [hex, neg_neg]]
  ring

/-- Exchange of the particle labels: `∫ conj(Δg) µ^{1/2} ψ⋆ = ∫ conj(Δg) µ⋆^{1/2} ψ`. -/
theorem integral_conj_collisionDifference_mul_exchange (g ψ : GaussianVelocitySpace d) :
    ∫ x, conj (collisionDifference (g : Vel d → ℂ) x) *
        ((Real.sqrt (stdMaxwellian d x.1.1) : ℂ) * ψ x.1.2) ∂J.collisionMeasure =
      ∫ x, conj (collisionDifference (g : Vel d → ℂ) x) *
        ((Real.sqrt (stdMaxwellian d x.1.2) : ℂ) * ψ x.1.1) ∂J.collisionMeasure := by
  have hw : Measurable fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) :=
    measurable_collisionDensity hJ.measurable_kin hJ.measurable_ang
  have hsym (x : Z) : ENNReal.ofReal (J.B ((exchangeParticleLabels x).1.1 -
      (exchangeParticleLabels x).1.2) (exchangeParticleLabels x).2) =
      ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) := by
    rcases x with ⟨⟨v, vs⟩, σ⟩
    change ENNReal.ofReal (J.B (vs - v) (-(σ : Vel d))) = _
    simp only [CollisionKernel.B]
    rw [show vs - v = -(v - vs) by abel, norm_neg, inner_neg_neg]
  have hmp : MeasurePreserving (exchangeParticleLabels (d := d)) J.collisionMeasure
      J.collisionMeasure := measurePreserving_exchangeParticleLabels_withDensity hw hsym
  rw [← hmp.integral_comp' (fun x => conj (collisionDifference (g : Vel d → ℂ) x) *
    ((Real.sqrt (stdMaxwellian d x.1.2) : ℂ) * ψ x.1.1))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : (exchangeParticleLabels x).1 = x.1.swap := rfl
  simp only [collisionDifference_eq_pair, collisionPair_exchangeParticleLabels,
    pairCollisionDifference_swap_swap, he, Prod.fst_swap, Prod.snd_swap]

/-! ### Detailed balance and the identity `L_J = K_J - ν_J` -/

omit hJ in
/-- `µ⋆^{1/2} Δg` is the integrand of `K_J` at `µ^{1/2} g` minus `µ⋆ g`. -/
theorem sqrt_mul_collisionDifference (g : Vel d → ℂ) (x : Z) :
    (Real.sqrt (stdMaxwellian d x.1.2) : ℂ) * collisionDifference g x =
      boundedPartIntegrand (fun w => (Real.sqrt (stdMaxwellian d w) : ℂ) * g w) x -
        (stdMaxwellian d x.1.2 : ℂ) * g x.1.1 := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  have hσ : ‖(σ : Vel d)‖ = 1 := norm_eq_of_mem_sphere σ
  set v' := postVel v vs σ
  set vs' := postVelStar v vs σ
  have hbal := sqrt_stdMaxwellian_mul_post v vs σ hσ
  have hsqC (w : Vel d) :
      ((stdMaxwellian d w : ℝ) : ℂ) = (Real.sqrt (stdMaxwellian d w) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (stdMaxwellian_pos w).le]
  have hp : (Real.sqrt (stdMaxwellian d v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'
  have hbalC : (Real.sqrt (stdMaxwellian d v') : ℂ) * (Real.sqrt (stdMaxwellian d vs') : ℂ) =
      (Real.sqrt (stdMaxwellian d v) : ℂ) * (Real.sqrt (stdMaxwellian d vs) : ℂ) := by
    exact_mod_cast hbal
  clear hbal
  change (Real.sqrt (stdMaxwellian d vs) : ℂ) * (((Real.sqrt (stdMaxwellian d vs') : ℂ) * g v' +
      (Real.sqrt (stdMaxwellian d v') : ℂ) * g vs') - ((Real.sqrt (stdMaxwellian d vs) : ℂ) * g v +
      (Real.sqrt (stdMaxwellian d v) : ℂ) * g vs)) = ((Real.sqrt (stdMaxwellian d v))⁻¹ : ℂ) *
      ((stdMaxwellian d v' : ℂ) * ((Real.sqrt (stdMaxwellian d vs') : ℂ) * g vs') +
        (stdMaxwellian d vs' : ℂ) * ((Real.sqrt (stdMaxwellian d v') : ℂ) * g v') -
        (stdMaxwellian d v : ℂ) * ((Real.sqrt (stdMaxwellian d vs) : ℂ) * g vs)) -
      (stdMaxwellian d vs : ℂ) * g v
  rw [hsqC v', hsqC vs', hsqC v, hsqC vs]
  generalize (Real.sqrt (stdMaxwellian d v) : ℂ) = p at *
  generalize (Real.sqrt (stdMaxwellian d vs) : ℂ) = q at *
  generalize (Real.sqrt (stdMaxwellian d v') : ℂ) = r at *
  generalize (Real.sqrt (stdMaxwellian d vs') : ℂ) = t at *
  rw [show r ^ 2 * (t * g vs') + t ^ 2 * (r * g v') - p ^ 2 * (q * g vs) =
      p * (q * (r * g vs' + t * g v') - p * q * g vs) by
    linear_combination (r * g vs' + t * g v') * hbalC, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  ring

/-- **`L(µ)_J = K_J - ν_J`** for a bounded cutoff kernel `J`, in weak form: with
`K_J = A_J ∘ µ^{1/2}` (`boundedPartOp`) and the loss frequency `ν_J(v) = ∫∫ B_J µ(v⋆)`,
`⟪K_J g, ψ⟫ = ⟪ν_J g, ψ⟫ - ¼ ∫ conj(Δg) Δψ dµ_J`. -/
theorem inner_boundedPartOp_sqrtMaxwellian (g ψ : GaussianVelocitySpace d) :
    ⟪boundedPartOp J (mulL2CLM (sqrtMaxwellianSymbol d) g), ψ⟫_ℂ =
      ∫ x, (stdMaxwellian d x.1.2 : ℂ) * (conj (g x.1.1) * ψ x.1.1) ∂J.collisionMeasure -
        (1 / 4 : ℂ) * ∫ x, conj (collisionDifference (g : Vel d → ℂ) x) *
          collisionDifference (ψ : Vel d → ℂ) x ∂J.collisionMeasure := by
  have hk := hJ.measurable_kin
  have hb := hJ.measurable_ang
  set a : Vel d → ℂ := fun w => (Real.sqrt (stdMaxwellian d w) : ℂ)
  have hDg := memLp_collisionDifference hJ g
  have hm₁ := memLp_sqrt_mul_comp hJ (p := fun x : Z => x.1.1) (q := fun x : Z => x.1.2)
    (by fun_prop) (by fun_prop) (fun G hG => lintegral_collisionMeasure_comp_fst hk hb hG)
  have hm₂ := memLp_sqrt_mul_comp hJ (p := fun x : Z => x.1.2) (q := fun x : Z => x.1.1)
    (by fun_prop) (by fun_prop) (fun G hG => lintegral_collisionMeasure_comp_snd hk hb hG)
  have hi₁ := integrable_conj_mul hDg (hm₁ ψ)
  have hi₂ := integrable_conj_mul hDg (hm₂ ψ)
  have hiν := integrable_conj_mul (hm₁ g) (hm₁ ψ)
  have hsym := integral_conj_collisionDifference_mul hJ g ψ
  simp_rw [mul_add] at hsym
  rw [integral_add hi₁ hi₂, integral_conj_collisionDifference_mul_exchange hJ g ψ] at hsym
  have hpt (x : Z) : conj (boundedPartIntegrand (fun w => a w * g w) x) * ψ x.1.1 =
      conj (collisionDifference (g : Vel d → ℂ) x) * (a x.1.2 * ψ x.1.1) +
        conj (a x.1.2 * g x.1.1) * (a x.1.2 * ψ x.1.1) := by
    have h := sqrt_mul_collisionDifference (g : Vel d → ℂ) x
    rw [eq_sub_iff_add_eq] at h
    rw [← h]
    have hμ : (stdMaxwellian d x.1.2 : ℂ) = conj (a x.1.2) * a x.1.2 := by
      simp only [a, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (stdMaxwellian_pos _).le]
    rw [hμ]
    simp only [a, map_add, map_mul, Complex.conj_ofReal]
    ring
  rw [inner_boundedPartOp hJ, boundedPartPairing]
  calc ∫ x, conj (boundedPartIntegrand ⇑(mulL2CLM (sqrtMaxwellianSymbol d) g) x) * ψ x.1.1
        ∂J.collisionMeasure
      = ∫ x, (conj (collisionDifference (g : Vel d → ℂ) x) * (a x.1.2 * ψ x.1.1) +
          conj (a x.1.2 * g x.1.1) * (a x.1.2 * ψ x.1.1)) ∂J.collisionMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [boundedPartIntegrand_congr J (coeFn_mulL2 (sqrtMaxwellianSymbol d) g)]
          with x hx
        rw [mulL2CLM_apply, hx]
        exact hpt x
    _ = _ := by
        rw [integral_add hi₁ hiν]
        have hν : ∫ x, conj (a x.1.2 * g x.1.1) * (a x.1.2 * ψ x.1.1) ∂J.collisionMeasure =
            ∫ x, (stdMaxwellian d x.1.2 : ℂ) * (conj (g x.1.1) * ψ x.1.1) ∂J.collisionMeasure := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          have hμ : (stdMaxwellian d x.1.2 : ℂ) = a x.1.2 * a x.1.2 := by
            simp only [a, ← Complex.ofReal_mul, Real.mul_self_sqrt (stdMaxwellian_pos _).le]
          simp only [hμ, map_mul, a, Complex.conj_ofReal]
          ring
        rw [hν, hsym]
        ring

/-! ### (4.3) for the non-cutoff kernel -/

end KineticTheory.Boltzmann.AMSY
