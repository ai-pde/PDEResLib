import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Lift

/-!
# The weak formulation of AMSY (1.4) as stated in the paper

The Cauchy problem (1.4) of Alonso–Morimoto–Sun–Yang for the perturbation `f` of the
Maxwellian `µ` on `𝕋³ × ℝ³` reads `∂ₜ f + v · ∇ₓ f = Q(µ + f, µ + f)`, `f(0) = f₀`. Its weak
solutions are tested against real smooth functions `ψ(t, x, v)` with compact support in
`[0, T) × 𝕋³ × ℝ³`:
`∫₀ᵀ ∫_{𝕋³} ∫ f (∂ₜ ψ + v · ∇ₓ ψ) dv dx dt + ∫₀ᵀ ∫_{𝕋³} ⟨Q(µ + f, µ + f), ψ⟩ dx dt
  + ∫_{𝕋³} ∫ f₀ ψ(0) dv dx = 0`,
the collision term being the continuous weak form of Prop 2.2 (the library's `weakCollision`, in
cancellation form, as in `collisionMoment`).

A function on `𝕋³` is a `ℤ³`-periodic function on `ℝ³`; the test is evaluated on the torus
through the representative `TorusSobolev.cellRep θ ∈ (0, 1]³` of `θ ∈ 𝕋³`.

The mode-wise notion `IsWeakSolution` (`Spaces/WeakForm.lean`) tests the same identity with the
complex tests `η(t) e^{-2πi n·x} φ(v)`.

## Main definitions

* `PaperTestFunction T`: the real test functions;
* `IsPaperWeakSolution K T f₀ f`: the weak formulation of [11].
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal ContDiff PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The real test functions of the weak formulation of AMSY (1.4): smooth functions of
`(t, x, v) ∈ ℝ × ℝ³ × ℝ³`, `ℤ³`-periodic in `x` (that is, functions on `𝕋³`), supported in
`[-R, T'] × ℝ³ × B_R` for some `R` and some `T' < T`. -/
structure PaperTestFunction (T : ℝ) where
  /-- The test function `ψ(t, x, v)`. -/
  toFun : ℝ → Vel 3 → Vel 3 → ℝ
  contDiff : ContDiff ℝ ∞ fun p : ℝ × Vel 3 × Vel 3 => toFun p.1 p.2.1 p.2.2
  periodic : ∀ t x v (z : Fin 3 → ℤ),
    toFun t (x + PoissonSummation.latticePt z) v = toFun t x v
  exists_support : ∃ R T' : ℝ, T' < T ∧
    ∀ t x v, (t ≤ -R ∨ T' ≤ t ∨ R ≤ ‖v‖) → toFun t x v = 0

namespace PaperTestFunction

variable {T : ℝ}

instance : CoeFun (PaperTestFunction T) fun _ => ℝ → Vel 3 → Vel 3 → ℝ :=
  ⟨PaperTestFunction.toFun⟩

/-- The value of the test at a point `θ` of the torus. -/
def onTorus (ψ : PaperTestFunction T) (t : ℝ) (θ : Position) (v : Vel 3) : ℝ :=
  ψ t (TorusSobolev.cellRep θ) v

/-- The kinetic derivative `∂ₜ ψ + v · ∇ₓ ψ`, evaluated on the torus. -/
def kineticDeriv (ψ : PaperTestFunction T) (t : ℝ) (θ : Position) (v : Vel 3) : ℝ :=
  deriv (fun s => ψ s (TorusSobolev.cellRep θ) v) t +
    fderiv ℝ (fun x => ψ t x v) (TorusSobolev.cellRep θ) v

end PaperTestFunction

/-- The weak formulation of AMSY (1.4) as stated in [11]: `f` is essentially bounded in time
with values in `Y_l`, real, its collision term is integrable, and for every real test function
`ψ` with compact support in `[0, T) × 𝕋³ × ℝ³`
`∫₀ᵀ ∫_{𝕋³} ∫ f (∂ₜ ψ + v · ∇ₓ ψ) + ∫₀ᵀ ∫_{𝕋³} ⟨Q(µ + f, µ + f), ψ⟩ + ∫_{𝕋³} ∫ f₀ ψ(0) = 0`. -/
def IsPaperWeakSolution (K : CollisionKernel 3) (T : ℝ) {m₀ : ℝ≥0} {k : ℝ}
    (f₀ : PhaseSobolev 0 m₀ k) (f : ℝ → PhaseSobolev 0 m₀ k) : Prop :=
  MemLp f ⊤ (volume.restrict (Ioo 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) ∧
  ∀ ψ : PaperTestFunction T,
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun θ : Position =>
        weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ))) ∧
    IntegrableOn (fun t => ∫ θ : Position,
      weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ)) (Ioo 0 T) ∧
    (∫ t in Ioo 0 T, ∫ θ : Position, ∫ v, (f t).perturbation θ v * ψ.kineticDeriv t θ v) +
      (∫ t in Ioo 0 T, ∫ θ : Position,
        weakCollision K ((f t).density θ) ((f t).density θ) (ψ.onTorus t θ)) +
      ∫ θ : Position, ∫ v, f₀.perturbation θ v * ψ.onTorus 0 θ v = 0

end KineticTheory.Boltzmann.AMSY
