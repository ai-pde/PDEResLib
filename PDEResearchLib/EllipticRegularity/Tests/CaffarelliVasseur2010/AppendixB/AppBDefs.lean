import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Equation
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonKernel

/-!
# Appendix B: shared definitions

Space-time is `ℝ × ℝᴺ` with the product (max) distance and norm.

* `BddHolderOn g S α C` — `‖g‖ ≤ C` on `S` and `‖g p − g q‖ ≤ C |p − q|^α` for `p, q ∈ S`;
* `HolderRepr θ t₁ α C` — `θ : ℝ → ℝᴺ → F` has a representative `g` with `BddHolderOn g` on
  `[t₁, ∞) × ℝᴺ` and `θ t = g(t, ·)` a.e. for every `t ≥ t₁`;
* `gradP t x = ∇ₓP_t(x) = −(N+1) c_N t (|x|² + t²)^{−(N+3)/2} x`, the spatial gradient of the
  Poisson kernel `P_t(x) = c_N t (|x|² + t²)^{−(N+1)/2}` (`halfSpacePoissonKernel`), the
  fundamental solution of `∂ₜ + Λ`;
* `freeTerm b t₁ c (t, x) = ∫ P_{t−t₁}(x − (t−t₁)c − x₁) b(x₁) dx₁` — the free evolution from time
  `t₁` of the data `b` in the Galilean frame of velocity `c`;
* `duhamelTerm G t₁ c (t, x) = ∫_{t₁}^{t} ∫ ∇ₓP_{t−s}(x − (t−s)c − x₁) · (G(s, x₁) − G(s, x − (t−s)c)) dx₁ ds`
  — the Duhamel integral `∫_{t₁}^t ∇ₓP_{t−s} ∗ G(s)` in the frame `c`, written with the value at the
  kernel centre subtracted (`∫ ∇ₓP_τ = 0`) so that it converges absolutely for Hölder `G`.

The Duhamel formula of `AppBDuhamel` reads `g = freeTerm − duhamelTerm ((g − a)(w − c))` for the
drift–diffusion equation `∂ₜθ + div(wθ) + Λθ = 0`.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

open PDEResLib.Laplace (halfSpacePoissonKernel)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `g` is bounded by `C` and `α`-Hölder with constant `C` on `S`. -/
def BddHolderOn {F : Type*} [NormedAddCommGroup F] (g : ℝ × E → F) (S : Set (ℝ × E))
    (α C : ℝ) : Prop :=
  (∀ p ∈ S, ‖g p‖ ≤ C) ∧ ∀ p ∈ S, ∀ q ∈ S, ‖g p - g q‖ ≤ C * dist p q ^ α

/-- `θ` has a representative on `[t₁, ∞) × ℝᴺ` bounded by `C` and `α`-Hölder with constant `C`. -/
def HolderRepr {F : Type*} [NormedAddCommGroup F] (θ : ℝ → E → F) (t₁ α C : ℝ) : Prop :=
  ∃ g : ℝ × E → F, BddHolderOn g (Ici t₁ ×ˢ univ) α C ∧
    ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x)

/-- The spatial gradient of the Poisson kernel, `∇ₓP_t(x) = −(N+1) c_N t (|x|² + t²)^{−(N+3)/2} x`. -/
def gradP (t : ℝ) (x : E) : E :=
  (-((N : ℝ) + 1) * lapConst N * t * (‖x‖ ^ 2 + t ^ 2) ^ (-((N : ℝ) + 3) / 2)) • x

/-- The free evolution `(P_{t−t₁} ∗ b)(x − (t − t₁)c)` of `b` from time `t₁` in the frame `c`. -/
def freeTerm (b : E → ℝ) (t₁ : ℝ) (c : E) (p : ℝ × E) : ℝ :=
  ∫ x₁, halfSpacePoissonKernel E (p.1 - t₁) (p.2 - (p.1 - t₁) • c - x₁) * b x₁

/-- The Duhamel integral `∫_{t₁}^t (∇ₓP_{t−s} ∗ G(s))(x − (t − s)c) ds`, with the value of `G(s)` at
the kernel centre subtracted. -/
def duhamelTerm (G : ℝ × E → E) (t₁ : ℝ) (c : E) (p : ℝ × E) : ℝ :=
  ∫ s in Ioo t₁ p.1, ∫ x₁, ⟪gradP (p.1 - s) (p.2 - (p.1 - s) • c - x₁),
    G (s, x₁) - G (s, p.2 - (p.1 - s) • c)⟫

end CaffarelliVasseur2010
