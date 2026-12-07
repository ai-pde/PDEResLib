import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.Enlargement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-!
# The splittings (4.3) and (4.21) of AMSY as operator identities

**(4.3)** On the Gaussian space, `L(µ) = K_{δ,ε} - Λ_{δ,ε}` with `K_{δ,ε}` bounded
(`gaussianBoundedPart`). We define the dissipative part as `-Λ_{δ,ε} = L(µ) - K_{δ,ε}` on the
domain of `L(µ)` (`gaussianDissipativePart`), so that `L(µ) = -Λ_{δ,ε} + K_{δ,ε}` holds exactly
(`linearizedOperator_eq_addBounded`).

**(4.21)** AMSY consider `𝓛 = L - v·∇ₓ`, `L f = Q(µ, f) + Q(f, µ)`, "as a closed operator" on
`𝓔 = L²(⟨v⟩^k, 𝕋³ × ℝ³)` and split `𝓛 = A_{δ,ε} - B_{δ,ε}`. The realization of `𝓛` on `𝓔` is
not specified. Here it is built from a realization `l` of `L(µ) - v·∇ₓ` on the Gaussian space
(in the conjugated variable `h`, `f = µ^{1/2} h`) by transport along `i h = µ^{1/2} h` and
closure:

  `𝓛 = closure (i l i⁻¹)`, `D(i l i⁻¹) = i(D(l))` (`enlargedOperator`).

This is the minimal closed extension of `l` to `𝓔`. It extends `l` along `i` by construction
(`isExtensionAlong_enlargedOperator`), which is the compatibility hypothesis of G4
(`Spectral.IsExtensionAlong`); if `𝓛 - i A` is dissipative on `i(D(l))` (AMSY Theorem 4.3) then
`i l i⁻¹` is closable, and by G4's generation theorem the closure generates a semigroup, so it is
the unique dissipative-perturbation realization. With `A = A_{δ,ε}` the dissipative part is
`-B_{δ,ε} = 𝓛 - i A_{δ,ε}` on `D(𝓛)` (`enlargedDissipativePart`) and (4.21) reads
`𝓛 = -B_{δ,ε} + i A_{δ,ε}` (`enlargedOperator_eq_addBounded`), in exactly the form
`C0Semigroup.addBounded B (i.comp A)` that G4's theorems take. On the small space, `-B_{δ,ε}`
extends `l - K_{δ,ε}` (`isExtensionAlong_enlargedDissipativePart`).

The constructions are generic in `i` and `l` (decision D9: generic pieces stay in `AMSY-Hk/`
until promoted). They are specialized to the velocity space with `l = L(µ)`
(`weightedLinearizedOperator`) and to the phase space with any `l` (`weightedGenerator`); the
phase-space realization of `L(µ) - v·∇ₓ` is built in the Gaussian line (S3).

Sign convention: G4 writes the generator as `B + i A` with `B` dissipative; AMSY write
`A - B`. The operators named `…DissipativePart` here are G4's `B`, i.e. AMSY's `-Λ_{δ,ε}` and
`-B_{δ,ε}`.

## Main definitions

* `transportAlong i l`: `i l i⁻¹` on `i(D(l))` (its graph is `(i × i)(graph l)`);
* `enlargedOperator i l`: its closure; `enlargedDissipativePart i l A = enlargedOperator i l - i A`;
* `gaussianDissipativePart K χ ε`: `-Λ_{δ,ε} = L(µ) - K_{δ,ε}`;
* `weightedLinearizedOperator K k`, `weightedLinearizedDissipativePart K χ ε k`: `L` and
  `-B_{δ,ε}` (without transport) on `L²(⟨v⟩^k)`;
* `weightedGenerator l k`, `weightedDissipativePart l K χ ε k`: `𝓛` and `-B_{δ,ε}` on
  `L²(⟨v⟩^k, 𝕋ᵈ × ℝᵈ)`.

## Main results

* `linearizedOperator_eq_addBounded`: (4.3);
* `weightedGenerator_eq_addBounded`, `weightedLinearizedOperator_eq_addBounded`: (4.21);
* `isExtensionAlong_weightedGenerator`: G4's compatibility hypothesis
  `IsExtensionAlong (addBounded B (i.comp A)) l i`;
* `isExtensionAlong_weightedDissipativePart`: `-B_{δ,ε}` extends `l - K_{δ,ε}` along `i`.
-/

open MeasureTheory Set PDEResLib C0Semigroup
open scoped NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Transport and closure along an embedding -/

section Generic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup X]
  [NormedSpace ℂ X]

/-- The **transport** `i l i⁻¹` of a partial operator `l` along `i`: the partial operator whose
graph is the image of the graph of `l` under `i × i` (`graph_transportAlong`, for injective
`i`). -/
def transportAlong (i : E →L[ℂ] X) (l : E →ₗ.[ℂ] E) : X →ₗ.[ℂ] X :=
  (l.graph.map ((i : E →ₗ[ℂ] X).prodMap (i : E →ₗ[ℂ] X))).toLinearPMap

/-- If `i` is injective, then `(transportAlong i l).graph` equals `l.graph.map ((i : E →ₗ[ℂ]
X).prodMap (i : E →ₗ[ℂ] X))`. -/
theorem graph_transportAlong {i : E →L[ℂ] X} (hi : Function.Injective i) (l : E →ₗ.[ℂ] E) :
    (transportAlong i l).graph = l.graph.map ((i : E →ₗ[ℂ] X).prodMap (i : E →ₗ[ℂ] X)) := by
  refine Submodule.toLinearPMap_graph_eq _ fun p hp hp₁ => ?_
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨y, hy₁, hy₂⟩ := (l.mem_graph_iff).1 hq
  have h0 : q.1 = 0 := hi (by simpa using hp₁)
  change i q.2 = 0
  rw [← hy₂, show y = 0 from Subtype.ext (hy₁.trans h0), LinearPMap.map_zero, _root_.map_zero]

/-- Transporting the operator along the embedding extends its original action. -/
theorem isExtensionAlong_transportAlong {i : E →L[ℂ] X} (hi : Function.Injective i)
    (l : E →ₗ.[ℂ] E) : Spectral.IsExtensionAlong (transportAlong i l) l i := by
  intro x
  have hm : (i x, i (l x)) ∈ (transportAlong i l).graph := by
    rw [graph_transportAlong hi]
    exact ⟨((x : E), l x), l.mem_graph x, rfl⟩
  obtain ⟨y, hy₁, hy₂⟩ := ((transportAlong i l).mem_graph_iff).1 hm
  have hy : (y : X) = i x := hy₁
  have hy' : transportAlong i l y = i (l x) := hy₂
  refine ⟨hy ▸ y.2, ?_⟩
  rw [← hy']
  congr 1
  exact Subtype.ext hy.symm

/-- An operator extending a given extension also agrees with the original operator along the
embedding. -/
theorem isExtensionAlong_of_le {i : E →L[ℂ] X} {l : E →ₗ.[ℂ] E} {L L' : X →ₗ.[ℂ] X}
    (h : Spectral.IsExtensionAlong L l i) (hLL : L ≤ L') : Spectral.IsExtensionAlong L' l i :=
  fun x => by
    obtain ⟨hx, he⟩ := h x
    exact ⟨hLL.1 hx, (hLL.2 (x := ⟨i x, hx⟩) (y := ⟨i x, hLL.1 hx⟩) rfl).symm.trans he⟩

/-- The **enlarged operator**: the closure of `i l i⁻¹`, the minimal closed extension of `l` to
`X` along `i`. -/
def enlargedOperator (i : E →L[ℂ] X) (l : E →ₗ.[ℂ] E) : X →ₗ.[ℂ] X :=
  (transportAlong i l).closure

/-- The enlarged operator extends the original action along the inclusion. -/
theorem isExtensionAlong_enlargedOperator {i : E →L[ℂ] X} (hi : Function.Injective i)
    (l : E →ₗ.[ℂ] E) : Spectral.IsExtensionAlong (enlargedOperator i l) l i :=
  isExtensionAlong_of_le (isExtensionAlong_transportAlong hi l) (LinearPMap.le_closure _)

/-- The **dissipative part** `enlargedOperator i l - i A` on the domain of the enlarged operator
(G4's `B`). -/
def enlargedDissipativePart (i : E →L[ℂ] X) (l : E →ₗ.[ℂ] E) (A : X →L[ℂ] E) : X →ₗ.[ℂ] X :=
  addBounded (enlargedOperator i l) (-(i ∘L A))

/-- `addBounded (addBounded L (-K)) K` equals `L`. -/
theorem addBounded_addBounded_neg (L : X →ₗ.[ℂ] X) (K : X →L[ℂ] X) :
    addBounded (addBounded L (-K)) K = L := by
  refine LinearPMap.ext (show (addBounded (addBounded L (-K)) K).domain = L.domain from rfl)
    fun y hy hy' => ?_
  change L ⟨y, hy'⟩ + (-K) y + K y = L ⟨y, hy'⟩
  simp

/-- The enlarged operator is `B + i A` with `B` its dissipative part. -/
theorem enlargedOperator_eq_addBounded (i : E →L[ℂ] X) (l : E →ₗ.[ℂ] E) (A : X →L[ℂ] E) :
    enlargedOperator i l = addBounded (enlargedDissipativePart i l A) (i ∘L A) :=
  (addBounded_addBounded_neg _ _).symm

/-- G4's compatibility hypothesis for the splitting: `B + i A` extends `l` along `i`. -/
theorem isExtensionAlong_addBounded_enlargedDissipativePart {i : E →L[ℂ] X}
    (hi : Function.Injective i) (l : E →ₗ.[ℂ] E) (A : X →L[ℂ] E) :
    Spectral.IsExtensionAlong (addBounded (enlargedDissipativePart i l A) (i ∘L A)) l i := by
  rw [← enlargedOperator_eq_addBounded]
  exact isExtensionAlong_enlargedOperator hi l

/-- The dissipative part extends `l - A i` along `i`: on `i(D(l))`, `B (i g) = i (l g - A i g)`. -/
theorem isExtensionAlong_enlargedDissipativePart {i : E →L[ℂ] X} (hi : Function.Injective i)
    (l : E →ₗ.[ℂ] E) (A : X →L[ℂ] E) :
    Spectral.IsExtensionAlong (enlargedDissipativePart i l A) (addBounded l (-(A ∘L i))) i := by
  intro x
  obtain ⟨hx, he⟩ := isExtensionAlong_enlargedOperator hi l ⟨x, x.2⟩
  refine ⟨hx, ?_⟩
  change enlargedOperator i l ⟨i x, hx⟩ + (-(i ∘L A)) (i x) = i (l ⟨x, x.2⟩ + (-(A ∘L i)) x)
  rw [he]
  simp

end Generic

variable {d : ℕ}

/-! ### (4.3) on the Gaussian velocity space -/

/-- **AMSY's `-Λ_{δ,ε}`** (4.3): `L(µ) - K_{δ,ε}` on `D(L(µ))`, the singular part (tails `Φ₂ b₁`
and grazing collisions `Φ b₂`). -/
def gaussianDissipativePart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    GaussianVelocitySpace d →ₗ.[ℂ] GaussianVelocitySpace d :=
  addBounded (linearizedOperator K) (-(gaussianBoundedPart K χ ε))

/-- **AMSY (4.3)**: `L(µ) = K_{δ,ε} - Λ_{δ,ε}`. -/
theorem linearizedOperator_eq_addBounded (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    linearizedOperator K =
      addBounded (gaussianDissipativePart K χ ε) (gaussianBoundedPart K χ ε) :=
  (addBounded_addBounded_neg _ _).symm

/-! ### (4.21) on `L²(⟨v⟩^k)` -/

/-- AMSY's `L = Q(µ, ·) + Q(·, µ)` on `L²(⟨v⟩^k)`: the enlargement of `L(µ)` along
`i h = µ^{1/2} h`. -/
def weightedLinearizedOperator (K : CollisionKernel d) (k : ℝ) :
    WeightedVelocitySpace d k →ₗ.[ℂ] WeightedVelocitySpace d k :=
  enlargedOperator (gaussianEmbedding d k) (linearizedOperator K)

/-- AMSY's `-B_{δ,ε}` without transport, on `L²(⟨v⟩^k)`: `L - i A_{δ,ε}` on `D(L)`. -/
def weightedLinearizedDissipativePart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ)
    (k : ℝ≥0) : WeightedVelocitySpace d k →ₗ.[ℂ] WeightedVelocitySpace d k :=
  enlargedDissipativePart (gaussianEmbedding d k) (linearizedOperator K)
    (weightedBoundedPart K χ ε k)

/-- **AMSY (4.21)** without transport: `L = A_{δ,ε} - B_{δ,ε}` on `L²(⟨v⟩^k)`. -/
theorem weightedLinearizedOperator_eq_addBounded (K : CollisionKernel d) (χ : SpeedCutoff)
    (ε : ℝ) (k : ℝ≥0) :
    weightedLinearizedOperator K k = addBounded (weightedLinearizedDissipativePart K χ ε k)
      (gaussianEmbedding d k ∘L weightedBoundedPart K χ ε k) :=
  enlargedOperator_eq_addBounded _ _ _

/-- The weighted linearized collision operator extends its action along the specified inclusion.
-/
theorem isExtensionAlong_weightedLinearizedOperator (K : CollisionKernel d) (k : ℝ) :
    Spectral.IsExtensionAlong (weightedLinearizedOperator K k) (linearizedOperator K)
      (gaussianEmbedding d k) :=
  isExtensionAlong_enlargedOperator (gaussianEmbedding_injective k) _

/-- `-B_{δ,ε}` extends `-Λ_{δ,ε}` along `i`. -/
theorem isExtensionAlong_weightedLinearizedDissipativePart (K : CollisionKernel d)
    (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    Spectral.IsExtensionAlong (weightedLinearizedDissipativePart K χ ε k)
      (gaussianDissipativePart K χ ε) (gaussianEmbedding d k) := by
  have h := isExtensionAlong_enlargedDissipativePart (gaussianEmbedding_injective (d := d) k)
    (linearizedOperator K) (weightedBoundedPart K χ ε k)
  rwa [weightedBoundedPart_comp_gaussianEmbedding] at h

/-! ### (4.21) on `L²(⟨v⟩^k, 𝕋ᵈ × ℝᵈ)` -/

/-- **AMSY's `𝓛 = L - v·∇ₓ` on `L²(⟨v⟩^k, 𝕋ᵈ × ℝᵈ)`**, from a realization `l` of
`L(µ) - v·∇ₓ` on the Gaussian phase space: the closure of `i l i⁻¹`. -/
def weightedGenerator (l : GaussianPhaseSpace d →ₗ.[ℂ] GaussianPhaseSpace d) (k : ℝ) :
    WeightedPhaseSpace d k →ₗ.[ℂ] WeightedPhaseSpace d k :=
  enlargedOperator (gaussianPhaseEmbedding d k) l

/-- **AMSY's `-B_{δ,ε}`** of (4.21): `𝓛 - i A_{δ,ε}` on `D(𝓛)`. -/
def weightedDissipativePart (l : GaussianPhaseSpace d →ₗ.[ℂ] GaussianPhaseSpace d)
    (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    WeightedPhaseSpace d k →ₗ.[ℂ] WeightedPhaseSpace d k :=
  enlargedDissipativePart (gaussianPhaseEmbedding d k) l (weightedPhaseBoundedPart K χ ε k)

/-- **AMSY (4.21)**: `𝓛 = A_{δ,ε} - B_{δ,ε}`, in G4's form `B + i ∘ A`. -/
theorem weightedGenerator_eq_addBounded (l : GaussianPhaseSpace d →ₗ.[ℂ] GaussianPhaseSpace d)
    (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    weightedGenerator l k = addBounded (weightedDissipativePart l K χ ε k)
      (gaussianPhaseEmbedding d k ∘L weightedPhaseBoundedPart K χ ε k) :=
  enlargedOperator_eq_addBounded _ _ _

/-- **G4's compatibility hypothesis**: `-B_{δ,ε} + i A_{δ,ε}` extends `l` along `i`
(the hypothesis `h` of `spectrum_inter_halfPlane_addBounded`,
`exists_generators_of_dense_reference_resolvent` and, through the generators,
`norm_comp_sub_projection_le_of_enlargement`). -/
theorem isExtensionAlong_weightedGenerator
    (l : GaussianPhaseSpace d →ₗ.[ℂ] GaussianPhaseSpace d) (K : CollisionKernel d)
    (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    Spectral.IsExtensionAlong (addBounded (weightedDissipativePart l K χ ε k)
      (gaussianPhaseEmbedding d k ∘L weightedPhaseBoundedPart K χ ε k)) l
      (gaussianPhaseEmbedding d k) :=
  isExtensionAlong_addBounded_enlargedDissipativePart (gaussianPhaseEmbedding_injective k) _ _

/-- `-B_{δ,ε}` extends `l - K_{δ,ε}` along `i`: on `i(D(l))`, `-B_{δ,ε}(µ^{1/2} h) =
µ^{1/2}(l h - K_{δ,ε} h)`. The dissipativity of `-B_{δ,ε}` (AMSY Theorem 4.3) is to be proved
on this core. -/
theorem isExtensionAlong_weightedDissipativePart
    (l : GaussianPhaseSpace d →ₗ.[ℂ] GaussianPhaseSpace d) (K : CollisionKernel d)
    (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    Spectral.IsExtensionAlong (weightedDissipativePart l K χ ε k)
      (addBounded l (-gaussianPhaseBoundedPart K χ ε)) (gaussianPhaseEmbedding d k) := by
  have h := isExtensionAlong_enlargedDissipativePart (gaussianPhaseEmbedding_injective (d := d) k)
    l (weightedPhaseBoundedPart K χ ε k)
  rwa [weightedPhaseBoundedPart_comp_gaussianPhaseEmbedding] at h

end KineticTheory.Boltzmann.AMSY
