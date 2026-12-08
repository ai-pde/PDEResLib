import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-!
# Weak solutions of linear kinetic Cauchy problems

The **linear kinetic Cauchy problem** on `[0, T)` is

  `∂ₜ f + v · ∇ₓ f = L(t) f + S`,   `f(0) = f₀`,

for `f(t, x, v)` on `(0, T) × ℝᵈₓ × ℝᵈᵥ`, with a linear operator `L(t)` acting on phase-space
functions (a collision operator, a linearized collision operator, a Fokker–Planck operator, …).
The operator enters only through its **formal adjoint on test functions** `L*(t)`, defined by
`∫ (L(t) f) ψ dν = ∫ f (L*(t) ψ) dν`; the source `S` is a function of `(t, x, v)`.

Testing against `ψ(t, x, v)`, smooth and compactly supported with time support in `(−∞, T)`
(`IsTimeTestFunction (Set.Iio T)`, `PhaseSpace.lean`), and integrating by parts in `t` and `x`
gives the weak formulation

  `∫₀ᵀ ∫ f (−∂ₜψ − v·∇ₓψ − L*(t)ψ) dν dt = ∫ f₀ ψ(0) dν + ∫₀ᵀ ∫ S ψ dν dt`.

The test functions do not vanish at `t = 0`: the initial datum enters through `ψ(0, ·)`.

**Phase-space measure.** The pairing is taken with respect to a measure `ν` on phase space
(`volume`, or a weighted measure `volume.withDensity w`). The time-derivative and
free-transport parts are integrated by parts against `ν`; this is exact for `ν = volume` and for
velocity weights `w(v)`, which commute with `v · ∇ₓ`. For an `x`-dependent weight the commutator
`−(v · ∇ₓ log w) ψ` of the transport adjoint in `L²(ν)` must be included in `L*`.

## Main definitions

* `KineticTheory.LinearCauchy.transportAdjoint ψ`: `−(∂ₜψ + v · ∇ₓψ)`;
* `KineticTheory.LinearCauchy.formalAdjoint Ladj ψ`: `−(∂ₜψ + v · ∇ₓψ) − L*(t) ψ(t, ·)`;
* `KineticTheory.LinearCauchy.IsWeakSolution ν Ladj S f₀ f T`: the weak formulation above.

## Main results

* `transportAdjoint_eq_fderiv`: `transportAdjoint ψ (t, x, v) = −Dψ(t, x, v)(1, v, 0)`;
* `transportAdjoint_add`, `transportAdjoint_smul`: linearity on differentiable functions;
  `formalAdjoint_add`, `formalAdjoint_smul`: linearity on test functions;
* `IsTimeTestFunction.isTestFunction_prodMk_left`, `LinearCauchy.memLp_transportAdjoint`:
  the time slices of a test function are test functions, and its transport adjoint is in every
  `Lᵖ` of a measure finite on compact sets.

## References

* R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *Uncertainty principle and kinetic
  equations*, J. Funct. Anal. 255 (2008), Def. 4.1 and Prop. 8.1;
  *Global existence and full regularity of the Boltzmann equation without angular cutoff*,
  Comm. Math. Phys. 304 (2011), Thm. 4.2.
-/

open MeasureTheory Set

open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.LinearCauchy

variable {d : ℕ}

/-- The free-transport part of the formal adjoint, `−(∂ₜψ + v · ∇ₓψ)(t, x, v)`. -/
def transportAdjoint (ψ : ℝ × (Vel d × Vel d) → ℝ) (q : ℝ × (Vel d × Vel d)) : ℝ :=
  -(deriv (fun s => ψ (s, q.2)) q.1 + transportDeriv (fun p => ψ (q.1, p)) q.2)

/-- The formal adjoint of `f ↦ ∂ₜ f + v · ∇ₓ f − L(t) f` on test functions:
`−(∂ₜψ + v · ∇ₓψ)(t, x, v) − (L*(t) ψ(t, ·))(x, v)`, where `Ladj t` is the formal adjoint of the
spatial operator `L(t)`. -/
def formalAdjoint (Ladj : ℝ → (Vel d × Vel d → ℝ) → Vel d × Vel d → ℝ)
    (ψ : ℝ × (Vel d × Vel d) → ℝ) (q : ℝ × (Vel d × Vel d)) : ℝ :=
  transportAdjoint ψ q - Ladj q.1 (fun p => ψ (q.1, p)) q.2

/-- **Weak solution of the linear kinetic Cauchy problem**
`∂ₜ f + v · ∇ₓ f = L(t) f + S`, `f(0) = f₀`, on `[0, T)`: for every test function `ψ`
(smooth, compactly supported, time support in `(−∞, T)`), `f · P†ψ` is integrable on
`(0, T) × phase space` and

  `∫₀ᵀ ∫ f (−∂ₜψ − v·∇ₓψ − L*(t)ψ) dν dt = ∫ f₀ ψ(0) dν + ∫₀ᵀ ∫ S ψ dν dt`,

with `P†ψ = formalAdjoint Ladj ψ`. The operator is given by its formal adjoint `Ladj t` with
respect to `ν` (AMUXY 2008 JFA Def. 4.1). The integrals have the shape of
`Vlasov.IsWeakVlasov`; the integrability clause makes the left-hand side a genuine integral
(without it, every function whose pairings fail to be integrable would solve the problem with
zero data). -/
def IsWeakSolution (ν : Measure (Vel d × Vel d))
    (Ladj : ℝ → (Vel d × Vel d → ℝ) → Vel d × Vel d → ℝ) (S : ℝ → Vel d × Vel d → ℝ)
    (f₀ : Vel d × Vel d → ℝ) (f : ℝ → Vel d × Vel d → ℝ) (T : ℝ) : Prop :=
  ∀ ψ : ℝ × (Vel d × Vel d) → ℝ, IsTimeTestFunction (Set.Iio T) ψ →
    Integrable (fun q => f q.1 q.2 * formalAdjoint Ladj ψ q)
        ((volume.restrict (Ioo 0 T)).prod ν) ∧
      ∫ t in Ioo 0 T, ∫ p, f t p * formalAdjoint Ladj ψ (t, p) ∂ν =
        (∫ p, f₀ p * ψ (0, p) ∂ν) + ∫ t in Ioo 0 T, ∫ p, S t p * ψ (t, p) ∂ν

/-! ### The transport adjoint -/

/-- `transportAdjoint ψ (t, x, v) = −Dψ(t, x, v)(1, v, 0)`. -/
theorem transportAdjoint_eq_fderiv {ψ : ℝ × (Vel d × Vel d) → ℝ} {q : ℝ × (Vel d × Vel d)}
    (hψ : DifferentiableAt ℝ ψ q) :
    transportAdjoint ψ q = -fderiv ℝ ψ q (1, (q.2.2, 0)) := by
  obtain ⟨t, x, v⟩ := q
  have h1 : HasDerivAt (fun s => ψ (s, (x, v))) (fderiv ℝ ψ (t, (x, v)) (1, 0)) t :=
    hψ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
  have h2 : HasFDerivAt (fun y => ψ (t, (y, v))) ((fderiv ℝ ψ (t, (x, v))).comp
      ((0 : Vel d →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Vel d)).prod 0))) x :=
    hψ.hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)))
  simp only [transportAdjoint, transportDeriv, h1.deriv, h2.fderiv]
  rw [ContinuousLinearMap.comp_apply, ← map_add]
  simp

/-- If `ψ₁` is differentiable at `q` and `ψ₂` is differentiable at `q`, then `transportAdjoint (ψ₁
+ ψ₂) q` equals `transportAdjoint ψ₁ q + transportAdjoint ψ₂ q`. -/
theorem transportAdjoint_add {ψ₁ ψ₂ : ℝ × (Vel d × Vel d) → ℝ} {q : ℝ × (Vel d × Vel d)}
    (h₁ : DifferentiableAt ℝ ψ₁ q) (h₂ : DifferentiableAt ℝ ψ₂ q) :
    transportAdjoint (ψ₁ + ψ₂) q = transportAdjoint ψ₁ q + transportAdjoint ψ₂ q := by
  have e : fderiv ℝ (ψ₁ + ψ₂) q = fderiv ℝ ψ₁ q + fderiv ℝ ψ₂ q :=
    (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  rw [transportAdjoint_eq_fderiv (h₁.add h₂), transportAdjoint_eq_fderiv h₁,
    transportAdjoint_eq_fderiv h₂, e, add_apply]
  ring

/-- If `ψ` is differentiable at `q`, then `transportAdjoint (c • ψ) q` equals `c *
transportAdjoint ψ q`. -/
theorem transportAdjoint_smul {ψ : ℝ × (Vel d × Vel d) → ℝ} {q : ℝ × (Vel d × Vel d)}
    (hψ : DifferentiableAt ℝ ψ q) (c : ℝ) :
    transportAdjoint (c • ψ) q = c * transportAdjoint ψ q := by
  have e : fderiv ℝ (c • ψ) q = c • fderiv ℝ ψ q := (hψ.hasFDerivAt.const_smul c).fderiv
  rw [transportAdjoint_eq_fderiv (hψ.const_smul c), transportAdjoint_eq_fderiv hψ, e]
  simp

/-! ### Test functions -/

variable {I : Set ℝ} {ψ : ℝ × (Vel d × Vel d) → ℝ}

/-- The time slices `ψ(t, ·)` of a test function on time × phase space are test functions. -/
theorem _root_.KineticTheory.IsTimeTestFunction.isTestFunction_prodMk_left
    (hψ : IsTimeTestFunction I ψ) (t : ℝ) : IsTestFunction fun p => ψ (t, p) :=
  ⟨hψ.1.comp (contDiff_const.prodMk contDiff_id),
    PDEResLib.TimeDependent.hasCompactSupport_prodMk_left hψ.2.1 t⟩

/-- If `IsTimeTestFunction I ψ`, then `transportAdjoint ψ` is continuous. -/
theorem continuous_transportAdjoint (hψ : IsTimeTestFunction I ψ) :
    Continuous (transportAdjoint ψ) := by
  have hd : ∀ q, DifferentiableAt ℝ ψ q := fun q =>
    (hψ.1.differentiable (by simp)).differentiableAt
  simp_rw [funext fun q => transportAdjoint_eq_fderiv (hd q)]
  exact ((hψ.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const.prodMk (continuous_snd.snd.prodMk continuous_const))).neg

/-- If `IsTimeTestFunction I ψ`, then `transportAdjoint ψ` has compact support. -/
theorem hasCompactSupport_transportAdjoint (hψ : IsTimeTestFunction I ψ) :
    HasCompactSupport (transportAdjoint ψ) := by
  refine (hψ.2.1.fderiv (𝕜 := ℝ)).mono fun q hq h => hq ?_
  rw [transportAdjoint_eq_fderiv ((hψ.1.differentiable (by simp)).differentiableAt), h]
  simp

/-- The transport adjoint of a test function is in every `Lᵖ(μ)`, `μ` finite on compact sets. -/
theorem memLp_transportAdjoint (hψ : IsTimeTestFunction I ψ) (p : ℝ≥0∞)
    (μ : Measure (ℝ × (Vel d × Vel d))) [IsFiniteMeasureOnCompacts μ] :
    MemLp (transportAdjoint ψ) p μ :=
  (continuous_transportAdjoint hψ).memLp_of_hasCompactSupport
    (hasCompactSupport_transportAdjoint hψ)

/-! ### Linearity of the formal adjoint -/

variable {Ladj : ℝ → (Vel d × Vel d → ℝ) → Vel d × Vel d → ℝ}

/-- The formal adjoint is additive on test functions at every time where `Ladj` is. -/
theorem formalAdjoint_add {ψ₁ ψ₂ : ℝ × (Vel d × Vel d) → ℝ} (h₁ : IsTimeTestFunction I ψ₁)
    (h₂ : IsTimeTestFunction I ψ₂) {q : ℝ × (Vel d × Vel d)}
    (hL : ∀ φ₁ φ₂, IsTestFunction φ₁ → IsTestFunction φ₂ →
      Ladj q.1 (φ₁ + φ₂) = Ladj q.1 φ₁ + Ladj q.1 φ₂) :
    formalAdjoint Ladj (ψ₁ + ψ₂) q = formalAdjoint Ladj ψ₁ q + formalAdjoint Ladj ψ₂ q := by
  have e : Ladj q.1 (fun p => (ψ₁ + ψ₂) (q.1, p)) =
      Ladj q.1 (fun p => ψ₁ (q.1, p)) + Ladj q.1 (fun p => ψ₂ (q.1, p)) :=
    hL _ _ (h₁.isTestFunction_prodMk_left _) (h₂.isTestFunction_prodMk_left _)
  unfold formalAdjoint
  rw [e, transportAdjoint_add (h₁.1.differentiable (by simp) q) (h₂.1.differentiable (by simp) q),
    Pi.add_apply]
  ring

/-- The formal adjoint is homogeneous on test functions at every time where `Ladj` is. -/
theorem formalAdjoint_smul (hψ : IsTimeTestFunction I ψ) (c : ℝ) {q : ℝ × (Vel d × Vel d)}
    (hL : ∀ (c : ℝ) φ, IsTestFunction φ → Ladj q.1 (c • φ) = c • Ladj q.1 φ) :
    formalAdjoint Ladj (c • ψ) q = c * formalAdjoint Ladj ψ q := by
  have e : Ladj q.1 (fun p => (c • ψ) (q.1, p)) = c • Ladj q.1 (fun p => ψ (q.1, p)) :=
    hL c _ (hψ.isTestFunction_prodMk_left _)
  unfold formalAdjoint
  rw [e, transportAdjoint_smul (hψ.1.differentiable (by simp) q), Pi.smul_apply, smul_eq_mul]
  ring

end KineticTheory.LinearCauchy
