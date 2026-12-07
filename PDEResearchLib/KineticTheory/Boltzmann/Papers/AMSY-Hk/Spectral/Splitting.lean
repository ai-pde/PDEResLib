import PDEResearchLib.KineticTheory.Boltzmann.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.CollisionDifference

/-!
# The kernel splitting (4.1)–(4.3) of AMSY

AMSY §4.1 splits the collision kernel `B = Φ(|u|) b(cos θ)` by an angular and a speed cutoff,

* (4.1) `b = b₁ + b₂`, `b₁` away from grazing collisions and `b₂` near them;
* (4.2) `Φ = Φ₁ + Φ₂`, `Φ₁ = Φ χ` with a cutoff `χ` of the relative speed `|u|`,

and (4.3) writes `L(µ) = K_{δ,ε} - Λ_{δ,ε}`, where `K_{δ,ε}` is built from `Φ₁ b₁` alone and
`Λ_{δ,ε}` carries the tails (`Φ₂ b₁`) and the grazing singularity (`Φ b₂`). This file defines the
three kernels and shows that the collision measure and the Dirichlet form of `L(µ)` split
accordingly. The operators are in `BoundedPart`, `WeightedEmbedding`, `EnlargedOperator` and
`CutoffIdentity`.

## Conventions compared with AMSY

* The angular cutoff is the library's `CollisionKernel.angularTruncation`, `b₁ = b 1_{θ > ε}`,
  and `b₂ = b 1_{θ ≤ ε}`. AMSY (4.1) cuts at `|sin θ| ≥ ε`, which also moves a neighbourhood
  of `θ = π` into `b₂`. Without forward support that neighbourhood is not singular (`b` is
  integrable there by the tail bound), so here it stays in the bounded part and `b₂` is purely
  grazing. Under forward support the two cuts agree up to the reparametrization
  `ε ↦ arcsin ε`. The parameter `ε` is chosen in the proofs, never in a statement.
* The speed cutoff `χ` is any measurable function with `0 ≤ χ ≤ 1` (`SpeedCutoff`). AMSY (4.2)
  takes a smooth version of `1_{δ ≤ |u| ≤ δ⁻¹}`; the properties of it that a proof uses (for
  Prop 4.8: `χ = 0` beyond a radius) are hypotheses of that proof.

## Main definitions

* `SpeedCutoff`: a measurable cutoff `0 ≤ χ ≤ 1` of the relative speed;
* `cutoffKernel K χ ε`: `Φ₁ b₁ = Φ χ b 1_{θ > ε}`;
* `tailKernel K χ ε`: `Φ₂ b₁ = Φ (1 - χ) b 1_{θ > ε}`;
* `grazingKernel K ε`: `Φ b₂ = Φ b 1_{θ ≤ ε}`.

## Main results

* `B_eq_cutoffKernel_add`: `B = B_{Φ₁b₁} + B_{Φ₂b₁} + B_{Φb₂}`;
* `collisionMeasure_eq_cutoffKernel_add`: the same for the collision measures;
* `complexDirichletForm_eq_cutoffKernel_add`: the Dirichlet form `-⟨L(µ) g, g⟩` splits.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- A **speed cutoff**: a measurable function `χ` of the relative speed with `0 ≤ χ ≤ 1`. AMSY
(4.2) uses a smooth version of `1_{δ ≤ |u| ≤ δ⁻¹}`. -/
structure SpeedCutoff where
  /-- The cutoff as a function of the relative speed `|u|`. -/
  toFun : ℝ → ℝ
  /-- `toFun` is measurable. -/
  measurable_toFun : Measurable toFun
  /-- For every `r`, `toFun r` is nonnegative. -/
  nonneg : ∀ r, 0 ≤ toFun r
  /-- For every `r`, `toFun r` is bounded above by `1`. -/
  le_one : ∀ r, toFun r ≤ 1

/-- Elements of `SpeedCutoff` can be evaluated as functions of type `ℝ → ℝ`. -/
instance : CoeFun SpeedCutoff fun _ => ℝ → ℝ := ⟨SpeedCutoff.toFun⟩

/-- `1 - χ r` is nonnegative. -/
theorem SpeedCutoff.one_sub_nonneg (χ : SpeedCutoff) (r : ℝ) : 0 ≤ 1 - χ r :=
  sub_nonneg.2 (χ.le_one r)

/-- The **bounded kernel** `Φ₁ b₁ = Φ(|u|) χ(|u|) b(cos θ) 1_{θ > ε}` of AMSY (4.1)–(4.2). -/
def cutoffKernel (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    CollisionKernel d where
  kin r := K.kin r * χ r
  ang := (K.angularTruncation ε).ang
  kin_nonneg r := mul_nonneg (K.kin_nonneg r) (χ.nonneg r)
  ang_nonneg := (K.angularTruncation ε).ang_nonneg

/-- The **tail kernel** `Φ₂ b₁ = Φ(|u|) (1 - χ(|u|)) b(cos θ) 1_{θ > ε}`. -/
def tailKernel (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    CollisionKernel d where
  kin r := K.kin r * (1 - χ r)
  ang := (K.angularTruncation ε).ang
  kin_nonneg r := mul_nonneg (K.kin_nonneg r) (χ.one_sub_nonneg r)
  ang_nonneg := (K.angularTruncation ε).ang_nonneg

/-- The **grazing kernel** `Φ b₂ = Φ(|u|) b(cos θ) 1_{θ ≤ ε}`. -/
def grazingKernel (K : CollisionKernel d) (ε : ℝ) : CollisionKernel d where
  kin := K.kin
  ang t := if ε < Real.arccos t then 0 else K.ang t
  kin_nonneg := K.kin_nonneg
  ang_nonneg t := by
    split_ifs
    exacts [le_rfl, K.ang_nonneg t]

section Kernels

variable (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ)

/-- `(K.angularTruncation ε).ang t + (grazingKernel K ε).ang t` equals `K.ang t`. -/
theorem angularTruncation_ang_add_grazingKernel_ang (t : ℝ) :
    (K.angularTruncation ε).ang t + (grazingKernel K ε).ang t = K.ang t := by
  simp only [CollisionKernel.angularTruncation, Boltzmann.angularTruncation, grazingKernel]
  split_ifs <;> simp

/-- **AMSY (4.1)–(4.3) for the kernel**: `Φ b = Φ₁ b₁ + Φ₂ b₁ + Φ b₂`. -/
theorem B_eq_cutoffKernel_add (z σ : Vel d) :
    K.B z σ =
      (cutoffKernel K χ ε).B z σ + (tailKernel K χ ε).B z σ + (grazingKernel K ε).B z σ := by
  simp only [CollisionKernel.B, cutoffKernel, tailKernel]
  rw [← angularTruncation_ang_add_grazingKernel_ang K ε]
  simp only [grazingKernel]
  ring

variable {K}

/-- If `K.ang` is measurable, then `(grazingKernel K ε).ang` is measurable. -/
theorem measurable_grazingKernel_ang (hb : Measurable K.ang) :
    Measurable (grazingKernel K ε).ang :=
  Measurable.ite (measurableSet_lt measurable_const Real.continuous_arccos.measurable)
    measurable_const hb

/-- If `K.kin` is measurable, then `(cutoffKernel K χ ε).kin` is measurable. -/
theorem measurable_cutoffKernel_kin (hk : Measurable K.kin) : Measurable (cutoffKernel K χ ε).kin :=
  hk.mul χ.measurable_toFun

/-- If `K.kin` is measurable, then `(tailKernel K χ ε).kin` is measurable. -/
theorem measurable_tailKernel_kin (hk : Measurable K.kin) : Measurable (tailKernel K χ ε).kin :=
  hk.mul (measurable_const.sub χ.measurable_toFun)

/-- The collision measure of `B` is the sum of those of `Φ₁ b₁`, `Φ₂ b₁` and `Φ b₂`. -/
theorem collisionMeasure_eq_cutoffKernel_add (hk : Measurable K.kin) (hb : Measurable K.ang) :
    K.collisionMeasure = (cutoffKernel K χ ε).collisionMeasure +
      (tailKernel K χ ε).collisionMeasure +
      (grazingKernel K ε).collisionMeasure := by
  have hm (J : CollisionKernel d) (hJk : Measurable J.kin) (hJb : Measurable J.ang) :
      Measurable fun x : (Vel d × Vel d) × Metric.sphere (0 : Vel d) 1 =>
        ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) :=
    (J.measurable_B_comp hJk hJb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  unfold CollisionKernel.collisionMeasure
  rw [← withDensity_add_left (hm _ (measurable_cutoffKernel_kin χ ε hk) hb₁),
    ← withDensity_add_left ((hm _ (measurable_cutoffKernel_kin χ ε hk) hb₁).add
      (hm _ (measurable_tailKernel_kin χ ε hk) hb₁))]
  congr 1
  funext x
  simp only [Pi.add_apply]
  have h0 (J : CollisionKernel d) := J.B_nonneg (x.1.1 - x.1.2) x.2
  rw [B_eq_cutoffKernel_add K χ ε, ENNReal.ofReal_add (add_nonneg (h0 _) (h0 _)) (h0 _),
    ENNReal.ofReal_add (h0 _) (h0 _)]

end Kernels

/-- **AMSY (4.3) for the quadratic form**: the Dirichlet form `-⟨L(µ) g, g⟩` of `B` is the sum
of the Dirichlet forms of `Φ₁ b₁` (the part of `K_{δ,ε}`), `Φ₂ b₁` and `Φ b₂` (the parts of
`Λ_{δ,ε}`). -/
theorem complexDirichletForm_eq_cutoffKernel_add {K : CollisionKernel d} (χ : SpeedCutoff)
    (ε : ℝ) (hk : Measurable K.kin) (hb : Measurable K.ang) (g : Vel d → ℂ) :
    complexDirichletForm K g = complexDirichletForm (cutoffKernel K χ ε) g +
      complexDirichletForm (tailKernel K χ ε) g + complexDirichletForm (grazingKernel K ε) g := by
  simp only [complexDirichletForm, collisionMeasure_eq_cutoffKernel_add χ ε hk hb,
    lintegral_add_measure, mul_add]

end KineticTheory.Boltzmann.AMSY
