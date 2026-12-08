import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.VelocitySliceDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLeibnizSum
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.WeakMomentProduct

/-!
# Spatial derivatives of a tested collision on the velocity graph

For a fixed velocity test `ψ`, the collision moment `x ↦ (Γ(f(x, ·), g(x, ·)), ψ)` has spatial
derivatives given by the Leibniz rule in `x` (p. 975), since `Γ` acts only in velocity. This file
defines the Leibniz sum `differentiatedCollisionMoment` on the spatial dissipation graph and proves
that it satisfies the weak Leibniz rule, using the weak derivatives of the velocity graph sections.

## Main results

* `IsPowerLawNonCutoff.fixedTestCollisionBilin`: the collision form at a fixed test.
* `IsPowerLawNonCutoff.differentiatedCollisionMoment`: the Leibniz sum.
* `IsPowerLawNonCutoff.hasWeakLineDeriv_differentiatedCollisionMoment`: the weak Leibniz rule.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "D" => VelocityDissipationSpace
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- Testing the continuous collision form at a fixed velocity test
gives a continuous bilinear form on the two velocity graphs. -/
def NonCutoff.IsPowerLawNonCutoff.fixedTestCollisionBilin
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) : D K →L[ℝ] D K →L[ℝ] ℝ :=
  let B := (hK.globalCollisionForm hγ).curryMid (Fin.last 2) (hK.schwartzToVelocityDissipation ψ)
  ((continuousMultilinearCurryFin1 ℝ (D K) ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    B.curryLeft

/-- The fixed-test form evaluates the global collision form with the Schwartz test in the third
slot. -/
theorem NonCutoff.IsPowerLawNonCutoff.fixedTestCollisionBilin_apply
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) (u v : D K) :
    hK.fixedTestCollisionBilin hγ ψ u v =
      hK.globalCollisionForm hγ ![u, v, hK.schwartzToVelocityDissipation ψ] := by
  rw [fixedTestCollisionBilin, ContinuousLinearMap.comp_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryMid_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The velocity sections of the spatial part of a phase index. -/
private abbrev AMUXY.JFA.spatialSection {K : CollisionKernel 3} {N : ℕ} (u : W K N) (a : A) :=
  spatialVelocitySection u (fun j => a (Sum.inl j))

/-- The Leibniz sum for the collision moment of a spatial derivative. -/
def NonCutoff.IsPowerLawNonCutoff.differentiatedCollisionMoment
    {K : CollisionKernel 3} {s γ : ℝ} {N : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) (u v : W K N) (a : A) (x : V) : ℝ :=
  ∑ b ∈ Finset.Iic a, (phaseLeibnizCoefficient a b : ℝ) *
    hK.fixedTestCollisionBilin hγ ψ (spatialSection u b x) (spatialSection v (a - b) x)

/-- The weak spatial derivative of the velocity sections of a component is the section of the next
component. -/
private theorem AMUXY.JFA.weakFDeriv_spatialSection_ae {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) {a : A} (ha : (∑ j : Fin 3, a (Sum.inl j)) < N) (j : Fin 3) :
    (fun x => weakFDeriv volume ⊤ (spatialSection u a) x (EuclideanSpace.single j 1)) =ᵐ[volume]
      spatialSection u (a + Pi.single (.inl j) 1) := by
  let b : Fin 3 → ℕ := fun k => a (.inl k)
  let d := EuclideanSpace.single j (1 : ℝ)
  have h := (memWkp_spatialVelocitySection_one u ha).hasWeakFDeriv_weakFDeriv le_rfl
  have hEq := (h.2 d).ae_eq (hasWeakLineDeriv_spatialVelocitySection u ha j)
  rw [restrict_top_eq] at hEq
  have hadd : (fun k : Fin 3 => (a + Pi.single (.inl j) 1 : A) (.inl k)) =
      b + Pi.single j 1 := by
    funext k
    by_cases hkj : k = j <;> simp [b, hkj]
  change _ =ᵐ[volume] spatialVelocitySection u _
  rw [hadd]
  exact hEq

/-- Product rule for weak derivatives under a bounded bilinear form of two `W^{1,2}` fields. -/
private theorem AMUXY.JFA.hasWeakLineDeriv_bilin_sections {K : CollisionKernel 3}
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) {f g f' g' : V → D K} (d : V)
    (hf : MemWkp volume ⊤ 2 1 f) (hg : MemWkp volume ⊤ 2 1 g)
    (hf' : (fun x => weakFDeriv volume ⊤ f x d) =ᵐ[volume] f')
    (hg' : (fun x => weakFDeriv volume ⊤ g x d) =ᵐ[volume] g') :
    HasWeakLineDeriv volume ⊤ (fun x => B (f x) (g x)) d
      (fun x => B (f' x) (g x) + B (f x) (g' x)) := by
  apply (hasWeakLineDeriv_bilin_of_memWkp B hf hg d).congr_ae Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_of_ae hf', ae_restrict_of_ae hg'] with x hx hy
  exact congrArg₂ (· + ·) (congrArg (fun y => B y (g x)) hx) (congrArg (B (f x)) hy)

/-- The weak spatial derivative of the collision moment of two components is the sum of the moments
with one more derivative on either component. -/
private theorem AMUXY.JFA.hasWeakLineDeriv_sectionCollision {K : CollisionKernel 3} {N : ℕ}
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) (u v : W K N) {a b : A}
    (ha : (∑ j : Fin 3, a (Sum.inl j)) < N) (hb : (∑ j : Fin 3, b (Sum.inl j)) < N)
    (j : Fin 3) :
    HasWeakLineDeriv volume ⊤ (fun x => B (spatialSection u a x) (spatialSection v b x))
      (EuclideanSpace.single j 1)
      (fun x => B (spatialSection u (a + Pi.single (.inl j) 1) x) (spatialSection v b x) +
        B (spatialSection u a x) (spatialSection v (b + Pi.single (.inl j) 1) x)) := by
  exact hasWeakLineDeriv_bilin_sections B (EuclideanSpace.single j 1)
    (memWkp_spatialVelocitySection_one u ha) (memWkp_spatialVelocitySection_one v hb)
    (weakFDeriv_spatialSection_ae u ha j) (weakFDeriv_spatialSection_ae v hb j)

/-- Weak graph derivatives satisfy the spatial Leibniz rule for collision
moments. The test is fixed in velocity, so only the two inputs are differentiated. -/
theorem NonCutoff.IsPowerLawNonCutoff.hasWeakLineDeriv_differentiatedCollisionMoment
    {K : CollisionKernel 3} {s γ : ℝ} {N : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) (u v : W K N) {a : A}
    (ha : (∑ j : Fin 3, a (Sum.inl j)) < N) (j : Fin 3) :
    HasWeakLineDeriv volume ⊤ (hK.differentiatedCollisionMoment hγ ψ u v a)
      (EuclideanSpace.single j 1)
      (hK.differentiatedCollisionMoment hγ ψ u v (a + Pi.single (.inl j) 1)) := by
  let B := hK.fixedTestCollisionBilin hγ ψ
  let e : A := Pi.single (.inl j) 1
  have hsum := hasWeakLineDeriv_finset_sum (Finset.Iic a)
    (f := fun b x => (phaseLeibnizCoefficient a b : ℝ) *
      B (spatialSection u b x) (spatialSection v (a - b) x))
    (g := fun b x => (phaseLeibnizCoefficient a b : ℝ) *
      (B (spatialSection u (b + e) x) (spatialSection v (a - b) x) +
        B (spatialSection u b x) (spatialSection v (a - b + e) x)))
    (v := EuclideanSpace.single j 1) fun b hb => by
      have hba := Finset.mem_Iic.mp hb
      have hbN : (∑ k : Fin 3, b (Sum.inl k)) < N :=
        lt_of_le_of_lt (Finset.sum_le_sum fun k _ => hba _) ha
      have hcN : (∑ k : Fin 3, (a - b) (Sum.inl k)) < N :=
        lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _) ha
      exact (hasWeakLineDeriv_sectionCollision B u v hbN hcN j).const_smul
        (phaseLeibnizCoefficient a b : ℝ)
  apply hsum.congr_ae Filter.EventuallyEq.rfl
  refine Filter.EventuallyEq.of_eq (funext fun x => ?_)
  change (∑ b ∈ Finset.Iic a, (phaseLeibnizCoefficient a b : ℝ) *
    (B (spatialSection u (b + e) x) (spatialSection v (a - b) x) +
      B (spatialSection u b x) (spatialSection v (a - b + e) x))) = _
  simp only [mul_add, Finset.sum_add_distrib]
  exact sum_phaseLeibnizCoefficient_add_single
    (fun b c => B (spatialSection u b x) (spatialSection v c x)) a (.inl j)

end KineticTheory.Boltzmann
