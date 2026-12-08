import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MomentDifferentiation
import PDEResearchLib.Toolkit.PDE.WeakSolutions.ClosedOperators

/-!
# Differentiating the moment time primitives through order N − 1

Lemma 6.3 needs the equations (6.3) for `∂^α` with `|α| ≤ N − 1`. If the time source of a moment
equation has the weak spatial derivatives of the corresponding order, the primitive identity passes
to every spatial derivative, because the weak derivative is a closed operator. This file uses the
Toolkit closed-operator theorem for that step.

## Main results

* `ae_eq_moment_primitive_all_spatialOrders`: the abstract lifting.
* `IsPowerLawNonCutoff.ae_eq_differentiatedMoment_primitive`: the differentiated primitives for the
  local solution.
-/

open Filter MeasureTheory PDEResLib Set TopologicalSpace MultiIndex
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "S" => 𝓢(V, ℝ)
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "ord" => MultiIndex.order
local notation "e" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

/-- The primitive identity for a moment lifts to every available
spatial derivative if the time source has the same weak derivatives. -/
theorem AMUXY.JFA.ae_eq_moment_primitive_all_spatialOrders
    {K : CollisionKernel 3} {N : ℕ} (hN : 0 < N) {T : ℝ} (ψ : S)
    (u₀ : H N) (u : ℝ → W K N)
    (r : ∀ a : A, ord a < N → ℝ → Z)
    (hr : ∀ a ha, IntegrableOn (r a ha) (Ioo 0 T))
    (hD : ∀ (a : A) (ha : ord a < N) (j : Fin 3) (hb : ord (a + Pi.single j 1) < N),
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasWeakLineDeriv volume ⊤ (r a ha t : V → ℝ) (e j)
          (r (a + Pi.single j 1) hb t : V → ℝ))
    (h₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialMomentCLM ψ ⟨0, (derivativeOrders N 0).zero_mem⟩ (u t) =
        spatialEnergyMomentCLM ψ ⟨0, (derivativeOrders N 0).zero_mem⟩ u₀ +
          ∫ s in 0..t, r 0 (by simpa [order] using hN) s)
    (a : A) (ha : ord a < N) :
    let i : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialMomentCLM ψ i (u t) =
        spatialEnergyMomentCLM ψ i u₀ + ∫ s in 0..t, r a ha s := by
  let P (a : A) : Prop := ∀ ha : ord a < N,
    let i : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), spatialMomentCLM ψ i (u t) =
      spatialEnergyMomentCLM ψ i u₀ + ∫ s in 0..t, r a ha s
  have hz : P 0 := by
    intro ha
    simpa only [momentSpatialIndex_zero] using h₀
  have hs (b : A) (hb : ord b < N) (j : Fin 3) (hPrev : P b) :
      P (b + Pi.single j 1) := by
    intro hc
    have hQ (t : ℝ) := hasWeakLineDeriv_spatialEnergyMomentCLM (u t).toEnergy ψ hb.le j hc.le
    have hQ₀ := hasWeakLineDeriv_spatialEnergyMomentCLM u₀ ψ hb.le j hc.le
    exact ae_eq_add_intervalIntegral_of_hasWeakLineDeriv (hr b hb) (hr _ hc) (hPrev hb)
      (ae_of_all _ hQ) (hD b hb j hc) hQ₀
  have h (n : ℕ) (s : Fin n → Fin 3) (hn : n < N) : P (multiIndexOf s) := by
    induction n with
    | zero => rw [multiIndexOf_of_fin_zero]; exact hz
    | succ n ih =>
      let b := multiIndexOf (Fin.tail s)
      have hb : ord b < N := by rw [order, sum_multiIndexOf]; omega
      have he : multiIndexOf s = b + Pi.single (s 0) 1 :=
        (congrArg multiIndexOf (Fin.cons_self_tail s).symm).trans (multiIndexOf_cons _ _)
      rw [he]
      exact hs b hb (s 0) (ih _ (Nat.lt_of_succ_lt hn))
  have hm := h (ord a) (multiIndexTuple a) ha
  exact ((congrArg P (multiIndexOf_multiIndexTuple a)).mp hm) ha

/-- For the nonlinear moment equation every allowed spatial source gives
an actual differentiated primitive of the local solution moment. -/
theorem NonCutoff.IsPowerLawNonCutoff.ae_eq_differentiatedMoment_primitive
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (i : MacroMomentIdx)
    (u₀ : H N) (u : ℝ → W K N) (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (h₀ : let ψ := macroMomentDual i
      let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
      let hz : ord 0 < N := by simp [order]; omega
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), spatialMomentCLM ψ j (u t) =
        spatialEnergyMomentCLM ψ j u₀ +
          ∫ s in 0..t, hK.spatialMomentSource hsoft hγ hN hz i (u s))
    (a : A) (ha : ord a < N) :
    let ψ := macroMomentDual i
    let j : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), spatialMomentCLM ψ j (u t) =
      spatialEnergyMomentCLM ψ j u₀ +
        ∫ s in 0..t, hK.spatialMomentSource hsoft hγ hN ha i (u s) := by
  apply ae_eq_moment_primitive_all_spatialOrders (by omega) (macroMomentDual i) u₀ u
    (fun a ha t => hK.spatialMomentSource hsoft hγ hN ha i (u t)) ?_ ?_ h₀ a ha
  · intro a ha
    exact (hK.memLp_spatialMomentSource hsoft hγ hN ha i hu hM).integrable one_le_two
  · intro b hb j hc
    exact ae_of_all _ fun t => hK.hasWeakLineDeriv_spatialMomentSource hsoft hγ hN hb j hc i (u t)

end KineticTheory.Boltzmann
