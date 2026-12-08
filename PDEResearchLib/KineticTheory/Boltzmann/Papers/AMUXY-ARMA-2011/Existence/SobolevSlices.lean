import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Existence.PhaseSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Existence.VelocityDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».FunctionClasses
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegerOrder

/-! # Integer velocity Sobolev bounds from anisotropic phase energy -/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA TemperedDistribution TimeDependent

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "orders" => derivativeOrders 2 0

private theorem velocitySobolevBound_of_partials {k : ℕ} {f : V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {D : (j : ℕ) → (Fin j → Fin 3) → V → ℝ}
    (h₀ : ∀ t, D 0 t = f)
    (hD : ∀ j < k, ∀ i t, HasWeakLineDeriv volume ⊤ (D j t) (EuclideanSpace.single i 1)
      (D (j + 1) (Fin.cons i t)))
    (hLp : ∀ j ≤ k, ∀ t, MemLp (D j t) 2 volume)
    (hN : ∀ j ≤ k, ∀ t, eLpNorm (D j t) 2 volume ≤ ENNReal.ofReal M) :
    VelocitySobolevBound k f (√2 ^ k * √(∑ j : Fin (k + 1), (3 : ℝ) ^ (j : ℕ)) * M) := by
  let F (v : V) : ℂ := f v
  let E (j : ℕ) (t : Fin j → Fin 3) (v : V) : ℂ := D j t v
  have hE (j : ℕ) (hj : j < k) (i : Fin 3) (t : Fin j → Fin 3) :
      HasWeakLineDeriv volume ⊤ (E j t) (EuclideanSpace.single i 1) (E (j + 1) (Fin.cons i t)) :=
    (hD j hj i t).continuousLinearMap_comp Complex.ofRealCLM
  have hEL (j : ℕ) (hj : j ≤ k) (t : Fin j → Fin 3) : MemLp (E j t) 2 volume :=
    (hLp j hj t).ofReal
  have hF : MemWkp volume ⊤ 2 k F := memWkp_iff_exists_partials.mpr
    ⟨E, fun t => by simp [E, F, h₀], hE, by simpa only [Opens.coe_top, Measure.restrict_univ]
      using hEL⟩
  let U := WkpSpace.ofMemWkp hF
  have hU : (U : V → ℂ) =ᵐ[volume] F := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using WkpSpace.coeFn_ofMemWkp hF
  have hN' (j : ℕ) (hj : j ≤ k) (t : Fin j → Fin 3) :
      eLpNorm (E j t) 2 volume ≤ ENNReal.ofReal M :=
    (eLpNorm_congr_norm_ae (ae_of_all _ fun v => Complex.norm_real (D j t v))).trans_le
      (hN j hj t)
  have hDj (j : ℕ) (hj : j ≤ k) (t : Fin j → Fin 3) :
      (fun x => weakIteratedFDeriv volume ⊤ j F x
        (fun m => EuclideanSpace.single (t m) 1)) =ᵐ[volume.restrict (⊤ : Opens V)] E j t := by
    induction j with
    | zero => exact EventuallyEq.of_eq (by simp [weakIteratedFDeriv_zero, E, F, h₀])
    | succ j ih =>
      rw [← Fin.cons_self_tail t]
      have hw := hF.hasWeakLineDeriv_weakIteratedFDeriv_apply_single (show j < k by omega)
        (t 0) (Fin.tail t)
      exact (hw.congr_ae (ih (by omega) _) EventuallyEq.rfl).ae_eq (hE j (by omega) _ _)
  have hNorm : ‖U‖ ^ 2 ≤ (∑ j : Fin (k + 1), (3 : ℝ) ^ (j : ℕ)) * M ^ 2 := by
    rw [WkpSpace.norm_sq_eq_sum_lpNorm_apply_single, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hb (t : Fin j → Fin 3) :
        lpNorm (fun x => weakIteratedFDeriv volume ⊤ (j : ℕ) U x
          (fun m => EuclideanSpace.single (t m) 1)) 2 (volume.restrict (⊤ : Opens V)) ≤ M := by
      have he := weakIteratedFDeriv_congr_ae (j := (j : ℕ))
        (show (U : V → ℂ) =ᵐ[volume.restrict (⊤ : Opens V)] F by
          simpa only [Opens.coe_top, Measure.restrict_univ] using hU)
      have ht : (fun x => weakIteratedFDeriv volume ⊤ (j : ℕ) U x
          (fun m => EuclideanSpace.single (t m) 1)) =ᵐ[volume.restrict (⊤ : Opens V)] E j t := by
        filter_upwards [he, hDj j (Nat.le_of_lt_succ j.isLt) t] with x hx hy
        exact (congrArg (fun B : V [×(j : ℕ)]→L[ℝ] ℂ => B
          (fun m => EuclideanSpace.single (t m) 1)) hx).trans hy
      rw [lpNorm_congr_ae ht, Opens.coe_top, Measure.restrict_univ,
        ← toReal_eLpNorm (hEL j (by omega) t).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN' j (by omega) t)).trans_eq
        (ENNReal.toReal_ofReal hM)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
        pow_le_pow_left₀ lpNorm_nonneg (hb t) 2)
  have hUbound : ‖U‖ ≤ √(∑ j : Fin (k + 1), (3 : ℝ) ^ (j : ℕ)) * M := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hNorm
  let B := WkpSpace.equivBesselPotentialSpace ℂ k U
  have hf : MemLp f 2 volume := by simpa only [h₀] using hLp 0 (Nat.zero_le k) Fin.elim0
  let u := hf.toLp f
  have he : LpComplexification.ofRealLp u = U.memWkp.memLp_top.toLp U := by
    apply Lp.ext
    refine (((LpComplexification.coeFn_ofRealLp u).trans (hf.coeFn_toLp.mono fun _ h => ?_)).trans
      (U.memWkp.memLp_top.coeFn_toLp.trans hU).symm)
    exact congrArg Complex.ofReal h
  have hd : B.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
    rw [WkpSpace.toDistribution_equivBesselPotentialSpace, he]
  have hS : MemSobolev (k : ℝ) 2 ((LpComplexification.ofRealLp u :
      Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
    rw [← hd]
    exact B.memSobolev
  have hSB : BesselPotentialSpace.ofMemSobolev hS = B := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistribution_ofMemSobolev]
    exact hd.symm
  refine ⟨u, hf.coeFn_toLp, hS, ?_⟩
  rw [hSB, mul_assoc]
  exact (WkpSpace.norm_equivBesselPotentialSpace_le U).trans
    (mul_le_mul_of_nonneg_left hUbound (by positivity))

private def velocityTupleIndex {j : ℕ} (t : Fin j → Fin 3) : A :=
  Sum.elim (fun _ => 0) (multiIndexOf t)

private theorem velocityTupleIndex_succ {j : ℕ} (i : Fin 3) (t : Fin j → Fin 3) :
    velocityTupleIndex (Fin.cons i t) = velocityTupleIndex t + Pi.single (.inr i) 1 := by
  funext l
  rcases l with l | l
  · simp [velocityTupleIndex, Pi.add_apply]
  · simp [velocityTupleIndex, multiIndexOf_cons, Pi.add_apply, Pi.single_apply]

private theorem velocityTupleIndex_add_mem {j k : ℕ} (hj : j ≤ k)
    (t : Fin j → Fin 3) {a : A} (ha : a ∈ (derivativeOrders 2 0).indices) :
    velocityTupleIndex t + a ∈ (derivativeOrders (k + 2) k).indices := by
  have hv : velocityOrder (velocityTupleIndex t) = j := by
    simp [velocityOrder, velocityTupleIndex, sum_multiIndexOf]
  have ht : (∑ i, velocityTupleIndex t i) = j := by
    simp [velocityTupleIndex, Fintype.sum_sum_type, sum_multiIndexOf]
  refine ⟨?_, ?_⟩
  · rw [show (∑ i, (velocityTupleIndex t + a) i) = (∑ i, velocityTupleIndex t i) + ∑ i, a i by
      simp only [Pi.add_apply, Finset.sum_add_distrib], ht]
    exact Nat.add_le_add hj ha.1
  · change (∑ i : Fin 3, (velocityTupleIndex t (.inr i) + a (.inr i))) ≤ k
    rw [Finset.sum_add_distrib, show (∑ i : Fin 3, velocityTupleIndex t (.inr i)) = j from hv,
      show (∑ i : Fin 3, a (.inr i)) = 0 from Nat.eq_zero_of_le_zero ha.2, add_zero]
    exact hj

private theorem velocityTupleIndex_mem {j k : ℕ} (hj : j ≤ k) (t : Fin j → Fin 3) :
    velocityTupleIndex t ∈ (derivativeOrders (k + 2) k).indices := by
  simpa only [add_zero] using velocityTupleIndex_add_mem hj t (derivativeOrders 2 0).zero_mem

/-- Sobolev order `k` in velocity with a uniform bound from at most `k + 2` phase derivatives. -/
theorem exists_velocitySobolevBound_le_phaseEnergy (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3},
      (derivativeOrders (k + 2) k).indices ⊆ I.indices →
      (∀ a ∈ (derivativeOrders (k + 2) k).indices, ∀ v, 1 ≤ weight a v) →
      ∀ u : PhaseSobolevSpace I weight, ∀ᵐ x : V,
        VelocitySobolevBound k (fun v => u.representative (x, v)) (C * ‖u‖) := by
  obtain ⟨R, hR, hSlice⟩ := exists_velocitySlice_eLpNorm_le_phaseComponent
  let C := √2 ^ k * √(∑ j : Fin (k + 1), (3 : ℝ) ^ (j : ℕ)) * R
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro I weight hI hW u
  let D := phaseComponentRepresentative weight u.components
  let E (j : ℕ) (t : Fin j → Fin 3) (x v : V) := D (velocityTupleIndex t) (x, v)
  have hD := (mem_phaseSobolevGraph_iff weight u.components).mp u.ofGraph.property
  have hLp (a : PhaseMultiIndex 3 3) (ha : a ∈ (derivativeOrders (k + 2) k).indices) :
      MemLp (D a) 2 volume := by
    let b : PhaseDerivativeIndex I := ⟨a, hI ha⟩
    refine (Lp.memLp (u.components b)).of_le
      (measurable_phaseComponentRepresentative u a).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [← phaseWeight_mul_componentRepresentative weight u.components b, norm_mul]
    change ‖D a z‖ ≤ ‖weight a z.2‖ * ‖D a z‖
    rw [Real.norm_of_nonneg (zero_le_one.trans (hW a ha z.2))]
    exact le_mul_of_one_le_left (norm_nonneg _) (hW a ha z.2)
  have hL (j : ℕ) (t : Fin j → Fin 3) : ∀ᵐ x : V, j ≤ k → MemLp (E j t x) 2 volume := by
    by_cases hj : j ≤ k
    · exact (ae_memLp_prodMk_left ENNReal.ofNat_ne_top
        (hLp _ (velocityTupleIndex_mem hj t))).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ h => (hj h).elim
  have hN (j : ℕ) (t : Fin j → Fin 3) : ∀ᵐ x : V, j ≤ k →
      eLpNorm (E j t x) 2 volume ≤ ENNReal.ofReal (R * ‖u‖) := by
    by_cases hj : j ≤ k
    · refine (hSlice (velocityTupleIndex t) (fun a ha => hI (velocityTupleIndex_add_mem hj t ha))
        (w := fun _ => 1) contDiff_const
        (fun a ha v => by simpa using hW _ (velocityTupleIndex_add_mem hj t ha) v) u).mono
        fun x hx _ => ?_
      simpa only [one_mul, E, D] using hx
    · exact ae_of_all _ fun _ h => (hj h).elim
  have hDeriv (j : ℕ) (i : Fin 3) (t : Fin j → Fin 3) : ∀ᵐ x : V, j < k →
      HasWeakLineDeriv volume ⊤ (E j t x) (EuclideanSpace.single i 1)
        (E (j + 1) (Fin.cons i t) x) := by
    by_cases hj : j < k
    · have hs := hD (velocityTupleIndex t) (.inr i) (by
        rw [← velocityTupleIndex_succ]
        exact hI (velocityTupleIndex_mem (Nat.succ_le_of_lt hj) (Fin.cons i t)))
      have h := ae_hasWeakLineDeriv_velocitySlice i hs
        (hLp _ (velocityTupleIndex_mem hj.le t)) (by
          rw [← velocityTupleIndex_succ]
          exact hLp _ (velocityTupleIndex_mem (Nat.succ_le_of_lt hj) (Fin.cons i t)))
      exact h.mono fun x hx _ => by simpa only [E, D, velocityTupleIndex_succ] using hx
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hL j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hN j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ae_all_iff.mpr (hDeriv j i)] with x hl hn hd
  have h₀ (t : Fin 0 → Fin 3) : E 0 t x = fun v => u.representative (x, v) := by
    have he : velocityTupleIndex t = 0 := by
      funext i
      cases i <;> simp [velocityTupleIndex]
    simp only [E, D, he, PhaseSobolevSpace.representative]
  simpa only [C, mul_assoc] using velocitySobolevBound_of_partials
    (mul_nonneg hR (norm_nonneg u)) h₀ (fun j hj i t => hd j i t hj)
    (fun j hj t => hl j t hj) (fun j hj t => hn j t hj)

end KineticTheory.Boltzmann.AMUXY.ARMA
