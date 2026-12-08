import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.SpatialTranslation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.VelocityTruncation
import PDEResearchLib.Toolkit.PDE.WeakSolutions.Transfer
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Velocity truncation on the order-zero collision graph

Multiplication by an expanding smooth velocity cutoff `χ(v/n)` acts boundedly on the order-zero
collision graph `B⁰`. It converges strongly to the identity as `n → ∞` and has a uniform bound. It
is one factor of the regularization used to justify the component energy identity
(`TransportRegularization.lean`). Truncating in velocity makes `v·∇ₓ` a bounded operator after
mollification in position.

## Main definitions and results

* `phaseVelocityCutoffL2`, `plainVelocityCutoff`: the cutoff on `L²(ℝ⁶)` and on `B⁰`.
* `tendsto_phaseVelocityCutoffL2`, `tendsto_plainVelocityCutoff`: strong convergence.
* `exists_norm_plainVelocityCutoff_le`: uniform bound by Banach–Steinhaus.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3

/-! ### Lifting pivot multipliers to the graph -/

/-- A bounded multiplier on the pivot induces a bounded multiplier on the graph once its range is
known to have finite collision energy (closed graph theorem). -/
private def liftPhaseMultiplier {K : CollisionKernel 3} (m : H →L[ℝ] H)
    (h : ∀ u : W K, ∃ v : W K, plainFieldL2 K v = m (plainFieldL2 K u)) :
    W K →L[ℝ] W K := by
  let f (u : W K) := (h u).choose
  have hf (u : W K) : plainFieldL2 K (f u) = m (plainFieldL2 K u) := (h u).choose_spec
  let A : W K →ₗ[ℝ] W K :=
    { toFun := f
      map_add' := fun u v => plainFieldL2_injective K (by
        rw [hf, map_add, map_add, map_add, hf, hf])
      map_smul' := fun c u => plainFieldL2_injective K (by
        rw [RingHom.id_apply, hf, map_smul, map_smul, map_smul, hf]) }
  refine ⟨A, A.continuous_of_isClosed_graph ?_⟩
  have hGraph : (A.graph : Set (W K × W K)) =
      {z | plainFieldL2 K z.2 = m (plainFieldL2 K z.1)} := by
    ext z
    change z ∈ A.graph ↔ plainFieldL2 K z.2 = m (plainFieldL2 K z.1)
    rw [LinearMap.mem_graph_iff]
    change z.2 = f z.1 ↔ _
    rw [← hf]
    exact (plainFieldL2_injective K).eq_iff.symm
  rw [hGraph]
  exact isClosed_eq ((plainFieldL2 K).continuous.comp continuous_snd)
    ((m.comp (plainFieldL2 K)).continuous.comp continuous_fst)

/-- The velocity cutoffs are uniformly bounded. -/
private theorem coeFn_cutoffMul_bound (n : ℕ) (z : Phase) :
    ‖velocityCutoff n z‖ ≤ (exists_velocityCutoff_bounds.choose : ℝ) :=
  exists_velocityCutoff_bounds.choose_spec.choose_spec.1 n z

/-! ### The expanding velocity cutoff -/

/-- Multiplication by the expanding velocity cutoff on phase `L²`. -/
def phaseVelocityCutoffL2 (n : ℕ) : H →L[ℝ] H :=
  C0Semigroup.mulL2 (velocityCutoff n) (contDiff_velocityCutoff n).continuous.aestronglyMeasurable
    exists_velocityCutoff_bounds.choose (coeFn_cutoffMul_bound n)

/-- Pointwise a.e. formula for `phaseVelocityCutoffL2`. -/
theorem phaseVelocityCutoffL2_apply_ae (n : ℕ) (f : H) :
    (phaseVelocityCutoffL2 n f : Phase → ℝ) =ᵐ[volume] velocityCutoff n * f :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ f

/-- The cutoff of an element of `B⁰` again has finite collision energy. -/
private theorem exists_phaseVelocityCutoffLift {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (u : W K) :
    ∃ v : W K, plainFieldL2 K v = phaseVelocityCutoffL2 n (plainFieldL2 K u) := by
  have hm := measurable_plainRepresentative u
  have hD : sliceDissipation K u.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    finiteness
  obtain ⟨h, _⟩ := hK.velocityCutoff_approximation_pureDissipation hm hD
  obtain ⟨v, hv, _⟩ := exists_plainCollisionGraph (K := K) (h n).1 (h n).2.1 (h n).2.2
  refine ⟨v, Lp.ext ?_⟩
  rw [plainFieldL2_representative]
  exact hv.trans ((phaseVelocityCutoffL2_apply_ae n (plainFieldL2 K u)).trans
    (EventuallyEq.rfl.mul (EventuallyEq.of_eq (plainFieldL2_representative u)))).symm

/-- A velocity cutoff acting on both the phase and collision coordinates of `B⁰`. -/
def plainVelocityCutoff {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) : W K →L[ℝ] W K :=
  liftPhaseMultiplier (phaseVelocityCutoffL2 n) (exists_phaseVelocityCutoffLift hK n)

/-- The `L²` coordinate of the graph cutoff is the `L²` cutoff of the coordinate. -/
theorem plainFieldL2_plainVelocityCutoff {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (u : W K) :
    plainFieldL2 K (plainVelocityCutoff hK n u) = phaseVelocityCutoffL2 n (plainFieldL2 K u) :=
  (exists_phaseVelocityCutoffLift hK n u).choose_spec

/-- The representative of the graph cutoff is `χ_n` times the representative. -/
theorem plainVelocityCutoff_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (u : W K) :
    (plainVelocityCutoff hK n u).toEnergy.representative =ᵐ[volume]
      velocityCutoff n * u.toEnergy.representative := by
  rw [← plainFieldL2_representative (plainVelocityCutoff hK n u),
    plainFieldL2_plainVelocityCutoff, ← plainFieldL2_representative u]
  exact phaseVelocityCutoffL2_apply_ae n (plainFieldL2 K u)

/-! ### Strong convergence and uniform bounds -/

/-- The expanding velocity cutoffs converge strongly on the ordinary phase pivot by dominated
convergence. The cutoffs are uniformly bounded and converge pointwise to one. -/
theorem tendsto_phaseVelocityCutoffL2 (f : H) :
    Tendsto (fun n => phaseVelocityCutoffL2 n f) atTop (𝓝 f) := by
  let A : ℝ := exists_velocityCutoff_bounds.choose + 1
  let g (n : ℕ) (z : Phase) := (velocityCutoff n z - 1) * f z
  have hAE (n : ℕ) : ((phaseVelocityCutoffL2 n f - f : H) : Phase → ℝ) =ᵐ[volume] g n := by
    filter_upwards [Lp.coeFn_sub (phaseVelocityCutoffL2 n f) f, phaseVelocityCutoffL2_apply_ae n f]
      with z hz hc
    rw [hz]
    simp only [Pi.sub_apply, Pi.mul_apply] at hc ⊢
    change _ = (velocityCutoff n z - 1) * f z
    rw [hc, sub_mul, one_mul]
  have hLp (n : ℕ) : ‖phaseVelocityCutoffL2 n f - f‖ =
      ((∫⁻ z, ‖g n z‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hAE n),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  have hInt : Tendsto (fun n => ∫⁻ z, ‖g n z‖ₑ ^ (2 : ℕ)) atTop (𝓝 0) := by
    rw [← lintegral_zero]
    refine tendsto_lintegral_of_dominated_convergence
      (fun z => ‖A‖ₑ ^ (2 : ℕ) * ‖f z‖ₑ ^ (2 : ℕ))
      (fun n => ((contDiff_velocityCutoff n).continuous.measurable.sub measurable_const
        |>.mul (Lp.stronglyMeasurable f).measurable).enorm.pow_const _)
      (fun n => ae_of_all _ fun z => ?_) ?_ (ae_of_all _ fun z => ?_)
    · change ‖(velocityCutoff n z - 1) * f z‖ₑ ^ (2 : ℕ) ≤ ‖A‖ₑ ^ (2 : ℕ) * ‖f z‖ₑ ^ (2 : ℕ)
      rw [enorm_mul, mul_pow]
      apply mul_le_mul' (pow_le_pow_left' (enorm_le_iff_norm_le.2 ?_) 2) le_rfl
      rw [Real.norm_of_nonneg (by dsimp [A]; positivity : 0 ≤ A)]
      exact (norm_sub_le _ _).trans (by
        rw [norm_one]
        exact add_le_add (coeFn_cutoffMul_bound n z) le_rfl)
    · rw [lintegral_const_mul _ ((Lp.stronglyMeasurable f).measurable.enorm.pow_const _),
        ← eLpNorm_two_sq]
      exact ENNReal.mul_ne_top (by finiteness) (by
        have h := (Lp.memLp f).eLpNorm_ne_top
        finiteness)
    · have h₀ : Tendsto (fun n => ‖g n z‖ₑ) atTop (𝓝 0) := by
        simpa only [sub_self, zero_mul, enorm_zero, g] using
          (((tendsto_velocityCutoff z).sub_const 1).mul_const (f z)).enorm
      have hp := (ENNReal.continuous_pow (2 : ℕ)).tendsto (0 : ℝ≥0∞)
      rw [zero_pow two_ne_zero] at hp
      exact hp.comp h₀
  have hp := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp_rw [hLp]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hp.comp hInt)

/-- The graph cutoffs converge strongly to the identity on `B⁰`, in both the energy and the
collision coordinate. On the collision coordinate it uses
`velocityCutoff_approximation_pureDissipation`: the commutator of the cutoff with the collision
increments is controlled uniformly and tends to zero. -/
theorem tendsto_plainVelocityCutoff {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (u : W K) :
    Tendsto (fun n => plainVelocityCutoff hK n u) atTop (𝓝 u) := by
  let f := u.toEnergy.representative
  have hD : sliceDissipation K f ≠ ⊤ := by
    change sliceDissipation K u.toEnergy.representative ≠ ⊤
    rw [sliceDissipation_plainRepresentative]
    finiteness
  obtain ⟨hM, hlim⟩ := hK.velocityCutoff_approximation_pureDissipation
    (measurable_plainRepresentative u) hD
  have he (n : ℕ) :
      (plainVelocityCutoff hK n u - u).toEnergy.representative =ᵐ[volume]
        velocityCutoff n * f - f := by
    have e₁ := Lp.coeFn_sub (plainFieldL2 K (plainVelocityCutoff hK n u)) (plainFieldL2 K u)
    rw [← map_sub, plainFieldL2_representative, plainFieldL2_representative,
      plainFieldL2_representative] at e₁
    exact e₁.trans ((plainVelocityCutoff_representative hK n u).sub EventuallyEq.rfl)
  have hC (n : ℕ) : ‖(plainVelocityCutoff hK n u - u).coordinates.snd‖ =
      (sliceDissipation K (velocityCutoff n * f - f) ^ (1 / 2 : ℝ)).toReal := by
    exact congrArg ENNReal.toReal (plainCollisionGraph_norm_eq _ ((hM n).1.sub
      (measurable_plainRepresentative u)) (he n))
  have hp := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp
  have hZ : Tendsto (fun n => ‖(plainVelocityCutoff hK n u - u).coordinates.snd‖) atTop (𝓝 0) := by
    simp_rw [hC]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hp.comp hlim)
  have hP := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_phaseVelocityCutoffL2 (plainFieldL2 K u))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hP.add hZ)
  intro n
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [plainGraph_norm_sq, map_sub, plainFieldL2_plainVelocityCutoff]
  nlinarith only [mul_nonneg
    (norm_nonneg (phaseVelocityCutoffL2 n (plainFieldL2 K u) - plainFieldL2 K u))
    (norm_nonneg (plainVelocityCutoff hK n u - u).coordinates.snd)]

/-- Strong convergence gives a uniform bound on the graph cutoff operators by the uniform
boundedness principle. -/
theorem exists_norm_plainVelocityCutoff_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : ∃ C : ℝ, ∀ n, ‖plainVelocityCutoff hK n‖ ≤ C := by
  apply banach_steinhaus
  intro u
  have h := (tendsto_plainVelocityCutoff hK u).norm
  have hb : BddAbove (range (fun n => ‖plainVelocityCutoff hK n u‖)) := h.bddAbove_range
  exact ⟨hb.choose, fun n => hb.choose_spec (mem_range_self n)⟩

end KineticTheory.Boltzmann.AMUXY.JFA
