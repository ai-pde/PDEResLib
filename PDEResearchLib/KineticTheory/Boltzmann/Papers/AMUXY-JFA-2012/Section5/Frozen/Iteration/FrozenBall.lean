import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.FrozenControl

/-!
# The time interval and invariant energy ball in Section 5

Proposition 5.1 (p. 986) and Proposition 5.4 (p. 988) state that if the frozen input satisfies
`‖f‖²_{L^∞_t H} + ‖f‖²_{L²_t D} ≤ ε₀²`, then the solution of (5.1) satisfies
`‖g‖²_{L^∞_t H} + ‖g‖²_{L²_t D} ≤ C e^{CT} (‖g₀‖² + ε₀² T)`. Choosing `T` and `‖g₀‖` small makes the
right side at most `ε₀²`, so the map `f ↦ g` preserves the ball. This file makes that choice.

## Main results

* `exists_frozenBall_parameters`: the choice of time and data size.
* `exists_frozenEnergySolution_in_ball`: the frozen equation preserves the time-energy ball.
-/

open Filter MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Take time and data small enough for the frozen energy inequality to
preserve the a.e. energy bound and the integrated graph bound simultaneously. -/
theorem exists_frozenBall_parameters {r c A B J : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A) (hJ : 0 ≤ J) :
    ∃ T δ : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < δ ∧ ∀ n : ℝ, 0 ≤ n → n ≤ δ →
      (n ^ 2 + J * r ^ 2 * T) * Real.exp (2 * (A * T + B * r ^ 2)) ≤
        min (r ^ 2) (c * r ^ 2) := by
  let M := min (r ^ 2) (c * r ^ 2)
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  let E := Real.exp (2 * (A + B * r ^ 2))
  have hE : 0 < E := Real.exp_pos _
  let b := M / (2 * E)
  have hb : 0 < b := by positivity
  let t := min 1 (b / (J * r ^ 2 + 1))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht₁ : t ≤ 1 := min_le_left _ _
  refine ⟨t, √b, ht, ht₁, Real.sqrt_pos.2 hb, fun n hn hn' => ?_⟩
  have hδ := pow_le_pow_left₀ hn hn' 2
  rw [Real.sq_sqrt hb.le] at hδ
  have ht' : t * (J * r ^ 2 + 1) ≤ b :=
    (le_div_iff₀ (by positivity : 0 < J * r ^ 2 + 1)).mp (min_le_right _ _)
  have hSource : J * r ^ 2 * t ≤ b := by nlinarith only [ht', ht.le]
  have hExp : Real.exp (2 * (A * t + B * r ^ 2)) ≤ E := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_of_le_one_right hA ht₁]
  calc
    _ ≤ (b + b) * E :=
      mul_le_mul (add_le_add hδ hSource) hExp (Real.exp_nonneg _) (by positivity)
    _ = M := by rw [← two_mul]; dsimp [b]; field_simp

local notation "Idx" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "D" => phaseCollisionNorm

/-- The invariant ball of Proposition 5.1 (p. 986) and Proposition 5.4 (p. 988): if `L₁` is Gårding,
`L₂` is bounded on the energy space and `Γ` has the bilinear bound of Propositions 4.3 and 4.6, then
for small `T` and data `‖u₀‖ ≤ δ`, every frozen input `f` with `‖f(t)‖_H ≤ r` and `∫₀ᵀ ‖f‖²_W ≤ r²`
gives a solution of (5.1) satisfying the same two bounds. This is the invariant set of the iteration
in Section 5. -/
theorem exists_frozenEnergySolution_in_ball {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (htr : IsTransportWeight p)
    (hstep : ∀ a i, p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ C₃ c r : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (hr : 0 < r) (hrsmall : r ≤ c / (C₂ + 1))
    (L₁ L₂ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C₃ * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ ∀ u₀ : H N M p, ‖u₀‖ ≤ δ →
      ∀ {f : ℝ → W K N M p}, MemLp f 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ r) →
      (∫ t in Ioo 0 T, ‖f t‖ ^ 2) ≤ r ^ 2 →
      ∃ P : LinearEvolutionData (V N M p) (W K N M p) (H N M p),
        P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧
        P.ι = regularizedToEnergy N M p ∧
        (∀ v u, -P.skewForm v (P.ι u) = ⟪regularizedTransport htr u, P.ι v⟫) ∧
        (∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v) - Γ (f t) u (P.incVW v)) ∧
        ∃ u : Lp (W K N M p) 2 P.μ,
          P.IsWeakSolution u₀ (fun t => -L₂ (f t)) u ∧
          (∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ≤ r) ∧
          (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤ r ^ 2 := by
  have hS := frozenTransportBound_nonneg N M
  obtain ⟨T, δ, hT, _, hδ, hparam⟩ := exists_frozenBall_parameters
    (A := C₁ + c + frozenTransportBound N M) (B := C₂ ^ 2 / c) (J := C₃ ^ 2 / c)
    hr hc (by positivity) (by positivity)
  refine ⟨T, δ, hT, hδ, fun u₀ h₀ {f} hf hsmall hD => ?_⟩
  obtain ⟨P, hPT, hPWH, hPι, hPc, hPS, hPa, hPσ, hPb⟩ :=
    exists_frozenEvolutionData hK hsoft hp htr hstep hC₁ hC₂ hc L₁ Γ hL₁ hΓ hT hf
      (hsmall.mono fun _ ht => ht.trans hrsmall)
  have hμ : P.μ = volume.restrict (Ioo 0 T) := by change volume.restrict _ = _; rw [hPT]
  have hFP : MemLp f 2 P.μ := hμ.symm ▸ hf
  have hFR : ∀ᵐ t ∂P.μ, ‖(f t).toEnergy‖ ≤ r := hμ.symm ▸ hsmall
  have hFD : (∫ t in Ioo 0 P.T, D (f t) ^ 2) ≤ r ^ 2 := by
    change (∫ t, D (f t) ^ 2 ∂P.μ) ≤ _
    let J := (WithLp.sndL 2 ℝ _ _).comp
      (PhaseDissipationSpace.coordinatesIsometry (K := K)
        (I := derivativeOrders N M) (weight := w ∘ p)).toContinuousLinearMap
    have hJ := J.comp_memLp' hFP
    have hI : Integrable (fun t => D (f t) ^ 2) P.μ :=
      (memLp_two_iff_integrable_sq_norm hJ.1).1 hJ
    refine (integral_mono hI ((memLp_two_iff_integrable_sq_norm hFP.1).1 hFP) fun t =>
      pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ (f t).coordinates) 2).trans ?_
    rwa [hμ]
  have ha : P.gardingCoeff = fun t => frozenGardingCoeff C₁ C₂ P.gardingConst (f t) := by
    rw [hPc]
    exact hPa
  have hBound := frozenEnergyBound_le P hr.le hC₃ hFP hFR hFD ha L₂ hL₂ u₀
  rw [hPT, hPc, hPS] at hBound
  have he := hparam ‖u₀‖ (norm_nonneg _) h₀
  rw [show C₃ ^ 2 / c * r ^ 2 * T = C₃ ^ 2 * r ^ 2 * T / c by ring] at he
  have hE := hBound.trans he
  obtain ⟨u, hu, hE₁, hE₂⟩ := P.exists_weak_solution u₀ ((L₂.comp_memLp' hFP).neg)
  refine ⟨P, hPT, hPWH, hPι, hPσ, hPb, u, hu, ?_, ?_⟩
  · rw [hPWH] at hE₁
    exact hE₁.mono fun t ht =>
      le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hr.le
        (ht.trans (hE.trans (min_le_left _ _)))
  · apply le_of_mul_le_mul_left _ hc
    rw [hPc] at hE₂
    exact hE₂.trans (hE.trans (min_le_right _ _))

end KineticTheory.Boltzmann.AMUXY.JFA
