import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.TransportForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionExtension
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit

/-!
# The energy inequality for the frozen linear equation, §5

This file builds the abstract linear evolution data for the frozen problem (5.1),
`∂_t g + v·∇_x g + L₁ g − Γ(f, g) = −L₂ f`, in the framework `LinearEvolutionData`. The bilinear
form is `b_f(t)(u, h) = (L₁ u − Γ(f(t), u), h)`, the skew part is the transport form, and the energy
and dissipation spaces are the phase Sobolev space and its dissipation graph.

The Gårding inequality `b_f(t)(u, u) ≥ c ‖u‖²_W − a(t) ‖u‖²_H` comes from the coercivity of `L₁`
(Proposition 4.8 or (4.2)) and the bilinear bound of `Γ` (Propositions 4.3 and 4.6): if `‖f(t)‖_H`
is small, the term `‖f‖_H D(u)²` is absorbed, and the term `D(f) ‖u‖_H D(u)` is split by Young's
inequality into `c D(u)²` and `C D(f)² ‖u‖²_H`. The coefficient `a(t) = C(1 + D(f(t))²)` is
integrable in time, as in (5.3) and (5.6).

## Main results

* `frozenGardingCoeff`: the time coefficient `a(t)`.
* `exists_frozenEvolutionData_of_shift`, `exists_frozenEvolutionData`: the frozen evolution data.
-/

open Filter MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "D" => phaseCollisionNorm
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace

/-- The time coefficient in the Gårding estimate for the frozen form.
The factor involving the frozen function is integrable in time. -/
def frozenGardingCoeff {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {wt : PhaseWeight 3 3} (C₁ C₂ c : ℝ) (f : PhaseDissipationSpace K I wt) : ℝ :=
  C₁ + c + (C₂ ^ 2 / c) * D f ^ 2

/-- The pointwise Gårding inequality for `b_f`: if `‖f‖_H ≤ c/(C₂ + 1)` and the diagonal of `L₁`
satisfies `3c D(u)² − C₁ ‖u‖²_H ≤ a`, then subtracting the nonlinear term keeps
`c ‖u‖²_W − a_f ‖u‖²_H` below. This is the absorption step behind (5.3) and (5.6). -/
private theorem frozenGarding_diagonal {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {wt : PhaseWeight 3 3} {C₁ C₂ c : ℝ} (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (f u : PhaseDissipationSpace K I wt) (hf : ‖f.toEnergy‖ ≤ c / (C₂ + 1))
    {a b : ℝ} (ha : 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ a)
    (hb : ‖b‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D u) :
    c * ‖u‖ ^ 2 - frozenGardingCoeff C₁ C₂ c f * ‖u.toEnergy‖ ^ 2 ≤ a - b := by
  have hsmall : C₂ * ‖f.toEnergy‖ ≤ c := by
    have h₁ := (le_div_iff₀ (show 0 < C₂ + 1 by positivity)).mp hf
    nlinarith [norm_nonneg f.toEnergy]
  have hy : C₂ * D f * ‖u.toEnergy‖ * D u ≤
      c * D u ^ 2 + (C₂ ^ 2 / c) * D f ^ 2 * ‖u.toEnergy‖ ^ 2 := by
    have hsq := sq_nonneg (c * D u - C₂ * D f * ‖u.toEnergy‖)
    have hTerm : 0 ≤ c ^ 2 * D u ^ 2 := by positivity
    apply (le_of_mul_le_mul_right ?_ hc)
    rw [add_mul, show (C₂ ^ 2 / c * D f ^ 2 * ‖u.toEnergy‖ ^ 2) * c =
      C₂ ^ 2 * D f ^ 2 * ‖u.toEnergy‖ ^ 2 by field_simp]
    nlinarith only [hsq, hTerm, sq_nonneg (C₂ * D f * ‖u.toEnergy‖)]
  have h₂ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (D u))
  have h₃ := le_abs_self b
  rw [← Real.norm_eq_abs] at h₃
  have hu : ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + D u ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 u.coordinates
  rw [hu, frozenGardingCoeff]
  linarith only [ha, h₂, hy, h₃, (show ‖b‖ ≤ C₂ * ‖f.toEnergy‖ * D u ^ 2 +
      C₂ * D f * ‖u.toEnergy‖ * D u from hb.trans_eq (by ring))]

/-- The frozen evolution data with the soft-potential gain in the velocity weight step. -/
theorem exists_frozenEvolutionData_of_shift {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (htr : IsTransportWeight p)
    (hstep : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {T : ℝ} (hT : 0 < T) {f : ℝ → W K N M p} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hfsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ c / (C₂ + 1)) :
    ∃ P : LinearEvolutionData (V N M p) (W K N M p) (H N M p),
      P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧
      P.ι = regularizedToEnergy N M p ∧ P.gardingConst = c ∧
      P.skewConst = frozenTransportBound N M ∧
      P.gardingCoeff = (fun t => frozenGardingCoeff C₁ C₂ c (f t)) ∧
      (∀ v u, -P.skewForm v (P.ι u) = ⟪regularizedTransport htr u, P.ι v⟫) ∧
      ∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v) - Γ (f t) u (P.incVW v) := by
  let X := V N M p
  let Y := W K N M p
  let Z := H N M p
  let μ := volume.restrict (Ioo 0 T)
  letI : NormedAddCommGroup (Y →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Y →L[ℝ] Y →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Y →L[ℝ] X →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; finiteness)
  obtain ⟨j, hj⟩ := hK.exists_regularizedToDissipation_of_shift hsoft hp hstep
  obtain ⟨σ, hσ, hσ'⟩ := exists_regularizedTransportForm hp htr
  let Q : (Y →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ X Y ℝ).flip j
  let S := ContinuousLinearMap.compL ℝ Y (Y →L[ℝ] ℝ) (X →L[ℝ] ℝ) Q
  let F (t : ℝ) := S (L₁ - Γ (f t))
  let coeff (t : ℝ) := frozenGardingCoeff C₁ C₂ c (f t)
  have hF : MemLp F 2 μ := by
    have hNorm (g : Y) : ‖Γ g‖ ≤ 2 * C₂ * ‖g‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      have hD (z : Y) : D z ≤ ‖z‖ := WithLp.norm_snd_le _ z.coordinates
      refine (hΓ g u v).trans ?_
      calc
        _ ≤ C₂ * (‖g‖ * ‖u‖ + ‖g‖ * ‖u‖) * ‖v‖ := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₂) (hD v) (norm_nonneg _)
            (by positivity)
          · exact mul_le_mul g.norm_toEnergy_le (hD u) (norm_nonneg _) (norm_nonneg _)
          · exact mul_le_mul (hD g) u.norm_toEnergy_le (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have hΓf : MemLp (Γ ∘ f) 2 μ :=
      hf.of_le_mul (c := 2 * C₂) (Γ.continuous.comp_aestronglyMeasurable hf.1)
        (ae_of_all _ fun t => hNorm (f t))
    have hSub : MemLp ((fun _ : ℝ => L₁) - Γ ∘ f) 2 μ := (memLp_const L₁).sub hΓf
    exact S.comp_memLp' hSub
  have hA : Integrable coeff μ := by
    let E : Y →L[ℝ] _ := (WithLp.sndL 2 ℝ _ _).comp
      PhaseDissipationSpace.coordinatesIsometry.toContinuousLinearMap
    have hD : MemLp (fun t => E (f t)) 2 μ := E.comp_memLp' hf
    have hDi := (memLp_two_iff_integrable_sq_norm hD.1).1 hD
    exact (integrable_const _).add (hDi.const_mul _)
  have hj' (v : X) : (j v).toEnergy = regularizedToEnergy N M p v :=
    congrArg (fun L : X →L[ℝ] Z => L v) hj
  have hA₀ (t : ℝ) : 0 ≤ coeff t :=
    add_nonneg (add_nonneg hC₁ hc.le) (by positivity)
  let P : LinearEvolutionData X Y Z :=
    { T := T
      T_pos := hT
      incVW := j
      incWH := PhaseDissipationSpace.toEnergy
      injective := hj ▸ regularizedToEnergy_injective N M p
      denseRange := hj ▸ denseRange_regularizedToEnergy N M hp
      skewForm := σ
      skewConst := frozenTransportBound N M
      skewConst_nonneg := frozenTransportBound_nonneg N M
      abs_skewForm_self_le := fun v => by rw [hj']; exact hσ v
      gardingForm := F
      memLp_gardingForm := hF
      gardingConst := c
      gardingConst_pos := hc
      gardingCoeff := coeff
      integrableOn_gardingCoeff := hA
      gardingCoeff_nonneg := ae_of_all _ hA₀
      garding := hfsmall.mono fun t ht v => frozenGarding_diagonal hC₂ hc (f t) (j v) ht
        (hL₁ (j v)) (hΓ (f t) (j v) (j v)) }
  refine ⟨P, rfl, rfl, hj, rfl, rfl, rfl, ?_, ?_⟩
  · intro v u
    change -σ v ((j u).toEnergy) = ⟪regularizedTransport htr u, (j v).toEnergy⟫
    rw [hj', hj']
    exact hσ' v u
  · intro t u v
    rfl

/-- The collision Gårding inequality and the adjoint transport form give
the abstract frozen equation used in §5. The collision inputs remain on
the paper's energy-dissipation graph throughout the construction. -/
theorem exists_frozenEvolutionData {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (htr : IsTransportWeight p)
    (hstep : ∀ a i, p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    {C₁ C₂ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ)
    (hL₁ : ∀ u, 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u)
    (hΓ : ∀ f u v, ‖Γ f u v‖ ≤ C₂ * (‖f.toEnergy‖ * D u + D f * ‖u.toEnergy‖) * D v)
    {T : ℝ} (hT : 0 < T) {f : ℝ → W K N M p} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hfsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ c / (C₂ + 1)) :
    ∃ P : LinearEvolutionData (V N M p) (W K N M p) (H N M p),
      P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧
      P.ι = regularizedToEnergy N M p ∧ P.gardingConst = c ∧
      P.skewConst = frozenTransportBound N M ∧
      P.gardingCoeff = (fun t => frozenGardingCoeff C₁ C₂ c (f t)) ∧
      (∀ v u, -P.skewForm v (P.ι u) = ⟪regularizedTransport htr u, P.ι v⟫) ∧
      ∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v) - Γ (f t) u (P.incVW v) :=
  exists_frozenEvolutionData_of_shift hK hsoft hp htr
    (fun a i => by linarith [hstep a i, show γ + 2 * s ≤ 0 from hsoft])
    hC₁ hC₂ hc L₁ Γ hL₁ hΓ hT hf hfsmall

end KineticTheory.Boltzmann.AMUXY.JFA
