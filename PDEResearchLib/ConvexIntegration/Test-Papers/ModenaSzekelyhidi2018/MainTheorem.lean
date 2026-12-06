import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitWeak
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitContinuity
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitSobolev
import PDEResearchLib.ConvexIntegration.Library.Transport.InitialData
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.MainProposition

/-!
# Theorem 1.2 of Modena–Székelyhidi

`ConvexIntegration.exists_weak_solution`: on `𝕋^d`, `d = n + 1 ≥ 3`, for `p ∈ (1, ∞)`, `p̃ ∈ [1, ∞)`
with

  `1 + 1/(d − 1) < 1/p + 1/p̃`            (condition (12)),

every smooth `ρ̄ : [0,1] × 𝕋^d → ℝ` with time-independent spatial mean and every `ε > 0` admit
`ρ ∈ C([0,1]; L^p)`, `u ∈ C([0,1]; W^{1,p̃} ∩ L^{p'})` such that

* (b) `(ρ, u)` is a weak solution of the transport equation `∂ₜρ + div (ρ u) = 0` with `u`
  weakly divergence-free;
* (c) `ρ(0) = ρ̄(0)` and `ρ(1) = ρ̄(1)`;
* (d) `‖ρ(t) − ρ̄(t)‖_{L^p} ≤ ε` for all `t ∈ [0,1]`.

The proof follows the paper: the initial data `(ρ₀, 0, R₀)` of (27) (`Transport/InitialData.lean`)
are iterated with Proposition 3.1 (`ModenaSzekelyhidi/MainProposition.lean`) through the abstract
scheme (`Scheme/Iteration.lean`, `Scheme/LpScheme.lean`); the limits are the concrete functions of
`Scheme/LimitFunctions.lean`, which are a weak solution (`Scheme/LimitWeak.lean`), continuous in
`L^p` and `L^{p'}` (`Scheme/LimitContinuity.lean`) and in `W^{1,p̃}` (`Scheme/LimitSobolev.lean`).
The parameter `η` of the iteration is chosen so small that the estimate (30) gives (d).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration

/-- **Theorem 1.2** (Modena–Székelyhidi). -/
theorem exists_weak_solution {n : ℕ} (hn : 2 ≤ n) {p p' pt : ℝ} (hp : 1 < p)
    (hpp' : 1 / p + 1 / p' = 1) (hpt : 1 ≤ pt) (h12 : 1 + 1 / (n : ℝ) < 1 / p + 1 / pt)
    {ρb : ℝ → (Fin (n + 1) → ℝ) → ℝ} (hρb : IsSmoothPeriodic ρb)
    (hmean : ∀ t, ∫ x, ρb t x ∂(vol (Fin (n + 1))) = ∫ x, ρb 0 x ∂(vol (Fin (n + 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1)
      ∧ IsWeakSolution ρ u
      ∧ ρ 0 = ρb 0
      ∧ ρ 1 = ρb 1
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => ρ t x - ρb t x) (ENNReal.ofReal p) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal ε := by
  /- exponents -/
  have hp0 : 0 < p := by linarith
  have hp'1 : 1 < p' := by
    have h1 : 0 < 1 / p := one_div_pos.2 hp0
    have h2 : 1 / p < 1 := (div_lt_one hp0).2 hp
    have h3 : 0 < 1 / p' := by linarith
    have h4 : 1 / p' < 1 := by linarith
    have hp'0 : 0 < p' := one_div_pos.1 h3
    rwa [div_lt_one hp'0] at h4
  haveI hFp : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  haveI hFp' : Fact (1 ≤ ENNReal.ofReal p') :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp'1.le⟩
  haveI hFpt : Fact (1 ≤ ENNReal.ofReal pt) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt⟩
  haveI hconj : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
    Real.HolderConjugate.ennrealOfReal
      ⟨by rw [inv_one]; simpa [one_div] using hpp', hp0, by linarith⟩
  /- Proposition 3.1 -/
  obtain ⟨M, hM, hstep⟩ := ModenaSzekelyhidi.main_proposition hn hp hpp' hpt
    (ModenaSzekelyhidi.condition12 (by omega) hpp' h12)
  /- the initial data (27), with `εt` so small that (31) holds with `ε / 2` -/
  obtain ⟨εt, hεt0, hεt4, hinit⟩ :=
    exists_initial_eLpNorm_sub_le (ι := Fin (n + 1)) hρb (ENNReal.ofReal p) (half_pos hε)
  have hεt3 : εt ≤ 1 / 3 := by linarith
  set s₀ : ClassicalDefect (Fin (n + 1)) :=
    ⟨initialDensity εt ρb, fun _ _ => 0, initialDefect εt ρb,
      initial_isClassicalDefectSolution hρb hmean⟩ with hs₀
  /- a uniform bound on `‖R₀(t)‖_{L¹}` -/
  obtain ⟨K, hK0, hK⟩ := (isSmoothPeriodic_initialDefect (ε := εt) hρb).exists_bound_nonneg 0 1
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (initialDefect εt ρb t) 1 (vol (Fin (n + 1)))).toReal ≤ K := fun t ht =>
    ENNReal.toReal_le_of_le_ofReal hK0 (eLpNorm_le_of_forall_le (hK t ht))
  /- the parameter `η` -/
  have ha : (0 : ℝ) < (ENNReal.ofReal p).toReal⁻¹ := by
    rw [ENNReal.toReal_ofReal hp0.le]; positivity
  have hratio : ratio (ENNReal.ofReal p).toReal⁻¹ < 1 := ratio_lt_one ha
  set B : ℝ := (1 - ratio (ENNReal.ofReal p).toReal⁻¹)⁻¹
    + 2 * (K + 1) ^ (ENNReal.ofReal p).toReal⁻¹ with hB
  have hB0 : 0 < B := by
    have h1 : 0 < (1 - ratio (ENNReal.ofReal p).toReal⁻¹)⁻¹ := inv_pos.2 (by linarith)
    have h2 : 0 ≤ (K + 1) ^ (ENNReal.ofReal p).toReal⁻¹ := Real.rpow_nonneg (by linarith) _
    rw [hB]; linarith
  set η : ℝ := ε / (2 * (M * B)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηB : M * η * B = ε / 2 := by
    rw [hη]; field_simp
  /- the iteration and its limit -/
  let D : LpIterationData n (ENNReal.ofReal p) (ENNReal.ofReal p') (ENNReal.ofReal pt) :=
    ⟨M, hM, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, hstep, η, hη0, s₀⟩
  have hR : ∀ t, t < εt ∨ 1 - εt < t → D.s₀.R t = 0 := by
    intro t ht
    rcases ht with h | h
    · exact initialDefect_eq_zero_left hεt0 hεt3 h
    · exact initialDefect_eq_zero_right hεt0 hεt3 h
  refine ⟨D.ρ, D.u, fun t _ => D.memLp_ρ t, D.continuousLp_ρ hεt0 hR, fun t _ => D.memLp_u t,
    D.continuousLp_u hεt0 hR, D.continuousW1p, D.isWeakSolution, ?_, ?_, ?_⟩
  · rw [D.ρ_zero]; exact initialDensity_zero hεt0 hεt3
  · rw [D.ρ_one]; exact initialDensity_one hεt0 hεt3
  · intro t ht
    have h30 := D.eLpNorm_ρ_sub_ρ₀_le hD ht
    rw [hηB] at h30
    have hsplit : (fun x => D.ρ t x - ρb t x)
        = fun x => (D.ρ t x - initialDensity εt ρb t x) + (initialDensity εt ρb t x - ρb t x) := by
      funext x; ring
    rw [hsplit]
    have hm1 : AEStronglyMeasurable (fun x => D.ρ t x - initialDensity εt ρb t x)
        (vol (Fin (n + 1))) :=
      (D.memLp_ρ t).1.sub
        ((isSmoothPeriodic_initialDensity hρb).continuous_slice t).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x => initialDensity εt ρb t x - ρb t x)
        (vol (Fin (n + 1))) :=
      (((isSmoothPeriodic_initialDensity hρb).continuous_slice t).sub
        (hρb.continuous_slice t)).aestronglyMeasurable
    refine (eLpNorm_add_le hm1 hm2 hFp.out).trans ?_
    calc eLpNorm (fun x => D.ρ t x - initialDensity εt ρb t x) (ENNReal.ofReal p)
          (vol (Fin (n + 1)))
        + eLpNorm (fun x => initialDensity εt ρb t x - ρb t x) (ENNReal.ofReal p)
          (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h30 (hinit t ht)
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end ConvexIntegration
