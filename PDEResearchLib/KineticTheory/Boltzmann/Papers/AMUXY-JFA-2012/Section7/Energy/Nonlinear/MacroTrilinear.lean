import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroApproximation
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # The macroscopic–macroscopic weighted collision bound in (6.13)

This file proves the estimate of `K₁₁₁` on p. 1002:
`|K₁₁₁| ≲ ‖∂^α A²‖_{L²} ‖|||W̃^{ℓ-|β|} ∂^α_β g₂|||‖_{L²ₓ}`
`≲ ‖∇ₓ A‖_{H^{N-1}} ‖A‖_{H^{N-1}} ‖g₂‖_{B̃^N_ℓ}`, via Lemma 6.1. In the formalization both inputs
are the weighted macroscopic part `P u`. The bound is
`‖Γ_a(P u, P u, z)‖ ≤ B ‖r‖ · ‖∇ₓ A‖ · ‖z‖_{B⁰}`, where `r` is the unweighted spatial restriction
and `‖∇ₓ A‖` the positive-order coefficient norm.

## Proof outline

1. For compact tensor inputs, `exists_weightedTensorDerivative_le` reduces each Leibniz term to a
   spatial product `‖∂^{α₁} cᵢ ∂^{α₂} cⱼ‖_{L²}` times a velocity factor.
2. The spatial products are bounded as in Lemma 6.1 (p. 991), by the spatial energy times the
   positive-order coefficient norm (`exists_macroTrilinear_spatial_product_le`). The factor with
   fewer derivatives is put in `L^∞` by the embedding `H²(ℝ³) ⊂ L^∞`.
3. The bound passes to `P u` along the approximations of `MacroApproximation.lean`. The velocity
   factors stay bounded (`MacroVelocityConvergence.lean`) and the coefficient norms converge.

## Main result

* `IsPowerLawNonCutoff.exists_projectedTrilinearMacro_le`.
-/

open Filter MeasureTheory MultiIndex PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "X" => smoothCollisionCore
local notation "I" => PhaseDerivativeIndex
local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph
local notation "D" => phaseCollisionNorm
local notation "∂" => schwartzVelocityDerivative
local notation "w₀" => ContinuousWeight.bracketRpow V
local notation "U" => fun K n => PhaseDissipationSpace K (derivativeOrders n 0)
  (w₀ ∘ (fun _ => 0))

/-! ### Auxiliary bounds for the approximation -/

/-- The spatial derivative budget of a Leibniz term follows from the full phase budget `|w| ≤ N`. -/
private theorem phaseLeibnizTerm_spatialOrder_le {n : ℕ} {w : List (Fin 3 ⊕ Fin 3)}
    (hw : w.length ≤ n) {q : PhaseLeibnizTerm} (hq : q ∈ phaseLeibnizTerms w ⟨0, 0, []⟩) :
    order (spatialPartIndex q.first) + order (spatialPartIndex q.second) ≤ n := by
  have h := phaseLeibnizTerm_order_le w ⟨0, 0, []⟩ hq
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, Fintype.sum_sum_type] at h
  simp only [order, spatialPartIndex]
  omega

/-- The coefficient norms in the product estimate converge under the Sobolev approximation of the
projected field. -/
private theorem tendsto_macroCoefficientNormSum {K : CollisionKernel 3} {n : ℕ}
    (r : U K n) (c : ℕ → HydroIdx 3 → S) (_hc : ∀ k i, HasCompactSupport (c k i))
    (h : ∀ i a, order a ≤ n → Tendsto (fun k => eLpNorm (fun x =>
      (∂ a (c k i)) x - spatialMacroCoefficient r i a x) 2 volume) atTop (𝓝 0))
    (T : Finset (Fin 3 → ℕ)) (hT : ∀ a ∈ T, order a ≤ n) :
    Tendsto (fun k => ∑ i, spatialDerivativeSum T (fun a => ∂ a (c k i))) atTop
      (𝓝 (∑ i, spatialDerivativeSum T (spatialMacroCoefficient r i))) := by
  refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum T fun a ha => ?_
  have hU (k : ℕ) : MemLp (∂ a (c k i) : V → ℝ) 2 volume := (∂ a (c k i)).memLp 2 volume
  have hV : MemLp (spatialMacroCoefficient r i a) 2 volume :=
    memLp_spatialMomentDerivative r (macroBasisSchwartz i) (hT a ha)
  have H := L2Convergence.tendsto_toReal_eLpNorm_two hU hV (h i a (hT a ha))
  simpa only [ENNReal.ofReal_toReal (hU _).eLpNorm_ne_top,
    ENNReal.ofReal_toReal hV.eLpNorm_ne_top] using ENNReal.tendsto_ofReal H

/-- The velocity factors of a sequence of compact Gaussian approximations may be bounded uniformly
after removing finitely many initial terms. -/
private theorem eventually_macroVelocityFactors_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (q : List PhaseLeibnizTerm) (ψ : ℕ → HydroIdx 3 → S)
    (hψ : ∀ i, Tendsto (fun k => ψ k i) atTop (𝓝 (macroBasisSchwartz i))) :
    ∃ B : Fin q.length → HydroIdx 3 → HydroIdx 3 → ℝ≥0∞, (∀ l i j, B l i j ≠ ⊤) ∧
      ∀ᶠ k : ℕ in atTop, ∀ l i j, macroVelocityPairFactor K p (q.get l) (ψ k i) (ψ k j) ≤
        B l i j := by
  let R l i j := macroVelocityPairFactor K p (q.get l) (macroBasisSchwartz i) (macroBasisSchwartz j)
  obtain ⟨C, hC, hV⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hD (ψ : S) : nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top (by finiteness) (hV ψ))
  have hL (ψ : S) : eLpNorm ψ 2 volume ≠ ⊤ := (ψ.memLp 2 volume).eLpNorm_ne_top
  have hR (l i j) : R l i j ≠ ⊤ := by
    unfold R macroVelocityPairFactor
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (hL _) (hD _), ENNReal.mul_ne_top (hD _) (hL _)⟩
  refine ⟨fun l i j => R l i j + 1,
    fun l i j => ENNReal.add_ne_top.mpr ⟨hR l i j, by simp⟩, ?_⟩
  apply Filter.eventually_all.2
  intro l
  apply Filter.eventually_all.2
  intro i
  apply Filter.eventually_all.2
  intro j
  have ht := ((hK.continuous_macroVelocityPairFactor p (q.get l)).tendsto _).comp
    ((hψ i).prodMk_nhds (hψ j))
  have hlt : R l i j < R l i j + 1 := ENNReal.lt_add_right (hR l i j) (by norm_num)
  exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ hk => hk.le

/-- Bound the spatial factors of one tensor term by sums over all macroscopic coefficients. This is
the product estimate of Lemma 6.1 (p. 991) for `|α₁| + |α₂| ≤ N`, `N ≥ 3`. -/
private theorem exists_macroTrilinear_spatial_product_le (n : ℕ) (hn : 3 ≤ n) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (c : HydroIdx 3 → S) (_hc : ∀ i, HasCompactSupport (c i))
      (i j : HydroIdx 3) (a b : Fin 3 → ℕ), order a + order b ≤ n →
      let E (i : HydroIdx 3) :=
        spatialDerivativeSum (spatialOrders (n - 1)) (fun a => ∂ a (c i))
      let G (i : HydroIdx 3) :=
        spatialDerivativeSum (spatialPositiveOrders n) (fun a => ∂ a (c i))
      eLpNorm (fun x => (∂ a (c i)) x * (∂ b (c j)) x) 2 volume ≤
        2 * A * (∑ i, E i) * ∑ j, G j := by
  obtain ⟨A, hA, hProduct⟩ := exists_compact_macroProductTerm_le n hn
  refine ⟨A, hA, ?_⟩
  intro c hc i j a b hab E G
  have h := hProduct ((c i).smooth ⊤) (hc i) ((c j).smooth ⊤) (hc j)
    a b hab
  dsimp only at h
  have H (i : HydroIdx 3) : E i ≤ ∑ i, E i :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)
  have H' (i : HydroIdx 3) : G i ≤ ∑ i, G i :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)
  have h₁ : A * (E i * G j + G i * E j) ≤
      A * ((∑ i, E i) * (∑ j, G j) + (∑ j, G j) * (∑ i, E i)) :=
    mul_le_mul' le_rfl (add_le_add (mul_le_mul' (H i) (H' j))
      (mul_le_mul' (H' i) (H j)))
  have h₂ : A * ((∑ i, E i) * (∑ j, G j) + (∑ j, G j) * (∑ i, E i)) =
      2 * A * (∑ i, E i) * ∑ j, G j := by
    rw [mul_comm (∑ j, G j) (∑ i, E i), ← two_mul]
    ac_rfl
  simp only [schwartzVelocityDerivative_apply]
  exact h.trans (by simpa only [E, G, schwartzVelocityDerivative_apply] using h₁.trans_eq h₂)

/-- Sum the bounds for all pairs of macroscopic tensors before taking the limit:
`‖Γ(∑ Fᵢ, ∑ Fᵢ, z)‖ ≤ ∑ᵢⱼ ‖Γ(Fᵢ, Fⱼ, z)‖`. -/
private theorem enorm_macroTensor_form_sum_le {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (F : HydroIdx 3 → W K n ρ ℓ) (z : P K) :
    ‖Γ (∑ i, F i) (∑ i, F i) z‖ₑ ≤ ∑ i, ∑ j, ‖Γ (F i) (F j) z‖ₑ := by
  have he : Γ (∑ i, F i) (∑ i, F i) z = ∑ i, ∑ j, Γ (F i) (F j) z := by
    rw [map_sum]
    simp only [sum_apply, map_sum]
    exact Finset.sum_comm
  rw [he]
  exact (enorm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => enorm_sum_le _ _)

/-! ### The bound for `K₁₁₁` -/

/-- The inputs are the Gaussian macroscopic projection. Its two spatial coefficients contribute one
ordinary spatial energy factor and one positive-order spatial macroscopic dissipation factor. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_projectedTrilinearMacro_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ρ ℓ : ℝ}
    (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (hp : ∀ a ∈ (derivativeOrders n 0).indices, 0 ≤ ρ * polynomialWeightExponent ℓ a)
    (a : I (derivativeOrders n n))
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X, let L := hK.smoothGraphLinear n ρ ℓ
      Γ (L f) (L g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)
            a.val)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : W K n ρ ℓ) (z : P K),
      let r := spatialDissipationRestriction hK hp u
      let m := weightedMacroPart hK hp u
      ‖Γ m m z‖ ≤ B * ‖r.toEnergy‖ * (spatialMacroCoefficientGradient r).toReal * D z := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  have hlen : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  have hn' : w.length ≤ n := hlen ▸ a.property.1
  let q := phaseLeibnizTerms w ⟨0, 0, []⟩
  obtain ⟨C, hC, hC'⟩ := hK.exists_weightedTensorDerivative_le hsoft hβ
    (weightBudget_nonneg hρ hℓ a) w Γ (fun f g h => by simpa only [hw, hlen] using hΓ f g h)
  choose ψ hψ hψ' using fun i : HydroIdx 3 => exists_compactVelocitySchwartz_tendsto
    (macroBasisSchwartz i)
  obtain ⟨B, hB, hVel⟩ := eventually_macroVelocityFactors_le hK p q (fun k i => ψ i k) hψ'
  obtain ⟨A, hA, hProduct⟩ := exists_macroTrilinear_spatial_product_le n hn
  obtain ⟨R, hR, hEnergy⟩ := exists_spatialMacroCoefficientEnergy_le (K := K) (N := n)
  let J := Fin q.length
  let M : ℝ≥0∞ := ∑ i : HydroIdx 3, ∑ j : HydroIdx 3, ∑ l : J, C l * B l i j
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.sum_ne_top.mpr fun j _ =>
      ENNReal.sum_ne_top.mpr fun l _ => ENNReal.mul_ne_top (hC l) (hB l i j)
  let A₀ := M * (2 * A)
  have hA₀ : A₀ ≠ ⊤ := ENNReal.mul_ne_top hM (ENNReal.mul_ne_top (by simp) hA)
  refine ⟨(A₀ * R).toReal, ENNReal.toReal_nonneg, fun u z => ?_⟩
  intro r m
  let z₀ := hK.smoothGraphLinear 0 0 0
  have hd := hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0
  let D₀ := (A₀ * R).toReal * ‖r.toEnergy‖ * (spatialMacroCoefficientGradient r).toReal
  refine hd.induction_on (p := fun z => ‖Γ m m z‖ ≤ D₀ * D z) z
    (isClosed_le (Γ m m).continuous.norm (continuous_const.mul continuous_phaseCollisionNorm)) ?_
  intro h
  choose c hc hc' using fun i => exists_macroCoefficient_approximation r i
  let L := hK.smoothGraphLinear n ρ ℓ
  let F (k : ℕ) (i : HydroIdx 3) := L (compactPhaseTensor (c i k) (ψ i k) (hc i k) (hψ i k))
  let f (k : ℕ) := L (compactMacroExpansion (fun i => c i k) (fun i => ψ i k)
    (fun i => hc i k) (fun i => hψ i k))
  let E (k : ℕ) (i : HydroIdx 3) :=
    spatialDerivativeSum (spatialOrders (n - 1)) (fun a => ∂ a (c i k))
  let G (k : ℕ) (i : HydroIdx 3) :=
    spatialDerivativeSum (spatialPositiveOrders n) (fun a => ∂ a (c i k))
  let Q := ‖(z₀ h).coordinates.snd‖ₑ
  have hTerm (k : ℕ) (i j : HydroIdx 3) (l : J) :
      eLpNorm (fun x => (∂ (spatialPartIndex (q.get l).first) (c i k)) x *
        (∂ (spatialPartIndex (q.get l).second) (c j k)) x) 2 volume ≤
          2 * A * (∑ i, E k i) * ∑ j, G k j :=
    hProduct (fun i => c i k) (fun i => hc i k) i j _ _
      (phaseLeibnizTerm_spatialOrder_le hn' (List.get_mem q l))
  have hCore : ∀ᶠ k : ℕ in atTop, ‖Γ (f k) (f k) (z₀ h)‖ₑ ≤
      A₀ * (∑ i, E k i) * (∑ j, G k j) * Q := by
    filter_upwards [hVel] with k hk
    have e : f k = ∑ i, F k i := map_sum L _ _
    let bnd := 2 * A * (∑ i, E k i) * (∑ j, G k j)
    have hpair (i j : HydroIdx 3) :
        ‖Γ (F k i) (F k j) (z₀ h)‖ₑ ≤ ((∑ l : J, C l * B l i j) * bnd) * Q := by
      refine (hC' (c i k) (c j k) (ψ i k) (ψ j k) (hc i k) (hc j k) (hψ i k) (hψ j k) h
        ).trans ?_
      apply mul_le_mul' _ le_rfl
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul' (mul_le_mul' le_rfl (hk l i j)) (hTerm k i j l)
    rw [e]
    refine (enorm_macroTensor_form_sum_le Γ (F k) (z₀ h)).trans ?_
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j).trans_eq
      (by simp only [← Finset.sum_mul, bnd, A₀, M, mul_assoc])
  have hf := hK.tendsto_smoothGraphLinear_macroExpansion u hp (fun k i => c i k)
    (fun k i => ψ i k) (fun k i => hc i k) (fun k i => hψ i k) hψ' hc'
  have hL := (Γ.continuous.clm_apply continuous_id).clm_apply
    (continuous_const : Continuous (fun _ : W K n ρ ℓ => z₀ h))
  have h₁ := (hL.tendsto m).comp hf
  have hE := tendsto_macroCoefficientNormSum r (fun k i => c i k) (fun k i => hc i k) hc'
    (spatialOrders (n - 1)) (fun a ha => (mem_ofOrderLE.mp ha).trans (Nat.sub_le _ _))
  have hG := tendsto_macroCoefficientNormSum r (fun k i => c i k) (fun k i => hc i k) hc'
    (spatialPositiveOrders n) (fun a ha => mem_ofOrderLE.mp (Finset.mem_of_mem_erase ha))
  have he : spatialMacroCoefficientEnergy r ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun a ha =>
      (memLp_spatialMomentDerivative r _ ((mem_ofOrderLE.mp ha).trans (Nat.sub_le _ _))
        ).eLpNorm_ne_top
  have hg := spatialMacroCoefficientGradient_ne_top r
  have h₂ := ENNReal.Tendsto.mul_const (b := Q) (ENNReal.Tendsto.mul
    (ENNReal.Tendsto.const_mul hE (Or.inr hA₀))
    (Or.inr hg) hG (Or.inr (ENNReal.mul_ne_top hA₀ he))) (Or.inr enorm_ne_top)
  have hBound := le_of_tendsto_of_tendsto h₁.enorm h₂ hCore
  have H := hBound.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hEnergy r)) le_rfl) le_rfl)
  have hFin : A₀ * (R * ‖r.toEnergy‖ₑ) * spatialMacroCoefficientGradient r * Q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hA₀ (ENNReal.mul_ne_top hR enorm_ne_top)) hg) enorm_ne_top
  simpa only [ENNReal.toReal_mul, toReal_enorm, phaseCollisionNorm, D₀, Q, z₀, id_eq,
    mul_assoc] using
    ENNReal.toReal_mono hFin H

end KineticTheory.Boltzmann.AMUXY.JFA
