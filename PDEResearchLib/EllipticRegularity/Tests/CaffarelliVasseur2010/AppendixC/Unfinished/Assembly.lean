import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixC.Unfinished.AppCWeak

/-!
# Appendix C (unfinished, parked): assembly of the existence proof

The proof of `appendixC` from the helper lemmas of `AppCApprox`, `AppCWeak`, `AppCLimit` (route (b′)
on `ℝᴺ`: smooth divergence-free drift approximation, Galerkin for the regularized problem, limit
passage with tightness). The helpers still contain `sorry`s. Parked by user decision; the main file
`AppendixC/AppendixC.lean` states `appendixC` with a single `sorry`.
-/
open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

variable (N) in
/-- `appendixC` assembled from the (unfinished) helper lemmas. -/
theorem appendixC_assembly (hN : 0 < N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (θ₀ : E → ℝ) (v : ℝ → E → E), Measurable θ₀ → MemLp θ₀ 2 →
      Measurable (Function.uncurry v) →
      (∀ T : ℝ, 0 < T →
        IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ)) →
      (∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ q in Set.Ioi 0 ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0) →
      ∃ θ : ℝ → E → ℝ, θ 0 = θ₀ ∧ (∀ T : ℝ, 0 < T → IsWeakSolution θ v θ₀ T) ∧
        LevelSetEnergy c θ ∧ LevelSetEnergy c (fun t x => -θ t x) ∧
        ∀ (x₀ : E) (a b R : ℝ), 0 < a → a < b → 0 < R →
          LocalEnergyDrift (fun t x => θ t (x₀ + x)) (fun t x => v t (x₀ + x)) a b R ∧
          LocalEnergyDrift (fun t x => -θ t (x₀ + x)) (fun t x => v t (x₀ + x)) a b R := by
  obtain ⟨c, hc, happrox⟩ := AppC.exists_approx N hN
  refine ⟨c, hc, fun θ₀ v hθ₀ hθ₀2 hv hL2 hdiv => ?_⟩
  obtain ⟨w, hw, hwv⟩ := AppC.exists_smoothDrift_approx hv hL2 hdiv
  choose θ hθ using fun n => happrox (w n) θ₀ (hw n) hθ₀ hθ₀2
  obtain ⟨s, Θ, hs, hΘ, hΘ0, hconv⟩ :=
    AppC.exists_limit hc hθ₀ hθ₀2 hv hL2 hw hwv hθ
  -- the extracted sequence `θₖ = θ (s k)`, `wₖ = w (s k)`
  have hA : ∀ k, AppC.IsApprox c (θ (s k)) (w (s k)) θ₀ := fun k => hθ (s k)
  have hwv' : ∀ T : ℝ, 0 < T → Tendsto (fun k => ∫⁻ q in Set.Icc 0 T ×ˢ Set.univ,
      ‖w (s k) q.1 q.2 - v q.1 q.2‖ₑ ^ 2) atTop (𝓝 0) := fun T hT =>
    (hwv T hT).comp hs.tendsto_atTop
  have hmeas : ∀ k, Measurable (Function.uncurry (θ (s k))) := fun k => (hA k).meas
  have hmeas' : ∀ k, Measurable (Function.uncurry fun t x => -θ (s k) t x) :=
    fun k => (hA k).meas.neg
  have h0 : ∀ k, θ (s k) 0 = Θ 0 := fun k => (hA k).init.trans hΘ0.symm
  have h0' : ∀ k, (fun x => -θ (s k) 0 x) = fun x => -Θ 0 x := fun k => by rw [h0 k]
  have hΘ02 : MemLp (Θ 0) 2 := hΘ0 ▸ hθ₀2
  have hnn : ∀ k, (fun t x => -(fun t x => -θ (s k) t x) t x) = θ (s k) := fun k => by
    simp only [neg_neg]
  -- level-set inequalities in the limit
  have hE : LevelSetEnergy c Θ :=
    AppC.levelSetEnergy_of_converges hc.le hmeas h0 hΘ02 (fun k => (hA k).energy)
      (fun k t₂ ht₂ => (hA k).energy_neg 0 le_rfl 0 le_rfl t₂ ht₂) hconv
  have hE' : LevelSetEnergy c (fun t x => -Θ t x) := by
    refine AppC.levelSetEnergy_of_converges hc.le hmeas' h0' hΘ02.neg
      (fun k => (hA k).energy_neg) (fun k t₂ ht₂ => ?_) hconv.neg
    rw [hnn k]
    exact (hA k).energy 0 le_rfl 0 le_rfl t₂ ht₂
  refine ⟨Θ, hΘ0, fun T hT => ?_, hE, hE', fun x₀ a b R ha hab hR => ⟨?_, ?_⟩⟩
  · -- the weak formulation
    refine AppC.isWeakSolution_of hc hΘ hΘ0 hθ₀2 hv hL2 hdiv hE hE' hT ?_
    refine AppC.weakIdentity_of_converges hT hmeas hΘ hθ₀2 (fun k t ht => ?_) (fun k => hw (s k))
      hv hL2 hwv' hconv (fun k => ((hA k).weak T hT).2.2.2.2.2.2.2)
    rw [← (hA k).init]
    exact AppC.lintegral_sq_le_of_energy ((hmeas k).comp measurable_prodMk_left)
      ((hA k).energy 0 le_rfl 0 le_rfl t ht) ((hA k).energy_neg 0 le_rfl 0 le_rfl t ht)
  · exact AppC.localEnergyDrift_of_converges hN hc hmeas hΘ
      (fun k => AppC.levelSetEnergy_of_forall (hA k).energy)
      (fun k => AppC.levelSetEnergy_of_forall (hA k).energy_neg) h0 hΘ02 hv hwv' hconv ha hab hR
      (fun k => ((hA k).localEnergy x₀ a b R ha hab hR).1)
  · refine AppC.localEnergyDrift_of_converges hN hc hmeas' (Θ := fun t x => -Θ t x) hΘ.neg
      (fun k => AppC.levelSetEnergy_of_forall (hA k).energy_neg) (fun k => ?_) h0' hΘ02.neg hv
      hwv' hconv.neg ha hab hR (fun k => ((hA k).localEnergy x₀ a b R ha hab hR).2)
    rw [hnn k]
    exact AppC.levelSetEnergy_of_forall (hA k).energy

end CaffarelliVasseur2010
