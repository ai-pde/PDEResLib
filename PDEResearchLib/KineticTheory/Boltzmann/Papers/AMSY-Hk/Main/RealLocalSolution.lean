import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.GlobalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.EquivalenceProof
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-! # The real solution class against the complex one

The main statements use real perturbations and the weak formulation of [11]. The proofs construct
complex fields with the mode-wise weak formulation; the two solution classes agree by the
equivalence of the weak formulations (`isWeakSolution_iff_isPaperWeakSolution`).
-/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- A real path is a solution in the class of Theorem 1.1 exactly when its complex fields are,
above the weight `9 / 2`. -/
theorem isRealLocalSolution_iff {K : CollisionKernel 3} {s γ T δ : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    {f₀ : RealPhaseSobolev 0 m₀ k} {f : ℝ → RealPhaseSobolev 0 m₀ k}
    (hK : AMSYKernel K s γ) (hk : 9 / 2 < k) :
    IsRealLocalSolution K s γ T δ f₀ f ↔
      IsLocalSolution K s γ T δ (RealPhaseSobolev.toComplex f₀)
        fun t => RealPhaseSobolev.toComplex (f t) := by
  have hw := isWeakSolution_iff_isPaperWeakSolution (T := T)
    (f := fun t => RealPhaseSobolev.toComplex (f t)) hK hk (RealPhaseSobolev.isReal_toComplex f₀)
  have hb : eLpNorm f ⊤ (volume.restrict (Ioo 0 T)) =
      eLpNorm (fun t => RealPhaseSobolev.toComplex (f t)) ⊤ (volume.restrict (Ioo 0 T)) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun t => (RealPhaseSobolev.norm_toComplex (f t)).symm)
  constructor
  · intro h
    exact ⟨hw.2 h.weak, h.nonnegative, hb ▸ h.bounded, h.dissipative⟩
  · intro h
    exact ⟨hw.1 h.weak, h.nonnegative, hb.symm ▸ h.bounded, h.dissipative⟩

/-- The real statement of Theorem 1.2 from the complex one: the complex solution is real almost
everywhere in time, and a real representative is a solution of the same class. -/
theorem globalStabilityDecay_of_complex {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0}
    (hK : AMSYKernel K s γ) (h : ComplexGlobalStabilityDecay K s γ m₀) :
    GlobalStabilityDecay K s γ m₀ := by
  obtain ⟨k₀, h⟩ := h
  refine ⟨max k₀ 5, fun k hk => ?_⟩
  have hk5 : 9 / 2 < k := by linarith [le_of_max_le_right hk]
  obtain ⟨ε₀, hε₀, rate, hrate, c, hc, δ₁, hδ₁, hG⟩ := h k (le_of_max_le_left hk)
  refine ⟨ε₀, hε₀, rate, hrate, c, hc, δ₁, hδ₁, fun f₀ hp hz hn => ?_⟩
  obtain ⟨f, hf, hdec, hU⟩ := hG (RealPhaseSobolev.toComplex f₀)
    (RealPhaseSobolev.isReal_toComplex f₀) hp hz (by rwa [RealPhaseSobolev.norm_toComplex])
  have hreal : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), (f t).IsReal := by
    have hI : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo 0 ((n : ℝ) + 1) := by
      ext t
      simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun ht => ⟨⌈t⌉₊, ht, by linarith [Nat.le_ceil t]⟩, fun ⟨_, ht, _⟩ => ht⟩
    rw [hI, ae_restrict_iUnion_iff]
    exact fun n => (hf _ (by positivity)).weak.2.1
  obtain ⟨f', hf'⟩ := RealPhaseSobolev.exists_ae_eq_toComplex hreal
  have hsub (T : ℝ) :
      (fun t => RealPhaseSobolev.toComplex (f' t)) =ᵐ[volume.restrict (Ioo 0 T)] f :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf'
  refine ⟨f', fun T hT => (isRealLocalSolution_iff hK hk5).2 ((hf T hT).congr_ae (hsub T).symm),
    ?_, fun g hg => ?_⟩
  · filter_upwards [hdec, hf'] with t ht he
    rw [← RealPhaseSobolev.norm_toComplex, he]
    simpa only [RealPhaseSobolev.norm_toComplex] using ht
  · filter_upwards [hU _ fun T hT => (isRealLocalSolution_iff hK hk5).1 (hg T hT), hf']
      with t h₁ h₂
    exact RealPhaseSobolev.toComplex_injective (h₁.trans h₂.symm)

end KineticTheory.Boltzmann.AMSY
