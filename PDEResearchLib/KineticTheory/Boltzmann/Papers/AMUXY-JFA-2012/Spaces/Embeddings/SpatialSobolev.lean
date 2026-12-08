import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Norm
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.SpaceReal
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegerOrder
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzLocal
import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments

/-! # The whole-space Sobolev bound in the spatial variable

The embedding `H²(ℝ³) ⊂ L^∞(ℝ³)` in the spatial variable is used throughout Section 4 of [AMUXY12]
(Lemma 4.2 and the `L^∞_x` factors in Propositions 4.3 and 4.6) and in Section 6. This file states
it
for the Toolkit Sobolev spaces `WkpSpace` and in coordinates: if a function `g` has weak coordinate
derivatives `D j t = ∂_{t₁} ⋯ ∂_{t_j} g` in `L²` for `j ≤ 2`, then
`|g(x)|² ≤ C ∑_{j ≤ 2} ∑_t ‖D j t‖²_{L²}` at every point of continuity.

## Main results

* `exists_eLpNorm_top_le_spatialH2_real`: `‖u‖_{L^∞} ≤ C ‖u‖_{H²}` on `ℝ³`.
* `exists_spatialSobolev_of_partials`: the `H^k` element defined by a family of weak partials, with
  its norm given by the partials.
* `exists_pointwise_sq_le_spatialPartials`: the pointwise inequality for continuous `g`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Spatial Sobolev embedding used in AMUXY JFA (2012), Lemmas 4.2 and 6.1.
The norm is the Toolkit whole-space weak Sobolev norm. This is the complex-valued version, obtained
from the Bessel potential space `H²(ℝ³)` and the embedding `H^s ⊂ L^∞` for `s > 3/2`. -/
private theorem exists_eLpNorm_top_le_spatialH2_complex :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : WkpSpace (volume : Measure V) ⊤ 2 2 ℂ,
      eLpNorm (u : V → ℂ) ⊤ volume ≤ C * ‖u‖ₑ := by
  let c := sobolevEmbeddingConst V 2
  have hd : (Module.finrank ℝ V : ℝ) < 2 * (2 : ℝ) := by norm_num [Vel]
  have hc : c ≠ ⊤ := (sobolevEmbeddingConst_lt_top hd).ne
  refine ⟨c * 2, ENNReal.mul_ne_top hc (by simp), fun u => ?_⟩
  let U := WkpSpace.equivBesselPotentialSpace ℂ 2 u
  have hu := BesselPotentialSpace.eLpNorm_top_le hd U
    (WkpSpace.toDistribution_equivBesselPotentialSpace u)
  have he : ⇑(u.memWkp.memLp_top.toLp u) =ᵐ[(volume : Measure V)] ⇑u :=
    u.memWkp.memLp_top.coeFn_toLp
  rw [eLpNorm_congr_ae he] at hu
  refine hu.trans ?_
  rw [mul_assoc]
  gcongr
  have hn := WkpSpace.norm_equivBesselPotentialSpace_le u
  rw [Real.sq_sqrt (by norm_num)] at hn
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ofReal_norm] using ENNReal.ofReal_le_ofReal hn

/-- Real-valued spatial Sobolev embedding, by the isometric inclusion into complex values. -/
theorem exists_eLpNorm_top_le_spatialH2_real :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : WkpSpace (volume : Measure V) ⊤ 2 2 ℝ,
      eLpNorm (u : V → ℝ) ⊤ volume ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_top_le_spatialH2_complex
  refine ⟨C, hC, fun u => ?_⟩
  let hW := u.memWkp.continuousLinearMap_comp Complex.ofRealCLM
  let w := WkpSpace.ofMemWkp hW
  have he : (w : V → ℂ) =ᵐ[volume] fun x => Complex.ofRealLI (u x) := by
    change (w : V → ℂ) =ᵐ[volume] fun x => Complex.ofRealCLM (u x)
    simpa only [Opens.coe_top, Measure.restrict_univ] using WkpSpace.coeFn_ofMemWkp hW
  have hNorm : ‖w‖ = ‖u‖ :=
    WkpSpace.norm_eq_of_ae_eq_comp Complex.ofRealLI u w
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using he)
  refine (le_of_eq ?_).trans ((h w).trans ?_)
  · apply eLpNorm_congr_norm_ae
    filter_upwards [he] with x hx
    simp only [hx, LinearIsometry.norm_map]
  · rw [← ofReal_norm, ← ofReal_norm, hNorm]

/-- A real Hilbert Sobolev norm, computed using a specified family of weak
coordinate derivatives. The identification uses uniqueness of weak derivatives. -/
theorem exists_spatialSobolev_of_partials {k : ℕ} {g : V → ℝ}
    {D : (j : ℕ) → (Fin j → Fin 3) → V → ℝ}
    (h₀ : ∀ t, D 0 t = g)
    (hD : ∀ j < k, ∀ i t, HasWeakLineDeriv volume ⊤ (D j t) (EuclideanSpace.single i 1)
      (D (j + 1) (Fin.cons i t)))
    (hLp : ∀ j ≤ k, ∀ t, MemLp (D j t) 2 volume) :
    ∃ u : WkpSpace (volume : Measure V) ⊤ 2 k ℝ, (u : V → ℝ) =ᵐ[volume] g ∧
      ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ∑ t : Fin j → Fin 3,
        (eLpNorm (D j t) 2 volume).toReal ^ 2 := by
  have hW : MemWkp volume ⊤ 2 k g := memWkp_iff_exists_partials.mpr
    ⟨D, h₀, hD, by simpa only [Opens.coe_top, Measure.restrict_univ] using hLp⟩
  let u := WkpSpace.ofMemWkp hW
  have hu : (u : V → ℝ) =ᵐ[volume] g := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using WkpSpace.coeFn_ofMemWkp hW
  have hDj (j : ℕ) (hj : j ≤ k) (t : Fin j → Fin 3) :
      (fun x => weakIteratedFDeriv volume ⊤ j g x
        (fun m => EuclideanSpace.single (t m) 1)) =ᵐ[volume.restrict (⊤ : Opens V)] D j t := by
    induction j with
    | zero => exact EventuallyEq.of_eq (by simp [weakIteratedFDeriv_zero, h₀])
    | succ j ih =>
      rw [← Fin.cons_self_tail t]
      have hw := hW.hasWeakLineDeriv_weakIteratedFDeriv_apply_single (show j < k by omega)
        (t 0) (Fin.tail t)
      exact (hw.congr_ae (ih (by omega) _) EventuallyEq.rfl).ae_eq (hD j (by omega) _ _)
  refine ⟨u, hu, ?_⟩
  rw [WkpSpace.norm_sq_eq_sum_lpNorm_apply_single]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  have he := weakIteratedFDeriv_congr_ae (j := (j : ℕ))
    (show (u : V → ℝ) =ᵐ[volume.restrict (⊤ : Opens V)] g by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu)
  have he' : (fun x => weakIteratedFDeriv volume ⊤ (j : ℕ) u x
      (fun m => EuclideanSpace.single (t m) 1)) =ᵐ[volume.restrict (⊤ : Opens V)] D j t := by
    filter_upwards [he, hDj j (Nat.le_of_lt_succ j.isLt) t] with x hx hx'
    exact (congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => V) ℝ =>
      A (fun m => EuclideanSpace.single (t m) 1)) hx).trans hx'
  rw [lpNorm_congr_ae he', Opens.coe_top, Measure.restrict_univ,
    ← toReal_eLpNorm (hLp j (Nat.le_of_lt_succ j.isLt) t).aestronglyMeasurable]

/-- The pointwise spatial Sobolev inequality on continuous fields, in coordinates.
It is used before integrating the velocity and collision-velocity variables in Lemma 4.2. -/
theorem exists_pointwise_sq_le_spatialPartials :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (D : (j : ℕ) → (Fin j → Fin 3) → V → ℝ) (g : V → ℝ), Continuous g →
        (∀ t, D 0 t = g) →
        (∀ j < 2, ∀ i t, HasWeakLineDeriv volume ⊤ (D j t) (EuclideanSpace.single i 1)
          (D (j + 1) (Fin.cons i t))) →
        (∀ j ≤ 2, ∀ t, MemLp (D j t) 2 volume) →
        ∀ x, ‖g x‖ₑ ^ 2 ≤ C * ∑ j : Fin 3, ∑ t : Fin j → Fin 3,
          eLpNorm (D j t) 2 volume ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := exists_eLpNorm_top_le_spatialH2_real
  refine ⟨C ^ 2, ENNReal.pow_ne_top hC, fun D g hg hg₀ hWeak hLp x => ?_⟩
  obtain ⟨u, hu, hnorm⟩ := exists_spatialSobolev_of_partials hg₀ hWeak hLp
  have he : ‖g x‖ₑ ≤ C * ‖u‖ₑ := by
    have hs := enorm_le_eLpNorm_top_of_continuousOn (μ := (volume : Measure V))
      (Ω := (⊤ : Opens V)) hg.continuousOn (x := x) (by simp)
    rw [Opens.coe_top, Measure.restrict_univ, ← eLpNorm_congr_ae hu] at hs
    exact hs.trans (hBound u)
  have hsq : ‖u‖ₑ ^ 2 = ∑ j : Fin 3, ∑ t : Fin j → Fin 3, eLpNorm (D j t) 2 volume ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ENNReal.toReal_pow, ENNReal.ofReal_toReal]
    exact ENNReal.pow_ne_top (hLp j (Nat.le_of_lt_succ j.isLt) t).eLpNorm_ne_top
  simpa only [mul_pow, hsq] using pow_le_pow_left' he 2

end KineticTheory.Boltzmann.AMUXY.JFA
