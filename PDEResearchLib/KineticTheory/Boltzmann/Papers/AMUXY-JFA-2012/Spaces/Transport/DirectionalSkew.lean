import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Segment
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Translation

/-! # Cancellation of a spatial derivative with a velocity multiplier

The energy estimates of [AMUXY12] use that transport is skew: `(v · ∇_x g, g)_{L²} = 0`. In weighted
spaces the multiplier `W^{2(ℓ-|β|)} v_i` depends only on `v` and is therefore invariant under
translations in `x`. This file proves the underlying identity for an `L²` function `f` with weak
derivative `g = ∂_d f` in a direction `d` and a multiplier `b` invariant along `d`:
`∫ b f ∂_d f = 0`.

## Main results

* `integral_mul_directionalDerivative_eq_zero`: `∫ (b f) g = 0` when `g` is the weak derivative of
  `f` along `d`, `f, g, b f ∈ L²` and `b(z + t d) = b(z)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Directional skew symmetry with a multiplier invariant under translations in
the differentiated direction. The weak derivative and both factors use only L².
Formally `∫ b f ∂_d f = ½ ∫ b ∂_d (f²) = 0`. -/
theorem integral_mul_directionalDerivative_eq_zero {f g b : Phase → ℝ} {d : Phase}
    (hd : HasWeakLineDeriv volume ⊤ f d g) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hb : MemLp (b * f) 2 volume)
    (hInv : ∀ z (t : ℝ), b (z + t • d) = b z) :
    ∫ z, (b z * f z) * g z = 0 := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let Q (r : ℝ) (z : Phase) := r⁻¹ * (f (z + r • d) - f z)
  have ht (n : ℕ) : t n ≠ 0 := ne_of_gt (by dsimp [t]; positivity)
  have hq (r : ℝ) : MemLp (Q r) 2 volume := by
    have hs : MemLp (fun z => f (z + r • d)) 2 volume :=
      hf.comp_measurePreserving (measurePreserving_add_right volume (r • d))
    exact (hs.sub hf).const_mul _
  have hl : Tendsto (fun r : ℝ => eLpNorm (Q r - g) 2 volume) (𝓝[≠] 0) (𝓝 0) := by
    have hgp : MemLp g 2 (volume.restrict (⊤ : Opens Phase)) := by simpa using hg
    change Tendsto (fun r : ℝ => eLpNorm (fun z => Q r z - g z) 2 volume) (𝓝[≠] 0) (𝓝 0)
    simpa only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul, Q] using
      hd.tendsto_eLpNorm_slope_sub (by norm_num) (by norm_num) hgp
        (A := Set.univ) (δ := 1) (by norm_num) (by simp)
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall fun n => ht n⟩
  have hnt : Tendsto (fun n => -t n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht0.neg, Eventually.of_forall fun n => by
      simpa using ht n⟩
  have hc (r : ℝ) :
      (∫ z, (b z * f z) * Q r z) = -(∫ z, (b z * f z) * Q (-r) z) := by
    let P (z : Phase) := (b z * f z) * f z
    let R (r : ℝ) (z : Phase) := (b z * f z) * f (z + r • d)
    have hP : Integrable P volume := hb.integrable_mul hf
    have hR (r : ℝ) : Integrable (R r) volume :=
      hb.integrable_mul (hf.comp_measurePreserving (measurePreserving_add_right volume (r • d)))
    have he (r : ℝ) : (∫ z, (b z * f z) * Q r z) = r⁻¹ * ((∫ z, R r z) - ∫ z, P z) := by
      calc
        _ = ∫ z, r⁻¹ * (R r z - P z) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => by dsimp [Q, R, P]; ring
        _ = _ := by rw [integral_const_mul, integral_sub (hR r) hP]
    have hs : (∫ z, R (-r) z) = ∫ z, R r z := by
      rw [← integral_add_right_eq_self (R (-r)) (r • d)]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only [R]
        rw [hInv, neg_smul, add_neg_cancel_right]
        ring
    rw [he, he, hs, inv_neg, neg_mul, neg_neg]
  have hpos := L2Convergence.tendsto_integral_mul
    (fun _ => hb) (fun n => hq (t n)) hb hg
    (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
    (hl.comp ht')
  have hneg := L2Convergence.tendsto_integral_mul
    (fun _ => hb) (fun n => hq (-t n)) hb hg
    (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
    (hl.comp hnt)
  have h := tendsto_nhds_unique hpos (hneg.neg.congr fun n => (hc (t n)).symm)
  change (∫ z, (b z * f z) * g z) = -(∫ z, (b z * f z) * g z) at h
  linarith

end KineticTheory.Boltzmann.AMUXY.JFA
