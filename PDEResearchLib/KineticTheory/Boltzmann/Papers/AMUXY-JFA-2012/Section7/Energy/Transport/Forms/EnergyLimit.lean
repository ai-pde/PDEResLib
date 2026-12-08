import PDEResearchLib.Toolkit.PDE.WeakSolutions.EnergyIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Taking the limit in the scalar energy balance

This file proves an abstract passage to the limit in regularized energy identities, in a Gelfand
triple `V ⊂ H ⊂ V'`. Suppose the regularizations `A_n u` satisfy the Toolkit's `MemW` time
regularity, with derivative `F ∘ A'_n - S_n u`, where the extra transport term `S_n` vanishes on the
diagonal. Suppose also that the regularizations converge strongly with uniform bounds. Then the
limit satisfies `‖u(t)‖² = ‖u₀‖² + 2 ∫₀ᵗ F(u)`.

## Main result

* `energy_eq_of_regularized_memW`.

## Proof outline

For each `n`, the Toolkit energy identity for `MemW` curves gives
`‖A_n u(t)‖² = ‖A^H_n u₀‖² + 2 ∫₀ᵗ (F(A'_n A_n u) - S_n u(A_n u))`. The transport term vanishes by
`hS`. As `n → ∞` the left side converges for a.e. `t` by strong convergence. The source term
converges by `tendsto_source_pairing_intervalIntegral`, using the uniform bound `hFBound` and
dominated convergence in time.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

section Pairing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} {u : ℝ → V} {F : ℝ → StrongDual ℝ V}

/-- Strong convergence and a common operator bound suffice to pass to the limit in the regularized
source pairing `∫₀ᵗ F(A_n u)` on every time subinterval, by dominated convergence. -/
private theorem tendsto_source_pairing_intervalIntegral (A : ℕ → V →L[ℝ] V) {C : ℝ}
    (hA : ∀ n x, ‖A n x‖ ≤ C * ‖x‖)
    (hLim : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 x))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun n => ∫ τ in 0..t, F τ (A n (u τ))) atTop
      (𝓝 (∫ τ in 0..t, F τ (u τ))) := by
  let μ := volume.restrict (Ioc 0 t)
  have hμ : μ ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioo_right ht.2) le_rfl
  have hU := hu.mono_measure hμ
  have hFs := hF.mono_measure hμ
  simp only [intervalIntegral.integral_of_le ht.1.le]
  refine tendsto_integral_of_dominated_convergence
    (fun τ => C * (‖F τ‖ * ‖u τ‖)) (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
      hFs.1 ((A n).comp_memLp' hU).1
  · exact ((hFs.norm.integrable_mul hU.norm)).const_mul C
  · exact ae_of_all _ fun τ => ((F τ).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hA n (u τ)) (norm_nonneg _)).trans_eq (by ring))
  · exact ae_of_all _ fun τ => (F τ).continuous.continuousAt.tendsto.comp (hLim (u τ))

end Pairing

section Energy

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {u : ℝ → V} {F : ℝ → StrongDual ℝ V}

/-- A limit of regularized scalar energy identities. The regularized derivative may contain any
transport term with zero diagonal. All time regularity is supplied by the Toolkit's Gelfand triple.
The Toolkit energy identity for `MemW` curves gives the identity for each regularization. The
transport term drops out on the diagonal. The left side converges by strong convergence, and the
source side by `tendsto_source_pairing_intervalIntegral`. -/
theorem energy_eq_of_regularized_memW (G : GelfandTriple V H) (hT : 0 < T)
    (Au Af : ℕ → V →L[ℝ] V) (AH : ℕ → H →L[ℝ] H)
    (S : ℕ → V →L[ℝ] StrongDual ℝ V) (u₀ : H) {C : ℝ}
    (hFBound : ∀ n x, ‖Af n (Au n x)‖ ≤ C * ‖x‖)
    (hFA : ∀ x, Tendsto (fun n => Af n (Au n x)) atTop (𝓝 x))
    (hAu : ∀ x, Tendsto (fun n => Au n x) atTop (𝓝 x))
    (hAH : Tendsto (fun n => AH n u₀) atTop (𝓝 u₀))
    (hS : ∀ n x, S n x (Au n x) = 0)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hw : ∀ n, G.MemW 0 T 2 2 (fun t => Au n (u t))
      (fun t => (F t).comp (Af n) - S n (u t)))
    (hInit : ∀ n, G.continuousRep 0 T (fun t => Au n (u t)) 0 = AH n u₀) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖G.ι (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  haveI : (2 : ℝ≥0∞).HolderConjugate 2 := by infer_instance
  have hAE := ae_all_iff.2 fun n => (hw n).continuousRep_ae_eq hT
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hAE] with t ht hRep
  have he (n : ℕ) : ‖G.ι (Au n (u t))‖ ^ 2 =
      ‖AH n u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (Af n (Au n (u τ))) := by
    have h := (hw n).norm_continuousRep_sq_eq hT ⟨le_rfl, hT.le⟩ (Ioo_subset_Icc_self ht)
    rw [hInit n, hRep n] at h
    simpa only [sub_apply, ContinuousLinearMap.comp_apply, hS, sub_zero] using h
  have hz := tendsto_source_pairing_intervalIntegral (fun n => (Af n).comp (Au n))
    hFBound hFA hu hF ht
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hR := (hAH.norm.pow 2).add (hc.mul hz)
  have hL := ((G.ι.continuous.continuousAt.tendsto.comp (hAu (u t))).norm.pow 2)
  exact tendsto_nhds_unique hL ((funext he).symm ▸ hR)

end Energy

end KineticTheory.Boltzmann.AMUXY.JFA
