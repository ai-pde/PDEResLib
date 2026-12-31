import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.EnergyIdentity
import PDEResLib.KineticTheory.Transport.WeakSolutions.Renormalization.Transport
import PDEResLib.Toolkit.PDE.LinearEvolution.Positivity.ChainRule

/-! # The renormalized energy inequality without potential

For a renormalizing function `β` and a weak solution of `∂ₜf + v·∇ₓf = F` with
`F ∈ L²(0, T; W')`, `Φ(f(t)) ≤ Φ(f₀) + ∫₀ᵗ ⟨F, β'(f)⟩` for a.e. `t`, where `Φ(g) = ∫ β(g)`, provided
`w ↦ β'(w)` acts on `W` (`TransportEnergySpace.RenormalizedDerivative`).

Only the inequality is proved: the Gelfand-triple chain rule available for a convex functional is
the subgradient inequality `GelfandTriple.MemW.le_add_two_mul_integral_of_subgradient`.

## Main results

* `TransportEnergySpace.IsWeakSolution.ae_integralL2_le`: the inequality above.

## Proof outline

The regularization `A_n f` lies in `W¹'²(0, T; W, W')` with derivative `F ∘ A_n - [v·∇ₓ, A_n] f`.
The subgradient inequality for `2Φ` with `N = β'` and the transport cancellation
`⟪[v·∇ₓ, A_n] f, β'(A_n f)⟫ = 0` give the inequality for `A_n f`; let `n → ∞`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- Source pairings converge along nonlinear sandwiches: if `A_n → id` strongly with a common bound
and `N` is continuous with linear growth, then `∫₀ᵗ F(A_n N A_n u) → ∫₀ᵗ F(N u)`. -/
theorem tendsto_intervalIntegral_apply_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → V →L[ℝ] V) {C : ℝ} (hA : ∀ n x, ‖A n x‖ ≤ C * ‖x‖)
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 x)) {N : V → V} (hN : Continuous N) {K : ℝ}
    (hNK : ∀ x, ‖N x‖ ≤ K * ‖x‖) {T t : ℝ} {u : ℝ → V} {F : ℝ → StrongDual ℝ V}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (ht : t ∈ Ioo 0 T) :
    Tendsto (fun n ↦ ∫ τ in 0..t, F τ (A n (N (A n (u τ))))) atTop
      (𝓝 (∫ τ in 0..t, F τ (N (u τ)))) := by
  have hμ : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioo_right ht.2) le_rfl
  have hU := hu.mono_measure hμ
  have hFs := hF.mono_measure hμ
  have hA' (n : ℕ) (x : V) : ‖A n x‖ ≤ max C 0 * ‖x‖ :=
    (hA n x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hN' (x : V) : ‖N x‖ ≤ max K 0 * ‖x‖ :=
    (hNK x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hP (x : V) : Tendsto (fun n ↦ A n (N (A n x))) atTop (𝓝 (N x)) := by
    have h₁ : Tendsto (fun n ↦ ‖N (A n x) - N x‖) atTop (𝓝 0) := by
      simpa using (((hN.tendsto x).comp (hlim x)).sub_const (N x)).norm
    have h₂ : Tendsto (fun n ↦ A n (N (A n x) - N x)) atTop (𝓝 0) := by
      have h := h₁.const_mul (max C 0)
      rw [mul_zero] at h
      exact squeeze_zero_norm (fun n ↦ hA' n _) h
    simpa using h₂.add (hlim (N x))
  simp only [intervalIntegral.integral_of_le ht.1.le]
  refine tendsto_integral_of_dominated_convergence
    (fun τ ↦ max C 0 ^ 2 * max K 0 * (‖F τ‖ * ‖u τ‖)) (fun n ↦ ?_)
    ((hFs.norm.integrable_mul hU.norm).const_mul _) (fun n ↦ ae_of_all _ fun τ ↦ ?_)
    (ae_of_all _ fun τ ↦ (F τ).continuous.continuousAt.tendsto.comp (hP (u τ)))
  · have hc : Continuous (fun x : V ↦ A n (N (A n x))) :=
      (A n).continuous.comp (hN.comp (A n).continuous)
    exact (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
      hFs.aestronglyMeasurable (hc.comp_aestronglyMeasurable hU.aestronglyMeasurable)
  · refine ((F τ).le_opNorm _).trans ?_
    calc ‖F τ‖ * ‖A n (N (A n (u τ)))‖
        ≤ ‖F τ‖ * (max C 0 * (max K 0 * (max C 0 * ‖u τ‖))) := by
          refine mul_le_mul_of_nonneg_left ((hA' n _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left ((hN' _).trans
            (mul_le_mul_of_nonneg_left (hA' n _) (le_max_right _ _))) (le_max_right _ _)
      _ = _ := by ring

namespace TransportEnergySpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- An operator on `W` realizing the superposition `w ↦ β'(w)` through the pivot embedding. -/
structure RenormalizedDerivative (E : TransportEnergySpace d W) (R : RenormalizingFunction) where
  /-- The operator `w ↦ β'(w)` on `W`. -/
  op : W → W
  /-- The operator is continuous on `W`. -/
  continuous_op : Continuous op
  /-- A linear growth constant of `op`. -/
  opConst : ℝ
  /-- The operator has linear growth. -/
  norm_op_le : ∀ w, ‖op w‖ ≤ opConst * ‖w‖
  /-- In `L²`, the operator is the composition with `β'`. -/
  toL2_op : ∀ w, E.toL2 (op w) = R.compL2 (E.toL2 w)

variable (E : TransportEnergySpace d W) {R : RenormalizingFunction}

/-- **Renormalized energy inequality**: a weak solution of `∂ₜf + v·∇ₓf = F` satisfies
`∫ β(f(t)) ≤ ∫ β(f₀) + ∫₀ᵗ ⟨F, β'(f)⟩` for a.e. `t ∈ (0, T)`. -/
theorem IsWeakSolution.ae_integralL2_le (N : E.RenormalizedDerivative R) {T : ℝ} {u₀ : L²}
    {u : ℝ → W} {F : ℝ → StrongDual ℝ W} (hT : 0 < T) (hEq : E.IsWeakSolution T 0 F u₀ u)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      R.integralL2 (E.toL2 (u t)) ≤ R.integralL2 u₀ + ∫ τ in 0..t, F τ (N.op (u τ)) := by
  let μ := volume.restrict (Ioo 0 T)
  let G := E.toGelfandTriple
  let A := E.regularize
  let B := E.regularizeL2
  let S := fun n ↦ (E.commutatorL2 n).comp E.toL2
  let D (n : ℕ) (t : ℝ) := (F t).comp (A n) - G.j (S n (u t))
  have hD (n : ℕ) : MemLp (D n) 2 μ :=
    (((ContinuousLinearMap.compL ℝ W W ℝ).flip (A n)).comp_memLp' hF).sub
      ((G.j.comp (S n)).comp_memLp' hu)
  have hTest (n : ℕ) (φ : phaseTestFunctions d) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) :
      -∫ t in Ioo 0 T, G.jι (A n (u t)) (E.ofTest φ) * deriv η t =
        η 0 * ⟪B n u₀, E.toL2 (E.ofTest φ)⟫ +
          ∫ t in Ioo 0 T, D n t (E.ofTest φ) * η t := by
    have h := hEq (E.regularizeTest n φ) η hη hc hEnd
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, ← inner_phaseTestL2,
      integral_mul_transportDeriv, ← E.toL2_ofTest, ← E.regularize_ofTest] at h
    have hU (t : ℝ) : ⟪E.toL2 (u t), E.toL2 (A n (E.ofTest φ))⟫ =
        G.jι (A n (u t)) (E.ofTest φ) := by
      rw [GelfandTriple.jι_apply, E.toGelfandTriple_ι, E.toL2_regularize, E.toL2_regularize,
        E.inner_regularizeL2]
    have h₀ : ⟪u₀, E.toL2 (A n (E.ofTest φ))⟫ = ⟪B n u₀, E.toL2 (E.ofTest φ)⟫ := by
      rw [E.toL2_regularize, E.inner_regularizeL2]
    have hS (t : ℝ) : F t (A n (E.ofTest φ)) +
        ⟪E.toL2 (u t), E.toL2 (E.ofTest (phaseTestTransport (E.regularizeTest n φ)))⟫ =
        D n t (E.ofTest φ) := by
      rw [E.toL2_ofTest, E.phaseTestL2_transport_regularizeTest, ← neg_neg ⟪E.toL2 (u t), _⟫,
        ← E.inner_commutatorL2]
      simp [D, S, G, E.toL2_ofTest, sub_eq_add_neg]
    simp only [A] at hU h₀ hS
    simpa only [hU, h₀, hS] using h
  have hW (n : ℕ) : G.MemW 0 T 2 2 (fun t ↦ A n (u t)) (D n) := by
    refine G.memW_of_forall_hasWeakLineDeriv_apply (E.denseRange_ofTest.mono Submodule.subset_span)
      one_le_two one_le_two ((A n).comp_memLp' hu) (hD n) ?_
    rintro _ ⟨φ, rfl⟩
    have hq := ((ContinuousLinearMap.apply ℝ ℝ (E.ofTest φ)).comp
      (G.jι.comp (A n))).comp_memLp' hu
    have hl := (ContinuousLinearMap.apply ℝ ℝ (E.ofTest φ)).comp_memLp' (hD n)
    have hq' : IntegrableOn (fun t ↦ G.jι (A n (u t)) (E.ofTest φ)) (Ioo 0 T) :=
      hq.integrable one_le_two
    have hl' : IntegrableOn (fun t ↦ D n t (E.ofTest φ)) (Ioo 0 T) := hl.integrable one_le_two
    exact GelfandTriple.hasWeakLineDeriv_of_forall_compact hq'.locallyIntegrableOn
      hl'.locallyIntegrableOn (hTest n φ)
  obtain ⟨ũ, hũc, hũ, hũ₀, _⟩ := hEq.exists_continuousOn_energy_eq E hT hu hF
  have hTrace (n : ℕ) : EqOn (B n ∘ ũ) (G.continuousRep 0 T (fun t ↦ A n (u t))) (Icc 0 T) := by
    refine (G.eqOn_continuousRep hT.ne ((B n).continuous.comp_continuousOn hũc) ?_).symm
    filter_upwards [hũ] with t ht
    change B n (ũ t) = E.toL2 (A n (u t))
    rw [ht, E.toL2_regularize]
  have hReg (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      R.integralL2 (B n (ũ t)) ≤ R.integralL2 (B n u₀) +
        ∫ τ in 0..t, F τ (A n (N.op (A n (u τ)))) := by
    have h := (hW n).le_add_two_mul_integral_of_subgradient hT
      (Φ := fun y : L² ↦ 2 * R.integralL2 y) (continuous_const.mul R.continuous_integralL2)
      N.continuous_op N.norm_op_le
      (fun v y ↦ by
        rw [E.toGelfandTriple_ι, N.toL2_op]
        linarith [R.integralL2_add_inner_le (E.toL2 v) y])
      ht
    rw [← hTrace n ht, ← hTrace n ⟨le_rfl, hT.le⟩] at h
    have hWork (τ : ℝ) : D n τ (N.op (A n (u τ))) = F τ (A n (N.op (A n (u τ)))) := by
      unfold D
      rw [sub_apply, GelfandTriple.j_apply, E.toGelfandTriple_ι, N.toL2_op, E.toL2_regularize]
      exact sub_eq_self.mpr (E.inner_commutatorL2_compL2_regularizeL2 R n (E.toL2 (u τ)))
    simp only [Function.comp_apply, hũ₀, hWork] at h
    linarith
  obtain ⟨C, hC⟩ := E.norm_regularize_le
  filter_upwards [hũ, ae_restrict_mem measurableSet_Ioo] with t ht hti
  have hLim (f : L²) : Tendsto (fun n ↦ R.integralL2 (B n f)) atTop (𝓝 (R.integralL2 f)) :=
    (R.continuous_integralL2.tendsto f).comp (E.tendsto_regularizeL2 f)
  rw [← ht]
  exact le_of_tendsto_of_tendsto' (hLim (ũ t)) ((hLim u₀).add
    (tendsto_intervalIntegral_apply_comp A hC E.tendsto_regularize N.continuous_op N.norm_op_le
      hu hF hti)) (fun n ↦ hReg n t (Ioo_subset_Icc_self hti))

end TransportEnergySpace

end KineticTheory
