import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Dual.Characterization

/-!
# First-order weak partial derivatives as elements of `Lᵖ`

For `E = EuclideanSpace ℝ (Fin n)`, any measure `μ`, `Ω ⊆ E` open and a Banach space `F`, the weak
partial derivative `∂ᵢu` of `u ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, as an element of `Lᵖ(Ω; F)`: the
coordinate `Du (eᵢ)` of the weak differential `WkpSpace.derivLp 1`. It is the coordinate interface
of the Dirichlet form `∫_Ω Du · Dv = Σᵢ ⟪∂ᵢu, ∂ᵢv⟫_{L²}` and of the `H¹` norm
`‖u‖²_{H¹} = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²_{L²}`, used by divergence-form operators with coefficients
`aᵢⱼ`.

## Main definitions

* `PDEResLib.WkpSpace.partialDerivLp i hk u`: `∂ᵢu ∈ Lᵖ(Ω; F)` for `u ∈ W^{k,p}(Ω; F)`, `1 ≤ k`.
* `PDEResLib.WkpSpace.partialDerivLpₗ`: `u ↦ ∂ᵢu` as a linear map.

## Main results

* `WkpSpace.coeFn_partialDerivLp`: `∂ᵢu = weakPartialDerivSingle μ Ω i u` a.e. on `Ω`, and
  `WkpSpace.coeFn_partialDerivLp_eq_weakFDeriv`: `∂ᵢu = Du eᵢ` a.e. on `Ω`.
* Linearity (`partialDerivLp_add`, `partialDerivLp_smul`, `partialDerivLp_sub`) and
  `WkpSpace.norm_partialDerivLp_le`: `‖∂ᵢu‖_{Lᵖ} ≤ ‖u‖_{W^{k,p}}` (`1 ≤ p`).
* Values in a Hilbert space, `p = 2`: `WkpSpace.inner_derivLp_one_eq_sum`
  (`⟪Du, Dv⟫_{L²} = Σᵢ ⟪∂ᵢu, ∂ᵢv⟫_{L²}`), `WkpSpace.norm_derivLp_one_sq_eq_sum`
  (`‖Du‖²_{L²} = Σᵢ ‖∂ᵢu‖²_{L²}`) and, for `k = 1`, `WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum`
  (`‖u‖²_{H¹} = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²_{L²}`).
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

namespace WkpSpace

section Banach

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {p : ℝ≥0∞} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The **weak partial derivative** `∂ᵢu` of `u ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, as an element of
`Lᵖ(Ω; F)`: the coordinate `Du (eᵢ)` of the weak differential `derivLp 1`, with
`eᵢ = EuclideanSpace.single i 1`. It is `weakPartialDerivSingle μ Ω i u` a.e.
(`WkpSpace.coeFn_partialDerivLp`). -/
def partialDerivLp (i : Fin n) (hk : 1 ≤ k) (u : WkpSpace μ Ω p k F) : Lp F p (μ.restrict Ω) :=
  (FrobeniusMultilinear.applyCLM fun _ : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ)).compLp
    (u.derivLp 1 hk)

/-- `∂ᵢu = Du eᵢ` a.e. on `Ω`. -/
theorem coeFn_partialDerivLp_eq_weakFDeriv (i : Fin n) (hk : 1 ≤ k) (u : WkpSpace μ Ω p k F) :
    (u.partialDerivLp i hk : EuclideanSpace ℝ (Fin n) → F) =ᵐ[μ.restrict Ω]
      fun x ↦ weakFDeriv μ Ω u x (EuclideanSpace.single i 1) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp (FrobeniusMultilinear.applyCLM (F := F)
    fun _ : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ)) (u.derivLp 1 hk), coeFn_derivLp 1 hk u]
    with x h1 h2
  rw [partialDerivLp, h1, h2, FrobeniusMultilinear.applyCLM_apply,
    FrobeniusMultilinear.ofFrobenius_toFrobenius, weakFDeriv_apply]

/-- `∂ᵢu` is the weak partial derivative `weakPartialDerivSingle μ Ω i u`, a.e. on `Ω`. -/
theorem coeFn_partialDerivLp (i : Fin n) (hk : 1 ≤ k) (u : WkpSpace μ Ω p k F) :
    (u.partialDerivLp i hk : EuclideanSpace ℝ (Fin n) → F) =ᵐ[μ.restrict Ω]
      weakPartialDerivSingle μ Ω i u :=
  (u.coeFn_partialDerivLp_eq_weakFDeriv i hk).trans
    (u.memWkp.weakPartialDerivSingle_ae_eq hk i).symm

/-- If `1 ≤ k`, then `(u + v).partialDerivLp i hk` equals `u.partialDerivLp i hk +
v.partialDerivLp i hk`. -/
theorem partialDerivLp_add (i : Fin n) (hk : 1 ≤ k) (u v : WkpSpace μ Ω p k F) :
    (u + v).partialDerivLp i hk = u.partialDerivLp i hk + v.partialDerivLp i hk := by
  rw [partialDerivLp, derivLp_add]
  exact map_add (ContinuousLinearMap.compLpₗ p (μ.restrict Ω) _) _ _

/-- If `1 ≤ k`, then `(c • u).partialDerivLp i hk` equals `c • u.partialDerivLp i hk`. -/
theorem partialDerivLp_smul (i : Fin n) (hk : 1 ≤ k) (c : ℝ) (u : WkpSpace μ Ω p k F) :
    (c • u).partialDerivLp i hk = c • u.partialDerivLp i hk := by
  rw [partialDerivLp, derivLp_smul]
  exact map_smul (ContinuousLinearMap.compLpₗ p (μ.restrict Ω) _) _ _

variable (μ Ω p k F) in
/-- `u ↦ ∂ᵢu` as a linear map `W^{k,p}(Ω; F) → Lᵖ(Ω; F)`. -/
@[simps]
def partialDerivLpₗ (i : Fin n) (hk : 1 ≤ k) : WkpSpace μ Ω p k F →ₗ[ℝ] Lp F p (μ.restrict Ω) where
  toFun := partialDerivLp i hk
  map_add' := partialDerivLp_add i hk
  map_smul' := partialDerivLp_smul i hk

/-- If `1 ≤ k`, then `(u - v).partialDerivLp i hk` equals `u.partialDerivLp i hk -
v.partialDerivLp i hk`. -/
theorem partialDerivLp_sub (i : Fin n) (hk : 1 ≤ k) (u v : WkpSpace μ Ω p k F) :
    (u - v).partialDerivLp i hk = u.partialDerivLp i hk - v.partialDerivLp i hk :=
  (partialDerivLpₗ μ Ω p k F i hk).map_sub u v

/-- The partial derivative of the zero element of `W^{k,p}` is zero. -/
theorem partialDerivLp_zero (i : Fin n) (hk : 1 ≤ k) :
    (0 : WkpSpace μ Ω p k F).partialDerivLp i hk = 0 :=
  (partialDerivLpₗ μ Ω p k F i hk).map_zero

/-- `‖∂ᵢu‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}`. -/
theorem norm_partialDerivLp_le [Fact (1 ≤ p)] (i : Fin n) (hk : 1 ≤ k)
    (u : WkpSpace μ Ω p k F) : ‖u.partialDerivLp i hk‖ ≤ ‖u‖ := by
  refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
  have h := FrobeniusMultilinear.norm_applyCLM_le (F := F)
    fun _ : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ)
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (u.norm_derivLp_le 1 hk)

end Banach

section Hilbert

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `⟪Du, Dv⟫_{L²} = Σᵢ ⟪∂ᵢu, ∂ᵢv⟫_{L²}`: the Dirichlet form in coordinates. -/
theorem inner_derivLp_one_eq_sum (hk : 1 ≤ k) (u v : WkpSpace μ Ω 2 k F) :
    ⟪u.derivLp 1 hk, v.derivLp 1 hk⟫ =
      ∑ i, ⟪u.partialDerivLp i hk, v.partialDerivLp i hk⟫ := by
  rw [FrobeniusMultilinear.inner_lp_eq_sum_applyCLM (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

/-- `‖Du‖²_{L²} = Σᵢ ‖∂ᵢu‖²_{L²}`. -/
theorem norm_derivLp_one_sq_eq_sum (hk : 1 ≤ k) (u : WkpSpace μ Ω 2 k F) :
    ‖u.derivLp 1 hk‖ ^ 2 = ∑ i, ‖u.partialDerivLp i hk‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_derivLp_one_eq_sum]
  simp only [real_inner_self_eq_norm_sq]

/-- **The `H¹` norm in coordinates**: `‖u‖²_{H¹} = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²_{L²}`. -/
theorem norm_sq_eq_norm_toLp_sq_add_sum (u : WkpSpace μ Ω 2 1 F) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ∑ i, ‖u.partialDerivLp i le_rfl‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two, ← norm_derivLp_one_sq_eq_sum le_rfl]
  congr 1
  exact congrArg (· ^ 2) (norm_derivLp_zero u)

end Hilbert

end WkpSpace

end PDEResLib
