import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Endpoint
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv

/-!
# The Gagliardo–Nirenberg–Sobolev inequality on `ℝⁿ` in coordinates

On `ℝⁿ = EuclideanSpace ℝ (Fin n)` with an additive Haar measure (e.g. Lebesgue measure), papers
measure the gradient through the weak partial derivatives `∂ᵢu = weakPartialDeriv μ Ω eᵢ u`
(`Sobolev/Basic/Euclidean/PartialDeriv.lean`), for instance as `Σᵢ ‖∂ᵢu‖_{Lᵖ}`. This file states the
Gagliardo–Nirenberg–Sobolev inequalities of `Sobolev/Embeddings/SobolevInequality/Basic.lean` and
`.../SobolevInequalityEndpoint.lean` in that form. Since `‖A‖ ≤ Σᵢ ‖A eᵢ‖ ≤ n ‖A‖` for a linear map
`A` on `ℝⁿ`, the coordinate forms follow from the basis-free ones, up to a factor `n`.

## Main results

* `PDEResLib.eLpNorm_le_sum_eLpNorm_apply_single`,
  `PDEResLib.eLpNorm_le_sum_eLpNorm_apply_single'` and `PDEResLib.sum_eLpNorm_apply_single_le`,
  `PDEResLib.sum_eLpNorm_apply_single_le'`: the `Lᵖ` comparisons
  (`‖Dφ‖_p ≤ Σᵢ ‖∂ᵢφ‖_p ≤ n ‖Dφ‖_p`), from the pointwise `‖A‖ ≤ Σᵢ ‖A eᵢ‖`
  (`ContinuousLinearMap.norm_le_sum_norm_single`, in `Sobolev/Basic/Euclidean/PartialDeriv.lean`).
* `MemWkp.eLpNorm_weakIteratedFDeriv_one_le_sum`, `MemWkp.sum_eLpNorm_weakPartialDeriv_le`:
  `‖Du‖_p ≤ Σᵢ ‖∂ᵢu‖_p ≤ n ‖Du‖_p`, from `∂ᵢu = Du eᵢ` a.e.
  (`PDEResLib.MemWkp.weakPartialDeriv_single_ae_eq`).
* GNS with partial derivatives, `F` finite-dimensional:
  `PDEResLib.MemWkpZero.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_eq` (`W₀^{1,p}(Ω)`),
  `PDEResLib.MemWkp.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_eq` (`W^{1,p}(ℝⁿ)`) and
  `PDEResLib.MemWkpZero.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_le` (bounded `Ω`, `q ≤ p*`).
* `PDEResLib.eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp_sum`: a bound with `Σᵢ ‖∂ᵢv‖_r` on
  `W^{1,r}(ℝⁿ)` restricts to `C¹_c(ℝⁿ)` with `n ‖Dφ‖_r`; and
  `PDEResLib.MemWkp.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_endpoint`: the endpoint inequality
  `‖v‖_{L^{n/(n-1)}} ≤ Cₙ Σᵢ ‖∂ᵢv‖_{L¹}` on `W^{1,1}(ℝⁿ)` implies
  `‖u‖_{L^{p*}} ≤ Cₙ n γ Σᵢ ‖∂ᵢu‖_{Lᵖ}` on `W^{1,p}(ℝⁿ; F)`, `F` a Hilbert space.

## Implementation notes

On `ℝⁿ` with its Euclidean norm, the operator norm of `Du(x)` used by the basis-free statements is
the Euclidean length of the gradient `(Σᵢ |∂ᵢu(x)|²)^{1/2}` for real-valued `u`
(`FrobeniusMultilinear.norm_toFrobenius_of_fin_one`), so the basis-free statements already are the
textbook statements with `‖ |Du| ‖_{Lᵖ}`.
-/

open MeasureTheory TopologicalSpace Filter Module Finset
open scoped ENNReal NNReal

namespace PDEResLib

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### `Lᵖ` norms and partial derivatives -/

section Lp

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {p : ℝ≥0∞}

/-- `‖A‖_{Lᵖ} ≤ Σᵢ ‖A eᵢ‖_{Lᵖ}` for a family `A` of `1`-multilinear maps on `ℝⁿ` (`1 ≤ p`). -/
theorem eLpNorm_le_sum_eLpNorm_apply_single {A : α → EuclideanSpace ℝ (Fin n) [×1]→L[ℝ] F}
    (hA : AEStronglyMeasurable A ν) (hp : 1 ≤ p) :
    eLpNorm A p ν ≤ ∑ i, eLpNorm (fun x => A x fun _ => EuclideanSpace.single i 1) p ν := by
  have hm : ∀ i : Fin n, AEStronglyMeasurable
      (fun x => A x fun _ => EuclideanSpace.single i (1 : ℝ)) ν := fun i =>
    (continuous_eval_const _).comp_aestronglyMeasurable hA
  calc eLpNorm A p ν
      ≤ eLpNorm (∑ i, fun x => ‖A x fun _ => EuclideanSpace.single i (1 : ℝ)‖) p ν := by
        refine eLpNorm_mono_real hA fun x => ?_
        rw [Finset.sum_apply]
        exact norm_le_sum_norm_apply_single_fin_one (A x)
    _ ≤ ∑ i, eLpNorm (fun x => ‖A x fun _ => EuclideanSpace.single i (1 : ℝ)‖) p ν :=
        eLpNorm_sum_le hp
    _ = _ := Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hm i)

/-- `‖A‖_{Lᵖ} ≤ Σᵢ ‖A eᵢ‖_{Lᵖ}` for a family `A` of continuous linear maps on `ℝⁿ` (`1 ≤ p`), e.g.
`‖Dφ‖_p ≤ Σᵢ ‖∂ᵢφ‖_p` for a `C¹` function `φ`. -/
theorem eLpNorm_le_sum_eLpNorm_apply_single' {A : α → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hA : AEStronglyMeasurable A ν) (hp : 1 ≤ p) :
    eLpNorm A p ν ≤ ∑ i, eLpNorm (fun x => A x (EuclideanSpace.single i 1)) p ν := by
  set e := (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) F).symm
  have h := eLpNorm_le_sum_eLpNorm_apply_single (e.continuous.comp_aestronglyMeasurable hA) hp
  rw [eLpNorm_congr_norm_ae (Eventually.of_forall fun x => e.norm_map (A x))] at h
  simpa [e] using h

/-- `Σᵢ ‖A eᵢ‖_{Lᵖ} ≤ n ‖A‖_{Lᵖ}` for a family `A` of `1`-multilinear maps on `ℝⁿ`. -/
theorem sum_eLpNorm_apply_single_le (A : α → EuclideanSpace ℝ (Fin n) [×1]→L[ℝ] F) :
    ∑ i, eLpNormWithoutMeasurability (fun x => A x fun _ => EuclideanSpace.single i 1) p ν ≤
      n * eLpNormWithoutMeasurability A p ν := by
  calc ∑ i, eLpNormWithoutMeasurability (fun x => A x fun _ => EuclideanSpace.single i 1) p ν
      ≤ ∑ _i : Fin n, eLpNormWithoutMeasurability A p ν := by
        refine Finset.sum_le_sum fun i _ =>
          eLpNormWithoutMeasurability_mono_eNorm_ae (ae_of_all _ fun x => ?_)
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by
          simpa using (A x).le_opNorm fun _ => EuclideanSpace.single i (1 : ℝ))
    _ = n * eLpNormWithoutMeasurability A p ν := by simp

/-- `Σᵢ ‖A eᵢ‖_{Lᵖ} ≤ n ‖A‖_{Lᵖ}` for a family `A` of continuous linear maps on `ℝⁿ`. -/
theorem sum_eLpNorm_apply_single_le' (A : α → EuclideanSpace ℝ (Fin n) →L[ℝ] F) :
    ∑ i, eLpNorm (fun x => A x (EuclideanSpace.single i 1)) p ν ≤ n * eLpNorm A p ν := by
  calc ∑ i, eLpNorm (fun x => A x (EuclideanSpace.single i 1)) p ν
      ≤ ∑ _i : Fin n, eLpNorm A p ν := Finset.sum_le_sum fun i _ => eLpNorm_mono fun x => by
        simpa using (A x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    _ = n * eLpNorm A p ν := by simp

end Lp

/-! ### Weak partial derivatives -/

section Weak

variable [CompleteSpace F] {μ : Measure (EuclideanSpace ℝ (Fin n))}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → F}

/-- `‖Du‖_{Lᵖ(Ω)} ≤ Σᵢ ‖∂ᵢu‖_{Lᵖ(Ω)}` for `u ∈ W^{1,p}(Ω)`, `1 ≤ p`. -/
theorem MemWkp.eLpNorm_weakIteratedFDeriv_one_le_sum (hu : MemWkp μ Ω p 1 u) (hp : 1 ≤ p) :
    eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) ≤
      ∑ i, eLpNorm (weakPartialDeriv μ Ω (Pi.single i 1) u) p (μ.restrict Ω) := by
  refine (eLpNorm_le_sum_eLpNorm_apply_single
    (hu.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable hp).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ =>
    eLpNorm_congr_ae (hu.weakPartialDeriv_single_ae_eq le_rfl i).symm

/-- `Σᵢ ‖∂ᵢu‖_{L^r(Ω)} ≤ n ‖Du‖_{L^r(Ω)}` for `u ∈ W^{1,p}(Ω)` and every `r`. -/
theorem MemWkp.sum_eLpNorm_weakPartialDeriv_le (hu : MemWkp μ Ω p 1 u) (r : ℝ≥0∞) :
    ∑ i, eLpNorm (weakPartialDeriv μ Ω (Pi.single i 1) u) r (μ.restrict Ω) ≤
      n * eLpNorm (weakIteratedFDeriv μ Ω 1 u) r (μ.restrict Ω) := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae
    (hu.weakPartialDeriv_single_ae_eq le_rfl i)) ?_
  have hm := (hu.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have hD (i : Fin n) : AEStronglyMeasurable
      (fun x => weakIteratedFDeriv μ Ω 1 u x (fun _ => EuclideanSpace.single i 1)) (μ.restrict Ω) :=
    (continuous_eval_const _).comp_aestronglyMeasurable hm
  calc ∑ i, eLpNorm (fun x => weakIteratedFDeriv μ Ω 1 u x
        (fun _ => EuclideanSpace.single i 1)) r (μ.restrict Ω)
      = ∑ i, eLpNormWithoutMeasurability (fun x => weakIteratedFDeriv μ Ω 1 u x
          (fun _ => EuclideanSpace.single i 1)) r (μ.restrict Ω) :=
        Finset.sum_congr rfl fun i _ => (eLpNormWithoutMeasurability_eq (hD i)).symm
    _ ≤ _ := by
      rw [← eLpNormWithoutMeasurability_eq hm]
      exact sum_eLpNorm_apply_single_le _

end Weak

/-! ### The Gagliardo–Nirenberg–Sobolev inequality with partial derivatives -/

section SobolevInequality

variable [FiniteDimensional ℝ F] {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → F} {p p' : ℝ≥0}

/-- **Gagliardo–Nirenberg–Sobolev on `W₀^{1,p}(Ω; F)`, `Ω ⊆ ℝⁿ`, with partial derivatives**, `F`
finite-dimensional: for `1 ≤ p`, `0 < n` and `1/p' = 1/p - 1/n`,
`‖u‖_{L^{p'}(Ω)} ≤ C Σᵢ ‖∂ᵢu‖_{Lᵖ(Ω)}` for every `u ∈ W₀^{1,p}(Ω; F)`, with `C` independent of
`Ω`. -/
theorem MemWkpZero.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_eq (hu : MemWkpZero μ Ω p 1 u)
    (hp : 1 ≤ p) (hn : 0 < n) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (n : ℝ)⁻¹) :
    eLpNorm u p' (μ.restrict Ω) ≤ SNormLESNormFDerivOfEqConst F μ p *
      ∑ i, eLpNorm (weakPartialDeriv μ Ω (Pi.single i 1) u) p (μ.restrict Ω) :=
  (hu.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp (by rwa [finrank_euclideanSpace_fin])
    (by rwa [finrank_euclideanSpace_fin])).trans
    (by gcongr; exact hu.memWkp.eLpNorm_weakIteratedFDeriv_one_le_sum (by exact_mod_cast hp))

/-- **Gagliardo–Nirenberg–Sobolev on `W^{1,p}(ℝⁿ; F)` with partial derivatives**, `F`
finite-dimensional: for `1 ≤ p`, `0 < n` and `1/p' = 1/p - 1/n`,
`‖u‖_{L^{p'}} ≤ C Σᵢ ‖∂ᵢu‖_{Lᵖ}` for every `u ∈ W^{1,p}(ℝⁿ; F)`. -/
theorem MemWkp.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_eq (hu : MemWkp μ ⊤ p 1 u)
    (hp : 1 ≤ p) (hn : 0 < n) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (n : ℝ)⁻¹) :
    eLpNorm u p' μ ≤ SNormLESNormFDerivOfEqConst F μ p *
      ∑ i, eLpNorm (weakPartialDeriv μ ⊤ (Pi.single i 1) u) p μ := by
  simpa only [restrict_top_eq] using (hu.memWkpZero_top (by exact_mod_cast hp)
    ENNReal.coe_ne_top).eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_eq hp hn hp'

/-- **Poincaré–Sobolev on `W₀^{1,p}(Ω; F)`, `Ω ⊆ ℝⁿ` bounded, with partial derivatives**, `F`
finite-dimensional: for `1 ≤ p < n` and `1/p - 1/n ≤ 1/q` (`0 < q ≤ p*`),
`‖u‖_{L^q(Ω)} ≤ C Σᵢ ‖∂ᵢu‖_{Lᵖ(Ω)}` for every `u ∈ W₀^{1,p}(Ω; F)`. -/
theorem MemWkpZero.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_le (hu : MemWkpZero μ Ω p 1 u)
    {q : ℝ≥0} (hp : 1 ≤ p) (h2p : p < n) (hpq : p⁻¹ - (n : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm u q (μ.restrict Ω) ≤ eLpNormLESNormFDerivOfLeConst F μ Ω p q *
      ∑ i, eLpNorm (weakPartialDeriv μ Ω (Pi.single i 1) u) p (μ.restrict Ω) :=
  (hu.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_le hp (by rwa [finrank_euclideanSpace_fin])
    (by rwa [finrank_euclideanSpace_fin]) hΩ).trans
    (by gcongr; exact hu.memWkp.eLpNorm_weakIteratedFDeriv_one_le_sum (by exact_mod_cast hp))

end SobolevInequality

/-! ### Restriction to `C¹_c` and the endpoint inequality -/

section Endpoint

variable [CompleteSpace F] {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- **Restricting a coordinate bound on `W^{1,r}(ℝⁿ; F)` to `C¹_c(ℝⁿ; F)`**: if
`‖v‖_{L^q} ≤ C Σᵢ ‖∂ᵢv‖_{L^r}` for every `v ∈ W^{1,r}(ℝⁿ; F)`, then
`‖φ‖_{L^q} ≤ C n ‖Dφ‖_{L^r}` for every `φ ∈ C¹_c(ℝⁿ; F)`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp_sum {q r C : ℝ≥0∞}
    (h : ∀ v : EuclideanSpace ℝ (Fin n) → F, MemWkp μ ⊤ r 1 v →
      eLpNorm v q μ ≤ C * ∑ i, eLpNorm (weakPartialDeriv μ ⊤ (Pi.single i 1) v) r μ)
    {φ : EuclideanSpace ℝ (Fin n) → F} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    eLpNorm φ q μ ≤ C * n * eLpNorm (fderiv ℝ φ) r μ := by
  refine eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp (fun v hv => (h v hv).trans ?_) hφ hφc
  rw [mul_assoc]
  gcongr
  simpa only [restrict_top_eq] using hv.sum_eLpNorm_weakPartialDeriv_le r

/-- **Gagliardo–Nirenberg–Sobolev on `W^{1,p}(ℝⁿ; F)` from the endpoint inequality, with partial
derivatives**: if `‖v‖_{L^{n'}} ≤ Cₙ Σᵢ ‖∂ᵢv‖_{L¹}` for every real `v ∈ W^{1,1}(ℝⁿ)`, `n'` the
Hölder conjugate of `n`, then for `1 < p` and `1/p' = 1/p - 1/n`, every `u ∈ W^{1,p}(ℝⁿ; F)` with
values in a Hilbert space satisfies `‖u‖_{L^{p'}} ≤ Cₙ n γ Σᵢ ‖∂ᵢu‖_{Lᵖ}`, `γ = p(n-1)/(n-p)`. -/
theorem MemWkp.eLpNorm_le_sum_eLpNorm_weakPartialDeriv_of_endpoint {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {n' Cn p p' : ℝ≥0}
    (hn : NNReal.HolderConjugate n n')
    (hend : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp μ ⊤ 1 1 v →
      eLpNorm v n' μ ≤ Cn * ∑ i, eLpNorm (weakPartialDeriv μ ⊤ (Pi.single i 1) v) 1 μ)
    {u : EuclideanSpace ℝ (Fin n) → G} (hu : MemWkp μ ⊤ p 1 u) (hp : 1 < p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (n : ℝ)⁻¹) :
    eLpNorm u p' μ ≤ Cn * n * Real.toNNReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
      ∑ i, eLpNorm (weakPartialDeriv μ ⊤ (Pi.single i 1) u) p μ := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h := hu.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint (Cn := Cn * n)
    (by rwa [hfin]) (fun v hv => by
      push_cast
      rw [mul_assoc]
      refine (hend v hv).trans ?_
      gcongr
      simpa only [restrict_top_eq] using hv.sum_eLpNorm_weakPartialDeriv_le 1) hp
    (by rwa [hfin])
  rw [hfin] at h
  push_cast at h
  refine h.trans ?_
  gcongr
  simpa only [restrict_top_eq] using
    hu.eLpNorm_weakIteratedFDeriv_one_le_sum (μ := μ) (Ω := ⊤) (by exact_mod_cast hp.le)

end Endpoint

end PDEResLib
