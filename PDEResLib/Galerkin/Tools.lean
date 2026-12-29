import PDEResLib.Galerkin.Compactness

/-!
# Abstract Galerkin theory: shared helpers

* `Basis.inner_approx_w`: `⟪ι(Σ dⱼ wⱼ), ι wₖ⟫ = dₖ`;
* `exists_clm_of_integral`: `v ↦ ∫ L(t) v` is a continuous linear functional when
  `|L(t) v| ≤ c(t) ‖v‖` with `c` integrable (and the variant `exists_clm_of_integral'` with the
  bound holding for all `v` simultaneously a.e.).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Basis

variable {G : GelfandTriple V H} (B : Basis G)

/-- Taking the pivot-space inner product with the `k`th Galerkin vector recovers the corresponding
coefficient. -/
theorem inner_approx_w {m : ℕ} (d : Fin m → ℝ) (k : Fin m) :
    ⟪G.ι (B.approx d), G.ι (B.w k)⟫ = d k := by
  rw [B.ι_approx, sum_inner, Finset.sum_eq_single k]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, B.orthonormal.1 k]; simp
  · intro j _ hj
    rw [real_inner_smul_left, B.orthonormal.2 (fun h ↦ hj (Fin.ext h)), mul_zero]
  · simp

end Basis

/-- `v ↦ ∫ L(t) v` is a continuous linear functional when `|L(t) v| ≤ c(t) ‖v‖`. -/
theorem exists_clm_of_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : α → E →L[ℝ] ℝ) (c : α → ℝ)
    (hc : Integrable c μ) (hm : ∀ v, AEStronglyMeasurable (fun t ↦ L t v) μ)
    (hbd : ∀ v, ∀ᵐ t ∂μ, |L t v| ≤ c t * ‖v‖) :
    ∃ Λ : E →L[ℝ] ℝ, ∀ v, Λ v = ∫ t, L t v ∂μ := by
  have hint : ∀ v, Integrable (fun t ↦ L t v) μ := fun v ↦
    (hc.mul_const ‖v‖).mono' (hm v) (by
      filter_upwards [hbd v] with t ht; rwa [Real.norm_eq_abs])
  refine ⟨LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ t, L t v ∂μ
      map_add' := fun v w ↦ by simp only [map_add]; exact integral_add (hint v) (hint w)
      map_smul' := fun r v ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul r _ }
    (∫ t, c t ∂μ) (fun v ↦ ?_), fun v ↦ rfl⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc ‖∫ t, L t v ∂μ‖ ≤ ∫ t, c t * ‖v‖ ∂μ :=
        norm_integral_le_of_norm_le (hc.mul_const _) (by
          filter_upwards [hbd v] with t ht; rwa [Real.norm_eq_abs])
    _ = (∫ t, c t ∂μ) * ‖v‖ := integral_mul_const _ _

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- A family of functionals with an integrable majorant integrates to a functional. -/
theorem exists_clm_of_integral' [NormedSpace ℝ V] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → StrongDual ℝ V) (hm : ∀ v, AEStronglyMeasurable (fun t ↦ F t v) μ) (b : α → ℝ)
    (hb : Integrable b μ) (hbd : ∀ᵐ t ∂μ, ∀ x, |F t x| ≤ b t * ‖x‖) :
    ∃ Λ : StrongDual ℝ V, ∀ v, Λ v = ∫ t, F t v ∂μ :=
  exists_clm_of_integral F b hb hm fun v ↦ hbd.mono fun _ ht ↦ ht v

end AbstractGalerkin
