import PDEResLib.Galerkin.Compactness

/-!
# Abstract Galerkin theory: the Galerkin method for coercive elliptic forms

**Theorem** (`exists_unique_elliptic`). Let `a` be a bounded coercive bilinear form on a real
Hilbert space `V` (`|a(u,v)| ≤ M‖u‖‖v‖`, `a(v,v) ≥ α‖v‖²`, `α > 0`) and `(wₖ)` a sequence with
dense span. Then for every `ℓ ∈ V'` there is a unique `u ∈ V` with `a(u, v) = ℓ(v)` for all `v`.

Proof by the Galerkin method (not Lax–Milgram): on `Vₘ = span {w₀, …, w_{m−1}}` the Galerkin
system is uniquely solvable (coercivity makes it injective, hence surjective in finite
dimension); testing with `uₘ` gives `‖uₘ‖ ≤ ‖ℓ‖/α`; a weakly convergent subsequence
(`exists_weak_subseq_of_bounded`) passes to the limit against each `wₖ`, and density extends the
identity to all `v`. Uniqueness: `α‖u₁ − u₂‖² ≤ a(u₁ − u₂, u₁ − u₂) = 0`.
-/

open Filter Topology

namespace AbstractGalerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A bounded coercive bilinear form. -/
structure EllipticForm (a : V →L[ℝ] V →L[ℝ] ℝ) (M α : ℝ) : Prop where
  /-- The elliptic form is bounded by `M` times the product of the two norms. -/
  bound : ∀ u v, |a u v| ≤ M * ‖u‖ * ‖v‖
  /-- The diagonal of the elliptic form controls the squared energy norm with coefficient `α`. -/
  coercive : ∀ v, α * ‖v‖ ^ 2 ≤ a v v
  /-- The coercivity coefficient is strictly positive. -/
  α_pos : 0 < α

omit [CompleteSpace V] in
/-- The Galerkin system on a finite-dimensional subspace `K` is solvable (injective ⇒ surjective). -/
private theorem galerkin_step {a : V →L[ℝ] V →L[ℝ] ℝ} {M α : ℝ} (ha : EllipticForm a M α)
    (K : Submodule ℝ V) [FiniteDimensional ℝ K] (ℓ : StrongDual ℝ V) :
    ∃ u ∈ K, ∀ v ∈ K, a u v = ℓ v := by
  let Φ : K →ₗ[ℝ] Module.Dual ℝ K := a.toLinearMap₁₂.compl₁₂ K.subtype K.subtype
  have hΦ (u v : K) : Φ u v = a u v := rfl
  clear_value Φ
  have hinj : Function.Injective Φ := by
    apply (injective_iff_map_eq_zero Φ).2
    intro u hu
    have h := ha.coercive u
    have hzero : Φ u u = 0 := LinearMap.congr_fun hu u
    rw [hΦ] at hzero
    rw [hzero] at h
    by_contra hne
    exact (not_le_of_gt (mul_pos ha.α_pos
      (pow_pos (norm_pos_iff.2 (Subtype.coe_ne_coe.2 hne)) 2))) h
  letI : FiniteDimensional ℝ (Module.Dual ℝ K) :=
    Subspace.instModuleDualFiniteDimensional
  have hdim : Module.finrank ℝ K = Module.finrank ℝ (Module.Dual ℝ K) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ) hdim).1 hinj
  obtain ⟨u, hu⟩ := hsurj ((ℓ : V →ₗ[ℝ] ℝ) ∘ₗ K.subtype)
  have hform : ∀ v : K, a u v = ℓ v := fun v =>
    (hΦ u v).symm.trans (LinearMap.congr_fun hu v)
  refine ⟨(u : V), u.property, ?_⟩
  intro v hv
  exact hform ⟨v, hv⟩

/-- **Existence and uniqueness for elliptic problems, by the Galerkin method.** -/
theorem exists_unique_elliptic {a : V →L[ℝ] V →L[ℝ] ℝ} {M α : ℝ} (ha : EllipticForm a M α)
    (w : ℕ → V) (hw : (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤)
    (ℓ : StrongDual ℝ V) : ∃! u : V, ∀ v, a u v = ℓ v := by
  have hα := ha.α_pos
  refine existsUnique_of_exists_of_unique ?_ fun u₁ u₂ h₁ h₂ => ?_
  · choose u huK hu using fun m =>
      haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range fun k : Fin m => w k)
      galerkin_step ha (Submodule.span ℝ (Set.range fun k : Fin m => w k)) ℓ
    have hb : ∀ m, ‖u m‖ ≤ ‖ℓ‖ / α := fun m => by
      have h := ha.coercive (u m)
      rw [hu m _ (huK m)] at h
      rw [le_div_iff₀ hα]
      nlinarith [h.trans ((le_abs_self _).trans (ℓ.le_opNorm (u m))), norm_nonneg ℓ]
    haveI : TopologicalSpace.SeparableSpace V := by
      rw [← TopologicalSpace.isSeparable_univ_iff, ← Submodule.top_coe (R := ℝ), ← hw,
        Submodule.topologicalClosure_coe]
      exact (Set.countable_range w).isSeparable.span.closure
    obtain ⟨s, u₀, hs, hlim⟩ := exists_weak_subseq_of_bounded hb
    have hk : ∀ k, a u₀ (w k) = ℓ (w k) := fun k => tendsto_nhds_unique
      (tendsto_clm_of_weak hlim (a.flip (w k))) (tendsto_const_nhds.congr' <|
        (eventually_ge_atTop (k + 1)).mono fun n hn => (hu (s n) _ (Submodule.subset_span
          ⟨⟨k, by have := hs.le_apply (x := n); omega⟩, rfl⟩)).symm)
    exact ⟨u₀, fun v => DFunLike.congr_fun (ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hw) (f := a u₀) (g := ℓ)
      (by rintro _ ⟨k, rfl⟩; exact hk k)) v⟩
  · have h := ha.coercive (u₁ - u₂)
    simp only [map_sub, sub_apply, h₁, h₂, sub_self] at h
    by_contra hne
    nlinarith [pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2]

end AbstractGalerkin
