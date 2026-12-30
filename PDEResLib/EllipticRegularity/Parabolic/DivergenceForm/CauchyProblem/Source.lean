import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Existence

/-!
# Existence for the Cauchy–Dirichlet problem with data

Let `A`, `b` be bounded measurable elliptic coefficients on `(T₀, T₁) × Ω` and let `f`, `F` be
square integrable. For every initial value in `L²(Ω)` there is a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` with `u(t) ∈ H¹₀(Ω)` for almost every `t`.

## Main results

* `exists_sourcePath`: the functionals `v ↦ ∫ (f(t) v + ⟪F(t), ∇v⟫)` as a path in `L²(H⁻¹)`.
* `exists_isWeakSolution_of_data`: **existence for the Cauchy–Dirichlet problem with data**.

## References

* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010, Section 7.1.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T₀ T₁ T lam Lam B : ℝ}
  {A : ℝ × E → E →L[ℝ] E} {b F : ℝ × E → E} {f : ℝ × E → ℝ}

/-- **The data as a path in the dual space**: the functionals `v ↦ ∫ (f(t) v + ⟪F(t), ∇v⟫)` on
`H¹₀(Ω)` are square integrable in time. -/
theorem exists_sourcePath (hf : MemLp f 2 (volume.restrict (timeCylinder 0 T Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder 0 T Ω))) :
    ∃ g : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ), MemLp g 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : H1Zero volume Ω ℝ, g t v =
        ∫ x in Ω, (f (t, x) * (v : WkpSpace volume Ω 2 1 ℝ) x +
          weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F (t, x))) := by
  set ν := volume.restrict (Ω : Set E)
  rw [restrict_timeCylinder] at hf hF
  set fc := (TimeDependent.lpUncurry ℝ (p := 2) (ν := ν) ENNReal.ofNat_ne_top).symm (hf.toLp f)
  set Fc := (TimeDependent.lpUncurry ℝ (p := 2) (ν := ν) ENNReal.ofNat_ne_top).symm (hF.toLp F)
  set P : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  set Q : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  set L₁ : Lp ℝ 2 ν →L[ℝ] StrongDual ℝ (H1Zero volume Ω ℝ) :=
    ((Q.lpPairing ν 2 2).flip.comp (HkZero.toLpCLM ℝ volume Ω 1 ℝ)).flip
  set L₂ : Lp E 2 ν →L[ℝ] StrongDual ℝ (H1Zero volume Ω ℝ) :=
    ((P.lpPairing ν 2 2).flip.comp (diffCLM Ω)).flip
  refine ⟨fun t ↦ L₁ (fc t) + L₂ (Fc t), (L₁.comp_memLp' (Lp.memLp fc)).add
    (L₂.comp_memLp' (Lp.memLp Fc)), ?_⟩
  have h1 := TimeDependent.lpUncurry_symm_apply_ae ℝ (ν := ν) ENNReal.ofNat_ne_top (hf.toLp f)
  have h2 := TimeDependent.lpUncurry_symm_apply_ae ℝ (ν := ν) ENNReal.ofNat_ne_top (hF.toLp F)
  filter_upwards [h1, h2, Measure.ae_ae_of_ae_prod hf.coeFn_toLp,
    Measure.ae_ae_of_ae_prod hF.coeFn_toLp] with t j1 j2 j3 j4 v
  have k1 : fc t =ᵐ[ν] fun x ↦ f (t, x) := j1.trans j3
  have k2 : Fc t =ᵐ[ν] fun x ↦ F (t, x) := j2.trans j4
  have hv := (memWkpZero_coe v).memWkp
  have e1 : L₁ (fc t) v = ∫ x, f (t, x) * (v : WkpSpace volume Ω 2 1 ℝ) x ∂ν := by
    refine (Q.lpPairing_eq_integral _ _).trans (integral_congr_ae ?_)
    filter_upwards [k1] with x h3
    exact congrArg (· * (v : WkpSpace volume Ω 2 1 ℝ) x) h3
  have e2 : L₂ (Fc t) v =
      ∫ x, weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F (t, x)) ∂ν := by
    refine (P.lpPairing_eq_integral _ _).trans (integral_congr_ae ?_)
    filter_upwards [k2, coeFn_diffCLM v] with x h3 h4
    exact congrArg₂ (fun (a : E) (c : E →L[ℝ] ℝ) ↦ c a) h3 h4
  have i1 : Integrable (fun x ↦ f (t, x) * (v : WkpSpace volume Ω 2 1 ℝ) x) ν :=
    ((Lp.memLp (fc t)).ae_eq k1).integrable_mul hv.memLp
  have i2 : Integrable (fun x ↦ weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F (t, x))) ν :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1
      (hv.memLp_weakFDeriv le_rfl) ((Lp.memLp (Fc t)).ae_eq k2))
  rw [add_apply, e1, e2, integral_add i1 i2]

/-- **Existence for the Cauchy–Dirichlet problem with data**: for `f, F ∈ L²((T₀, T₁) × Ω)` and
`u₀ ∈ L²(Ω)` there is a weak solution `u` of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` with
`u(t) ∈ H¹₀(Ω)` for almost every `t` and with the initial value `u₀`. -/
theorem exists_isWeakSolution_of_data [Nontrivial E] (hΩ : (Ω : Set E).Nonempty)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) {u₀ : E → ℝ}
    (hu₀ : MemLp u₀ 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ), IsWeakSolution T₀ T₁ Ω A b f F u Du ∧
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemWkpZero volume Ω 2 1 fun x ↦ u (t, x)) ∧
      HasInitialValue T₀ T₁ Ω u u₀ := by
  obtain ⟨A', b', h1, h2, h3, h4, h5, h6, h7⟩ := hA.exists_stronglyMeasurable
  have hmS : Measurable (timeShift T₀ : ℝ × E → ℝ × E) :=
    (measurable_fst.add_const T₀).prodMk measurable_snd
  have hT' : 0 < T₁ - T₀ := sub_pos.2 hT
  have hq := measurePreserving_timeShift T₀ T₀ T₁ Ω
  rw [sub_self] at hq
  have hf' := hf.comp_measurePreserving hq
  have hF' := hF.comp_measurePreserving hq
  obtain ⟨g, hg, hgf⟩ := exists_sourcePath hf' hF'
  obtain ⟨a, M, θ, γ, ha, hform⟩ := exists_parabolicForm hA.lam_pos (h1.comp_measurable hmS)
    (h2.comp_measurable hmS) (fun z ↦ h3 _) (fun z ↦ h4 _) (fun z ↦ h5 _) Ω
  obtain ⟨u, u', uc, hu, heq, hc, hae, h0⟩ := exists_path_of_source hΩ hT' ha hg (hu₀.toLp u₀)
  obtain ⟨U, DU, hU, hU0, hcU⟩ := exists_isWeakSolution_of_path_of_source hT'
    (IsEllipticCoeff.of_forall hA.lam_pos (h1.comp_measurable hmS) (h2.comp_measurable hmS)
      (fun z ↦ h3 _) (fun z ↦ h4 _) fun z ↦ h5 _) hf' hF' hform hgf hu heq hae
  obtain ⟨k1, k2, k3, k4⟩ := isWeakSolution_translate_path hU hU0 hc hcU
  refine ⟨_, _, k1.congr_coeff h6 h7, k2,
    hasInitialValue_of_continuousOn k3 k4 (left_mem_Ico.2 hT) ?_⟩
  rw [add_neg_cancel, h0]
  exact hu₀.coeFn_toLp

end EllipticRegularity.Parabolic
