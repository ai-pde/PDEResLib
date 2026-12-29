import PDEResLib.Galerkin.Hyperbolic.SecondOrder.Form
import PDEResLib.Galerkin.Parabolic.GalerkinSystem
import PDEResLib.Galerkin.Hyperbolic.FirstOrder.GalerkinSystem

/-!
# Second-order hyperbolic problems: the Galerkin system

* `Basis.projV m` — the `V`-orthogonal projection onto `span {w₀, …, w_{m−1}}`; it is a contraction
  in `V` and `projV m u → u` in `V` (`tendsto_projV`). The Galerkin initial position is
  `uₘ(0) = projV m u₀`, which keeps `‖uₘ(0)‖_V ≤ ‖u₀‖_V` for an arbitrary Galerkin basis (no
  spectral basis needed); its coefficients are `coeffV m u₀`.
* `exists_galerkin_secondOrder` — the Galerkin ODE `yₖ'' + Σⱼ a(t; wⱼ, wₖ) yⱼ = ⟪f, ιwₖ⟫`, written
  as the first-order system `y' = z`, `z' = F − A y` and solved by `exists_galerkin_solution`;
* `galerkin_secondOrder_tested`, `galerkin_secondOrder_velocity` — the Galerkin equations tested
  against `C²` time tests (two integrations by parts) and the velocity relation.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {G : GelfandTriple V H} (B : Basis G)

namespace Basis

/-- `span {w₀, …, w_{m−1}}` in `V`. -/
noncomputable def spanV (m : ℕ) : Submodule ℝ V :=
    Submodule.span ℝ (Set.range fun k : Fin m ↦ B.w k)

/-- The span of the first `m` Galerkin vectors is finite dimensional. -/
instance (m : ℕ) : FiniteDimensional ℝ (B.spanV m) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The `V`-orthogonal projection onto `span {w₀, …, w_{m−1}}`. -/
noncomputable def projV (m : ℕ) : V →L[ℝ] V := (B.spanV m).starProjection

/-- Coefficients of `projV m u` in the basis `w₀, …, w_{m−1}`. -/
noncomputable def coeffV (m : ℕ) (u : V) : Fin m → ℝ := B.coeffH m (G.ι (B.projV m u))

/-- The Galerkin sum with the energy projection coefficients equals the orthogonal projection in
the energy space. -/
theorem approx_coeffV (m : ℕ) (u : V) : B.approx (B.coeffV m u) = B.projV m u := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    ((B.spanV m).starProjection_apply_mem u)
  have hc' : B.approx c = B.projV m u := hc
  rw [← hc']; congr 1; funext k; rw [coeffV, ← hc']; exact B.inner_approx_w c k

/-- The orthogonal Galerkin projection is contractive in the energy norm. -/
theorem norm_projV_le (m : ℕ) (u : V) : ‖B.projV m u‖ ≤ ‖u‖ :=
  (B.spanV m).norm_starProjection_apply_le u

/-- The Galerkin projections converge in the energy norm as the number of modes tends to infinity.
-/
theorem tendsto_projV (u : V) : Tendsto (fun m ↦ B.projV m u) atTop (𝓝 u) := by
  refine Submodule.starProjection_tendsto_self B.spanV
    (fun n n' h ↦ Submodule.span_mono ?_) u ?_
  · rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE h i, rfl⟩
  · rw [← B.dense]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨⟨k, k.lt_succ_self⟩, rfl⟩)

end Basis

variable {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ}

attribute [-simp] Fin.natAdd_eq_addNat in
/-- The Galerkin system for `u'' + A(t)u = f`: positions `y`, velocities `z`, with
`y' = z`, `zₖ' = ⟪f, ιwₖ⟫ − (a₀ + a₁)(t; Σⱼ yⱼ wⱼ, wₖ)`, `y(0) = coeffV m u₀`,
`z(0) = coeffH m u₁`. -/
theorem exists_galerkin_secondOrder (ha : SecondOrderForm G a₀ a₁ M K θ γ) {T : ℝ} (hT : 0 < T)
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : V) (u₁ : H) (m : ℕ) :
    ∃ y z : ℝ → Fin m → ℝ, Continuous y ∧ Continuous z ∧
      y 0 = B.coeffV m u₀ ∧ z 0 = B.coeffH m u₁ ∧
      (∀ k, AbsolutelyContinuousOnInterval (fun t ↦ y t k) 0 T) ∧
      (∀ k, AbsolutelyContinuousOnInterval (fun t ↦ z t k) 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k, HasDerivAt (fun s ↦ y s k) (z t k) t) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s ↦ z s k)
          (⟪f t, G.ι (B.w k)⟫ - (a₀ t (B.approx (y t)) (B.w k) + a₁ t (B.approx (y t)) (B.w k)))
          t := by
  have hfI : MemLp f 2 (volume.restrict (Icc (0 : ℝ) T)) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc :
      volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc 0 T)) ▸ hf
  have ha₀c : ∀ u v, Continuous fun t ↦ a₀ t u v := fun u v ↦
    (LipschitzWith.of_dist_le_mul (K := (|K| * ‖u‖ * ‖v‖).toNNReal) fun s t ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have := mul_le_mul_of_nonneg_right (le_abs_self K)
        (by positivity : 0 ≤ |s - t| * ‖u‖ * ‖v‖)
      linarith [ha.lipschitz₀ t s u v]).continuous
  set S := ∑ j : Fin m, ‖B.w j‖
  have hS : ∀ j : Fin m, ‖B.w j‖ ≤ S := fun j ↦
    Finset.single_le_sum (f := fun i : Fin m ↦ ‖B.w i‖) (fun i _ ↦ norm_nonneg _)
      (Finset.mem_univ j)
  set A : ℝ → Fin m → Fin m → ℝ := fun t k j ↦ a₀ t (B.w j) (B.w k) + a₁ t (B.w j) (B.w k)
  have hA : ∀ t k j, |A t k j| ≤ |M| * S * S + |M| * S := fun t k j ↦
    (abs_add_le _ _).trans (add_le_add
      ((ha.bound₀ _ _ _).trans (by gcongr; exacts [le_abs_self M, hS j, hS k]))
      ((ha.bound₁ _ _ _).trans (by
        rw [B.orthonormal.1, mul_one]; gcongr; exacts [le_abs_self M, hS j])))
  set A' : ℝ → Fin (m + m) → Fin (m + m) → ℝ := fun t ↦
    Fin.append (fun k ↦ Fin.append 0 fun j ↦ if k = j then -1 else 0)
      (fun k ↦ Fin.append (A t k) 0)
  set F' : ℝ → Fin (m + m) → ℝ := fun t ↦ Fin.append 0 fun k ↦ ⟪f t, G.ι (B.w k)⟫
  have hA' : ∀ t i j, |A' t i j| ≤ 1 + (|M| * S * S + |M| * S) := fun t ↦
    Fin.addCases (fun k ↦ Fin.addCases (fun j ↦ by
        simp only [Fin.append_left, Pi.zero_apply, abs_zero, A']
        positivity)
      fun j ↦ by
        simp only [A', Fin.append_left, Fin.append_right]
        split_ifs <;>
          simp only [abs_neg, abs_one, le_add_iff_nonneg_right, abs_zero] <;> positivity)
      fun k ↦ Fin.addCases (fun j ↦ by
        simpa [A'] using (hA t k j).trans (le_add_of_nonneg_left zero_le_one))
        fun j ↦ by
          simp only [Fin.append_right, Pi.zero_apply, abs_zero, A']
          positivity
  have hA'm : ∀ i j, Measurable fun t ↦ A' t i j :=
    Fin.addCases (fun k ↦ Fin.addCases (fun j ↦ by simp [A', measurable_const])
      fun j ↦ by simp [A', measurable_const])
      fun k ↦ Fin.addCases (fun j ↦ by
        simp only [A', A, Fin.append_left, Fin.append_right]
        exact (ha₀c _ _).measurable.add (ha.meas₁ _ _))
        fun j ↦ by simp [A', measurable_const]
  have hF'm : ∀ i, AEStronglyMeasurable (fun t ↦ F' t i) (volume.restrict (Icc 0 T)) :=
    Fin.addCases (fun k ↦ by simp [F', aestronglyMeasurable_const])
      fun k ↦ by
        simpa [F'] using hfI.aestronglyMeasurable.inner
          (aestronglyMeasurable_const (b := G.ι (B.w k)))
  have hF'int : IntegrableOn (fun t ↦ ‖F' t‖) (Icc 0 T) := by
    refine (hfI.integrable (by norm_num)).norm.mono'
      (aemeasurable_pi_iff.2 fun i ↦ (hF'm i).aemeasurable).aestronglyMeasurable.norm
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      (Fin.addCases (fun k ↦ by simp [F']) fun k ↦ ?_)
    simpa [F', B.orthonormal.1] using abs_real_inner_le_norm (f t) (G.ι (B.w k))
  obtain ⟨Y, hYc, hY0, hYac, hYd⟩ := exists_galerkin_solution hT A' F'
    (Fin.append (B.coeffV m u₀) (B.coeffH m u₁)) (by positivity) hA' hA'm hF'm hF'int
  refine ⟨fun t k ↦ Y t (Fin.castAdd m k), fun t k ↦ Y t (Fin.natAdd m k), by fun_prop,
    by fun_prop, by simp [hY0], by simp [hY0], fun k ↦ hYac _, fun k ↦ hYac _, ?_, ?_⟩
  · filter_upwards [hYd] with t ht k
    simpa [A', F', Fin.sum_univ_add] using ht (Fin.castAdd m k)
  · filter_upwards [hYd] with t ht k
    have := ht (Fin.natAdd m k)
    simp only [A', F', Fin.sum_univ_add, Fin.append_left, Fin.append_right] at this
    convert this using 2
    simp [A, B.form_approx_left, Finset.sum_add_distrib, mul_add, mul_comm]

/-- The Galerkin equations tested against a `C²` time test (two integrations by parts). -/
theorem galerkin_secondOrder_tested {T : ℝ} (hT : 0 < T)
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : V) (u₁ : H) {m : ℕ}
    {y z : ℝ → Fin m → ℝ}
    (hy0 : y 0 = B.coeffV m u₀) (hz0 : z 0 = B.coeffH m u₁)
    (hyac : ∀ k, AbsolutelyContinuousOnInterval (fun t ↦ y t k) 0 T)
    (hzac : ∀ k, AbsolutelyContinuousOnInterval (fun t ↦ z t k) 0 T)
    (hyd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k, HasDerivAt (fun s ↦ y s k) (z t k) t)
    (hzd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s ↦ z s k)
          (⟪f t, G.ι (B.w k)⟫ - (a₀ t (B.approx (y t)) (B.w k) + a₁ t (B.approx (y t)) (B.w k))) t)
    {φ : ℝ → ℝ} (hφ : IsTimeTest₂ T φ) {k : ℕ} (hk : k < m) :
    (∫ t in (0 : ℝ)..T, deriv (deriv φ) t * ⟪G.ι (B.approx (y t)), G.ι (B.w k)⟫)
        + ∫ t in (0 : ℝ)..T, φ t * (a₀ t (B.approx (y t)) (B.w k) + a₁ t (B.approx (y t)) (B.w k))
      = (∫ t in (0 : ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₁, G.ι (B.w k)⟫
          - deriv φ 0 * ⟪G.ι (B.projV m u₀), G.ι (B.w k)⟫ := by
  set kk : Fin m := ⟨k, hk⟩
  have hin : ∀ d : Fin m → ℝ, ⟪G.ι (B.approx d), G.ι (B.w k)⟫ = d kk := fun d ↦
    B.inner_approx_w d kk
  simp_rw [hin]
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hψ : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv (n := 1).1 hφ.1).2.2
  have hdT : deriv φ T = 0 := by
    have h : Ioi T ⊆ {t | deriv φ t = 0} := fun t ht ↦
      ((eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hφ.2 s (le_of_lt hs) :
        φ =ᶠ[𝓝 t] fun _ ↦ 0).deriv_eq.trans (deriv_const _ _))
    exact (isClosed_eq hψ.continuous continuous_const).closure_subset_iff.2 h
      (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  have h1 := (hyac kk).integral_mul_deriv_eq_deriv_mul (hψ.absolutelyContinuousOnInterval 0 T)
  have h2 := (hzac kk).integral_mul_deriv_eq_deriv_mul (hφ1.absolutelyContinuousOnInterval 0 T)
  have hae := fun t (ht : t ∈ uIoc (0 : ℝ) T) ↦ Ioc_subset_Icc_self (uIoc_of_le hT.le ▸ ht)
  have h3 : ∫ t in (0 : ℝ)..T, deriv (fun s ↦ y s kk) t * deriv φ t
      = ∫ t in (0 : ℝ)..T, z t kk * deriv φ t :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hyd] with t ht htI
      rw [(ht (hae t htI) kk).deriv])
  have hF := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    (integrable_cont_mul hφ.1.continuous (integrable_inner_of_memLp hf (G.ι (B.w k))))
  have h4 : ∫ t in (0 : ℝ)..T,
        φ t * (a₀ t (B.approx (y t)) (B.w k) + a₁ t (B.approx (y t)) (B.w k))
      = (∫ t in (0 : ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫)
        - ∫ t in (0 : ℝ)..T, deriv (fun s ↦ z s kk) t * φ t := by
    rw [← intervalIntegral.integral_sub hF
      ((hzac kk).intervalIntegrable_deriv.mul_continuousOn hφ.1.continuous.continuousOn)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hzd] with t ht htI
    rw [(ht (hae t htI) kk).deriv]; ring
  have hy0' : ⟪G.ι (B.projV m u₀), G.ι (B.w k)⟫ = y 0 kk := by rw [hy0]; rfl
  have hz0' : ⟪u₁, G.ι (B.w k)⟫ = z 0 kk := by rw [hz0]; rfl
  simp_rw [mul_comm (deriv (deriv φ) _)]
  rw [h1, h3, h2, h4, hy0', hz0', hdT, hφ.2 T le_rfl]
  ring

/-- The Galerkin velocity `ι(Σ zₖ wₖ)` is the weak time derivative of the position `Σ yₖ wₖ`,
tested against `v ∈ V` and `C¹` tests supported in `(0, T)`. -/
theorem galerkin_secondOrder_velocity {T : ℝ} (hT : 0 < T) {m : ℕ}
    {y z : ℝ → Fin m → ℝ}
    (hyac : ∀ k, AbsolutelyContinuousOnInterval (fun t ↦ y t k) 0 T)
    (hyd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k, HasDerivAt (fun s ↦ y s k) (z t k) t) :
    ∀ v : V, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, deriv φ t * ⟪G.ι (B.approx (y t)), G.ι v⟫ =
        -∫ t in (0 : ℝ)..T, φ t * ⟪G.ι (B.approx (z t)), G.ι v⟫ := by
  intro v φ hφ _ hsupp
  have hφ0 : ∀ t ∉ Ioo 0 T, φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsupp h)
  have hin : ∀ d : Fin m → ℝ, ⟪G.ι (B.approx d), G.ι v⟫ = ∑ j, d j * ⟪G.ι (B.w j), G.ι v⟫ :=
    fun d ↦ by simp [B.ι_approx, sum_inner, real_inner_smul_left]
  simp_rw [hin]
  have h := (AbsolutelyContinuousOnInterval.sum Finset.univ fun j _ ↦ (hyac j).fun_mul
    (.const ⟪G.ι (B.w j), G.ι v⟫ 0 T)).integral_mul_deriv_eq_deriv_mul
    (hφ.absolutelyContinuousOnInterval 0 T)
  have hd : ∫ t in (0 : ℝ)..T, deriv (fun t ↦ ∑ j, y t j * ⟪G.ι (B.w j), G.ι v⟫) t * φ t
      = ∫ t in (0 : ℝ)..T, φ t * ∑ j, z t j * ⟪G.ι (B.w j), G.ι v⟫ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hyd] with t ht htI
    rw [uIoc_of_le hT.le] at htI
    rw [(HasDerivAt.fun_sum fun j _ ↦ (ht (Ioc_subset_Icc_self htI) j).mul_const _).deriv,
      mul_comm]
  simp_rw [mul_comm (deriv φ _)]
  rw [h, hd, hφ0 0 (by simp), hφ0 T (by simp)]
  ring

end AbstractGalerkin
