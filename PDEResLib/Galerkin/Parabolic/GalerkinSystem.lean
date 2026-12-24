import PDEResLib.Galerkin.Parabolic.Measurability

/-!
# Auxiliary lemmas for `Galerkin/Abstract/Parabolic.lean`, II: the Galerkin approximations

For fixed `m`, the Galerkin system `dₖ' = ⟨f, wₖ⟩ − a(t; uₘ, wₖ)`, `dₖ(0) = ⟪u₀, ιwₖ⟫`
(`uₘ = Σⱼ dⱼ wⱼ`) is solved by `exists_galerkin_solution` (`galerkin_solution`, cf. pde_ai's
`galerkin_ode_solvable_ac`).  Its solutions satisfy

* the energy bound `θ ∫₀ᵀ ‖uₘ‖²_V ≤ ‖u₀‖² + ‖f‖²/θ + 2γ⁺T K₀` uniformly in `m`
  (`galerkin_energy`; absolutely continuous Grönwall, as pde_ai's `galerkin_bound_H1_integral`);
* the tested identity against `wₖ` and a time test `φ` (`galerkin_tested`; integration by parts
  for absolutely continuous functions).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Basis

variable {G : GelfandTriple V H} (B : Basis G)

/-- A continuous linear functional evaluates a Galerkin sum by pairing the coefficients with its
values on the basis. -/
theorem clm_approx (ℓ : StrongDual ℝ V) {m : ℕ} (d : Fin m → ℝ) :
    ℓ (B.approx d) = ∑ j, d j * ℓ (B.w j) := by
  simp [approx, map_sum, map_smul]

/-- Evaluating a bilinear form on a Galerkin sum in its first argument expands that argument in
the basis. -/
theorem form_approx_left (L : V →L[ℝ] V →L[ℝ] ℝ) {m : ℕ} (d : Fin m → ℝ) (v : V) :
    L (B.approx d) v = ∑ j, d j * L (B.w j) v := by
  simp [approx, map_sum, map_smul]

/-- Continuous coefficient paths give a continuous Galerkin approximation in the energy space. -/
theorem continuous_approx {m : ℕ} {y : ℝ → Fin m → ℝ} (hy : Continuous y) :
    Continuous fun t => B.approx (y t) := by
  unfold approx
  fun_prop

end Basis

variable {G : GelfandTriple V H} (B : Basis G) {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M θ γ : ℝ}
  {T : ℝ} {f : ℝ → StrongDual ℝ V}

/-- The Galerkin system of order `m` has an absolutely continuous solution on `[0, T]`. -/
theorem galerkin_solution (ha : ParabolicForm G a M θ γ) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) (m : ℕ) :
    ∃ y : ℝ → Fin m → ℝ, Continuous y ∧ y 0 = B.coeffH m u₀ ∧
      (∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k) (f t (B.w k) - a t (B.approx (y t)) (B.w k)) t := by
  set S := ∑ i : Fin m, ‖B.w i‖ with hSdef
  have hS : ∀ i : Fin m, ‖B.w i‖ ≤ S := fun i =>
    Finset.single_le_sum (f := fun i : Fin m => ‖B.w i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hrestr : volume.restrict (Ioc (0 : ℝ) T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hf' : MemLp f 2 (volume.restrict (Icc 0 T)) := hrestr ▸ hf
  let L : StrongDual ℝ V →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.apply ℝ ℝ (B.w k)
  have hA : ∀ t (k j : Fin m), |a t (B.w j) (B.w k)| ≤ |M| * S * S := by
    intro t k j
    calc |a t (B.w j) (B.w k)| ≤ M * ‖B.w j‖ * ‖B.w k‖ := ha.bound t _ _
      _ ≤ |M| * ‖B.w j‖ * ‖B.w k‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M)
            (norm_nonneg _)) (norm_nonneg _)
      _ ≤ |M| * S * S := by gcongr <;> exact hS _
  have hFm : ∀ k : Fin m, AEStronglyMeasurable (fun t => f t (B.w k))
      (volume.restrict (Icc 0 T)) := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (B.w k)).continuous.comp_aestronglyMeasurable hf'.aestronglyMeasurable
  have hFint : IntegrableOn (fun t => ‖fun k : Fin m => f t (B.w k)‖) (Icc 0 T) := by
    refine ((hf'.integrable one_le_two).norm.mul_const S).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (L.continuous.comp_aestronglyMeasurable hf'.aestronglyMeasurable).norm
    · rw [norm_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      calc ‖f t (B.w k)‖ ≤ ‖f t‖ * ‖B.w k‖ := (f t).le_opNorm _
        _ ≤ ‖f t‖ * S := by gcongr; exact hS k
  obtain ⟨y, hyc, hy0, hyac, hyd⟩ := exists_galerkin_solution hT
    (fun t k j => a t (B.w j) (B.w k)) (fun t k => f t (B.w k)) (B.coeffH m u₀)
    (κ := |M| * S * S) (by positivity) hA (fun k j => ha.meas _ _) hFm hFint
  refine ⟨y, hyc, hy0, hyac, hyd.mono fun t ht k => ?_⟩
  convert ht k using 2
  rw [B.form_approx_left]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Energy estimate** for the Galerkin approximations, uniform in `m`. -/
theorem galerkin_energy (ha : ParabolicForm G a M θ γ) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u₀ : H} {m : ℕ} {y : ℝ → Fin m → ℝ}
    (hyc : Continuous y) (hy0 : y 0 = B.coeffH m u₀)
    (hyac : ∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T)
    (hyd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k) (f t (B.w k) - a t (B.approx (y t)) (B.w k)) t) :
    θ * ∫ t in Ioc (0 : ℝ) T, ‖B.approx (y t)‖ ^ 2
      ≤ ‖u₀‖ ^ 2 + (∫ t in Ioc (0 : ℝ) T, ‖f t‖ ^ 2) / θ + 2 * max γ 0 * T *
        (Real.exp (2 * max γ 0 * T) * (‖u₀‖ ^ 2 + (∫ t in Ioc (0 : ℝ) T, ‖f t‖ ^ 2) / θ)) := by
  have hθ : 0 < θ := ha.θ_pos
  set If := ∫ t in Ioc (0 : ℝ) T, ‖f t‖ ^ 2 with hIfdef
  set γ' := max γ 0 with hγ'
  have hγ'0 : 0 ≤ γ' := le_max_right _ _
  set K₀ := Real.exp (2 * γ' * T) * (‖u₀‖ ^ 2 + If / θ) with hK₀
  set u : ℝ → V := fun t => B.approx (y t) with hu
  set E : ℝ → ℝ := fun t => ∑ k, y t k ^ 2 with hEdef
  have hE : ∀ t, E t = ‖G.ι (u t)‖ ^ 2 := fun t => (B.norm_approx_sq _).symm
  have hEac : AbsolutelyContinuousOnInterval E 0 T :=
    AbsolutelyContinuousOnInterval.sum Finset.univ fun k _ =>
      ((hyac k).fun_mul (hyac k)).congr_of_eqOn (fun t _ => by ring)
  have hkey : ∀ t, ∑ k, y t k * (f t (B.w k) - a t (u t) (B.w k))
      = f t (u t) - a t (u t) (u t) := by
    intro t
    simp only [mul_sub, Finset.sum_sub_distrib, hu]
    rw [B.clm_approx (f t), B.clm_approx (a t (B.approx (y t)))]
  have hderiv : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      deriv E t = 2 * (f t (u t) - a t (u t) (u t)) := by
    filter_upwards [hyd] with t ht
    have h := HasDerivAt.sum (u := Finset.univ) fun k _ => (ht k).pow 2
    rw [← hkey, Finset.mul_sum]
    convert h.deriv using 1
    · congr 1; ext s; simp [hEdef]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [hu]; ring
  have hpt : ∀ t x, 2 * (f t x - a t x x)
      ≤ ‖f t‖ ^ 2 / θ - θ * ‖x‖ ^ 2 + 2 * γ' * ‖G.ι x‖ ^ 2 := by
    intro t x
    have h1 : f t x ≤ ‖f t‖ * ‖x‖ :=
      le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact (f t).le_opNorm x)
    have h2 := ha.garding t x
    have h3 : γ * ‖G.ι x‖ ^ 2 ≤ γ' * ‖G.ι x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h4 : 2 * ‖f t‖ * ‖x‖ ≤ ‖f t‖ ^ 2 / θ + θ * ‖x‖ ^ 2 := by
      rw [div_add' _ _ _ hθ.ne', le_div_iff₀ hθ]
      nlinarith [sq_nonneg (‖f t‖ - θ * ‖x‖)]
    nlinarith
  have hfint : Integrable (fun t => ‖f t‖ ^ 2) (volume.restrict (Ioc 0 T)) :=
    hf.norm.integrable_sq
  have hφint : IntervalIntegrable (fun t => ‖f t‖ ^ 2 / θ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hfint.div_const θ)
  have hineq : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      deriv E t ≤ (2 * γ') * E t + ‖f t‖ ^ 2 / θ := by
    filter_upwards [hderiv] with t ht
    rw [ht, hE t]
    have := mul_nonneg hθ.le (sq_nonneg ‖u t‖)
    linarith [hpt t (u t)]
  have hE0 : E 0 ≤ ‖u₀‖ ^ 2 := by
    rw [hE]
    simp only [hu, hy0]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.norm_projH_le m u₀) 2
  have hgron := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral hT.le (by positivity)
      hEac hφint hineq
    (fun t _ => by positivity) hE0 (sq_nonneg _)
  have hIf : ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 / θ = If / θ := by
    rw [intervalIntegral.integral_of_le hT.le, integral_div]
  rw [hIf] at hgron
  have hFTC : ∫ t in Ioc (0 : ℝ) T, deriv E t = E T - E 0 := by
    rw [← intervalIntegral.integral_of_le hT.le]; exact hEac.integral_deriv_eq_sub
  have hderint : Integrable (deriv E) (volume.restrict (Ioc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hEac.intervalIntegrable_deriv
  have hucont : Continuous u := B.continuous_approx hyc
  have huint : Integrable (fun t => ‖u t‖ ^ 2) (volume.restrict (Ioc 0 T)) :=
    (hucont.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoc : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      θ * ‖u t‖ ^ 2 ≤ 2 * γ' * K₀ + ‖f t‖ ^ 2 / θ - deriv E t := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), deriv E t = 2 * (f t (u t) - a t (u t) (u t)) :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hderiv
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t ht htm
    have hEt := hgron t (Ioc_subset_Icc_self htm)
    rw [hE t] at hEt
    have := mul_le_mul_of_nonneg_left hEt (by positivity : 0 ≤ 2 * γ')
    linarith [hpt t (u t)]
  have hR1 : Integrable (fun t => 2 * γ' * K₀ + ‖f t‖ ^ 2 / θ) (volume.restrict (Ioc 0 T)) :=
    (integrable_const _).add (hfint.div_const θ)
  have hR : Integrable (fun t => 2 * γ' * K₀ + ‖f t‖ ^ 2 / θ - deriv E t)
      (volume.restrict (Ioc 0 T)) := hR1.sub hderint
  have hmono := integral_mono_ae (huint.const_mul θ) hR hIoc
  rw [integral_const_mul, integral_sub hR1 hderint,
    integral_add (integrable_const _) (hfint.div_const θ), integral_const, integral_div,
    hFTC] at hmono
  have hvol : (volume.restrict (Ioc (0 : ℝ) T)).real univ = T := by simp [hT.le]
  rw [hvol, smul_eq_mul] at hmono
  have hET : 0 ≤ E T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have : T * (2 * γ' * K₀) = 2 * γ' * T * K₀ := by ring
  linarith

/-- The Galerkin equation tested against `wₖ` (`k < m`) and a time test `φ`. -/
theorem galerkin_tested (hT : 0 < T) (hM : ∀ t u v, |a t u v| ≤ M * ‖u‖ * ‖v‖)
    (hmeas : ∀ u v, Measurable fun t => a t u v)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u₀ : H} {m : ℕ} {y : ℝ → Fin m → ℝ}
    (hyc : Continuous y) (hy0 : y 0 = B.coeffH m u₀)
    (hyac : ∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T)
    (hyd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k) (f t (B.w k) - a t (B.approx (y t)) (B.w k)) t)
    (k : Fin m) {φ : ℝ → ℝ} (hφ : IsTimeTest T φ) :
    -(∫ t in Ioc (0 : ℝ) T, deriv φ t * ⟪G.ι (B.approx (y t)), G.ι (B.w k)⟫)
      + ∫ t in Ioc (0 : ℝ) T, φ t * a t (B.approx (y t)) (B.w k)
      = (∫ t in Ioc (0 : ℝ) T, φ t * f t (B.w k)) + φ 0 * ⟪u₀, G.ι (B.w k)⟫ := by
  simp_rw [B.inner_approx_w]
  have hφac := hφ.1.absolutelyContinuousOnInterval 0 T
  have hibp := hφac.integral_deriv_mul_eq_sub (hyac k)
  rw [hφ.2 T le_rfl, hy0, intervalIntegral.integral_of_le hT.le] at hibp
  have hder : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      deriv (fun s => y s k) t = f t (B.w k) - a t (B.approx (y t)) (B.w k) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hyd.mono fun t ht => (ht k).deriv)
  have hcongr : ∫ t in Ioc (0 : ℝ) T, (deriv φ t * y t k + φ t * deriv (fun s => y s k) t)
      = ∫ t in Ioc (0 : ℝ) T, (deriv φ t * y t k + (φ t * f t (B.w k)
          - φ t * a t (B.approx (y t)) (B.w k))) :=
    integral_congr_ae (hder.mono fun t ht => by simp only [ht]; ring)
  rw [hcongr] at hibp
  have i1 : Integrable (fun t => deriv φ t * y t k) (volume.restrict (Ioc 0 T)) :=
    (((hφ.1.continuous_deriv le_rfl).mul ((continuous_apply k).comp hyc)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hfk : IntegrableOn (fun t => f t (B.w k)) (Ioc 0 T) :=
    (hf.integrable one_le_two).apply_continuousLinearMap (B.w k)
  have i2 : Integrable (fun t => φ t * f t (B.w k)) (volume.restrict (Ioc 0 T)) :=
    IntegrableOn.continuousOn_mul_of_subset hφ.1.continuous.continuousOn hfk isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (B.continuous_approx hyc).continuousOn (s := Icc (0 : ℝ) T)
  have hak : IntegrableOn (fun t => a t (B.approx (y t)) (B.w k)) (Ioc 0 T) := by
    refine Integrable.of_bound ?_ (|M| * Cu * ‖B.w k‖) ?_
    · have : (fun t => a t (B.approx (y t)) (B.w k))
          = fun t => ∑ j, y t j * a t (B.w j) (B.w k) := by
        funext t; rw [B.form_approx_left]
      rw [this]
      exact (Finset.measurable_fun_sum _ fun j _ =>
        (((continuous_apply j).comp hyc).measurable.mul (hmeas _ _))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
      rw [Real.norm_eq_abs]
      calc |a t (B.approx (y t)) (B.w k)| ≤ M * ‖B.approx (y t)‖ * ‖B.w k‖ := hM _ _ _
        _ ≤ |M| * ‖B.approx (y t)‖ * ‖B.w k‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M)
              (norm_nonneg _)) (norm_nonneg _)
        _ ≤ |M| * Cu * ‖B.w k‖ := by
            gcongr; exact hCu t (Ioc_subset_Icc_self ht)
  have i3 : Integrable (fun t => φ t * a t (B.approx (y t)) (B.w k))
      (volume.restrict (Ioc 0 T)) :=
    IntegrableOn.continuousOn_mul_of_subset hφ.1.continuous.continuousOn hak isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self
  have i23 : Integrable (fun t => φ t * f t (B.w k) - φ t * a t (B.approx (y t)) (B.w k))
      (volume.restrict (Ioc 0 T)) := i2.sub i3
  rw [integral_add i1 i23, integral_sub i2 i3] at hibp
  simp only [Basis.coeffH] at hibp
  linarith

end AbstractGalerkin
