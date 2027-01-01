import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Nash.WeightedBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Gluing

/-!
# Continuous representatives of solutions on the whole space

A solution of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` with initial value in `L²(ℝᵈ)` has a
representative that is continuous on `(T₀, T₁) × ℝᵈ`. It is unique, so that `u(t, x)` makes sense at
every point.

## Main results

* `exists_continuousOn_of_forall_nhds`: continuous representatives can be glued.
* `IsSolutionPath.exists_continuousOn`: the continuous representative.
* `exists_abs_le_rpow_mul_norm`: the bound `|u(t, x)| ≤ C (t − T₀)^{−d/4} ‖f‖₂` at every point.
* `exists_abs_sub_le_mul_norm`: **Hölder continuity** with a scale-invariant bound by `‖f‖₂`.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure] {U : Set X}

/-- An inequality between functions continuous on an open set that holds almost everywhere on it
holds everywhere on it. -/
theorem le_of_ae_le_of_continuousOn (hU : IsOpen U) {f g : X → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : ∀ᵐ x ∂μ.restrict U, f x ≤ g x) {x : X} (hx : x ∈ U) :
    f x ≤ g x := by
  have h1 : (fun x ↦ max (f x) (g x)) =ᵐ[μ.restrict U] g := h.mono fun x hx ↦ max_eq_right hx
  exact (le_max_left _ _).trans (Measure.eqOn_open_of_ae_eq h1 hU (hf.sup hg) hg hx).le

/-- **Gluing of continuous representatives**: a function that near every point of an open set is
a.e. equal to a continuous function is a.e. equal to a function that is continuous on the open
set. -/
theorem exists_continuousOn_of_forall_nhds [BorelSpace X] [SecondCountableTopology X]
    (hU : IsOpen U) {u : X → ℝ} (h : ∀ z ∈ U, ∃ V : Set X, IsOpen V ∧ z ∈ V ∧
      ∃ v : X → ℝ, ContinuousOn v V ∧ u =ᵐ[μ.restrict V] v) :
    ∃ w : X → ℝ, ContinuousOn w U ∧ u =ᵐ[μ.restrict U] w := by
  have h' : ∀ z ∈ U, ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧
      ∃ v : X → ℝ, ContinuousOn v V ∧ u =ᵐ[μ.restrict V] v := fun z hz ↦ by
    obtain ⟨V, hV, hzV, v, hv, huv⟩ := h z hz
    exact ⟨V ∩ U, inter_subset_right, hV.inter hU, ⟨hzV, hz⟩, v, hv.mono inter_subset_left,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left huv⟩
  obtain ⟨w, huw, hw⟩ := exists_ae_eq_forall_eqOn hU h'
  refine ⟨w, continuousOn_of_forall_continuousAt fun z hz ↦ ?_, huw⟩
  obtain ⟨V, hVU, hV, hzV, v, hv, huv⟩ := h' z hz
  exact ((hv.congr (hw V hVU hV v hv huv)).continuousAt (hV.mem_nhds hzV))

end General

variable {d : ℕ+}

/-- The zero function is a bounded weight. -/
theorem isBoundedWeight_zero : IsBoundedWeight 0 fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) :=
  ⟨contDiff_const, ⟨0, by simp⟩, by simp⟩

/-- The mean of `u²` over a cylinder by the norm of the initial value. -/
theorem IsSolutionPath.laverage_sq_le {T₀ T₁ lam Lam B : ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsSolutionPath T₀ T₁ A u Du uc)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (h0 : T₀ ≤ z.1 - R ^ 2)
    (h1 : z.1 ≤ T₁) :
    ((⨍⁻ y in cylinder z R, ENNReal.ofReal (u y ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
      ‖uc T₀‖ / √(volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * √(R ^ (d : ℕ))⁻¹ := by
  have hT : T₀ < T₁ := by nlinarith [sq_pos_of_pos hR]
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    h.isWeakSolution.1.memLp.aestronglyMeasurable
  have hsub : Ioo (z.1 - R ^ 2) z.1 ⊆ Ioo T₀ T₁ := Ioo_subset_Ioo h0 h1
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.isWeakSolution.1.memLp
  have hle := h.isWeakSolution.ae_eLpNorm_le hA (Lp.memLp (uc T₀))
    (h.hasInitialValue (left_mem_Ico.2 hT))
  have key := laverage_sq_le_of_weight (u := u) (z := z) (Y := ‖uc T₀‖) isBoundedWeight_zero hR
    (norm_nonneg _) (by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ioc,
        Measure.prod_restrict]
      exact hum.mono_measure (Measure.restrict_mono (prod_mono hsub Subset.rfl) le_rfl)) (by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle,
        ae_restrict_of_ae_restrict_of_subset hsub hslice] with t k1 k2
      simp only [Real.exp_zero, one_mul]
      refine ⟨k2, k1.trans_eq ?_⟩
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)])
  simpa using key

/-- **The continuous representative** of a solution on `(T₀, T₁) × ℝᵈ`. -/
theorem IsSolutionPath.exists_continuousOn {T₀ T₁ lam Lam : ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsSolutionPath T₀ T₁ A u Du uc)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) :
    ∃ w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn w (Ioo T₀ T₁ ×ˢ univ) ∧
      u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] w := by
  obtain ⟨α, C, hα, -, -, hol⟩ := exists_holder_representative_of_isWeakSolution d hA.lam_pos Lam 0
  refine exists_continuousOn_of_forall_nhds (isOpen_Ioo.prod isOpen_univ) fun z₀ hz₀ ↦ ?_
  have h0 : T₀ < z₀.1 := hz₀.1.1
  have h1 : z₀.1 < T₁ := hz₀.1.2
  set ε := min ((T₁ - z₀.1) / 2) ((z₀.1 - T₀) / 64) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (T₁ - z₀.1) / 2 := min_le_left _ _
  have hε2 : ε ≤ (z₀.1 - T₀) / 64 := min_le_right _ _
  set z : ℝ × EuclideanSpace ℝ (Fin d) := (z₀.1 + ε, z₀.2) with hzd
  have hza : z.1 = z₀.1 + ε := rfl
  have ha0 : 0 < z₀.1 - T₀ := by linarith
  set R := √(z₀.1 - T₀) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 ha0
  have hR2 : R ^ 2 = z₀.1 - T₀ := Real.sq_sqrt ha0.le
  obtain ⟨v, hv1, hv2⟩ := hol T₀ T₁ ⊤ A 0 u Du 0 h.isWeakSolution hA z R hR0 (by linarith)
    (by linarith) (subset_univ _) (by simp)
  refine ⟨Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4), isOpen_Ioo.prod isOpen_ball,
    ⟨⟨?_, by linarith⟩, mem_ball_self (by positivity)⟩, v,
    (continuous_of_le_parabolicDist hα hv2).continuousOn,
    ae_restrict_of_ae_restrict_of_subset (prod_mono Ioo_subset_Ioc_self Subset.rfl) hv1⟩
  rw [div_pow, hR2]
  linarith

/-- The slices of the continuous representative are the values of the path at every time. -/
theorem IsSolutionPath.coeFn_ae_eq {T₀ T₁ : ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsSolutionPath T₀ T₁ A u Du uc) (hw : ContinuousOn w (Ioo T₀ T₁ ×ˢ univ))
    (huw : u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] w) {t : ℝ} (ht : t ∈ Ioo T₀ T₁) :
    uc t =ᵐ[volume] fun x ↦ w (t, x) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at huw
  have h1 : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), (fun x ↦ u (s, x)) =ᵐ[volume] fun x ↦ w (s, x) :=
    Measure.ae_ae_of_ae_prod huw
  obtain ⟨s, hs, hlim, hae⟩ := h.exists_seq_tendsto (Ioo_subset_Ioc_self ht) h1
  filter_upwards [hae, ae_all_iff.2 fun n ↦ (hs n).2] with x j1 j2
  have h2 : ContinuousAt w (t, x) :=
    hw.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  refine tendsto_nhds_unique j1 ((h2.tendsto.comp (hlim.prodMk_nhds
    (tendsto_const_nhds (x := x)))).congr fun n ↦ (j2 n).symm)

/-- **The bound from `L²` to `L^∞` at every point**: `|u(t, x)| ≤ C (t − T₀)^{−d/4} ‖u(T₀)‖₂` for
the continuous representative. -/
theorem exists_abs_le_rpow_mul_norm (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsSolutionPath T₀ T₁ A u Du uc →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ContinuousOn w (Ioo T₀ T₁ ×ˢ univ) → u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] w →
      ∀ z ∈ Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
        |w z| ≤ C * (z.1 - T₀) ^ (-((d : ℝ) / 4)) * ‖uc T₀‖ := by
  obtain ⟨C, K, hC, -, hb⟩ := exists_ae_abs_le_exp_mul_eLpNorm d hlam Lam
  refine ⟨C, hC, fun T₀ T₁ A u w Du uc hu hA hw huw z hz ↦ ?_⟩
  have hT : T₀ < T₁ := hz.1.1.trans hz.1.2
  have hc : ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ (y.1 - T₀) ^ (-((d : ℝ) / 4)))
      (Ioo T₀ T₁ ×ˢ univ) :=
    ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (sub_pos.2 hy.1.1).ne'
  refine le_of_ae_le_of_continuousOn (μ := volume) (isOpen_Ioo.prod isOpen_univ) hw.abs
    (g := fun z ↦ C * (z.1 - T₀) ^ (-((d : ℝ) / 4)) * ‖uc T₀‖)
    ((continuousOn_const.mul hc).mul continuousOn_const) ?_ hz
  filter_upwards [huw, hb T₀ T₁ A u Du _ _ 0 hu.isWeakSolution hA (Lp.memLp (uc T₀))
    (hu.hasInitialValue (left_mem_Ico.2 hT)) isBoundedWeight_zero] with y h1 h2
  rw [← h1]
  simpa [Lp.norm_def] using h2

/-- **Hölder continuity of solutions** with initial values in `L²(ℝᵈ)`: on the cylinder of radius
`R/4`, the continuous representative satisfies
`|u(x) − u(y)| ≤ C (|x − y| / R)^α R^{−d/2} ‖u(T₀)‖₂`, with the parabolic distance, when the
cylinder of radius `R` is contained in `[T₀, T₁] × ℝᵈ`. -/
theorem exists_abs_sub_le_mul_norm (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsSolutionPath T₀ T₁ A u Du uc →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ContinuousOn w (Ioo T₀ T₁ ×ˢ univ) → u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] w →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
        ∀ x ∈ Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4),
          ∀ y ∈ Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4),
            |w x - w y| ≤ C * (parabolicDist x y / R) ^ α * √(R ^ (d : ℕ))⁻¹ * ‖uc T₀‖ := by
  obtain ⟨α, C, hα, hα1, hC, hol⟩ := exists_holder_representative_of_isWeakSolution d hlam Lam 0
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβd
  have hβ : 0 < β := volume_real_ball_pos d
  refine ⟨α, C / √β, hα, hα1, by positivity,
    fun T₀ T₁ A u w Du uc hu hA hw huw z R hR h0 h1 x hx y hy ↦ ?_⟩
  obtain ⟨v, hv1, hv2⟩ := hol T₀ T₁ ⊤ A 0 u Du 0 hu.isWeakSolution hA z R hR h0 h1
    (subset_univ _) (by simp)
  have hle : (R / 4) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  have hsub : Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (by linarith) h1) (subset_univ _)
  have heq : EqOn w v (Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_Ioo.prod isOpen_ball) (hw.mono hsub)
      (continuous_of_le_parabolicDist hα hv2).continuousOn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huw,
      ae_restrict_of_ae_restrict_of_subset (prod_mono Ioo_subset_Ioc_self Subset.rfl) hv1]
      with x j1 j2
    exact j1.symm.trans j2
  rw [heq hx, heq hy]
  have hp : 0 ≤ (parabolicDist x y / R) ^ α :=
    Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg _ _) hR.le) _
  calc |v x - v y| ≤ C * (parabolicDist x y / R) ^ α *
        (‖uc T₀‖ / √β * √(R ^ (d : ℕ))⁻¹) :=
        (hv2 x y).trans (mul_le_mul_of_nonneg_left (hu.laverage_sq_le hA hR h0 h1)
          (mul_nonneg hC.le hp))
    _ = _ := by ring

end EllipticRegularity.Parabolic
