import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Representative

/-!
# The fundamental solution of a parabolic equation

For bounded measurable elliptic coefficients `A` on `(T₀, T₁) × ℝᵈ` there is a kernel
`Γ(t, x; s, y)` such that the solution of `∂ₜu − ∇·(A ∇u) = 0` on `(s, T₁) × ℝᵈ` with
`u(s) = f ∈ L²(ℝᵈ)` is
`u(t, x) = ∫ Γ(t, x; s, y) f(y) dy`.

## Main definitions

* `IsFundamentalSolution T₀ T₁ A Γ`: the kernel `Γ s (t, x) y` represents the solutions with initial
  time `s`.

## Main results

* `exists_isFundamentalSolution`: **existence of the fundamental solution**.
* `IsFundamentalSolution.ae_eq_kernel`: uniqueness.
* `IsFundamentalSolution.ae_nonneg`: **positivity**.
* `IsFundamentalSolution.integral_le_one`: the integral in `y` is at most one.
* `exists_eLpNorm_kernel_le`: the bound `‖Γ(t, x; s, ·)‖₂ ≤ C (t − s)^{−d/4}`.
* `exists_eLpNorm_kernel_sub_le`: **Hölder continuity** in `(t, x)`, in the norm of `L²(ℝᵈ)`.

## Implementation notes

For a fixed point `(t, x)` the value of the continuous representative of the solution is a bounded
linear functional of `f ∈ L²(ℝᵈ)`. The kernel is given by the Riesz representation theorem, so that
`Γ s (t, x)` is a function of `y` up to null sets, for every `(t, x)`.

## References

* D. G. Aronson, *Non-negative solutions of linear parabolic equations*, Annali della Scuola Normale
  Superiore di Pisa 22 (1968), 607–694.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- **The fundamental solution** of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ`: for every initial time
`s ∈ [T₀, T₁)` and `f ∈ L²(ℝᵈ)`, the function `(t, x) ↦ ∫ Γ(t, x; s, y) f(y) dy` is the continuous
representative of the solution on `(s, T₁) × ℝᵈ` with initial value `f`. The arguments of `Γ` are in
the order `s`, `(t, x)`, `y`. -/
structure IsFundamentalSolution (T₀ T₁ : ℝ)
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The kernel is square integrable in `y`. -/
  memLp : ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ univ, MemLp (Γ s z) 2 volume
  /-- The potentials are continuous. -/
  continuousOn : ∀ s ∈ Ico T₀ T₁, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
    ContinuousOn (fun z ↦ ∫ y, Γ s z y * f y) (Ioo s T₁ ×ˢ univ)
  /-- The potentials are the solutions. -/
  ae_eq : ∀ s ∈ Ico T₀ T₁, ∀ u Du uc, IsSolutionPath s T₁ A u Du uc →
    u =ᵐ[volume.restrict (Ioo s T₁ ×ˢ univ)] fun z ↦ ∫ y, Γ s z y * uc s y

/-- The integral of a product as an inner product in `L²`. -/
private theorem integral_mul_eq_inner {g f : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume)
    (hf : MemLp f 2 volume) : ∫ y, g y * f y = ⟪hg.toLp g, hf.toLp f⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- The integral of a difference times a square integrable function. -/
private theorem integral_sub_mul_eq {g g' f : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume)
    (hg' : MemLp g' 2 volume) (hf : MemLp f 2 volume) :
    ∫ y, (g - g') y * f y = (∫ y, g y * f y) - ∫ y, g' y * f y := by
  rw [← integral_sub (f := fun y ↦ g y * f y) (g := fun y ↦ g' y * f y) (hg.integrable_mul hf)
    (hg'.integrable_mul hf)]
  simp only [Pi.sub_apply, sub_mul]

/-- A square integrable function whose pairings are bounded by the `L²` norm. -/
private theorem eLpNorm_le_of_forall_abs_integral_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : MemLp g 2 volume)
    (h : ∀ f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      |∫ y, g y * f y| ≤ c * ‖f‖) : eLpNorm g 2 volume ≤ ENNReal.ofReal c := by
  have h1 := h (hg.toLp g)
  rw [integral_mul_eq_inner hg (Lp.memLp _), Lp.toLp_coeFn, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at h1
  have h2 : ‖hg.toLp g‖ ≤ c := by
    rcases (norm_nonneg (hg.toLp g)).eq_or_lt with h3 | h3
    · rw [← h3]
      exact hc
    · refine le_of_mul_le_mul_right ?_ h3
      rwa [← sq]
  rw [Lp.norm_toLp] at h2
  exact (ENNReal.le_ofReal_iff_toReal_le hg.eLpNorm_ne_top hc).2 h2

/-- The kernel for one initial time. -/
private theorem exists_kernel {T₀ T₁ lam Lam : ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) :
    ∃ Γ : ℝ × EuclideanSpace ℝ (Fin d) → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ f, ContinuousOn (fun z ↦ ⟪Γ z, f⟫_ℝ) (Ioo T₀ T₁ ×ˢ univ)) ∧
      ∀ u Du uc, IsSolutionPath T₀ T₁ A u Du uc →
        u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] fun z ↦ ⟪Γ z, uc T₀⟫_ℝ := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_abs_le_rpow_mul_norm d hA.lam_pos Lam
  choose u Du uc hu hu0 using fun f ↦ exists_isSolutionPath hT hA f
  choose w hwc huw using fun f ↦ (hu f).exists_continuousOn hA
  have hadd (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : ℝ)
      {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ioo T₀ T₁ ×ˢ univ) :
      w (f + c • g) z = w f z + c * w g z := by
    have h1 := (hu (f + c • g)).ae_eq_of_eq ((hu f).add_const_mul (hu g) hA c) hT hA
      (by rw [hu0, hu0, hu0])
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := w (f + c • g))
      (g := fun z ↦ w f z + c * w g z) ?_ (isOpen_Ioo.prod isOpen_univ) (hwc _)
      ((hwc f).add (continuousOn_const.mul (hwc g))) hz
    filter_upwards [h1, huw (f + c • g), huw f, huw g] with y k1 k2 k3 k4
    rw [← k2, k1, k3, k4]
  set ℓ : ∀ z ∈ Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
      StrongDual ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := fun z hz ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ w f z
        map_add' := fun f g ↦ by simpa using hadd f g 1 hz
        map_smul' := fun c f ↦ by
          have h1 := hadd f f (c - 1) hz
          rw [show f + (c - 1) • f = c • f by rw [sub_smul, one_smul, add_sub_cancel]] at h1
          rw [h1, RingHom.id_apply, smul_eq_mul]
          ring }
      (C * (z.1 - T₀) ^ (-((d : ℝ) / 4))) fun f ↦ by
        simpa [hu0] using hb T₀ T₁ A (u f) (w f) (Du f) (uc f) (hu f) hA (hwc f) (huw f) z hz
  set Γ : ℝ × EuclideanSpace ℝ (Fin d) → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun z ↦ if hz : z ∈ Ioo T₀ T₁ ×ˢ univ then (InnerProductSpace.toDual ℝ _).symm (ℓ z hz) else 0
  have hΓ (f) {z} (hz : z ∈ Ioo T₀ T₁ ×ˢ univ) : ⟪Γ z, f⟫_ℝ = w f z := by
    simp only [Γ, dite_eq_left hz, InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨Γ, fun f ↦ (hwc f).congr fun z hz ↦ hΓ f hz, fun v Dv vc hv ↦ ?_⟩
  have h1 := hv.ae_eq_of_eq (hu (vc T₀)) hT hA (by rw [hu0])
  filter_upwards [h1, huw (vc T₀), ae_restrict_mem (measurableSet_Ioo.prod .univ)] with z k1 k2 k3
  rw [k1, k2, hΓ _ k3]

/-- **Existence of the fundamental solution** for bounded measurable elliptic coefficients. -/
theorem exists_isFundamentalSolution {T₀ T₁ lam Lam : ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) :
    ∃ Γ, IsFundamentalSolution T₀ T₁ A Γ := by
  have h (s : ℝ) (hs : s ∈ Ico T₀ T₁) :=
    exists_kernel hs.2 (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
  choose! Γ h1 h2 using h
  refine ⟨fun s z ↦ Γ s z, fun s _ z _ ↦ Lp.memLp _, fun s hs f hf ↦ ?_, fun s hs u Du uc hu ↦ ?_⟩
  · refine (h1 s hs (hf.toLp f)).congr fun z _ ↦ ?_
    rw [integral_mul_eq_inner (Lp.memLp (Γ s z)) hf, Lp.toLp_coeFn]
  · filter_upwards [h2 s hs u Du uc hu] with z hz
    rw [hz, integral_mul_eq_inner (Lp.memLp (Γ s z)) (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]

namespace IsFundamentalSolution

variable {T₀ T₁ lam Lam : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {Γ Γ' : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ}
  {z : ℝ × EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The potential of a square integrable function is the solution with this initial value. -/
theorem exists_isSolutionPath (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hf : MemLp f 2 volume) :
    ∃ u Du uc, IsSolutionPath s T₁ A u Du uc ∧ uc s = hf.toLp f ∧
      u =ᵐ[volume.restrict (Ioo s T₁ ×ˢ univ)] fun z ↦ ∫ y, Γ s z y * f y := by
  obtain ⟨u, Du, uc, hu, hu0⟩ := Parabolic.exists_isSolutionPath hs.2
    (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl)) (hf.toLp f)
  refine ⟨u, Du, uc, hu, hu0, (h.ae_eq s hs u Du uc hu).trans (.of_forall fun z ↦ ?_)⟩
  refine integral_congr_ae ?_
  rw [hu0]
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

/-- **Uniqueness of the fundamental solution.** -/
theorem ae_eq_kernel (h : IsFundamentalSolution T₀ T₁ A Γ) (h' : IsFundamentalSolution T₀ T₁ A Γ')
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hz : z ∈ Ioo s T₁ ×ˢ univ) : Γ s z =ᵐ[volume] Γ' s z := by
  have hg := (h.memLp s hs z hz).sub (h'.memLp s hs z hz)
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs hg
  have h2 : (fun z' ↦ ∫ y, Γ s z' y * (Γ s z - Γ' s z) y)
      =ᵐ[volume.restrict (Ioo s T₁ ×ˢ univ)] fun z' ↦ ∫ y, Γ' s z' y * (Γ s z - Γ' s z) y := by
    refine h1.symm.trans ((h'.ae_eq s hs u Du uc hu).trans (.of_forall fun z' ↦ ?_))
    refine integral_congr_ae ?_
    rw [hu0]
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [hy]
  have h3 := Measure.eqOn_open_of_ae_eq h2 (isOpen_Ioo.prod isOpen_univ)
    (h.continuousOn s hs _ hg) (h'.continuousOn s hs _ hg) hz
  have h4 : ∫ y, (Γ s z - Γ' s z) y ^ 2 = 0 := by
    have h5 := integral_sub_mul_eq (h.memLp s hs z hz) (h'.memLp s hs z hz) hg
    rw [sub_eq_zero.2 h3] at h5
    simpa only [sq] using h5
  rw [integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) hg.integrable_sq] at h4
  filter_upwards [h4] with y hy
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)

/-- The potential of a nonnegative function is nonnegative. -/
theorem integral_mul_nonneg (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hz : z ∈ Ioo s T₁ ×ˢ univ) (hf : MemLp f 2 volume) (hf0 : ∀ y, 0 ≤ f y) :
    0 ≤ ∫ y, Γ s z y * f y := by
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs hf
  have h2 := hu.isWeakSolution.ae_nonneg (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
    (Lp.memLp (uc s)) (hu.hasInitialValue (left_mem_Ico.2 hs.2)) (by
      rw [hu0]
      filter_upwards [hf.coeFn_toLp] with y hy
      rw [hy]
      exact hf0 y)
  refine le_of_ae_le_of_continuousOn (μ := volume) (isOpen_Ioo.prod isOpen_univ)
    (f := fun _ ↦ (0 : ℝ)) continuousOn_const (h.continuousOn s hs f hf) ?_ hz
  filter_upwards [h1, h2] with y h3 h4
  rwa [← h3]

/-- **Positivity of the fundamental solution.** -/
theorem ae_nonneg (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hz : z ∈ Ioo s T₁ ×ˢ univ) : ∀ᵐ y, 0 ≤ Γ s z y := by
  have hg : MemLp (fun y ↦ max (-Γ s z y) 0) 2 volume := (h.memLp s hs z hz).neg.pos_part
  have h1 := h.integral_mul_nonneg hA hs hz hg fun y ↦ le_max_right _ _
  have e (y) : Γ s z y * max (-Γ s z y) 0 = -max (-Γ s z y) 0 ^ 2 := by
    rcases le_total 0 (Γ s z y) with h2 | h2
    · rw [max_eq_right (neg_nonpos.2 h2)]
      simp
    · rw [max_eq_left (neg_nonneg.2 h2)]
      ring
  simp only [e, integral_neg] at h1
  have h2 := le_antisymm (neg_nonneg.1 h1) (integral_nonneg fun y ↦ sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) hg.integrable_sq] at h2
  filter_upwards [h2] with y hy
  have h3 : max (-Γ s z y) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hy
  linarith [max_eq_right_iff.1 h3]

/-- The integral of the kernel over a set of finite measure is at most one. -/
private theorem setIntegral_le_one (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hz : z ∈ Ioo s T₁ ×ˢ univ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hSf : volume S ≠ ⊤) : ∫ y in S, Γ s z y ≤ 1 := by
  have hf : MemLp (S.indicator fun _ ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hSf)
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs hf
  have h2 := hu.isWeakSolution.isWeakSubsolution.ae_le_of_initial_le
    (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
    (Lp.memLp (uc s)) (hu.hasInitialValue (left_mem_Ico.2 hs.2)) zero_le_one (by
      rw [hu0]
      filter_upwards [hf.coeFn_toLp] with y hy
      rw [hy]
      exact indicator_le_self' (fun _ _ ↦ zero_le_one) y)
  have h3 : ∫ y, Γ s z y * S.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
    refine le_of_ae_le_of_continuousOn (μ := volume) (isOpen_Ioo.prod isOpen_univ)
      (g := fun _ ↦ (1 : ℝ)) (h.continuousOn s hs _ hf) continuousOn_const ?_ hz
    filter_upwards [h1, h2] with y h3 h4
    rwa [← h3]
  rw [← integral_indicator hS]
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun y ↦ ?_)) h3
  by_cases hy : y ∈ S <;> simp [hy]

/-- **The kernel is integrable** in `y`, with integral at most one. -/
theorem integral_le_one (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hz : z ∈ Ioo s T₁ ×ˢ univ) : Integrable (Γ s z) volume ∧ ∫ y, Γ s z y ≤ 1 := by
  have h0 := h.ae_nonneg hA hs hz
  have hm := (h.memLp s hs z hz).aestronglyMeasurable
  have hloc (n : ℕ) : ∫⁻ y in ball 0 (n : ℝ), ENNReal.ofReal (Γ s z y) ≤ 1 := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hi : IntegrableOn (Γ s z) (ball 0 (n : ℝ)) :=
      ((h.memLp s hs z hz).restrict _).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_ae h0)]
    exact ENNReal.ofReal_le_one.2
      (h.setIntegral_le_one hA hs hz measurableSet_ball measure_ball_lt_top.ne)
  have hle : ∫⁻ y, ENNReal.ofReal (Γ s z y) ≤ 1 := by
    have hmono : Monotone fun n : ℕ ↦ ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) :=
      fun m n hmn ↦ ball_subset_ball (by exact_mod_cast hmn)
    rw [← setLIntegral_univ, ← iUnion_ball_nat (0 : EuclideanSpace ℝ (Fin d)),
      setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le hloc
  have hi : Integrable (Γ s z) volume :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (hle.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hi, ENNReal.ofReal_le_one.1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi h0]

end IsFundamentalSolution

/-- **The bound of the kernel in `L²`**: `‖Γ(t, x; s, ·)‖₂ ≤ C (t − s)^{−d/4}`. -/
theorem exists_eLpNorm_kernel_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ univ,
        eLpNorm (Γ s z) 2 volume ≤ ENNReal.ofReal (C * (z.1 - s) ^ (-((d : ℝ) / 4))) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_le_rpow_mul_norm d hlam Lam
  refine ⟨C, hC, fun T₀ T₁ A Γ h hA s hs z hz ↦ ?_⟩
  have h0 : 0 < z.1 - s := sub_pos.2 hz.1.1
  refine eLpNorm_le_of_forall_abs_integral_le (by positivity) (h.memLp s hs z hz) fun f ↦ ?_
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs (Lp.memLp f)
  have h2 := hb s T₁ A u _ Du uc hu (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
    (h.continuousOn s hs f (Lp.memLp f)) h1 z hz
  rwa [hu0, Lp.toLp_coeFn] at h2

/-- **Hölder continuity of the kernel** in `(t, x)`, in the norm of `L²(ℝᵈ)`: on the cylinder of
radius `R/4`, `‖Γ(x; s, ·) − Γ(y; s, ·)‖₂ ≤ C (|x − y| / R)^α R^{−d/2}` with the parabolic distance,
when the cylinder of radius `R` is contained in `[s, T₁] × ℝᵈ`. -/
theorem exists_eLpNorm_kernel_sub_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 → ∀ s ∈ Ico T₀ T₁,
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → s ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
        ∀ x ∈ Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4),
          ∀ y ∈ Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4),
            eLpNorm (Γ s x - Γ s y) 2 volume ≤
              ENNReal.ofReal (C * (parabolicDist x y / R) ^ α * √(R ^ (d : ℕ))⁻¹) := by
  obtain ⟨α, C, hα, hα1, hC, hb⟩ := exists_abs_sub_le_mul_norm d hlam Lam
  refine ⟨α, C, hα, hα1, hC, fun T₀ T₁ A Γ h hA s hs z R hR h0 h1 x hx y hy ↦ ?_⟩
  have hle : (R / 4) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  have hsub : Ioo (z.1 - (R / 4) ^ 2) z.1 ×ˢ ball z.2 (R / 4) ⊆ Ioo s T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (by linarith) h1) (subset_univ _)
  have hp : 0 ≤ (parabolicDist x y / R) ^ α :=
    Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg _ _) hR.le) _
  have hx' := h.memLp s hs x (hsub hx)
  have hy' := h.memLp s hs y (hsub hy)
  refine eLpNorm_le_of_forall_abs_integral_le (by positivity) (hx'.sub hy') fun f ↦ ?_
  obtain ⟨u, Du, uc, hu, hu0, h2⟩ := h.exists_isSolutionPath hA hs (Lp.memLp f)
  have h3 := hb s T₁ A u _ Du uc hu (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl))
    (h.continuousOn s hs f (Lp.memLp f)) h2 z R hR h0 h1 x hx y hy
  rw [hu0, Lp.toLp_coeFn] at h3
  rwa [integral_sub_mul_eq hx' hy' (Lp.memLp f)]

end EllipticRegularity.Parabolic
