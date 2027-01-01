import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.EnergySource
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.ZeroTrace
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Comparison with frozen coefficients

A weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` is compared with the solution `h` of the equation
`∇·(A₀ ∇h) = 0` with a constant matrix `A₀` and the same boundary values. The gradient of `u − h` is
controlled by the data and by the oscillation of `A`.

## Main results

* `IsWeakSolution.sub_affine`: the equation of `u − ℓ` for an affine function `ℓ`.
* `IsWeakSolution.toReal_eLpNorm_weakFDeriv_sub_le`: the **comparison estimate**.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u h : E → ℝ} {lam Lam B : ℝ}

/-- An affine function has a constant weak differential. -/
theorem memWkp_affine (hΩ : volume (Ω : Set E) ≠ ⊤) (hΩb : Bornology.IsBounded (Ω : Set E)) (c : ℝ)
    (l : E →L[ℝ] ℝ) (z : E) :
    MemWkp volume Ω 2 1 (fun x ↦ c + l (x - z)) ∧
      weakFDeriv volume Ω (fun x ↦ c + l (x - z)) =ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ l := by
  have hd : ∀ x, HasFDerivAt (fun x ↦ c + l (x - z)) l x := fun x ↦
    (l.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_add c
  have h1 : HasWeakFDeriv volume Ω (fun x ↦ c + l (x - z)) fun _ ↦ l := by
    have h2 := hasWeakFDeriv_of_contDiff (μ := volume) (Ω := Ω)
      (contDiff_const.add (l.contDiff.comp (contDiff_id.sub contDiff_const)) :
        ContDiff ℝ 1 fun x ↦ c + l (x - z))
    rwa [funext fun x ↦ (hd x).fderiv] at h2
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall z
  refine ⟨memWkp_one_iff.2 ⟨MemLp.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop)) (|c| + ‖l‖ * R) ?_, _, h1, memLp_const l⟩,
    h1.weakFDeriv_ae_eq⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((l.le_opNorm _).trans ?_))
  gcongr
  exact mem_closedBall_iff_norm.1 (hR hx)

/-- **Subtracting an affine function.** If `u` solves `−∇·(A ∇u) + b·∇u = f − ∇·F`, then
`u − c − ℓ(x − z)` solves the equation with the data `f − ℓ(b)` and `F − A ∇ℓ − F₀`, for every
constant vector `F₀`. -/
theorem IsWeakSolution.sub_affine (hu : IsWeakSolution Ω A b f F u)
    (hA : IsEllipticCoeff Ω lam Lam A)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : LocallyIntegrableOn f Ω)
    (hF : MemLp F 2 (volume.restrict Ω)) (c : ℝ) (l : E →L[ℝ] ℝ) (z F₀ : E) :
    IsWeakSolution Ω A b (fun x ↦ f x - l (b x))
      (fun x ↦ F x - A x ((InnerProductSpace.toDual ℝ E).symm l) - F₀)
      fun x ↦ u x - (c + l (x - z)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨ha, hDa⟩ := memWkp_affine hΩ hΩb c l z
  set ξ := (InnerProductSpace.toDual ℝ E).symm l with hξ
  refine ⟨hu.1.sub ha, fun φ ↦ ?_⟩
  have hφ : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hDφ : MemLp (fderiv ℝ φ) 2 (volume.restrict (Ω : Set E)) :=
    ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).restrict _
  have hpair {G : E → E} (hG : MemLp G 2 (volume.restrict (Ω : Set E))) :
      Integrable (fun x ↦ fderiv ℝ φ x (G x)) (volume.restrict (Ω : Set E)) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDφ hG)
  have hAξ : MemLp (fun x ↦ A x ξ) 2 (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound (hA.aestronglyMeasurable.apply_continuousLinearMap ξ) (Lam * ‖ξ‖) (by
      filter_upwards [hA.upper] with x hx
      exact ((A x).le_opNorm ξ).trans (by gcongr))
  have hlb : MemLp (fun x ↦ l (b x)) 2 (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound (l.continuous.comp_aestronglyMeasurable hb) (‖l‖ * B) (by
      filter_upwards [hB] with x hx
      exact (l.le_opNorm _).trans (by gcongr))
  have i1 : Integrable (fun x ↦ fderiv ℝ φ x (A x (weakGrad Ω u x)) +
      weakFDeriv volume Ω u x (b x) * φ x) (volume.restrict (Ω : Set E)) :=
    (hpair (hA.memLp_flux hu.1)).add ((memLp_drift hb hB hu.1).integrable_mul hφ)
  have i2 : Integrable (fun x ↦ fderiv ℝ φ x (A x ξ) + l (b x) * φ x)
      (volume.restrict (Ω : Set E)) := (hpair hAξ).add (hlb.integrable_mul hφ)
  have i3 : Integrable (fun x ↦ f x * φ x + fderiv ℝ φ x (F x)) (volume.restrict (Ω : Set E)) := by
    refine Integrable.add ?_ (hpair hF)
    exact ((TestFunction.integrable_smul (μ := volume) φ hf).restrict (s := (Ω : Set E))).congr
      (ae_of_all _ fun x ↦ mul_comm (φ x) (f x))
  have h0 : ∫ x in Ω, fderiv ℝ φ x F₀ = 0 := by
    have h1 := (hasWeakFDeriv_const (μ := volume) (Ω := Ω) (1 : ℝ)).2 F₀
    simpa using h1.2.2 φ
  have h1 : weakForm Ω A b (fun x ↦ u x - (c + l (x - z))) φ =
      weakForm Ω A b u φ - ∫ x in Ω, (fderiv ℝ φ x (A x ξ) + l (b x) * φ x) := by
    rw [weakForm, weakForm, ← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (ha.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq, hDa] with x hx hx2
    have hx' : weakFDeriv volume Ω (fun x ↦ u x - (c + l (x - z))) x =
        weakFDeriv volume Ω u x - l :=
      hx.trans (congrArg (weakFDeriv volume Ω u x - ·) hx2)
    simp only [weakGrad]
    rw [hx']
    simp only [map_sub, sub_apply, ← hξ]
    ring
  have h2 : dataForm Ω (fun x ↦ f x - l (b x)) (fun x ↦ F x - A x ξ - F₀) φ =
      dataForm Ω f F φ - ∫ x in Ω, (fderiv ℝ φ x (A x ξ) + l (b x) * φ x) := by
    have h3 := integral_sub (i3.sub i2) (hpair (memLp_const F₀))
    rw [h0, sub_zero] at h3
    rw [dataForm, dataForm, ← integral_sub i3 i2]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) h3
    simp only [Pi.sub_apply, map_sub]
    ring
  rw [h1, h2, hu.2 φ]

/-- **Comparison with frozen coefficients.** Let `u` solve `−∇·(A ∇u) + b·∇u = f − ∇·F` and let `h`
solve `∇·(A₀ ∇h) = 0` with the same boundary values. If `|A − A₀| ≤ ω`, then
`lam ‖∇(u − h)‖₂ ≤ ‖F‖₂ + S ‖f‖_q + (ω + B P) ‖∇u‖₂`, where `S` and `P` are the constants of the
Sobolev inequality in `L^r`, `1/r + 1/q = 1`, and of Poincaré's inequality in `H¹₀(Ω)`. -/
theorem IsWeakSolution.toReal_eLpNorm_weakFDeriv_sub_le {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1]
    {S P : ℝ≥0} {ω : ℝ} {A₀ : E →L[ℝ] E}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω))
    (hP : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v 2 (volume.restrict Ω) ≤
      P * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω))
    (hu : IsWeakSolution Ω A b f F u) (hh : IsWeakSolution Ω (fun _ ↦ A₀) 0 0 0 h)
    (hA : IsEllipticCoeff Ω lam Lam A) (hA₀ : IsEllipticCoeff Ω lam Lam fun _ ↦ A₀)
    (hω : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖A x - A₀‖ ≤ ω) (hω0 : 0 ≤ ω)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hB0 : 0 ≤ B)
    (hf : MemLp f q (volume.restrict Ω)) (hF : MemLp F 2 (volume.restrict Ω))
    (hz : MemWkpZero volume Ω 2 1 fun x ↦ u x - h x) :
    lam * (eLpNorm (weakFDeriv volume Ω fun x ↦ u x - h x) 2 (volume.restrict Ω)).toReal ≤
      (eLpNorm F 2 (volume.restrict Ω)).toReal + S * (eLpNorm f q (volume.restrict Ω)).toReal +
        (ω + B * P) * (eLpNorm (weakFDeriv volume Ω u) 2 (volume.restrict Ω)).toReal := by
  have hlam := hA.lam_pos
  set ν := volume.restrict (Ω : Set E) with hν
  set g : E → ℝ := fun x ↦ u x - h x with hg
  set Dg := weakFDeriv volume Ω g with hDg
  set Du := weakFDeriv volume Ω u with hDu
  have mDg : MemLp Dg 2 ν := hz.memWkp.memLp_weakFDeriv le_rfl
  have mDu : MemLp Du 2 ν := hu.1.memLp_weakFDeriv le_rfl
  have mg : MemLp g 2 ν := hz.memWkp.memLp
  have hr0 : r ≠ 0 := by
    rintro rfl
    simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv 0 q 1
  have mgr : MemLp g r ν := (memLp_iff_eLpNorm_of_ne_zero hr0).2
    ((hS _ hz).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top mDg.eLpNorm_lt_top))
  set a := (eLpNorm Dg 2 ν).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  -- the two equations tested with `u - h`
  have hS' : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r ν ≤
      S * (eLpNorm v 2 ν + eLpNorm (weakFDeriv volume Ω v) 2 ν) := fun v hv ↦
    (hS v hv).trans (by gcongr; exact le_add_self)
  have e1 := hu.integral_eq_of_memWkpZero hS' hA hb hB hf hF hz
  have e2 := hh.integral_eq_of_memWkpZero (r := 2) (q := 2) (S := 1) (B := 0)
    (fun v _ ↦ by simp) hA₀ aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
    MemLp.zero MemLp.zero hz
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero, integral_zero] at e2
  have hpair {G : E → E} (hG : MemLp G 2 ν) : Integrable (fun x ↦ Dg x (G x)) ν :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 mDg hG)
  have mfl := hA.memLp_flux hu.1
  have mfl₀ := hA₀.memLp_flux hu.1
  have mfh := hA₀.memLp_flux hh.1
  have mdr := memLp_drift hb hB hu.1
  have igf : Integrable (fun x ↦ g x * f x) ν := mgr.integrable_mul hf
  have igb : Integrable (fun x ↦ g x * Du x (b x)) ν := mg.integrable_mul mdr
  have hgrad : ∀ᵐ x ∂ν, weakGrad Ω g x = weakGrad Ω u x - weakGrad Ω h x := by
    filter_upwards [((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hh.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq] with x hx
    have hx' : weakFDeriv volume Ω g x = weakFDeriv volume Ω u x - weakFDeriv volume Ω h x := hx
    simp only [weakGrad, hx', map_sub]
  -- the energy of `u - h`
  have h1 : lam * a ^ 2 ≤ ∫ x, Dg x (A₀ (weakGrad Ω g x)) ∂ν := by
    rw [ha, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two mDg, ← integral_const_mul]
    refine integral_mono_ae (mDg.integrable_norm_pow two_ne_zero |>.const_mul lam)
      (hpair (hA₀.memLp_flux hz.memWkp)) ?_
    filter_upwards [hA₀.lower] with x hx
    have h2 := hx (weakGrad Ω g x)
    rwa [real_inner_comm, inner_weakGrad, norm_weakGrad] at h2
  have h2 : ∫ x, Dg x (A₀ (weakGrad Ω g x)) ∂ν = (∫ x, Dg x (F x) ∂ν) + (∫ x, g x * f x ∂ν) -
      (∫ x, g x * Du x (b x) ∂ν) - ∫ x, Dg x ((A x - A₀) (weakGrad Ω u x)) ∂ν := by
    have h3 : ∫ x, Dg x (A₀ (weakGrad Ω g x)) ∂ν =
        (∫ x, Dg x (A₀ (weakGrad Ω u x)) ∂ν) - ∫ x, Dg x (A₀ (weakGrad Ω h x)) ∂ν := by
      rw [← integral_sub (hpair mfl₀) (hpair mfh)]
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx, map_sub, map_sub]
    have h4 : ∫ x, Dg x ((A x - A₀) (weakGrad Ω u x)) ∂ν =
        (∫ x, Dg x (A x (weakGrad Ω u x)) ∂ν) - ∫ x, Dg x (A₀ (weakGrad Ω u x)) ∂ν := by
      rw [← integral_sub (hpair mfl) (hpair mfl₀)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [sub_apply, map_sub]
    rw [integral_add (hpair mfl) igb, integral_add (hpair hF) igf] at e1
    rw [h3, h4, e2]
    linarith
  -- the four terms
  have t1 : ∫ x, Dg x (F x) ∂ν ≤ a * (eLpNorm F 2 ν).toReal := by
    rw [ha, ← ENNReal.toReal_mul]
    refine le_trans (integral_mono (hpair hF) (mDg.norm.integrable_mul hF.norm) fun x ↦ ?_)
      ((integral_mul_le_toReal (r := 2) (q := 2) mDg.norm hF.norm).trans_eq ?_)
    · exact (le_abs_self _).trans ((Dg x).le_opNorm _)
    · rw [eLpNorm_norm _ mDg.aestronglyMeasurable, eLpNorm_norm _ hF.aestronglyMeasurable]
  have t2 : ∫ x, g x * f x ∂ν ≤ a * (S * (eLpNorm f q ν).toReal) := by
    refine (integral_mul_le_toReal mgr hf).trans ?_
    rw [ENNReal.toReal_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have h3 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top mDg.eLpNorm_ne_top) (hS _ hz)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm] at h3
  have hgP : (eLpNorm g 2 ν).toReal ≤ P * a := by
    have h3 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top mDg.eLpNorm_ne_top) (hP _ hz)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h3
  set U := (eLpNorm Du 2 ν).toReal with hU
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have t3 : -∫ x, g x * Du x (b x) ∂ν ≤ a * (B * P * U) := by
    have h3 : -∫ x, g x * Du x (b x) ∂ν ≤ B * ∫ x, ‖g x‖ * ‖Du x‖ ∂ν := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono_ae igb.neg ((mg.norm.integrable_mul mDu.norm).const_mul B) ?_
      filter_upwards [hB] with x hx
      calc -(g x * Du x (b x)) ≤ ‖g x‖ * ‖Du x (b x)‖ := by
            rw [← norm_mul]
            exact neg_le_abs _
        _ ≤ ‖g x‖ * (‖Du x‖ * B) := by gcongr; exact (Du x).le_opNorm_of_le hx
        _ = _ := by ring
    have h4 : ∫ x, ‖g x‖ * ‖Du x‖ ∂ν ≤ P * a * U := by
      refine (integral_mul_le_toReal (r := 2) (q := 2) mg.norm mDu.norm).trans ?_
      rw [eLpNorm_norm _ mg.aestronglyMeasurable, eLpNorm_norm _ mDu.aestronglyMeasurable,
        ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_right hgP hU0
    calc _ ≤ B * (P * a * U) := h3.trans (by gcongr)
      _ = _ := by ring
  have t4 : -∫ x, Dg x ((A x - A₀) (weakGrad Ω u x)) ∂ν ≤ a * (ω * U) := by
    have i4 : Integrable (fun x ↦ Dg x ((A x - A₀) (weakGrad Ω u x))) ν :=
      hpair (mfl.sub mfl₀)
    have h3 : -∫ x, Dg x ((A x - A₀) (weakGrad Ω u x)) ∂ν ≤ ω * ∫ x, ‖Dg x‖ * ‖Du x‖ ∂ν := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono_ae i4.neg ((mDg.norm.integrable_mul mDu.norm).const_mul ω) ?_
      filter_upwards [hω] with x hx
      calc -(Dg x ((A x - A₀) (weakGrad Ω u x))) ≤ ‖Dg x ((A x - A₀) (weakGrad Ω u x))‖ :=
            neg_le_abs _
        _ ≤ ‖Dg x‖ * (ω * ‖weakGrad Ω u x‖) :=
            (Dg x).le_opNorm_of_le ((A x - A₀).le_of_opNorm_le hx _)
        _ = _ := by rw [norm_weakGrad]; ring
    have h4 : ∫ x, ‖Dg x‖ * ‖Du x‖ ∂ν ≤ a * U := by
      refine (integral_mul_le_toReal (r := 2) (q := 2) mDg.norm mDu.norm).trans_eq ?_
      rw [eLpNorm_norm _ mDg.aestronglyMeasurable, eLpNorm_norm _ mDu.aestronglyMeasurable,
        ENNReal.toReal_mul]
    calc _ ≤ ω * (a * U) := h3.trans (by gcongr)
      _ = _ := by ring
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    rw [h2] at h1
    calc a * (lam * a) = lam * a ^ 2 := by ring
      _ ≤ a * (eLpNorm F 2 ν).toReal + a * (S * (eLpNorm f q ν).toReal) + a * (B * P * U) +
          a * (ω * U) := by linarith
      _ = _ := by ring

end EllipticRegularity
