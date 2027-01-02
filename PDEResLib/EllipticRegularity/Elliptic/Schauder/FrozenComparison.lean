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

/-- The differential of a test function is square integrable. -/
theorem memLp_two_fderiv_testFunction (φ : 𝓓(Ω, ℝ)) :
    MemLp (fderiv ℝ φ) 2 (volume.restrict (Ω : Set E)) :=
  ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ)).restrict _

/-- **The difference of two weak solutions** of `−∇·(A ∇u) + b·∇u = f − ∇·F` solves the equation
with the difference of the data, if the fluxes and the drift terms are square integrable. -/
theorem IsWeakSolution.sub_of_memLp {g v : E → ℝ} {G : E → E} (hu : IsWeakSolution Ω A b f F u)
    (hv : IsWeakSolution Ω A b g G v)
    (hAu : MemLp (fun x ↦ A x (weakGrad Ω u x)) 2 (volume.restrict Ω))
    (hAv : MemLp (fun x ↦ A x (weakGrad Ω v x)) 2 (volume.restrict Ω))
    (hbu : MemLp (fun x ↦ weakFDeriv volume Ω u x (b x)) 2 (volume.restrict Ω))
    (hbv : MemLp (fun x ↦ weakFDeriv volume Ω v x (b x)) 2 (volume.restrict Ω))
    (hf : LocallyIntegrableOn f Ω) (hg : LocallyIntegrableOn g Ω)
    (hF : MemLp F 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω)) :
    IsWeakSolution Ω A b (fun x ↦ f x - g x) (fun x ↦ F x - G x) fun x ↦ u x - v x := by
  refine ⟨hu.1.sub hv.1, fun φ ↦ ?_⟩
  have hφ : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hpair {G : E → E} (hG : MemLp G 2 (volume.restrict (Ω : Set E))) :=
    integrable_clm_apply (memLp_two_fderiv_testFunction φ) hG
  have hmul {k : E → ℝ} (hk : LocallyIntegrableOn k Ω) :
      Integrable (fun x ↦ k x * φ x) (volume.restrict (Ω : Set E)) :=
    ((TestFunction.integrable_smul (μ := volume) φ hk).restrict (s := (Ω : Set E))).congr
      (ae_of_all _ fun x ↦ mul_comm (φ x) (k x))
  have h1 := hu.2 φ
  have h2 := hv.2 φ
  rw [weakForm, dataForm] at h1 h2 ⊢
  have h3 := integral_sub ((hpair hAu).add (hbu.integrable_mul hφ))
    ((hpair hAv).add (hbv.integrable_mul hφ))
  have h4 := integral_sub ((hmul hf).add (hpair hF)) ((hmul hg).add (hpair hG))
  refine Eq.trans (integral_congr_ae ?_) (h3.trans ((congrArg₂ (· - ·) h1 h2).trans
    (h4.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))))
  · filter_upwards [((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hv.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq] with x hx
    have hx' : weakFDeriv volume Ω (fun x ↦ u x - v x) x =
        weakFDeriv volume Ω u x - weakFDeriv volume Ω v x := hx
    simp only [weakGrad, hx', map_sub, sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [Pi.add_apply, map_sub]
    ring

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
  have hAξ : MemLp (fun x ↦ A x ξ) 2 (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound (hA.aestronglyMeasurable.apply_continuousLinearMap ξ) (Lam * ‖ξ‖)
      (hA.upper.mono fun x hx ↦ (A x).le_of_opNorm_le hx ξ)
  have hlb : MemLp (fun x ↦ l (b x)) 2 (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound (l.continuous.comp_aestronglyMeasurable hb) (‖l‖ * B)
      (hB.mono fun x hx ↦ l.le_opNorm_of_le hx)
  have hl : IsWeakSolution Ω A b (fun x ↦ l (b x)) (fun x ↦ A x ξ + F₀) fun x ↦
      c + l (x - z) := by
    refine ⟨ha, fun φ ↦ ?_⟩
    have hφ : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
      (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
    have hpair {G : E → E} (hG : MemLp G 2 (volume.restrict (Ω : Set E))) :=
      integrable_clm_apply (memLp_two_fderiv_testFunction φ) hG
    have h0 : ∫ x in Ω, fderiv ℝ φ x F₀ = 0 := by
      simpa using ((hasWeakFDeriv_const (μ := volume) (Ω := Ω) (1 : ℝ)).2 F₀).2.2 φ
    have h1 := integral_add ((hlb.integrable_mul hφ).add (hpair hAξ)) (hpair (memLp_const F₀))
    rw [h0, add_zero] at h1
    refine Eq.trans (integral_congr_ae ?_)
      (h1.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
    · filter_upwards [hDa] with x hx
      simp only [weakGrad, hx, Pi.add_apply, Pi.mul_apply, ← hξ, add_comm]
    · simp only [Pi.add_apply, Pi.mul_apply, map_add, add_assoc]
  simpa only [sub_sub] using hu.sub_of_memLp hl (hA.memLp_flux hu.1) (hA.memLp_flux ha)
    (memLp_drift hb hB hu.1) (memLp_drift hb hB ha) hf
    (IntegrableOn.locallyIntegrableOn (μ := volume) (hlb.integrable one_le_two)) hF
      (hAξ.add (memLp_const F₀))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The **Cauchy–Schwarz inequality** `|∫ L(x)(G(x)) dν| ≤ ‖L‖₂ ‖G‖₂` for a field `L` of linear
forms and a vector field `G`. -/
theorem abs_integral_apply_le [NormedSpace ℝ E] {ν : Measure E} {L : E → E →L[ℝ] ℝ} {G : E → E}
    (hL : MemLp L 2 ν) (hG : MemLp G 2 ν) :
    |∫ x, L x (G x) ∂ν| ≤ (eLpNorm L 2 ν).toReal * (eLpNorm G 2 ν).toReal := by
  rw [← ENNReal.toReal_mul, ← eLpNorm_norm _ hL.aestronglyMeasurable,
    ← eLpNorm_norm _ hG.aestronglyMeasurable]
  exact (norm_integral_le_of_norm_le (hL.norm.integrable_mul hG.norm)
    (ae_of_all _ fun x ↦ (L x).le_opNorm (G x))).trans
      (integral_mul_le_toReal (r := 2) (q := 2) hL.norm hG.norm)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `|f| ≤ c |g|` almost everywhere, then `‖f‖_p ≤ c ‖g‖_p`, in real numbers. -/
theorem toReal_eLpNorm_le_of_ae_le_mul {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedAddCommGroup G₂] {ν : Measure E} {p : ℝ≥0∞} {f : E → G₁} {g : E → G₂} {c : ℝ}
    (hc : 0 ≤ c) (hf : AEStronglyMeasurable f ν) (hg : MemLp g p ν)
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ c * ‖g x‖) :
    (eLpNorm f p ν).toReal ≤ c * (eLpNorm g p ν).toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h p)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h1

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
  set U := (eLpNorm Du 2 ν).toReal with hU
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  -- the two equations tested with `u - h`
  have e1 := hu.integral_eq_of_memWkpZero (r := r) (S := S)
    (fun v hv ↦ (hS v hv).trans (by gcongr; exact le_add_self)) hA hb hB hf hF hz
  have e2 := hh.integral_eq_of_memWkpZero (r := 2) (q := 2) (S := 1) (B := 0)
    (fun v _ ↦ by simp) hA₀ aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp)
    MemLp.zero MemLp.zero hz
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero, integral_zero] at e2
  have hpair {G : E → E} (hG : MemLp G 2 ν) := integrable_clm_apply mDg hG
  have mfl := hA.memLp_flux hu.1
  have mdr := memLp_drift hb hB hu.1
  have mω : MemLp (fun x ↦ (A x - A₀) (weakGrad Ω u x)) 2 ν := mfl.sub (hA₀.memLp_flux hu.1)
  have igf : Integrable (fun x ↦ g x * f x) ν := mgr.integrable_mul hf
  have igb : Integrable (fun x ↦ g x * Du x (b x)) ν := mg.integrable_mul mdr
  rw [integral_add (hpair mfl) igb, integral_add (hpair hF) igf] at e1
  -- the energy of `u - h`
  have h1 : lam * a ^ 2 ≤ ∫ x, (Dg x (A x (weakGrad Ω u x)) -
      Dg x ((A x - A₀) (weakGrad Ω u x)) - Dg x (A₀ (weakGrad Ω h x))) ∂ν := by
    rw [ha, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two mDg, ← integral_const_mul]
    refine integral_mono_ae (mDg.integrable_norm_pow two_ne_zero |>.const_mul lam)
      (((hpair mfl).sub (hpair mω)).sub (hpair (hA₀.memLp_flux hh.1))) ?_
    filter_upwards [hA₀.lower, ((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hh.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq] with x hx hx2
    have hx3 : weakGrad Ω g x = weakGrad Ω u x - weakGrad Ω h x :=
      (congrArg (InnerProductSpace.toDual ℝ E).symm hx2).trans (map_sub _ _ _)
    have h2 := hx (weakGrad Ω g x)
    rw [real_inner_comm, inner_weakGrad, norm_weakGrad, hx3, map_sub, map_sub] at h2
    simpa only [sub_apply, map_sub, sub_sub_cancel] using h2
  have h2 := h1.trans_eq (integral_sub ((hpair mfl).sub (hpair mω)) (hpair (hA₀.memLp_flux hh.1)))
  rw [e2, sub_zero, integral_sub (hpair mfl) (hpair mω)] at h2
  -- the four terms
  have hgS {s : ℝ≥0∞} {T : ℝ≥0} (h3 : eLpNorm g s ν ≤ T * eLpNorm Dg 2 ν) :
      (eLpNorm g s ν).toReal ≤ T * a := by
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top mDg.eLpNorm_ne_top) h3
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h4
  have t1 := (le_abs_self _).trans (abs_integral_apply_le mDg hF)
  have t2 : ∫ x, g x * f x ∂ν ≤ S * a * (eLpNorm f q ν).toReal := by
    refine (integral_mul_le_toReal mgr hf).trans ?_
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_right (hgS (hS _ hz)) ENNReal.toReal_nonneg
  have t3 : ∫ x, g x * -Du x (b x) ∂ν ≤ P * a * (B * U) := by
    refine (integral_mul_le_toReal (r := 2) (q := 2) mg mdr.neg).trans ?_
    rw [ENNReal.toReal_mul]
    exact mul_le_mul (hgS (hP _ hz)) (toReal_eLpNorm_le_of_ae_le_mul hB0
      mdr.neg.aestronglyMeasurable mDu (hB.mono fun x hx ↦ by
        rw [Pi.neg_apply, norm_neg, mul_comm]
        exact (Du x).le_opNorm_of_le hx)) ENNReal.toReal_nonneg (by positivity)
  simp only [mul_neg, integral_neg] at t3
  have t4 := (neg_le_abs _).trans ((abs_integral_apply_le mDg mω).trans
    (mul_le_mul_of_nonneg_left (toReal_eLpNorm_le_of_ae_le_mul hω0 mω.aestronglyMeasurable mDu
      (hω.mono fun x hx ↦ ((A x - A₀).le_of_opNorm_le hx _).trans_eq (by rw [norm_weakGrad]))) ha0))
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

end EllipticRegularity
