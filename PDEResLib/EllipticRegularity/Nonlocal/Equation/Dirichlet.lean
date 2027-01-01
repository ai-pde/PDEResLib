import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.Existence
import PDEResLib.EllipticRegularity.Nonlocal.Equation.MaximumPrinciple

/-!
# The Dirichlet problem for nonlocal equations

The Dirichlet problem `L_K u = f` in a bounded open set `Ω`, `u = g` outside `Ω`, has a unique weak
solution, for every kernel of order `2s` comparable to `|x − y|^{−d−2s}`, symmetric or not. No
regularity of `Ω` is needed, and the exterior data `g` is of local energy near the closure of `Ω`
and integrable against `(1 + |y|)^{−d−2s}`.

## Main definitions

* `IsNonlocalDirichletSol s Ω K f g u`: `u` is a weak solution of the Dirichlet problem.

## Main results

* `exists_isNonlocalDirichletSol`: existence.
* `IsNonlocalDirichletSol.ae_eq`: uniqueness.
* `IsNonlocalDirichletSol.ae_le`: comparison of solutions.
* `IsNonlocalDirichletSol.isNonlocalWeakSol`: solutions are weak solutions in `Ω`.

## References

* M. Felsinger, M. Kassmann, P. Voigt, *The Dirichlet problem for nonlocal operators*, Math. Z. 279
  (2015).
-/

open MeasureTheory Metric Set Filter PDEResLib TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f f₁ f₂ g g₁ g₂ u u₁ u₂ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Weak solutions of the Dirichlet problem** `L_K u = f` in `Ω`, `u = g` outside `Ω`: the
difference `u − g` is in the energy space, and the equation holds for all test functions in the
energy space. -/
structure IsNonlocalDirichletSol (s : ℝ) (Ω : Set E) (K : E → E → ℝ) (f g u : E → ℝ) : Prop where
  /-- The exterior condition. -/
  exterior : IsDirichletTest s Ω (u - g)
  /-- The equation. -/
  equation : ∀ φ, IsDirichletTest s Ω φ → nonlocalForm K u φ = ∫ x, f x * φ x

/-- Solutions of the Dirichlet problem are of local energy where the data is. -/
theorem IsNonlocalDirichletSol.hasLocalEnergy (hs : 0 < s)
    (h : IsNonlocalDirichletSol s Ω K f g u) (hg : HasLocalEnergy s Ω' g) :
    HasLocalEnergy s Ω' u := by
  simpa using (h.exterior.toHasGlobalEnergy.hasLocalEnergy hs Ω').add hg

/-- **Solutions of the Dirichlet problem are weak solutions** in `Ω`. -/
theorem IsNonlocalDirichletSol.isNonlocalWeakSol (hs : 0 < s)
    (h : IsNonlocalDirichletSol s Ω K f g u) (hg : HasLocalEnergy s Ω' g) (hΩ : Ω ⊆ Ω') :
    IsNonlocalWeakSol s Ω K f u :=
  ⟨(h.hasLocalEnergy hs hg).mono hΩ, fun φ hφ ↦ h.equation φ hφ.isDirichletTest⟩

/-- **Comparison for the Dirichlet problem**: `f₁ ≤ f₂` in `Ω` and `g₁ ≤ g₂` outside `Ω` imply
`u₁ ≤ u₂` a.e. -/
theorem IsNonlocalDirichletSol.ae_le (hd : 0 < d) (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hg₁ : HasLocalEnergy s Ω' g₁)
    (hg₂ : HasLocalEnergy s Ω' g₂) (hf₁ : MemLp f₁ 2 (volume.restrict Ω))
    (hf₂ : MemLp f₂ 2 (volume.restrict Ω)) (h₁ : IsNonlocalDirichletSol s Ω K f₁ g₁ u₁)
    (h₂ : IsNonlocalDirichletSol s Ω K f₂ g₂ u₂) (hf : ∀ᵐ x ∂volume.restrict Ω, f₁ x ≤ f₂ x)
    (hg : ∀ᵐ x : E, x ∉ Ω → g₁ x ≤ g₂ x) : ∀ᵐ x : E, u₁ x ≤ u₂ x := by
  refine ae_le_of_nonlocalForm_le hd hs hΩ hΩm hΩ' hcl hK (h₁.hasLocalEnergy hs hg₁)
    (h₂.hasLocalEnergy hs hg₂) (hg.mono fun x hx hxΩ ↦ ?_) fun φ hφ hφ0 ↦ ?_
  · have e₁ := h₁.exterior.zero x hxΩ
    have e₂ := h₂.exterior.zero x hxΩ
    simp only [Pi.sub_apply] at e₁ e₂
    linarith [hx hxΩ]
  · have hset : ∀ f : E → ℝ, ∫ x, f x * φ x = ∫ x in Ω, f x * φ x := fun f ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hφ.zero x hx, mul_zero]).symm
    have hφ2 := hφ.memLp.restrict Ω
    rw [h₁.equation φ hφ, h₂.equation φ hφ, hset, hset]
    exact integral_mono_ae (hf₁.integrable_mul hφ2) (hf₂.integrable_mul hφ2)
      (hf.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (hφ0 x))

/-- **Uniqueness for the Dirichlet problem**. -/
theorem IsNonlocalDirichletSol.ae_eq (hd : 0 < d) (hs : 0 < s) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hg : HasLocalEnergy s Ω' g)
    (hf : MemLp f 2 (volume.restrict Ω)) (h₁ : IsNonlocalDirichletSol s Ω K f g u₁)
    (h₂ : IsNonlocalDirichletSol s Ω K f g u₂) : u₁ =ᵐ[volume] u₂ := by
  filter_upwards [h₁.ae_le hd hs hΩ hΩm hΩ' hcl hK hg hg hf hf h₂ (.of_forall fun _ ↦ le_rfl)
    (.of_forall fun _ _ ↦ le_rfl), h₂.ae_le hd hs hΩ hΩm hΩ' hcl hK hg hg hf hf h₁
    (.of_forall fun _ ↦ le_rfl) (.of_forall fun _ _ ↦ le_rfl)] with x h1 h2
  exact le_antisymm h1 h2

/-- The form is additive in the first argument, on functions of local energy. -/
theorem HasLocalEnergy.nonlocalForm_add_left (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasLocalEnergy s Ω u) (hg : HasLocalEnergy s Ω g) (hΩ : IsOpen Ω)
    (hφ : IsNonlocalTest s Ω φ) :
    nonlocalForm K (u + g) φ = nonlocalForm K u φ + nonlocalForm K g φ := by
  unfold nonlocalForm
  rw [← mul_add, ← integral_add (integrable_nonlocalIntegrand hs hK hu hΩ hφ)
    (integrable_nonlocalIntegrand hs hK hg hΩ hφ)]
  congr 2
  funext z
  simp only [nonlocalIntegrand, Pi.add_apply]
  ring

/-- The form is additive in the second argument, for a function of local energy. -/
theorem HasLocalEnergy.nonlocalForm_add_right (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) {ψ : E → ℝ} (hφ : IsNonlocalTest s Ω φ)
    (hψ : IsNonlocalTest s Ω ψ) :
    nonlocalForm K u (φ + ψ) = nonlocalForm K u φ + nonlocalForm K u ψ := by
  unfold nonlocalForm
  rw [← mul_add, ← integral_add (integrable_nonlocalIntegrand hs hK hu hΩ hφ)
    (integrable_nonlocalIntegrand hs hK hu hΩ hψ)]
  congr 2
  funext z
  simp only [nonlocalIntegrand, Pi.add_apply]
  ring

/-- The pairing with `f ∈ L²(Ω)` is bounded: `|∫_Ω f φ| ≤ N (∫_Ω f² + 1)` if `∫ φ² ≤ N²`. -/
theorem abs_setIntegral_mul_le (hf : MemLp f 2 (volume.restrict Ω)) (hφ : MemLp φ 2 volume)
    {N : ℝ} (hN : 0 < N) (h : ∫ x, φ x ^ 2 ≤ N ^ 2) :
    |∫ x in Ω, f x * φ x| ≤ ((∫ x in Ω, f x ^ 2) + 1) * N := by
  have h1 := hf.integrable_sq.const_mul N
  have h2 := (hφ.restrict Ω).integrable_sq.const_mul N⁻¹
  have h3 : ∫ x in Ω, φ x ^ 2 ≤ N ^ 2 :=
    (setIntegral_le_integral hφ.integrable_sq (.of_forall fun x ↦ sq_nonneg _)).trans h
  have h4 : |∫ x in Ω, f x * φ x| ≤ ∫ x in Ω, (N * f x ^ 2 + N⁻¹ * φ x ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h1.add h2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f x), ← sq_abs (φ x)]
    have h5 : N * |f x| ^ 2 + N⁻¹ * |φ x| ^ 2 - 2 * (|f x| * |φ x|) =
        N⁻¹ * (N * |f x| - |φ x|) ^ 2 := by field_simp; ring
    have h6 : 0 ≤ N⁻¹ * (N * |f x| - |φ x|) ^ 2 := by positivity
    have h7 : 0 ≤ |f x| * |φ x| := by positivity
    linarith
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at h4
  have h5 : N⁻¹ * ∫ x in Ω, φ x ^ 2 ≤ N := by
    rw [inv_mul_le_iff₀ hN]
    exact h3.trans_eq (sq N)
  linarith

/-- A linear functional on a subspace which is bounded on nonzero vectors is continuous. -/
theorem _root_.Submodule.exists_continuousLinearMap_of_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (S : Submodule ℝ H) (L : S →ₗ[ℝ] ℝ) (C : ℝ)
    (h : ∀ v : S, 0 < ‖v‖ → |L v| ≤ C * ‖v‖) : ∃ ℓ : S →L[ℝ] ℝ, ∀ v, ℓ v = L v :=
  ⟨L.mkContinuous C fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · exact h v (norm_pos_iff.2 hv), fun _ ↦ rfl⟩

/-- The norm of the energy space is the norm of `H^s(ℝᵈ)`. -/
theorem norm_dirichletSubmodule (v : dirichletSubmodule s Ω) :
    ‖v‖ = ‖(v : GlobalEnergySpace d s)‖ := rfl

/-- The data of the Dirichlet problem on test functions is bounded by the norm in `H^s(ℝᵈ)`. -/
theorem exists_abs_dirichletData_le (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω') (hK : IsNonlocalKernel s lam Lam A K)
    (hg : HasLocalEnergy s Ω' g) (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ C : ℝ, ∀ (v : GlobalEnergySpace d s) (φ : E → ℝ), IsDirichletTest s Ω φ →
      (v : E → ℝ) =ᵐ[volume] φ → 0 < ‖v‖ →
        |(∫ x in Ω, f x * φ x) - nonlocalForm K g φ| ≤ C * ‖v‖ := by
  obtain ⟨B, hB, hbound⟩ := hg.exists_abs_nonlocalForm_le hs.1 hK hΩ' hΩ.isCompact_closure hcl
  have hle : ∀ {t : ℝ≥0∞} {n : ℝ}, t ≠ ⊤ → 0 ≤ n → t.toReal ^ 2 ≤ n ^ 2 → t ≤ ENNReal.ofReal n :=
    fun {t n} ht hn h1 ↦ by
      rw [← ENNReal.ofReal_toReal ht]
      exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq h1 hn)
  refine ⟨(∫ x in Ω, f x ^ 2) + 1 + B, fun v φ hφ hv hn ↦ ?_⟩
  have h1 : ∫ x, φ x ^ 2 ≤ ‖v‖ ^ 2 :=
    le_trans (integral_congr_ae (hv.mono fun x hx ↦ congrArg (· ^ 2) hx)).ge
      (integral_sq_le_norm_sq hs v)
  have h0 : gagliardoSq s φ ≤ ‖v‖ ^ 2 := by
    rw [hφ.gagliardoSq_eq, ← fracDiffENorm_congr_ae (ae_restrict_of_ae hv),
      ← (hasGlobalEnergy_coe hs v).gagliardoSq_eq]
    exact gagliardoSq_le_norm_sq hs v
  have h2 := abs_setIntegral_mul_le hf hφ.memLp hn h1
  have h3 := hbound φ (hφ.isNonlocalTest hΩ hcl)
    (closure_mono (Function.support_subset_iff'.2 hφ.zero)) ‖v‖ hn
    (hle hφ.memLp.eLpNorm_ne_top hn.le (by rwa [toReal_eLpNorm_sq_eq_integral hφ.memLp]))
    (hle hφ.energy.ne hn.le (by rwa [← hφ.gagliardoSq_eq]))
  have h4 := abs_sub (∫ x in Ω, f x * φ x) (nonlocalForm K g φ)
  linarith

/-- The data of the Dirichlet problem as a linear functional on the energy space. -/
theorem exists_dirichletFunctionalₗ (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hg : HasLocalEnergy s Ω' g)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ L : dirichletSubmodule s Ω →ₗ[ℝ] ℝ, ∀ (v : dirichletSubmodule s Ω) (φ : E → ℝ),
      ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ →
        L v = (∫ x in Ω, f x * φ x) - nonlocalForm K g φ := by
  set c : dirichletSubmodule s Ω → E → ℝ := fun v ↦
    Ω.indicator ((v : GlobalEnergySpace d s) : E → ℝ)
  have hc : ∀ v : dirichletSubmodule s Ω,
      ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] c v :=
    fun v ↦ (isDirichletTest_indicator hs hΩm v).1
  have hcD : ∀ v, IsDirichletTest s Ω (c v) := fun v ↦ (isDirichletTest_indicator hs hΩm v).2
  have hcT : ∀ v, IsNonlocalTest s Ω' (c v) := fun v ↦ (hcD v).isNonlocalTest hΩ hcl
  have hcf : ∀ v, Integrable (fun x ↦ f x * c v x) (volume.restrict Ω) := fun v ↦
    hf.integrable_mul ((hcD v).memLp.restrict Ω)
  -- the value depends only on the a.e. class
  have hval : ∀ {φ ψ : E → ℝ}, φ =ᵐ[volume] ψ → (∫ x in Ω, f x * φ x) - nonlocalForm K g φ =
      (∫ x in Ω, f x * ψ x) - nonlocalForm K g ψ := fun {φ ψ} h ↦ by
    rw [nonlocalForm_congr_ae_right h, integral_congr_ae (g := fun x ↦ f x * ψ x)
      ((ae_restrict_of_ae h).mono fun x hx ↦ congrArg (f x * ·) hx)]
  have hadd : ∀ v w, c (v + w) =ᵐ[volume] c v + c w := fun v w ↦
    (hc _).symm.trans ((coeFn_add_globalEnergySpace (v : GlobalEnergySpace d s) w).trans
      ((hc v).add (hc w)))
  have hsmul : ∀ (a : ℝ) v, c (a • v) =ᵐ[volume] fun x ↦ a * c v x := fun a v ↦
    (hc _).symm.trans ((coeFn_smul_globalEnergySpace a (v : GlobalEnergySpace d s)).trans
      ((hc v).mono fun x hx ↦ congrArg (a * ·) hx))
  refine ⟨{ toFun := fun v ↦ (∫ x in Ω, f x * c v x) - nonlocalForm K g (c v)
            map_add' := fun v w ↦ (hval (hadd v w)).trans ?_
            map_smul' := fun a v ↦ (hval (hsmul a v)).trans ?_ },
    fun v φ hφ ↦ hval ((hc v).symm.trans hφ)⟩
  · rw [hg.nonlocalForm_add_right hs.1 hK hΩ' (hcT v) (hcT w)]
    simp only [Pi.add_apply, mul_add]
    rw [integral_add (hcf v) (hcf w)]
    ring
  · rw [nonlocalForm_const_mul_right]
    simp only [mul_left_comm (f _) a]
    rw [integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_sub]

/-- **The data of the Dirichlet problem as a bounded functional** on the energy space. -/
theorem exists_dirichletFunctional (hs : s ∈ Ioo (0 : ℝ) 1) (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hg : HasLocalEnergy s Ω' g)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ ℓ : dirichletSubmodule s Ω →L[ℝ] ℝ, ∀ (v : dirichletSubmodule s Ω) (φ : E → ℝ),
      ((v : GlobalEnergySpace d s) : E → ℝ) =ᵐ[volume] φ →
        ℓ v = (∫ x in Ω, f x * φ x) - nonlocalForm K g φ := by
  obtain ⟨L, hL⟩ := exists_dirichletFunctionalₗ hs hΩ hΩm hΩ' hcl hK hg hf
  obtain ⟨C, hC⟩ := exists_abs_dirichletData_le hs hΩ hΩ' hcl hK hg hf
  have hb : ∀ v, 0 < ‖v‖ → |L v| ≤ C * ‖v‖ := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := isDirichletTest_indicator hs hΩm v
    rw [hL v _ h1]
    exact hC (v : GlobalEnergySpace d s) _ h2 h1 hv
  obtain ⟨ℓ, hℓ⟩ := (dirichletSubmodule s Ω).exists_continuousLinearMap_of_bound L C hb
  exact ⟨ℓ, fun v φ hφ ↦ (hℓ v).trans (hL v φ hφ)⟩

/-- The norm of the embedding of the energy space in `L²`. -/
theorem norm_dirichletToLp_sq (hs : s ∈ Ioo (0 : ℝ) 1) (v : dirichletSubmodule s Ω) :
    ‖dirichletToLp s Ω v‖ ^ 2 = ∫ x, ((v : GlobalEnergySpace d s) : E → ℝ) x ^ 2 := by
  rw [← toReal_eLpNorm_sq_eq_integral (hasGlobalEnergy_coe hs (v : GlobalEnergySpace d s)).memLp,
    ← eLpNorm_restrict_coe_top, dirichletToLp_apply, Lp.norm_def]

/-- Elements of the energy space with zero `L²` norm vanish. -/
theorem eq_zero_of_ae_eq_zero (hs : s ∈ Ioo (0 : ℝ) 1) (v : GlobalEnergySpace d s)
    (h : (v : E → ℝ) =ᵐ[volume] 0) : v = 0 := by
  have h1 := norm_sq_le_two_mul hs v
  have hv := hasGlobalEnergy_coe hs v
  have h2 : ∫ x, (v : E → ℝ) x ^ 2 = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (h.mono fun x hx ↦ by simp [hx]), integral_zero]
  have h3 : gagliardoSq s (v : E → ℝ) = 0 := by
    rw [hv.gagliardoSq_eq, fracDiffENorm_congr_ae (ae_restrict_of_ae h),
      ← (hv.congr_ae h).gagliardoSq_eq]
    simp [gagliardoSq]
  rw [h2, h3, add_zero, mul_zero] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

/-- **Uniqueness in the energy space**: `E(v, w) = 0` for all `w` only for `v = 0`. -/
theorem eq_zero_of_forall_nonlocalForm_eq_zero (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hK : IsNonlocalKernel s lam Lam A K)
    (v : dirichletSubmodule s Ω) (hv : ∀ w : dirichletSubmodule s Ω,
      nonlocalForm K (v : GlobalEnergySpace d s) (w : GlobalEnergySpace d s) = 0) : v = 0 := by
  obtain ⟨h1, h2⟩ := isDirichletTest_indicator hs hΩm v
  have h0 : IsDirichletTest s Ω (0 : E → ℝ) :=
    ⟨by simpa [Pi.zero_def] using h2.toHasGlobalEnergy.const_mul 0, fun _ _ ↦ rfl⟩
  have h3 : IsNonlocalDirichletSol s Ω K 0 0
      (Ω.indicator ((v : GlobalEnergySpace d s) : E → ℝ)) := by
    refine ⟨by rwa [sub_zero], fun φ hφ ↦ ?_⟩
    obtain ⟨w, hw⟩ := hφ.exists_coe_ae_eq hs hΩm
    rw [← nonlocalForm_congr_ae_left h1, ← nonlocalForm_congr_ae_right hw, hv]
    simp
  have h4 : IsNonlocalDirichletSol s Ω K 0 0 (0 : E → ℝ) :=
    ⟨by rwa [sub_zero], fun φ _ ↦ by simp [nonlocalForm, nonlocalIntegrand]⟩
  exact Subtype.ext (eq_zero_of_ae_eq_zero hs _ (h1.trans (h3.ae_eq hd hs.1 hΩ hΩm isOpen_univ
    (subset_univ _) hK (h0.toHasGlobalEnergy.hasLocalEnergy hs.1 univ) MemLp.zero h4)))

/-- The Fredholm alternative for a bounded form with Gårding's inequality on a closed subspace. -/
theorem _root_.Submodule.exists_forall_eq_of_garding {H W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (S : Submodule ℝ H) [CompleteSpace S] (B : H →L[ℝ] H →L[ℝ] ℝ) {ι : S →L[ℝ] W}
    (hι : IsCompactOperator ι) {β σ : ℝ} (hβ : 0 < β)
    (hB : ∀ v : S, β * ‖v‖ ^ 2 ≤ B v v + σ * ‖ι v‖ ^ 2)
    (hinj : ∀ u : S, (∀ v : S, B u v = 0) → u = 0) (ℓ : S →L[ℝ] ℝ) :
    ∃ u : S, ∀ v : S, B u v = ℓ v :=
  (existsUnique_forall_eq_of_garding (B := B.bilinearComp S.subtypeL S.subtypeL) hι hβ hB hinj
    ℓ).exists

/-- **Gårding's inequality in the energy space**. -/
theorem norm_sq_le_nonlocalFormCLM (hs : s ∈ Ioo (0 : ℝ) 1) (hK : IsNonlocalKernel s lam Lam A K)
    (v : dirichletSubmodule s Ω) :
    lam / 8 * ‖v‖ ^ 2 ≤ nonlocalFormCLM hs hK (v : GlobalEnergySpace d s) v +
      (lam / 4 + A / lam) * ‖dirichletToLp s Ω v‖ ^ 2 := by
  have hlam := hK.lam_pos
  have h1 := gagliardoSq_le_nonlocalForm hK (hasGlobalEnergy_coe hs (v : GlobalEnergySpace d s))
  have h2 := mul_le_mul_of_nonneg_left (norm_sq_le_two_mul hs (v : GlobalEnergySpace d s))
    (by positivity : 0 ≤ lam / 8)
  rw [nonlocalFormCLM_apply, norm_dirichletToLp_sq hs, norm_dirichletSubmodule]
  linarith

/-- **Solvability in the energy space**: every bounded functional is represented by the form. -/
theorem exists_forall_nonlocalForm_eq (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hK : IsNonlocalKernel s lam Lam A K)
    (ℓ : dirichletSubmodule s Ω →L[ℝ] ℝ) :
    ∃ w : dirichletSubmodule s Ω, ∀ v : dirichletSubmodule s Ω,
      nonlocalForm K (w : GlobalEnergySpace d s) (v : GlobalEnergySpace d s) = ℓ v := by
  have hlam := hK.lam_pos
  obtain ⟨w, hw⟩ := (dirichletSubmodule s Ω).exists_forall_eq_of_garding (nonlocalFormCLM hs hK)
    (isCompactOperator_dirichletToLp hs hΩ hΩm) (by positivity : 0 < lam / 8)
    (norm_sq_le_nonlocalFormCLM hs hK) (fun v hv ↦
      eq_zero_of_forall_nonlocalForm_eq_zero hd hs hΩ hΩm hK v fun w ↦
        (nonlocalFormCLM_apply hs hK _ _).symm.trans (hv w)) ℓ
  exact ⟨w, fun v ↦ (nonlocalFormCLM_apply hs hK _ _).symm.trans (hw v)⟩

/-- **Existence for the Dirichlet problem**: let `Ω` be bounded and open, `Ω'` an open set
containing the closure of `Ω`, `f ∈ L²(Ω)`, and `g` of local energy in `Ω'`. Then there is a weak
solution of `L_K u = f` in `Ω`, `u = g` outside `Ω`. -/
theorem exists_isNonlocalDirichletSol (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hΩ' : IsOpen Ω') (hcl : closure Ω ⊆ Ω')
    (hK : IsNonlocalKernel s lam Lam A K) (hg : HasLocalEnergy s Ω' g)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : E → ℝ, IsNonlocalDirichletSol s Ω K f g u := by
  obtain ⟨ℓ, hℓ⟩ := exists_dirichletFunctional hs hΩ hΩm hΩ' hcl hK hg hf
  obtain ⟨w, hw⟩ := exists_forall_nonlocalForm_eq hd hs hΩ hΩm hK ℓ
  obtain ⟨h1, h2⟩ := isDirichletTest_indicator hs hΩm w
  refine ⟨Ω.indicator ((w : GlobalEnergySpace d s) : E → ℝ) + g, by rwa [add_sub_cancel_right],
    fun φ hφ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hφ.exists_coe_ae_eq hs hΩm
  have h3 := hw v
  rw [hℓ v φ hv, nonlocalForm_congr_ae_left h1, nonlocalForm_congr_ae_right hv] at h3
  rw [(h2.toHasGlobalEnergy.hasLocalEnergy hs.1 Ω').nonlocalForm_add_left hs.1 hK hg hΩ'
    (hφ.isNonlocalTest hΩ hcl), h3, sub_add_cancel]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hφ.zero x hx, mul_zero]

end EllipticRegularity
