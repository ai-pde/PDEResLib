import PDEResearchLib.Galerkin.Tests.Problem101.Problem101
import PDEResearchLib.Galerkin.Abstract.Hyperbolic.SecondOrder.Uniqueness

/-!
# Problem 102 (Evans §7.2.2): linear hyperbolic equations

`∂ₜₜu + L(t)u = f` in `Ω × (0,T)`, `u = 0` on `∂Ω`, `u(0) = g`, `∂ₜu(0) = h`, with
`L(t)u = −∇·(A∇u) + b·∇u + cu`, `A = Aᵀ` uniformly elliptic and Lipschitz in `t`
(`|aᵢⱼ(t,x) − aᵢⱼ(s,x)| ≤ K|t − s|` for `s, t ∈ [0,T]`, a.e. `x ∈ Ω`), `A, b, c` bounded and jointly
measurable, `f ∈ L²(0,T; L²(Ω))`, `g ∈ H¹₀(Ω)`, `h ∈ L²(Ω)`.

**Theorem** (`problem102`). There is a unique `u ∈ L²(0,T; H¹₀(Ω))` with
`∂ₜu ∈ L²(0,T; L²(Ω))`, `∂ₜ²u ∈ L²(0,T; H⁻¹(Ω))`, `⟨∂ₜ²u, v⟩ + B_t(u, v) = ∫_Ω f v` for all
`v ∈ H¹₀(Ω)` and a.e. `t`, `ũ(0) = g` (continuous `L²(Ω)`-representative of `u`) and `ũ'(0) = h`
(continuous `H⁻¹(Ω)`-representative of `∂ₜu`, with `h ∈ L²(Ω) ⊂ H⁻¹(Ω)`).

Proof: the coefficients are frozen outside `[0, T]` (`A(t) := A(min T (max 0 t))`, which does not
change the problem), the split `principal + lower` is a `SecondOrderForm`
(`secondOrderForm_dirichlet`), and the abstract theorem
`exists_unique_pointwiseSolution_secondOrder` applies (for `Ω = ∅` everything is trivial).

Remarks: `f ∈ L²(Ω_T)` is taken in its Bochner form. Boundedness and `C²` regularity of `Ω` are
not needed and are omitted; `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` is open and `d ≥ 1`
(`[NeZero d]`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped InnerProductSpace RealInnerProductSpace

namespace GalerkinTests

open AbstractGalerkin

section Form

/-!
### The divergence-form operator as a `SecondOrderForm`

Reuses the Dirichlet setting and the form `dirichletForm`/`formCLM` of Problem 101.

* `Coefficients.principal`, `Coefficients.lower`, `dirichletForm_split` — the split
  `(A, b, c) = (A, 0, 0) + (0, b, c)`;
* `secondOrderForm_dirichlet` — with `A` symmetric and Lipschitz in `t`, the split is an abstract
  `SecondOrderForm`.
-/

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

variable {Ω} in
theorem Coefficients.principal {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (h : Coefficients A b c Λ) :
    Coefficients A (fun _ _ _ => 0) (fun _ _ => 0) Λ :=
  ⟨h.measA, fun _ => measurable_const, measurable_const, h.boundA,
    fun t x _ => by simpa using (abs_nonneg _).trans (h.boundc t x),
    fun t x => by simpa using (abs_nonneg _).trans (h.boundc t x)⟩

variable {Ω} in
theorem Coefficients.lower {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (h : Coefficients A b c Λ) :
    Coefficients (fun _ _ _ _ => 0) b c Λ :=
  ⟨fun _ _ => measurable_const, h.measb, h.measc,
    fun t x _ _ => by simpa using (abs_nonneg _).trans (h.boundc t x), h.boundb, h.boundc⟩

variable {Ω} in
private theorem Coefficients.isBounded {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (h : Coefficients A b c Λ) (t : ℝ) : (coeffsAt h t).IsBounded Λ :=
  ⟨fun i j x => h.boundA t x i j, fun i x => h.boundb t x i, fun x => h.boundc t x⟩

theorem dirichletForm_split (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (u v : H10 Ω) {Λ} (h : Coefficients A b c Λ) :
    dirichletForm Ω A b c t u v = dirichletForm Ω A (fun _ _ _ => 0) (fun _ _ => 0) t u v
      + dirichletForm Ω (fun _ _ _ _ => 0) b c t u v := by
  rw [dirichletForm_eq Ω h.principal, dirichletForm_eq Ω h.lower, parabilinform,
    parabilinform,
    ← integral_add (parabilinform_integrand_integrable _ (h.principal.isBounded t) u v)
      (parabilinform_integrand_integrable _ (h.lower.isBounded t) u v), dirichletForm]
  congr 1; ext x; simp [coeffsAt]; ring

variable {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ → EuclideanSpace ℝ
    (Fin d) → Fin d → ℝ}
  {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}

private theorem hpu (u : H10 Ω) (i : Fin d) :
    MemLp (u.1.partialDerivLp i le_rfl : EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  Lp.memLp _

/-- `a₀(t) − a₀(s)` is the form of the (clamped) coefficient difference, bounded by `|K||t − s|`. -/
private theorem lipschitz_principal (h : Coefficients A b c Λ) {K : ℝ}
    (hlip : ∀ s t, ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, |A t x i j - A s x i j| ≤ K * |t - s|)
    (s t : ℝ) (u v : H10 Ω) : |formCLM Ω h.principal t u v - formCLM Ω h.principal s u v|
      ≤ |K| * ((d : ℝ) ^ 2 + d + 1) * |t - s| * ‖u‖ * ‖v‖ := by
  set L := |K| * |t - s|
  have mA : ∀ r i j, Measurable fun x => A r x i j := fun r i j =>
    (h.measA i j).comp (measurable_const.prodMk measurable_id)
  let P : ParabolicCoeffs d :=
    { a := fun i j x => max (-L) (min L (A t x i j - A s x i j)), b := fun _ _ => 0, c := fun _ => 0
      aMeasurable := fun i j =>
        measurable_const.max (measurable_const.min ((mA t i j).sub (mA s i j)))
      bMeasurable := fun _ => measurable_const, cMeasurable := measurable_const }
  have hL : 0 ≤ L := by positivity
  have hP : P.IsBounded L := ⟨fun i j x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩, fun _ _ => by simpa [P], fun _ => by simpa [P]⟩
  have e : formCLM Ω h.principal t u v - formCLM Ω h.principal s u v = parabilinform P u v := by
    rw [formCLM_apply, formCLM_apply, dirichletForm_eq Ω h.principal,
      dirichletForm_eq Ω h.principal, parabilinform, parabilinform, parabilinform,
      ← integral_sub (parabilinform_integrand_integrable _ (h.principal.isBounded t) u v)
        (parabilinform_integrand_integrable _ (h.principal.isBounded s) u v)]
    refine integral_congr_ae ?_
    filter_upwards [hlip s t] with x hx
    simp only [coeffsAt, P, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := abs_le.1 ((hx i j).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)))
    rw [min_eq_right this.2, max_eq_right this.1]; ring
  rw [e]; exact (parabilinform_bound P L hP u v).trans_eq (by ring)

/-- Gårding for the principal part: `θ‖∇v‖² = θ‖v‖² − θ‖ιv‖²`. -/
private theorem mul_norm_sq_sub_mul_norm_sq_le_formCLM (h : Coefficients A b c Λ) {θ : ℝ}
    (hell : UniformlyElliptic Ω A θ) (t : ℝ) (v : H10 Ω) :
    θ * ‖v‖ ^ 2 - θ * ‖(triple Ω).ι v‖ ^ 2 ≤ formCLM Ω h.principal t v v := by
  have hpara : (coeffsAt h.principal t).IsUniformlyParabolic Ω θ :=
    ⟨hell.1, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ξ => (hell.2 t x hx ξ).trans_eq
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [coeffsAt]; ring)⟩
  have h1 := parabilinform_principal_lower _ hpara (fun i j x => h.boundA t x i j) v
  have h2 : ∀ i, ‖pd Ω i v‖ ^ 2 = ∫ x, v.1.partialDerivLp i le_rfl x
      * v.1.partialDerivLp i le_rfl x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun i => norm_sq_eq_integral_mul_self _
  rw [formCLM_apply, dirichletForm_eq Ω h.principal, parabilinform, triple_ι, norm_sq_eq Ω v]
  simp only [coeffsAt, zero_mul, Finset.sum_const_zero, add_zero, h2] at h1 ⊢
  linarith

private theorem meas_lower (h : Coefficients A b c Λ) (u v : H10 Ω) :
    Measurable fun t => formCLM Ω h.lower t u v := by
  have mu : ∀ w : H10 Ω, Measurable (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) := fun w =>
    (Lp.stronglyMeasurable w.1.toLp).measurable
  have mpu : ∀ i, Measurable (u.1.partialDerivLp i le_rfl : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun i => (Lp.stronglyMeasurable _).measurable
  simp only [formCLM_apply Ω h.lower, dirichletForm, zero_mul, Finset.sum_const_zero, zero_add]
  exact (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable
    ((Finset.measurable_sum _ fun i _ => ((h.measb i).mul ((mpu i).comp measurable_snd)).mul
      ((mu v).comp measurable_snd)).add ((h.measc.mul ((mu u).comp measurable_snd)).mul
        ((mu v).comp measurable_snd))))).measurable

/-- `|∫ (b·∇u) v + c u v| ≤ Λ (d + 1) ‖u‖ ‖ιv‖`. -/
private theorem bound_lower (h : Coefficients A b c Λ) (t : ℝ) (u v : H10 Ω) :
    |formCLM Ω h.lower t u v| ≤ Λ * ((d : ℝ) ^ 2 + d + 1) * ‖u‖ * ‖(triple Ω).ι v‖ := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h.boundc 0 0)
  have hu : MemLp u.1 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp u.1.toLp
  have hv : MemLp v.1 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp v.1.toLp
  have hen : ‖emb Ω u‖ ≤ ‖u‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [norm_sq_eq Ω u]; simp [Finset.sum_nonneg])
  have mb : ∀ i, Measurable fun x => b t x i := fun i =>
    (h.measb i).comp (measurable_const.prodMk measurable_id)
  have mc : Measurable fun x => c t x := h.measc.comp (measurable_const.prodMk measurable_id)
  simp only [formCLM_apply Ω h.lower, dirichletForm, triple_ι, zero_mul,
    Finset.sum_const_zero, zero_add]
  have ib := fun i => coeff_integrable _ (mb i) (fun x => h.boundb t x i) _ _ (hpu Ω u i) hv
  have ic := coeff_integrable _ mc (fun x => h.boundc t x) _ _ hu hv
  show |∫ x, _ ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))| ≤ _
  refine (congrArg abs (integral_add (integrable_finsetSum _ fun i _ => ib i) ic)).trans_le ?_
  rw [integral_finsetSum (f := fun i x => b t x i * u.1.partialDerivLp i le_rfl x * v.1 x)
    Finset.univ fun i _ => ib i]
  calc _ ≤ ∑ i, Λ * (‖u‖ * ‖emb Ω v‖) + Λ * (‖u‖ * ‖emb Ω v‖) :=
        (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => (coeff_integral_bound_Lp _ (mb i)
            (fun x => h.boundb t x i) (u.1.partialDerivLp i le_rfl) v.1.toLp).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (u.1.norm_partialDerivLp_le i le_rfl) (norm_nonneg _)) hΛ)))
          ((coeff_integral_bound_Lp _ mc (fun x => h.boundc t x) u.1.toLp v.1.toLp).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hen (norm_nonneg _)) hΛ)))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ Λ * (‖u‖ * ‖emb Ω v‖) := by positivity
      nlinarith [sq_nonneg (d : ℝ)]

/-- With `A` symmetric and Lipschitz in `t`, the principal/lower split is a `SecondOrderForm`. -/
theorem secondOrderForm_dirichlet {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ θ K : ℝ} (h : Coefficients A b c Λ)
    (hell : UniformlyElliptic Ω A θ) (hsymm : ∀ t x i j, A t x i j = A t x j i)
    (hlip : ∀ s t, ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, |A t x i j - A s x i j| ≤ K * |t - s|) :
    ∃ M K' θ' γ, SecondOrderForm (triple Ω) (formCLM Ω h.principal)
      (formCLM Ω h.lower) M K' θ' γ := by
  refine ⟨_, _, θ, θ, fun t u v => ?_, fun t u v => ?_, lipschitz_principal Ω h hlip,
    mul_norm_sq_sub_mul_norm_sq_le_formCLM Ω h hell, hell.1, meas_lower Ω h, bound_lower Ω h⟩
  · rw [formCLM_apply, dirichletForm_eq Ω h.principal]
    exact parabilinform_bound _ _ (h.principal.isBounded t) u v
  · simp only [formCLM_apply, dirichletForm, zero_mul, Finset.sum_const_zero, add_zero]
    congr 1; ext x; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm]; ring

end Form

section Theorem

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- A solution of Problem 102 in the sense of the problem statement. -/
def IsSolution102 (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → L2 Ω) (g : H10 Ω)
    (h : L2 Ω) (T : ℝ) (u : ℝ → H10 Ω) : Prop :=
  MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
  ∃ (u' : ℝ → L2 Ω) (u'' : ℝ → Hinv Ω), MemLp u' 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
    MemLp u'' 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
    -- `u'` is the weak time derivative of `u`
    (∀ v : H10 Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, deriv φ t * (∫ x in Ω, emb Ω (u t) x * emb Ω v x)
        = -∫ t in (0 : ℝ)..T, φ t * (∫ x in Ω, u' t x * emb Ω v x)) ∧
    -- `u''` is the weak time derivative of `u'` (in `H⁻¹(Ω)`)
    (∀ v : H10 Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, deriv φ t * (∫ x in Ω, u' t x * emb Ω v x)
        = -∫ t in (0 : ℝ)..T, φ t * u'' t v) ∧
    -- the weak formulation, for every `v` and a.e. `t`
    (∀ v : H10 Ω, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      u'' t v + dirichletForm Ω A b c t (u t) v = ∫ x in Ω, f t x * emb Ω v x) ∧
    -- the initial position, for the continuous `L²(Ω)`-representative of `u`
    (∃ uc : ℝ → L2 Ω, ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = emb Ω (u t)) ∧ uc 0 = emb Ω g) ∧
    -- the initial velocity, for the continuous `H⁻¹(Ω)`-representative of `u'`
    (∃ wc : ℝ → Hinv Ω, ContinuousOn wc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), wc t = toHinv Ω (u' t)) ∧
      wc 0 = toHinv Ω h)

/-- **Problem 102**: existence and uniqueness of weak solutions of linear hyperbolic equations. -/
theorem problem102 [NeZero d] {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Λ θ K : ℝ}
    (hcoef : Coefficients A b c Λ) (hell : UniformlyElliptic Ω A θ)
    (hsymm : ∀ t x i j, A t x i j = A t x j i) {T : ℝ} (hT : 0 < T)
    (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), ∀ i j,
      |A t x i j - A s x i j| ≤ K * |t - s|)
    {f : ℝ → L2 Ω} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (g : H10 Ω) (h : L2 Ω) :
    (∃ u, IsSolution102 Ω A b c f g h T u) ∧
      ∀ u₁ u₂, IsSolution102 Ω A b c f g h T u₁ → IsSolution102 Ω A b c f g h T u₂ →
        u₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] u₂ := by
  -- freeze the coefficients outside `[0, T]`
  obtain ⟨cl, mcl, hcl, hlcl, hmcl⟩ : ∃ cl : ℝ → ℝ, Measurable cl ∧ (∀ t ∈ Ioc 0 T, cl t = t) ∧
      (∀ s t, |cl t - cl s| ≤ |t - s|) ∧ ∀ t, cl t ∈ Icc 0 T :=
    ⟨fun t => projIcc 0 T hT.le t, (continuous_subtype_val.comp continuous_projIcc).measurable,
      fun t ht => congrArg Subtype.val (projIcc_of_mem _ (Ioc_subset_Icc_self ht)),
      fun s t => abs_projIcc_sub_projIcc _, fun t => (projIcc 0 T hT.le t).2⟩
  have mp : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => (cl p.1, p.2) :=
    (mcl.comp measurable_fst).prodMk measurable_snd
  have hc' : Coefficients (fun t => A (cl t)) (fun t => b (cl t)) (fun t => c (cl t)) Λ :=
    ⟨fun i j => (hcoef.measA i j).comp mp, fun i => (hcoef.measb i).comp mp, hcoef.measc.comp mp,
      fun t => hcoef.boundA _, fun t => hcoef.boundb _, fun t => hcoef.boundc _⟩
  obtain ⟨M, K', θ', γ, ha⟩ := secondOrderForm_dirichlet Ω hc' ⟨hell.1, fun t => hell.2 _⟩
    (fun t => hsymm _) (K := |K|) fun s t => (hlip _ (hmcl s) _ (hmcl t)).mono fun x hx i j =>
      (hx i j).trans (mul_le_mul (le_abs_self K) (hlcl s t) (abs_nonneg _) (abs_nonneg _))
  -- translate the problem into the abstract one
  have hi : ∀ p q : L2 Ω, ⟪p, q⟫ = ∫ x in Ω, p x * q x := fun p q => by
    rw [MeasureTheory.L2.inner_def]; simp [mul_comm]
  have hd : ∀ p, (triple Ω).j p = toHinv Ω p := fun p => rfl
  have hfe : ∀ (z : ℝ → Hinv Ω) (u : ℝ → H10 Ω) v, (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      z t v + dirichletForm Ω (fun t => A (cl t)) (fun t => b (cl t)) (fun t => c (cl t)) t (u t) v
        = ∫ x in Ω, f t x * emb Ω v x) ↔ ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      z t v + dirichletForm Ω A b c t (u t) v = ∫ x in Ω, f t x * emb Ω v x := fun z u v =>
    eventually_congr ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      simp only [dirichletForm, hcl t ht])
  have key : ∀ u, IsSolution102 Ω A b c f g h T u ↔ IsPointwiseSolutionSecondOrder (triple Ω)
      (formCLM Ω hc'.principal) (formCLM Ω hc'.lower) f g h T u := by
    intro u
    refine and_congr_right fun hu => exists_congr fun u' => exists_congr fun u'' =>
      and_congr_right fun hu' => and_congr_right fun hu'' => and_congr ?_ (and_congr ?_ ?_)
    · rw [hasWeakLineDeriv_ι_iff_C1 (triple Ω) (hu.integrable one_le_two)
        (hu'.integrable one_le_two)]
      simp only [triple_ι, hi]
    · rw [hasWeakLineDeriv_dual_iff_C1 (f := fun t => (triple Ω).j (u' t))
        ((triple Ω).j.integrable_comp (hu'.integrable one_le_two)) (hu''.integrable one_le_two)]
      simp only [GelfandTriple.j_apply, triple_ι, hi]
    · simp only [triple_ι, formCLM_apply Ω hc'.principal, formCLM_apply Ω hc'.lower,
        ← dirichletForm_split Ω _ _ _ _ _ _ hc', hi, hd, hfe]
  simp only [key]
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨B⟩ := exists_basis_dirichlet Ω hne
    exact exists_unique_pointwiseSolution_secondOrder _ B ha hT hf g h
  · have := (subsingleton_of_empty Ω hne).1; have := (subsingleton_of_empty Ω hne).2
    -- `ε` is given for the `H⁻¹(Ω)`-valued `z` (see `problem101`)
    refine ⟨⟨0, MemLp.zero, 0, 0, MemLp.zero, MemLp.zero (ε := Hinv Ω),
      hasWeakLineDeriv_zero.congr_ae (.of_forall fun t => by simp) EventuallyEq.rfl,
      hasWeakLineDeriv_zero.congr_ae (.of_forall fun t => by simp) EventuallyEq.rfl,
      fun v => .of_forall fun t => by simp [Subsingleton.elim v 0, -HkZero.toLpCLM_apply],
      ⟨fun _ => (triple Ω).ι g, continuousOn_const, .of_forall fun t => Subsingleton.elim _ _,
        rfl⟩, ⟨fun _ => (triple Ω).j h, continuousOn_const,
        .of_forall fun t => congrArg _ (Subsingleton.elim _ _), rfl⟩⟩,
      fun _ _ _ _ => .of_forall fun t => Subsingleton.elim _ _⟩

end Theorem

end GalerkinTests
