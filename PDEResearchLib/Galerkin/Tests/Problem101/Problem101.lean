import PDEResearchLib.Galerkin.Abstract.BasisExistence
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.SolutionOperator
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Separable
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.ParabolicFormProperties
import PDEResearchLib.Galerkin.Abstract.Parabolic.Pointwise

/-!
# Problem 101 (Evans §7.1.2): linear parabolic equations

`∂ₜu + L(t)u = f` in `Ω × (0,T)`, `u = 0` on `∂Ω`, `u(0) = g`, with
`L(t)u = −∇·(Aᵀ∇u) + b·∇u + cu`, `A` uniformly elliptic, `A, b, c` bounded and jointly measurable,
`f ∈ L²(0,T; L²(Ω))`, `g ∈ L²(Ω)`.

**Theorem** (`problem101`). There is a unique `u ∈ L²(0,T; H¹₀(Ω))` with `∂ₜu ∈ L²(0,T; H⁻¹(Ω))`
satisfying `⟨∂ₜu, v⟩ + B_t(u, v) = ∫_Ω f v` for all `v ∈ H¹₀(Ω)` and a.e. `t`, and `ũ(0) = g` for
the continuous `L²(Ω)`-representative `ũ` of `u`.

Proof: the Dirichlet triple `H¹₀(Ω) ⊂ L²(Ω)` (`triple`), the form is a `ParabolicForm`
(`parabolicForm_dirichlet`), and the abstract theorem `exists_unique_pointwiseSolution` applies
(for `Ω = ∅` everything is trivial).

Remarks: `f ∈ L²(Ω_T)` is taken in its Bochner form `f ∈ L²(0,T; L²(Ω))`. Boundedness and `C²`
regularity of `Ω` are not needed and are omitted; `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` is open
(`Ω : Opens _`) and `d ≥ 1` (`[NeZero d]`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped InnerProductSpace RealInnerProductSpace

namespace GalerkinTests

open AbstractGalerkin

section Dirichlet

/-!
### The Dirichlet setting `H¹₀(Ω) ⊂ L²(Ω)` as an abstract Gelfand triple

For an open set `Ω ⊆ ℝᵈ` (no boundedness or boundary regularity needed), using the Sobolev
spaces of the library (`H1Zero`, `Sobolev/Basic/Zero.lean`):

* `H10 Ω = H¹₀(Ω)`, `L2 Ω = L²(Ω)`, `Hinv Ω = H⁻¹(Ω)` (the dual of `H¹₀(Ω)`);
* `emb : H¹₀(Ω) → L²(Ω)` (`HkZero.toLpCLM`), `toHinv : L²(Ω) → H⁻¹(Ω)` (`h ↦ ⟪h, emb ·⟫`), and
  the weak partial derivatives `pd i : H¹₀(Ω) → L²(Ω)` (`WkpSpace.partialDerivLp`);
* `triple Ω` — the abstract `GelfandTriple` (`emb` is injective with dense range,
  `HkZero.eq_zero_of_forall_inner_toLpCLM_eq_zero`);
* `exists_basis_dirichlet` — an abstract Galerkin `Basis` for `Ω ≠ ∅`, `d ≥ 1`, from the
  abstract Gram–Schmidt construction `exists_basis` (`H¹₀(Ω)` is separable, `L²(Ω)` is
  infinite-dimensional: `not_finiteDimensional_Lp_restrict`, `GelfandTriple.not_finiteDimensional`);
* `subsingleton_of_empty` — for `Ω = ∅` both spaces are trivial.
-/

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- `H¹₀(Ω)`. -/
noncomputable abbrev H10 := H1Zero volume Ω ℝ

/-- `L²(Ω)`. -/
noncomputable abbrev L2 := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- `H⁻¹(Ω)`, the dual of `H¹₀(Ω)`. -/
noncomputable abbrev Hinv := H1Neg volume Ω ℝ

/-- The embedding `H¹₀(Ω) ↪ L²(Ω)`. -/
noncomputable abbrev emb : H10 Ω →L[ℝ] L2 Ω := HkZero.toLpCLM ℝ volume Ω 1 ℝ

/-- The embedding `L²(Ω) ↪ H⁻¹(Ω)`, `h ↦ ⟪h, emb ·⟫ = ∫_Ω h v` (`HkNeg.ofLp`). -/
noncomputable abbrev toHinv : L2 Ω →L[ℝ] Hinv Ω := HkNeg.ofLp volume Ω 1 ℝ

@[simp] theorem toHinv_apply (h : L2 Ω) (v : H10 Ω) : toHinv Ω h v = ⟪h, emb Ω v⟫ := rfl

/-- The weak partial derivative `∂ᵢ : H¹₀(Ω) → L²(Ω)`. -/
noncomputable def pd (i : Fin d) : H10 Ω →L[ℝ] L2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun u => u.1.partialDerivLp i le_rfl
      map_add' := fun u v => WkpSpace.partialDerivLp_add i le_rfl u.1 v.1
      map_smul' := fun c u => WkpSpace.partialDerivLp_smul i le_rfl c u.1 } 1
    fun u => by simpa using u.1.norm_partialDerivLp_le i le_rfl

theorem pd_apply (i : Fin d) (u : H10 Ω) : pd Ω i u = u.1.partialDerivLp i le_rfl := rfl

/-- The `H¹` norm: `‖u‖² = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²_{L²}`. -/
theorem norm_sq_eq (u : H10 Ω) : ‖u‖ ^ 2 = ‖emb Ω u‖ ^ 2 + ∑ i, ‖pd Ω i u‖ ^ 2 :=
  WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.1

theorem emb_injective : Function.Injective (emb Ω) := fun u v h =>
  Subtype.ext (WkpSpace.toLp_injective h)

theorem emb_denseRange : DenseRange (emb Ω) := by
  set K := LinearMap.range (emb Ω).toLinearMap
  have hK : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
    HkZero.eq_zero_of_forall_inner_toLpCLM_eq_zero (k := 1) f fun v =>
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ v) hf
  have := Submodule.orthogonal_orthogonal_eq_closure K
  rw [hK, Submodule.bot_orthogonal_eq_top] at this
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 this.symm

/-- The Dirichlet Gelfand triple `H¹₀(Ω) ⊂ L²(Ω)`. -/
noncomputable def triple : GelfandTriple (H10 Ω) (L2 Ω) where
  ι := emb Ω
  injective := emb_injective Ω
  denseRange := emb_denseRange Ω

@[simp] theorem triple_ι : (triple Ω).ι = emb Ω := rfl

/-- A Galerkin basis of `H¹₀(Ω)` for nonempty `Ω` (`d ≥ 1`). -/
theorem exists_basis_dirichlet [NeZero d] (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Nonempty (Basis (triple Ω)) :=
  exists_basis _ ((triple Ω).not_finiteDimensional
    (not_finiteDimensional_Lp_restrict (μ := volume) (F := ℝ) Ω.isOpen hne))

/-- For `Ω = ∅` the spaces are trivial. -/
theorem subsingleton_of_empty (h : ¬ (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Subsingleton (L2 Ω) ∧ Subsingleton (H10 Ω) := by
  have hμ : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [Set.not_nonempty_iff_eq_empty.1 h, Measure.restrict_empty]
  have hL : Subsingleton (L2 Ω) := ⟨fun f g => Lp.ext <| by
    rw [Filter.EventuallyEq, ae_eq_bot.2 hμ]; exact Filter.eventually_bot⟩
  exact ⟨hL, ⟨fun u v => emb_injective Ω (Subsingleton.elim _ _)⟩⟩

end Dirichlet

section Form

/-!
### The divergence-form operator as an abstract form

For coefficients `A(t,x)` (a `d × d` matrix), `b(t,x) ∈ ℝᵈ`, `c(t,x)` on `ℝ × ℝᵈ`, jointly
measurable and bounded by `Λ`:

* `dirichletForm A b c t u v = ∫_Ω (∇u · A ∇v + (b · ∇u) v + c u v)` — the bilinear form of
  `L(t)u = −∇·(Aᵀ∇u) + b·∇u + cu`; at each time it is pde_ai's `parabilinform` for the frozen
  coefficients `coeffsAt h t` (`dirichletForm_eq`), so its bound, bilinearity and Gårding
  inequality are pde_ai's (`parabilinform_bound`, `parabilinform_add_left`, …,
  `half_mul_sq_sub_mul_sq_le_parabilinform`);
* `formCLM` — the same form as a continuous bilinear map on `H¹₀(Ω)` (`formCLM_apply`);
* `parabolicForm_dirichlet` — with uniform ellipticity `θ|ξ|² ≤ ξᵀAξ` on `Ω`, it is an abstract
  `ParabolicForm` (bounded, measurable in `t`, Gårding).
-/

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Bounded, jointly measurable coefficients. -/
structure Coefficients (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Λ : ℝ) : Prop where
  measA : ∀ i j, Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 p.2 i j
  measb : ∀ i, Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 p.2 i
  measc : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => c p.1 p.2
  boundA : ∀ t x i j, |A t x i j| ≤ Λ
  boundb : ∀ t x i, |b t x i| ≤ Λ
  boundc : ∀ t x, |c t x| ≤ Λ

/-- Uniform ellipticity on `Ω` with constant `θ > 0`. -/
def UniformlyElliptic (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ t, ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, ξ i * A t x i j * ξ j

variable {Ω} in
/-- The coefficients frozen at time `t`, as pde_ai's `ParabolicCoeffs`. -/
noncomputable def coeffsAt {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (h : Coefficients A b c Λ) (t : ℝ) : ParabolicCoeffs d where
  a i j x := A t x i j
  b i x := b t x i
  c x := c t x
  aMeasurable i j := (h.measA i j).comp (measurable_const.prodMk measurable_id)
  bMeasurable i := (h.measb i).comp (measurable_const.prodMk measurable_id)
  cMeasurable := h.measc.comp (measurable_const.prodMk measurable_id)

/-- `B_t(u, v) = ∫_Ω (∇u · A ∇v + (b · ∇u) v + c u v)`. -/
noncomputable def dirichletForm (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (u v : H10 Ω) : ℝ :=
  ∫ x in Ω, (∑ i, ∑ j, A t x i j * u.1.partialDerivLp i le_rfl x * v.1.partialDerivLp j le_rfl x)
    + (∑ i, b t x i * u.1.partialDerivLp i le_rfl x * v.1 x)
    + c t x * u.1 x * v.1 x

theorem dirichletForm_eq {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (h : Coefficients A b c Λ) (t : ℝ) (u v : H10 Ω) :
    dirichletForm Ω A b c t u v = parabilinform (coeffsAt h t) u v := rfl

variable {Ω} in
theorem coeffsAt_bdd {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ Λ' : ℝ}
    (h : Coefficients A b c Λ) (t : ℝ) (hΛ : Λ ≤ Λ') : (coeffsAt h t).IsBounded Λ' :=
  ⟨fun i j x => (h.boundA t x i j).trans hΛ, fun i x => (h.boundb t x i).trans hΛ,
    fun x => (h.boundc t x).trans hΛ⟩

/-- The form as a continuous bilinear map on `H¹₀(Ω)`. -/
noncomputable def formCLM {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (h : Coefficients A b c Λ) (t : ℝ) : H10 Ω →L[ℝ] H10 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (parabilinform (coeffsAt h t))
      (parabilinform_add_left _ (coeffsAt_bdd h t le_rfl)) (parabilinform_smul_left _)
      (parabilinform_add_right _ (coeffsAt_bdd h t le_rfl)) (parabilinform_smul_right _))
    (Λ * ((d : ℝ) ^ 2 + d + 1)) fun u v => parabilinform_bound _ _ (coeffsAt_bdd h t le_rfl) u v

theorem formCLM_apply {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (h : Coefficients A b c Λ) (t : ℝ) (u v : H10 Ω) :
    formCLM Ω h t u v = dirichletForm Ω A b c t u v :=
  LinearMap.mkContinuous₂_apply ..

/-- The Dirichlet form of a uniformly elliptic operator is an abstract `ParabolicForm`. -/
theorem parabolicForm_dirichlet {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ θ : ℝ}
    (h : Coefficients A b c Λ) (hell : UniformlyElliptic Ω A θ) :
    ∃ M θ' γ, ParabolicForm (triple Ω) (formCLM Ω h) M θ' γ := by
  have hpara : ∀ t, (coeffsAt h t).IsUniformlyParabolic Ω θ := fun t =>
    ⟨hell.1, ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ξ =>
      (hell.2 t x hx ξ).trans_eq (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by simp only [coeffsAt]; ring)⟩
  refine ⟨Λ * ((d : ℝ) ^ 2 + d + 1), θ / 2,
    θ / 2 + max Λ 1 + max Λ 1 ^ 2 * d / (2 * θ), ⟨fun u v => ?_, fun t u v =>
      parabilinform_bound _ _ (coeffsAt_bdd h t le_rfl) u v, fun t v =>
      half_mul_sq_sub_mul_sq_le_parabilinform _ hell.1 (by positivity) (hpara t)
        (coeffsAt_bdd h t (le_max_left _ 1)) v,
      half_pos hell.1⟩⟩
  -- measurability in `t`: the integrand is jointly measurable (`AEEqFun` representatives)
  have := h.measA; have := h.measb; have := h.measc
  have hm : ∀ g : L2 Ω, Measurable (g : EuclideanSpace ℝ (Fin d) → ℝ) := fun g =>
    (Lp.stronglyMeasurable g).measurable
  have := hm u.1.toLp; have := hm v.1.toLp
  have := fun i => hm (u.1.partialDerivLp i le_rfl)
  have := fun j => hm (v.1.partialDerivLp j le_rfl)
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Ω) (f := fun p =>
    (∑ i, ∑ j, A p.1 p.2 i j * u.1.partialDerivLp i le_rfl p.2 * v.1.partialDerivLp j le_rfl p.2)
      + (∑ i, b p.1 p.2 i * u.1.partialDerivLp i le_rfl p.2 * v.1 p.2)
      + c p.1 p.2 * u.1 p.2 * v.1 p.2) ?_).measurable
  exact Measurable.stronglyMeasurable (by fun_prop)

end Form

section Theorem

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- A solution of Problem 101 in the sense of the problem statement. -/
def IsSolution101 (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → L2 Ω) (g : L2 Ω)
    (T : ℝ) (u : ℝ → H10 Ω) : Prop :=
  MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
  (∃ u' : ℝ → Hinv Ω, MemLp u' 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
    -- `u'` is the weak time derivative of `u` (in `H⁻¹(Ω)`)
    (∀ v : H10 Ω, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, deriv φ t * (∫ x in Ω, emb Ω (u t) x * emb Ω v x)
        = -∫ t in (0 : ℝ)..T, φ t * u' t v) ∧
    -- the weak formulation, for every `v` and a.e. `t`
    ∀ v : H10 Ω, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      u' t v + dirichletForm Ω A b c t (u t) v = ∫ x in Ω, f t x * emb Ω v x) ∧
  -- the initial condition, for the continuous `L²(Ω)`-representative
  ∃ uc : ℝ → L2 Ω, ContinuousOn uc (Icc 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), uc t = emb Ω (u t)) ∧ uc 0 = g

/-- **Problem 101**: existence and uniqueness of weak solutions of linear parabolic equations. -/
theorem problem101 [NeZero d] {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Λ θ : ℝ}
    (hcoef : Coefficients A b c Λ) (hell : UniformlyElliptic Ω A θ) {T : ℝ} (hT : 0 < T)
    {f : ℝ → L2 Ω} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (g : L2 Ω) :
    (∃ u, IsSolution101 Ω A b c f g T u) ∧
      ∀ u₁ u₂, IsSolution101 Ω A b c f g T u₁ → IsSolution101 Ω A b c f g T u₂ →
        u₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] u₂ := by
  have hi : ∀ p q : L2 Ω, ⟪p, q⟫ = ∫ x in Ω, p x * q x := fun p q => by
    rw [MeasureTheory.L2.inner_def]; simp [mul_comm]
  have e : ∀ t v, toHinv Ω (f t) v = ∫ x in Ω, f t x * emb Ω v x := fun t v => by
    rw [toHinv_apply, hi]
  have key : ∀ u, IsSolution101 Ω A b c f g T u ↔
      IsPointwiseSolution (triple Ω) (formCLM Ω hcoef) (fun t => toHinv Ω (f t)) g T u := by
    intro u
    refine and_congr_right fun hu => and_congr (exists_congr fun u' =>
      and_congr_right fun hu' => and_congr ?_ ?_) ?_
    · rw [hasWeakLineDeriv_dual_iff_C1 (f := fun t => (triple Ω).jι (u t))
        ((triple Ω).jι.integrable_comp (hu.integrable one_le_two)) (hu'.integrable one_le_two)]
      simp only [GelfandTriple.jι_apply, triple_ι, hi]
    · simp only [formCLM_apply, e]
    · simp only [triple_ι]
  simp only [key]
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨B⟩ := exists_basis_dirichlet Ω hne
    obtain ⟨M, θ', γ, ha⟩ := parabolicForm_dirichlet Ω hcoef hell
    exact exists_unique_pointwiseSolution _ B ha hT ((toHinv Ω).comp_memLp' hf) g
  · haveI := (subsingleton_of_empty Ω hne).2
    -- `ε` is given: elaborating `MemLp.zero` against the expected type with its instances still
    -- pending unfolds `MemLp` over `H⁻¹(Ω)` (as for the dual of any submodule in Mathlib)
    refine ⟨⟨0, MemLp.zero, ⟨0, MemLp.zero (ε := Hinv Ω),
      hasWeakLineDeriv_zero.congr_ae (.of_forall fun t => by simp) EventuallyEq.rfl,
      fun v => .of_forall fun t => by simp [Subsingleton.elim v 0, -HkZero.toLpCLM_apply]⟩,
      fun _ => g, continuousOn_const,
      .of_forall fun t => (subsingleton_of_empty Ω hne).1.elim _ _, rfl⟩,
      fun _ _ _ _ => .of_forall fun t => Subsingleton.elim _ _⟩

end Theorem

end GalerkinTests
