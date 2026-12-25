import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PDE.Methods.ODEMethods.Stability

/-!
# Flow Jacobians (Liouville's Formula) and the Continuity Equation

Let `b : ℝⁿ → ℝⁿ` be a `C¹` vector field with flow `φ_t` (`φ_0 = id`, `∂_t φ_t(x) = b(φ_t x)`,
`φ_t ∘ φ_s = φ_{t+s}`). With `J_t(a) = det Dφ_t(a)`:

* **Liouville / Jacobi**: `J_t' = (div b)(φ_t a) J_t`, `J_0 = 1`, hence
  `J_t(a) = exp(∫₀ᵗ div b(φ_s a) ds) > 0` — the Jacobian never vanishes
  (`hasDerivAt_jac`, `jac_eq_exp`, `jac_pos`).
* **Continuity equation**: for a `C¹` solution of `u_t + div(u b) = 0` with `u(·,0) = g`,
  `(d/dt)[u(φ_t a, t) J_t(a)] = 0`, so `u(φ_t a, t) J_t(a) = g(a)` and
  `u(x,t) = g(φ_{−t} x) det Dφ_{−t}(x)` (`transport_identity`, `solution_formula`).

The **matrix variational equation** `∂_t Dφ_t(a) = Db(φ_t a) Dφ_t(a)` and **Jacobi's formula**
`(det M)' = det M · tr(M⁻¹ M')` (for invertible `M`) are the given PDE material of the source
problems and enter as explicit hypotheses (`VariationalEquation`, `JacobiFormula`).
-/

open Filter Topology Set intervalIntegral

namespace Transport

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A global `C¹` flow of the vector field `b`. -/
structure IsFlow (b : E → E) (φ : ℝ → E → E) : Prop where
  init : ∀ x, φ 0 x = x
  hasDerivAt : ∀ t x, HasDerivAt (fun s => φ s x) (b (φ t x)) t
  group : ∀ s t x, φ t (φ s x) = φ (t + s) x
  contDiff : ∀ t, ContDiff ℝ 1 (φ t)

/-- The spatial derivative `Dφ_t(x)`. -/
noncomputable def Dφ (φ : ℝ → E → E) (t : ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (φ t) x

/-- The Jacobian `J_t(x) = det Dφ_t(x)`. -/
noncomputable def jac (φ : ℝ → E → E) (t : ℝ) (x : E) : ℝ :=
  LinearMap.det (Dφ φ t x : E →ₗ[ℝ] E)

/-- The divergence `div b (x) = tr Db(x)`. -/
noncomputable def divergence (b : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ b x : E →ₗ[ℝ] E)

/-- **Matrix variational equation** (given material): `∂_t Dφ_t(a) = Db(φ_t a) Dφ_t(a)`. -/
def VariationalEquation (b : E → E) (φ : ℝ → E → E) : Prop :=
  ∀ t x, HasDerivAt (fun s => Dφ φ s x) ((fderiv ℝ b (φ t x)).comp (Dφ φ t x)) t

/-- **Jacobi's formula** (given material): for a differentiable curve `M` of linear maps with
`M t` invertible, `(det M)'(t) = det M(t) · tr(M(t)⁻¹ M'(t))`. -/
def JacobiFormula (n : ℕ) : Prop :=
  ∀ (M : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (M' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ),
    HasDerivAt M M' t → IsUnit (M t) →
    HasDerivAt (fun s => LinearMap.det (M s : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
      (LinearMap.det (M t : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          ((Ring.inverse (M t) ∘L M' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) t

/-- `Dφ_0 = id`. -/
theorem Dφ_zero {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (x : E) : Dφ φ 0 x = ContinuousLinearMap.id ℝ E := by
  unfold Dφ
  have h : φ 0 = id := funext hφ.init
  rw [h, fderiv_id]

/-- `J_0 = 1`. -/
theorem jac_zero {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (x : E) : jac φ 0 x = 1 := by
  simp only [jac, Dφ_zero hφ, ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- A linear map with nonzero determinant is a unit of `E →L[ℝ] E`. -/
theorem isUnit_of_det_ne_zero {M : E →L[ℝ] E} (h : LinearMap.det (M : E →ₗ[ℝ] E) ≠ 0) :
    IsUnit M := by
  have hiu : IsUnit (LinearMap.det (M : E →ₗ[ℝ] E)) := isUnit_iff_ne_zero.mpr h
  have hiu_lm : IsUnit (M : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det (M : E →ₗ[ℝ] E)).mpr hiu
  let e : E ≃ₗ[ℝ] E := LinearMap.equivOfIsUnitDet hiu
  let e' : E ≃L[ℝ] E := e.toContinuousLinearEquiv
  have hval : (e'.toUnit : E →L[ℝ] E) = M := by
    ext x
    simp [e', e, LinearEquiv.toContinuousLinearEquiv, ContinuousLinearEquiv.toUnit,
      LinearMap.equivOfIsUnitDet_apply]
  exact ⟨e'.toUnit, hval⟩

/-- The spatial derivative of a flow map is always invertible (since `φ_s` is a diffeomorphism
with inverse `φ_{-s}`). -/
theorem isUnit_Dφ {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (s : ℝ) (x : E) :
    IsUnit (Dφ φ s x) := by
  have hd : ∀ r, Differentiable ℝ (φ r) := fun r => (hφ.contDiff r).differentiable one_ne_zero
  have h1 : φ (-s) ∘ φ s = id := funext fun y => by
    simp [Function.comp, hφ.group, neg_add_cancel, hφ.init]
  have h2 : φ s ∘ φ (-s) = id := funext fun y => by
    simp [Function.comp, hφ.group, add_neg_cancel, hφ.init]
  have hc1 : fderiv ℝ (φ (-s) ∘ φ s) x = fderiv ℝ id x := by rw [h1]
  have hc2 : fderiv ℝ (φ s ∘ φ (-s)) (φ s x) = fderiv ℝ id (φ s x) := by
    rw [h2]
  rw [fderiv_comp x (hd (-s)).differentiableAt (hd s).differentiableAt, fderiv_id] at hc1
  rw [fderiv_comp (φ s x) (hd s).differentiableAt (hd (-s)).differentiableAt, fderiv_id] at hc2
  have heq : φ (-s) (φ s x) = x := by
    have := congr_fun h1 x; simp [Function.comp, id] at this; exact this
  rw [heq] at hc2
  -- hc1 : Dφ φ (-s) (φ s x) ∘L Dφ φ s x = id (left inverse)
  -- hc2 : Dφ φ s x ∘L Dφ φ (-s) (φ s x) = id (right inverse)
  rw [isUnit_iff_exists]
  exact ⟨Dφ φ (-s) (φ s x), hc2, hc1⟩

theorem jac_ne_zero {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (s : ℝ) (x : E) :
    jac φ s x ≠ 0 := by
  have hiu := isUnit_Dφ hφ s x
  have hiu_lm : IsUnit ((Dφ φ s x : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    hiu.map ContinuousLinearMap.toLinearMapRingHom.toMonoidHom
  simp only [jac]
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hiu_lm).ne_zero

/-- **Liouville's formula (differential form)**: wherever `J_t(x) ≠ 0`,
`J_t'(x) = div b(φ_t x) · J_t(x)`. -/
theorem hasDerivAt_jac {b : E → E} {φ : ℝ → E → E} (hJ : JacobiFormula n) (hvar : VariationalEquation b φ) {t : ℝ} {x : E}
    (hne : jac φ t x ≠ 0) :
    HasDerivAt (fun s => jac φ s x) (divergence b (φ t x) * jac φ t x) t := by
  have hiu : IsUnit (Dφ φ t x) := isUnit_of_det_ne_zero hne
  have hJ' := hJ (fun s => Dφ φ s x) ((fderiv ℝ b (φ t x)).comp (Dφ φ t x)) t (hvar t x) hiu
  refine hJ'.congr_deriv ?_
  -- Need: jac φ t x * trace(M⁻¹ ∘L (Db ∘L M)) = divergence b (φ t x) * jac φ t x
  rw [mul_comm]
  congr 1
  -- Need: trace((Ring.inverse M ∘L (Db ∘L M) : E →L[ℝ] E) : E →ₗ[ℝ] E) = divergence b (φ t x)
  simp only [divergence]
  rw [show (Ring.inverse (Dφ φ t x) ∘L (fderiv ℝ b (φ t x) ∘L Dφ φ t x) : E →L[ℝ] E) =
    Ring.inverse (Dφ φ t x) * (fderiv ℝ b (φ t x) * Dφ φ t x) from rfl]
  simp only [ContinuousLinearMap.toLinearMap_mul]
  rw [LinearMap.trace_mul_comm]
  rw [mul_assoc, show (↑(Dφ φ t x) : E →ₗ[ℝ] E) * ↑(Ring.inverse (Dφ φ t x)) =
    (↑(Dφ φ t x * Ring.inverse (Dφ φ t x)) : E →ₗ[ℝ] E) from
    (ContinuousLinearMap.toLinearMap_mul _ _).symm]
  rw [Ring.mul_inverse_cancel _ hiu, ContinuousLinearMap.toLinearMap_one, mul_one]

/-- The Jacobian is continuous in time. -/
theorem continuous_jac {b : E → E} {φ : ℝ → E → E} (hvar : VariationalEquation b φ) (x : E) : Continuous (fun s => jac φ s x) := by
  have hcont_Dφ : Continuous (fun s => Dφ φ s x) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hvar t x).continuousAt
  exact ContinuousLinearMap.continuous_det.comp hcont_Dφ

set_option maxHeartbeats 400000 in
/-- **Liouville's formula (integrated)**: for `t ≥ 0`,
`J_t(x) = exp(∫₀ᵗ div b(φ_s x) ds)`; in particular the Jacobian never vanishes. -/
theorem jac_eq_exp {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (hb : ContDiff ℝ 1 b) (hJ : JacobiFormula n)
    (hvar : VariationalEquation b φ) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    jac φ t x = Real.exp (∫ s in (0:ℝ)..t, divergence b (φ s x)) := by
  -- Abbreviations
  set a : ℝ → ℝ := fun s => divergence b (φ s x)
  set A : ℝ → ℝ := fun s => ∫ σ in (0:ℝ)..s, a σ
  set J : ℝ → ℝ := fun s => jac φ s x
  -- Continuity of a(s) = divergence b (φ s x)
  have hφ_cont : Continuous (fun s => φ s x) := by
    rw [continuous_iff_continuousAt]; intro s
    exact (hφ.hasDerivAt s x).continuousAt
  have hfderiv_b_cont : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  -- The trace-of-CLM functional is continuous (linear map on finite-dim space)
  have htrace_cont : Continuous (fun M : E →L[ℝ] E => LinearMap.trace ℝ E (M : E →ₗ[ℝ] E)) := by
    let F : (E →L[ℝ] E) →ₗ[ℝ] ℝ := {
      toFun := fun M => LinearMap.trace ℝ E (M : E →ₗ[ℝ] E)
      map_add' := fun f g => by simp [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c f => by simp [ContinuousLinearMap.toLinearMap_smul, map_smul]
    }
    exact F.continuous_of_finiteDimensional
  have ha_cont : Continuous a := htrace_cont.comp (hfderiv_b_cont.comp hφ_cont)
  -- J is continuous
  have hJ_cont : Continuous J := continuous_jac hvar x
  -- A'(s) = a(s) (FTC)
  have hA_deriv : ∀ s, HasDerivAt A (a s) s := fun s =>
    integral_hasDerivAt_right (ha_cont.intervalIntegrable _ _)
      ha_cont.aestronglyMeasurable.stronglyMeasurableAtFilter ha_cont.continuousAt
  -- Define g(s) = J(s) * exp(-A(s)) - 1
  set g : ℝ → ℝ := fun s => J s * Real.exp (-A s) - 1
  -- g(0) = 0
  have hg0 : g 0 = 0 := by
    show J 0 * Real.exp (-A 0) - 1 = 0
    simp only [J, A, jac_zero hφ, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      mul_one, sub_self]
  -- A is continuous
  have hA_cont : Continuous A := by
    rw [continuous_iff_continuousAt]; intro s
    exact (hA_deriv s).continuousAt
  -- g is continuous on [0, ∞)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((hJ_cont.mul (Real.continuous_exp.comp (continuous_neg.comp hA_cont))).sub continuous_const).continuousOn
  -- g'(s) = 0 for s > 0
  have hg_deriv : ∀ s, 0 < s → HasDerivAt g 0 s := by
    intro s _
    have hne : jac φ s x ≠ 0 := jac_ne_zero hφ s x
    have hJ_deriv := hasDerivAt_jac hJ hvar hne
    have hexp_deriv : HasDerivAt (fun s => Real.exp (-A s)) (-a s * Real.exp (-A s)) s := by
      have h1 := (Real.hasDerivAt_exp (-A s)).comp s ((hA_deriv s).neg)
      refine h1.congr_deriv ?_
      ring
    have hprod : HasDerivAt (fun s => J s * Real.exp (-A s))
        (a s * J s * Real.exp (-A s) + J s * (-a s * Real.exp (-A s))) s :=
      hJ_deriv.mul hexp_deriv
    have : a s * J s * Real.exp (-A s) + J s * (-a s * Real.exp (-A s)) = 0 := by ring
    rw [this] at hprod
    exact hprod.sub_const 1
  -- Apply Gronwall's lemma
  have hgt := Gronwall.eq_of_hasDerivAt_zero hg_cont hg_deriv ht
  rw [hg0] at hgt
  -- hgt : g t = 0, i.e. J t * exp(-A t) - 1 = 0
  -- So J t * exp(-A t) = 1, hence J t = exp(A t)
  have hmul : J t * Real.exp (-A t) = 1 := by linarith
  have : J t = Real.exp (A t) := by
    have h := mul_right_cancel₀ (ne_of_gt (Real.exp_pos (-A t))) (show J t * Real.exp (-A t) = Real.exp (A t) * Real.exp (-A t) from by
      rw [hmul, ← Real.exp_add, add_neg_cancel, Real.exp_zero])
    exact h
  exact this

theorem jac_pos {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (hb : ContDiff ℝ 1 b) (hJ : JacobiFormula n)
    (hvar : VariationalEquation b φ) (x : E) {t : ℝ} (ht : 0 ≤ t) : 0 < jac φ t x := by
  rw [jac_eq_exp hφ hb hJ hvar x ht]; exact Real.exp_pos _

/-! ## The continuity equation `u_t + div(u b) = 0` -/

/-- The divergence of the vector field `x ↦ u(x) • b(x)`. -/
noncomputable def divProd (u : E → ℝ) (b : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (fun y => u y • b y) x : E →ₗ[ℝ] E)

/-- Product rule: `div(u b) = ∇u · b + u div b`. -/
theorem divProd_eq {b : E → E} {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hb : DifferentiableAt ℝ b x) :
    divProd u b x = fderiv ℝ u x (b x) + u x * divergence b x := by
  unfold divProd divergence
  -- Product rule: fderiv of (fun y => u y • b y)
  have hsmul := hu.hasFDerivAt.smul hb.hasFDerivAt
  have hfderiv_eq : fderiv ℝ (fun y => u y • b y) x =
      u x • fderiv ℝ b x + (fderiv ℝ u x).smulRight (b x) := by
    have : (fun y => u y • b y) = (u • b) := rfl
    rw [this]; exact hsmul.fderiv
  rw [hfderiv_eq]
  -- trace(u x • Db + Du.smulRight (b x)) = Du (b x) + u x * trace(Db)
  -- Split the trace over addition
  have h1 : (↑(u x • fderiv ℝ b x + (fderiv ℝ u x).smulRight (b x)) : E →ₗ[ℝ] E) =
    (↑(u x • fderiv ℝ b x) : E →ₗ[ℝ] E) + ↑((fderiv ℝ u x).smulRight (b x)) := by
    simp [ContinuousLinearMap.toLinearMap_add]
  rw [h1, map_add, add_comm]
  congr 1
  · -- trace(Du.smulRight (b x)) = Du (b x)
    have h2 : (↑((fderiv ℝ u x).smulRight (b x)) : E →ₗ[ℝ] E) =
      (↑(fderiv ℝ u x) : E →ₗ[ℝ] ℝ).smulRight (b x) := rfl
    rw [h2, LinearMap.trace_smulRight]; rfl
  · -- trace(u x • Db) = u x * trace(Db)
    have h3 : (↑(u x • fderiv ℝ b x) : E →ₗ[ℝ] E) = u x • (↑(fderiv ℝ b x) : E →ₗ[ℝ] E) :=
      ContinuousLinearMap.toLinearMap_smul _ _
    rw [h3, map_smul, smul_eq_mul]

/-- A classical (`C¹`) solution of the continuity equation `u_t + div(u b) = 0` on `ℝⁿ × ℝ`
with initial datum `g`. -/
structure IsContinuitySolution (b : E → E) (g : E → ℝ) (u : E → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (Function.uncurry u)
  eqn : ∀ x t, deriv (fun s => u x s) t + divProd (fun y => u y t) b x = 0
  init : ∀ x, u x 0 = g x

/-- **Transport identity**: `(d/dt)[u(φ_t a, t) J_t(a)] = 0`, hence `u(φ_t a, t) J_t(a) = g(a)`
for `t ≥ 0`. -/
theorem transport_identity {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (hb : ContDiff ℝ 1 b) (hJ : JacobiFormula n)
    (hvar : VariationalEquation b φ) {g : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsContinuitySolution b g u) (a : E) {t : ℝ} (ht : 0 ≤ t) :
    u (φ t a) t * jac φ t a = g a := by
  -- Define F(s) = u(φ_s a, s) * J_s(a)
  set F : ℝ → ℝ := fun s => u (φ s a) s * jac φ s a
  -- Abbreviations
  have hd : ∀ r, Differentiable ℝ (φ r) := fun r => (hφ.contDiff r).differentiable one_ne_zero
  have huc : ContDiff ℝ 1 (Function.uncurry u) := hu.contDiff
  have huc_diff : ∀ p : E × ℝ, DifferentiableAt ℝ (Function.uncurry u) p :=
    fun p => huc.differentiable one_ne_zero |>.differentiableAt
  -- F(0) = g(a)
  have hF0 : F 0 = g a := by
    simp only [F, hφ.init, jac_zero hφ, mul_one, hu.init]
  -- F is continuous on [0, ∞)
  have hφ_cont : Continuous (fun s => φ s a) :=
    continuous_iff_continuousAt.mpr fun s => (hφ.hasDerivAt s a).continuousAt
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    apply ContinuousOn.mul
    · exact (huc.continuous.comp (hφ_cont.prodMk continuous_id)).continuousOn
    · exact (continuous_jac hvar a).continuousOn
  -- For each s, (fun y => u y s) is differentiable
  have hut_diff : ∀ s y, DifferentiableAt ℝ (fun y => u y s) y := by
    intro s y
    have : (fun y => u y s) = Function.uncurry u ∘ (fun y => (y, s)) := by
      ext z; simp [Function.uncurry]
    rw [this]
    exact (huc_diff (y, s)).comp y (hasFDerivAt_prodMk_left y s).differentiableAt
  -- For each y, (fun s => u y s) is differentiable
  have hus_diff : ∀ s y, DifferentiableAt ℝ (fun s => u y s) s := by
    intro s y
    have : (fun s => u y s) = Function.uncurry u ∘ (fun s => (y, s)) := by
      ext z; simp [Function.uncurry]
    rw [this]
    exact (huc_diff (y, s)).comp s (hasFDerivAt_prodMk_right y s).differentiableAt
  -- F'(s) = 0 for s > 0
  have hF_deriv : ∀ s, 0 < s → HasDerivAt F 0 s := by
    intro s _hs
    -- Chain rule for u(φ_s a, s): write as (uncurry u) ∘ (s ↦ (φ s a, s))
    have hcurve_deriv : HasDerivAt (fun s => (φ s a, s)) (b (φ s a), (1 : ℝ)) s :=
      (hφ.hasDerivAt s a).prodMk (hasDerivAt_id s)
    have huc_hasFD : HasFDerivAt (Function.uncurry u)
        (fderiv ℝ (Function.uncurry u) (φ s a, s)) (φ s a, s) :=
      (huc_diff (φ s a, s)).hasFDerivAt
    -- The chain rule: use HasFDerivAt.comp with explicit function annotation
    -- (Avoids Lean's faulty higher-order unification in comp_hasDerivAt)
    have hu_comp_fd : HasFDerivAt (Function.uncurry u ∘ fun r : ℝ => (φ r a, r))
        ((fderiv ℝ (Function.uncurry u) (φ s a, s)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((b (φ s a), (1 : ℝ))))) s := by
      apply HasFDerivAt.comp (f := fun r : ℝ => (φ r a, r))
      · exact huc_hasFD
      · exact hcurve_deriv
    have hu_comp : HasDerivAt (Function.uncurry u ∘ fun s => (φ s a, s))
        (fderiv ℝ (Function.uncurry u) (φ s a, s) (b (φ s a), 1)) s :=
      hu_comp_fd.hasDerivAt.congr_deriv (by
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply])
    have hfun_eq : (fun s => u (φ s a) s) = Function.uncurry u ∘ fun s => (φ s a, s) := by
      ext z; simp [Function.uncurry]
    -- Partial derivative decomposition using HasFDerivAt.comp
    -- y-partial: fderiv(uncurry u)(y,s) ∘ inl = fderiv(u(·,s))(y)
    have hy_comp : HasFDerivAt (fun y => u y s)
        ((fderiv ℝ (Function.uncurry u) (φ s a, s)).comp (ContinuousLinearMap.inl ℝ E ℝ))
        (φ s a) := by
      have heq : (fun y => u y s) = Function.uncurry u ∘ (fun y : E => (y, s)) := by
        ext z; simp [Function.uncurry]
      rw [heq]
      exact huc_hasFD.comp (φ s a) (hasFDerivAt_prodMk_left (φ s a) s)
    -- t-partial: fderiv(uncurry u)(y,s) ∘ inr = fderiv(u(y,·))(s)
    have ht_comp : HasFDerivAt (fun t => u (φ s a) t)
        ((fderiv ℝ (Function.uncurry u) (φ s a, s)).comp (ContinuousLinearMap.inr ℝ E ℝ))
        s := by
      have heq : (fun t => u (φ s a) t) = Function.uncurry u ∘ (fun t : ℝ => (φ s a, t)) := by
        ext z; simp [Function.uncurry]
      rw [heq]
      exact huc_hasFD.comp s (hasFDerivAt_prodMk_right (φ s a) s)
    -- Decompose: fderiv(uncurry u)(φ s a, s)(b(φ s a), 1)
    --   = fderiv(u(·,s))(φ s a)(b(φ s a)) + deriv(u(φ s a,·))(s)
    have hval : fderiv ℝ (Function.uncurry u) (φ s a, s) (b (φ s a), 1) =
        fderiv ℝ (fun y => u y s) (φ s a) (b (φ s a)) + deriv (fun t => u (φ s a) t) s := by
      have hsplit : (b (φ s a), (1 : ℝ)) =
          (ContinuousLinearMap.inl ℝ E ℝ) (b (φ s a)) + (ContinuousLinearMap.inr ℝ E ℝ) 1 := by
        simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [hsplit, map_add]
      congr 1
      · -- y-component: fderiv(uncurry u)(y,s)(inl v) = fderiv(u(·,s))(y)(v)
        rw [hy_comp.fderiv]; rfl
      · -- t-component: fderiv(uncurry u)(y,s)(inr 1) = deriv(u(y,·))(s)
        show ((fderiv ℝ (Function.uncurry u) (φ s a, s)).comp
            (ContinuousLinearMap.inr ℝ E ℝ)) 1 =
          deriv (fun t => u (φ s a) t) s
        rw [← ht_comp.fderiv]
        exact fderiv_apply_one_eq_deriv
    -- Combine: HasDerivAt for u(φ s a, s) with value from PDE
    have hpde' : deriv (fun t => u (φ s a) t) s = -divProd (fun y => u y s) b (φ s a) := by
      linarith [hu.eqn (φ s a) s]
    have hdivprod := divProd_eq (hut_diff s (φ s a)) (hb.differentiable one_ne_zero |>.differentiableAt)
    have hu_simp : HasDerivAt (fun s => u (φ s a) s) (-u (φ s a) s * divergence b (φ s a)) s := by
      rw [hfun_eq]
      exact hu_comp.congr_deriv (by rw [hval, hpde', hdivprod]; ring)
    -- J'(s) = div b(φ s a) * J(s)
    have hJ_deriv := hasDerivAt_jac hJ hvar (jac_ne_zero hφ s a)
    -- Product rule: F'(s) = u' * J + u * J' = (-u * div) * J + u * (div * J) = 0
    exact (hu_simp.mul hJ_deriv).congr_deriv (by ring)
  -- Apply Gronwall
  have hFt := Gronwall.eq_of_hasDerivAt_zero hF_cont hF_deriv ht
  rw [hF0] at hFt; exact hFt

/-- `J_t(φ_{−t} x) · J_{−t}(x) = 1` (chain rule for `φ_t ∘ φ_{−t} = id`). -/
theorem jac_mul_jac_neg {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (t : ℝ) (x : E) :
    jac φ t (φ (-t) x) * jac φ (-t) x = 1 := by
  have hd : ∀ r, Differentiable ℝ (φ r) := fun r => (hφ.contDiff r).differentiable one_ne_zero
  -- Chain rule: D(φ_t ∘ φ_{-t})(x) = Dφ_t(φ_{-t}(x)) ∘ Dφ_{-t}(x)
  have h_comp : φ t ∘ φ (-t) = id := funext fun y => by
    simp [Function.comp, hφ.group, add_neg_cancel, hφ.init]
  have hchain : fderiv ℝ (φ t ∘ φ (-t)) x =
      (fderiv ℝ (φ t) (φ (-t) x)).comp (fderiv ℝ (φ (-t)) x) :=
    fderiv_comp x (hd t).differentiableAt (hd (-t)).differentiableAt
  rw [h_comp, fderiv_id] at hchain
  -- jac φ t (φ (-t) x) * jac φ (-t) x = det(Dφ t (φ (-t) x)) * det(Dφ (-t) x)
  -- = det(Dφ t (φ (-t) x) ∘ Dφ (-t) x) = det(id) = 1
  simp only [jac, Dφ]
  rw [← LinearMap.det_comp]
  -- Now need: det ((fderiv ℝ (φ t) (φ (-t) x) : E →ₗ[ℝ] E).comp (fderiv ℝ (φ (-t)) x : E →ₗ[ℝ] E)) = 1
  have : (fderiv ℝ (φ t) (φ (-t) x) : E →ₗ[ℝ] E).comp (fderiv ℝ (φ (-t)) x : E →ₗ[ℝ] E) =
      (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) := by
    rw [← ContinuousLinearMap.toLinearMap_comp]; exact congrArg _ hchain.symm
  rw [this, ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- **Solution formula for the continuity equation**:
`u(x,t) = g(φ_{−t} x) · det Dφ_{−t}(x)` for `t ≥ 0`. -/
theorem solution_formula {b : E → E} {φ : ℝ → E → E} (hφ : IsFlow b φ) (hb : ContDiff ℝ 1 b) (hJ : JacobiFormula n)
    (hvar : VariationalEquation b φ) {g : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsContinuitySolution b g u) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    u x t = g (φ (-t) x) * jac φ (-t) x := by
  have h1 := transport_identity hφ hb hJ hvar hu (φ (-t) x) ht
  have h2 := jac_mul_jac_neg hφ t x
  have h3 : φ t (φ (-t) x) = x := by rw [hφ.group, add_neg_cancel, hφ.init]
  rw [h3] at h1
  calc u x t = u x t * (jac φ t (φ (-t) x) * jac φ (-t) x) := by rw [h2, mul_one]
    _ = (u x t * jac φ t (φ (-t) x)) * jac φ (-t) x := by ring
    _ = g (φ (-t) x) * jac φ (-t) x := by rw [h1]

end Transport
