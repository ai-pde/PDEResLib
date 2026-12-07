import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroTime
import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroTransportAux
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The moment identity (3.11): the `c̄_x X·∇_X` and `c̄_v V·∇_V` parts

For phase-regular `g` at a time `s ≥ 0` and a quadratic weight `ψ = qpsi α β γ`:

* `space_moment`: `∫ ∂_e(M₁^{1/2}g) ψ(V̊) = ∂_e ∫ M₁^{1/2}g ψ(V̊) + (∇C̄_s·e/C̄_s) ∫ M₁^{1/2}g
  (β·V̊ + 2γ|V̊|²) + C̄_s⁻¹ ∫ M₁^{1/2}g (β·∇Ū e + 2γ V̊·∇Ū e)` (differentiation under the integral,
  `FMAux.LDX`, and `∂_e V̊ = dVr e`);
* `velocity_moment`: `∫ ∇_V(M₁^{1/2}g)·(c̄_v V) ψ(V̊) = −c̄_v ∫ M₁^{1/2}g div_V(Vψ(V̊))`
  (integration by parts in `V`).
-/

open MeasureTheory Real Set Filter Topology LineDeriv
open scoped RealInnerProductSpace ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion Background.FMAux PhaseCalc
open PDEResLib (bracket_pos)

variable (B : KineticTheory.Implosion.Background)

/-- `fun w : Vel 3 => w k` is smooth. -/
theorem contDiff_apply_coord (k : Fin 3) : ContDiff ℝ ∞ fun w : Vel 3 => w k :=
  (EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).contDiff

/-- `fderiv ℝ (qpsi α β γ) w d` equals `⟪β, d⟫ + γ * (2 * ⟪w, d⟫)`. -/
theorem fderiv_qpsi (α : ℝ) (β : Vel 3) (γ : ℝ) (w d : Vel 3) :
    fderiv ℝ (qpsi α β γ) w d = ⟪β, d⟫ + γ * (2 * ⟪w, d⟫) := by
  have h : HasFDerivAt (qpsi α β γ) (innerSL ℝ β + γ • (2 • innerSL ℝ w)) w := by
    have := ((hasFDerivAt_const α w).add (innerSL ℝ β).hasFDerivAt).add
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul γ)
    exact this.congr_fderiv (by ext; simp)
  rw [h.fderiv]
  simp [real_inner_comm]

/-- **The `X`-derivative of the moments** (see the module docstring). -/
theorem space_moment {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (X e : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    DifferentiableAt ℝ (vMom B s g (qpsi α β γ)) X ∧
    Integrable (fun V => fderiv ℝ (fun Y => √(B.M1 s Y V) * g Y V) X e *
      qpsi α β γ (B.Vring s X V)) ∧
    ∫ V, fderiv ℝ (fun Y => √(B.M1 s Y V) * g Y V) X e * qpsi α β γ (B.Vring s X V) =
      fderiv ℝ (vMom B s g (qpsi α β γ)) X e +
        ⟪gradient (B.Cs s) X, e⟫ / B.Cs s X * vMom B s g (qpsi 0 β (2 * γ)) X +
        (B.Cs s X)⁻¹ * vMom B s g
          (qpsi ⟪β, fderiv ℝ B.Ubar X e⟫ ((2 * γ) • fderiv ℝ B.Ubar X e) 0) X := by
  obtain ⟨d, hd⟩ := sqrtM1_qpsi_eq B α β γ
  set Φ : PhaseFn := fun Y V => ∑ i, d i * B.basis i s Y V with hΦdef
  have hΦS : Sm Φ := ContDiff.sum fun i _ => contDiff_const.mul (sm_basis B i s)
  set h : PhaseFn := fun Y V => g Y V * Φ Y V with hhdef
  have hL : LDX h := TrAux.LDX_mul_poly hg hΦS 0 (fun X₀ a => by
    have hsm : ∀ i, Sm (fun Y W => d i * B.basis i s Y W) := fun i =>
      (sm_basis B i s).smul (d i)
    choose Cb hCb using fun i => basis_bound_X B PMReg.bracketWeight i hs X₀ a
    refine ⟨∑ i, |d i| * |Cb i|, fun Y hY W => ?_⟩
    have hsi : ∀ i, pdXV a 0 (fun Y W => d i * B.basis i s Y W) =
        fun Y W => d i * pdXV a 0 (B.basis i s) Y W := by
      intro i
      have e : (fun Y W => d i * B.basis i s Y W) = d i • B.basis i s := rfl
      rw [e, pdXV_eq ((sm_basis B i s).smul (d i)), pdXV_eq (sm_basis B i s),
        ddL_smul (sm_basis B i s)]
      rfl
    rw [hΦdef, pdXV_finsum _ hsm a]
    simp only [hsi]
    rw [zero_add, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hCb i Y hY W).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg (bracket_pos W).le _))
  have hv : vMom B s g (qpsi α β γ) = Iv h := by
    funext Y; simp only [vMom, Iv, hhdef, hΦdef, ← hd]; congr 1; funext V; ring
  have hS : Sm g := hg.1
  set A : PhaseFn := fun Z V => √(B.M1 s Z V) * g Z V with hAdef
  have hAS : Sm A := (sm_sqrtM1 B s).mul hS
  -- the derivative of the moment as an integral
  have hint : ∀ k, Integrable fun V => fderiv ℝ (fun Z => h Z V) X
      (EuclideanSpace.single k 1) := fun k =>
    ((hL.dd k).integrable X).congr (Eventually.of_forall fun V => TrAux.dd_eX_eq hL.1 k X V)
  have hder : fderiv ℝ (Iv h) X e = ∫ V, fderiv ℝ (fun Z => h Z V) X e := by
    rw [hL.fderiv_apply]
    have e1 : ∀ k : Fin 3, Iv (dd (eX k) h) X =
        ∫ V, fderiv ℝ (fun Z => h Z V) X (EuclideanSpace.single k 1) := fun k =>
      integral_congr_ae (Eventually.of_forall fun V => TrAux.dd_eX_eq hL.1 k X V)
    simp_rw [e1, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (hint k).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    exact (Implosion.LEsAux.fderiv_eq_sum _ e).symm
  -- the pointwise product rule
  set c := ⟪gradient (B.Cs s) X, e⟫ / B.Cs s X
  have hpt : ∀ V, fderiv ℝ (fun Z => h Z V) X e =
      fderiv ℝ (fun Z => A Z V) X e * qpsi α β γ (B.Vring s X V) -
        c * (√(B.M1 s X V) * g X V * qpsi 0 β (2 * γ) (B.Vring s X V)) -
        (B.Cs s X)⁻¹ * (√(B.M1 s X V) * g X V *
          qpsi ⟪β, fderiv ℝ B.Ubar X e⟫ ((2 * γ) • fderiv ℝ B.Ubar X e) 0 (B.Vring s X V)) := by
    intro V
    obtain ⟨Lv, hLv, hLve⟩ := TrAux.hasFDerivAt_Vring B s X V
    have hA : HasFDerivAt (fun Z => A Z V) (fderiv ℝ (fun Z => A Z V) X) X :=
      ((hAS.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) X).hasFDerivAt
    have hψV := (((contDiff_qpsi α β γ).differentiable (by simp))
      (B.Vring s X V)).hasFDerivAt.comp X hLv
    have hP := hA.fun_mul hψV
    simp only [Function.comp_def] at hP
    have he : (fun Z => h Z V) = fun Z => A Z V * qpsi α β γ (B.Vring s Z V) := by
      funext Z; simp only [hhdef, hΦdef, ← hd, hAdef]; ring
    rw [he, hP.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, hLve, fderiv_qpsi, dVr, qpsi, inner_sub_right,
      inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, hAdef]
    rw [real_inner_smul_left, real_inner_comm (fderiv ℝ B.Ubar X e) (B.Vring s X V)]
    ring
  have hfs := hg.schwartzFn X
  have i2 := integrable_sqrtM1_mul_poly B (τ := s) hfs (polyGrowth_qpsi 0 β (2 * γ))
  have i3 := integrable_sqrtM1_mul_poly B (τ := s) hfs
    (polyGrowth_qpsi ⟪β, fderiv ℝ B.Ubar X e⟫ ((2 * γ) • fderiv ℝ B.Ubar X e) 0)
  have i1 : Integrable fun V => fderiv ℝ (fun Z => h Z V) X e := by
    have h1 : Integrable fun V => ∑ k : Fin 3,
        e k * fderiv ℝ (fun Z => h Z V) X (EuclideanSpace.single k 1) :=
      integrable_finsetSum _ fun k _ => (hint k).const_mul _
    exact h1.congr (Eventually.of_forall fun V => (Implosion.LEsAux.fderiv_eq_sum _ e).symm)
  have hT : Integrable fun V => fderiv ℝ (fun Z => A Z V) X e * qpsi α β γ (B.Vring s X V) := by
    refine ((i1.add (i2.const_mul c)).add (i3.const_mul (B.Cs s X)⁻¹)).congr
      (Eventually.of_forall fun V => ?_)
    simp only [Pi.add_apply, hpt]; ring
  refine ⟨hv ▸ (hL.differentiable X), hT, ?_⟩
  rw [hv, hder]
  simp_rw [hpt]
  have hT2 : Integrable (fun V => fderiv ℝ (fun Z => A Z V) X e * qpsi α β γ (B.Vring s X V) -
      c * (√(B.M1 s X V) * g X V * qpsi 0 β (2 * γ) (B.Vring s X V))) := hT.sub (i2.const_mul c)
  have i3' : Integrable (fun V => (B.Cs s X)⁻¹ * (√(B.M1 s X V) * g X V *
      qpsi ⟪β, fderiv ℝ B.Ubar X e⟫ ((2 * γ) • fderiv ℝ B.Ubar X e) 0 (B.Vring s X V))) :=
    i3.const_mul _
  have i2' : Integrable (fun V => c * (√(B.M1 s X V) * g X V *
      qpsi 0 β (2 * γ) (B.Vring s X V))) := i2.const_mul c
  rw [integral_sub hT2 i3', integral_sub hT i2', integral_const_mul, integral_const_mul]
  simp only [vMom, hAdef]
  ring

/-- `V ↦ Vₖ ψ(V̊)` and its `k`-th partial derivative `ψ(V̊) + Vₖ C̄_s⁻¹ ∂ₖψ(V̊)`. -/
theorem hasFDerivAt_coord_qpsi (s : ℝ) (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) (k : Fin 3)
    (V : Vel 3) : fderiv ℝ (fun W => W k * qpsi α β γ (B.Vring s X W)) V
      (EuclideanSpace.single k 1) = qpsi α β γ (B.Vring s X V) +
        V k * ((B.Cs s X)⁻¹ * (β k + γ * (2 * B.Vring s X V k))) := by
  have hA : HasFDerivAt (fun W : Vel 3 => B.Vring s X W)
      ((B.Cs s X)⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) V := by
    unfold Background.Vring
    exact ((hasFDerivAt_id (𝕜 := ℝ) V).sub_const (B.Ubar X)).const_smul ((B.Cs s X)⁻¹ : ℝ)
  have hq := (((contDiff_qpsi α β γ).differentiable (by simp))
    (B.Vring s X V)).hasFDerivAt.comp V hA
  have hk : HasFDerivAt (fun W : Vel 3 => W k) (EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ) V :=
    (EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).hasFDerivAt
  have hkq := hk.fun_mul hq
  simp only [Function.comp_def] at hkq
  rw [hkq.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, ContinuousLinearMap.id_apply,
    fderiv_qpsi, inner_smul_right, EuclideanSpace.inner_single_right,
    PiLp.single_apply, if_true]
  simp only [one_mul, mul_one, real_inner_comm, conj_trivial]
  ring

/-- **Integration by parts in `V`** (see the module docstring). -/
theorem velocity_moment {s : ℝ} {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    Integrable (fun V => fderiv ℝ (fun W => √(B.M1 s X W) * g X W) V (B.cv • V) *
      qpsi α β γ (B.Vring s X V)) ∧
    ∫ V, fderiv ℝ (fun W => √(B.M1 s X W) * g X W) V (B.cv • V) *
      qpsi α β γ (B.Vring s X V) =
      -B.cv * (3 * vMom B s g (qpsi α β γ) X + vMom B s g (qpsi ((B.Cs s X)⁻¹ *
        ⟪β, B.Ubar X⟫) (β + (2 * γ * (B.Cs s X)⁻¹) • B.Ubar X) (2 * γ)) X) := by
  set u : Vel 3 → ℝ := fun W => √(B.M1 s X W) * g X W with hu
  obtain ⟨φ, hφ⟩ := B.isSchwartzFn_sqrtM1_mul s X (hg.schwartzFn X)
  have hφu : ⇑φ = u := hφ
  set C := B.Cs s X
  have hC := B.Cs_pos s X
  set f : Fin 3 → Vel 3 → ℝ := fun k W => W k * qpsi α β γ (B.Vring s X W) with hf
  have hq := polyGrowth_comp_affine (polyGrowth_qpsi α β γ) C⁻¹ (B.Ubar X)
  have pf : ∀ k, PolyGrowth (f k) := fun k => (polyGrowth_apply k).mul hq
  have pdf : ∀ k, PolyGrowth fun V => fderiv ℝ (f k) V (EuclideanSpace.single k 1) := by
    intro k
    have e : (fun V => fderiv ℝ (f k) V (EuclideanSpace.single k 1)) = fun V =>
        qpsi α β γ (B.Vring s X V) +
          V k * (C⁻¹ * (β k + γ * (2 * B.Vring s X V k))) :=
      funext fun V => hasFDerivAt_coord_qpsi B s X α β γ k V
    rw [e]
    refine hq.add ((polyGrowth_apply k).mul ((PolyGrowth.const _).mul
      ((PolyGrowth.const _).add ((PolyGrowth.const _).mul ((PolyGrowth.const _).mul ?_)))))
    exact polyGrowth_comp_affine (polyGrowth_apply k) C⁻¹ (B.Ubar X)
  have hdu : ∀ k, IsSchwartzFn fun V => fderiv ℝ u V (EuclideanSpace.single k 1) := fun k =>
    ⟨(LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) φ : 𝓢(Vel 3, ℝ)), by
      funext V; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφu]⟩
  have hus : IsSchwartzFn u := ⟨φ, hφu⟩
  have hdiff_u : Differentiable ℝ u := hφu ▸ φ.differentiable
  have hdiff_f : ∀ k, Differentiable ℝ (f k) := fun k =>
    (contDiff_apply_coord k).mul ((contDiff_qpsi α β γ).comp (by fun_prop)) |>.differentiable
      (by simp)
  have ibp : ∀ k, ∫ V, f k V * fderiv ℝ u V (EuclideanSpace.single k 1) =
      -∫ V, fderiv ℝ (f k) V (EuclideanSpace.single k 1) * u V := by
    intro k
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun V _ => hdiff_f k V) (fun V _ => hdiff_u V)
    · simpa only [mul_comm] using integrable_schwartz_mul_poly hus (pdf k)
    · simpa only [mul_comm] using integrable_schwartz_mul_poly (hdu k) (pf k)
    · simpa only [mul_comm] using integrable_schwartz_mul_poly hus (pf k)
  have hpt : ∀ V, fderiv ℝ u V (B.cv • V) * qpsi α β γ (B.Vring s X V) =
      B.cv * ∑ k : Fin 3, f k V * fderiv ℝ u V (EuclideanSpace.single k 1) := by
    intro V
    rw [map_smul, smul_eq_mul, Implosion.LEsAux.fderiv_eq_sum (fderiv ℝ u V) V, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf]; ring
  have hik : ∀ k, Integrable fun V => f k V * fderiv ℝ u V (EuclideanSpace.single k 1) :=
    fun k => by simpa only [mul_comm] using integrable_schwartz_mul_poly (hdu k) (pf k)
  have hI : Integrable fun V => fderiv ℝ u V (B.cv • V) * qpsi α β γ (B.Vring s X V) :=
    ((integrable_finsetSum _ fun k _ => hik k).const_mul B.cv).congr
      (Eventually.of_forall fun V => (hpt V).symm)
  refine ⟨hI, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hik k]
  simp_rw [ibp]
  have hsum : ∀ V, ∑ k : Fin 3, fderiv ℝ (f k) V (EuclideanSpace.single k 1) * u V =
      u V * (3 * qpsi α β γ (B.Vring s X V) + qpsi (C⁻¹ * ⟪β, B.Ubar X⟫)
        (β + (2 * γ * C⁻¹) • B.Ubar X) (2 * γ) (B.Vring s X V)) := by
    intro V
    have hk : ∀ k, fderiv ℝ (f k) V (EuclideanSpace.single k 1) = _ :=
      fun k => hasFDerivAt_coord_qpsi B s X α β γ k V
    have hCd : C = B.Cs s X := rfl
    simp only [hk, hCd, Fin.sum_univ_three, qpsi, Background.Vring, TrAux.inner_coord,
      EuclideanSpace.real_norm_sq_eq, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul]
    field_simp
    ring
  have hint2 : ∀ k, Integrable fun V => fderiv ℝ (f k) V (EuclideanSpace.single k 1) * u V :=
    fun k => by simpa only [mul_comm] using integrable_schwartz_mul_poly hus (pdf k)
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ => hint2 k]
  simp_rw [hsum]
  have j1 := integrable_sqrtM1_mul_poly B (τ := s) (hg.schwartzFn X) (polyGrowth_qpsi α β γ)
  have j2 := integrable_sqrtM1_mul_poly B (τ := s) (hg.schwartzFn X)
    (polyGrowth_qpsi (C⁻¹ * ⟪β, B.Ubar X⟫) (β + (2 * γ * C⁻¹) • B.Ubar X) (2 * γ))
  have e : (fun V => u V * (3 * qpsi α β γ (B.Vring s X V) + qpsi (C⁻¹ * ⟪β, B.Ubar X⟫)
      (β + (2 * γ * C⁻¹) • B.Ubar X) (2 * γ) (B.Vring s X V))) = fun V =>
      3 * (√(B.M1 s X V) * g X V * qpsi α β γ (B.Vring s X V)) +
        √(B.M1 s X V) * g X V * qpsi (C⁻¹ * ⟪β, B.Ubar X⟫)
          (β + (2 * γ * C⁻¹) • B.Ubar X) (2 * γ) (B.Vring s X V) := by
    funext V; simp only [hu]; ring
  rw [e, integral_add (j1.const_mul 3) j2, integral_const_mul]
  simp only [vMom]
  ring

end KineticTheory.Landau.Implosion.MacroId
