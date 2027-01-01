import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.Form
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.WeakMaximumPrinciple
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.SingleIntegral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Existence for the Dirichlet problem

On a bounded open set `Ω` the Dirichlet problem for `−∇·(A ∇u) + b·∇u = f − ∇·F`, with bounded
measurable coefficients and boundary values `g ∈ H¹(Ω)`, has a weak solution. The matrix `A` need
not be symmetric and the drift `b` is bounded, of any size.

## Main results

* `existsUnique_forall_eq_of_garding`: a bilinear form which satisfies Gårding's inequality for a
  compact map, and which is injective, represents every bounded functional.
* `exists_isWeakSolution_sub_memWkpZero`: **existence for the Dirichlet problem**.

## Implementation notes

The form `∫ ⟪A ∇u, ∇v⟫ + (b·∇u) v` is coercive on `H¹₀(Ω)` after adding a multiple of the inner
product of `L²(Ω)`. Since `H¹₀(Ω)` embeds compactly in `L²(Ω)`, the Fredholm alternative reduces
existence to uniqueness, which follows from the weak maximum principle.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Theorem 8.3.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ENNReal NNReal Topology Distributions

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-! ### The Fredholm alternative for forms with Gårding's inequality -/

/-- **The Fredholm alternative for forms**: let `B` be a bounded bilinear form on a Hilbert space
`V` with `β ‖v‖² ≤ B(v, v) + σ ‖ι v‖²` for a compact map `ι`. If `B(u, ·) = 0` only for `u = 0`,
then for every bounded functional `ℓ` there is a unique `u` with `B(u, ·) = ℓ`. -/
theorem existsUnique_forall_eq_of_garding {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {B : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] W} (hι : IsCompactOperator ι) {β σ : ℝ}
    (hβ : 0 < β) (hB : ∀ v, β * ‖v‖ ^ 2 ≤ B v v + σ * ‖ι v‖ ^ 2)
    (hinj : ∀ u, (∀ v, B u v = 0) → u = 0) (ℓ : V →L[ℝ] ℝ) : ∃! u, ∀ v, B u v = ℓ v := by
  -- the coercive form `B(u, v) + σ ⟪ι u, ι v⟫`
  set J : V →L[ℝ] V := (ContinuousLinearMap.adjoint ι).comp ι
  have hJ (u v : V) : inner ℝ (J u) v = inner ℝ (ι u) (ι v) :=
    ContinuousLinearMap.adjoint_inner_left ι v (ι u)
  set I : V →L[ℝ] V →L[ℝ] ℝ := isBoundedBilinearMap_inner.toContinuousLinearMap
  set Bσ : V →L[ℝ] V →L[ℝ] ℝ := B + σ • I.comp J
  have hBσ (u v : V) : Bσ u v = B u v + σ * inner ℝ (J u) v := rfl
  have hcoer : IsCoercive Bσ := by
    refine ⟨β, hβ, fun v ↦ ?_⟩
    rw [hBσ, hJ, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
    exact hB v
  set G := hcoer.continuousLinearEquivOfBilin
  have hG (u v : V) : inner ℝ (G u) v = Bσ u v := hcoer.continuousLinearEquivOfBilin_apply u v
  -- the compact perturbation
  set T : V →L[ℝ] V := (G.symm : V →L[ℝ] V).comp (σ • J)
  have hT : IsCompactOperator T :=
    ((hι.clm_comp (ContinuousLinearMap.adjoint ι)).smul σ).clm_comp (G.symm : V →L[ℝ] V)
  have hBT (u v : V) : B u v = inner ℝ (G (u - T u)) v := by
    have h1 : G (T u) = σ • J u := G.apply_symm_apply _
    rw [map_sub, h1, inner_sub_left, hG, hBσ, inner_smul_left]
    simp
  have hbij : Function.Bijective fun u ↦ u - T u := by
    have h1 : (1 : ℝ) ∈ resolventSet ℝ T := by
      refine (hT.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left fun h ↦ ?_
      obtain ⟨u, hu, hu0⟩ := h.exists_hasEigenvector
      refine hu0 (hinj u fun v ↦ ?_)
      have h2 : T u = u := by simpa using End.mem_eigenspace_iff.1 hu
      rw [hBT, h2, sub_self, map_zero, inner_zero_left]
    rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h1
    convert h1 using 2 with u
    simp
  set f := (InnerProductSpace.toDual ℝ V).symm ℓ
  have hf (v : V) : inner ℝ f v = ℓ v := InnerProductSpace.toDual_symm_apply
  obtain ⟨u, hu⟩ := hbij.2 (G.symm f)
  refine ⟨u, fun v ↦ ?_, fun w hw ↦ hbij.1 (G.injective ?_)⟩
  · rw [hBT, show u - T u = G.symm f from hu, G.apply_symm_apply, hf]
  · refine ext_inner_right ℝ fun v ↦ ?_
    change inner ℝ (G (w - T w)) v = inner ℝ (G (u - T u)) v
    rw [← hBT, hw v, show u - T u = G.symm f from hu, G.apply_symm_apply, hf]

/-! ### The functional of the data -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {g : E → ℝ} {lam Lam B : ℝ} {r q : ℝ≥0∞}

/-- An embedding of `H¹₀(Ω)` into `L^r`, in terms of the norm of `H¹₀(Ω)`. -/
private theorem eLpNorm_h1Zero_le {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω))) (v : H1Zero volume Ω ℝ) :
    eLpNorm (v : WkpSpace volume Ω 2 1 ℝ) r (volume.restrict Ω) ≤
      S * (ENNReal.ofReal ((1 + ‖diffCLM Ω‖) * ‖v‖)) := by
  refine (hS _ (memWkpZero_coe v)).trans (mul_le_mul' le_rfl ?_)
  rw [add_mul, one_mul, ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  refine add_le_add ?_ ?_
  · rw [WkpSpace.coeFn_def, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (WkpSpace.norm_toLp_le _)
  · rw [← eLpNorm_congr_ae (coeFn_diffCLM v), ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((diffCLM Ω).le_opNorm v)

/-- **The functional of the data**: `v ↦ ∫ ⟪F, ∇v⟫ + f v` is bounded on `H¹₀(Ω)`, for `F ∈ L²(Ω)`
and `f ∈ L^q(Ω)`, if `H¹₀(Ω)` embeds in the dual space of `L^q(Ω)`. -/
private theorem exists_dataCLM [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (hF : MemLp F 2 (volume.restrict Ω)) (hf : MemLp f q (volume.restrict Ω)) :
    ∃ ℓ : H1Zero volume Ω ℝ →L[ℝ] ℝ, ∀ v : H1Zero volume Ω ℝ, ℓ v =
      ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F x) +
        (v : WkpSpace volume Ω 2 1 ℝ) x * f x) := by
  set ν := volume.restrict (Ω : Set E)
  have hr0 : r ≠ 0 := by
    rintro rfl
    simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv 0 q 1
  have hbd := eLpNorm_h1Zero_le hS
  have hvr (v : H1Zero volume Ω ℝ) : MemLp (v : WkpSpace volume Ω 2 1 ℝ) r ν :=
    (memLp_iff_eLpNorm_of_ne_zero hr0).2 ((hbd v).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
  have hvf (v : H1Zero volume Ω ℝ) : Integrable (fun x ↦ (v : WkpSpace volume Ω 2 1 ℝ) x * f x) ν :=
    (hvr v).integrable_mul hf
  -- the part with `f`
  set ℓ₁ : H1Zero volume Ω ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ x, (v : WkpSpace volume Ω 2 1 ℝ) x * f x ∂ν
      map_add' := fun v w ↦ by
        rw [← integral_add (hvf v) (hvf w)]
        refine integral_congr_ae ?_
        filter_upwards [WkpSpace.coeFn_add (v : WkpSpace volume Ω 2 1 ℝ) w] with x hx
        rw [Submodule.coe_add, hx, Pi.add_apply, add_mul]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [WkpSpace.coeFn_smul c (v : WkpSpace volume Ω 2 1 ℝ)] with x hx
        rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hℓ₁ (v : H1Zero volume Ω ℝ) :
      ‖ℓ₁ v‖ ≤ (S * (1 + ‖diffCLM Ω‖) * (eLpNorm f q ν).toReal) * ‖v‖ := by
    have h1 : ‖ℓ₁ v‖ₑ ≤ eLpNorm (v : WkpSpace volume Ω 2 1 ℝ) r ν * eLpNorm f q ν := by
      have hm := (hvr v).aestronglyMeasurable.smul hf.aestronglyMeasurable
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        ((eLpNorm_one_eq_lintegral_eNorm hm).symm.trans_le ?_)
      exact eLpNorm_smul_le_mul_eLpNorm (hvr v).aestronglyMeasurable hf.aestronglyMeasurable
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) hf.eLpNorm_ne_top) (h1.trans (mul_le_mul' (hbd v) le_rfl))
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h3
    refine h3.trans_eq ?_
    ring
  -- the part with `F`
  set P : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  set ℓ₂ : H1Zero volume Ω ℝ →L[ℝ] ℝ := (P.lpPairing ν 2 2 (hF.toLp F)).comp (diffCLM Ω)
  refine ⟨ℓ₂ + ℓ₁.mkContinuous _ hℓ₁, fun v ↦ ?_⟩
  have h1 : ℓ₂ v = ∫ x, weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F x) ∂ν := by
    refine (P.lpPairing_eq_integral _ _).trans (integral_congr_ae ?_)
    filter_upwards [hF.coeFn_toLp, coeFn_diffCLM v] with x h2 h3
    exact congrArg₂ (fun (a : E) (c : E →L[ℝ] ℝ) ↦ c a) h2 h3
  have h4 : Integrable (fun x ↦ weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F x)) ν :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1
      ((memWkpZero_coe v).memWkp.memLp_weakFDeriv le_rfl) hF)
  rw [add_apply, h1, integral_add h4 (hvf v)]
  rfl

/-! ### Existence -/

/-- The form of the equation at a test function is the weak formulation. -/
private theorem integral_testH1Zero_eq_weakForm (z : E → ℝ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, (weakFDeriv volume Ω (testH1Zero φ : WkpSpace volume Ω 2 1 ℝ) x
        (A x (weakGrad Ω z x)) +
      (testH1Zero φ : WkpSpace volume Ω 2 1 ℝ) x * weakFDeriv volume Ω z x (b x)) =
      weakForm Ω A b z φ := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testH1Zero φ, weakFDeriv_testH1Zero φ] with x h1 h2
  rw [h1, h2, mul_comm (φ x)]

/-- The functional of the data at a test function. -/
private theorem integral_testH1Zero_eq_dataForm (f : E → ℝ) (F : E → E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, (weakFDeriv volume Ω (testH1Zero φ : WkpSpace volume Ω 2 1 ℝ) x (F x) +
      (testH1Zero φ : WkpSpace volume Ω 2 1 ℝ) x * f x) = dataForm Ω f F φ := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testH1Zero φ, weakFDeriv_testH1Zero φ] with x h1 h2
  rw [h1, h2, mul_comm (φ x), add_comm]

/-- **Uniqueness in `H¹₀(Ω)`**: a function in `H¹₀(Ω)` on which the form of the equation vanishes is
zero. -/
private theorem h1Zero_eq_zero_of_forall_integral_eq_zero [Nontrivial E]
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) {u : H1Zero volume Ω ℝ}
    (hu : ∀ φ : 𝓓(Ω, ℝ), weakForm Ω A b (u : WkpSpace volume Ω 2 1 ℝ) φ = 0) : u = 0 := by
  have hsol : IsWeakSolution Ω A b 0 0 (u : WkpSpace volume Ω 2 1 ℝ) :=
    ⟨(memWkpZero_coe u).memWkp, fun φ ↦ (hu φ).trans (by simp [dataForm])⟩
  have h0 : IsWeakSolution Ω A b 0 0 (0 : E → ℝ) := by
    refine ⟨memWkpZero_zero.memWkp, fun φ ↦ ?_⟩
    refine Eq.trans (integral_congr_ae (g := 0) ?_) (by simp [dataForm])
    filter_upwards [(hasWeakFDeriv_const (0 : ℝ)).weakFDeriv_ae_eq] with x hx
    have hx' : weakFDeriv volume Ω (0 : E → ℝ) x = 0 := hx
    simp [weakGrad, hx']
  have h1 := hsol.ae_eq_of_memWkpZero_sub hΩ h0 hA hb hB (by simpa using memWkpZero_coe u)
  exact Subtype.ext (WkpSpace.ext (Lp.ext (h1.trans (Lp.coeFn_zero _ _ _).symm)))

/-- **The data after the subtraction of the boundary values** `g`:
`∫ f φ + ⟪F, ∇φ⟫ = ∫ (f φ + ⟪F − A ∇g, ∇φ⟫) − ∫ (b·∇g) φ + ∫ ⟪A ∇g, ∇φ⟫ + (b·∇g) φ`. -/
private theorem dataForm_eq_sub_add_weakForm (hf : IntegrableOn f Ω) (hF : IntegrableOn F Ω)
    (hA : IntegrableOn (fun x ↦ A x (weakGrad Ω g x)) Ω)
    (hb : IntegrableOn (fun x ↦ weakFDeriv volume Ω g x (b x)) Ω) (φ : 𝓓(Ω, ℝ)) :
    dataForm Ω f F φ = dataForm Ω f (fun x ↦ F x - A x (weakGrad Ω g x)) φ -
      dataForm Ω (fun x ↦ weakFDeriv volume Ω g x (b x)) 0 φ + weakForm Ω A b g φ := by
  have hI {h : E → ℝ} {H : E → E} (hh : IntegrableOn h Ω) (hH : IntegrableOn H Ω) :
      Integrable (fun x ↦ h x * φ x + fderiv ℝ φ x (H x)) (volume.restrict Ω) := by
    have h := integrableOn_pairing hH hh φ.contDiff φ.hasCompactSupport
    simpa only [IntegrableOn, add_comm] using h
  have h1 := hI hf (Integrable.sub hF hA)
  have h2 := hI hb (integrable_zero E E (volume.restrict (Ω : Set E)))
  have h3 := integrableOn_pairing hA hb φ.contDiff φ.hasCompactSupport
  rw [dataForm, dataForm, dataForm, weakForm]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) ((integral_add (h1.sub h2) h3).trans
    (congrArg (· + _) (integral_sub h1 h2)))
  simp only [Pi.sub_apply, Pi.zero_apply, map_sub, map_zero]
  ring

/-- **Existence for the Dirichlet problem**: let `Ω` be a bounded open set, `A` elliptic, `b`
bounded, `F ∈ L²(Ω)`, and `f ∈ L^q(Ω)` such that `W₀^{1,2}(Ω)` embeds in the dual space `L^r(Ω)`.
For every `g ∈ H¹(Ω)` there is a weak solution `u` of `−∇·(A ∇u) + b·∇u = f − ∇·F` with
`u − g ∈ H¹₀(Ω)`. -/
theorem exists_isWeakSolution_sub_memWkpZero [Nontrivial E] [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hg : MemWkp volume Ω 2 1 g) :
    ∃ u : E → ℝ, IsWeakSolution Ω A b f F u ∧ MemWkpZero volume Ω 2 1 fun x ↦ u x - g x := by
  have hΩt : volume (Ω : Set E) ≠ ⊤ := hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩt
  obtain ⟨a, ha⟩ := exists_dirichletForm hA hb hB
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_dataCLM hS (hF.sub (hA.memLp_flux hg)) hf
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_dataCLM (Ω := Ω) (r := 2) (q := 2) (S := 1) (F := 0)
    (fun v _ ↦ by simp) MemLp.zero (memLp_drift hb hB hg)
  obtain ⟨w, hw, -⟩ := existsUnique_forall_eq_of_garding (B := a)
    (HkZero.isCompactOperator_toLpCLM hΩ)
    (β := min (lam / 2) 1 / (2 * (1 + finrank ℝ E))) (σ := B ^ 2 / (2 * lam) + 1)
    (div_pos (lt_min (half_pos hA.lam_pos) one_pos) (by positivity))
    (fun v ↦ (garding_dirichletForm hA hb hB v).trans_eq (by rw [ha v v]))
    (fun u hu ↦ h1Zero_eq_zero_of_forall_integral_eq_zero hΩt hA hb hB fun φ ↦ by
      rw [← integral_testH1Zero_eq_weakForm, ← ha, hu]) (ℓ₁ - ℓ₂)
  have hwW := (memWkpZero_coe w).memWkp
  refine ⟨fun x ↦ (w : WkpSpace volume Ω 2 1 ℝ) x + g x, ⟨hwW.add hg, fun φ ↦ ?_⟩,
    by simpa using memWkpZero_coe w⟩
  have hkey := hw (testH1Zero φ)
  rw [ha, sub_apply, hℓ₁, hℓ₂, integral_testH1Zero_eq_weakForm, integral_testH1Zero_eq_dataForm,
    integral_testH1Zero_eq_dataForm] at hkey
  have h1 := weakForm_add_const_mul hwW hg 1 hA hb hB φ
  simp only [one_mul] at h1
  have hq : 1 ≤ q := ENNReal.inv_le_one.1 <| le_add_self.trans_eq <|
    (ENNReal.HolderTriple.inv_add_inv_eq_inv r q 1).trans inv_one
  rw [h1, hkey, dataForm_eq_sub_add_weakForm (hf.integrable hq) (hF.integrable one_le_two)
    ((hA.memLp_flux hg).integrable one_le_two) ((memLp_drift hb hB hg).integrable one_le_two)]
  rfl

end EllipticRegularity
