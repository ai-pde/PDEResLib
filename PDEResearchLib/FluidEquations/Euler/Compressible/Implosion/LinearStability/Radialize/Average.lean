import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Operator
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Radialize.ParamIntegral
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The rotation average (radialization) of `ℂ⁵`-valued fields

`O(3)` is realized as the unitary group `Rot = unitary (ℝ³ →L ℝ³)` (a compact topological group;
`Unitary.linearIsometryEquiv` identifies it with `ℝ³ ≃ₗᵢ ℝ³`), with its normalized Haar measure
`haarRot`. It acts on `ℂ⁵`-valued fields `W = (U, P, B)` by
`(Q·W)(X) = ρ(Q) W(Q⁻¹X)`, `ρ(Q)(U, P, B) = (QU, P, B)` (`rhoA`, `rotF`), and the **rotation
average** is `ΠW(X) = ∫_{O(3)} (Q·W)(X) dQ` (`avgR`).

* `contDiff_avgR`, `hasCompactSupport_avgR`, `iteratedFDeriv_avgR`, `fderiv_avgR`: `Π` maps test
  fields to test fields, derivatives commute with the average (`Radialize/ParamIntegral.lean`);
* `avgR_eqv`: `ΠW(QX) = ρ(Q)ΠW(X)` (left invariance of the Haar measure), hence
  `isRadialField_avgR`: `ΠW` is radial (`IsEqv.isRadT`);
* `avgR_of_radial`: `Π` fixes radial fields;
* `radialize`: `Π` as a `ℂ`-linear map from test functions (Mathlib's `𝓓(ℝ³, ℂ⁵)`) to
  `radialTest`.

This replaces the spherical average `f ↦ ⨍_{S²} f(|X|ω) dω`, whose smoothness at `X = 0` and
commutation with `L_E` are not directly accessible, by the group average (smooth in `X` by
differentiation under the integral sign, equivariant by construction).
-/

open MeasureTheory Set TopologicalSpace Distributions
open scoped ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations (pd)

/-! ### The group `O(3)` and its Haar measure -/

/-- `O(3)` as the unitary elements of `ℝ³ →L ℝ³`. -/
abbrev Rot : Type := unitary (R3 →L[ℝ] R3)

/-- `star` on `ℝ³ →L ℝ³` (the adjoint, i.e. the transpose) as a real-linear map. -/
def starL : (R3 →L[ℝ] R3) →L[ℝ] (R3 →L[ℝ] R3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp }

/-- `starL A` equals `star A`. -/
theorem starL_apply (A : R3 →L[ℝ] R3) : starL A = star A :=
  (ContinuousLinearMap.star_eq_adjoint A).symm

/-- `(star : (R3 →L[ℝ] R3) → (R3 →L[ℝ] R3))` is continuous. -/
theorem continuous_star_R3 : Continuous (star : (R3 →L[ℝ] R3) → (R3 →L[ℝ] R3)) := by
  have h := starL.continuous
  simp only [funext starL_apply] at h
  exact h

/-- The rotation group is a topological group. -/
instance : IsTopologicalGroup Rot := by
  haveI : ContinuousStar (R3 →L[ℝ] R3) := ⟨continuous_star_R3⟩
  infer_instance

/-- `(unitary (R3 →L[ℝ] R3) : Set (R3 →L[ℝ] R3))` is compact. -/
theorem isCompact_rot : IsCompact (unitary (R3 →L[ℝ] R3) : Set (R3 →L[ℝ] R3)) := by
  haveI : ContinuousStar (R3 →L[ℝ] R3) := ⟨continuous_star_R3⟩
  exact Metric.isCompact_of_isClosed_isBounded isClosed_unitary
    (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => (CStarRing.norm_coe_unitary ⟨x, hx⟩).le⟩)

/-- The rotation group is compact. -/
instance : CompactSpace Rot := isCompact_iff_compactSpace.1 isCompact_rot

/-- The normalized Haar measure on `O(3)`. -/
def haarRot : Measure Rot := Measure.haarMeasure ⊤

/-- `haarRot` has total mass one. -/
instance : IsProbabilityMeasure haarRot :=
  ⟨by simpa [haarRot] using Measure.haarMeasure_self (G := Rot) (K₀ := ⊤)⟩

/-- The chosen Haar measure is invariant under left multiplication by a rotation. -/
instance : haarRot.IsMulLeftInvariant := by unfold haarRot; infer_instance

/-- The norm of `(g : R3 →L[ℝ] R3) x` equals the norm of `x`. -/
theorem norm_rot_apply (g : Rot) (x : R3) : ‖(g : R3 →L[ℝ] R3) x‖ = ‖x‖ :=
  Unitary.norm_map g x

/-- The norm of `star (g : R3 →L[ℝ] R3) x` equals the norm of `x`. -/
theorem norm_star_rot_apply (g : Rot) (x : R3) : ‖star (g : R3 →L[ℝ] R3) x‖ = ‖x‖ := by
  rw [← Unitary.coe_star]; exact Unitary.norm_map _ x

/-- `star (g : R3 →L[ℝ] R3) ((g : R3 →L[ℝ] R3) x)` equals `x`. -/
theorem star_rot_apply_rot (g : Rot) (x : R3) :
    star (g : R3 →L[ℝ] R3) ((g : R3 →L[ℝ] R3) x) = x := by
  have h := Unitary.coe_star_mul_self g
  calc star (g : R3 →L[ℝ] R3) ((g : R3 →L[ℝ] R3) x) = (star (g : R3 →L[ℝ] R3) * g) x := rfl
    _ = x := by rw [h]; rfl

/-- `(g : R3 →L[ℝ] R3) (star (g : R3 →L[ℝ] R3) x)` equals `x`. -/
theorem rot_apply_star_rot (g : Rot) (x : R3) :
    (g : R3 →L[ℝ] R3) (star (g : R3 →L[ℝ] R3) x) = x := by
  have h := Unitary.coe_mul_star_self g
  calc (g : R3 →L[ℝ] R3) (star (g : R3 →L[ℝ] R3) x) = ((g : R3 →L[ℝ] R3) * star g) x := rfl
    _ = x := by rw [h]; rfl

/-- The rotation of `Rot` corresponding to an isometry. -/
theorem coe_linearIsometryEquiv_symm (Q : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    ((Unitary.linearIsometryEquiv.symm Q : Rot) : R3 →L[ℝ] R3) x = Q x := rfl

/-! ### The action `ρ` on `ℂ⁵` -/

/-- The matrix of `(U, P, B) ↦ (AU, P, B)`. -/
def rhoMat (A : R3 →L[ℝ] R3) (i j : Fin 5) : ℝ :=
  if hi : (i : ℕ) < 3 then (if hj : (j : ℕ) < 3 then A (e3 ⟨j, hj⟩) ⟨i, hi⟩ else 0)
  else if i = j then 1 else 0

/-- `ρ(A)(U, P, B) = (AU, P, B)` on `ℂ⁵`. -/
def rhoA (A : R3 →L[ℝ] R3) : St5 →L[ℂ] St5 := matOf (rhoMat A)

/-- `A x` expands as the sum `∑ k : Fin 3, x k • A (e3 k)`. -/
theorem clm_apply_eq_sum (A : R3 →L[ℝ] R3) (x : R3) : A x = ∑ k : Fin 3, x k • A (e3 k) := by
  conv_lhs => rw [show x = ∑ k : Fin 3, x k • e3 k by
    simpa [e3] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm]
  simp [map_sum, map_smul]

/-- `A x i` expands as the sum `∑ k : Fin 3, x k * A (e3 k) i`. -/
theorem clm_apply_coord (A : R3 →L[ℝ] R3) (x : R3) (i : Fin 3) :
    A x i = ∑ k : Fin 3, x k * A (e3 k) i := by
  conv_lhs => rw [clm_apply_eq_sum A x]
  simp

/-- `rhoA A v (uIdx i)` expands as the sum `∑ k : Fin 3, (A (e3 k) i : ℂ) * v (uIdx k)`. -/
theorem rhoA_apply_u (A : R3 →L[ℝ] R3) (v : St5) (i : Fin 3) :
    rhoA A v (uIdx i) = ∑ k : Fin 3, (A (e3 k) i : ℂ) * v (uIdx k) := by
  rw [rhoA, matOf_apply, Fin.sum_univ_five, Fin.sum_univ_three]
  fin_cases i <;> simp [rhoMat, uIdx]

/-- `rhoA A v 3` equals `v 3`. -/
theorem rhoA_apply_3 (A : R3 →L[ℝ] R3) (v : St5) : rhoA A v 3 = v 3 := by
  rw [rhoA, matOf_apply, Fin.sum_univ_five]; simp [rhoMat]

/-- `rhoA A v 4` equals `v 4`. -/
theorem rhoA_apply_4 (A : R3 →L[ℝ] R3) (v : St5) : rhoA A v 4 = v 4 := by
  rw [rhoA, matOf_apply, Fin.sum_univ_five]; simp [rhoMat]

/-- Assume `∀ i : Fin 3, v (uIdx i) = w (uIdx i)`, `v 3 = w 3`, and `v 4 = w 4`. Then `v` equals
`w`. -/
theorem st5_ext {v w : St5} (hu : ∀ i : Fin 3, v (uIdx i) = w (uIdx i)) (h3 : v 3 = w 3)
    (h4 : v 4 = w 4) : v = w := by
  ext c
  fin_cases c
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact h3
  · exact h4

/-- `rhoA A (embL t)` equals `embL (A t.1, t.2.1, t.2.2)`. -/
theorem rhoA_embL (A : R3 →L[ℝ] R3) (t : R3 × ℝ × ℝ) :
    rhoA A (embL t) = embL (A t.1, t.2.1, t.2.2) := by
  refine st5_ext (fun i => ?_) ?_ ?_
  · rw [rhoA_apply_u, embL_u, clm_apply_coord]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [embL_u]; ring
  · rw [rhoA_apply_3, embL_3, embL_3]
  · rw [rhoA_apply_4, embL_4, embL_4]

/-- `rhoA (A.comp B) v` equals `rhoA A (rhoA B v)`. -/
theorem rhoA_comp (A B : R3 →L[ℝ] R3) (v : St5) :
    rhoA (A.comp B) v = rhoA A (rhoA B v) := by
  refine st5_ext (fun i => ?_) ?_ ?_
  · simp only [rhoA_apply_u, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ContinuousLinearMap.comp_apply, clm_apply_coord A (B (e3 k)) i]
    push_cast
    exact congrArg (· * v (uIdx k)) (Finset.sum_congr rfl fun l _ => by ring)
  · simp only [rhoA_apply_3]
  · simp only [rhoA_apply_4]

/-- `rhoA (ContinuousLinearMap.id ℝ R3) v` equals `v`. -/
theorem rhoA_id (v : St5) : rhoA (ContinuousLinearMap.id ℝ R3) v = v := by
  refine st5_ext (fun i => ?_) (rhoA_apply_3 _ v) (rhoA_apply_4 _ v)
  rw [rhoA_apply_u, Finset.sum_eq_single i]
  · simp [e3]
  · intro k _ hk; simp [e3, Ne.symm hk]
  · simp

/-- `fun A : R3 →L[ℝ] R3 => rhoMat A i j` is smooth. -/
theorem contDiff_rhoMat (i j : Fin 5) : ContDiff ℝ ∞ fun A : R3 →L[ℝ] R3 => rhoMat A i j := by
  unfold rhoMat
  by_cases hi : (i : ℕ) < 3
  · by_cases hj : (j : ℕ) < 3
    · simp only [hi, hj, dite_true]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i, hi⟩ : Fin 3)).contDiff.comp
        (ContinuousLinearMap.apply ℝ R3 (e3 ⟨j, hj⟩)).contDiff
    · simp only [hi, hj, dite_true, dite_false]; exact contDiff_const
  · simp only [hi, dite_false]; exact contDiff_const

/-- `fun A : R3 →L[ℝ] R3 => (rhoA A).restrictScalars ℝ` is smooth. -/
theorem contDiff_rhoA : ContDiff ℝ ∞ fun A : R3 →L[ℝ] R3 => (rhoA A).restrictScalars ℝ := by
  refine (ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ).contDiff.comp ?_
  unfold rhoA matOf
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_rhoMat i j)).smul contDiff_const

/-! ### The action on fields and the average -/

/-- `(A·W)(X) = ρ(A) W(A*X)` (for `A ∈ O(3)`, `A* = A⁻¹`). -/
def rotF (A : R3 →L[ℝ] R3) (W : R3 → St5) (X : R3) : St5 := rhoA A (W (star A X))

/-- The **rotation average** `ΠW(X) = ∫_{O(3)} ρ(Q) W(Q⁻¹X) dQ`. -/
def avgR (W : R3 → St5) (X : R3) : St5 := ∫ g : Rot, rotF (g : R3 →L[ℝ] R3) W X ∂haarRot

variable {W : R3 → St5}

/-- If `W` is smooth, then `fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1` is smooth. -/
theorem contDiff_rotF (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1 := by
  have h1 : ContDiff ℝ ∞ fun p : R3 × (R3 →L[ℝ] R3) => starL p.2 p.1 :=
    (starL.contDiff.comp contDiff_snd).clm_apply contDiff_fst
  simp only [starL_apply] at h1
  exact (contDiff_rhoA.comp contDiff_snd).clm_apply (hW.comp h1)

/-- If `W` is continuous, then `fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1` is continuous. -/
theorem continuous_rotF (hW : Continuous W) :
    Continuous fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1 := by
  have h1 : Continuous fun p : R3 × (R3 →L[ℝ] R3) => starL p.2 p.1 :=
    (starL.continuous.comp continuous_snd).clm_apply continuous_fst
  simp only [starL_apply] at h1
  exact (contDiff_rhoA.continuous.comp continuous_snd).clm_apply (hW.comp h1)

/-- If `W` is continuous, then `(fun g : Rot => rotF (g : R3 →L[ℝ] R3) W X)` is integrable with
respect to `haarRot`. -/
theorem integrable_rotF (hW : Continuous W) (X : R3) :
    Integrable (fun g : Rot => rotF (g : R3 →L[ℝ] R3) W X) haarRot :=
  CompactParam.integrable_of_continuous
    (CompactParam.continuous_comp continuous_subtype_val (continuous_rotF hW) X)

/-- If `W` is smooth, then `avgR W` is smooth. -/
theorem contDiff_avgR (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (avgR W) :=
  CompactParam.contDiff_integral (Φ := fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1)
    continuous_subtype_val (contDiff_rotF hW)

/-- If `W` is smooth, then `iteratedFDeriv ℝ n (avgR W) X` is the integral `∫ g : Rot,
iteratedFDeriv ℝ n (rotF (g : R3 →L[ℝ] R3) W) X ∂haarRot`. -/
theorem iteratedFDeriv_avgR (hW : ContDiff ℝ ∞ W) (n : ℕ) (X : R3) :
    iteratedFDeriv ℝ n (avgR W) X =
      ∫ g : Rot, iteratedFDeriv ℝ n (rotF (g : R3 →L[ℝ] R3) W) X ∂haarRot :=
  congrFun (CompactParam.iteratedFDeriv_integral (Φ := fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1)
    continuous_subtype_val (contDiff_rotF hW) n) X

/-- If `W` is smooth, then the Fréchet derivative of `avgR W` at `X` is the integral `∫ g : Rot,
fderiv ℝ (rotF (g : R3 →L[ℝ] R3) W) X ∂haarRot`. -/
theorem fderiv_avgR (hW : ContDiff ℝ ∞ W) (X : R3) :
    fderiv ℝ (avgR W) X = ∫ g : Rot, fderiv ℝ (rotF (g : R3 →L[ℝ] R3) W) X ∂haarRot :=
  CompactParam.fderiv_integral (Φ := fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1)
    continuous_subtype_val ((contDiff_rotF hW).of_le (by simp)) X

/-- If `W` has compact support, then `avgR W` has compact support. -/
theorem hasCompactSupport_avgR (hW : HasCompactSupport W) : HasCompactSupport (avgR W) := by
  obtain ⟨R, hR⟩ := hW.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun X hX => ?_
  have h0 : ∀ g : Rot, rotF (g : R3 →L[ℝ] R3) W X = 0 := fun g => by
    have : star (g : R3 →L[ℝ] R3) X ∉ tsupport W := fun h => hX (by
      have := hR h
      rwa [Metric.mem_closedBall, dist_zero_right, norm_star_rot_apply,
        ← dist_zero_right] at this)
    simp [rotF, image_eq_zero_of_notMem_tsupport this]
  simp [avgR, h0]

/-! ### Equivariance and radial symmetry -/

/-- **Equivariance**: `ΠW(QX) = ρ(Q) ΠW(X)` (left invariance of the Haar measure). -/
theorem avgR_eqv (hW : Continuous W) (Q : Rot) (X : R3) :
    avgR W ((Q : R3 →L[ℝ] R3) X) = rhoA Q (avgR W X) := by
  unfold avgR
  rw [← integral_mul_left_eq_self _ Q, ← ContinuousLinearMap.integral_comp_comm _
    (integrable_rotF hW X)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have e1 : ((Q * g : Rot) : R3 →L[ℝ] R3) = (Q : R3 →L[ℝ] R3) * (g : R3 →L[ℝ] R3) := rfl
  have e2 : star ((Q : R3 →L[ℝ] R3) * (g : R3 →L[ℝ] R3)) ((Q : R3 →L[ℝ] R3) X) =
      star (g : R3 →L[ℝ] R3) X := by
    rw [star_mul]
    change star (g : R3 →L[ℝ] R3) (star (Q : R3 →L[ℝ] R3) ((Q : R3 →L[ℝ] R3) X)) = _
    rw [star_rot_apply_rot]
  simp only [rotF, e1, e2]
  exact rhoA_comp _ _ _

/-- `(WithLp.toLp 2 fun i => f (rhoA A v (uIdx i)) : R3)` equals `A (WithLp.toLp 2 fun i => f (v
(uIdx i)))`. -/
theorem partU_rhoA (f : ℂ →L[ℝ] ℝ) (A : R3 →L[ℝ] R3) (v : St5) :
    (WithLp.toLp 2 fun i => f (rhoA A v (uIdx i)) : R3) =
      A (WithLp.toLp 2 fun i => f (v (uIdx i))) := by
  ext i
  rw [PiLp.toLp_apply, rhoA_apply_u, clm_apply_coord, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (A (e3 k) i : ℂ) * v (uIdx k) = (A (e3 k) i) • v (uIdx k) by
    rw [Complex.real_smul], map_smul, smul_eq_mul, PiLp.toLp_apply, mul_comm]

/-- An `O(3)`-equivariant field is radial. -/
theorem isRadialField_of_eqv (h : ∀ (Q : Rot) X, W ((Q : R3 →L[ℝ] R3) X) = rhoA Q (W X)) :
    IsRadialField W := by
  have hT : ∀ f : ℂ →L[ℝ] ℝ, IsEqv (partU f W) (fun X => f (W X 3)) (fun X => f (W X 4)) := by
    intro f Q X
    have hQ := h (Unitary.linearIsometryEquiv.symm Q) X
    rw [coe_linearIsometryEquiv_symm] at hQ
    refine ⟨?_, ?_, ?_⟩
    · simp only [partU, hQ]
      exact partU_rhoA f _ _
    · simp only [hQ, rhoA_apply_3]
    · simp only [hQ, rhoA_apply_4]
  obtain ⟨u1, p1, b1, h1⟩ := (hT Complex.reCLM).isRadT
  obtain ⟨u2, p2, b2, h2⟩ := (hT Complex.imCLM).isRadT
  refine ⟨fun ξ => (u1 ξ : ℂ) + Complex.I * u2 ξ, fun ξ => (p1 ξ : ℂ) + Complex.I * p2 ξ,
    fun ξ => (b1 ξ : ℂ) + Complex.I * b2 ξ, fun X => ⟨fun i => ?_, ?_, ?_⟩⟩
  · have e1 := congrArg (fun v : R3 => v i) (h1 X).1
    have e2 := congrArg (fun v : R3 => v i) (h2 X).1
    simp only [partU, PiLp.toLp_apply, Complex.reCLM_apply, Complex.imCLM_apply, PiLp.smul_apply,
      smul_eq_mul] at e1 e2
    apply Complex.ext <;> simp [e1, e2] <;> ring
  · have e1 := (h1 X).2.1
    have e2 := (h2 X).2.1
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    apply Complex.ext <;> simp [e1, e2]
  · have e1 := (h1 X).2.2
    have e2 := (h2 X).2.2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    apply Complex.ext <;> simp [e1, e2]

/-- If `W` is continuous, then `avgR W` is radial. -/
theorem isRadialField_avgR (hW : Continuous W) : IsRadialField (avgR W) :=
  isRadialField_of_eqv (avgR_eqv hW)

/-- A radial field is equivariant under every isometry `A`. -/
theorem radial_eqv (hW : IsRadialField W) (A : R3 →L[ℝ] R3) (hA : ∀ x, ‖A x‖ = ‖x‖) (X : R3) :
    W (A X) = rhoA A (W X) := by
  obtain ⟨u, p, b, h⟩ := hW
  refine st5_ext (fun i => ?_) ?_ ?_
  · rw [rhoA_apply_u, (h (A X)).1 i, hA, clm_apply_coord]
    simp only [(h X).1, Finset.sum_div]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [rhoA_apply_3, (h (A X)).2.1, (h X).2.1, hA]
  · rw [rhoA_apply_4, (h (A X)).2.2, (h X).2.2, hA]

/-- `Π` **fixes radial fields**. -/
theorem avgR_of_radial (hW : IsRadialField W) : avgR W = W := by
  funext X
  have h : ∀ g : Rot, rotF (g : R3 →L[ℝ] R3) W X = W X := fun g => by
    rw [rotF, radial_eqv hW _ (norm_star_rot_apply g) X, ← rhoA_comp]
    rw [show (g : R3 →L[ℝ] R3).comp (star (g : R3 →L[ℝ] R3)) = ContinuousLinearMap.id ℝ R3 by
      ext1 x; exact rot_apply_star_rot g x]
    exact rhoA_id _
  simp [avgR, h]

/-! ### Linearity and the projector on test functions -/

/-- If `V` is continuous and `W` is continuous, then `avgR` preserves addition. -/
theorem avgR_add {V : R3 → St5} (hV : Continuous V) (hW : Continuous W) :
    avgR (V + W) = avgR V + avgR W := by
  funext X
  simp only [avgR, rotF, Pi.add_apply, map_add]
  exact integral_add (integrable_rotF hV X) (integrable_rotF hW X)

/-- `avgR` preserves scalar multiplication. -/
theorem avgR_smul (c : ℂ) : avgR (c • W) = c • avgR W := by
  funext X
  simp only [avgR, rotF, Pi.smul_apply, map_smul]
  exact integral_smul c _

/-- The rotation average as a `ℂ`-linear map from test functions to radial test fields. -/
def radialize : 𝓓((⊤ : Opens R3), St5) →ₗ[ℂ] radialTest where
  toFun U := ⟨avgR (U : R3 → St5), contDiff_avgR U.contDiff, hasCompactSupport_avgR
    U.hasCompactSupport, isRadialField_avgR U.continuous⟩
  map_add' U V := Subtype.ext (avgR_add U.continuous V.continuous)
  map_smul' c _ := Subtype.ext (avgR_smul c)

/-- `(radialize U : R3 → St5)` equals `avgR (U : R3 → St5)`. -/
theorem radialize_apply (U : 𝓓((⊤ : Opens R3), St5)) :
    (radialize U : R3 → St5) = avgR (U : R3 → St5) := rfl

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
