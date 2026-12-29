import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Weights.Main
import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.Basic

/-!
# The linearized Euler operator as a `5 × 5` first-order system (BCGJVY (3.9c), (3.10))

The linearized operators `L_{U,s}, L_{P,s}, L_{B,s}` (3.9c) are defined in `Linearized.lean`
(`Background.LU/LP/LB`) on real fields. For the Hilbert-space theory of §4 (complex spaces
`X^n_{ℂ,η}` (4.20), semigroups, spectral projections) we write
`L_{E,s} = (L_{U,s}, L_{P,s}, L_{B,s})`
acting on `ℂ⁵`-valued fields `W = (U₁, U₂, U₃, P, B)` (indices `0,1,2 | 3 | 4`) in the form of a
symmetric hyperbolic system (`HyperbolicEquations.SymmetricSystem.op`):

  `L_{E,s} W = −Σₖ Aₖ(X) ∂ₖW + Z(X) W`,
  `Aₖ = (c̄_x Xₖ + Ūₖ) Id + C̄_s (e_k ⊗ e_P + e_P ⊗ e_k)`   (`aMat`, `Acoef`),

with the zero-order matrix `Z` of (3.9c) (`zMat`, `Zcoef`). The symmetrizer of (2.27), (4.6) is
`diag(1, 1, 1, 1, 3/2)`; it commutes with every `Aₖ`.

* `opE bg s` — the operator for a `Background` `bg` (`Linearized.lean`) at time `s`;
* `LEs P χ R0 s` — `L_{E,s}` (3.9c), around the modified profile `P.modBg χ R0`;
* `limBg P`, `LE P` — the limiting operator `L_E = L_{E,∞}` (3.10): background `C̄_s = C̄`;
  `limBg_EC`, `limBg_EU`: the errors vanish (the profile solves (2.9));
* `opE_embed` — identification with `Background.LU/LP/LB` on real fields;
* `radialTest` — the smooth compactly supported radially symmetric fields (footnote 28);
* rotation equivariance (`BgEqv`, `IsEqv`, `IsRadT`): a real triple is radial iff it is
  `O(3)`-equivariant (Householder reflections), `L_{U,P,B}` preserve equivariance, hence
  `opE_mem_radialTest` (smooth equivariant coefficients `BgSmooth`), `LE_mem_radialTest`, and
  `LEs_mem_radialTest` for `R₀ ≥ 0` (the hypothesis `0 ≤ R₀` is needed: see its docstring).
-/

open Real Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations (pd)

/-- The state space `ℂ⁵` of `(U, P, B)`. -/
abbrev St5 := EuclideanSpace ℂ (Fin 5)

/-! ### Matrices -/

/-- The elementary operator `v ↦ v_j e_i`. -/
def elem (i j : Fin 5) : St5 →L[ℂ] St5 :=
  (EuclideanSpace.proj j : St5 →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))

/-- The operator on `ℂ⁵` of a real `5 × 5` matrix. -/
def matOf (M : Fin 5 → Fin 5 → ℝ) : St5 →L[ℂ] St5 := ∑ i, ∑ j, ((M i j : ℝ) : ℂ) • elem i j

/-- `matOf M v i` expands as the sum `∑ j, (M i j : ℂ) * v j`. -/
theorem matOf_apply (M : Fin 5 → Fin 5 → ℝ) (v : St5) (i : Fin 5) :
    matOf M v i = ∑ j, (M i j : ℂ) * v j := by
  simp [matOf, elem, Finset.sum_apply, Pi.single_apply, mul_ite]

/-- The velocity index `i ↦ i ∈ {0, 1, 2}`. -/
def uIdx (i : Fin 3) : Fin 5 := ⟨i, by omega⟩

/-- The principal symbol in direction `k`: `a Id + c (e_k ⊗ e_P + e_P ⊗ e_k)`. -/
def aMat (k : Fin 3) (a c : ℝ) (i j : Fin 5) : ℝ :=
  (if i = j then a else 0) + (if (i = uIdx k ∧ j = 3) ∨ (i = 3 ∧ j = uIdx k) then c else 0)

/-- `aMat k a c` is symmetric in its last two arguments. -/
theorem aMat_symm (k : Fin 3) (a c : ℝ) (i j : Fin 5) : aMat k a c i j = aMat k a c j i := by
  unfold aMat
  congr 1
  · by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · congr 1
    exact propext ⟨fun h ↦ h.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩),
      fun h ↦ h.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)⟩

/-- The zero-order matrix of (3.9c), in terms of `∂ⱼŪᵢ` (`gU i j`), `∇·Ū`, `E_C`, `∂ᵢC̄_s`,
`∂ᵢC̄`, `C̄/C̄_s`, `E_U`, `c̄_v`. Rows/columns `0,1,2 | 3 | 4` are `U | P | B`. -/
def zMat (gU : Fin 3 → Fin 3 → ℝ) (divU EC : ℝ) (dCs dC : Fin 3 → ℝ) (ratio : ℝ)
    (EU : Fin 3 → ℝ) (cv : ℝ) (i j : Fin 5) : ℝ :=
  if hi : (i : ℕ) < 3 then
    if hj : (j : ℕ) < 3 then
      (if i = j then 3 * cv - 2 / 3 * divU - EC else 0) - gU ⟨i, hi⟩ ⟨j, hj⟩
    else if j = 3 then -2 * dCs ⟨i, hi⟩ + 3 * ratio * dC ⟨i, hi⟩
    else 3 * ratio * dC ⟨i, hi⟩
  else if i = 3 then
    if hj : (j : ℕ) < 3 then -dCs ⟨j, hj⟩ - 2 / 3 * EU ⟨j, hj⟩
    else if j = 3 then 3 * cv - divU - 2 * EC else 0
  else
    if hj : (j : ℕ) < 3 then 2 / 3 * EU ⟨j, hj⟩
    else if j = 3 then 2 * EC else 3 * cv - divU

/-! ### The operator -/

section Op

variable (bg : Background)

/-- `Aₖ(X) = (c̄_x Xₖ + Ūₖ(X)) Id + C̄_s(X)(e_k ⊗ e_P + e_P ⊗ e_k)`. -/
def Acoef (s : ℝ) (k : Fin 3) (X : R3) : St5 →L[ℂ] St5 :=
  matOf (aMat k (bg.cx * X k + bg.Ub X k) (bg.Cs s X))

/-- The zero-order coefficient `Z(X)` of (3.9c). -/
def Zcoef (s : ℝ) (X : R3) : St5 →L[ℂ] St5 :=
  matOf (zMat (fun i j ↦ fderiv ℝ bg.Ub X (e3 j) i) (div3 bg.Ub X) (bg.EC s X)
    (fun i ↦ fderiv ℝ (bg.Cs s) X (e3 i)) (fun i ↦ fderiv ℝ bg.C X (e3 i))
    (bg.C X / bg.Cs s X) (fun i ↦ bg.EU s X i) bg.cv)

/-- **The linearized Euler operator** `L_{E,s}W = −Σₖ Aₖ ∂ₖW + Z W` (3.9c) on `ℂ⁵`-valued fields. -/
def opE (s : ℝ) (W : R3 → St5) (X : R3) : St5 :=
  -(∑ k, Acoef bg s k X (pd k W X)) + Zcoef bg s X (W X)

end Op

/-- The embedding of a real field `(U, P, B)` into `ℂ⁵`. -/
def embed (U : R3 → R3) (Pf Bf : R3 → ℝ) (X : R3) : St5 :=
  WithLp.toLp 2 fun c ↦ if h : (c : ℕ) < 3 then ((U X ⟨c, h⟩ : ℝ) : ℂ)
    else if c = 3 then ((Pf X : ℝ) : ℂ) else ((Bf X : ℝ) : ℂ)

/-- The real-linear embedding `ℝ³ × ℝ × ℝ → ℂ⁵`. -/
def embL : (R3 × ℝ × ℝ) →L[ℝ] St5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ WithLp.toLp 2 fun c ↦ if h : (c : ℕ) < 3 then ((t.1 ⟨c, h⟩ : ℝ) : ℂ)
        else if c = 3 then ((t.2.1 : ℝ) : ℂ) else ((t.2.2 : ℝ) : ℂ)
      map_add' := fun a b ↦ by
        ext c; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun r a ↦ by
        ext c; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp [Complex.real_smul] }

/-- `embed U Pf Bf` is given pointwise by `fun X ↦ embL (U X, Pf X, Bf X)`. -/
theorem embed_eq (U : R3 → R3) (Pf Bf : R3 → ℝ) :
    embed U Pf Bf = fun X ↦ embL (U X, Pf X, Bf X) := rfl

/-- `fderiv ℝ U X v` expands as the sum `∑ k : Fin 3, v k • fderiv ℝ U X (e3 k)`. -/
theorem fderiv_apply_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (U : R3 → F)
    (X v : R3) :
    fderiv ℝ U X v = ∑ k : Fin 3, v k • fderiv ℝ U X (e3 k) := by
  conv_lhs => rw [show v = ∑ k : Fin 3, v k • e3 k by
    simpa [e3] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm]
  simp [map_sum, map_smul]

/-- Assume `U` is differentiable, `Pf` is differentiable, and `Bf` is differentiable. Then `pd k
(embed U Pf Bf) X` equals `embL (fderiv ℝ U X (e3 k), fderiv ℝ Pf X (e3 k), fderiv ℝ Bf X (e3
k))`. -/
theorem pd_embed {U : R3 → R3} {Pf Bf : R3 → ℝ} (hU : Differentiable ℝ U)
    (hP : Differentiable ℝ Pf) (hB : Differentiable ℝ Bf) (k : Fin 3) (X : R3) :
    pd k (embed U Pf Bf) X =
      embL (fderiv ℝ U X (e3 k), fderiv ℝ Pf X (e3 k), fderiv ℝ Bf X (e3 k)) := by
  have h := embL.hasFDerivAt.comp X
    ((hU X).hasFDerivAt.prodMk ((hP X).hasFDerivAt.prodMk (hB X).hasFDerivAt))
  rw [HyperbolicEquations.pd, embed_eq,
    HasFDerivAt.fderiv (f := fun X ↦ embL (U X, Pf X, Bf X)) h]
  rfl

/-- `embL t (uIdx i)` equals `((t.1 i : ℝ) : ℂ)`. -/
theorem embL_u (t : R3 × ℝ × ℝ) (i : Fin 3) : embL t (uIdx i) = ((t.1 i : ℝ) : ℂ) := by
  simp [embL, uIdx]

/-- `embL t 3` equals `((t.2.1 : ℝ) : ℂ)`. -/
theorem embL_3 (t : R3 × ℝ × ℝ) : embL t 3 = ((t.2.1 : ℝ) : ℂ) := by simp [embL]

/-- `embL t 4` equals `((t.2.2 : ℝ) : ℂ)`. -/
theorem embL_4 (t : R3 × ℝ × ℝ) : embL t 4 = ((t.2.2 : ℝ) : ℂ) := by simp [embL]

/-- `⟪a, b⟫` expands as the sum `∑ k : Fin 3, a k * b k`. -/
theorem inner_eq_sum (a b : R3) : ⟪a, b⟫ = ∑ k : Fin 3, a k * b k := by
  simp [PiLp.inner_apply, mul_comm]

/-- If `2 < 3`, then `(⟨2, h⟩ : Fin 3)` equals `2`. -/
theorem fin3_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- **Identification** with the operators `L_{U,s}, L_{P,s}, L_{B,s}` of `Linearized.lean`
(3.9c): for real differentiable fields, `opE` acts componentwise as `(LU, LP, LB)`. -/
theorem opE_embed (bg : Background) (s : ℝ) (Ut : ℝ → R3 → R3) (Pt Bt : ℝ → R3 → ℝ)
    (hU : Differentiable ℝ (Ut s)) (hP : Differentiable ℝ (Pt s)) (hB : Differentiable ℝ (Bt s))
    (X : R3) :
    opE bg s (embed (Ut s) (Pt s) (Bt s)) X =
      embed (bg.LU Ut Pt Bt s) (bg.LP Ut Pt s) (bg.LB Ut Pt Bt s) X := by
  ext c
  simp only [opE, Acoef, Zcoef, pd_embed hU hP hB, PiLp.add_apply, PiLp.neg_apply,
    matOf_apply, Fin.sum_univ_five, Fin.sum_univ_three]
  rw [embed_eq, embed_eq]
  fin_cases c
  all_goals
    simp only [Background.LU, Background.LP, Background.LB]
    rw [fderiv_apply_sum (Ut s) X (bg.cx • X + bg.Ub X),
      fderiv_apply_sum (Pt s) X (bg.cx • X + bg.Ub X),
      fderiv_apply_sum (Bt s) X (bg.cx • X + bg.Ub X), fderiv_apply_sum bg.Ub X (Ut s X)]
    simp only [aMat, zMat, embL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.sub_apply, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Implosion.gradient_apply_e3, div3, inner_eq_sum,
      Fin.sum_univ_three, uIdx]
    norm_num [Fin.ext_iff]
    simp only [e3]
    ring


variable (P : ImplodingProfile)

/-- **`L_{E,s}`** (3.9c): the linearized operator around the modified profile `(Ū, C̄_s)`. -/
def LEs (χ : R3 → ℝ) (R0 s : ℝ) : (R3 → St5) → R3 → St5 := opE (P.modBg χ R0) s

/-- The limiting background (3.10a): `(Ū, C̄)` with `C̄_s = C̄` (`s = ∞`). -/
def limBg : Background where
  cx := P.cx
  cv := P.cv
  Ub := velField P.U
  C := soundField P.C
  Cs := fun _ ↦ soundField P.C

/-- **`L_E = L_{E,∞}`** (3.10). -/
def LE : (R3 → St5) → R3 → St5 := opE (limBg P) 0

/-- `E_C = 0` for the limiting background: `(Ū, C̄)` solves (2.9). -/
theorem limBg_EC (s : ℝ) (X : R3) : (limBg P).EC s X = 0 := by
  have hsound : fderiv ℝ (soundField P.C) X (P.cx • X + velField P.U X) +
      1 / 3 * soundField P.C X * div3 (velField P.U) X = P.cv * soundField P.C X :=
    P.euler_sound X
  rw [Background.EC, dS]
  simp only [limBg]
  rw [deriv_const, zero_add, hsound, sub_self, mul_zero]

/-- `E_U = 0` for the limiting background: `(Ū, C̄)` solves (2.9). -/
theorem limBg_EU (s : ℝ) (X : R3) : (limBg P).EU s X = 0 := by
  have hCb : DifferentiableAt ℝ (soundField P.C) X :=
    (P.contDiff_sound.differentiable (by simp)) X
  have he := (limBg P).EU_eq_of_vel (s := s) (X := X)
    hCb (P.soundField_pos X).ne' (P.euler_vel X)
  change (limBg P).EU s X = (soundField P.C X)⁻¹ •
    ((3 * soundField P.C X) • gradient (soundField P.C) X -
      (3 * soundField P.C X) • gradient (soundField P.C) X) at he
  simpa only [sub_self, smul_zero] using he

/-! ### Radially symmetric test fields -/

/-- `W = (U, P, B)` is radially symmetric (footnote 28): `U(y) = u(|y|) y/|y|`, `P(y) = p(|y|)`,
`B(y) = b(|y|)` (with `y/|y| = 0` at `y = 0`). -/
def IsRadialField (W : R3 → St5) : Prop :=
  ∃ u p b : ℝ → ℂ, ∀ X : R3, (∀ i : Fin 3, W X (uIdx i) = u ‖X‖ * ((X i / ‖X‖ : ℝ) : ℂ)) ∧
    W X 3 = p ‖X‖ ∧ W X 4 = b ‖X‖

/-- `W` is real-valued. -/
def IsRealField (W : R3 → St5) : Prop := ∀ X c, (W X c).im = 0

/-- The smooth compactly supported radially symmetric `ℂ⁵`-valued fields, whose completions are the
spaces `X^n_{ℂ,η}` (4.20). -/
def radialTest : Submodule ℂ (R3 → St5) where
  carrier := {W | ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ IsRadialField W}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, ⟨0, 0, 0, fun X ↦ by simp⟩⟩
  add_mem' := by
    rintro V W ⟨hV1, hV2, u, p, b, hV⟩ ⟨hW1, hW2, u', p', b', hW⟩
    refine ⟨hV1.add hW1, hV2.add hW2, u + u', p + p', b + b', fun X ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hV X
    obtain ⟨h1', h2', h3'⟩ := hW X
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · simp [h1 i, h1' i, add_mul]
    · simp [h2, h2']
    · simp [h3, h3']
  smul_mem' := by
    rintro c W ⟨hW1, hW2, u, p, b, hW⟩
    refine ⟨hW1.const_smul c, hW2.smul_left, c • u, c • p, c • b, fun X ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hW X
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · simp [h1 i, mul_assoc]
    · simp [h2]
    · simp [h3]

/-! ### Rotation equivariance -/

section Equivariance

variable (Q : R3 ≃ₗᵢ[ℝ] R3)

/-- `div3 F X` equals `LinearMap.trace ℝ R3 (fderiv ℝ F X : R3 →ₗ[ℝ] R3)`. -/
theorem div3_eq_trace (F : R3 → R3) (X : R3) :
    div3 F X = LinearMap.trace ℝ R3 (fderiv ℝ F X : R3 →ₗ[ℝ] R3) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace]
  simp [div3, LinearMap.toMatrix_apply, Matrix.diag]

/-- If `f` is differentiable, then `fderiv ℝ (fun Y ↦ f (Q Y)) X v` equals `fderiv ℝ f (Q X) (Q
v)`. -/
theorem fderiv_comp_isom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    (hf : Differentiable ℝ f) (X v : R3) :
    fderiv ℝ (fun Y ↦ f (Q Y)) X v = fderiv ℝ f (Q X) (Q v) := by
  have h := (hf (Q X)).hasFDerivAt.comp X (Q.toContinuousLinearEquiv.hasFDerivAt (x := X))
  rw [show (fun Y ↦ f (Q Y)) = f ∘ Q from rfl, h.fderiv]
  rfl

/-- Equivariant vector fields: `Df(QX)(Qv) = Q Df(X) v`. -/
theorem fderiv_vec_eqv {U : R3 → R3} (hU : Differentiable ℝ U)
    (hQ : ∀ X, U (Q X) = Q (U X)) (X v : R3) :
    fderiv ℝ U (Q X) (Q v) = Q (fderiv ℝ U X v) := by
  rw [← fderiv_comp_isom Q hU]
  have he : (fun Y ↦ U (Q Y)) = fun Y ↦ Q (U Y) := funext hQ
  rw [he]
  have h := (Q.toContinuousLinearEquiv.hasFDerivAt (x := U X)).comp X (hU X).hasFDerivAt
  exact congrArg (fun L ↦ L v) h.fderiv

/-- Invariant scalar fields: `Df(QX)(Qv) = Df(X) v`. -/
theorem fderiv_scal_eqv {f : R3 → ℝ} (hf : Differentiable ℝ f) (hQ : ∀ X, f (Q X) = f X)
    (X v : R3) : fderiv ℝ f (Q X) (Q v) = fderiv ℝ f X v := by
  rw [← fderiv_comp_isom Q hf]
  have he : (fun Y ↦ f (Q Y)) = f := funext hQ
  rw [he]

/-- If `f` is differentiable and `∀ X, f (Q X) = f X`, then the gradient of `f` at `Q X` equals `Q
(gradient f X)`. -/
theorem gradient_eqv {f : R3 → ℝ} (hf : Differentiable ℝ f) (hQ : ∀ X, f (Q X) = f X)
    (X : R3) : gradient f (Q X) = Q (gradient f X) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have h1 : ⟪gradient f (Q X), w⟫ = fderiv ℝ f (Q X) w := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ⟪gradient f X, Q.symm w⟫ = fderiv ℝ f X (Q.symm w) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [h1, show w = Q (Q.symm w) by simp, fderiv_scal_eqv Q hf hQ, ← h2,
    LinearIsometryEquiv.inner_map_map]

/-- If `U` is differentiable and `∀ X, U (Q X) = Q (U X)`, then `div3 U (Q X)` equals `div3 U X`.
-/
theorem div3_eqv {U : R3 → R3} (hU : Differentiable ℝ U) (hQ : ∀ X, U (Q X) = Q (U X))
    (X : R3) : div3 U (Q X) = div3 U X := by
  rw [div3_eq_trace, div3_eq_trace]
  have h : (fderiv ℝ U (Q X) : R3 →ₗ[ℝ] R3) =
      Q.toLinearEquiv.conj (fderiv ℝ U X : R3 →ₗ[ℝ] R3) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply, ContinuousLinearMap.coe_coe]
    have := fderiv_vec_eqv Q hU hQ X (Q.symm v)
    simp only [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]; rfl
  rw [h, LinearMap.trace_conj']

/-- Hypotheses: a rotation-equivariant smooth background at time `s`. -/
structure BgEqv (bg : Background) (s : ℝ) : Prop where
  /-- The velocity profile is differentiable. -/
  diff_Ub : Differentiable ℝ bg.Ub
  /-- The truncated sound speed is differentiable. -/
  diff_Cs : Differentiable ℝ (bg.Cs s)
  /-- The sound-speed profile is differentiable. -/
  diff_C : Differentiable ℝ bg.C
  /-- The velocity profile is rotation equivariant: `Ū(QX) = Q Ū(X)`. -/
  Ub_eqv : ∀ (Q : R3 ≃ₗᵢ[ℝ] R3) X, bg.Ub (Q X) = Q (bg.Ub X)
  /-- The truncated sound speed is rotation invariant, at every time. -/
  Cs_eqv : ∀ (Q : R3 ≃ₗᵢ[ℝ] R3) τ X, bg.Cs τ (Q X) = bg.Cs τ X
  /-- The sound-speed profile is rotation invariant. -/
  C_eqv : ∀ (Q : R3 ≃ₗᵢ[ℝ] R3) X, bg.C (Q X) = bg.C X
  /-- The error term `E_U` is rotation equivariant. -/
  EU_eqv : ∀ (Q : R3 ≃ₗᵢ[ℝ] R3) X, bg.EU s (Q X) = Q (bg.EU s X)

/-- A real triple `(U, P, B)` is rotation equivariant. -/
def IsEqv (U : R3 → R3) (Pf Bf : R3 → ℝ) : Prop :=
  ∀ (Q : R3 ≃ₗᵢ[ℝ] R3) X, U (Q X) = Q (U X) ∧ Pf (Q X) = Pf X ∧ Bf (Q X) = Bf X

section

variable {bg : Background} {s : ℝ} (h : BgEqv bg s) (Q : R3 ≃ₗᵢ[ℝ] R3)
include h

/-- `bg.cx • Q X + bg.Ub (Q X)` equals `Q (bg.cx • X + bg.Ub X)`. -/
theorem BgEqv.transport (X : R3) : bg.cx • Q X + bg.Ub (Q X) = Q (bg.cx • X + bg.Ub X) := by
  rw [h.Ub_eqv, map_add, map_smul]

/-- `bg.EC s (Q X)` equals `bg.EC s X`. -/
theorem BgEqv.EC_eqv (X : R3) : bg.EC s (Q X) = bg.EC s X := by
  simp only [Background.EC, dS, h.Cs_eqv Q, h.transport Q,
    fderiv_scal_eqv Q h.diff_Cs (h.Cs_eqv Q s), div3_eqv Q h.diff_Ub (h.Ub_eqv Q)]

/-- Assume `U` is differentiable, `Pf` is differentiable, and `IsEqv U Pf Bf`. Then `bg.LU (fun _
↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s (Q X)` equals `Q (bg.LU (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦
Bf) s X)`. -/
theorem BgEqv.LU_eqv {U : R3 → R3} {Pf Bf : R3 → ℝ} (hU : Differentiable ℝ U)
    (hP : Differentiable ℝ Pf) (hW : IsEqv U Pf Bf) (X : R3) :
    bg.LU (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s (Q X) =
      Q (bg.LU (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s X) := by
  have hUQ := fun X ↦ (hW Q X).1
  have hPQ := fun X ↦ (hW Q X).2.1
  have hBQ := fun X ↦ (hW Q X).2.2
  simp only [Background.LU, h.transport Q, fderiv_vec_eqv Q hU hUQ,
    gradient_eqv Q hP hPQ, gradient_eqv Q h.diff_Cs (h.Cs_eqv Q s),
    gradient_eqv Q h.diff_C (h.C_eqv Q), div3_eqv Q h.diff_Ub (h.Ub_eqv Q), h.EC_eqv Q,
    hUQ, hPQ, hBQ, h.Cs_eqv Q, h.C_eqv Q, fderiv_vec_eqv Q h.diff_Ub (h.Ub_eqv Q),
    map_sub, map_add, map_smul, map_neg]

/-- Assume `U` is differentiable, `Pf` is differentiable, and `IsEqv U Pf Bf`. Then `bg.LP (fun _
↦ U) (fun _ ↦ Pf) s (Q X)` equals `bg.LP (fun _ ↦ U) (fun _ ↦ Pf) s X`. -/
theorem BgEqv.LP_eqv {U : R3 → R3} {Pf Bf : R3 → ℝ} (hU : Differentiable ℝ U)
    (hP : Differentiable ℝ Pf) (hW : IsEqv U Pf Bf) (X : R3) :
    bg.LP (fun _ ↦ U) (fun _ ↦ Pf) s (Q X) = bg.LP (fun _ ↦ U) (fun _ ↦ Pf) s X := by
  have hUQ := fun X ↦ (hW Q X).1
  have hPQ := fun X ↦ (hW Q X).2.1
  simp only [Background.LP]
  rw [h.transport Q, fderiv_scal_eqv Q hP hPQ]
  simp only [gradient_eqv Q h.diff_Cs (h.Cs_eqv Q s), div3_eqv Q h.diff_Ub (h.Ub_eqv Q),
    div3_eqv Q hU hUQ, h.EC_eqv Q, h.EU_eqv Q, hUQ, hPQ, h.Cs_eqv Q, ← map_smul, ← map_add,
    LinearIsometryEquiv.inner_map_map]

/-- If `Bf` is differentiable and `IsEqv U Pf Bf`, then `bg.LB (fun _ ↦ U) (fun _ ↦ Pf) (fun _
↦ Bf) s (Q X)` equals `bg.LB (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s X`. -/
theorem BgEqv.LB_eqv {U : R3 → R3} {Pf Bf : R3 → ℝ} (hB : Differentiable ℝ Bf)
    (hW : IsEqv U Pf Bf) (X : R3) :
    bg.LB (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s (Q X) =
      bg.LB (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s X := by
  have hUQ := fun X ↦ (hW Q X).1
  have hPQ := fun X ↦ (hW Q X).2.1
  have hBQ := fun X ↦ (hW Q X).2.2
  simp only [Background.LB, h.transport Q, fderiv_scal_eqv Q hB hBQ,
    div3_eqv Q h.diff_Ub (h.Ub_eqv Q), h.EC_eqv Q, h.EU_eqv Q, hUQ, hPQ, hBQ,
    LinearIsometryEquiv.inner_map_map]

/-- Applying the linearized operator in an equivariant background preserves rotation equivariance
of the field. -/
theorem BgEqv.L_isEqv {U : R3 → R3} {Pf Bf : R3 → ℝ} (hU : Differentiable ℝ U)
    (hP : Differentiable ℝ Pf) (hB : Differentiable ℝ Bf) (hW : IsEqv U Pf Bf) :
    IsEqv (bg.LU (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s)
      (bg.LP (fun _ ↦ U) (fun _ ↦ Pf) s) (bg.LB (fun _ ↦ U) (fun _ ↦ Pf) (fun _ ↦ Bf) s) :=
  fun Q X ↦ ⟨h.LU_eqv Q hU hP hW X, h.LP_eqv Q hU hP hW X, h.LB_eqv Q hB hW X⟩

end

/-- A real radial triple: `U = u(|X|)X/|X|`, `P = p(|X|)`, `B = b(|X|)`. -/
def IsRadT (U : R3 → R3) (Pf Bf : R3 → ℝ) : Prop :=
  ∃ u p b : ℝ → ℝ, ∀ X, U X = (u ‖X‖ / ‖X‖) • X ∧ Pf X = p ‖X‖ ∧ Bf X = b ‖X‖

/-- The radial transformation law gives equivariance under rotations. -/
theorem IsRadT.isEqv {U : R3 → R3} {Pf Bf : R3 → ℝ} (h : IsRadT U Pf Bf) : IsEqv U Pf Bf := by
  obtain ⟨u, p, b, h⟩ := h
  intro Q X
  obtain ⟨h1, h2, h3⟩ := h X
  obtain ⟨h1', h2', h3'⟩ := h (Q X)
  rw [h1', h2', h3', h1, h2, h3, LinearIsometryEquiv.norm_map, map_smul]
  exact ⟨rfl, rfl, rfl⟩

/-- A vector fixed by all isometries fixing `e₀` is parallel to `e₀`. -/
theorem eq_smul_eR_of_fixed {V : R3}
    (h : ∀ Q : R3 ≃ₗᵢ[ℝ] R3, Q eR = eR → Q V = V) : V = ⟪V, eR⟫ • eR := by
  set w := V - ⟪V, eR⟫ • eR
  have hw : ⟪w, eR⟫ = 0 := by
    simp only [w, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_eR]
    simp
  have hfix : (ℝ ∙ w)ᗮ.reflection eR = eR :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw)
  have h1 := h _ hfix
  have h2 : (ℝ ∙ w)ᗮ.reflection w = -w :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg w
  have hV : V = w + ⟪V, eR⟫ • eR := by simp [w]
  have h3 : (ℝ ∙ w)ᗮ.reflection V = -w + ⟪V, eR⟫ • eR := by
    conv_lhs => rw [hV]
    rw [map_add, map_smul, h2, hfix]
  have hw0 : w = 0 := by
    have : -w + ⟪V, eR⟫ • eR = w + ⟪V, eR⟫ • eR := by rw [← h3, h1, ← hV]
    have : -w = w := add_right_cancel this
    have h2w : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel w
    exact (smul_eq_zero.1 h2w).resolve_left two_ne_zero
  calc V = w + ⟪V, eR⟫ • eR := hV
    _ = ⟪V, eR⟫ • eR := by rw [hw0, zero_add]

/-- Rotation equivariance implies the radial transformation law. -/
theorem IsEqv.isRadT {U : R3 → R3} {Pf Bf : R3 → ℝ} (h : IsEqv U Pf Bf) : IsRadT U Pf Bf := by
  refine ⟨fun ξ ↦ ⟪U (ξ • eR), eR⟫, fun ξ ↦ Pf (ξ • eR), fun ξ ↦ Bf (ξ • eR), fun X ↦ ?_⟩
  set ξ := ‖X‖
  have hn : ‖ξ • eR‖ = ‖X‖ := by simp [ξ, norm_smul]
  set H := (ℝ ∙ (ξ • eR - X))ᗮ.reflection
  have hH : H (ξ • eR) = X := Submodule.reflection_sub hn
  have hpar : U (ξ • eR) = ⟪U (ξ • eR), eR⟫ • eR := by
    refine eq_smul_eR_of_fixed fun Q hQ ↦ ?_
    have := (h Q (ξ • eR)).1
    rw [map_smul, hQ] at this
    exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · by_cases hX : X = 0
    · have h0 := (h (LinearIsometryEquiv.neg ℝ) 0).1
      simp only [LinearIsometryEquiv.coe_neg, neg_zero] at h0
      have : U 0 = 0 := by
        have h2 : (2 : ℝ) • U 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h0]; exact neg_add_cancel _
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      rw [hX, this, smul_zero]
    · have hξ : ξ ≠ 0 := norm_ne_zero_iff.2 hX
      have hHe : H eR = ξ⁻¹ • X := by
        rw [← hH, map_smul, smul_smul, inv_mul_cancel₀ hξ, one_smul]
      calc U X = U (H (ξ • eR)) := by rw [hH]
        _ = H (U (ξ • eR)) := (h H _).1
        _ = (⟪U (ξ • eR), eR⟫ / ξ) • X := by
          nth_rewrite 1 [hpar]
          rw [map_smul, hHe, smul_smul, div_eq_mul_inv]
  · calc Pf X = Pf (H (ξ • eR)) := by rw [hH]
      _ = Pf (ξ • eR) := (h H _).2.1
  · calc Bf X = Bf (H (ξ • eR)) := by rw [hH]
      _ = Bf (ξ • eR) := (h H _).2.2

/-! ### Smoothness and support of `opE W` -/

/-- Smooth coefficients of the background at time `s`. -/
structure BgSmooth (bg : Background) (s : ℝ) : Prop where
  /-- The velocity profile `Ū` is smooth. -/
  Ub : ContDiff ℝ ∞ bg.Ub
  /-- The truncated sound speed `C̄_s` is smooth. -/
  Cs : ContDiff ℝ ∞ (bg.Cs s)
  /-- The sound-speed profile `C̄` is smooth. -/
  C : ContDiff ℝ ∞ bg.C
  /-- The error term `E_C` is smooth. -/
  EC : ContDiff ℝ ∞ (bg.EC s)
  /-- The error term `E_U` is smooth. -/
  EU : ContDiff ℝ ∞ (bg.EU s)
  /-- The truncated sound speed does not vanish. -/
  Cs_ne : ∀ X, bg.Cs s X ≠ 0

/-- If `∀ i j, ContDiff ℝ ∞ fun X ↦ M X i j`, then the map `fun X ↦ matOf (M X)` is smooth. -/
theorem contDiff_matOf' {M : R3 → Fin 5 → Fin 5 → ℝ} (h : ∀ i j, ContDiff ℝ ∞ fun X ↦ M X i j) :
    ContDiff ℝ ∞ fun X ↦ matOf (M X) := by
  unfold matOf
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (Complex.ofRealCLM.contDiff.comp (h i j)).smul contDiff_const

/-- `aMat k a c i j` equals `(if i = j then 1 else 0) * a + (if (i = uIdx k ∧ j = 3) ∨ (i = 3 ∧ j
= uIdx k) then 1 else 0) * c`. -/
theorem aMat_eq (k : Fin 3) (a c : ℝ) (i j : Fin 5) :
    aMat k a c i j = (if i = j then 1 else 0) * a +
      (if (i = uIdx k ∧ j = 3) ∨ (i = 3 ∧ j = uIdx k) then 1 else 0) * c := by
  unfold aMat; split_ifs <;> ring

/-- Assume `∀ i j, ContDiff ℝ ∞ fun X ↦ gU X i j`, `divU` is smooth, `EC` is smooth, `ratio` is
smooth, `∀ i, ContDiff ℝ ∞ fun X ↦ dCs X i`, `∀ i, ContDiff ℝ ∞ fun X ↦ dC X i`, and `∀ i,
ContDiff ℝ ∞ fun X ↦ EU X i`. Then the map `fun X ↦ zMat (gU X) (divU X) (EC X) (dCs X) (dC X)
(ratio X) (EU X) cv i j` is smooth. -/
theorem contDiff_zMat {gU : R3 → Fin 3 → Fin 3 → ℝ} {divU EC ratio : R3 → ℝ}
    {dCs dC EU : R3 → Fin 3 → ℝ} (cv : ℝ)
    (hgU : ∀ i j, ContDiff ℝ ∞ fun X ↦ gU X i j) (hdiv : ContDiff ℝ ∞ divU)
    (hEC : ContDiff ℝ ∞ EC) (hr : ContDiff ℝ ∞ ratio) (hdCs : ∀ i, ContDiff ℝ ∞ fun X ↦ dCs X i)
    (hdC : ∀ i, ContDiff ℝ ∞ fun X ↦ dC X i) (hEU : ∀ i, ContDiff ℝ ∞ fun X ↦ EU X i)
    (i j : Fin 5) :
    ContDiff ℝ ∞ fun X ↦ zMat (gU X) (divU X) (EC X) (dCs X) (dC X) (ratio X) (EU X) cv i j := by
  fin_cases i <;> fin_cases j <;> simp only [zMat, Nat.ofNat_pos, ↓reduceDIte, Fin.zero_eta,
    Fin.isValue, ↓reduceIte, Nat.one_lt_ofNat, Fin.mk_one, zero_ne_one, zero_sub, Nat.lt_add_one,
    Fin.reduceFinMk, Fin.reduceEq, lt_self_iff_false, neg_mul, Nat.reduceLT,
    one_ne_zero] <;> fun_prop

/-- If `BgSmooth bg s`, then the map `fun X ↦ Acoef bg s k X` is smooth. -/
theorem BgSmooth.contDiff_Acoef {bg : Background} {s : ℝ} (h : BgSmooth bg s) (k : Fin 3) :
    ContDiff ℝ ∞ fun X ↦ Acoef bg s k X := by
  have hc : ContDiff ℝ ∞ fun X : R3 ↦ X k := ((contDiff_piLp (p := 2)).1 contDiff_id) k
  have hU : ContDiff ℝ ∞ fun X ↦ bg.Ub X k := ((contDiff_piLp (p := 2)).1 h.Ub) k
  have hCs := h.Cs
  unfold Acoef
  refine contDiff_matOf' fun i j ↦ ?_
  simp only [aMat_eq]
  fun_prop

/-- If `BgSmooth bg s`, then the map `fun X ↦ Zcoef bg s X` is smooth. -/
theorem BgSmooth.contDiff_Zcoef {bg : Background} {s : ℝ} (h : BgSmooth bg s) :
    ContDiff ℝ ∞ fun X ↦ Zcoef bg s X := by
  have hdUb : ContDiff ℝ ∞ (fderiv ℝ bg.Ub) := h.Ub.fderiv_right (m := ∞) le_rfl
  have h1 : ∀ a b : Fin 3, ContDiff ℝ ∞ fun X ↦ fderiv ℝ bg.Ub X (e3 b) a := fun a b ↦
    ((contDiff_piLp (p := 2)).1 (hdUb.clm_apply contDiff_const)) a
  have h2 : ContDiff ℝ ∞ (div3 bg.Ub) := by rw [div3_eq]; exact divL.contDiff.comp hdUb
  have h3 : ∀ a : Fin 3, ContDiff ℝ ∞ fun X ↦ fderiv ℝ (bg.Cs s) X (e3 a) := fun a ↦
    (h.Cs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have h4 : ∀ a : Fin 3, ContDiff ℝ ∞ fun X ↦ fderiv ℝ bg.C X (e3 a) := fun a ↦
    (h.C.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have h5 : ContDiff ℝ ∞ fun X ↦ bg.C X / bg.Cs s X := h.C.div h.Cs h.Cs_ne
  have h6 : ∀ a : Fin 3, ContDiff ℝ ∞ fun X ↦ bg.EU s X a := fun a ↦
    ((contDiff_piLp (p := 2)).1 h.EU) a
  exact contDiff_matOf' fun i j ↦ contDiff_zMat (gU := fun X i j ↦ fderiv ℝ bg.Ub X (e3 j) i)
    (dCs := fun X i ↦ fderiv ℝ (bg.Cs s) X (e3 i)) (dC := fun X i ↦ fderiv ℝ bg.C X (e3 i))
    (EU := fun X i ↦ bg.EU s X i) bg.cv h1 h2 h.EC h5 h3 h4 h6 i j

/-- If `W` is smooth and `BgSmooth bg s`, then `opE bg s W` is smooth. -/
theorem BgSmooth.contDiff_opE {bg : Background} {s : ℝ} (h : BgSmooth bg s) {W : R3 → St5}
    (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (opE bg s W) := by
  have hpd : ∀ k : Fin 3, ContDiff ℝ ∞ (pd k W) := fun k ↦
    (hW.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hA : ∀ k, ContDiff ℝ ∞ fun X ↦ (Acoef bg s k X).restrictScalars ℝ := fun k ↦
    (ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ).contDiff.comp (h.contDiff_Acoef k)
  have hZ : ContDiff ℝ ∞ fun X ↦ (Zcoef bg s X).restrictScalars ℝ :=
    (ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ).contDiff.comp h.contDiff_Zcoef
  change ContDiff ℝ ∞ fun X ↦ -(∑ k, (Acoef bg s k X).restrictScalars ℝ (pd k W X)) +
    (Zcoef bg s X).restrictScalars ℝ (W X)
  exact (ContDiff.sum fun k _ ↦ (hA k).clm_apply (hpd k)).neg.add (hZ.clm_apply hW)

/-- If `X` lies outside the topological support of `W`, then `opE bg s W X` vanishes. -/
theorem opE_eq_zero_of_notMem {bg : Background} {s : ℝ} {W : R3 → St5} {X : R3}
    (hX : X ∉ tsupport W) : opE bg s W X = 0 := by
  have h1 : W X = 0 := image_eq_zero_of_notMem_tsupport hX
  have h2 : ∀ k : Fin 3, pd k W X = 0 := fun k ↦ by
    simp [pd, fderiv_of_notMem_tsupport ℝ hX]
  simp [opE, h1, h2]

/-- If `W` has compact support, then `opE bg s W` has compact support. -/
theorem hasCompactSupport_opE {bg : Background} {s : ℝ} {W : R3 → St5}
    (hW : HasCompactSupport W) : HasCompactSupport (opE bg s W) :=
  hW.mono' fun X hX ↦ by
    by_contra h
    exact hX (opE_eq_zero_of_notMem h)

/-! ### Complex fields -/

/-- If `V` is differentiable and `W` is differentiable, then `opE bg s (V + W)` equals `opE bg s V
+ opE bg s W`. -/
theorem opE_add' (bg : Background) (s : ℝ) {V W : R3 → St5} (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) : opE bg s (V + W) = opE bg s V + opE bg s W := by
  funext X
  have hpd : ∀ k : Fin 3, pd k (V + W) X = pd k V X + pd k W X := fun k ↦ by
    simp only [pd]
    rw [fderiv_add (hV X) (hW X)]; rfl
  simp only [opE, hpd, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- If `W` is differentiable, then `opE bg s (c • W)` equals `c • opE bg s W`. -/
theorem opE_smul' (bg : Background) (s : ℝ) {W : R3 → St5} (hW : Differentiable ℝ W) (c : ℂ) :
    opE bg s (c • W) = c • opE bg s W := by
  funext X
  have hpd : ∀ k : Fin 3, pd k (c • W) X = c • pd k W X := fun k ↦ by
    simp only [pd]
    rw [fderiv_const_smul (hW X)]; rfl
  simp only [opE, hpd, Pi.smul_apply, map_smul, Finset.smul_sum, smul_add, smul_neg]

/-- The real/imaginary velocity part of a `ℂ⁵`-field. -/
def partU (f : ℂ → ℝ) (W : R3 → St5) (X : R3) : R3 := WithLp.toLp 2 fun i ↦ f (W X (uIdx i))

/-- If `W` is smooth, then `partU f W` is smooth. -/
theorem contDiff_partU {f : ℂ →L[ℝ] ℝ} {W : R3 → St5} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (partU f W) :=
  contDiff_piLp' (p := 2) fun i ↦ by
    simp only [partU, PiLp.toLp_apply]
    exact f.contDiff.comp (((contDiff_piLp (p := 2)).1 hW) (uIdx i))

/-- If `W` is smooth, then the map `fun X ↦ f (W X c)` is smooth. -/
theorem contDiff_part {f : ℂ →L[ℝ] ℝ} {W : R3 → St5} (hW : ContDiff ℝ ∞ W) (c : Fin 5) :
    ContDiff ℝ ∞ fun X ↦ f (W X c) :=
  f.contDiff.comp (((contDiff_piLp (p := 2)).1 hW) c)

/-- `W` equals `embed (partU Complex.re W) (fun X ↦ (W X 3).re) (fun X ↦ (W X 4).re) + Complex.I
• embed (partU Complex.im W) (fun X ↦ (W X 3).im) (fun X ↦ (W X 4).im)`. -/
theorem eq_embed_add (W : R3 → St5) :
    W = embed (partU Complex.re W) (fun X ↦ (W X 3).re) (fun X ↦ (W X 4).re) +
      Complex.I • embed (partU Complex.im W) (fun X ↦ (W X 3).im) (fun X ↦ (W X 4).im) := by
  funext X
  ext c
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    embed_eq]
  fin_cases c <;> simp [embL, partU, uIdx, Complex.re_add_im, mul_comm Complex.I]

/-- Taking the indicated pointwise parts of a radial field preserves its radial transformation
law. -/
theorem isRadT_part {W : R3 → St5} (hW : IsRadialField W) (f : ℂ →L[ℝ] ℝ) :
    IsRadT (partU f W) (fun X ↦ f (W X 3)) (fun X ↦ f (W X 4)) := by
  obtain ⟨u, p, b, h⟩ := hW
  refine ⟨fun ξ ↦ f (u ξ) , fun ξ ↦ f (p ξ), fun ξ ↦ f (b ξ), fun X ↦ ⟨?_, ?_, ?_⟩⟩
  · ext i
    simp only [partU, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, (h X).1 i]
    rw [show u ‖X‖ * ((X i / ‖X‖ : ℝ) : ℂ) = (X i / ‖X‖ : ℝ) • u ‖X‖ by
      rw [Complex.real_smul, mul_comm], map_smul, smul_eq_mul]
    ring
  · simp [(h X).2.1]
  · simp [(h X).2.2]

/-- **Rotation equivariance**: a first-order operator with smooth, equivariant coefficients
preserves radially symmetric test fields. -/
theorem opE_mem_radialTest {bg : Background} {s : ℝ} (hS : BgSmooth bg s) (hE : BgEqv bg s)
    {W : R3 → St5} (hW : W ∈ radialTest) : opE bg s W ∈ radialTest := by
  obtain ⟨hW1, hW2, hW3⟩ := hW
  refine ⟨hS.contDiff_opE hW1, hasCompactSupport_opE hW2, ?_⟩
  have hd : ∀ {g : R3 → R3}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun h ↦
    h.differentiable (by simp)
  have hd' : ∀ {g : R3 → ℝ}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun h ↦
    h.differentiable (by simp)
  set U1 := partU Complex.re W
  set P1 : R3 → ℝ := fun X ↦ (W X 3).re
  set B1 : R3 → ℝ := fun X ↦ (W X 4).re
  set U2 := partU Complex.im W
  set P2 : R3 → ℝ := fun X ↦ (W X 3).im
  set B2 : R3 → ℝ := fun X ↦ (W X 4).im
  have cU1 : ContDiff ℝ ∞ U1 := contDiff_partU (f := Complex.reCLM) hW1
  have cU2 : ContDiff ℝ ∞ U2 := contDiff_partU (f := Complex.imCLM) hW1
  have cP1 : ContDiff ℝ ∞ P1 := contDiff_part (f := Complex.reCLM) hW1 3
  have cB1 : ContDiff ℝ ∞ B1 := contDiff_part (f := Complex.reCLM) hW1 4
  have cP2 : ContDiff ℝ ∞ P2 := contDiff_part (f := Complex.imCLM) hW1 3
  have cB2 : ContDiff ℝ ∞ B2 := contDiff_part (f := Complex.imCLM) hW1 4
  have hemb : ∀ {U : R3 → R3} {Pf Bf : R3 → ℝ}, ContDiff ℝ ∞ U → ContDiff ℝ ∞ Pf →
      ContDiff ℝ ∞ Bf → Differentiable ℝ (embed U Pf Bf) := fun hU hP hB ↦ by
    rw [embed_eq]
    exact (embL.contDiff.comp (hU.prodMk (hP.prodMk hB))).differentiable (by simp)
  have hsplit : opE bg s W = fun X ↦
      embed (bg.LU (fun _ ↦ U1) (fun _ ↦ P1) (fun _ ↦ B1) s)
        (bg.LP (fun _ ↦ U1) (fun _ ↦ P1) s)
        (bg.LB (fun _ ↦ U1) (fun _ ↦ P1) (fun _ ↦ B1) s) X +
      Complex.I • embed (bg.LU (fun _ ↦ U2) (fun _ ↦ P2) (fun _ ↦ B2) s)
        (bg.LP (fun _ ↦ U2) (fun _ ↦ P2) s) (bg.LB (fun _ ↦ U2) (fun _ ↦ P2) (fun _ ↦ B2) s)
          X := by
    conv_lhs => rw [eq_embed_add W]
    rw [opE_add' bg s (hemb cU1 cP1 cB1) ((hemb cU2 cP2 cB2).const_smul _),
      opE_smul' bg s (hemb cU2 cP2 cB2)]
    funext X
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [opE_embed bg s (fun _ ↦ U1) (fun _ ↦ P1) (fun _ ↦ B1) (hd cU1) (hd' cP1) (hd' cB1),
      opE_embed bg s (fun _ ↦ U2) (fun _ ↦ P2) (fun _ ↦ B2) (hd cU2) (hd' cP2) (hd' cB2)]
  have r1 := (hE.L_isEqv (hd cU1) (hd' cP1) (hd' cB1)
    (isRadT_part hW3 Complex.reCLM).isEqv).isRadT
  have r2 := (hE.L_isEqv (hd cU2) (hd' cP2) (hd' cB2)
    (isRadT_part hW3 Complex.imCLM).isEqv).isRadT
  obtain ⟨u1, p1, b1, h1⟩ := r1
  obtain ⟨u2, p2, b2, h2⟩ := r2
  refine ⟨fun ξ ↦ (u1 ξ : ℂ) + Complex.I * u2 ξ, fun ξ ↦ (p1 ξ : ℂ) + Complex.I * p2 ξ,
    fun ξ ↦ (b1 ξ : ℂ) + Complex.I * b2 ξ, fun X ↦ ⟨fun i ↦ ?_, ?_, ?_⟩⟩
  all_goals
    rw [hsplit]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embed_eq, embL_u, embL_3, embL_4,
      (h1 X).1, (h1 X).2.1, (h1 X).2.2, (h2 X).1, (h2 X).2.1, (h2 X).2.2, PiLp.smul_apply,
      smul_eq_mul]
  · push_cast; ring

end Equivariance

/-- `velField U (Q X)` equals `Q (velField U X)`. -/
theorem velField_eqv (U : ℝ → ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (X : R3) :
    velField U (Q X) = Q (velField U X) := by
  simp [velField, map_smul]

/-- `soundField C (Q X)` equals `soundField C X`. -/
theorem soundField_eqv (C : ℝ → ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (X : R3) :
    soundField C (Q X) = soundField C X := by
  simp [soundField]

/-- If `IsRadialCutoff χ`, then `modSound P χ R0 τ (Q X)` equals `modSound P χ R0 τ X`. -/
theorem modSound_eqv {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (R0 τ : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3)
    (X : R3) : modSound P χ R0 τ (Q X) = modSound P χ R0 τ X := by
  have h : cutoffR χ (Rs R0 P.cx τ) (Q X) = cutoffR χ (Rs R0 P.cx τ) X := by
    unfold cutoffR
    exact hχ.radial _ _ (by rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map])
  simp only [modSound, h, soundField_eqv]

/-- The limiting background satisfies the smoothness assumptions at each time. -/
theorem limBg_smooth (s : ℝ) : BgSmooth (limBg P) s where
  Ub := P.contDiff_vel
  Cs := P.contDiff_sound
  C := P.contDiff_sound
  EC := by
    rw [show (limBg P).EC s = fun _ ↦ 0 from funext (limBg_EC P s)]; exact contDiff_const
  EU := by
    rw [show (limBg P).EU s = fun _ ↦ 0 from funext (limBg_EU P s)]; exact contDiff_const
  Cs_ne X := (P.soundField_pos X).ne'

/-- The limiting background satisfies the rotation-equivariance assumptions at each time. -/
theorem limBg_eqv (s : ℝ) : BgEqv (limBg P) s where
  diff_Ub := P.contDiff_vel.differentiable (by simp)
  diff_Cs := P.contDiff_sound.differentiable (by simp)
  diff_C := P.contDiff_sound.differentiable (by simp)
  Ub_eqv Q X := velField_eqv P.U Q X
  Cs_eqv Q _ X := soundField_eqv P.C Q X
  C_eqv Q X := soundField_eqv P.C Q X
  EU_eqv Q X := by simp [limBg_EU]

/-- The cutoff modification of a smooth profile gives a smooth background. -/
theorem modBg_smooth {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ) :
    BgSmooth (P.modBg χ R0) s where
  Ub := P.contDiff_vel
  Cs := contDiff_modSound P hχ R0 s
  C := P.contDiff_sound
  EC := (contDiff_EC_EU P hχ hR0 s).1
  EU := (contDiff_EC_EU P hχ hR0 s).2
  Cs_ne X := (P.modSound_pos (fun Y ↦ ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0 s X).ne'

/-- The cutoff modification preserves rotation equivariance of the background. -/
theorem modBg_eqv {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ) :
    BgEqv (P.modBg χ R0) s where
  diff_Ub := P.contDiff_vel.differentiable (by simp)
  diff_Cs := (contDiff_modSound P hχ R0 s).differentiable (by simp)
  diff_C := P.contDiff_sound.differentiable (by simp)
  Ub_eqv Q X := velField_eqv P.U Q X
  Cs_eqv Q τ X := modSound_eqv P hχ R0 τ Q X
  C_eqv Q X := soundField_eqv P.C Q X
  EU_eqv Q X := by
    have hCs := contDiff_modSound P hχ R0 s
    have hpos := P.modSound_pos (fun Y ↦ ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0 s
    have hd : Differentiable ℝ (modSound P χ R0 s) := hCs.differentiable (by simp)
    have hC : Differentiable ℝ (soundField P.C) := P.contDiff_sound.differentiable (by simp)
    rw [Background.EU_eq_of_vel _ (hd _) (hpos _).ne' (P.modBg_vel χ R0 _),
      Background.EU_eq_of_vel _ (hd _) (hpos _).ne' (P.modBg_vel χ R0 _)]
    change (modSound P χ R0 s (Q X))⁻¹ • ((3 * modSound P χ R0 s (Q X)) •
      gradient (modSound P χ R0 s) (Q X) - (3 * soundField P.C (Q X)) •
        gradient (soundField P.C) (Q X)) = Q ((modSound P χ R0 s X)⁻¹ •
      ((3 * modSound P χ R0 s X) • gradient (modSound P χ R0 s) X -
        (3 * soundField P.C X) • gradient (soundField P.C) X))
    rw [gradient_eqv Q hd (modSound_eqv P hχ R0 s Q), gradient_eqv Q hC (soundField_eqv P.C Q),
      modSound_eqv P hχ R0 s Q, soundField_eqv P.C Q]
    simp only [map_smul, map_sub]

/-- With `R₀ = 0` the modified profile is the limiting one. -/
theorem modBg_zero {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) : P.modBg χ 0 = limBg P := by
  have h : modSound P χ 0 = fun _ ↦ soundField P.C := by
    funext τ X
    have h0 : Rs 0 P.cx τ = 0 := by simp [Rs]
    have h1 : χ ((0 : ℝ)⁻¹ • X) = 1 := by simpa using hχ.eq_one 0 (by simp)
    simp only [modSound, cutoffR, h0, h1, mul_one, sub_self, mul_zero, add_zero]
  simp only [ImplodingProfile.modBg, limBg, h]

/-- `L_{E,s}` and `L_E` preserve radially symmetric test fields (rotation equivariance; the
profile and the cutoff are radial).

The hypothesis `0 ≤ R₀` was added: for `R₀ < 0`, `R_s^{−r+1}` is a negative-base `rpow`
(`= |R_s|^{−r+1} cos((r−1)π)`), so `C̄_s` may vanish and the coefficient `C̄/C̄_s` of (3.9c) is
then discontinuous; `L_{E,s}W` need not be smooth. Everywhere it is used, `R₀ ≥ 1`. -/
theorem LEs_mem_radialTest {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 ≤ R0) (s : ℝ)
    {W : R3 → St5} (hW : W ∈ radialTest) : LEs P χ R0 s W ∈ radialTest := by
  rcases hR0.eq_or_lt with rfl | hR0
  · rw [LEs, modBg_zero P hχ]
    exact opE_mem_radialTest (limBg_smooth P s) (limBg_eqv P s) hW
  · exact opE_mem_radialTest (modBg_smooth P hχ hR0 s) (modBg_eqv P hχ hR0 s) hW

/-- If `W ∈ radialTest`, then `LE P W` belongs to `radialTest`. -/
theorem LE_mem_radialTest {W : R3 → St5} (hW : W ∈ radialTest) : LE P W ∈ radialTest := by
  exact opE_mem_radialTest (limBg_smooth P 0) (limBg_eqv P 0) hW

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
