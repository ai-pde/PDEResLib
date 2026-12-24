import PDEResLib.HyperbolicEquations.SymmetricSystems.FiniteSpeed
import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Continuity

/-!
# Quasilinear systems: domain of dependence

Two solutions (`IsSolutionOn`) whose pointwise values agree at `t = 0` on the ball
`‖x − x₀‖ ≤ R` agree on the cone `{0 ≤ t ≤ T, ‖x − x₀‖ ≤ R − ct}`, where `c` bounds the
characteristic speeds of the first solution there (`IsSolutionOn.pointwise_eq_on_cone`).

Proof: the pointwise values are `C¹` on `[0, T] × ℝⁿ` (continuity into `Hˢ` and `C¹` into
`H^{s−1}`, `Continuity.lean`, composed with the continuous embeddings into `C¹_b` and `C_b`). The
difference `V = U₁ − U₂` solves the linear symmetric system
`∂_t V + Σ_k A_k(U₁) ∂_k V + Σ_k (Σ_j V_j A^j_k) ∂_k U₂ = 0`, and finite speed of propagation
(`HyperbolicEquations.eq_zero_on_cone`) applies on `ℝᵐ` with the Euclidean inner product.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} {a : AffineCoeff n m} {s : ℝ}

/-! ### Regularity of the pointwise values -/

/-- Real parts of a path of continuous functions vanishing at infinity, continuous on `S`, are
jointly continuous on `S × ℝⁿ`. -/
private theorem continuousOn_re_eval {S : Set ℝ} {Φ : ℝ → ZeroAtInftyContinuousMap (Sp n) ℂ}
    (hΦ : ContinuousOn Φ S) :
    ContinuousOn (fun p : ℝ × Sp n => (Φ p.1 p.2).re) (S ×ˢ univ) := by
  have hb : ContinuousOn (fun t => (Φ t).toBCF) S :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp_continuousOn hΦ
  have hs : MapsTo Prod.fst (S ×ˢ (univ : Set (Sp n))) S := fun _ hp => hp.1
  have h : ContinuousOn (fun p : ℝ × Sp n => ((Φ p.1).toBCF, p.2)) (S ×ˢ univ) :=
    (hb.comp continuousOn_fst hs).prodMk continuousOn_snd
  exact Complex.continuous_re.comp_continuousOn (continuous_eval.comp_continuousOn h)

/-- If `(n : ℝ) / 2 < r` and `g` is continuous on `S`, then `(fun p : ℝ × Sp n => pointwise n m hr
(g p.1) p.2)` is continuous on `S ×ˢ univ`. -/
private theorem continuousOn_pointwise {r : ℝ} (hr : (n : ℝ) / 2 < r) {S : Set ℝ}
    {g : ℝ → 𝐇[n, m] r} (hg : ContinuousOn g S) :
    ContinuousOn (fun p : ℝ × Sp n => pointwise n m hr (g p.1) p.2) (S ×ˢ univ) :=
  continuousOn_pi.2 fun i => continuousOn_re_eval
    (((toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr)).continuous.comp (component i).continuous).comp_continuousOn
      hg)

/-- If `(n : ℝ) / 2 + 1 < s` and `g` is continuous on `S`, then `(fun p : ℝ × Sp n => fderiv ℝ
(pointwise n m (half_lt_of_half_add_one_lt hs) (g p.1)) p.2)` is continuous on `S ×ˢ univ`. -/
private theorem continuousOn_fderiv_pointwise (hs : (n : ℝ) / 2 + 1 < s) {S : Set ℝ}
    {g : ℝ → 𝐇[n, m] s} (hg : ContinuousOn g S) :
    ContinuousOn (fun p : ℝ × Sp n =>
      fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) (g p.1)) p.2) (S ×ˢ univ) := by
  refine continuousOn_clm_apply.2 fun e => continuousOn_pi.2 fun i => ?_
  simp only [fderiv_pointwise_apply hs]
  exact continuousOn_re_eval ((((toZeroAtInfty (E := Sp n) ℂ _).continuous.comp
    (lineDerivCLM ℂ e).continuous).comp (component i).continuous).comp_continuousOn hg)

/-- The time derivative of the pointwise values of a solution. -/
private theorem IsSolutionOn.hasDerivWithinAt_pointwise {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : Sp n) :
    HasDerivWithinAt
      (fun τ => pointwise n m (half_lt_of_half_add_one_lt hs) (w τ : 𝐇[n, m] s) x)
      (-classicalOp a (pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s)) x)
      (Icc 0 T) t := by
  have hr1 : (n : ℝ) / 2 < s - 1 := by linarith
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have hd := (pointwiseCLM hr1 x i).hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt ht)
  have e : ∀ τ, pointwise n m hr1 (inclusion _ (s' := s - 1) (by linarith) (w τ : 𝐇[n, m] s)) x i
      = pointwise n m (half_lt_of_half_add_one_lt hs) (w τ : 𝐇[n, m] s) x i := fun τ => by
    rw [pointwise_incl]
  simp only [Function.comp_def, pointwiseCLM_apply, map_neg, e, pointwise_drift a hs hr1] at hd
  simpa using hd

/-- The pointwise values of `Σₖ Aₖ(w)∂ₖw` are jointly continuous. -/
private theorem IsSolutionOn.continuousOn_classicalOp {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) :
    ContinuousOn (fun p : ℝ × Sp n => classicalOp a
      (pointwise n m (half_lt_of_half_add_one_lt hs) (w p.1 : 𝐇[n, m] s)) p.2)
      (Icc 0 T ×ˢ univ) := by
  have hr1 : (n : ℝ) / 2 < s - 1 := by linarith
  exact (continuousOn_pointwise hr1 ((continuous_drift_self a hs).comp_continuousOn
    h.continuousOn)).congr fun p _ => (congrFun (pointwise_drift a hs hr1 (w p.1)) p.2).symm

/-- If `f` is differentiable at `x`, then the map `fun l => fderiv ℝ (fun y => f y l) x e` equals
`fderiv ℝ f x e`. -/
private theorem fderiv_apply_coord {f : Sp n → Fin m → ℝ} {x : Sp n}
    (hf : DifferentiableAt ℝ f x) (e : Sp n) :
    (fun l => fderiv ℝ (fun y => f y l) x e) = fderiv ℝ f x e := by
  funext l
  have h : HasFDerivAt (fun y => f y l) ((ContinuousLinearMap.proj l).comp (fderiv ℝ f x)) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin m => ℝ) l (f x)).comp x hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-! ### The coefficients as operators on Euclidean `ℝᵐ` -/

/-- `u ↦ Σⱼ uⱼ Aʲₖ` as operators on Euclidean `ℝᵐ`. -/
private def coeffCLM (a : AffineCoeff n m) (k : Fin n) :
    (Fin m → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (toEuclideanCLM (𝕜 := ℝ) (a.A1 k j))

/-- `coeffCLM a k u` equals `toEuclideanCLM (𝕜 := ℝ) (∑ j, u j • a.A1 k j)`. -/
private theorem coeffCLM_apply (k : Fin n) (u : Fin m → ℝ) :
    coeffCLM a k u = toEuclideanCLM (𝕜 := ℝ) (∑ j, u j • a.A1 k j) := by
  simp [coeffCLM, map_sum, map_smul]

/-- `toEuclideanCLM (𝕜 := ℝ) (a.eval k u)` equals `toEuclideanCLM (𝕜 := ℝ) (a.A0 k) + coeffCLM a k
u`. -/
private theorem toEuclideanCLM_eval (k : Fin n) (u : Fin m → ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (a.eval k u) = toEuclideanCLM (𝕜 := ℝ) (a.A0 k) + coeffCLM a k u := by
  rw [coeffCLM_apply, AffineCoeff.eval, map_add]

/-- Evaluation of the quasilinear coefficient at a real field gives a symmetric matrix. -/
private theorem isSymm_eval (k : Fin n) (u : Fin m → ℝ) : (a.eval k u).IsSymm := by
  refine (a.symm0 k).add ?_
  change (∑ j, u j • a.A1 k j)ᵀ = _
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, (a.symm1 k j).eq]

/-- If `M.IsSymm`, then `⟪toEuclideanCLM (𝕜 := ℝ) M ξ, η⟫` equals `⟪ξ, toEuclideanCLM (𝕜 := ℝ) M
η⟫`. -/
private theorem inner_toEuclideanCLM_symm {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (ξ η : EuclideanSpace ℝ (Fin m)) :
    ⟪toEuclideanCLM (𝕜 := ℝ) M ξ, η⟫ = ⟪ξ, toEuclideanCLM (𝕜 := ℝ) M η⟫ := by
  rw [real_inner_comm, inner_toEuclideanCLM, inner_toEuclideanCLM, dotProduct_mulVec,
    ← mulVec_transpose, hM.eq, dotProduct_comm]

/-- `⟪toEuclideanCLM (𝕜 := ℝ) M ξ, ξ⟫` equals `ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)`. -/
private theorem inner_toEuclideanCLM_self (M : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    ⟪toEuclideanCLM (𝕜 := ℝ) M ξ, ξ⟫ = ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) := by
  rw [real_inner_comm, inner_toEuclideanCLM]

/-- The squared norm of `ξ` equals `ξ.ofLp ⬝ᵥ ξ.ofLp`. -/
private theorem norm_sq_eq_dotProduct (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ ξ.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- The algebraic identity behind the equation for the difference of two solutions. -/
private theorem diff_identity (u₁ u₂ : Fin m → ℝ) (d₁ d₂ : Fin n → Fin m → ℝ) :
    -(∑ k, a.eval k u₁ *ᵥ d₁ k) - -(∑ k, a.eval k u₂ *ᵥ d₂ k) +
      ∑ k, a.eval k u₁ *ᵥ (d₁ k - d₂ k) + ∑ k, (∑ j, (u₁ - u₂) j • a.A1 k j) *ᵥ d₂ k = 0 := by
  have h : ∀ k, ∑ j, (u₁ - u₂) j • a.A1 k j = a.eval k u₁ - a.eval k u₂ := fun k => by
    simp [AffineCoeff.eval, sub_smul, Finset.sum_sub_distrib]
  simp only [h, sub_mulVec, mulVec_sub, Finset.sum_sub_distrib]
  abel

/-! ### Domain of dependence -/

/-- **Domain of dependence.** -/
theorem IsSolutionOn.pointwise_eq_on_cone {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w₁ w₂ : ℝ → 𝐇ᵣ[n, m] s} (h₁ : IsSolutionOn a hs T w₁) (h₂ : IsSolutionOn a hs T w₂)
    {x₀ : Sp n} {R c : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hcT : c * T ≤ R)
    (hspeed : ∀ p ∈ cone x₀ R c T, ∀ ν : Sp n, ‖ν‖ ≤ 1 → ∀ ξ : Fin m → ℝ,
      |∑ k, ν k * (ξ ⬝ᵥ (a.eval k (pointwise n m (half_lt_of_half_add_one_lt hs)
        (w₁ p.1 : 𝐇[n, m] s) p.2) *ᵥ ξ))| ≤ c * (ξ ⬝ᵥ ξ))
    (h0 : ∀ x : Sp n, ‖x - x₀‖ ≤ R →
      pointwise n m (half_lt_of_half_add_one_lt hs) (w₁ 0 : 𝐇[n, m] s) x =
        pointwise n m (half_lt_of_half_add_one_lt hs) (w₂ 0 : 𝐇[n, m] s) x) :
    ∀ p ∈ cone x₀ R c T,
      pointwise n m (half_lt_of_half_add_one_lt hs) (w₁ p.1 : 𝐇[n, m] s) p.2 =
        pointwise n m (half_lt_of_half_add_one_lt hs) (w₂ p.1 : 𝐇[n, m] s) p.2 := by
  have hs0 := half_lt_of_half_add_one_lt hs
  set U₁ : ℝ → Sp n → Fin m → ℝ := fun t => pointwise n m hs0 (w₁ t : 𝐇[n, m] s)
  set U₂ : ℝ → Sp n → Fin m → ℝ := fun t => pointwise n m hs0 (w₂ t : 𝐇[n, m] s)
  have hd₁ : ∀ t, Differentiable ℝ (U₁ t) := fun t =>
    (contDiff_pointwise hs _).differentiable one_ne_zero
  have hd₂ : ∀ t, Differentiable ℝ (U₂ t) := fun t =>
    (contDiff_pointwise hs _).differentiable one_ne_zero
  have hg₁ : ContinuousOn (fun t => (w₁ t : 𝐇[n, m] s)) (Icc 0 T) :=
    continuous_subtype_val.comp_continuousOn h₁.continuousOn
  have hg₂ : ContinuousOn (fun t => (w₂ t : 𝐇[n, m] s)) (Icc 0 T) :=
    continuous_subtype_val.comp_continuousOn h₂.continuousOn
  have hcU₁ : ContinuousOn (fun p : ℝ × Sp n => U₁ p.1 p.2) (Icc 0 T ×ˢ univ) :=
    continuousOn_pointwise hs0 (g := fun t => (w₁ t : 𝐇[n, m] s)) hg₁
  have hcU₂ : ContinuousOn (fun p : ℝ × Sp n => U₂ p.1 p.2) (Icc 0 T ×ˢ univ) :=
    continuousOn_pointwise hs0 (g := fun t => (w₂ t : 𝐇[n, m] s)) hg₂
  have hcD₁ : ContinuousOn (fun p : ℝ × Sp n => fderiv ℝ (U₁ p.1) p.2) (Icc 0 T ×ˢ univ) :=
    continuousOn_fderiv_pointwise hs (g := fun t => (w₁ t : 𝐇[n, m] s)) hg₁
  have hcD₂ : ContinuousOn (fun p : ℝ × Sp n => fderiv ℝ (U₂ p.1) p.2) (Icc 0 T ×ˢ univ) :=
    continuousOn_fderiv_pointwise hs (g := fun t => (w₂ t : 𝐇[n, m] s)) hg₂
  -- the linear system for `V = U₁ − U₂` on Euclidean `ℝᵐ`
  let eL : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))
  let eR : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    ((EuclideanSpace.equiv (Fin m) ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ))
  let A : Fin n → ℝ → Sp n → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    fun k t x => toEuclideanCLM (𝕜 := ℝ) (a.A0 k) + coeffCLM a k (U₁ t x)
  let B : ℝ → Sp n → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    fun t x => ∑ k, ((coeffCLM a k).flip (eL (fderiv ℝ (U₂ t) x (ek k)))).comp eR
  let V : ℝ → Sp n → EuclideanSpace ℝ (Fin m) := fun t x => eL (U₁ t x - U₂ t x)
  let Vt : ℝ → Sp n → EuclideanSpace ℝ (Fin m) :=
    fun t x => eL (-classicalOp a (U₁ t) x - -classicalOp a (U₂ t) x)
  have hDV : ∀ t x, fderiv ℝ (V t) x = eL.comp (fderiv ℝ (U₁ t) x - fderiv ℝ (U₂ t) x) :=
    fun t x => (eL.hasFDerivAt.comp x ((hd₁ t x).hasFDerivAt.sub (hd₂ t x).hasFDerivAt)).fderiv
  have hDA : ∀ k t x, HasFDerivAt (A k t) ((coeffCLM a k).comp (fderiv ℝ (U₁ t) x)) x :=
    fun k t x => ((coeffCLM a k).hasFDerivAt.comp x (hd₁ t x).hasFDerivAt).const_add _
  have hAe : ∀ k t x, A k t x = toEuclideanCLM (𝕜 := ℝ) (a.eval k (U₁ t x)) := fun k t x =>
    (toEuclideanCLM_eval k (U₁ t x)).symm
  have hcB : ContinuousOn (fun p : ℝ × Sp n => B p.1 p.2) (Icc 0 T ×ˢ univ) := by
    refine continuousOn_clm_apply.2 fun ξ => ?_
    simp only [B, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    exact continuousOn_finsetSum _ fun k _ => (coeffCLM a k (eR ξ)).continuous.comp_continuousOn
      (eL.continuous.comp_continuousOn (hcD₂.clm_apply continuousOn_const))
  have hsym : ∀ k t x, ∀ ξ η : EuclideanSpace ℝ (Fin m), ⟪A k t x ξ, η⟫ = ⟪ξ, A k t x η⟫ :=
    fun k t x ξ η => by rw [hAe]; exact inner_toEuclideanCLM_symm (isSymm_eval k _) ξ η
  have hsp : ∀ p ∈ cone x₀ R c T, ∀ ν : Sp n, ‖ν‖ ≤ 1 → ∀ ξ : EuclideanSpace ℝ (Fin m),
      |∑ k, ν k * ⟪A k p.1 p.2 ξ, ξ⟫| ≤ c * ‖ξ‖ ^ 2 := by
    intro p hp ν hν ξ
    simp only [hAe, inner_toEuclideanCLM_self, norm_sq_eq_dotProduct]
    exact hspeed p hp ν hν ξ.ofLp
  have hcl : ∀ (U : ℝ → Sp n → Fin m → ℝ) t x, Differentiable ℝ (U t) →
      classicalOp a (U t) x = ∑ k, a.eval k (U t x) *ᵥ fderiv ℝ (U t) x (ek k) :=
    fun U t x hU => by simp only [classicalOp, fderiv_apply_coord (hU x)]
  have heq : ∀ p ∈ cone x₀ R c T, Vt p.1 p.2 +
      ∑ k, A k p.1 p.2 (fderiv ℝ (V p.1) p.2 (EuclideanSpace.single k 1)) +
        B p.1 p.2 (V p.1 p.2) = 0 := by
    rintro ⟨t, x⟩ -
    have e1 : ∀ k, A k t x (fderiv ℝ (V t) x (ek k)) = eL (a.eval k (U₁ t x) *ᵥ
        (fderiv ℝ (U₁ t) x (ek k) - fderiv ℝ (U₂ t) x (ek k))) := fun k => by
      rw [hAe, hDV]
      rfl
    have e2 : B t x (V t x) = eL (∑ k, (∑ j, (U₁ t x - U₂ t x) j • a.A1 k j) *ᵥ
        fderiv ℝ (U₂ t) x (ek k)) := by
      simp only [B, _root_.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, coeffCLM_apply]
      rfl
    simp only [e1, e2, Vt, hcl U₁ t x (hd₁ t), hcl U₂ t x (hd₂ t)]
    rw [← map_sum, ← map_add, ← map_add, diff_identity, map_zero]
  have h0' : ∀ x : Sp n, ‖x - x₀‖ ≤ R → V 0 x = 0 := fun x hx => by
    show eL (U₁ 0 x - U₂ 0 x) = 0
    rw [show U₁ 0 x = U₂ 0 x from h0 x hx, sub_self, map_zero]
  intro p hp
  have hV := eq_zero_on_cone (A := A) (B := B) (U := V) (Ut := Vt) (x₀ := x₀) hc hT hcT
    (fun t _ => eL.differentiable.comp ((hd₁ t).sub (hd₂ t)))
    (fun t ht x => eL.hasFDerivAt.comp_hasDerivWithinAt t
      ((h₁.hasDerivWithinAt_pointwise ht x).sub (h₂.hasDerivWithinAt_pointwise ht x)))
    (eL.continuous.comp_continuousOn (hcU₁.sub hcU₂))
    (eL.continuous.comp_continuousOn (h₁.continuousOn_classicalOp.neg.sub
      h₂.continuousOn_classicalOp.neg))
    ((continuousOn_const.clm_comp (hcD₁.sub hcD₂)).congr fun p _ => hDV p.1 p.2)
    (fun k t _ x => (hDA k t x).differentiableAt)
    (fun k => continuousOn_const.add ((coeffCLM a k).continuous.comp_continuousOn hcU₁))
    (fun k => (continuousOn_const.clm_comp hcD₁).congr fun p _ => (hDA k p.1 p.2).fderiv)
    hcB hsym hsp heq h0' p hp
  have : U₁ p.1 p.2 - U₂ p.1 p.2 = 0 :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.injective (hV.trans (map_zero _).symm)
  exact sub_eq_zero.1 this

end HyperbolicEquations.Quasilinear

end
