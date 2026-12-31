import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Energy.Space
import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Energy

/-!
# Leibniz rules for `Δᵏ` (BCGJVY Lemma B.1, Cartesian form)

Generic calculus for the iterated Laplacian `Δᵏ = lapIter k` of `ℂ⁵`-valued fields on `ℝ³`, used for
(4.7)–(4.8) (`Coercivity/Main.lean`) and Proposition 4.10 (`TimeDependent.lean`).

* **Linearity and commutation**: `lapIter_sum`, `pd_lapIter`, `lapIter_clm` (constant matrices
  commute with `Δᵏ`), `lapIter_coord_smul`: `Δᵏ⁺¹(X_m F) = X_m Δᵏ⁺¹F + 2(k+1) ∂_m ΔᵏF`.
* **Norms**: `norm_iteratedFDeriv_lapIter_le`: `‖Dⁿ ΔᵏF‖ ≤ 3ᵏ ‖Dⁿ⁺²ᵏF‖`.
* **Leibniz for `Δᵏ(a V)`** (`a` a smooth matrix field): at a point `X₀`,
  - `norm_lapIter_apply_le`: `|Δᵏ(aV)| ≤ 3ᵏ Σᵢ C(2k,i) |∇ⁱa| |∇²ᵏ⁻ⁱV|`;
  - `norm_lapIter_apply_sub_le`: the same for `Δᵏ(aV) − aΔᵏV` with `i ≥ 1`;
  - `norm_lapIter_apply_sub_first_le`: `Δᵏ⁺¹(aV) − aΔᵏ⁺¹V − 2(k+1)Σ_m ∂_m a ∂_mΔᵏV` with `i ≥ 2`.
  Proof (no combinatorics): split `a = a(X₀) + Da(X₀)(X − X₀) + ã` with `ã` vanishing to second
  order at `X₀`; the affine part is handled exactly by `lapIter_coord_smul`, and `ã V` by the
  bilinear Leibniz bound (`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`).
* **Radial structure** (`RadStr`): the Cartesian identities satisfied by a radial field
  `W = (u(ξ)X/ξ, p(ξ), b(ξ))` (angular derivatives of `P, B` vanish, the velocity is curl free and
  parallel to `X`); they hold for radial test fields (`radStr_of_isRadialField`) and are preserved
  by `Δ` (`RadStr.lap`). These give the radial cancellations of Lemma B.1.
-/

open Real Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations (pd pd_pd_comm)

/-! ### Partial derivatives and `Δᵏ` -/

section Calculus

variable {F V : R3 → St5}

/-- `pd i F X` equals `fderiv ℝ F X (e3 i)`. -/
theorem pd_eq_fderiv (i : Fin 3) (F : R3 → St5) (X : R3) : pd i F X = fderiv ℝ F X (e3 i) := rfl

/-- If `∀ j, ContDiff ℝ ∞ (G j)`, then `(∑ j ∈ s, G j)` is smooth. -/
theorem contDiff_finset_sum {ι : Type*} (s : Finset ι) {G : ι → R3 → St5}
    (hG : ∀ j, ContDiff ℝ ∞ (G j)) : ContDiff ℝ ∞ (∑ j ∈ s, G j) := by
  rw [show (∑ j ∈ s, G j) = fun X ↦ ∑ j ∈ s, G j X from by ext; simp]
  exact ContDiff.sum fun j _ ↦ hG j

/-- If `∀ j, ContDiff ℝ ∞ (G j)`, then the partial derivative of `(∑ j ∈ s, G j)` in direction `i`
expands as the sum `∑ j ∈ s, pd i (G j)`. -/
theorem pd_sum {ι : Type*} (s : Finset ι) {G : ι → R3 → St5} (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (i : Fin 3) : pd i (∑ j ∈ s, G j) = ∑ j ∈ s, pd i (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext X; simp [pd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pd_add ((hG a).differentiable (by simp))
      ((contDiff_finset_sum s hG).differentiable (by simp)) i,
      ih]

/-- A constant matrix commutes with `∂ᵢ`. -/
theorem pd_clm (c : St5 →L[ℂ] St5) (hV : Differentiable ℝ V) (i : Fin 3) :
    pd i (fun X ↦ c (V X)) = fun X ↦ c (pd i V X) := by
  funext X
  have h := (c.restrictScalars ℝ).hasFDerivAt.comp X (hV X).hasFDerivAt
  rw [pd_eq_fderiv, show (fun X ↦ c (V X)) = (c.restrictScalars ℝ) ∘ V from rfl, h.fderiv]
  rfl

/-- `∂_l(X_m F) = δ_{lm} F + X_m ∂_l F`. -/
theorem pd_coord_smul (hF : Differentiable ℝ F) (m l : Fin 3) (X : R3) :
    pd l (fun Y ↦ Y m • F Y) X = (if l = m then F X else 0) + X m • pd l F X := by
  have hc : HasFDerivAt (fun Y : R3 ↦ Y m) (EuclideanSpace.proj m : R3 →L[ℝ] ℝ) X :=
    (EuclideanSpace.proj m : R3 →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (fun Y ↦ Y m • F Y) _ X := hc.smul (hF X).hasFDerivAt
  rw [pd_eq_fderiv, h.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, e3]
  rw [add_comm]
  congr 1
  by_cases hlm : l = m
  · subst hlm; simp
  · simp [hlm, Ne.symm hlm]

/-- If `F` is smooth, then `(fun Y : R3 ↦ Y m • F Y)` is smooth. -/
theorem contDiff_coord_smul (hF : ContDiff ℝ ∞ F) (m : Fin 3) :
    ContDiff ℝ ∞ (fun Y : R3 ↦ Y m • F Y) :=
  ((EuclideanSpace.proj m : R3 →L[ℝ] ℝ).contDiff).smul hF

/-- `∂ᵢ Δ = Δ ∂ᵢ`. -/
theorem pd_lap (hF : ContDiff ℝ ∞ F) (i : Fin 3) : pd i (lap F) = lap (pd i F) := by
  unfold lap
  rw [pd_sum _ (fun j ↦ LinearStability.contDiff_pd (LinearStability.contDiff_pd hF j) j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pd_pd_comm (contDiff_infty.1 (LinearStability.contDiff_pd hF j) 2),
    pd_pd_comm (contDiff_infty.1 hF 2) i j]

/-- The iterated Laplacian of `F` at order `k + 1` equals the iterated Laplacian of `lap F` at
order `k`. -/
theorem lapIter_succ (k : ℕ) (F : R3 → St5) : lapIter (k + 1) F = lapIter k (lap F) := by
  unfold lapIter; rw [Function.iterate_succ_apply]

/-- `∂ᵢ Δᵏ = Δᵏ ∂ᵢ`. -/
theorem pd_lapIter (k : ℕ) (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    pd i (lapIter k F) = lapIter k (pd i F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [lapIter_succ, lapIter_succ, ih (contDiff_lap hF), pd_lap hF]

/-- If `F` is smooth, then `lapIter` commutes with negation. -/
theorem lapIter_neg (k : ℕ) (hF : ContDiff ℝ ∞ F) : lapIter k (-F) = -lapIter k F := by
  rw [show -F = (-1 : ℂ) • F by simp, lapIter_smul k hF]; simp

/-- If `∀ j, ContDiff ℝ ∞ (G j)`, then the iterated Laplacian of `(∑ j ∈ s, G j)` at order `k`
expands as the sum `∑ j ∈ s, lapIter k (G j)`. -/
theorem lapIter_sum (k : ℕ) {ι : Type*} (s : Finset ι) {G : ι → R3 → St5}
    (hG : ∀ j, ContDiff ℝ ∞ (G j)) : lapIter k (∑ j ∈ s, G j) = ∑ j ∈ s, lapIter k (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using lapIter_smul k (W := (0 : R3 → St5)) contDiff_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lapIter_add k (hG a)
      (contDiff_finset_sum s hG), ih]

/-- A constant matrix commutes with `Δᵏ`. -/
theorem lapIter_clm (k : ℕ) (c : St5 →L[ℂ] St5) (hV : ContDiff ℝ ∞ V) :
    lapIter k (fun X ↦ c (V X)) = fun X ↦ c (lapIter k V X) := by
  induction k generalizing V with
  | zero => rfl
  | succ k ih =>
    have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
      h.differentiable (by simp)
    have hl : lap (fun X ↦ c (V X)) = fun X ↦ c (lap V X) := by
      rw [lap_eq, lap_eq]
      funext X
      simp only [pd_clm c (hd hV), pd_clm c (hd (LinearStability.contDiff_pd hV _)), map_sum]
    rw [lapIter_succ, hl, ih (contDiff_lap hV), lapIter_succ]

/-- `Δ(X_m F) = X_m ΔF + 2 ∂_m F`. -/
theorem lap_coord_smul (hF : ContDiff ℝ ∞ F) (m : Fin 3) :
    lap (fun Y ↦ Y m • F Y) = fun Y ↦ Y m • lap F Y + (2 : ℂ) • pd m F Y := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  have h1 : ∀ l, pd l (fun Y ↦ Y m • F Y) =
      (fun Y ↦ if l = m then F Y else 0) + fun Y ↦ Y m • pd l F Y := fun l ↦ by
    funext Y; rw [pd_coord_smul (hd hF)]; rfl
  have hif : ∀ l, ContDiff ℝ ∞ (fun Y ↦ if l = m then F Y else 0) := fun l ↦ by
    by_cases h : l = m <;> simp [h, hF, contDiff_const]
  have h2 : ∀ l Y, pd l (pd l (fun Y ↦ Y m • F Y)) Y =
      (if l = m then pd l F Y else 0) + ((if l = m then pd l F Y else 0) +
        Y m • pd l (pd l F) Y) := fun l Y ↦ by
    rw [h1, pd_add ((hif l).differentiable (by simp))
      ((contDiff_coord_smul (LinearStability.contDiff_pd hF l) m).differentiable (by simp))]
    simp only [Pi.add_apply]
    rw [pd_coord_smul (hd (LinearStability.contDiff_pd hF l))]
    congr 1
    by_cases h : l = m
    · subst h; simp
    · simp only [h, ite_false]; simp [pd]
  funext Y
  rw [lap_eq]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.smul_sum, lap_eq F]
  rw [two_smul]
  abel

/-- `Δᵏ⁺¹(X_m F) = X_m Δᵏ⁺¹F + 2(k+1) ∂_m ΔᵏF`. -/
theorem lapIter_coord_smul (k : ℕ) (hF : ContDiff ℝ ∞ F) (m : Fin 3) :
    lapIter (k + 1) (fun Y ↦ Y m • F Y) =
      fun Y ↦ Y m • lapIter (k + 1) F Y + ((2 * (k + 1) : ℕ) : ℂ) • pd m (lapIter k F) Y := by
  induction k generalizing F with
  | zero =>
    rw [lapIter_succ, lap_coord_smul hF m]
    funext Y
    simp [lapIter]
  | succ k ih =>
    have h1 : ContDiff ℝ ∞ (fun Y : R3 ↦ Y m • lap F Y) := contDiff_coord_smul (contDiff_lap hF) m
    have h2 : ContDiff ℝ ∞ ((2 : ℂ) • pd m F) := (LinearStability.contDiff_pd hF m).const_smul (2 :
        ℂ)
    have e : lap (fun Y ↦ Y m • F Y) = (fun Y ↦ Y m • lap F Y) + (2 : ℂ) • pd m F := by
      rw [lap_coord_smul hF m]; rfl
    rw [lapIter_succ, e, lapIter_add _ h1 h2, ih (contDiff_lap hF),
      lapIter_smul _ (LinearStability.contDiff_pd hF m), ← pd_lapIter _ hF, ← lapIter_succ, ←
          lapIter_succ]
    funext Y
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [add_assoc, ← add_smul]
    congr 2
    push_cast; ring

end Calculus

/-! ### Norms of `Δᵏ` -/

section Norms

variable {F V : R3 → St5}

/-- `((n : ℕ∞) : WithTop ℕ∞)` is bounded above by `∞`. -/
theorem infty_ge (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top

/-- `‖Dⁿ ∂ᵢF‖ ≤ ‖Dⁿ⁺¹F‖`. -/
theorem norm_iteratedFDeriv_pd_le (hF : ContDiff ℝ ∞ F) (i : Fin 3) (n : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ n (pd i F) X‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F X‖ := by
  set L : (R3 →L[ℝ] St5) →L[ℝ] St5 := ContinuousLinearMap.apply ℝ St5 (e3 i)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    simp only [L, ContinuousLinearMap.apply_apply, one_mul]
    refine (T.le_opNorm _).trans ?_
    simp [e3]
  have he : pd i F = L ∘ fderiv ℝ F := rfl
  rw [he]
  refine (L.norm_iteratedFDeriv_comp_left (hF.fderiv_right (m := ∞) le_rfl).contDiffAt
    (infty_ge n)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hL

/-- `‖Dⁿ ΔF‖ ≤ 3 ‖Dⁿ⁺²F‖`. -/
theorem norm_iteratedFDeriv_lap_le (hF : ContDiff ℝ ∞ F) (n : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ n (lap F) X‖ ≤ 3 * ‖iteratedFDeriv ℝ (n + 2) F X‖ := by
  rw [lap_eq, iteratedFDeriv_sum fun i _ ↦
    (LinearStability.contDiff_pd (LinearStability.contDiff_pd hF i) i).of_le (infty_ge n)]
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i : Fin 3, ‖iteratedFDeriv ℝ n (pd i (pd i F)) X‖ ≤
      ‖iteratedFDeriv ℝ (n + 2) F X‖ := fun i ↦
    (norm_iteratedFDeriv_pd_le (LinearStability.contDiff_pd hF i) i n X).trans
      (norm_iteratedFDeriv_pd_le hF i (n + 1) X)
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  simp

/-- `‖Dⁿ ΔᵏF‖ ≤ 3ᵏ ‖Dⁿ⁺²ᵏF‖`. -/
theorem norm_iteratedFDeriv_lapIter_le (k : ℕ) (hF : ContDiff ℝ ∞ F) (n : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ n (lapIter k F) X‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ (n + 2 * k) F X‖ := by
  induction k generalizing F with
  | zero => simp [lapIter]
  | succ k ih =>
    rw [lapIter_succ]
    refine (ih (contDiff_lap hF)).trans ?_
    have h := norm_iteratedFDeriv_lap_le hF (n + 2 * k) X
    rw [show n + 2 * (k + 1) = n + 2 * k + 2 by ring, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `|ΔᵏF| ≤ 3ᵏ ‖D²ᵏF‖`. -/
theorem norm_lapIter_le (k : ℕ) (hF : ContDiff ℝ ∞ F) (X : R3) :
    ‖lapIter k F X‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ (2 * k) F X‖ := by
  have h := norm_iteratedFDeriv_lapIter_le k hF 0 X
  rwa [norm_iteratedFDeriv_zero, zero_add] at h

end Norms

/-! ### Leibniz rules for `Δᵏ(a V)` -/

section Leibniz

variable {a : R3 → (St5 →L[ℂ] St5)} {V : R3 → St5}

/-- If `a` is smooth and `V` is smooth, then the map `fun Y ↦ a Y (V Y)` is smooth. -/
theorem contDiff_apply (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun Y ↦ a Y (V Y)) :=
  HyperbolicEquations.contDiff_clm_apply_complex_of ha hV

/-- `|Δᵏ(aV)| ≤ 3ᵏ Σᵢ C(2k, i) |∇ⁱa| |∇²ᵏ⁻ⁱV|`. -/
theorem norm_lapIter_apply_le (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (k : ℕ) (X : R3) :
    ‖lapIter k (fun Y ↦ a Y (V Y)) X‖ ≤ 3 ^ k *
      ∑ i ∈ Finset.range (2 * k + 1), ((2 * k).choose i : ℝ) * ‖iteratedFDeriv ℝ i a X‖ *
        ‖iteratedFDeriv ℝ (2 * k - i) V X‖ := by
  refine (norm_lapIter_le k (contDiff_apply ha hV) X).trans ?_
  -- the pairing `(A, v) ↦ A v` as a real bilinear map, of norm at most `1`
  set B := ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    rw [one_mul]; exact (ContinuousLinearMap.norm_restrictScalars A).le
  have e : (fun Y ↦ a Y (V Y)) = fun Y ↦ B (a Y) (V Y) := by funext Y; simp [B]
  rw [e]
  refine mul_le_mul_of_nonneg_left ((B.norm_iteratedFDeriv_le_of_bilinear ha hV X
    (infty_ge _)).trans (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ ?_) hB))
    (by positivity)
  positivity

/-- If `a` is smooth, then the norm of `iteratedFDeriv ℝ i (fun Y ↦ a Y - a X) X` equals `if 1 ≤
i then ‖iteratedFDeriv ℝ i a X‖ else 0`. -/
theorem norm_iteratedFDeriv_sub_const (ha : ContDiff ℝ ∞ a) (X : R3) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun Y ↦ a Y - a X) X‖ =
      if 1 ≤ i then ‖iteratedFDeriv ℝ i a X‖ else 0 := by
  rcases i with _ | i
  · simp
  · rw [fun_iteratedFDeriv_sub_apply (ha.contDiffAt.of_le (infty_ge _)) contDiff_const.contDiffAt,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    simp

/-- `|Δᵏ(aV) − aΔᵏV| ≤ 3ᵏ Σ_{i ≥ 1} C(2k, i) |∇ⁱa| |∇²ᵏ⁻ⁱV|`. -/
theorem norm_lapIter_apply_sub_le (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (k : ℕ)
    (X : R3) :
    ‖lapIter k (fun Y ↦ a Y (V Y)) X - a X (lapIter k V X)‖ ≤ 3 ^ k *
      ∑ i ∈ Finset.range (2 * k + 1), ((2 * k).choose i : ℝ) *
        (if 1 ≤ i then ‖iteratedFDeriv ℝ i a X‖ else 0) *
          ‖iteratedFDeriv ℝ (2 * k - i) V X‖ := by
  have hb : ContDiff ℝ ∞ (fun Y ↦ a Y - a X) := ha.sub contDiff_const
  have h1 := contDiff_apply hb hV
  have h2 : ContDiff ℝ ∞ (fun Y ↦ a X (V Y)) := contDiff_apply contDiff_const hV
  have e : (fun Y ↦ a Y (V Y)) = (fun Y ↦ (a Y - a X) (V Y)) + fun Y ↦ a X (V Y) := by
    funext Y; simp
  rw [e, lapIter_add k h1 h2, lapIter_clm k _ hV, Pi.add_apply, add_sub_cancel_right]
  refine (norm_lapIter_apply_le hb hV k X).trans (le_of_eq ?_)
  simp only [norm_iteratedFDeriv_sub_const ha X]

/-- The second-order Taylor remainder `ã(Y) = a(Y) − a(X) − Da(X)(Y − X)`. -/
def taylorRem (a : R3 → (St5 →L[ℂ] St5)) (X Y : R3) : St5 →L[ℂ] St5 :=
  a Y - a X - fderiv ℝ a X (Y - X)

/-- If `a` is differentiable, then the Fréchet derivative of `taylorRem a X` at `Y` is
`fderiv ℝ a Y - fderiv ℝ a X`. -/
theorem hasFDerivAt_taylorRem (ha : Differentiable ℝ a) (X Y : R3) :
    HasFDerivAt (taylorRem a X) (fderiv ℝ a Y - fderiv ℝ a X) Y := by
  have hL : HasFDerivAt (fun Y : R3 ↦ fderiv ℝ a X (Y - X)) (fderiv ℝ a X) Y := by
    have := (fderiv ℝ a X).hasFDerivAt.comp Y ((hasFDerivAt_id Y).sub_const X)
    rwa [ContinuousLinearMap.comp_id] at this
  have hd := (ha Y).hasFDerivAt
  exact (hd.sub_const (a X)).sub hL

/-- If `a` is smooth, then `taylorRem a X` is smooth. -/
theorem contDiff_taylorRem (ha : ContDiff ℝ ∞ a) (X : R3) : ContDiff ℝ ∞ (taylorRem a X) :=
  (ha.sub contDiff_const).sub ((fderiv ℝ a X).contDiff.comp (contDiff_id.sub contDiff_const))

/-- If `a` is smooth, then the norm of `iteratedFDeriv ℝ i (taylorRem a X) X` equals `if 2 ≤ i
then ‖iteratedFDeriv ℝ i a X‖ else 0`. -/
theorem norm_iteratedFDeriv_taylorRem (ha : ContDiff ℝ ∞ a) (X : R3) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (taylorRem a X) X‖ =
      if 2 ≤ i then ‖iteratedFDeriv ℝ i a X‖ else 0 := by
  have hD : fderiv ℝ (taylorRem a X) = fun Y ↦ fderiv ℝ a Y - fderiv ℝ a X :=
    funext fun Y ↦ (hasFDerivAt_taylorRem (ha.differentiable (by simp)) X Y).fderiv
  rcases i with _ | _ | i
  · simp [taylorRem]
  · simp only [Nat.reduceAdd, norm_iteratedFDeriv_one, hD, zero_add, Nat.not_ofNat_le_one,
      ↓reduceIte, norm_eq_zero]
    exact sub_self _
  · rw [← norm_iteratedFDeriv_fderiv, hD,
      fun_iteratedFDeriv_sub_apply ((ha.fderiv_right (m := ∞) le_rfl).contDiffAt.of_le
        (infty_ge _)) contDiff_const.contDiffAt,
      iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, sub_zero]
    rw [norm_iteratedFDeriv_fderiv, ite_eq_left (by omega)]

/-- **Leibniz rule with the first-order commutator** (the Cartesian form of Lemma B.1):
`Δᵏ⁺¹(aV) − aΔᵏ⁺¹V − 2(k+1) Σ_m ∂_m a ∂_mΔᵏV` only involves `∇ⁱa` with `i ≥ 2`. -/
theorem norm_lapIter_apply_sub_first_le (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (k : ℕ)
    (X : R3) :
    ‖lapIter (k + 1) (fun Y ↦ a Y (V Y)) X - a X (lapIter (k + 1) V X) -
        ((2 * (k + 1) : ℕ) : ℂ) • ∑ m : Fin 3, fderiv ℝ a X (e3 m) (pd m (lapIter k V) X)‖ ≤
      3 ^ (k + 1) * ∑ i ∈ Finset.range (2 * (k + 1) + 1),
        ((2 * (k + 1)).choose i : ℝ) * (if 2 ≤ i then ‖iteratedFDeriv ℝ i a X‖ else 0) *
          ‖iteratedFDeriv ℝ (2 * (k + 1) - i) V X‖ := by
  set L := fderiv ℝ a X
  set c' : St5 →L[ℂ] St5 := a X - ∑ m : Fin 3, X m • L (e3 m)
  have hb := contDiff_taylorRem ha X
  have h1 := contDiff_apply hb hV
  have h2 : ContDiff ℝ ∞ (fun Y ↦ c' (V Y)) := contDiff_apply contDiff_const hV
  have hG : ∀ m : Fin 3, ContDiff ℝ ∞ (fun Y : R3 ↦ Y m • L (e3 m) (V Y)) := fun m ↦
    contDiff_coord_smul (contDiff_apply contDiff_const hV) m
  have h3 := contDiff_finset_sum Finset.univ hG
  have e : (fun Y ↦ a Y (V Y)) = (fun Y ↦ taylorRem a X Y (V Y)) + (fun Y ↦ c' (V Y)) +
      ∑ m : Fin 3, fun Y : R3 ↦ Y m • L (e3 m) (V Y) := by
    funext Y
    simp only [Pi.add_apply, Finset.sum_apply, taylorRem, c', L]
    rw [fderiv_apply_sum a X (Y - X)]
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, PiLp.sub_apply, sub_smul,
      Finset.sum_sub_distrib]
    abel
  have hc : ∀ m : Fin 3, lapIter (k + 1) (fun Y : R3 ↦ Y m • L (e3 m) (V Y)) X =
      X m • L (e3 m) (lapIter (k + 1) V X) +
        ((2 * (k + 1) : ℕ) : ℂ) • L (e3 m) (pd m (lapIter k V) X) := fun m ↦ by
    rw [lapIter_coord_smul k (contDiff_apply contDiff_const hV) m]
    simp only [lapIter_clm _ _ hV]
    rw [pd_clm _ ((contDiff_lapIter k hV).differentiable (by simp))]
  have h12 : ContDiff ℝ ∞ ((fun Y ↦ taylorRem a X Y (V Y)) + fun Y ↦ c' (V Y)) := h1.add h2
  rw [e, lapIter_add _ h12 h3, lapIter_add _ h1 h2, lapIter_sum _ _ hG, lapIter_clm _ _ hV]
  simp only [Pi.add_apply, Finset.sum_apply, hc, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hc' : c' (lapIter (k + 1) V X) + ∑ m : Fin 3, X m • L (e3 m) (lapIter (k + 1) V X) =
      a X (lapIter (k + 1) V X) := by
    simp only [c', FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]
    abel
  rw [add_assoc (lapIter (k + 1) _ X), ← add_assoc (c' _), hc']
  rw [show ∀ x y z : St5, x + (y + z) - y - z = x by intros; abel]
  refine (norm_lapIter_apply_le hb hV (k + 1) X).trans (le_of_eq ?_)
  simp only [norm_iteratedFDeriv_taylorRem ha X]

end Leibniz

/-! ### Radial structure -/

section Radial

variable {f : R3 → St5}

/-- The Cartesian identities of a radial field `W = (u(ξ)X/ξ, p(ξ), b(ξ))`: the angular derivatives
`X_m∂ᵢ − Xᵢ∂_m` of the scalar components vanish, and the velocity is curl free and parallel to
`X`. -/
structure RadStr (f : R3 → St5) : Prop where
  /-- For every `c : Fin 5`, if `3` is bounded above by `(c : ℕ)`, then for every `X : R3`, for
  every `m i : Fin 3`, `(X m : ℂ) * pd i f X c` equals `(X i : ℂ) * pd m f X c`. -/
  scal : ∀ c : Fin 5, 3 ≤ (c : ℕ) → ∀ X : R3, ∀ m i : Fin 3,
    (X m : ℂ) * pd i f X c = (X i : ℂ) * pd m f X c
  /-- For every `X : R3`, for every `i j : Fin 3`, `pd j f X (uIdx i)` equals `pd i f X (uIdx j)`.
  -/
  curl : ∀ X : R3, ∀ i j : Fin 3, pd j f X (uIdx i) = pd i f X (uIdx j)
  /-- For every `X : R3`, for every `m i : Fin 3`, `(X m : ℂ) * f X (uIdx i)` equals `(X i : ℂ) *
  f X (uIdx m)`. -/
  par : ∀ X : R3, ∀ m i : Fin 3, (X m : ℂ) * f X (uIdx i) = (X i : ℂ) * f X (uIdx m)

/-- If `G` is differentiable at `X`, then `pd l G X c` equals `fderiv ℝ (fun Y ↦ G Y c) X (e3
l)`. -/
theorem pd_apply_eq_fderiv {G : R3 → St5} {X : R3} (hG : DifferentiableAt ℝ G X) (l : Fin 3)
    (c : Fin 5) : pd l G X c = fderiv ℝ (fun Y ↦ G Y c) X (e3 l) := by
  have h := ((EuclideanSpace.proj c : St5 →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp X
    hG.hasFDerivAt
  rw [show (fun Y ↦ G Y c) = ((EuclideanSpace.proj c : St5 →L[ℂ] ℂ).restrictScalars ℝ) ∘ G
    from rfl, h.fderiv]
  rfl

/-- Identities between components propagate to derivatives. -/
theorem pd_apply_eq_of_apply_eq {G1 G2 : R3 → St5} (h1 : Differentiable ℝ G1)
    (h2 : Differentiable ℝ G2) {c1 c2 : Fin 5} (h : ∀ Y, G1 Y c1 = G2 Y c2) (l : Fin 3)
    (X : R3) : pd l G1 X c1 = pd l G2 X c2 := by
  rw [pd_apply_eq_fderiv (h1 X), pd_apply_eq_fderiv (h2 X), show (fun Y ↦ G1 Y c1) =
    fun Y ↦ G2 Y c2 from funext h]

/-- Assume `G1` is smooth, `G2` is smooth, and `∀ Y, G1 Y c1 = G2 Y c2`. Then `lap G1 X c1` equals
`lap G2 X c2`. -/
theorem lap_apply_eq_of_apply_eq {G1 G2 : R3 → St5} (h1 : ContDiff ℝ ∞ G1)
    (h2 : ContDiff ℝ ∞ G2) {c1 c2 : Fin 5} (h : ∀ Y, G1 Y c1 = G2 Y c2) (X : R3) :
    lap G1 X c1 = lap G2 X c2 := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  rw [lap_eq, lap_eq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact pd_apply_eq_of_apply_eq (hd (LinearStability.contDiff_pd h1 l)) (hd
      (LinearStability.contDiff_pd h2 l))
    (pd_apply_eq_of_apply_eq (hd h1) (hd h2) h l) l X

/-- If `f` is smooth, then `pd n (pd l (fun Y ↦ Y m • f Y)) X` equals `(if l = m then pd n f X
else 0) + ((if n = m then pd l f X else 0) + X m • pd n (pd l f) X)`. -/
theorem pd_pd_coord_smul (hF : ContDiff ℝ ∞ f) (m l n : Fin 3) (X : R3) :
    pd n (pd l (fun Y ↦ Y m • f Y)) X =
      (if l = m then pd n f X else 0) + ((if n = m then pd l f X else 0) +
        X m • pd n (pd l f) X) := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  have h1 : pd l (fun Y ↦ Y m • f Y) =
      (fun Y ↦ if l = m then f Y else 0) + fun Y ↦ Y m • pd l f Y := by
    funext Y; rw [pd_coord_smul (hd hF)]; rfl
  have hif : ContDiff ℝ ∞ (fun Y ↦ if l = m then f Y else 0) := by
    by_cases h : l = m <;> simp [h, hF, contDiff_const]
  rw [h1, pd_add (hif.differentiable (by simp))
    ((contDiff_coord_smul (LinearStability.contDiff_pd hF l) m).differentiable (by simp))]
  simp only [Pi.add_apply]
  rw [pd_coord_smul (hd (LinearStability.contDiff_pd hF l))]
  congr 1
  by_cases h : l = m
  · subst h; simp
  · simp only [h, ite_false]; simp [pd]

/-- `(X m • v) c` equals `(X m : ℂ) * v c`. -/
theorem coord_smul_apply (X : R3) (m : Fin 3) (v : St5) (c : Fin 5) :
    (X m • v) c = (X m : ℂ) * v c := by
  simp [Complex.real_smul]

/-- `Δ` preserves the radial structure. -/
theorem RadStr.applyLap (hf : ContDiff ℝ ∞ f) (h : RadStr f) : RadStr (lap f) := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  refine ⟨fun c hc X m i ↦ ?_, fun X i j ↦ ?_, fun X m i ↦ ?_⟩
  · have e := lap_apply_eq_of_apply_eq (contDiff_coord_smul (LinearStability.contDiff_pd hf i) m)
      (contDiff_coord_smul (LinearStability.contDiff_pd hf m) i) (c1 := c) (c2 := c)
      (fun Y ↦ by rw [coord_smul_apply, coord_smul_apply]; exact h.scal c hc Y m i) X
    rw [lap_coord_smul (LinearStability.contDiff_pd hf i), lap_coord_smul
        (LinearStability.contDiff_pd hf m)] at e
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul] at e
    rw [pd_lap hf, pd_lap hf, pd_pd_comm (contDiff_infty.1 hf 2) m i] at *
    linear_combination e
  · have e := lap_apply_eq_of_apply_eq (LinearStability.contDiff_pd hf j)
      (LinearStability.contDiff_pd hf i)
      (c1 := uIdx i) (c2 := uIdx j) (fun Y ↦ h.curl Y i j) X
    rw [pd_lap hf, pd_lap hf]
    exact e
  · have e := lap_apply_eq_of_apply_eq (contDiff_coord_smul hf m) (contDiff_coord_smul hf i)
      (c1 := uIdx i) (c2 := uIdx m)
      (fun Y ↦ by rw [coord_smul_apply, coord_smul_apply]; exact h.par Y m i) X
    rw [lap_coord_smul hf, lap_coord_smul hf] at e
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul] at e
    rw [h.curl X i m] at e
    linear_combination e

/-- Iterating the Laplacian preserves the radial structure of the field. -/
theorem RadStr.applyLapIter (k : ℕ) (hf : ContDiff ℝ ∞ f) (h : RadStr f) :
    RadStr (lapIter k f) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [lapIter_succ']; exact ih.applyLap (contDiff_lapIter k hf)

/-! #### Radial test fields have the radial structure -/

/-- If `⟪X, v⟫_ℝ = 0`, then the norm of `X + (-t) • v` equals the norm of `X + t • v`. -/
theorem norm_add_neg_smul_eq {X v : R3} (hv : ⟪X, v⟫_ℝ = 0) (t : ℝ) :
    ‖X + (-t) • v‖ = ‖X + t • v‖ := by
  have h : ∀ s : ℝ, ‖X + s • v‖ ^ 2 = ‖X‖ ^ 2 + s ^ 2 * ‖v‖ ^ 2 := fun s ↦ by
    rw [norm_add_sq_real, inner_smul_right, hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h, h]; ring)

/-- A radial function has vanishing derivative in directions orthogonal to `X` (the function
`t ↦ g(X + tv)` is even). -/
theorem fderiv_radial_orth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : R3 → F}
    {G : ℝ → F} (hg : ∀ Y, g Y = G ‖Y‖) {X v : R3} (hd : DifferentiableAt ℝ g X)
    (hv : ⟪X, v⟫_ℝ = 0) : fderiv ℝ g X v = 0 := by
  set φ : ℝ → F := fun t ↦ g (X + t • v)
  have hl : HasDerivAt (fun t : ℝ ↦ X + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add X
  have h1 : HasDerivAt φ (fderiv ℝ g X v) 0 := by
    have hd' : HasFDerivAt g (fderiv ℝ g X) (X + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hl
  have hev : (fun t ↦ φ (-t)) = φ := funext fun t ↦ by
    simp only [φ, hg, norm_add_neg_smul_eq hv t]
  have h2 : HasDerivAt (fun t ↦ φ (-t)) ((-1 : ℝ) • fderiv ℝ g X v) 0 := by
    have hn : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := hasDerivAt_neg 0
    have h1' : HasDerivAt φ (fderiv ℝ g X v) (-0) := by simpa using h1
    exact h1'.scomp 0 hn
  rw [hev] at h2
  have h3 := h1.unique h2
  rw [neg_one_smul] at h3
  have h4 : (2 : ℝ) • fderiv ℝ g X v = 0 := by
    rw [two_smul]; nth_rewrite 1 [h3]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- Angular derivatives of a radial function vanish: `X_m ∂ᵢg = Xᵢ ∂_m g`. -/
theorem fderiv_radial_angular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : R3 → F} {G : ℝ → F} (hg : ∀ Y, g Y = G ‖Y‖) {X : R3} (hd : DifferentiableAt ℝ g X)
    (m i : Fin 3) : X m • fderiv ℝ g X (e3 i) = X i • fderiv ℝ g X (e3 m) := by
  have hv : ⟪X, X m • e3 i - X i • e3 m⟫_ℝ = 0 := by
    simp only [inner_sub_right, inner_smul_right, e3, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    ring
  have h := fderiv_radial_orth hg hd hv
  rwa [map_sub, map_smul, map_smul, sub_eq_zero] at h

/-- The squared norm of `Y` expands as the sum `∑ m : Fin 3, Y m ^ 2`. -/
theorem norm_sq_eq_sum (Y : R3) : ‖Y‖ ^ 2 = ∑ m : Fin 3, Y m ^ 2 :=
  EuclideanSpace.real_norm_sq_eq Y

/-- **Radial test fields** have the radial structure. -/
theorem radStr_of_isRadialField {W : R3 → St5} (hW : ContDiff ℝ ∞ W) (hr : IsRadialField W) :
    RadStr W := by
  have hd : Differentiable ℝ W := hW.differentiable (by simp)
  obtain ⟨u, p, b, hr⟩ := hr
  have par : ∀ X : R3, ∀ m i : Fin 3, (X m : ℂ) * W X (uIdx i) = (X i : ℂ) * W X (uIdx m) := by
    intro X m i
    rw [(hr X).1 i, (hr X).1 m]; push_cast; ring
  refine ⟨fun c hc X m i ↦ ?_, fun X i j ↦ ?_, par⟩
  · obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, ∀ Y : R3, W Y c = G ‖Y‖ := by
      have : c = 3 ∨ c = 4 := by
        rcases c with ⟨c, hc'⟩; simp only [Fin.ext_iff]; simp at hc; omega
      rcases this with rfl | rfl
      · exact ⟨p, fun Y ↦ (hr Y).2.1⟩
      · exact ⟨b, fun Y ↦ (hr Y).2.2⟩
    have h := fderiv_radial_angular hG (X := X)
      ((((EuclideanSpace.proj c : St5 →L[ℂ] ℂ).restrictScalars ℝ).differentiable.comp hd) X) m i
    rw [pd_apply_eq_fderiv (hd X), pd_apply_eq_fderiv (hd X)]
    simpa only [Complex.real_smul] using h
  · -- the radial scalar `σ = X·U = u(ξ)ξ`
    set σ : R3 → ℂ := fun Y ↦ ∑ m : Fin 3, (Y m • W Y) (uIdx m)
    have hσ : ∀ Y, σ Y = (fun ξ : ℝ ↦ u ξ * (ξ : ℂ)) ‖Y‖ := by
      intro Y
      simp only [σ, coord_smul_apply, (hr Y).1, Fin.sum_univ_three]
      have hn := norm_sq_eq_sum Y
      rw [Fin.sum_univ_three] at hn
      by_cases hY : ‖Y‖ = 0
      · rw [hY]
        have h0 : Y = 0 := norm_eq_zero.1 hY
        simp [h0]
      · have : ((Y 0 : ℂ) * (Y 0 / ‖Y‖ : ℝ) + (Y 1 : ℂ) * (Y 1 / ‖Y‖ : ℝ) +
            (Y 2 : ℂ) * (Y 2 / ‖Y‖ : ℝ)) = (‖Y‖ : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_add, ← Complex.ofReal_add]
          congr 1
          field_simp
          linarith
        linear_combination u ‖Y‖ * this
    have hφ : ∀ m : Fin 3, Differentiable ℝ (fun Y ↦ (Y m • W Y) (uIdx m)) := fun m ↦
      ((EuclideanSpace.proj (uIdx m) : St5 →L[ℂ] ℂ).restrictScalars ℝ).differentiable.comp
        ((contDiff_coord_smul hW m).differentiable (by simp))
    have key : ∀ X : R3, X ≠ 0 → ∀ i j : Fin 3, pd j W X (uIdx i) = pd i W X (uIdx j) := by
      intro X hX i j
      have hσd : DifferentiableAt ℝ σ X := by
        simpa [σ] using (Differentiable.fun_sum (u := Finset.univ) fun m _ ↦ hφ m) X
      have hS := fderiv_radial_angular (G := fun ξ : ℝ ↦ u ξ * (ξ : ℂ)) hσ hσd i j
      have hDφ : ∀ m l : Fin 3, fderiv ℝ (fun Y ↦ (Y m • W Y) (uIdx m)) X (e3 l) =
          (if l = m then W X (uIdx m) else 0) + (X m : ℂ) * pd l W X (uIdx m) := by
        intro m l
        have := pd_apply_eq_fderiv (G := fun Y ↦ Y m • W Y)
          ((contDiff_coord_smul hW m).differentiable (by simp) X) l (uIdx m)
        rw [← this, pd_coord_smul hd]
        by_cases h : l = m <;> simp [h]
      -- `∂_l σ = F_l + Σ_m X_m ∂_l F_m`
      have hDσ : ∀ l, fderiv ℝ σ X (e3 l) =
          W X (uIdx l) + ∑ m : Fin 3, (X m : ℂ) * pd l W X (uIdx m) := by
        intro l
        rw [fderiv_fun_sum fun m _ ↦ hφ m X]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        rw [Finset.sum_congr rfl fun m _ ↦ hDφ m l, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq]
      -- the derivative of `X_m Fᵢ = Xᵢ F_m`
      have hA : ∀ l m i : Fin 3, (if l = m then W X (uIdx i) else 0) +
          (X m : ℂ) * pd l W X (uIdx i) =
            (if l = i then W X (uIdx m) else 0) + (X i : ℂ) * pd l W X (uIdx m) := by
        intro l m i
        have e := pd_apply_eq_of_apply_eq ((contDiff_coord_smul hW m).differentiable (by simp))
          ((contDiff_coord_smul hW i).differentiable (by simp)) (c1 := uIdx i) (c2 := uIdx m)
          (fun Y ↦ by rw [coord_smul_apply, coord_smul_apply]; exact par Y m i) l X
        rw [pd_coord_smul hd, pd_coord_smul hd] at e
        by_cases h1 : l = m <;> by_cases h2 : l = i <;> simp_all
      set N : ℂ := ∑ m : Fin 3, (X m : ℂ) ^ 2
      have hB : ∀ j i : Fin 3, j ≠ i → (X j : ℂ) * W X (uIdx i) + N * pd j W X (uIdx i) =
          (X i : ℂ) * ∑ m : Fin 3, (X m : ℂ) * pd j W X (uIdx m) := by
        intro j i hji
        have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun m (_ : m ∈ Finset.univ) ↦
          congrArg ((X m : ℂ) * ·) (hA j m i)
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, hji, ite_false, Finset.sum_const_zero] at e
        simp only [N, Fin.sum_univ_three] at e ⊢
        linear_combination e
      have hN : N ≠ 0 := by
        have h := norm_sq_eq_sum X
        have h0 : ‖X‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hX)
        simp only [N]
        exact_mod_cast (h ▸ h0 : ∑ m : Fin 3, X m ^ 2 ≠ 0)
      by_cases hij : i = j
      · rw [hij]
      have e1 := hB j i (Ne.symm hij)
      have e2 := hB i j hij
      rw [hDσ, hDσ] at hS
      simp only [Complex.real_smul] at hS
      refine mul_left_cancel₀ hN ?_
      linear_combination e1 - e2 + hS
    have hc : Continuous fun Y ↦ pd j W Y (uIdx i) - pd i W Y (uIdx j) := by
      have hc' : ∀ l (c : Fin 5), Continuous fun Y ↦ pd l W Y c := fun l c ↦
        (EuclideanSpace.proj c : St5 →L[ℂ] ℂ).continuous.comp (LinearStability.contDiff_pd hW
            l).continuous
      exact (hc' j _).sub (hc' i _)
    have h := hc.ext_on (dense_compl_singleton (0 : R3)) continuous_const
      fun Y hY ↦ sub_eq_zero.2 (key Y hY i j)
    exact sub_eq_zero.1 (congrFun h X)

/-! #### Consequences of the radial structure at a point -/

/-- `lap F X c` expands as the sum `∑ a : Fin 3, pd a (pd a F) X c`. -/
theorem lap_apply_eq (F : R3 → St5) (X : R3) (c : Fin 5) :
    lap F X c = ∑ a : Fin 3, pd a (pd a F) X c := by
  rw [lap_eq]; simp [WithLp.ofLp_sum]

/-- Scalar components: `Σ_a X_a ∂_a∂ᵢh = XᵢΔh − 2∂ᵢh`. -/
theorem RadStr.scal_second (hf : ContDiff ℝ ∞ f) (h : RadStr f) {c : Fin 5} (hc : 3 ≤ (c : ℕ))
    (X : R3) (i : Fin 3) :
    ∑ a : Fin 3, (X a : ℂ) * pd a (pd i f) X c = (X i : ℂ) * lap f X c - 2 * pd i f X c := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  have e : ∀ a : Fin 3, pd i f X c + (X a : ℂ) * pd a (pd i f) X c =
      (if a = i then pd a f X c else 0) + (X i : ℂ) * pd a (pd a f) X c := by
    intro a
    have e := pd_apply_eq_of_apply_eq (hd (contDiff_coord_smul (LinearStability.contDiff_pd hf i)
        a))
      (hd (contDiff_coord_smul (LinearStability.contDiff_pd hf a) i)) (c1 := c) (c2 := c)
      (fun Y ↦ by rw [coord_smul_apply, coord_smul_apply]; exact h.scal c hc Y a i) a X
    rw [pd_coord_smul (hd (LinearStability.contDiff_pd hf i)), pd_coord_smul (hd
        (LinearStability.contDiff_pd hf a))] at e
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, ite_true,
      apply_ite (fun v : St5 ↦ v c), PiLp.zero_apply] at e
    exact e
  have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun a (_ : a ∈ Finset.univ) ↦ e a
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at e2
  rw [lap_apply_eq]
  linear_combination e2

/-- Velocity components: `2Fᵢ = Xᵢ div F − Σ_b X_b ∂_b Fᵢ`. -/
theorem RadStr.par_first (hf : ContDiff ℝ ∞ f) (h : RadStr f) (X : R3) (i : Fin 3) :
    2 * f X (uIdx i) = (X i : ℂ) * ∑ b : Fin 3, pd b f X (uIdx b) -
      ∑ b : Fin 3, (X b : ℂ) * pd b f X (uIdx i) := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  have e : ∀ b : Fin 3, f X (uIdx i) + (X b : ℂ) * pd b f X (uIdx i) =
      (if b = i then f X (uIdx b) else 0) + (X i : ℂ) * pd b f X (uIdx b) := by
    intro b
    have e := pd_apply_eq_of_apply_eq (hd (contDiff_coord_smul hf b))
      (hd (contDiff_coord_smul hf i)) (c1 := uIdx i) (c2 := uIdx b)
      (fun Y ↦ by rw [coord_smul_apply, coord_smul_apply]; exact h.par Y b i) b X
    rw [pd_coord_smul (hd hf), pd_coord_smul (hd hf)] at e
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, ite_true,
      apply_ite (fun v : St5 ↦ v (uIdx _)), PiLp.zero_apply] at e
    exact e
  have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun b (_ : b ∈ Finset.univ) ↦ e b
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at e2
  simp only [nsmul_eq_mul] at e2
  linear_combination e2

/-- `Σ_j ∂_m∂_j F_j = ΔF_m` (curl free). -/
theorem RadStr.div_grad (hf : ContDiff ℝ ∞ f) (h : RadStr f) (X : R3) (m : Fin 3) :
    ∑ j : Fin 3, pd m (pd j f) X (uIdx j) = lap f X (uIdx m) := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  rw [lap_apply_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pd_pd_comm (contDiff_infty.1 hf 2) m j]
  exact (pd_apply_eq_of_apply_eq (hd (LinearStability.contDiff_pd hf j)) (hd
      (LinearStability.contDiff_pd hf m))
    (c1 := uIdx m) (c2 := uIdx j) (fun Y ↦ h.curl Y m j) j X).symm

/-- Velocity components: `Σ_{a,b} X_aX_b ∂_a∂_bFᵢ = |X|²ΔFᵢ + 2Fᵢ − 2Σ_b X_b∂_bFᵢ`. -/
theorem RadStr.vel_second (hf : ContDiff ℝ ∞ f) (h : RadStr f) (hl : RadStr (lap f)) (X : R3)
    (i : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, (X a : ℂ) * X b * pd a (pd b f) X (uIdx i) =
      (∑ a : Fin 3, (X a : ℂ) ^ 2) * lap f X (uIdx i) + 2 * f X (uIdx i) -
        2 * ∑ b : Fin 3, (X b : ℂ) * pd b f X (uIdx i) := by
  have hd : ∀ {G : R3 → St5}, ContDiff ℝ ∞ G → Differentiable ℝ G := fun h ↦
    h.differentiable (by simp)
  -- the second derivative of `X_b Fᵢ = Xᵢ F_b`
  have hC : ∀ a b : Fin 3, pd a f X (uIdx i) + ((if a = b then pd b f X (uIdx i) else 0) +
      (X b : ℂ) * pd a (pd b f) X (uIdx i)) = (if b = i then pd a f X (uIdx b) else 0) +
        ((if a = i then pd b f X (uIdx b) else 0) + (X i : ℂ) * pd a (pd b f) X (uIdx b)) := by
    intro a b
    have e1 : ∀ Y l, pd l (fun Y ↦ Y b • f Y) Y (uIdx i) = pd l (fun Y ↦ Y i • f Y) Y (uIdx b) :=
      fun Y l ↦ pd_apply_eq_of_apply_eq (hd (contDiff_coord_smul hf b))
        (hd (contDiff_coord_smul hf i)) (c1 := uIdx i) (c2 := uIdx b)
        (fun Y ↦ by rw [coord_smul_apply, coord_smul_apply]; exact h.par Y b i) l Y
    have e := pd_apply_eq_of_apply_eq (hd (LinearStability.contDiff_pd (contDiff_coord_smul hf b)
        b))
      (hd (LinearStability.contDiff_pd (contDiff_coord_smul hf i) b)) (fun Y ↦ e1 Y b) a X
    rw [pd_pd_coord_smul hf, pd_pd_coord_smul hf] at e
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, ite_true,
      apply_ite (fun v : St5 ↦ v (uIdx _)), PiLp.zero_apply] at e
    exact e
  have hE : ∀ a : Fin 3, 4 * pd a f X (uIdx i) + ∑ b : Fin 3, (X b : ℂ) * pd a (pd b f) X (uIdx i)
      = pd a f X (uIdx i) + (if a = i then ∑ b : Fin 3, pd b f X (uIdx b) else 0) +
        (X i : ℂ) * lap f X (uIdx a) := by
    intro a
    have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun b (_ : b ∈ Finset.univ) ↦ hC a b
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at e2
    rw [← h.div_grad hf X a]
    by_cases hai : a = i
    · subst hai; simp only [ite_true] at e2 ⊢; linear_combination e2
    · simp only [hai, ite_false, Finset.sum_const_zero] at e2 ⊢; linear_combination e2
  have hE2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun a (_ : a ∈ Finset.univ) ↦
    congrArg ((X a : ℂ) * ·) (hE a)
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hE2
  have hP := h.par_first hf X i
  have hL : ∀ a : Fin 3, (X i : ℂ) * lap f X (uIdx a) = (X a : ℂ) * lap f X (uIdx i) :=
    fun a ↦ (hl.par X i a).trans rfl
  simp only [Fin.sum_univ_three] at hE2 hP hL ⊢
  linear_combination hE2 - hP + (X 0 : ℂ) * hL 0 + (X 1 : ℂ) * hL 1 + (X 2 : ℂ) * hL 2

end Radial

/-! ### `Δᵏ⁺¹` of the first-order system `opE` -/

section OpE

variable {bg : Background} {s : ℝ} {W : R3 → St5}

/-- **(4.7) with remainder bounds**, for any background with smooth coefficients and any matrix
`M`: `Δᵏ⁺¹(L W) − (L − 2(k+1)M)Δᵏ⁺¹W` is bounded by the Leibniz remainders (derivatives of order
`≥ 2` of `A_j`, `≥ 1` of `Z`) and the first-order commutator mismatch
`Σ_{j,m} ∂_m A_j ∂_m∂_j ΔᵏW − M Δᵏ⁺¹W`. -/
theorem norm_lapIter_opE_sub_le (hA : ∀ j, ContDiff ℝ ∞ (Acoef bg s j))
    (hZ : ContDiff ℝ ∞ (Zcoef bg s)) (hW : ContDiff ℝ ∞ W) (k : ℕ) (M : St5 →L[ℂ] St5)
    (X : R3) :
    ‖lapIter (k + 1) (opE bg s W) X - (opE bg s (lapIter (k + 1) W) X -
        ((2 * (k + 1) : ℕ) : ℂ) • M (lapIter (k + 1) W X))‖ ≤
      ∑ j : Fin 3, 3 ^ (k + 1) * ∑ i ∈ Finset.range (2 * (k + 1) + 1),
        ((2 * (k + 1)).choose i : ℝ) *
          (if 2 ≤ i then ‖iteratedFDeriv ℝ i (Acoef bg s j) X‖ else 0) *
            ‖iteratedFDeriv ℝ (2 * (k + 1) - i) (pd j W) X‖ +
      3 ^ (k + 1) * ∑ i ∈ Finset.range (2 * (k + 1) + 1),
        ((2 * (k + 1)).choose i : ℝ) *
          (if 1 ≤ i then ‖iteratedFDeriv ℝ i (Zcoef bg s) X‖ else 0) *
            ‖iteratedFDeriv ℝ (2 * (k + 1) - i) W X‖ +
      ((2 * (k + 1) : ℕ) : ℝ) * ‖∑ j : Fin 3, ∑ m : Fin 3,
        fderiv ℝ (Acoef bg s j) X (e3 m) (pd m (pd j (lapIter k W)) X) -
          M (lap (lapIter k W) X)‖ := by
  have hpd : ∀ j, ContDiff ℝ ∞ (pd j W) := fun j ↦ LinearStability.contDiff_pd hW j
  have hAj : ∀ j : Fin 3, ContDiff ℝ ∞ (fun Y ↦ Acoef bg s j Y (pd j W Y)) := fun j ↦
    contDiff_apply (hA j) (hpd j)
  have hZW : ContDiff ℝ ∞ (fun Y ↦ Zcoef bg s Y (W Y)) := contDiff_apply hZ hW
  have hsum := contDiff_finset_sum Finset.univ hAj
  have hneg : ContDiff ℝ ∞ (-∑ j : Fin 3, fun Y ↦ Acoef bg s j Y (pd j W Y)) := hsum.neg
  have e : opE bg s W = (-∑ j : Fin 3, fun Y ↦ Acoef bg s j Y (pd j W Y)) +
      fun Y ↦ Zcoef bg s Y (W Y) := by
    funext Y; simp [opE]
  have hL : lapIter (k + 1) (opE bg s W) X =
      -(∑ j : Fin 3, lapIter (k + 1) (fun Y ↦ Acoef bg s j Y (pd j W Y)) X) +
        lapIter (k + 1) (fun Y ↦ Zcoef bg s Y (W Y)) X := by
    rw [e, lapIter_add _ hneg hZW, lapIter_neg _ hsum, lapIter_sum _ _ hAj]
    simp
  have hR : opE bg s (lapIter (k + 1) W) X =
      -(∑ j : Fin 3, Acoef bg s j X (lapIter (k + 1) (pd j W) X)) +
        Zcoef bg s X (lapIter (k + 1) W X) := by
    simp only [opE, pd_lapIter _ hW]
  have hk : ∀ j : Fin 3, lapIter k (pd j W) = pd j (lapIter k W) := fun j ↦
    (pd_lapIter k hW j).symm
  set c : ℂ := ((2 * (k + 1) : ℕ) : ℂ)
  set T : Fin 3 → St5 := fun j ↦ lapIter (k + 1) (fun Y ↦ Acoef bg s j Y (pd j W Y)) X -
    Acoef bg s j X (lapIter (k + 1) (pd j W) X) - c • ∑ m : Fin 3,
      fderiv ℝ (Acoef bg s j) X (e3 m) (pd m (lapIter k (pd j W)) X)
  set TZ : St5 := lapIter (k + 1) (fun Y ↦ Zcoef bg s Y (W Y)) X -
    Zcoef bg s X (lapIter (k + 1) W X)
  set Q : St5 := ∑ j : Fin 3, ∑ m : Fin 3,
    fderiv ℝ (Acoef bg s j) X (e3 m) (pd m (pd j (lapIter k W)) X) - M (lap (lapIter k W) X)
  have hE : lapIter (k + 1) (opE bg s W) X - (opE bg s (lapIter (k + 1) W) X -
      c • M (lapIter (k + 1) W X)) = -(∑ j, T j) + TZ - c • Q := by
    rw [hL, hR]
    simp only [T, TZ, Q, hk, lapIter_succ' k W, Finset.sum_sub_distrib, smul_sub,
      Finset.smul_sum]
    abel
  rw [hE]
  have hc : ‖c‖ = ((2 * (k + 1) : ℕ) : ℝ) := by
    simp only [c, Complex.norm_natCast]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_neg _).le.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))) ?_))
    (by rw [norm_smul, hc]))
  · exact norm_lapIter_apply_sub_first_le (hA j) (hpd j) k X
  · exact norm_lapIter_apply_sub_le hZ hW (k + 1) X

end OpE

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
