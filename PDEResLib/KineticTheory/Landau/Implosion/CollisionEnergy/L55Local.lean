import PDEResLib.KineticTheory.Landau.Implosion.MicroCollision
import PDEResLib.KineticTheory.Landau.Implosion.SliceEmbedding

/-!
# Lemma 5.4 in the framework variables; Lemma 5.5: the local part and the Leibniz rule

* `sigmaNormSq_landau`: the framework's σ-norm of the Landau instance is `sigmaLocSq` at
  `c = C̄_s`, `u = Ū`; `abs_integral_nonlinColl_le`: Lemma 5.4 in the framework's variables;
* Lemma 5.5 (proof, part 1): `leibnizPairs`; the pieces of `N` with constant directions (`Npc`,
  `Npc_le`); the Leibniz rule for bilinear phase-space operators (`L55.DerivB`,
  `L55.DerivB.ddL_eq_sum`).

The strategy of the proof of Lemma 5.5 is described in this file (before `section L55proof`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_rpow_pos one_le_bracket)

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### Lemma 5.4 in the framework variables -/

/-- The framework's local σ-norm of the Landau instance is `sigmaLocSq` at `c = C̄_s`, `u = Ū`. -/
theorem sigmaNormSq_landau {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ}
    (B : Background) (s : ℝ) (X : Vel 3) (h : Vel 3 → ℝ) :
    B.sigmaNormSq (landau γ hγ hc ht) s X h = sigmaLocSq γ (B.Cs s X) (B.Ubar X) h := by
  simp [Background.sigmaNormSq, sigmaLocSq]

/-- **Lemma 5.4 in the framework's variables**: at every `(s, X)`,
`|⟨N(f, g), h⟩_V| ≤ C C̄_s^{−3} ‖f(X)‖_{L²} ‖g(X)‖_σ ‖h‖_σ` (the input (8.5b) of Theorem 8.1). -/
theorem abs_integral_nonlinColl_le (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background) (s : ℝ) (X : Vel 3)
      (f g : PhaseFn) (h : Vel 3 → ℝ), IsSchwartzFn (f X) → IsSchwartzFn (g X) →
      IsSchwartzFn h →
      |∫ V, B.nonlinColl (landau γ hγ hc ht) s f g X V * h V| ≤
        C * (B.Cs s X)⁻¹ ^ 3 * l2Norm (f X) * sigmaLoc γ (B.Cs s X) (B.Ubar X) (g X) *
          sigmaLoc γ (B.Cs s X) (B.Ubar X) h := by
  obtain ⟨C, hC⟩ := Nloc_le hγ 0 le_rfl
  refine ⟨6 * |C|, by positivity, fun hc ht B s X f g h hf hg hh ↦ ?_⟩
  have hcs := B.Cs_pos s X
  set c := B.Cs s X
  set u := B.Ubar X
  have e : ∀ V, B.nonlinColl (landau γ hγ hc ht) s f g X V * h V =
      ∑ i, Nloc γ c u i (f X) (g X) V * h V := fun V ↦ by
    rw [← Finset.sum_mul, ← nonlinLoc_eq_sum hγ hcs u hf hg V]; rfl
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ ↦ integrable_Nloc_mul hγ hcs u hf hg hh i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hX : 0 ≤ c⁻¹ ^ 3 * l2Norm (f X) * sigmaLoc γ c u (g X) * sigmaLoc γ c u h := by
    have : 0 ≤ l2Norm (f X) := Real.sqrt_nonneg _
    have : 0 ≤ sigmaLoc γ c u (g X) := Real.sqrt_nonneg _
    have : 0 ≤ sigmaLoc γ c u h := Real.sqrt_nonneg _
    positivity
  calc ∑ i, |∫ V, Nloc γ c u i (f X) (g X) V * h V|
      ≤ ∑ _i : Fin 6, |C| * (c⁻¹ ^ 3 * l2Norm (f X) * sigmaLoc γ c u (g X) *
          sigmaLoc γ c u h) := by
        refine Finset.sum_le_sum fun i _ ↦ (hC i c hcs u _ _ _ hf hg hh).trans ?_
        rw [wL2_zero]
        calc C * c⁻¹ ^ 3 * l2Norm (f X) * sigmaLoc γ c u (g X) * sigmaLoc γ c u h
            = C * (c⁻¹ ^ 3 * l2Norm (f X) * sigmaLoc γ c u (g X) * sigmaLoc γ c u h) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C) hX
    _ = _ := by simp; ring


/-! ### Lemma 5.5: commutators with `D_{α,β}` -/

/-- The index set of the Leibniz rule: `((α₁, β₁), (α₂, β₂))` with `α₁ + α₂ ⪯ α`,
`β₁ + β₂ ⪯ β`. -/
def leibnizPairs (α β : MI) : Finset ((MI × MI) × (MI × MI)) :=
  ((miPairs (α.abs + β.abs)) ×ˢ (miPairs (α.abs + β.abs))).filter
    fun q ↦ ∀ i, q.1.1 i + q.2.1 i ≤ α i ∧ q.1.2 i + q.2.2 i ≤ β i

/-! ### Lemma 5.5: the proof

**Strategy** (BCGJVY proof of Lemma 5.5). Moving `V̊` into the `f`-slot (`A[F]V̊ = A[FV̊]`,
`b[F]·V̊ = b[FV̊] − c⁻¹ tr A[F]`, from `Φ(z)z = 0`), `N(f, g)` becomes a finite sum (`Dl`) of terms
`a C̄_s^{−p} Π(M₁^{1/2} f P, g)` with `P ∈ {1, V̊ₖ, V̊ₖV̊ⱼ}` and bilinear phase operators `Π`
built from the coefficients `⟪eⱼ, A[F] eₖ⟫`, `⟪eⱼ, b[F]⟫` (velocity convolutions, which commute
with all phase-space derivatives: `KineticTheory/Landau/Schwartz/CollisionLeibniz.lean`) and `∂_V`.
The Leibniz rule along lists of directions (`DerivB.ddL_eq_sum`) expands `D_{α,β}` of each term;
every term except the main one is bounded by the local estimates (`Nloc_le`, `Npc_le`) with the
uniform coefficient bounds (C.21) (`UB_smP`), `|D C̄_s^{−p}| ≲ C̄_s^{−p}`, `|D V̊| ≲ ⟨V̊⟩` (from the
symbol calculus, `L55Coords`). -/

section L55proof

open KineticTheory.Implosion.PhaseCalc
open KineticTheory.Implosion.PhaseEmbedding (Idx ed phi coords)
open Filter
open scoped ContDiff

-- (part 1)

/-! ### Lemma 5.5, local part: the pieces of `N` with constant directions

Moving `V̊` into the `f`-slot (`A[F]V̊ = A[F V̊]`, BCGJVY proof of Lemma 5.5) leaves, besides
`N₁ = div(A∇g)` and `N₂ = −div(g b)`, the pieces `c⁻¹ div(g A e)`, `c⁻¹ ⟪e, A∇g⟫`,
`c⁻² g ⟪e, A e'⟫`, `c⁻¹ g ⟪b, e⟫` with constant unit directions `e, e'`. -/

/-- The pieces with constant directions (`A = A[M₁^{1/2} f]`, `b = b[M₁^{1/2} f]`). -/
def Npc (γ c : ℝ) (u : Vel 3) (i : Fin 4) (e e' : Vel 3) (f g : Vel 3 → ℝ) (V : Vel 3) : ℝ :=
  match i with
  | 0 => c⁻¹ * divergence (fun V' ↦ g V' • Aloc γ c u f V' e) V
  | 1 => c⁻¹ * ⟪e, Aloc γ c u f V (gradient g V)⟫
  | 2 => c⁻¹ ^ 2 * g V * ⟪e, Aloc γ c u f V e'⟫
  | 3 => c⁻¹ * g V * ⟪bloc γ c u f V, e⟫

/-- If `0 < c` and `‖e‖ ≤ 1`, then `√(sigmaForm γ c u V e)` is bounded above by `c * √(LamLoc γ c
u V)`. -/
theorem sqrt_sigma_const_le {c : ℝ} (hc : 0 < c) (u V : Vel 3) {e : Vel 3} (he : ‖e‖ ≤ 1) :
    √(sigmaForm γ c u V e) ≤ c * √(LamLoc γ c u V) := by
  have h1 : sigmaForm γ c u V e ≤ c ^ 2 * LamLoc γ c u V := by
    refine (sigmaForm_le_loc hc u V e).trans ?_
    have hJ := (bracket_rpow_pos (ringV c u V) (γ + 2)).le
    have he2 : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
    have e1 : c ^ (γ + 5) = c ^ 2 * c ^ (γ + 3) := by
      rw [show γ + 5 = (γ + 3) + ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add_natCast hc.ne']; ring
    rw [LamLoc, e1]
    have : 0 ≤ c ^ 2 * c ^ (γ + 3) := by positivity
    calc c ^ 2 * c ^ (γ + 3) * (bracket (ringV c u V) ^ (γ + 2) * ‖e‖ ^ 2)
        ≤ c ^ 2 * c ^ (γ + 3) * (bracket (ringV c u V) ^ (γ + 2) * 1) := by gcongr
      _ = _ := by ring
  calc √(sigmaForm γ c u V e) ≤ √(c ^ 2 * LamLoc γ c u V) := Real.sqrt_le_sqrt h1
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

/-- Regularity of the field `g A e`. -/
theorem field_const_regular (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (u : Vel 3) {f φ : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) (hφ : IsSchwartzFn φ) (e : Vel 3) :
    ContDiff ℝ 1 (fun V ↦ φ V • Aloc γ c u f V e) ∧
      PolyBd (fun V ↦ ‖φ V • Aloc γ c u f V e‖) ∧
      PolyBd (fun V ↦ ‖fderiv ℝ (fun V ↦ φ V • Aloc γ c u f V e) V‖) := by
  have hγ' : -1 < γ := by linarith
  have hF := isSchwartzFn_sqrtM1loc_mul hc u hf
  obtain ⟨hFm, hFi, -⟩ := sqrtM1_regular (γ := γ) hc u hf
  obtain ⟨K, hK0, hK⟩ := coeff_poly hγ hF
  have hφC : ContDiff ℝ 1 φ := schwartzFn_contDiff hφ
  have hφd := hφC.differentiable one_ne_zero
  obtain ⟨B0, hB0⟩ := (rapidDecay_of_schwartz hφ).bdd
  obtain ⟨B1, hB1⟩ := (rapidDecay_gradient hφ).bdd
  have hB1' : ∀ V, ‖gradient φ V‖ ≤ B1 := fun V ↦ by simpa using hB1 V
  have hDφ : ∀ V, ‖fderiv ℝ φ V‖ ≤ B1 := fun V ↦ by rw [← norm_gradient_eq]; exact hB1' V
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans (hB1' 0)
  have hB0n : 0 ≤ B0 := (abs_nonneg _).trans (hB0 0)
  have hlin : ∀ V ξ, Aloc γ c u f V ξ = ∑ k, ⟪𝔟 k, ξ⟫ • Aloc γ c u f V (𝔟 k) :=
    fun V ξ ↦ diffMatrix_eq_sum_basis hγ' hFm hFi V ξ
  have hAd : ∀ k, ContDiff ℝ 1 fun V ↦ Aloc γ c u f V (𝔟 k) := fun k ↦
    contDiff_diffMatrix hγ' hFm hFi _
  set P : Vel 3 → ℝ := fun V ↦ (1 + ‖V‖) ^ (γ + 2)
  have hP : PolyBd P := polyBd_weight (by linarith)
  have hP0 : ∀ V, 0 ≤ P V := fun V ↦ by positivity
  have hKA : ∀ V k, ‖Aloc γ c u f V (𝔟 k)‖ ≤ K * P V := fun V k ↦ (hK V).1 k
  have hKD : ∀ V k, ‖fderiv ℝ (fun V' ↦ Aloc γ c u f V' (𝔟 k)) V‖ ≤ K * P V :=
    fun V k ↦ (hK V).2.1 k
  have hAe : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V e := contDiff_diffMatrix hγ' hFm hFi e
  have hAeb : ∀ V, ‖Aloc γ c u f V e‖ ≤ 3 * (‖e‖ * (K * P V)) :=
    fun V ↦ norm_field_le hlin (hKA V) e
  have hDAe : ∀ V, ‖fderiv ℝ (fun V ↦ Aloc γ c u f V e) V‖ ≤ 3 * (‖e‖ * (K * P V)) := by
    intro V
    have h := (norm_fderiv_field_le hlin (X := fun _ ↦ e) (differentiableAt_const e)
      (fun k ↦ (hAd k).differentiable one_ne_zero V) (hKA V) (hKD V)).2
    simp only [fderiv_const_apply, norm_zero, zero_mul, zero_add] at h
    exact h
  refine ⟨hφC.smul hAe, ?_, ?_⟩
  · refine (((PolyBd.const (3 * B0 * ‖e‖ * K)).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm, norm_smul, Real.norm_eq_abs]
    have := hP0 V
    calc |φ V| * ‖Aloc γ c u f V e‖ ≤ B0 * (3 * (‖e‖ * (K * P V))) :=
          mul_le_mul (hB0 V) (hAeb V) (norm_nonneg _) hB0n
      _ = _ := by ring
  · refine (((PolyBd.const (3 * (B0 + B1) * ‖e‖ * K)).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm]
    refine (norm_fderiv_smul_le (hφd V) (hAe.differentiable one_ne_zero V)).trans ?_
    have := hP0 V
    calc |φ V| * ‖fderiv ℝ (fun V ↦ Aloc γ c u f V e) V‖ + ‖fderiv ℝ φ V‖ * ‖Aloc γ c u f V e‖
        ≤ B0 * (3 * (‖e‖ * (K * P V))) + B1 * (3 * (‖e‖ * (K * P V))) :=
          add_le_add (mul_le_mul (hB0 V) (hDAe V) (norm_nonneg _) hB0n)
            (mul_le_mul (hDφ V) (hAeb V) (norm_nonneg _) hB1n)
      _ = _ := by ring

/-- Integrability and bound of the pairing of the second part of `Npc` with `h` (step in the proof
of `Npc_core`). -/
private theorem Npc_core_c2 {γ : ℝ} (hγ : 0 ≤ γ) {N K₁ : ℝ} (hK₁0 : 0 ≤ K₁)
    (hK₁ : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ (V x y : Vel 3),
    |⟪Aloc γ c u f V x, y⟫| ≤ K₁ * c⁻¹ ^ 3 * wL2 N c u f * √(sigmaForm γ c u V x) * √(sigmaForm γ c
    u V y)) {Kb c : ℝ} (hc : 0 < c) {u e e' : Vel 3} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {f g h : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) (hh : IsSchwartzFn h) {W : ℝ}
    (hW_def : W = wL2 N c u f) (hW0 : 0 ≤ W) (hci : 0 < c⁻¹ ^ 3) (hgc : Continuous g)
    (hhc : Continuous h) (hAe'C : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V e') {Qg : Vel 3 → ℝ}
    (hQg_def : Qg = fun V ↦ LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))
    {Qh : Vel 3 → ℝ}
    (hQh_def : Qh = fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))
    (hLam0 : ∀ V, 0 ≤ LamLoc γ c u V) (hQg0 : ∀ V, 0 ≤ Qg V) (hQh0 : ∀ V, 0 ≤ Qh V)
    (iQg : Integrable Qg) (iQh : Integrable Qh) (sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V))
    (sQg2 : ∀ V, √(LamLoc γ c u V * g V ^ 2) ≤ √(Qg V))
    (mono : ∀ K' : ℝ, K' ≤ 2 * K₁ + Kb → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → K' * c⁻¹ ^ 3 * W * X * Y ≤ (2 *
    K₁ + Kb) * c⁻¹ ^ 3 * W * X * Y) (hK1 : K₁ ≤ 2 * K₁ + Kb) : Integrable (fun V ↦ Npc γ c u 2 e e'
    f g V * h V) ∧ |∫ V, Npc γ c u 2 e e' f g V * h V| ≤ (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * √(∫ V, Qg V)
    * √(∫ V, Qh V) := by
  subst hQh_def hQg_def hW_def
  set W : ℝ := wL2 N c u f with hW_def
  set Qg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V) with
      hQg_def
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V) with
      hQh_def
  have hint : Integrable fun V ↦ Npc γ c u 2 e e' f g V * h V := by
    obtain ⟨-, PAe', -⟩ := field_const_regular hγ hc u hf hg e'
    refine integrable_of_polyBd_mul (by
      simp only [Npc]
      exact ((continuous_const.mul hgc).mul (continuous_const.inner hAe'C.continuous)).mul hhc)
      ((PolyBd.const (c⁻¹ ^ 2 * ‖e‖)).mul PAe') hh fun V ↦ ?_
    simp only [Npc]
    calc |c⁻¹ ^ 2 * g V * ⟪e, Aloc γ c u f V e'⟫ * h V|
        = c⁻¹ ^ 2 * (|g V| * |⟪e, Aloc γ c u f V e'⟫|) * |h V| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c⁻¹ ^ 2)]; ring
      _ ≤ c⁻¹ ^ 2 * (|g V| * (‖e‖ * ‖Aloc γ c u f V e'‖)) * |h V| := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = _ := by
          rw [abs_mul (c⁻¹ ^ 2 * ‖e‖), abs_of_nonneg (by positivity : (0 : ℝ) ≤ c⁻¹ ^ 2 * ‖e‖),
            abs_norm, norm_smul, Real.norm_eq_abs]; ring
  refine ⟨hint, ?_⟩
  simp only [Npc]
  refine (abs_integral_le_sqrt (I := fun V ↦ c⁻¹ ^ 2 * g V * ⟪e, Aloc γ c u f V e'⟫ * h V)
    ((((continuous_const.mul hgc).mul (continuous_const.inner hAe'C.continuous)).mul
      hhc).aestronglyMeasurable) iQg iQh hQg0 hQh0 (by positivity) fun V ↦ ?_).trans
      (mono _ hK1 _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hA := hK₁ c hc u f hf V e' e
  rw [real_inner_comm] at hA
  have hr := sqrt_sigma_const_le (γ := γ) hc u V he
  have hr' := sqrt_sigma_const_le (γ := γ) hc u V he'
  have hlh := lam_abs_mul_abs (γ := γ) c hc.le u V (g V) (h V)
  have hrr : √(sigmaForm γ c u V e') * √(sigmaForm γ c u V e) ≤ c ^ 2 * LamLoc γ c u V := by
    calc _ ≤ (c * √(LamLoc γ c u V)) * (c * √(LamLoc γ c u V)) :=
          mul_le_mul hr' hr (Real.sqrt_nonneg _) (by positivity)
      _ = c ^ 2 * (√(LamLoc γ c u V) * √(LamLoc γ c u V)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hLam0 V)]
  calc |c⁻¹ ^ 2 * g V * ⟪e, Aloc γ c u f V e'⟫ * h V|
      = c⁻¹ ^ 2 * (|g V| * |h V|) * |⟪e, Aloc γ c u f V e'⟫| := by
        simp only [abs_mul, abs_pow, abs_of_pos (inv_pos.2 hc)]; ring
    _ ≤ c⁻¹ ^ 2 * (|g V| * |h V|) * (K₁ * c⁻¹ ^ 3 * W *
          (√(sigmaForm γ c u V e') * √(sigmaForm γ c u V e))) := by
        gcongr; refine hA.trans (le_of_eq ?_); ring
    _ ≤ c⁻¹ ^ 2 * (|g V| * |h V|) * (K₁ * c⁻¹ ^ 3 * W * (c ^ 2 * LamLoc γ c u V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr
          (mul_nonneg (mul_nonneg hK₁0 hci.le) hW0))
          (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = K₁ * c⁻¹ ^ 3 * W * (c⁻¹ ^ 2 * c ^ 2) * (LamLoc γ c u V * (|g V| * |h V|)) := by ring
    _ = K₁ * c⁻¹ ^ 3 * W * (LamLoc γ c u V * (|g V| * |h V|)) := by
        rw [show c⁻¹ ^ 2 * c ^ 2 = 1 by field_simp]; ring
    _ ≤ K₁ * c⁻¹ ^ 3 * W * √(Qg V) * √(Qh V) := by
        rw [hlh, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (sQg2 V) (by positivity)) (sQh2 V)
          (Real.sqrt_nonneg _) (by positivity)

/-- Integrability and bound of the pairing of the third part of `Npc` with `h` (step in the proof of
`Npc_core`). -/
private theorem Npc_core_c3 {γ : ℝ} (hγ : 0 ≤ γ) {N K₁ Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ (V : Vel 3), ‖bloc γ
    c u f V‖ ≤ Kb * wL2 N c u f * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) {c : ℝ}
    (hc : 0 < c) {u e : Vel 3} (e' : Vel 3) (he : ‖e‖ ≤ 1) {f g h : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) (hh : IsSchwartzFn h) {W : ℝ} (hW_def : W = wL2 N c u f) (hW0 : 0 ≤ W)
    (hgc : Continuous g) (hhc : Continuous h) (hbC : ContDiff ℝ 1 (bloc γ c u f)) {Qg : Vel 3 → ℝ}
    (hQg_def : Qg = fun V ↦ LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))
    {Qh : Vel 3 → ℝ}
    (hQh_def : Qh = fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))
    (hQg0 : ∀ V, 0 ≤ Qg V) (hQh0 : ∀ V, 0 ≤ Qh V) (iQg : Integrable Qg) (iQh : Integrable Qh)
    (sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V))
    (sQg2 : ∀ V, √(LamLoc γ c u V * g V ^ 2) ≤ √(Qg V))
    (mono : ∀ K' : ℝ, K' ≤ 2 * K₁ + Kb → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → K' * c⁻¹ ^ 3 * W * X * Y ≤ (2 *
    K₁ + Kb) * c⁻¹ ^ 3 * W * X * Y) (hKb' : Kb ≤ 2 * K₁ + Kb) : Integrable (fun V ↦ Npc γ c u 3 e e'
    f g V * h V) ∧ |∫ V, Npc γ c u 3 e e' f g V * h V| ≤ (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * √(∫ V, Qg V)
    * √(∫ V, Qh V) := by
  subst hQh_def hQg_def hW_def
  set W : ℝ := wL2 N c u f with hW_def
  set Qg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V) with
      hQg_def
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V) with
      hQh_def
  have hint : Integrable fun V ↦ Npc γ c u 3 e e' f g V * h V := by
    obtain ⟨-, ⟨-, P1g, -⟩, -⟩ := fields_regular hγ hc u hf hg
    refine integrable_of_polyBd_mul (by
      simp only [Npc]
      exact ((continuous_const.mul hgc).mul (hbC.continuous.inner continuous_const)).mul hhc)
      ((PolyBd.const (c⁻¹ * ‖e‖)).mul P1g) hh fun V ↦ ?_
    simp only [Npc]
    calc |c⁻¹ * g V * ⟪bloc γ c u f V, e⟫ * h V|
        = c⁻¹ * (|g V| * |⟪bloc γ c u f V, e⟫|) * |h V| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]; ring
      _ ≤ c⁻¹ * (|g V| * (‖bloc γ c u f V‖ * ‖e‖)) * |h V| := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = _ := by
          rw [abs_mul (c⁻¹ * ‖e‖), abs_of_nonneg (by positivity : (0 : ℝ) ≤ c⁻¹ * ‖e‖),
            abs_norm, norm_smul, Real.norm_eq_abs]; ring
  refine ⟨hint, ?_⟩
  simp only [Npc]
  refine (abs_integral_le_sqrt (I := fun V ↦ c⁻¹ * g V * ⟪bloc γ c u f V, e⟫ * h V)
    ((((continuous_const.mul hgc).mul (hbC.continuous.inner continuous_const)).mul
      hhc).aestronglyMeasurable) iQg iQh hQg0 hQh0 (by positivity) fun V ↦ ?_).trans
      (mono _ hKb' _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hb := hKb c hc u f hf V
  have hlh := lam_abs_mul_abs (γ := γ) c hc.le u V (g V) (h V)
  have hjl := bracket_mul_lam (γ := γ) hc u V
  have hJ1 := (bracket_rpow_pos (ringV c u V) (γ + 1)).le
  have hJJ : bracket (ringV c u V) ^ (γ + 1) ≤ bracket (ringV c u V) ^ (γ + 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith)
  have hcγ : c⁻¹ * c ^ (γ + 1) = c ^ γ := by
    rw [Real.rpow_add_one hc.ne' γ]; field_simp
  calc |c⁻¹ * g V * ⟪bloc γ c u f V, e⟫ * h V|
      ≤ c⁻¹ * (|g V| * |h V|) * (‖bloc γ c u f V‖ * 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]
        have h1 := (abs_real_inner_le_norm (bloc γ c u f V) e).trans
          (mul_le_mul_of_nonneg_left he (norm_nonneg _))
        have := mul_nonneg (abs_nonneg (g V)) (abs_nonneg (h V))
        calc c⁻¹ * |g V| * |⟪bloc γ c u f V, e⟫| * |h V|
            = c⁻¹ * (|g V| * |h V|) * |⟪bloc γ c u f V, e⟫| := by ring
          _ ≤ _ := by gcongr
    _ ≤ c⁻¹ * (|g V| * |h V|) * ((Kb * W * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) * 1) :=
        by
        gcongr
    _ = Kb * W * ((c⁻¹ * c ^ (γ + 1)) * bracket (ringV c u V) ^ (γ + 1)) * (|g V| * |h V|) := by
        ring
    _ ≤ Kb * W * ((c⁻¹ * c ^ (γ + 1)) * bracket (ringV c u V) ^ (γ + 2)) * (|g V| * |h V|) := by
        gcongr
    _ = Kb * c⁻¹ ^ 3 * W * (LamLoc γ c u V * (|g V| * |h V|)) := by
        rw [hcγ, hjl]; ring
    _ ≤ Kb * c⁻¹ ^ 3 * W * √(Qg V) * √(Qh V) := by
        rw [hlh, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (sQg2 V) (by positivity)) (sQh2 V)
          (Real.sqrt_nonneg _) (by positivity)

/-- **The constant-direction pieces** (BCGJVY proof of Lemma 5.5, "similar to (5.9c)"):
`|⟨Npcᵢ(f, g), h⟩| ≲ c^{−3} wL2 (√∫(Λg² + Σ∇g)) (√∫(Λh² + Σ∇h))`, and integrability. -/
theorem Npc_core (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c →
    ∀ (u e e' : Vel 3), ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 →
    ∀ (f g h : Vel 3 → ℝ), IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h → ∀ i : Fin 4,
      Integrable (fun V ↦ Npc γ c u i e e' f g V * h V) ∧
      |∫ V, Npc γ c u i e e' f g V * h V| ≤ K * c⁻¹ ^ 3 * wL2 N c u f *
        √(∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))) *
        √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := abs_inner_Aloc_le hγ N hN
  obtain ⟨Kb, hKb0, hKb⟩ := norm_bloc_le hγ N hN
  refine ⟨2 * K₁ + Kb, by positivity, fun c hc u e e' he he' f g h hf hg hh i ↦ ?_⟩
  have hγ' : -1 < γ := by linarith
  set W := wL2 N c u f
  have hW0 : 0 ≤ W := wL2_nonneg N c u f
  have hci : 0 < c⁻¹ ^ 3 := by positivity
  obtain ⟨hFm, hFi, hFi0⟩ := sqrtM1_regular (γ := γ) hc u hf
  have hF := isSchwartzFn_sqrtM1loc_mul hc u hf
  obtain ⟨hFi', hFg⟩ := schwartzFn_integrable_weight hF (γ + 2)
  obtain ⟨Cg, Pg', Dg⟩ := field_const_regular hγ hc u hf hg e
  obtain ⟨-, -, ⟨C2h, P2h, D2h⟩⟩ := fields_regular hγ hc u hf hh
  have hgC : ContDiff ℝ 1 g := schwartzFn_contDiff hg
  have hhC : ContDiff ℝ 1 h := schwartzFn_contDiff hh
  have hgc := hgC.continuous
  have hhc := hhC.continuous
  have hgrc := schwartzFn_continuous_gradient hg
  have hhrc := schwartzFn_continuous_gradient hh
  have hAeC : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V e := contDiff_diffMatrix hγ' hFm hFi e
  have hAe'C : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V e' := contDiff_diffMatrix hγ' hFm hFi e'
  have hbC : ContDiff ℝ 1 (bloc γ c u f) := contDiff_drift hγ'
    ((schwartzFn_contDiff hF (n := 1)).differentiable one_ne_zero) hFi' hFg
  obtain ⟨⟨C0g, P0g, D0g⟩, -, -⟩ := fields_regular hγ hc u hf hg
  obtain ⟨iLg, iSg⟩ := integrable_local hγ hc u hg
  obtain ⟨iLh, iSh⟩ := integrable_local hγ hc u hh
  set Qg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V)
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)
  have hLam0 : ∀ V, 0 ≤ LamLoc γ c u V := fun V ↦ LamLoc_nonneg c hc.le u V
  have hS0 : ∀ V ξ, 0 ≤ sigmaForm γ c u V ξ := fun V ξ ↦ sigmaForm_nonneg_loc c hc.le u V ξ
  have hQg0 : ∀ V, 0 ≤ Qg V := fun V ↦ add_nonneg (mul_nonneg (hLam0 V) (sq_nonneg _)) (hS0 V _)
  have hQh0 : ∀ V, 0 ≤ Qh V := fun V ↦ add_nonneg (mul_nonneg (hLam0 V) (sq_nonneg _)) (hS0 V _)
  have iQg : Integrable Qg := iLg.add iSg
  have iQh : Integrable Qh := iLh.add iSh
  have sQh1 : ∀ V, √(sigmaForm γ c u V (gradient h V)) ≤ √(Qh V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (hLam0 V) (sq_nonneg _)))
  have sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (hS0 V _))
  have sQg1 : ∀ V, √(sigmaForm γ c u V (gradient g V)) ≤ √(Qg V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (hLam0 V) (sq_nonneg _)))
  have sQg2 : ∀ V, √(LamLoc γ c u V * g V ^ 2) ≤ √(Qg V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (hS0 V _))
  have mono : ∀ K' : ℝ, K' ≤ 2 * K₁ + Kb → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      K' * c⁻¹ ^ 3 * W * X * Y ≤ (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * X * Y :=
    fun K' hK' X Y hX hY ↦ by
      have := mul_nonneg (mul_nonneg (mul_nonneg hci.le hW0) hX) hY
      nlinarith
  have hK1 : K₁ ≤ 2 * K₁ + Kb := by linarith
  have hKb' : Kb ≤ 2 * K₁ + Kb := by linarith
  have hsL : ∀ V, 0 ≤ √(LamLoc γ c u V) := fun V ↦ Real.sqrt_nonneg _
  have hRD := (rapidDecay_of_schwartz hh)
  have c0 : Integrable (fun V ↦ Npc γ c u 0 e e' f g V * h V) ∧
      |∫ V, Npc γ c u 0 e e' f g V * h V| ≤
        (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * √(∫ V, Qg V) * √(∫ V, Qh V) := by
    have hint : Integrable fun V ↦ Npc γ c u 0 e e' f g V * h V := by
      refine integrable_of_polyBd_mul ((continuous_const.mul (continuous_divergence Cg)).mul hhc)
        ((PolyBd.const (|c⁻¹| * 3)).mul Dg) hh fun V ↦ ?_
      have h3 := abs_divergence_le ((Cg.differentiable one_ne_zero) V)
      simp only [Npc]
      calc |c⁻¹ * divergence (fun V' ↦ g V' • Aloc γ c u f V' e) V * h V|
          = |c⁻¹| * |divergence (fun V' ↦ g V' • Aloc γ c u f V' e) V| * |h V| := by
            rw [abs_mul, abs_mul]
        _ ≤ |c⁻¹| * (3 * ‖fderiv ℝ (fun V' ↦ g V' • Aloc γ c u f V' e) V‖) * |h V| := by
            gcongr
        _ = _ := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |c⁻¹| * 3), abs_norm]; ring
    refine ⟨hint, ?_⟩
    have e0 : ∫ V, Npc γ c u 0 e e' f g V * h V =
        -∫ V, c⁻¹ * ⟪g V • Aloc γ c u f V e, gradient h V⟫ := by
      simp only [Npc, mul_assoc, integral_const_mul]
      rw [integral_divergence_mul_schwartz Cg hh Pg' Dg]
      ring
    rw [e0, abs_neg]
    refine (abs_integral_le_sqrt ((continuous_const.mul ((hgc.smul hAeC.continuous).inner
      hhrc)).aestronglyMeasurable) iQg iQh hQg0 hQh0 (by positivity) fun V ↦ ?_).trans
        (mono _ hK1 _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hA := hK₁ c hc u f hf V e (gradient h V)
    have hr := sqrt_sigma_const_le (γ := γ) hc u V he
    have hl := sqrt_lam_sq (γ := γ) c hc.le u V (g V)
    have hsS := Real.sqrt_nonneg (sigmaForm γ c u V (gradient h V))
    calc |c⁻¹ * ⟪g V • Aloc γ c u f V e, gradient h V⟫|
        = c⁻¹ * (|g V| * |⟪Aloc γ c u f V e, gradient h V⟫|) := by
          simp only [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hc)]
      _ ≤ c⁻¹ * (|g V| * (K₁ * c⁻¹ ^ 3 * W * (c * √(LamLoc γ c u V)) *
            √(sigmaForm γ c u V (gradient h V)))) := by
          gcongr
          refine hA.trans ?_
          gcongr
      _ = K₁ * c⁻¹ ^ 3 * W * (√(LamLoc γ c u V) * |g V|) *
            √(sigmaForm γ c u V (gradient h V)) := by field_simp
      _ ≤ K₁ * c⁻¹ ^ 3 * W * √(Qg V) * √(Qh V) := by
          rw [← hl]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (sQg2 V) (by positivity)) (sQh1 V)
            hsS (by positivity)
  have c1 : Integrable (fun V ↦ Npc γ c u 1 e e' f g V * h V) ∧
      |∫ V, Npc γ c u 1 e e' f g V * h V| ≤
        (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * √(∫ V, Qg V) * √(∫ V, Qh V) := by
    have hint : Integrable fun V ↦ Npc γ c u 1 e e' f g V * h V := by
      refine integrable_of_polyBd_mul ((continuous_const.mul
        (continuous_const.inner C0g.continuous)).mul hhc)
        ((PolyBd.const (c⁻¹ * ‖e‖)).mul P0g) hh fun V ↦ ?_
      simp only [Npc]
      calc |c⁻¹ * ⟪e, Aloc γ c u f V (gradient g V)⟫ * h V|
          = c⁻¹ * |⟪e, Aloc γ c u f V (gradient g V)⟫| * |h V| := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]
        _ ≤ c⁻¹ * (‖e‖ * ‖Aloc γ c u f V (gradient g V)‖) * |h V| := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = _ := by
            rw [abs_mul (c⁻¹ * ‖e‖), abs_of_nonneg (by positivity : (0 : ℝ) ≤ c⁻¹ * ‖e‖),
              abs_norm]; ring
    refine ⟨hint, ?_⟩
    simp only [Npc]
    refine (abs_integral_le_sqrt (I := fun V ↦ c⁻¹ * ⟪e, Aloc γ c u f V (gradient g V)⟫ * h V)
      (((continuous_const.mul (continuous_const.inner C0g.continuous)).mul
        hhc).aestronglyMeasurable) iQg iQh hQg0 hQh0 (by positivity) fun V ↦ ?_).trans
        (mono _ hK1 _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hA := hK₁ c hc u f hf V (gradient g V) e
    have hr := sqrt_sigma_const_le (γ := γ) hc u V he
    have hl := sqrt_lam_sq (γ := γ) c hc.le u V (h V)
    have hsS := Real.sqrt_nonneg (sigmaForm γ c u V (gradient g V))
    calc |c⁻¹ * ⟪e, Aloc γ c u f V (gradient g V)⟫ * h V|
        = c⁻¹ * (|⟪Aloc γ c u f V (gradient g V), e⟫| * |h V|) := by
          rw [real_inner_comm, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]; ring
      _ ≤ c⁻¹ * ((K₁ * c⁻¹ ^ 3 * W * √(sigmaForm γ c u V (gradient g V)) *
            (c * √(LamLoc γ c u V))) * |h V|) := by
          gcongr
          refine hA.trans ?_
          gcongr
      _ = K₁ * c⁻¹ ^ 3 * W * √(sigmaForm γ c u V (gradient g V)) *
            (√(LamLoc γ c u V) * |h V|) := by field_simp
      _ ≤ K₁ * c⁻¹ ^ 3 * W * √(Qg V) * √(Qh V) := by
          rw [← hl]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (sQg1 V) (by positivity)) (sQh2 V)
            (Real.sqrt_nonneg _) (by positivity)
  have c2 : Integrable (fun V ↦ Npc γ c u 2 e e' f g V * h V) ∧ |∫ V, Npc γ c u 2 e e' f g V * h V|
      ≤ (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * √(∫ V, Qg V) * √(∫ V, Qh V) := Npc_core_c2 hγ hK₁0 hK₁ hc he
      he' hf hg hh rfl hW0 hci hgc hhc hAe'C rfl rfl hLam0 hQg0 hQh0 iQg iQh sQh2 sQg2 mono hK1
  have c3 : Integrable (fun V ↦ Npc γ c u 3 e e' f g V * h V) ∧ |∫ V, Npc γ c u 3 e e' f g V * h V|
      ≤ (2 * K₁ + Kb) * c⁻¹ ^ 3 * W * √(∫ V, Qg V) * √(∫ V, Qh V) := Npc_core_c3 hγ hKb0 hKb hc e'
      he hf hg hh rfl hW0 hgc hhc hbC rfl rfl hQg0 hQh0 iQg iQh sQh2 sQg2 mono hKb'
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3

/-- **The constant-direction pieces in the σ-norms.** -/
theorem Npc_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, 0 < c →
    ∀ (u e e' : Vel 3), ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 →
    ∀ (f g h : Vel 3 → ℝ), IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h → ∀ i : Fin 4,
      Integrable (fun V ↦ Npc γ c u i e e' f g V * h V) ∧
      |∫ V, Npc γ c u i e e' f g V * h V| ≤
        C * c⁻¹ ^ 3 * wL2 N c u f * sigmaLoc γ c u g * sigmaLoc γ c u h := by
  obtain ⟨K, hK0, hK⟩ := Npc_core hγ N hN
  obtain ⟨Cs, hCs1, hCs⟩ := sigmaLocSq_comparable hγ
  refine ⟨K * Cs, by positivity, fun c hc u e e' he he' f g h hf hg hh i ↦ ?_⟩
  obtain ⟨hi, hb⟩ := hK c hc u e e' he he' f g h hf hg hh i
  refine ⟨hi, hb.trans ?_⟩
  have hs : ∀ {φ : Vel 3 → ℝ}, IsSchwartzFn φ →
      √(∫ V, (LamLoc γ c u V * φ V ^ 2 + sigmaForm γ c u V (gradient φ V))) ≤
        √Cs * sigmaLoc γ c u φ := fun hφ ↦
    sqrt_integral_local_le (fun c hc u g hg ↦ (hCs c hc u g hg).2) (by linarith) hc u hφ
  have hW := wL2_nonneg N c u f
  have hKcW : 0 ≤ K * c⁻¹ ^ 3 * wL2 N c u f := by positivity
  have hCC : √Cs * √Cs = Cs := Real.mul_self_sqrt (by linarith)
  calc K * c⁻¹ ^ 3 * wL2 N c u f *
        √(∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))) *
        √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)))
      ≤ K * c⁻¹ ^ 3 * wL2 N c u f * (√Cs * sigmaLoc γ c u g) * (√Cs * sigmaLoc γ c u h) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hs hg) hKcW) (hs hh) (Real.sqrt_nonneg _)
          (by have := Real.sqrt_nonneg Cs; have := Real.sqrt_nonneg (sigmaLocSq γ c u g).toReal
              unfold sigmaLoc; positivity)
    _ = K * (√Cs * √Cs) * c⁻¹ ^ 3 * wL2 N c u f * sigmaLoc γ c u g * sigmaLoc γ c u h := by ring
    _ = _ := by rw [hCC]

-- (part 2)
/-! ### Lemma 5.5: the Leibniz rule for bilinear phase-space operators -/

namespace L55

/-- The splittings of a list into two complementary sublists. -/
def splits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | u :: l => (splits l).map (fun s ↦ (u :: s.1, s.2)) ++ (splits l).map (fun s ↦ (s.1, u :: s.2))

/-- A class of phase functions closed under directional derivatives. -/
def DdClosed (S : PhaseFn → Prop) : Prop := ∀ F, S F → ∀ u, S (dd u F)

/-- Closure under one directional derivative implies closure under the derivatives along every
finite word. -/
theorem DdClosed.ddL {S : PhaseFn → Prop} (hS : DdClosed S) {F : PhaseFn} (hF : S F)
    (l : List (Vel 3 × Vel 3)) : S (ddL l F) := by
  induction l with
  | nil => exact hF
  | cons u l ih => rw [ddL_cons]; exact hS _ ih u

/-- A bilinear phase operator obeying the product rule on `SF × SG`. -/
def DerivB (SF SG : PhaseFn → Prop) (B : PhaseFn → PhaseFn → PhaseFn) : Prop :=
  ∀ F g, SF F → SG g → Sm (B F g) ∧ ∀ u, dd u (B F g) = B (dd u F) g + B F (dd u g)

/-- A linear phase operator commuting with directional derivatives on `S`. -/
def DerivU (S : PhaseFn → Prop) (L : PhaseFn → PhaseFn) : Prop :=
  ∀ F, S F → Sm (L F) ∧ ∀ u, dd u (L F) = L (dd u F)

/-- **The Leibniz rule** for `DerivB` operators along a list of directions. -/
theorem DerivB.ddL_eq_sum {SF SG : PhaseFn → Prop} {B : PhaseFn → PhaseFn → PhaseFn}
    (hB : DerivB SF SG B) (hSF : DdClosed SF) (hSG : DdClosed SG) {F g : PhaseFn}
    (hF : SF F) (hg : SG g) (l : List (Vel 3 × Vel 3)) :
    ddL l (B F g) = ((splits l).map fun s ↦ B (ddL s.1 F) (ddL s.2 g)).sum := by
  induction l with
  | nil => simp [splits, ddL]
  | cons u l ih =>
    rw [ddL_cons, ih, dd_list_sum]
    · simp only [List.map_map, splits, List.map_append, List.sum_append]
      have e : ∀ s : List (Vel 3 × Vel 3) × List (Vel 3 × Vel 3),
          dd u (B (ddL s.1 F) (ddL s.2 g)) =
            B (ddL (u :: s.1) F) (ddL s.2 g) + B (ddL s.1 F) (ddL (u :: s.2) g) := by
        intro s
        rw [(hB _ _ (hSF.ddL hF _) (hSG.ddL hg _)).2 u, ddL_cons, ddL_cons]
      simp only [Function.comp_def, e, List.sum_map_add]
    · intro x hx
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact (hB _ _ (hSF.ddL hF _) (hSG.ddL hg _)).1

/-- `(splits l).length` equals `2 ^ l.length`. -/
theorem length_splits {α : Type*} (l : List α) : (splits l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [splits, ih, pow_succ]; ring

/-- If `s ∈ splits l`, then `s.1.count a + s.2.count a` equals `l.count a`. -/
theorem mem_splits_count {α : Type*} [DecidableEq α] {l : List α} {s : List α × List α}
    (hs : s ∈ splits l) (a : α) : s.1.count a + s.2.count a = l.count a := by
  induction l generalizing s with
  | nil => simp only [splits, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; rfl
  | cons u l ih =>
    simp only [splits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have := ih ht; simp only [List.count_cons]; split_ifs <;> omega
    · have := ih ht; simp only [List.count_cons]; split_ifs <;> omega

/-! #### The calculus of `DerivB` -/

/-- If `f` is jointly smooth and `g` is jointly smooth, then `f * g` is jointly smooth. -/
theorem sm_mul {f g : PhaseFn} (hf : Sm f) (hg : Sm g) : Sm (f * g) := by
  unfold Sm; exact ContDiff.mul hf hg

/-- If `f` is jointly smooth and `g` is jointly smooth, then `dd u (f * g)` equals `dd u f * g + f
* dd u g`. -/
theorem dd_mul {f g : PhaseFn} (hf : Sm f) (hg : Sm g) (u : Vel 3 × Vel 3) :
    dd u (f * g) = dd u f * g + f * dd u g := by
  funext X V
  simp only [dd, Pi.mul_apply, Pi.add_apply]
  have : jt (f * g) = fun p ↦ jt f p * jt g p := rfl
  rw [this, fderiv_fun_mul (hf.diff _) (hg.diff _)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- If `∀ i ∈ s, Sm (H i)`, then `(∑ i ∈ s, H i)` is jointly smooth. -/
theorem Sm.finsum {ι : Type*} {s : Finset ι} {H : ι → PhaseFn} (hH : ∀ i ∈ s, Sm (H i)) :
    Sm (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiff_const
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- If `∀ i ∈ s, Sm (H i)`, then `dd u (∑ i ∈ s, H i)` expands as the sum `∑ i ∈ s, dd u (H i)`.
-/
theorem dd_finsum {ι : Type*} {s : Finset ι} {H : ι → PhaseFn} (hH : ∀ i ∈ s, Sm (H i))
    (u : Vel 3 × Vel 3) : dd u (∑ i ∈ s, H i) = ∑ i ∈ s, dd u (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext X V
    change fderiv ℝ (fun _ ↦ (0 : ℝ)) (X, V) u = 0
    simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Sm (H i) := fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      dd_add (hH a (Finset.mem_insert_self _ _)) (Sm.finsum hs), ih hs]

/-- Assume `B₁` obeys the bilinear product rule on the classes `SF` and `SG` and `B₂` obeys the
bilinear product rule on the classes `SF` and `SG`. Then `fun F g ↦ B₁ F g + B₂ F g` obeys the
bilinear product rule on the classes `SF` and `SG`. -/
theorem DerivB.add {SF SG : PhaseFn → Prop} {B₁ B₂ : PhaseFn → PhaseFn → PhaseFn}
    (h₁ : DerivB SF SG B₁) (h₂ : DerivB SF SG B₂) :
    DerivB SF SG fun F g ↦ B₁ F g + B₂ F g := by
  intro F g hF hg
  obtain ⟨s₁, d₁⟩ := h₁ F g hF hg
  obtain ⟨s₂, d₂⟩ := h₂ F g hF hg
  refine ⟨s₁.add s₂, fun u ↦ ?_⟩
  rw [dd_add s₁ s₂, d₁, d₂]; funext X V; simp only [Pi.add_apply]; ring

/-- If `B` obeys the bilinear product rule on the classes `SF` and `SG`, then `fun F g ↦ -B F g`
obeys the bilinear product rule on the classes `SF` and `SG`. -/
theorem DerivB.neg {SF SG : PhaseFn → Prop} {B : PhaseFn → PhaseFn → PhaseFn}
    (h : DerivB SF SG B) : DerivB SF SG fun F g ↦ -B F g := by
  intro F g hF hg
  obtain ⟨s, d⟩ := h F g hF hg
  refine ⟨?_, fun u ↦ ?_⟩
  · have := s.smul (-1); simpa using this
  · have := dd_smul s (-1) u; simp only [neg_one_smul] at this; rw [this, d]
    funext X V; simp only [Pi.add_apply, Pi.neg_apply]; ring

/-- If `∀ i ∈ t, DerivB SF SG (B i)`, then `fun F g ↦ ∑ i ∈ t, B i F g` obeys the bilinear
product rule on the classes `SF` and `SG`. -/
theorem DerivB.finsum {SF SG : PhaseFn → Prop} {ι : Type*} (t : Finset ι)
    {B : ι → PhaseFn → PhaseFn → PhaseFn} (h : ∀ i ∈ t, DerivB SF SG (B i)) :
    DerivB SF SG fun F g ↦ ∑ i ∈ t, B i F g := by
  intro F g hF hg
  refine ⟨Sm.finsum fun i hi ↦ (h i hi F g hF hg).1, fun u ↦ ?_⟩
  rw [dd_finsum fun i hi ↦ (h i hi F g hF hg).1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi F g hF hg).2 u

/-- Assume `B` obeys the bilinear product rule on the classes `SF` and `SG`, `DdClosed SF`, and
`DdClosed SG`. Then `fun F g ↦ dd w (B F g)` obeys the bilinear product rule on the classes `SF`
and `SG`. -/
theorem DerivB.dd {SF SG : PhaseFn → Prop} {B : PhaseFn → PhaseFn → PhaseFn}
    (h : DerivB SF SG B) (hSF : DdClosed SF) (hSG : DdClosed SG) (w : Vel 3 × Vel 3) :
    DerivB SF SG fun F g ↦ dd w (B F g) := by
  intro F g hF hg
  obtain ⟨s, d⟩ := h F g hF hg
  refine ⟨s.deriv w, fun u ↦ ?_⟩
  rw [dd_comm s, d u, dd_add (h _ _ (hSF F hF u) hg).1 (h _ _ hF (hSG g hg u)).1]

/-- If `DerivU SF L` and `DerivU SG M`, then `fun F g ↦ L F * M g` obeys the bilinear product
rule on the classes `SF` and `SG`. -/
theorem DerivB.mulU {SF SG : PhaseFn → Prop} {L M : PhaseFn → PhaseFn}
    (hL : DerivU SF L) (hM : DerivU SG M) : DerivB SF SG fun F g ↦ L F * M g := by
  intro F g hF hg
  obtain ⟨sL, dL⟩ := hL F hF
  obtain ⟨sM, dM⟩ := hM g hg
  exact ⟨sm_mul sL sM, fun u ↦ by rw [dd_mul sL sM, dL, dM]⟩

/-- If `DerivU SF L` and `DerivU SG M`, then `fun F g ↦ M g * L F` obeys the bilinear product
rule on the classes `SF` and `SG`. -/
theorem DerivB.mulU' {SF SG : PhaseFn → Prop} {L M : PhaseFn → PhaseFn}
    (hL : DerivU SF L) (hM : DerivU SG M) : DerivB SF SG fun F g ↦ M g * L F := by
  intro F g hF hg
  obtain ⟨sL, dL⟩ := hL F hF
  obtain ⟨sM, dM⟩ := hM g hg
  exact ⟨sm_mul sM sL, fun u ↦ by
    rw [dd_mul sM sL, dL, dM]; funext X V; simp only [Pi.add_apply, Pi.mul_apply]; ring⟩

/-- The identity operator satisfies the unary differentiation rule. -/
theorem DerivU.id {S : PhaseFn → Prop} (hS : ∀ F, S F → Sm F) : DerivU S fun F ↦ F :=
  fun F hF ↦ ⟨hS F hF, fun _ ↦ rfl⟩

/-- A fixed directional derivative satisfies the unary differentiation rule on the indicated
smooth class. -/
theorem DerivU.dd {S : PhaseFn → Prop} (hS : ∀ F, S F → Sm F) (w : Vel 3 × Vel 3) :
    DerivU S (dd w) :=
  fun F hF ↦ ⟨(hS F hF).deriv w, fun u ↦ dd_comm (hS F hF) u w⟩

end L55

end L55proof

end KineticTheory.Landau.Implosion
