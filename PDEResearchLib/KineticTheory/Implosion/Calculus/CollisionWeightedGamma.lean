import PDEResearchLib.KineticTheory.Implosion.Calculus.CollisionWeightedSobolev
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Weighted regularity of `Γ(A(X, ·), B(X, ·))` (input of `CollisionWeighted.lean`)

Part of the kinetic implosion framework (BCGJVY, arXiv 2602.05981). For phase-space functions
`A, B` (in the reference frame, velocity variable `w`), let
`Γ̂(A, B)(X, w) = Γ(A(X, ·), B(X, ·))(w)`, `Γ(f, g) = µ^{−1/2} Q(µ^{1/2} f, µ^{1/2} g)`.

* `CollWt.pdX_gHat` (**Leibniz rule in `X`**): `∂_{Xⱼ} Γ̂(A, B) = Γ̂(∂_{Xⱼ} A, B) + Γ̂(A, ∂_{Xⱼ} B)`
  (`fderiv_collision_param` of `CollisionSmooth.lean`; `µ` does not depend on `X`);
* the `w`-derivatives are bounded by `CollisionOperator.gamma_continuous`:
  `⟨w⟩ᵏ |∇ⁿ_w Γ(f, g)(w)| ≤ C p(f) p(g)` for finitely many Schwartz seminorms `p`;
* the seminorms of the slices are bounded by `⟨X⟩^{−a/2}` for `A ∈ SupReg a`, and in
  `L²(⟨X⟩^b dX)` for `B ∈ IsPhaseRegular b` (velocity Sobolev bound `velSob_sq`).

Main result: `CollWt.isPhaseRegular_gHat`: `A ∈ SupReg a`, `B ∈ IsPhaseRegular b` (or the
reverse), `η ≤ a + b` ⟹ `Γ̂(A, B) ∈ IsPhaseRegular η`.
-/

open MeasureTheory Set Finset Filter Topology
open PDEResLib (bracket bracket_inv_four_le bracket_le_one_add bracket_pos bracket_pow_nonneg
  continuous_bracket exists_le_bracket_rpow norm_le_bracket one_le_bracket)
open scoped ENNReal ContDiff SchwartzMap

noncomputable section


namespace KineticTheory.Implosion


namespace CollWt

open PhaseCalc

/-! ### `µ^{1/2}` and constant families -/

/-- `√(mu w)` is positive. -/
theorem sqrtMu_pos (w : Vel 3) : 0 < √(mu w) :=
  Real.sqrt_pos.2 (maxwellian_pos one_pos (by norm_num) w)

/-- `(fun w : Vel 3 => √(mu w))` is smooth. -/
theorem contDiff_sqrtMu : ContDiff ℝ ∞ (fun w : Vel 3 => √(mu w)) := by
  rw [sqrt_mu_eq_gauss]; exact contDiff_const.mul (contDiff_gauss _)

/-- `(fun w : Vel 3 => √(mu w))` is a Schwartz function. -/
theorem isSchwartzFn_sqrtMu : IsSchwartzFn (fun w : Vel 3 => √(mu w)) := by
  rw [sqrt_mu_eq_gauss]; exact isSchwartzFn_const_mul (isSchwartzFn_gauss (by norm_num)) _

/-- A Schwartz function, constant in the parameter, is a Schwartz family. -/
theorem isSchwartzFamily_const {φ : Vel 3 → ℝ} (hφ : IsSchwartzFn φ) :
    IsSchwartzFamily (fun (_ : Vel 3) w => φ w) := by
  obtain ⟨ψ, rfl⟩ := hφ
  have hψ : ContDiff ℝ ∞ ψ := ψ.smooth ⊤
  have e : jointFn (fun (_ : Vel 3) w => ψ w) =
      ψ ∘ ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3) := rfl
  refine ⟨by
    show ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ψ q.2)
    exact hψ.comp contDiff_snd, fun k n p₀ => ?_⟩
  obtain ⟨C, -, hC⟩ := ψ.decay k n
  refine ⟨C, Eventually.of_forall fun p v => ?_⟩
  rw [e, (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)).iteratedFDeriv_comp_right hψ _
    (by exact_mod_cast le_top)]
  refine le_trans ?_ (hC v)
  gcongr
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ContinuousLinearMap.coe_snd', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
  exact ContinuousLinearMap.norm_snd_le ℝ _ _

/-- `µ^{1/2} A` is a Schwartz family. -/
def SF (A : PhaseFn) : Prop := IsSchwartzFamily (fun X w => √(mu w) * A X w)

/-- The indicated slice of a Schwartz family belongs to the velocity test class. -/
theorem sf_of_family {A : PhaseFn} (hA : IsSchwartzFamily A) : SF A :=
  IsSchwartzFamily.mul_bounded
    (IsSchwartzFamily.isBoundedFamily (isSchwartzFamily_const isSchwartzFn_sqrtMu)) hA

/-! ### `Γ̂` and the Leibniz rule -/

/-- `Γ̂(A, B)(X, w) = Γ(A(X, ·), B(X, ·))(w)`. -/
def gHat (Q : CollisionOperator) (A B : PhaseFn) : PhaseFn :=
  fun X w => Q.refGamma (A X) (B X) w

variable (Q : CollisionOperator)

/-- If `SF A` and `SF B`, then `gHat Q A B` is jointly smooth. -/
theorem sm_gHat {A B : PhaseFn} (hA : SF A) (hB : SF B) : Sm (gHat Q A B) := by
  have h1 : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => (√(mu p.2))⁻¹) :=
    (contDiff_sqrtMu.comp contDiff_snd).inv fun p => (sqrtMu_pos p.2).ne'
  exact h1.mul (Q.contDiff_collision hA hB)

/-- If `G` is differentiable, then `fderiv ℝ (fun Y => G (Y, w)) X e` equals `fderiv ℝ G (X, w)
(e, 0)`. -/
theorem fderiv_slice_eq {G : Vel 3 × Vel 3 → ℝ} (hG : Differentiable ℝ G) (X w e : Vel 3) :
    fderiv ℝ (fun Y => G (Y, w)) X e = fderiv ℝ G (X, w) (e, 0) := by
  have hin : HasFDerivAt (fun Y : Vel 3 => (Y, w))
      ((ContinuousLinearMap.id ℝ (Vel 3)).prod (0 : Vel 3 →L[ℝ] Vel 3)) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const w X)
  show fderiv ℝ (G ∘ fun Y => (Y, w)) X e = _
  rw [((hG (X, w)).hasFDerivAt.comp X hin).fderiv]
  rfl

/-- **Leibniz rule in `X`** for `Γ̂`. -/
theorem pdX_gHat {A B : PhaseFn} (hAs : Sm A) (hBs : Sm B) (hA : SF A) (hB : SF B)
    (j : Fin 3) : pdX j (gHat Q A B) = gHat Q (pdX j A) B + gHat Q A (pdX j B) := by
  set fA : Vel 3 → Vel 3 → ℝ := fun X w => √(mu w) * A X w
  set fB : Vel 3 → Vel 3 → ℝ := fun X w => √(mu w) * B X w
  set H : Vel 3 × Vel 3 → ℝ := fun x => Q.Q (fA x.1) (fB x.1) x.2 with hH
  have hHd : Differentiable ℝ H :=
    (Q.contDiff_collision hA hB).differentiable (by simp)
  have hdf : ∀ (C : PhaseFn), Sm C → SF C → ∀ X,
      dfam (fun X w => √(mu w) * C X w) (EuclideanSpace.single j 1, 0) X =
        fun u => √(mu u) * pdX j C X u := by
    intro C hCs hC X
    funext u
    have hd : Differentiable ℝ (jointFn fun X w => √(mu w) * C X w) :=
      hC.1.differentiable (by simp)
    simp only [dfam]
    rw [← fderiv_slice_eq hd X u]
    have hCd : DifferentiableAt ℝ (fun Y => C Y u) X :=
      ((hCs.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const u))) X
    show fderiv ℝ (fun Y => √(mu u) * C Y u) X _ = _
    rw [fderiv_const_mul hCd, smul_apply, smul_eq_mul]
    rfl
  funext X w
  simp only [Pi.add_apply]
  show fderiv ℝ (fun Y => (√(mu w))⁻¹ * H (Y, w)) X (EuclideanSpace.single j 1) = _
  have hd' : DifferentiableAt ℝ (fun Y => H (Y, w)) X :=
    (hHd.comp (differentiable_id.prodMk (differentiable_const w))) X
  rw [fderiv_const_mul hd', smul_apply, smul_eq_mul, fderiv_slice_eq hHd X w,
    Q.fderiv_collision_param hA hB (X, w), hdf A hAs hA X, hdf B hBs hB X]
  simp only [gHat, CollisionOperator.refGamma]
  ring

/-! ### Derivatives in `X` as sums of `Γ̂` terms -/

/-- `Σ_{p ∈ L} Γ̂(p.1, p.2)`. -/
def pairSum (L : List (PhaseFn × PhaseFn)) : PhaseFn := (L.map fun p => gHat Q p.1 p.2).sum

/-- The pairs of `∂_{Xⱼ} Σ Γ̂`. -/
def stepL (j : Fin 3) (L : List (PhaseFn × PhaseFn)) : List (PhaseFn × PhaseFn) :=
  L.flatMap fun p => [(pdX j p.1, p.2), (p.1, pdX j p.2)]

/-- If `∀ p ∈ L, Sm p.1 ∧ Sm p.2 ∧ SF p.1 ∧ SF p.2`, then `dd (eX j) (pairSum Q L)` equals
`pairSum Q (stepL j L)`. -/
theorem dd_pairSum (j : Fin 3) (L : List (PhaseFn × PhaseFn))
    (hL : ∀ p ∈ L, Sm p.1 ∧ Sm p.2 ∧ SF p.1 ∧ SF p.2) :
    dd (eX j) (pairSum Q L) = pairSum Q (stepL j L) := by
  induction L with
  | nil =>
    funext X V
    show fderiv ℝ (fun _ : Vel 3 × Vel 3 => (0 : ℝ)) (X, V) (eX j) = 0
    simp
  | cons p L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hL p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, Sm q.1 ∧ Sm q.2 ∧ SF q.1 ∧ SF q.2 := fun q hq =>
      hL q (List.mem_cons_of_mem _ hq)
    have hsm : Sm (pairSum Q L) := by
      unfold pairSum
      refine Sm.list_sum fun g hg => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
      obtain ⟨-, -, h3', h4'⟩ := hL' q hq
      exact sm_gHat Q h3' h4'
    have e1 : pairSum Q (p :: L) = gHat Q p.1 p.2 + pairSum Q L := by
      simp [pairSum]
    rw [e1, dd_add (sm_gHat Q h3 h4) hsm, ih hL', ← pdX_eq (sm_gHat Q h3 h4),
      pdX_gHat Q h1 h2 h3 h4]
    simp [pairSum, stepL, add_assoc]

/-- An abstract regularity class: closed under `∂_{Xⱼ}` with weight `+2`, smooth, with
`µ^{1/2}`-Schwartz-family slices. -/
structure IsCls (C : ℝ → PhaseFn → Prop) : Prop where
  /-- For every `{a A}`, if `C a A`, then `A` is jointly smooth. -/
  sm : ∀ {a A}, C a A → Sm A
  /-- For every `{a A}`, if `C a A`, then `SF A`. -/
  sf : ∀ {a A}, C a A → SF A
  /-- For every `{a A} (j : Fin 3)`, if `C a A`, then `C (a + 2) (pdX j A)`. -/
  pdX : ∀ {a A} (j : Fin 3), C a A → C (a + 2) (pdX j A)

/-- `∂^α_X Γ̂(A, B)` is a sum of `Γ̂(A', B')` with `A' ∈ C₁ a'`, `B' ∈ C₂ b'`,
`a' + b' = a + b + 2|α|`. -/
theorem ddL_gHat {C₁ C₂ : ℝ → PhaseFn → Prop} (h₁ : IsCls C₁) (h₂ : IsCls C₂)
    {a b : ℝ} {A B : PhaseFn} (hA : C₁ a A) (hB : C₂ b B) (l : List (Fin 3)) :
    ∃ L : List (PhaseFn × PhaseFn), (∀ p ∈ L, ∃ a' b', C₁ a' p.1 ∧ C₂ b' p.2 ∧
      a' + b' = a + b + 2 * l.length) ∧ ddL (l.map eX) (gHat Q A B) = pairSum Q L := by
  induction l with
  | nil =>
    refine ⟨[(A, B)], fun p hp => ?_, by simp [pairSum, ddL]⟩
    rw [List.mem_singleton] at hp
    exact ⟨a, b, hp ▸ hA, hp ▸ hB, by simp⟩
  | cons j l ih =>
    obtain ⟨L, hL, he⟩ := ih
    refine ⟨stepL j L, fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 hp
      obtain ⟨a', b', ha', hb', hab⟩ := hL q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl
      · exact ⟨a' + 2, b', h₁.pdX j ha', hb', by simp only [List.length_cons]; push_cast; linarith⟩
      · exact ⟨a', b' + 2, ha', h₂.pdX j hb', by simp only [List.length_cons]; push_cast; linarith⟩
    · rw [List.map_cons, ddL_cons, he, dd_pairSum]
      intro q hq
      obtain ⟨a', b', ha', hb', -⟩ := hL q hq
      exact ⟨h₁.sm ha', h₂.sm hb', h₁.sf ha', h₂.sf hb'⟩

/-! ### The velocity derivatives: `gamma_continuous` -/

/-- `sp s φ = sup_{i ∈ s} pᵢ(φ)`. -/
abbrev sp (s : Finset (ℕ × ℕ)) (φ : 𝓢(Vel 3, ℝ)) : ℝ :=
  (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) φ

/-- `⟨w⟩ᵏ ‖∇ⁿ Γ(f, g)(w)‖ ≤ C p(f) p(g)`. -/
theorem gamma_term (k n : ℕ) : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel 3, ℝ)) (w : Vel 3), bracket w ^ k * ‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖ ≤
      C * sp s f * sp s g := by
  obtain ⟨s₀, C₀, hC₀, h₀⟩ := Q.gamma_continuous 0 n
  obtain ⟨s₁, C₁, hC₁, h₁⟩ := Q.gamma_continuous k n
  refine ⟨s₀ ∪ s₁, 2 ^ k * (C₀ + C₁), by positivity, fun f g w => ?_⟩
  have m₀ : ∀ φ, (s₀.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) φ ≤ sp (s₀ ∪ s₁) φ :=
    fun φ => Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_left) φ
  have m₁ : ∀ φ, (s₁.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) φ ≤ sp (s₀ ∪ s₁) φ :=
    fun φ => Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_right) φ
  have a₀ := h₀ f g w
  have a₁ := h₁ f g w
  rw [pow_zero, one_mul] at a₀
  have hD := norm_nonneg (iteratedFDeriv ℝ n (Q.refGamma f g) w)
  have hJ : bracket w ^ k ≤ 2 ^ k * (1 + ‖w‖ ^ k) := by
    have h1 : bracket w ≤ 1 + ‖w‖ := bracket_le_one_add w
    calc bracket w ^ k ≤ (1 + ‖w‖) ^ k := pow_le_pow_left₀ (bracket_pos w).le h1 k
      _ ≤ 2 ^ k * (1 ^ k + ‖w‖ ^ k) := add_pow_le_two_pow zero_le_one (norm_nonneg w) k
      _ = _ := by rw [one_pow]
  have hp : ∀ φ, 0 ≤ sp (s₀ ∪ s₁) φ := fun φ => apply_nonneg _ _
  have hf0 : 0 ≤ (s₀.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) f := apply_nonneg _ _
  have hg0 : 0 ≤ (s₀.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) g := apply_nonneg _ _
  have hf1 : 0 ≤ (s₁.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) f := apply_nonneg _ _
  have hg1 : 0 ≤ (s₁.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) g := apply_nonneg _ _
  have b₀ : ‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖ ≤ C₀ * sp (s₀ ∪ s₁) f * sp (s₀ ∪ s₁) g :=
    a₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left (m₀ f) hC₀) (m₀ g) hg0
      (mul_nonneg hC₀ (hp f)))
  have b₁ : ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖ ≤
      C₁ * sp (s₀ ∪ s₁) f * sp (s₀ ∪ s₁) g :=
    a₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (m₁ f) hC₁) (m₁ g) hg1
      (mul_nonneg hC₁ (hp f)))
  calc bracket w ^ k * ‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖
      ≤ 2 ^ k * (1 + ‖w‖ ^ k) * ‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖ :=
        mul_le_mul_of_nonneg_right hJ hD
    _ = 2 ^ k * (‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖ +
          ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (Q.refGamma f g) w‖) := by ring
    _ ≤ 2 ^ k * (C₀ * sp (s₀ ∪ s₁) f * sp (s₀ ∪ s₁) g + C₁ * sp (s₀ ∪ s₁) f * sp (s₀ ∪ s₁) g) := by
        gcongr
    _ = _ := by ring

/-! ### Seminorms of slices -/

/-- Count indices with decidable equality (as in `CollisionSmoothPhase`). -/
local instance (priority := high) idxBEqG : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq

/-- Velocity coordinate derivatives of a slice are `∂^β_V` of the phase function. -/
theorem iteratedFDeriv_slice_basis {A : PhaseFn} (hA : Sm A) (X : Vel 3) {n : ℕ}
    (r : Fin n → Fin 3) (w : Vel 3) :
    iteratedFDeriv ℝ n (A X) w (fun k => EuclideanSpace.single (r k) 1) =
      pdXV 0 (cnt (List.ofFn r)) A X w := by
  show iteratedFDeriv ℝ n (fun u => jointFn A (X, u)) w _ = _
  rw [iteratedFDeriv_slice_apply (G := jointFn A) hA]
  have he : ∀ i : Fin 3, ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)
      (EuclideanSpace.single i (1 : ℝ)) = PhaseEmbedding.ed (.inr i) := fun i => by
    rw [PhaseEmbedding.ed_inr]; rfl
  simp_rw [he]
  rw [iteratedFDeriv_jointFn_ed_eq_pdXV hA]
  have hl : (List.ofFn fun k => (Sum.inr (r k) : PhaseEmbedding.Idx)) =
      (List.ofFn r).map Sum.inr := by
    rw [List.map_ofFn]; rfl
  rw [hl]
  have h0 : (fun i => ((List.ofFn r).map Sum.inr).count (Sum.inl i : PhaseEmbedding.Idx)) = 0 := by
    funext i
    exact List.count_eq_zero.2 (by simp)
  have h1 : (fun i => ((List.ofFn r).map Sum.inr).count (Sum.inr i : PhaseEmbedding.Idx)) =
      cnt (List.ofFn r) := by
    funext i
    exact List.count_map_of_injective _ _ Sum.inr_injective _
  rw [h0, h1]

/-- **Seminorm of a slice from coordinate bounds**: if
`⟨w⟩ᵏ |∂^{β_r}_V A(X, w)| ≤ M r` for every `r : Fin n → Fin 3`, then `p_{k,n}(A X) ≤ Σ_r M r`. -/
theorem seminorm_slice_le {A : PhaseFn} (hA : Sm A) (X : Vel 3) (φ : 𝓢(Vel 3, ℝ))
    (hφ : ⇑φ = A X) (k n : ℕ) (M : (Fin n → Fin 3) → ℝ) (hM0 : ∀ r, 0 ≤ M r)
    (hM : ∀ r w, bracket w ^ k * |pdXV 0 (cnt (List.ofFn r)) A X w| ≤ M r) :
    SchwartzMap.seminorm ℝ k n φ ≤ ∑ r, M r := by
  refine SchwartzMap.seminorm_le_bound ℝ k n φ (Finset.sum_nonneg fun r _ => hM0 r) fun w => ?_
  rw [hφ]
  calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ n (A X) w‖
      ≤ bracket w ^ k * ∑ r : Fin n → Fin 3,
          ‖iteratedFDeriv ℝ n (A X) w fun k => EuclideanSpace.single (r k) 1‖ := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket w) k)
          (ContinuousMultilinearMap.norm_le_sum_norm_apply_single _) (norm_nonneg _)
          (bracket_pow_nonneg _ _)
    _ = ∑ r, bracket w ^ k * |pdXV 0 (cnt (List.ofFn r)) A X w| := by
        rw [Finset.mul_sum]; simp_rw [Real.norm_eq_abs, iteratedFDeriv_slice_basis hA X]
    _ ≤ ∑ r, M r := Finset.sum_le_sum fun r _ => hM r w

/-- `sp s φ` is bounded above by `∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ`. -/
theorem sp_le_sum (s : Finset (ℕ × ℕ)) (φ : 𝓢(Vel 3, ℝ)) :
    sp s φ ≤ ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ :=
  Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun _ hi =>
    Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℝ i.1 i.2 φ)
      (fun _ _ => apply_nonneg _ _) hi

/-! ### The classes `SupReg`, `IsPhaseRegular` -/

/-- The uniform phase regularity bounds imply the Schwartz-family bounds. -/
theorem SupReg.isSchwartzFamily {a : ℝ} {A : PhaseFn} (hA : SupReg a A) :
    IsSchwartzFamily A := by
  refine isSchwartzFamily_of_pdXV hA.1 fun α β m X₀ => ?_
  obtain ⟨C, hC⟩ := hA.2 α β (2 * m)
  obtain ⟨c, hc, hcY⟩ := exists_le_bracket_rpow (E := Vel 3) (a + 2 * α.abs) (‖X₀‖ + 1)
  refine ⟨√(C / c), eventually_of_mem (Metric.ball_mem_nhds X₀ one_pos) fun X hX V => ?_⟩
  have hXb : ‖X‖ ≤ ‖X₀‖ + 1 := by
    have := norm_sub_norm_le X X₀; rw [← dist_eq_norm] at this
    have := Metric.mem_ball.1 hX; linarith
  have h1 := hC X V
  have h2 := hcY X hXb
  have hJ := bracket_pos V
  have hP : 0 ≤ bracket V ^ (2 * m) * pdXV α β A X V ^ 2 := by positivity
  have h3 : c * (bracket V ^ (2 * m) * pdXV α β A X V ^ 2) ≤ C := by
    calc c * (bracket V ^ (2 * m) * pdXV α β A X V ^ 2)
        ≤ bracket X ^ (a + 2 * α.abs) * (bracket V ^ (2 * m) * pdXV α β A X V ^ 2) :=
          mul_le_mul_of_nonneg_right h2 hP
      _ ≤ C := by rw [← mul_assoc]; exact h1
  have h4 : (‖V‖ ^ m * |pdXV α β A X V|) ^ 2 ≤ C / c := by
    rw [le_div_iff₀ hc]
    calc (‖V‖ ^ m * |pdXV α β A X V|) ^ 2 * c
        ≤ (bracket V ^ m * |pdXV α β A X V|) ^ 2 * c := by
          gcongr; exact norm_le_bracket V
      _ = c * (bracket V ^ (2 * m) * pdXV α β A X V ^ 2) := by
          rw [mul_pow, sq_abs, ← pow_mul]; ring
      _ ≤ C := h3
  exact Real.le_sqrt_of_sq_le h4

/-- `pdXV (Pi.single j 1) 0 h` equals the spatial partial derivative of `h` in direction `j`. -/
theorem pdXV_single (j : Fin 3) (h : PhaseFn) : pdXV (Pi.single j 1) 0 h = pdX j h := by
  fin_cases j <;> simp [pdXV]

/-- `MI.abs (Pi.single j 1)` equals one. -/
theorem abs_single (j : Fin 3) : MI.abs (Pi.single j 1) = 1 := by
  fin_cases j <;> simp [MI.abs]

/-- A spatial derivative preserves uniform phase regularity with the weight exponent increased by
two. -/
theorem supReg_pdX {a : ℝ} {A : PhaseFn} (hA : SupReg a A) (j : Fin 3) :
    SupReg (a + 2) (pdX j A) := by
  have hS := hA.1
  rw [← pdXV_single]
  refine ⟨by rw [pdXV_eq hS]; exact hS.ddLs _, fun α β m => ?_⟩
  obtain ⟨C, hC⟩ := hA.2 (Pi.single j 1 + α) (0 + β) m
  refine ⟨C, fun X V => ?_⟩
  have := hC X V
  rw [miabs_add, abs_single, zero_add] at this
  rw [Background.FMAux.pdXV_pdXV hS, zero_add]
  convert this using 3
  push_cast; ring_nf

/-- If `A` belongs to the phase regularity class of spatial weight exponent `a`, then the spatial
partial derivative of `A` in direction `j` belongs to the phase regularity class of spatial weight
exponent `a + 2`. -/
theorem regular_pdX {a : ℝ} {A : PhaseFn} (hA : IsPhaseRegular a A) (j : Fin 3) :
    IsPhaseRegular (a + 2) (pdX j A) := by
  have h := regular_pdXV' hA (Pi.single j 1) 0
  rw [pdXV_single] at h
  rw [abs_single] at h
  simpa using h

/-- The uniformly regular phase functions satisfy the closure axioms of the phase calculus. -/
theorem isCls_supReg : IsCls SupReg where
  sm h := h.1
  sf h := sf_of_family h.isSchwartzFamily
  pdX j h := supReg_pdX h j

/-- The weighted regular phase functions satisfy the closure axioms of the phase calculus. -/
theorem isCls_regular : IsCls IsPhaseRegular where
  sm h := h.1
  sf h := sf_of_family h.isSchwartzFamily
  pdX j h := regular_pdX h j

/-! ### Seminorm bounds for the two classes -/

/-- **Sup factor**: `p_s(A(X, ·)) ≤ K ⟨X⟩^{−a/2}` for `A ∈ SupReg a`. -/
theorem sp_supReg {a : ℝ} {A : PhaseFn} (hA : SupReg a A) (s : Finset (ℕ × ℕ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X (φ : 𝓢(Vel 3, ℝ)), ⇑φ = A X → sp s φ ≤ K * bracket X ^ (-a / 2) := by
  choose C hC using fun (β : MI) (k : ℕ) => hA.2 0 β (2 * k)
  set K : ℝ := ∑ i ∈ s, ∑ r : Fin i.2 → Fin 3, √(C (cnt (List.ofFn r)) i.1)
  refine ⟨K, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    fun X φ hφ => ?_⟩
  have hJ := bracket_pos X
  have ht : 0 < bracket X ^ (a / 2) := Real.rpow_pos_of_pos hJ _
  have hinv : bracket X ^ (-a / 2) = (bracket X ^ (a / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hJ.le]
  have hsq : (bracket X ^ (a / 2)) ^ 2 = bracket X ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]; norm_num
  have hpt : ∀ (k : ℕ) (β : MI) (w : Vel 3),
      bracket w ^ k * |pdXV 0 β A X w| ≤ √(C β k) * bracket X ^ (-a / 2) := by
    intro k β w
    have h1 := hC β k X w
    rw [Background.FMAux.miabs_zero] at h1
    simp only [CharP.cast_eq_zero, mul_zero, add_zero] at h1
    have h2 : (bracket X ^ (a / 2) * (bracket w ^ k * |pdXV 0 β A X w|)) ^ 2 ≤ C β k := by
      rw [mul_pow, hsq, mul_pow, sq_abs, ← pow_mul, mul_comm k 2, ← mul_assoc]; exact h1
    have h3 := Real.le_sqrt_of_sq_le h2
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
    exact h3
  refine (sp_le_sum s φ).trans ?_
  rw [show K * bracket X ^ (-a / 2) = ∑ i ∈ s, ∑ r : Fin i.2 → Fin 3,
      √(C (cnt (List.ofFn r)) i.1) * bracket X ^ (-a / 2) by
    simp only [K, Finset.sum_mul]]
  refine Finset.sum_le_sum fun i _ => ?_
  exact seminorm_slice_le hA.1 X φ hφ i.1 i.2 _
    (fun r => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hJ.le _))
    fun r w => hpt i.1 _ w

/-- `G_{k,β}(X) = Σ_T ∫ ⟨w⟩^{2k} (∂^{β+1_T}_V B)²(X, w) dw`. -/
def sobG (B : PhaseFn) (k : ℕ) (β : MI) (X : Vel 3) : ℝ≥0∞ :=
  ∑ T : Finset (Fin 3), ∫⁻ w, ENNReal.ofReal (bracket w ^ (2 * k) *
    pdXV 0 (β + cnt T.toList) B X w ^ 2)

/-- If `B` is jointly smooth, then `sobG B k β` is measurable. -/
theorem measurable_sobG {B : PhaseFn} (hB : Sm B) (k : ℕ) (β : MI) : Measurable (sobG B k β) := by
  refine Finset.measurable_sum _ fun T _ => ?_
  have hc : Continuous fun q : Vel 3 × Vel 3 => bracket q.2 ^ (2 * k) *
      pdXV 0 (β + cnt T.toList) B q.1 q.2 ^ 2 := by
    have h2 : Sm (pdXV 0 (β + cnt T.toList) B) := by rw [pdXV_eq hB]; exact hB.ddLs _
    exact ((continuous_bracket.comp continuous_snd).pow _).mul (h2.continuous.pow 2)
  exact (hc.measurable.ennreal_ofReal).lintegral_prod_right'

/-- If `B` belongs to the phase regularity class of spatial weight exponent `b`, then `∫⁻ X,
ENNReal.ofReal (bracket X ^ b) * sobG B k β X` is finite. -/
theorem lintegral_sobG_lt_top {b : ℝ} {B : PhaseFn} (hB : IsPhaseRegular b B) (k : ℕ) (β : MI) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ b) * sobG B k β X < ⊤ := by
  have hBS : Sm B := hB.1
  have hmT : ∀ T : Finset (Fin 3), Measurable fun X => ENNReal.ofReal (bracket X ^ b) *
      ∫⁻ w, ENNReal.ofReal (bracket w ^ (2 * k) * pdXV 0 (β + cnt T.toList) B X w ^ 2) := by
    intro T
    have hc : Continuous fun q : Vel 3 × Vel 3 => bracket q.2 ^ (2 * k) *
        pdXV 0 (β + cnt T.toList) B q.1 q.2 ^ 2 := by
      have h2 : Sm (pdXV 0 (β + cnt T.toList) B) := by rw [pdXV_eq hBS]; exact hBS.ddLs _
      exact ((continuous_bracket.comp continuous_snd).pow _).mul (h2.continuous.pow 2)
    exact ((continuous_bracket.rpow_const fun _ => Or.inl
      (bracket_pos _).ne').measurable.ennreal_ofReal).mul
      (hc.measurable.ennreal_ofReal).lintegral_prod_right'
  simp only [sobG, Finset.mul_sum]
  rw [lintegral_finsetSum _ fun T _ => hmT T]
  refine ENNReal.sum_lt_top.2 fun T _ => ?_
  have h := hB.2 0 (β + cnt T.toList) (2 * k)
  rw [Background.FMAux.miabs_zero] at h
  simp only [CharP.cast_eq_zero, mul_zero, add_zero] at h
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine lintegral_congr fun X => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos X).le _)]
  congr 1; ring

/-- `(∑ i ∈ S, x i) ^ 2` is bounded above by `S.card * ∑ i ∈ S, x i ^ 2`. -/
theorem sq_sum_le_card {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i) ^ 2 ≤ S.card * ∑ i ∈ S, x i ^ 2 := sq_sum_le_card_mul_sum_sq

/-- **`L²` factor**: `p_s(B(X, ·))² ≤ F(X)` with `∫ ⟨X⟩^b F < ∞`, for `B ∈ IsPhaseRegular b`. -/
theorem sp_regular {b : ℝ} {B : PhaseFn} (hB : IsPhaseRegular b B) (s : Finset (ℕ × ℕ)) :
    ∃ F : Vel 3 → ℝ≥0∞, Measurable F ∧ ∫⁻ X, ENNReal.ofReal (bracket X ^ b) * F X < ⊤ ∧
      ∀ X (φ : 𝓢(Vel 3, ℝ)), ⇑φ = B X → ENNReal.ofReal (sp s φ ^ 2) ≤ F X := by
  have hBS : Sm B := hB.1
  set S : Finset ((i : ℕ × ℕ) × (Fin i.2 → Fin 3)) := s.sigma fun _ => Finset.univ
  set c : ((i : ℕ × ℕ) × (Fin i.2 → Fin 3)) → ℝ := fun j => 8 * 16 ^ j.1.1
  set F : Vel 3 → ℝ≥0∞ := fun X => ENNReal.ofReal S.card *
    ∑ j ∈ S, ENNReal.ofReal (c j) * sobG B j.1.1 (cnt (List.ofFn j.2)) X with hF
  have hFm : Measurable F := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_sobG hBS _ _))
  refine ⟨F, hFm, ?_, fun X φ hφ => ?_⟩
  · -- integrability
    have hm : ∀ j ∈ S, Measurable fun X => ENNReal.ofReal S.card * ENNReal.ofReal (c j) *
        (ENNReal.ofReal (bracket X ^ b) * sobG B j.1.1 (cnt (List.ofFn j.2)) X) := fun j _ =>
      measurable_const.mul (((continuous_bracket.rpow_const fun _ => Or.inl
        (bracket_pos _).ne').measurable.ennreal_ofReal).mul (measurable_sobG hBS _ _))
    have e : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ b) * F X = ∑ j ∈ S, ENNReal.ofReal S.card *
        ENNReal.ofReal (c j) * (ENNReal.ofReal (bracket X ^ b) *
          sobG B j.1.1 (cnt (List.ofFn j.2)) X) := fun X => by
      simp only [hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    rw [lintegral_finsetSum _ hm]
    refine ENNReal.sum_lt_top.2 fun j _ => ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (lintegral_sobG_lt_top hB _ _)
  · -- the pointwise bound
    by_cases hinf : ∃ j ∈ S, sobG B j.1.1 (cnt (List.ofFn j.2)) X = ⊤
    · obtain ⟨j, hj, hjt⟩ := hinf
      have hS0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
      have hF : F X = ⊤ := by
        rw [hF]
        refine ENNReal.mul_eq_top.2 (Or.inl ⟨(ENNReal.ofReal_pos.2 hS0).ne', ?_⟩)
        refine ENNReal.sum_eq_top.2 ⟨j, hj, ?_⟩
        rw [hjt]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [hF]; exact le_top
    push Not at hinf
    set M : ((i : ℕ × ℕ) × (Fin i.2 → Fin 3)) → ℝ := fun j =>
      √(c j * (sobG B j.1.1 (cnt (List.ofFn j.2)) X).toReal)
    have hM : ∀ j ∈ S, ∀ w, bracket w ^ j.1.1 * |pdXV 0 (cnt (List.ofFn j.2)) B X w| ≤ M j := by
      intro j hj w
      have hsl : ContDiff ℝ ∞ (pdXV 0 (cnt (List.ofFn j.2)) B X) := by
        have h2 : Sm (pdXV 0 (cnt (List.ofFn j.2)) B) := by rw [pdXV_eq hBS]; exact hBS.ddLs _
        exact h2.comp (contDiff_const.prodMk contDiff_id)
      have h1 := velSob_sq hsl j.1.1 w
      have e : ∑ T : Finset (Fin 3), ∫⁻ W, ENNReal.ofReal (bracket W ^ (2 * j.1.1) *
          iteratedFDeriv ℝ T.card (pdXV 0 (cnt (List.ofFn j.2)) B X) W
            (fun i => EuclideanSpace.single (T.equivFin.symm i : Fin 3) (1 : ℝ)) ^ 2) =
            sobG B j.1.1 (cnt (List.ofFn j.2)) X := by
        simp only [sobG]
        refine Finset.sum_congr rfl fun T _ => ?_
        simp_rw [iteratedFDeriv_pdXV_single hBS T 0 (cnt (List.ofFn j.2)) X]
      rw [e, ← ENNReal.ofReal_toReal (hinf j hj), ← ENNReal.ofReal_mul (by positivity)] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm j.1.1 2]
      exact h2
    have hsp : sp s φ ≤ ∑ j ∈ S, M j := by
      refine (sp_le_sum s φ).trans ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun i hi => ?_
      exact seminorm_slice_le hBS X φ hφ i.1 i.2 (fun r => M ⟨i, r⟩)
        (fun r => Real.sqrt_nonneg _)
        fun r w => hM ⟨i, r⟩ (Finset.mem_sigma.2 ⟨hi, Finset.mem_univ _⟩) w
    have hsp0 : 0 ≤ sp s φ := apply_nonneg _ _
    have h2 : sp s φ ^ 2 ≤ S.card * ∑ j ∈ S, M j ^ 2 :=
      (pow_le_pow_left₀ hsp0 hsp 2).trans (sq_sum_le_card S M)
    have h3 : ∀ j ∈ S, M j ^ 2 = c j * (sobG B j.1.1 (cnt (List.ofFn j.2)) X).toReal :=
      fun j _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl h3] at h2
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [hF, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg
      fun j _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hinf j hj)]

/-! ### The weighted bound for one `Γ̂` term -/

/-- Assume `0 ≤ a`, `0 ≤ b`, and `0 ≤ c`. Then the nonnegative extended-real value of `a * b * c *
d` equals `ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c * ENNReal.ofReal d`. -/
theorem ofReal_mul4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal (a * b * c * d) =
      ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c * ENNReal.ofReal d := by
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ha hb) hc), ENNReal.ofReal_mul
    (mul_nonneg ha hb), ENNReal.ofReal_mul ha]

/-- `∫⁻ w : Vel 3, ENNReal.ofReal (4 * (1 + ‖w‖) ^ (-(4 : ℝ)))` is finite. -/
theorem lintegral_bracket_inv_four : ∫⁻ w : Vel 3, ENNReal.ofReal (4 * (1 + ‖w‖) ^ (-(4 : ℝ))) <
    ⊤ := by
  have h := finite_integral_one_add_norm (E := Vel 3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- **One `Γ̂` term** (sup factor first): `∫∫ ⟨X⟩^{a+b} ⟨w⟩ᵐ |∇ⁿ_w Γ̂(A, B)|² < ∞`. -/
theorem gHat_term_fin {a b : ℝ} {A B : PhaseFn} (hA : SupReg a A) (hB : IsPhaseRegular b B)
    (n m : ℕ) (rev : Bool) :
    ∫⁻ X, ∫⁻ w, ENNReal.ofReal (bracket X ^ (a + b) * bracket w ^ m *
      ‖iteratedFDeriv ℝ n (if rev then Q.refGamma (B X) (A X) else Q.refGamma (A X) (B X)) w‖ ^ 2)
        < ⊤ := by
  obtain ⟨s, C, hC0, hC⟩ := gamma_term Q (m + 2) n
  obtain ⟨K, hK0, hK⟩ := sp_supReg hA s
  obtain ⟨F, hFm, hFfin, hF⟩ := sp_regular hB s
  have hAf := hA.isSchwartzFamily
  set c4 : ℝ≥0∞ := ∫⁻ w : Vel 3, ENNReal.ofReal (4 * (1 + ‖w‖) ^ (-(4 : ℝ)))
  have hpt : ∀ (X : Vel 3) (w : Vel 3), ENNReal.ofReal (bracket X ^ (a + b) * bracket w ^ m *
      ‖iteratedFDeriv ℝ n
      (if rev then Q.refGamma (B X) (A X) else Q.refGamma (A X) (B X)) w‖ ^ 2) ≤
        ENNReal.ofReal (C ^ 2 * K ^ 2) * (ENNReal.ofReal (bracket X ^ b) * F X) *
          ENNReal.ofReal (4 * (1 + ‖w‖) ^ (-(4 : ℝ))) := by
    intro X w
    obtain ⟨φ, hφ⟩ := hAf.isSchwartzFn X
    obtain ⟨ψ, hψ⟩ := hB.schwartzFn X
    have hJX := bracket_pos X
    have hJw := bracket_pos w
    set D := ‖iteratedFDeriv ℝ n
      (if rev then Q.refGamma (B X) (A X) else Q.refGamma (A X) (B X)) w‖
    have hD0 : 0 ≤ D := norm_nonneg _
    have hφ0 : 0 ≤ sp s φ := apply_nonneg _ _
    have hψ0 : 0 ≤ sp s ψ := apply_nonneg _ _
    have hDb : bracket w ^ (m + 2) * D ≤ C * sp s φ * sp s ψ := by
      cases rev
      · simp only [D, Bool.false_eq_true, if_false]
        rw [← hφ, ← hψ]; exact hC φ ψ w
      · simp only [D, if_true]
        rw [← hφ, ← hψ]
        exact (hC ψ φ w).trans (le_of_eq (by ring))
    have hA2 : sp s φ ^ 2 ≤ K ^ 2 * bracket X ^ (-a) := by
      have h := pow_le_pow_left₀ hφ0 (hK X φ hφ) 2
      refine h.trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_mul_natCast hJX.le]; ring_nf
    have hB2 := hF X ψ hψ
    -- the real inequality
    have hreal : bracket X ^ (a + b) * bracket w ^ m * D ^ 2 ≤
        C ^ 2 * K ^ 2 * bracket X ^ b * sp s ψ ^ 2 * (bracket w ^ 4)⁻¹ := by
      have h4 : 0 < bracket w ^ 4 := by positivity
      have e1 : (bracket w ^ (m + 2) * D) ^ 2 * (bracket w ^ 4)⁻¹ = bracket w ^ (2 * m) * D ^ 2 :=
          by
        field_simp; ring
      have hm : bracket w ^ m * D ^ 2 ≤ (bracket w ^ (m + 2) * D) ^ 2 * (bracket w ^ 4)⁻¹ := by
        rw [e1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_bracket w)
          (by omega)) (sq_nonneg _)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hJX.le _)).trans ?_
      have h5 : (bracket w ^ (m + 2) * D) ^ 2 ≤ (C * sp s φ * sp s ψ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hDb 2
      have hab : bracket X ^ (a + b) = bracket X ^ a * bracket X ^ b := Real.rpow_add hJX a b
      have hXa : bracket X ^ a * bracket X ^ (-a) = 1 := by
        rw [← Real.rpow_add hJX]; simp
      calc bracket X ^ (a + b) * ((bracket w ^ (m + 2) * D) ^ 2 * (bracket w ^ 4)⁻¹)
          ≤ bracket X ^ (a + b) * ((C * sp s φ * sp s ψ) ^ 2 * (bracket w ^ 4)⁻¹) := by
            gcongr
        _ = C ^ 2 * (bracket X ^ a * sp s φ ^ 2) * bracket X ^ b * sp s ψ ^ 2 * (bracket w ^ 4)⁻¹ :=
            by
            rw [hab]; ring
        _ ≤ C ^ 2 * (bracket X ^ a * (K ^ 2 * bracket X ^ (-a))) * bracket X ^ b * sp s ψ ^ 2 *
              (bracket w ^ 4)⁻¹ := by gcongr
        _ = C ^ 2 * K ^ 2 * bracket X ^ b * sp s ψ ^ 2 * (bracket w ^ 4)⁻¹ := by
            rw [mul_left_comm (bracket X ^ a), hXa]; ring
    refine (ENNReal.ofReal_le_ofReal (hreal.trans (mul_le_mul_of_nonneg_left
      (bracket_inv_four_le w) (by positivity)))).trans ?_
    rw [ofReal_mul4 (by positivity) (Real.rpow_nonneg hJX.le _) (sq_nonneg _)]
    calc ENNReal.ofReal (C ^ 2 * K ^ 2) * ENNReal.ofReal (bracket X ^ b) *
          ENNReal.ofReal (sp s ψ ^ 2) * ENNReal.ofReal (4 * (1 + ‖w‖) ^ (-(4 : ℝ)))
        ≤ ENNReal.ofReal (C ^ 2 * K ^ 2) * ENNReal.ofReal (bracket X ^ b) * F X *
          ENNReal.ofReal (4 * (1 + ‖w‖) ^ (-(4 : ℝ))) := by gcongr
      _ = _ := by ring
  calc ∫⁻ X, ∫⁻ w, ENNReal.ofReal (bracket X ^ (a + b) * bracket w ^ m * ‖iteratedFDeriv ℝ n
        (if rev then Q.refGamma (B X) (A X) else Q.refGamma (A X) (B X)) w‖ ^ 2)
      ≤ ∫⁻ X, ENNReal.ofReal (C ^ 2 * K ^ 2) * (ENNReal.ofReal (bracket X ^ b) * F X) * c4 := by
        refine lintegral_mono fun X => ?_
        refine (lintegral_mono fun w => hpt X w).trans (le_of_eq ?_)
        rw [lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal (C ^ 2 * K ^ 2) * c4 * ∫⁻ X, ENNReal.ofReal (bracket X ^ b) * F X := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          lintegral_bracket_inv_four.ne)]
        refine lintegral_congr fun X => by ring
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        lintegral_bracket_inv_four) hFfin

/-! ### Assembly -/

/-- If `f` is jointly smooth, then `iteratedFDeriv ℝ n (f X) w (fun k => EuclideanSpace.single (r
k) (1 : ℝ))` equals `ddL ((List.ofFn r).map eV) f X w`. -/
theorem iteratedFDeriv_slice_eq_ddL (X : Vel 3) {n : ℕ} (r : Fin n → Fin 3) {f : PhaseFn}
    (hf : Sm f) (w : Vel 3) :
    iteratedFDeriv ℝ n (f X) w (fun k => EuclideanSpace.single (r k) (1 : ℝ)) =
      ddL ((List.ofFn r).map eV) f X w := by
  have h0 : pdXV (0 : MI) 0 f = f := by simp [pdXV]
  rw [iteratedFDeriv_slice_basis hf X r w]
  conv_rhs => rw [← h0]
  rw [ddL_eV_pdXV hf, zero_add]

/-- If `f` is jointly smooth, then the absolute value of `ddL (t.map eV) f X w` is bounded above
by the norm of `iteratedFDeriv ℝ t.length (f X) w`. -/
theorem abs_ddL_eV_le {f : PhaseFn} (hf : Sm f) (t : List (Fin 3)) (X w : Vel 3) :
    |ddL (t.map eV) f X w| ≤ ‖iteratedFDeriv ℝ t.length (f X) w‖ := by
  conv_lhs => rw [← List.ofFn_get t]
  rw [← iteratedFDeriv_slice_eq_ddL X _ hf, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ _ (f X) w).le_opNorm _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun k _ => ?_)
  rw [PiLp.norm_single, norm_one]

/-- If `∀ g ∈ L, Sm g`, then `ddL l L.sum` equals `(L.map (ddL l)).sum`. -/
theorem ddL_list_sum {L : List PhaseFn} (hL : ∀ g ∈ L, Sm g) (l : List (Vel 3 × Vel 3)) :
    ddL l L.sum = (L.map (ddL l)).sum := by
  induction l with
  | nil => show L.sum = (L.map fun g => g).sum; simp
  | cons u l ih =>
    rw [ddL_cons, ih, dd_list_sum (fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg; exact (hL g' hg').ddLs l), List.map_map]
    rfl

/-- `(L.map g).sum` expands as the sum `∑ i : Fin L.length, g (L.get i)`. -/
theorem list_sum_eq_fin {α' β' : Type*} [AddCommMonoid β'] (L : List α') (g : α' → β') :
    (L.map g).sum = ∑ i : Fin L.length, g (L.get i) := by
  conv_lhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- **Assembly**: with the per-term bounds `hfin`, `Γ̂(A, B)` is phase-regular. -/
theorem isPhaseRegular_gHat_of {C₁ C₂ : ℝ → PhaseFn → Prop} (h₁ : IsCls C₁) (h₂ : IsCls C₂)
    (hfin : ∀ {a b : ℝ} {A B : PhaseFn}, C₁ a A → C₂ b B → ∀ n m : ℕ, ∫⁻ X, ∫⁻ w,
      ENNReal.ofReal (bracket X ^ (a + b) * bracket w ^ m *
        ‖iteratedFDeriv ℝ n (Q.refGamma (A X) (B X)) w‖ ^ 2) < ⊤)
    {a b η : ℝ} {A B : PhaseFn} (hA : C₁ a A) (hB : C₂ b B) (hη : η ≤ a + b) :
    IsPhaseRegular η (gHat Q A B) := by
  classical
  have hG : Sm (gHat Q A B) := sm_gHat Q (h₁.sf hA) (h₂.sf hB)
  refine ⟨hG, fun α β m => ?_⟩
  obtain ⟨L, hL, he⟩ := ddL_gHat Q h₁ h₂ hA hB (lX α)
  set N := L.length
  set P : Fin N → PhaseFn × PhaseFn := L.get
  have hP : ∀ i, ∃ a' b', C₁ a' (P i).1 ∧ C₂ b' (P i).2 ∧
      a' + b' = a + b + 2 * (lX α).length := fun i => hL _ (List.get_mem _ _)
  choose ap bp hap hbp habp using hP
  have hLs : ∀ g ∈ L.map (fun p => gHat Q p.1 p.2), Sm g := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
    obtain ⟨a', b', ha', hb', -⟩ := hL p hp
    exact sm_gHat Q (h₁.sf ha') (h₂.sf hb')
  have hPs : ∀ i, Sm (gHat Q (P i).1 (P i).2) := fun i =>
    sm_gHat Q (h₁.sf (hap i)) (h₂.sf (hbp i))
  set Vs := (lX β).map (eV : Fin 3 → Vel 3 × Vel 3)
  set x : Fin N → Vel 3 → Vel 3 → ℝ := fun i => ddL Vs (gHat Q (P i).1 (P i).2)
  have hpd : ∀ X w, pdXV α β (gHat Q A B) X w = ∑ i, x i X w := by
    intro X w
    rw [pdXV_eq hG, lst_eq, ddL_perm hG List.perm_append_comm, ddL_append, he, pairSum,
      ddL_list_sum hLs, List.map_map, list_sum_eq_fin, Finset.sum_apply, Finset.sum_apply]
    rfl
  have hlen : (lX α).length = α.abs := length_lX α
  obtain ⟨f, hf⟩ : ∃ f : Fin N → Vel 3 → Vel 3 → ℝ≥0∞, f = fun i X w =>
      ENNReal.ofReal (N * (bracket X ^ (ap i + bp i) * bracket w ^ m * x i X w ^ 2)) := ⟨_, rfl⟩
  have hxS : ∀ i, Sm (x i) := fun i => (hPs i).ddLs _
  have hfc : ∀ i, Continuous fun q : Vel 3 × Vel 3 => N * (bracket q.1 ^ (ap i + bp i) *
      bracket q.2 ^ m * x i q.1 q.2 ^ 2) := fun i =>
    continuous_const.mul ((((continuous_bracket.comp continuous_fst).rpow_const
      fun _ => Or.inl (bracket_pos _).ne').mul
      ((continuous_bracket.comp continuous_snd).pow _)).mul
      ((hxS i).continuous.pow 2))
  have hfm : ∀ i, Measurable fun q : Vel 3 × Vel 3 => f i q.1 q.2 := fun i => by
    rw [hf]; exact (hfc i).measurable.ennreal_ofReal
  have hpt : ∀ (X : Vel 3) (w : Vel 3), ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) *
      bracket w ^ m *
      pdXV α β (gHat Q A B) X w ^ 2) ≤ ∑ i, f i X w := by
    intro X w
    simp only [hf]
    have hJX := bracket_pos X
    rw [hpd, ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hJX.le _) (bracket_pow_nonneg _ _)) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := sq_sum_le_card (Finset.univ : Finset (Fin N)) fun i => x i X w
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hw0 : 0 ≤ bracket X ^ (η + 2 * α.abs) * bracket w ^ m :=
      mul_nonneg (Real.rpow_nonneg hJX.le _) (bracket_pow_nonneg _ _)
    calc bracket X ^ (η + 2 * α.abs) * bracket w ^ m * (∑ i, x i X w) ^ 2
        ≤ bracket X ^ (η + 2 * α.abs) * bracket w ^ m * (N * ∑ i, x i X w ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hw0
      _ = ∑ i, N * (bracket X ^ (η + 2 * α.abs) * bracket w ^ m * x i X w ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, N * (bracket X ^ (ap i + bp i) * bracket w ^ m * x i X w ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : bracket X ^ (η + 2 * α.abs) ≤ bracket X ^ (ap i + bp i) := by
            refine Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) ?_
            rw [habp i, hlen]; linarith
          have := bracket_pow_nonneg w m
          gcongr
  -- each term is finite
  have hterm : ∀ i, ∫⁻ X, ∫⁻ w, f i X w < ⊤ := by
    intro i
    have hb := hfin (hap i) (hbp i) β.abs m
    have hle : ∀ (X : Vel 3) w, f i X w ≤ ENNReal.ofReal N * ENNReal.ofReal (bracket X ^ (ap i +
        bp i) *
        bracket w ^ m * ‖iteratedFDeriv ℝ β.abs (Q.refGamma ((P i).1 X) ((P i).2 X)) w‖ ^ 2) := by
      intro X w
      have hJX := bracket_pos X
      simp only [hf]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have h1 := abs_ddL_eV_le (hPs i) (lX β) X w
      rw [length_lX] at h1
      have h2 : x i X w ^ 2 ≤ ‖iteratedFDeriv ℝ β.abs
          (Q.refGamma ((P i).1 X) ((P i).2 X)) w‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_left h2
        (mul_nonneg (Real.rpow_nonneg hJX.le _) (bracket_pow_nonneg _ _))
    calc ∫⁻ X, ∫⁻ w, f i X w ≤ ∫⁻ X, ∫⁻ w, ENNReal.ofReal N * ENNReal.ofReal
          (bracket X ^ (ap i + bp i) * bracket w ^ m *
            ‖iteratedFDeriv ℝ β.abs (Q.refGamma ((P i).1 X) ((P i).2 X)) w‖ ^ 2) :=
          lintegral_mono fun X => lintegral_mono fun w => hle X w
      _ = ENNReal.ofReal N * ∫⁻ X, ∫⁻ w, ENNReal.ofReal (bracket X ^ (ap i + bp i) * bracket w ^ m *
            ‖iteratedFDeriv ℝ β.abs (Q.refGamma ((P i).1 X) ((P i).2 X)) w‖ ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun X => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb
  calc ∫⁻ X, ∫⁻ w, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket w ^ m *
        pdXV α β (gHat Q A B) X w ^ 2)
      ≤ ∫⁻ X, ∫⁻ w, ∑ i, f i X w := lintegral_mono fun X => lintegral_mono fun w => hpt X w
    _ = ∫⁻ X, ∑ i, ∫⁻ w, f i X w := lintegral_congr fun X =>
        lintegral_finsetSum _ fun i _ => (hfm i).comp measurable_prodMk_left
    _ = ∑ i, ∫⁻ X, ∫⁻ w, f i X w :=
        lintegral_finsetSum _ fun i _ => (hfm i).lintegral_prod_right'
    _ < ⊤ := ENNReal.sum_lt_top.2 fun i _ => hterm i

/-- **`Γ̂(A, B)` is phase-regular**: sup factor `A ∈ SupReg a`, `L²` factor
`B ∈ IsPhaseRegular b`, `η ≤ a + b`. -/
theorem isPhaseRegular_gHat {a b η : ℝ} {A B : PhaseFn} (hA : SupReg a A)
    (hB : IsPhaseRegular b B) (hη : η ≤ a + b) : IsPhaseRegular η (gHat Q A B) :=
  isPhaseRegular_gHat_of Q isCls_supReg isCls_regular
    (fun hA' hB' n m => by simpa using gHat_term_fin Q hA' hB' n m false) hA hB hη

/-- **`Γ̂(A, B)` is phase-regular**: `L²` factor `A ∈ IsPhaseRegular a`, sup factor
`B ∈ SupReg b`, `η ≤ a + b`. -/
theorem isPhaseRegular_gHat' {a b η : ℝ} {A B : PhaseFn} (hA : IsPhaseRegular a A)
    (hB : SupReg b B) (hη : η ≤ a + b) : IsPhaseRegular η (gHat Q A B) :=
  isPhaseRegular_gHat_of Q isCls_regular isCls_supReg
    (fun {a' b' A' B'} hA' hB' n m => by
      have := gHat_term_fin Q hB' hA' n m true
      simp only [if_true] at this
      rw [add_comm] at this
      exact this) hA hB hη

end CollWt

end KineticTheory.Implosion
