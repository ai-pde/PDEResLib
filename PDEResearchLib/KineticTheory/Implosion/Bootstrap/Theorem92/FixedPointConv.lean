import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPointIter
import PDEResearchLib.KineticTheory.Implosion.Spaces.MacroPointwise
import PDEResearchLib.Toolkit.Calculus.Gluing.JointGluing

/-!
# Convergence of the fixed-point iteration with all derivatives on `s ≥ 0`

For the iteration `Ŵⁿ` of `FixedPointIter.lean` (`MacroStability.FPIter`) and its increments
`Dₙ(s, X) = Ŵⁿ⁺¹(s, X) − Ŵⁿ(s, X)` on `ℝ × ℝ³` (`FPIter.incr`):

* `MacroStability.FPIter.unif`: every derivative of every `Ŵⁿ` is bounded on every box
  `0 ≤ s ≤ T`, `‖X‖ ≤ R` (`InBox`), uniformly in `n` (from the input bounds `C_b` in `Xⁿ_{η̄}`
  and the local embedding `norm_iteratedFDeriv_le_XnNorm_mp`);
* `MacroStability.FPIter.hbase`: `‖Dₙ‖ ≤ c 2⁻ⁿ` on boxes (contraction in `X^{2k}_{η_}` and the
  embedding at order `0`);
* `MacroStability.FPIter.decay`: `‖DᵏDₙ‖ ≤ c ρⁿ`, `ρ < 1`, on boxes (forward interpolation,
  `Toolkit.Calculus.decay_iteratedFDeriv_of_forward`);
* `MacroStability.FPIter.jet_decay`, `MacroStability.FPIter.jet_unif`: the same for the time jets
  `∂ₛʲDₙ(0, ·)`, `∂ₛʲŴⁿ(0, ·)` and their `X`-derivatives on balls
  (`norm_iteratedFDeriv_slice_jet_le_fpc`).

Auxiliary: `jointW`, `basisFP` (the forward basis `(1, 0)`, `(0, eᵢ)`),
`iteratedFDeriv_split_fpc` (reordering time and space directions),
`norm_iteratedFDeriv_jointW_le_fpc`.
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open Toolkit.Calculus

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-! ### Joint functions and directional derivatives -/

/-- The family `W` as a function of `(s, X)`. -/
def jointW (W : ℝ → MacroField) (p : ℝ × Vel 3) : Vel 3 × ℝ × ℝ := W p.1 p.2

/-- The forward basis `(1, 0)`, `(0, eᵢ)` of `ℝ × ℝ³`. -/
def basisFP : Module.Basis (Unit ⊕ Fin 3) ℝ (ℝ × Vel 3) :=
  (Module.Basis.singleton Unit ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- `basisFP (Sum.inl u)` equals `sDir (Vel 3)`. -/
theorem basisFP_inl (u : Unit) : basisFP (Sum.inl u) = sDir (Vel 3) := by
  simp [basisFP, sDir]

/-- `basisFP (Sum.inr i)` equals `((0 : ℝ), EuclideanSpace.single i (1 : ℝ))`. -/
theorem basisFP_inr (i : Fin 3) :
    basisFP (Sum.inr i) = ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
  simp [basisFP]

/-- `(basisFP i).1` is nonnegative. -/
theorem basisFP_fst_nonneg (i : Unit ⊕ Fin 3) : 0 ≤ (basisFP i).1 := by
  rcases i with u | i
  · rw [basisFP_inl]; simp [sDir]
  · rw [basisFP_inr]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- If `∀ e ∈ l, ‖e‖ ≤ 1`, then `(l.map norm).prod` is bounded above by `1`. -/
theorem prod_norm_le_one_fpc (l : List E) (hl : ∀ e ∈ l, ‖e‖ ≤ 1) : (l.map norm).prod ≤ 1 := by
  have : ∀ l' : List E, (∀ e ∈ l', ‖e‖ ≤ 1) → 0 ≤ (l'.map norm).prod ∧ (l'.map norm).prod ≤ 1 := by
    intro l'
    induction l' with
    | nil => simp
    | cons e l' ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      obtain ⟨h0, h1⟩ := ih fun x hx => h x (List.mem_cons_of_mem e hx)
      exact ⟨mul_nonneg (norm_nonneg _) h0, mul_le_one₀ (h e List.mem_cons_self) h0 h1⟩
  exact (this l hl).2

/-- The space slice: `D^m h(s, X)((0, y₁), …, (0, yₘ)) = D^m [h(s, ·)](X)(y₁, …, yₘ)`. -/
theorem iteratedFDeriv_inr_fpc {h : ℝ × E → F} (hh : ContDiff ℝ ∞ h) {m : ℕ} (ys : Fin m → E)
    (s : ℝ) (X : E) :
    iteratedFDeriv ℝ m h (s, X) (fun i => ContinuousLinearMap.inr ℝ ℝ E (ys i)) =
      iteratedFDeriv ℝ m (fun Y => h (s, Y)) X ys := by
  have e1 : (fun Y => h (s, Y)) = (fun q => h ((s, 0) + q)) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext Y; simp
  have hh' : ContDiff ℝ ∞ fun q => h ((s, 0) + q) := hh.comp (contDiff_const.add contDiff_id)
  rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hh' X (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp

/-- **Reordering the directions**: for directions that are `e = (1, 0)` or purely spatial, the
iterated derivative is the spatial derivative of the time derivative. -/
theorem iteratedFDeriv_split_fpc {g : ℝ × E → F} (hg : ContDiff ℝ ∞ g) {k : ℕ}
    (v : Fin k → ℝ × E) (hv : ∀ i, v i = sDir E ∨ (v i).1 = 0) (s : ℝ) (X : E) :
    iteratedFDeriv ℝ k g (s, X) v =
      iteratedFDeriv ℝ ((List.ofFn v).filter fun d => decide (d.1 = 0)).length
        (fun Y => iteratedFDeriv ℝ ((List.ofFn v).filter fun d => !decide (d.1 = 0)).length g
          (s, Y) (fun _ => sDir E)) X
        (fun i => (((List.ofFn v).filter fun d => decide (d.1 = 0)).get i).2) := by
  set L1 := (List.ofFn v).filter fun d => decide (d.1 = 0)
  set L2 := (List.ofFn v).filter fun d => !decide (d.1 = 0)
  have hperm : (List.ofFn v).Perm (L1 ++ L2) := (List.filter_append_perm _ _).symm
  have hL1 : List.ofFn (fun i => ContinuousLinearMap.inr ℝ ℝ E (L1.get i).2) = L1 := by
    refine List.ext_get (by simp) fun i h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, ContinuousLinearMap.inr_apply]
    have hmem : L1[i] ∈ L1 := List.getElem_mem h2
    have h0 : L1[i].1 = 0 := by
      simp only [L1, List.mem_filter, decide_eq_true_eq] at hmem; exact hmem.2
    exact Prod.ext h0.symm rfl
  have hL2 : List.ofFn (fun _ : Fin L2.length => sDir E) = L2 := by
    rw [List.ofFn_const]
    refine (List.eq_replicate_iff.2 ⟨rfl, fun d hd => ?_⟩).symm
    simp only [L2, List.mem_filter, List.mem_ofFn, Bool.not_eq_true',
      decide_eq_false_iff_not] at hd
    obtain ⟨⟨i, rfl⟩, hi⟩ := hd
    exact (hv i).resolve_right hi
  have hp : (List.ofFn v).Perm (List.ofFn (Fin.append
      (fun i => ContinuousLinearMap.inr ℝ ℝ E (L1.get i).2) fun _ : Fin L2.length => sDir E)) := by
    rw [List.ofFn_fin_append, hL1, hL2]; exact hperm
  rw [PDEResLib.iteratedFDeriv_eq_of_perm (hg.contDiffAt.of_le (mod_cast le_top)) hp,
    ← PDEResLib.iteratedFDeriv_iteratedFDeriv_apply (hg.contDiffAt.of_le (mod_cast le_top)),
    iteratedFDeriv_inr_fpc (PDEResLib.contDiff_iteratedFDeriv_apply hg _ _)]

/-- `∂ₛʲ g(s, ·)` as a function of `X` is the slice of the iterated derivative along `e`. -/
theorem slice_jet_eq_fpc {g : ℝ × E → F} (hg : ContDiff ℝ ∞ g) (j : ℕ) (s : ℝ) :
    (fun Y => iteratedDeriv j (fun t => g (t, Y)) s) =
      fun Y => iteratedFDeriv ℝ j g (s, Y) (fun _ => sDir E) :=
  funext fun Y => iteratedDeriv_slice_eq hg j s Y

/-- **Space derivatives of the time jets**:
`‖Dⁱ_X ∂ₛʲ g(s, ·)(X)‖ ≤ ‖D^{i+j} g(s, X)‖`. -/
theorem norm_iteratedFDeriv_slice_jet_le_fpc {g : ℝ × E → F} (hg : ContDiff ℝ ∞ g) (i j : ℕ)
    (s : ℝ) (X : E) :
    ‖iteratedFDeriv ℝ i (fun Y => iteratedDeriv j (fun t => g (t, Y)) s) X‖ ≤
      ‖iteratedFDeriv ℝ (i + j) g (s, X)‖ := by
  rw [slice_jet_eq_fpc hg]
  have hh := PDEResLib.contDiff_iteratedFDeriv_apply hg j fun _ => sDir E
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [← iteratedFDeriv_inr_fpc hh,
    PDEResLib.iteratedFDeriv_iteratedFDeriv_apply (hg.contDiffAt.of_le (mod_cast le_top))]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _)
  have h1 : ∀ y : E, ‖ContinuousLinearMap.inr ℝ ℝ E y‖ = ‖y‖ := fun y => by
    simp [Prod.norm_def]
  have h2 : ‖sDir E‖ = 1 := by simp [sDir, Prod.norm_def]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, h1, h2, Finset.prod_const_one, mul_one]

/-! ### Uniform bounds from the input bounds -/

namespace MacroStability

variable (H : MacroStability B Q Wt P)

/-- **Uniform bounds of the derivatives along basis words** for macro families with the input
bounds `C_b`, on every box. -/
theorem norm_iteratedFDeriv_basis_le_fpc (Cb : ℕ → ℕ → ℝ → ℝ) {k : ℕ} (v : Fin k → ℝ × Vel 3)
    (hv : ∀ i, v i = sDir (Vel 3) ∨ ((v i).1 = 0 ∧ ‖(v i).2‖ ≤ 1)) (T R : ℝ) :
    ∃ M : ℝ, ∀ W, IsMacroFamily (etaBar B.r) W → H.InputBounds Cb W → ∀ p, InBox T R p →
      ‖iteratedFDeriv ℝ k (jointW W) p v‖ ≤ M := by
  set L1 := (List.ofFn v).filter fun d => decide (d.1 = 0)
  set m := L1.length
  set j := ((List.ofFn v).filter fun d => !decide (d.1 = 0)).length
  obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_le_XnNorm_mp Wt (K := m + 2) (m := m) (by omega)
    (etaBar B.r) (H.ϖ (2 * (m + 2)) (etaBar B.r)) (H.ϖ_pos _ _) R
  refine ⟨C * Cb (2 * (m + 2)) j T, fun W hW hIB p hp => ?_⟩
  obtain ⟨s, X⟩ := p
  obtain ⟨hs0, hsT, hX⟩ := hp
  have hv' : ∀ i, v i = sDir (Vel 3) ∨ (v i).1 = 0 := fun i => (hv i).imp id fun h => h.1
  have hWc : ContDiff ℝ ∞ (jointW W) := hW.1
  rw [iteratedFDeriv_split_fpc hWc v hv' s X]
  have hj : (fun Y => iteratedFDeriv ℝ j (jointW W) (s, Y) (fun _ => sDir (Vel 3))) =
      iterDtW j W s := by
    rw [← slice_jet_eq_fpc hWc]; rfl
  rw [hj]
  have hreg : IsMacroRegular (etaBar B.r) (iterDtW j W s) := hW.2.2 j s hs0
  have hys : ∀ i : Fin m, ‖(L1.get i).2‖ ≤ 1 := by
    intro i
    have hmem : L1.get i ∈ L1 := List.get_mem _ _
    simp only [L1, List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at hmem
    obtain ⟨⟨r, hr⟩, h0⟩ := hmem
    rcases hv r with h | h
    · rw [hr] at h; rw [h] at h0; simp [sDir] at h0
    · rw [← hr]; exact h.2
  have h1 := (iteratedFDeriv ℝ m (iterDtW j W s) X).le_opNorm fun i => (L1.get i).2
  have h2 := hC _ hreg X hX
  have h3 : XnNorm Wt (2 * (m + 2)) (etaBar B.r) (H.ϖ (2 * (m + 2)) (etaBar B.r))
      (iterDtW j W s) ≤ Cb (2 * (m + 2)) j T := hIB _ j T s ⟨hs0, hsT⟩
  calc ‖iteratedFDeriv ℝ m (iterDtW j W s) X fun i => (L1.get i).2‖
      ≤ ‖iteratedFDeriv ℝ m (iterDtW j W s) X‖ * ∏ i, ‖(L1.get i).2‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ m (iterDtW j W s) X‖ * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _)
          fun i _ => hys i) (norm_nonneg _)
    _ ≤ C * Cb (2 * (m + 2)) j T := by
        rw [mul_one]; exact h2.trans (mul_le_mul_of_nonneg_left h3 hC0)

/-- **Uniform bounds of all derivatives** of macro families with the input bounds `C_b`, on
every box. -/
theorem norm_iteratedFDeriv_jointW_le_fpc (Cb : ℕ → ℕ → ℝ → ℝ) (k : ℕ) (T R : ℝ) :
    ∃ M : ℝ, ∀ W, IsMacroFamily (etaBar B.r) W → H.InputBounds Cb W → ∀ p, InBox T R p →
      ‖iteratedFDeriv ℝ k (jointW W) p‖ ≤ M := by
  have hw : ∀ w : Fin k → Unit ⊕ Fin 3, ∃ M : ℝ, ∀ W, IsMacroFamily (etaBar B.r) W →
      H.InputBounds Cb W → ∀ p, InBox T R p →
      ‖iteratedFDeriv ℝ k (jointW W) p fun r => basisFP (w r)‖ ≤ M := by
    intro w
    refine H.norm_iteratedFDeriv_basis_le_fpc Cb _ (fun r => ?_) T R
    rcases w r with u | i
    · left; exact basisFP_inl u
    · right; rw [basisFP_inr]; simp
  choose M hM using hw
  refine ⟨basisConst basisFP ^ k * ∑ w, M w, fun W hW hIB p hp => ?_⟩
  refine (norm_iteratedFDeriv_le_sum_basis basisFP k p).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hM w W hW hIB p hp)
    (pow_nonneg (basisConst_nonneg _) _)

/-- Uniform bounds along any tuple of directions. -/
theorem norm_iteratedFDeriv_apply_jointW_le_fpc (Cb : ℕ → ℕ → ℝ → ℝ) {k : ℕ}
    (v : Fin k → ℝ × Vel 3) (T R : ℝ) :
    ∃ M : ℝ, ∀ W, IsMacroFamily (etaBar B.r) W → H.InputBounds Cb W → ∀ p, InBox T R p →
      ‖iteratedFDeriv ℝ k (jointW W) p v‖ ≤ M := by
  obtain ⟨M, hM⟩ := H.norm_iteratedFDeriv_jointW_le_fpc Cb k T R
  refine ⟨M * ∏ i, ‖v i‖, fun W hW hIB p hp => ?_⟩
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hM W hW hIB p hp)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-! ### The iteration -/

variable {H} {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR Q.γ B.r)} {W1in : MacroField} {Fmin : PhaseFn}
  {Cb : ℕ → ℕ → ℝ → ℝ} {θ : ℝ}

/-- The increments `Dₙ(s, X) = Ŵⁿ⁺¹(s, X) − Ŵⁿ(s, X)`. -/
def FPIter.incr (it : H.FPIter δ hR W1in Fmin Cb θ) (n : ℕ) (p : ℝ × Vel 3) :
    Vel 3 × ℝ × ℝ :=
  jointW (it.W (n + 1)) p - jointW (it.W n) p

/-- `jointW (it.W n)` is smooth. -/
theorem FPIter.contDiff_jointW (it : H.FPIter δ hR W1in Fmin Cb θ) (n : ℕ) :
    ContDiff ℝ ∞ (jointW (it.W n)) := (it.adm n).1.1

/-- `it.incr n` is smooth. -/
theorem FPIter.contDiff_incr (it : H.FPIter δ hR W1in Fmin Cb θ) (n : ℕ) :
    ContDiff ℝ ∞ (it.incr n) := (it.contDiff_jointW (n + 1)).sub (it.contDiff_jointW n)

/-- Uniform bounds of the increments along forward directions (`hunif` of the
interpolation). -/
theorem FPIter.hunif (it : H.FPIter δ hR W1in Fmin Cb θ) {k : ℕ} (v : Fin k → ℝ × Vel 3)
    (_hv : ∀ i, 0 ≤ (v i).1) (T R : ℝ) :
    ∃ M : ℝ, ∀ n p, InBox T R p → ‖iteratedFDeriv ℝ k (it.incr n) p v‖ ≤ M := by
  obtain ⟨M, hM⟩ := H.norm_iteratedFDeriv_apply_jointW_le_fpc Cb v T R
  refine ⟨M + M, fun n p hp => ?_⟩
  have e : iteratedFDeriv ℝ k (it.incr n) p v = iteratedFDeriv ℝ k (jointW (it.W (n + 1))) p v -
      iteratedFDeriv ℝ k (jointW (it.W n)) p v := by
    rw [show it.incr n = jointW (it.W (n + 1)) - jointW (it.W n) from rfl,
      iteratedFDeriv_sub_apply
        ((it.contDiff_jointW (n + 1)).contDiffAt.of_le (by exact_mod_cast le_top))
        ((it.contDiff_jointW n).contDiffAt.of_le (by exact_mod_cast le_top))]
    rfl
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (hM _ (it.adm (n + 1)).1 (it.adm (n + 1)).2.2 p hp)
    (hM _ (it.adm n).1 (it.adm n).2.2 p hp))

/-- **Pointwise decay of the increments** on boxes: `‖Dₙ‖ ≤ c 2⁻ⁿ` (`hbase` of the
interpolation). -/
theorem FPIter.hbase (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (T R : ℝ) :
    ∃ c : ℝ, ∀ n p, InBox T R p → ‖it.incr n p‖ ≤ c * (1 / 2) ^ n := by
  obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_le_XnNorm_mp Wt (K := P.k) (m := 0) (by omega)
    P.etaLow (H.ϖ (2 * P.k) P.etaLow) (H.ϖ_pos _ _) R
  refine ⟨C * δ ^ (2 / 3 : ℝ), fun n p hp => ?_⟩
  obtain ⟨s, X⟩ := p
  obtain ⟨hs0, -, hX⟩ := hp
  have hr : 0 < B.r := lt_trans one_pos B.P.one_lt_r
  have hη : P.etaLow ≤ etaBar B.r := by
    have h1 := P.etaLow_gt
    have h2 : 0 ≤ 4 * omega Q.γ B.r * B.r := by
      have := P.omega_pos; positivity
    linarith
  have hreg : IsMacroRegular P.etaLow (it.W (n + 1) s - it.W n s) :=
    isMacroRegular_mono_bs hη (isMacroRegular_sub_bs ((it.adm (n + 1)).1.2.1 s).1
      ((it.adm n).1.2.1 s).1)
  have h1 := hC _ hreg X hX
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 := it.contr n s hs0
  have hε : (B.atScale Q δ hR).eps Q δ s ≤ δ := by
    show δ * Real.exp (-(omega Q.γ B.r * s)) ≤ δ
    have : Real.exp (-(omega Q.γ B.r * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := P.omega_pos
      nlinarith
    nlinarith
  have hε0 : 0 ≤ (B.atScale Q δ hR).eps Q δ s := (mul_pos hδ (Real.exp_pos _)).le
  have h3 : ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) ≤ δ ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hε0 hε (by norm_num)
  show ‖(it.W (n + 1) s - it.W n s) X‖ ≤ _
  calc ‖(it.W (n + 1) s - it.W n s) X‖
      ≤ C * XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow)
          (it.W (n + 1) s - it.W n s) := h1
    _ ≤ C * ((1 / 2) ^ n * δ ^ (2 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC0
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **Geometric decay of all derivatives of the increments on boxes in `s ≥ 0`.** -/
theorem FPIter.decay (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ)
    (k : ℕ) (T R : ℝ) : ∃ c ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n p, InBox T R p →
      ‖iteratedFDeriv ℝ k (it.incr n) p‖ ≤ c * ρ ^ n :=
  decay_iteratedFDeriv_of_forward basisFP basisFP_fst_nonneg it.contDiff_incr
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (fun T R => it.hbase hk hδ T R)
    (fun k v hv T R => it.hunif v hv T R)
    k T R

/-- **Decay of the time jets of the increments** at `s = 0`, with their `X`-derivatives, on
balls. -/
theorem FPIter.jet_decay (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ)
    (i j : ℕ) (R : ℝ) : ∃ c ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n (X : Vel 3), ‖X‖ ≤ R →
      ‖iteratedFDeriv ℝ i (fun Y => iteratedDeriv j (fun t => it.incr n (t, Y)) 0) X‖ ≤
        c * ρ ^ n := by
  obtain ⟨c, ρ, hρ, hρ1, h⟩ := it.decay hk hδ (i + j) 0 R
  exact ⟨c, ρ, hρ, hρ1, fun n X hX => (norm_iteratedFDeriv_slice_jet_le_fpc
    (it.contDiff_incr n) i j 0 X).trans (h n (0, X) ⟨le_rfl, le_rfl, hX⟩)⟩

end MacroStability

end KineticTheory.Implosion
