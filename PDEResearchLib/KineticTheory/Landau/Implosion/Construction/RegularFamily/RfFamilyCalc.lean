import PDEResearchLib.KineticTheory.Implosion.Calculus.MomentsBridge
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.RegularTime
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Leibniz
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.Interface

/-!
# Regular families: time derivatives and joint derivative bounds

Auxiliary for `rf_FE_family`, `rf_projMicro_family` (`Reformulation.lean`). For a regular family
`G` (`IsRegularFamily η G`, all time derivatives):

* `IsRegularFamily.iterDt` — `∂_s^j G` is again a regular family (with `aug_smT_iterDtF`,
  `rf_pdXV_iterDtF`, `MomentsBridge.lean`);
* `rf_norm_iteratedFDeriv_jtT_le` — the joint derivatives `D^n_{(s,X,V)} G` are bounded for
  `s ∈ [−T, T]`, `X` in a ball, `V ∈ ℝ³` (weighted Sobolev embedding, `IsRegularFamily.locUnif`,
  after writing `D^n G(e_{r₁}, …, e_{rₙ})` as a coordinate partial `∂_s^j ∂^α_X ∂^β_V G`).
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket)
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

/-! ### Time derivatives of regular families -/

-- `aug_smT_iterDtF`, `rf_iterDtF_zero`, `rf_iterDtF_succ`, `rf_pdXV_iterDtF`,
-- `rf_iteratedDeriv_iteratedDeriv` moved to `Implosion/Calculus/MomentsBridge.lean` (same names).

/-- **Time derivatives of a regular family form a regular family.** -/
theorem _root_.KineticTheory.Implosion.IsRegularFamily.iterDt {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (j : ℕ) :
    IsRegularFamily η (iterDtF j G) := by
  refine ⟨aug_smT_iterDtF hG.1 j, fun T α β m k => ?_⟩
  have e : ∀ X V s, iteratedDeriv k (fun τ => pdXV α β (iterDtF j G τ) X V) s =
      iteratedDeriv (k + j) (fun τ => pdXV α β (G τ) X V) s := by
    intro X V s
    have e1 : (fun τ => pdXV α β (iterDtF j G τ) X V) =
        iteratedDeriv j (fun τ => pdXV α β (G τ) X V) :=
      funext fun τ => rf_pdXV_iterDtF hG.1 j α β τ X V
    rw [e1, rf_iteratedDeriv_iteratedDeriv]
  simp_rw [e]
  exact hG.2 T α β m (k + j)

/-- Pointwise bounds for the time derivatives of a regular family, uniformly for `s ∈ [−T, T]`,
`X ∈ B(X₀, r)`, `V ∈ ℝ³`. -/
theorem _root_.KineticTheory.Implosion.IsRegularFamily.locUnif_iter {η : ℝ}
    {G : ℝ → PhaseFn} (hG : IsRegularFamily η G) (j : ℕ) (T : ℝ) (X₀ : Vel 3) (r : ℝ) (m : ℕ)
    (α β : MI) :
    ∃ C, ∀ s ∈ Icc (-T) T, ∀ X ∈ Metric.ball X₀ r, ∀ V,
      bracket V ^ m * |pdXV α β (iterDtF j G s) X V| ≤ C := by
  obtain ⟨C, hC⟩ := (hG.iterDt j).locUnif T X₀ r m α β
  exact ⟨C, fun s hs X hX V => (hC s hs X hX V).1⟩

/-! ### Coordinates of `ℝ × (ℝ³ × ℝ³)` -/

/-- The coordinate directions of `ℝ × (ℝ³ × ℝ³)`: time (`none`) and phase space (`some k`). -/
def rfE : Option PhaseEmbedding.Idx → ℝ × (Vel 3 × Vel 3)
  | none => ((1 : ℝ), (0 : Vel 3 × Vel 3))
  | some k => ((0 : ℝ), PhaseEmbedding.ed k)

/-- The coordinates of a point of `ℝ × (ℝ³ × ℝ³)`. -/
def rfCrd (p : ℝ × (Vel 3 × Vel 3)) : Option PhaseEmbedding.Idx → ℝ
  | none => p.1
  | some k => LeibnizAux.crd p.2 k

/-- `p` expands as the sum `∑ k, rfCrd p k • rfE k`. -/
theorem rf_eq_sum_crd (p : ℝ × (Vel 3 × Vel 3)) : p = ∑ k, rfCrd p k • rfE k := by
  rw [Fintype.sum_option]
  refine Prod.ext ?_ ?_
  · simp [rfCrd, rfE, Prod.fst_sum]
  · simp only [rfCrd, rfE, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
    exact LeibnizAux.eq_sum_crd p.2

/-- The absolute value of `rfCrd p k` is bounded above by the norm of `p`. -/
theorem rf_abs_crd_le (p : ℝ × (Vel 3 × Vel 3)) (k : Option PhaseEmbedding.Idx) :
    |rfCrd p k| ≤ ‖p‖ := by
  cases k with
  | none => exact (Real.norm_eq_abs p.1).symm.le.trans (norm_fst_le p)
  | some k => exact (LeibnizAux.abs_crd_le p.2 k).trans (norm_snd_le p)

/-- The norm of a multilinear form on `ℝ × (ℝ³ × ℝ³)` is bounded by its values on the coordinate
directions. -/
theorem rf_norm_le_sum {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × (Vel 3 × Vel 3)) ℝ) :
    ‖M‖ ≤ ∑ r : Fin n → Option PhaseEmbedding.Idx, |M (fun j => rfE (r j))| := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun j => ∑ k, rfCrd (v j) k • rfE k := funext fun j => rf_eq_sum_crd (v j)
  conv_lhs => rw [hv, M.map_sum]
  simp_rw [M.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
  gcongr
  exact rf_abs_crd_le _ _

/-! ### Joint derivatives as coordinate partials -/

/-- An option-valued list can be permuted so that all its present entries come first and all
occurrences of `none` come last. -/
theorem rf_perm_option {ι : Type*} : ∀ l : List (Option ι), ∃ (l' : List ι) (j : ℕ),
    l.Perm (l'.map some ++ List.replicate j none)
  | [] => ⟨[], 0, by simp⟩
  | none :: l => by
    obtain ⟨l', j, h⟩ := rf_perm_option l
    refine ⟨l', j + 1, ?_⟩
    rw [List.replicate_succ]
    exact (h.cons none).trans List.perm_middle.symm
  | some k :: l => by
    obtain ⟨l', j, h⟩ := rf_perm_option l
    exact ⟨k :: l', j, by simpa using h.cons (some k)⟩

/-- Time directions: `D^j_{e_s} G = ∂_s^j G`. -/
theorem rf_iteratedFDeriv_time {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) (j : ℕ) :
    (fun p => iteratedFDeriv ℝ j (PhaseCalc.jtT F) p (fun _ => ((1 : ℝ), (0 : Vel 3 × Vel 3)))) =
      PhaseCalc.jtT (iterDtF j F) := by
  induction j with
  | zero => rw [rf_iterDtF_zero]; funext p; simp
  | succ j ih =>
    funext p
    have e : (fun _ : Fin (j + 1) => ((1 : ℝ), (0 : Vel 3 × Vel 3))) =
        Fin.cons ((1 : ℝ), (0 : Vel 3 × Vel 3)) (fun _ => ((1 : ℝ), (0 : Vel 3 × Vel 3))) := by
      funext k; exact Fin.cases rfl (fun _ => rfl) k
    rw [e, PDEResLib.iteratedFDeriv_succ_apply_cons
      (ContDiff.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) hF _), ih]
    show fderiv ℝ (PhaseCalc.jtT (iterDtF j F)) p (1, 0) = iterDtF (j + 1) F p.1 p.2.1 p.2.2
    rw [← PhaseCalc.dt_eq_T (aug_smT_iterDtF hF j), rf_iterDtF_succ]

/-- Phase-space directions: `D^m F (τ, X, V)((0, e_{s₁}), …, (0, e_{sₘ})) = ∂^α_X ∂^β_V F`. -/
theorem rf_iteratedFDeriv_space {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) {m : ℕ}
    (s : Fin m → PhaseEmbedding.Idx) :
    ∃ α β : MI, ∀ τ X V, iteratedFDeriv ℝ m (PhaseCalc.jtT F) (τ, (X, V))
      (fun i => ((0 : ℝ), PhaseEmbedding.ed (s i))) = pdXV α β (F τ) X V := by
  have key : ∀ τ X V, iteratedFDeriv ℝ m (PhaseCalc.jtT F) (τ, (X, V))
      (fun i => ((0 : ℝ), PhaseEmbedding.ed (s i))) =
        iteratedFDeriv ℝ m (fun p : Vel 3 × Vel 3 => F τ p.1 p.2) (X, V)
          (fun i => PhaseEmbedding.ed (s i)) := by
    intro τ X V
    have hF' : ContDiff ℝ ∞ fun q => PhaseCalc.jtT F ((τ, 0) + q) :=
      hF.comp (contDiff_const.add contDiff_id)
    have e1 : (fun p : Vel 3 × Vel 3 => F τ p.1 p.2) =
        (fun q => PhaseCalc.jtT F ((τ, 0) + q)) ∘ ContinuousLinearMap.inr ℝ ℝ (Vel 3 × Vel 3) := by
      funext y; simp [PhaseCalc.jtT]
    rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' _ (by exact_mod_cast le_top),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
    simp
  exact ⟨_, _, fun τ X V =>
    (key τ X V).trans (iteratedFDeriv_ed_eq_pdXV (hF.slice τ) s X V)⟩

/-- **A joint derivative along coordinate directions is a coordinate partial**
`∂^α_X ∂^β_V ∂_s^j F`. -/
theorem rf_iteratedFDeriv_jtT_apply {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) {n : ℕ}
    (r : Fin n → Option PhaseEmbedding.Idx) :
    ∃ (j : ℕ) (α β : MI), ∀ τ X V,
      iteratedFDeriv ℝ n (PhaseCalc.jtT F) (τ, (X, V)) (fun k => rfE (r k)) =
        pdXV α β (iterDtF j F τ) X V := by
  obtain ⟨l', j, hp⟩ := rf_perm_option (List.ofFn r)
  obtain ⟨α, β, hαβ⟩ := rf_iteratedFDeriv_space (aug_smT_iterDtF hF j) (fun i => l'.get i)
  refine ⟨j, α, β, fun τ X V => ?_⟩
  have hp' : (List.ofFn fun k => rfE (r k)).Perm (List.ofFn (Fin.append
      (fun i => ((0 : ℝ), PhaseEmbedding.ed (l'.get i)))
      (fun _ : Fin j => ((1 : ℝ), (0 : Vel 3 × Vel 3))))) := by
    rw [List.ofFn_fin_append, List.ofFn_const]
    have h1 : List.ofFn (fun i => ((0 : ℝ), PhaseEmbedding.ed (l'.get i))) =
        l'.map fun k => ((0 : ℝ), PhaseEmbedding.ed k) := by
      conv_rhs => rw [← List.ofFn_get l']
      rw [List.map_ofFn]; rfl
    have h2 : List.ofFn (fun k => rfE (r k)) = (List.ofFn r).map rfE := by
      rw [List.map_ofFn]; rfl
    rw [h1, h2]
    have h3 := hp.map rfE
    rw [List.map_append, List.map_map, List.map_replicate] at h3
    exact h3
  rw [PDEResLib.iteratedFDeriv_eq_of_perm ((ContDiff.contDiffAt hF).of_le (mod_cast le_top)) hp',
    ← PDEResLib.iteratedFDeriv_iteratedFDeriv_apply
      ((ContDiff.contDiffAt hF).of_le (mod_cast le_top))]
  rw [rf_iteratedFDeriv_time hF j]
  exact hαβ τ X V

/-- **Bounded joint derivatives**: for a regular family `G`, `‖Dⁿ_{(s,X,V)} G‖` is bounded for
`s ∈ [−T, T]`, `X ∈ B(X₀, r)`, `V ∈ ℝ³`. -/
theorem rf_norm_iteratedFDeriv_jtT_le {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (n : ℕ) (T : ℝ) (X₀ : Vel 3) (r : ℝ) :
    ∃ C, ∀ τ ∈ Icc (-T) T, ∀ X ∈ Metric.ball X₀ r, ∀ V,
      ‖iteratedFDeriv ℝ n (PhaseCalc.jtT G) (τ, (X, V))‖ ≤ C := by
  have hr : ∀ r' : Fin n → Option PhaseEmbedding.Idx, ∃ C, ∀ τ ∈ Icc (-T) T,
      ∀ X ∈ Metric.ball X₀ r, ∀ V,
        |iteratedFDeriv ℝ n (PhaseCalc.jtT G) (τ, (X, V)) (fun k => rfE (r' k))| ≤ C := by
    intro r'
    obtain ⟨j, α, β, h⟩ := rf_iteratedFDeriv_jtT_apply hG.1 r'
    obtain ⟨C, hC⟩ := hG.locUnif_iter j T X₀ r 0 α β
    exact ⟨C, fun τ hτ X hX V => by
      rw [h]; simpa using hC τ hτ X hX V⟩
  choose C hC using hr
  exact ⟨∑ r', C r', fun τ hτ X hX V =>
    (rf_norm_le_sum _).trans (Finset.sum_le_sum fun r' _ => hC r' τ hτ X hX V)⟩

end KineticTheory.Landau.Implosion

end
