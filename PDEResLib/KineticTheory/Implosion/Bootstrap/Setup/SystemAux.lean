import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.Interface
import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.RegularFM
import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.ResidualMicro
import PDEResLib.KineticTheory.Implosion.MicroLinear.ErrorForcing

/-!
# Nonlinear stability: `F_M`, `F_E` and the moment identities (BCGJVY §9.1)

Part of `KineticTheory/Implosion/Bootstrap.lean`. Auxiliary results for §9.1: Schwartz and
smoothness properties of the basis and of `F_M`, the coordinates `feOf`, `P_M`/`P_m`/`F_E` of
`g + F_M(W)`, Lemma 6.2 for families (`projMicro_residual_bs`), conservation
(`pairV_nonlinSym_bs`), `E_ρ = E_P` (`FE_errorTerm_bs`), additivity of `L_{E,s}`
(`LEs_add_bs`), and the scalar Grönwall/bootstrap lemmas.
-/

open MeasureTheory Real Set Finset Metric
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos continuous_bracket)

/-! ### Auxiliary results for §9.1: `F_M`, `F_E` and the moment identities -/

section SystemAux

namespace Background
variable (B : Background)

/-- `Φᵢ` is smooth in `(s, X, V)`. -/
theorem contDiff_basis_bs (i : Fin 5) :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.basis i p.1 p.2.1 p.2.2) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Vring p.1 p.2.1 p.2.2) := by
    unfold Vring
    exact (B.contDiff_Cs3.inv fun p => (B.Cs_pos _ _).ne').smul
      (contDiff_snd.snd.sub (B.contDiff_Ubar.comp contDiff_snd.fst))
  exact ((FMAux.contDiff_refPoly i).comp hV).mul B.contDiff_sqrtM1

/-- The hydrodynamic fields (3.8b) of `Σᵢ eᵢ Φᵢ` (cf. `FE_eq_coords`). -/
def feOf (e : Fin 5 → ℝ) : Vel 3 × ℝ × ℝ :=
  ((e 1 / √kappa) • EuclideanSpace.single 0 (1 : ℝ) +
      (e 2 / √kappa) • EuclideanSpace.single 1 (1 : ℝ) +
      (e 3 / √kappa) • EuclideanSpace.single 2 (1 : ℝ),
    (√6 * e 4 + 3 * e 0) / (3 * kappa),
    e 0 - (√6 * e 4 + 3 * e 0) / (3 * kappa))

/-- `feOf` is additive. -/
theorem feOf_sub (e e' : Fin 5 → ℝ) : feOf (e - e') = feOf e - feOf e' := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [feOf, Pi.sub_apply, Prod.fst_sub, sub_div, sub_smul]; abel
  · simp only [feOf, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub]; ring
  · simp only [feOf, Pi.sub_apply, Prod.snd_sub]; ring

/-- `feOf` is injective. -/
theorem eq_zero_of_feOf_eq_zero {e : Fin 5 → ℝ} (h : feOf e = 0) : e = 0 := by
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : √6 ≠ 0 := by positivity
  have hκ : kappa ≠ 0 := by unfold kappa; norm_num
  have h1 := congrArg (fun x : Vel 3 × ℝ × ℝ => x.1 0) h
  have h2 := congrArg (fun x : Vel 3 × ℝ × ℝ => x.1 1) h
  have h3 := congrArg (fun x : Vel 3 × ℝ × ℝ => x.1 2) h
  have h4 := congrArg (fun x : Vel 3 × ℝ × ℝ => x.2.1) h
  have h5 := congrArg (fun x : Vel 3 × ℝ × ℝ => x.2.2) h
  simp only [feOf, Prod.fst_zero, Prod.snd_zero] at h4 h5
  simp [feOf, hk] at h1 h2 h3
  have e0 : e 0 = 0 := by rw [h4, sub_zero] at h5; exact h5
  have e4 : e 4 = 0 := by
    rw [e0, mul_zero, add_zero, div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · exact (mul_eq_zero.1 h4).resolve_left h6
    · norm_num [kappa] at h4
  funext i; fin_cases i <;> simp [e0, e4, h1, h2, h3]

/-- `(Σᵢ eᵢΦᵢ) Φⱼ ∈ L¹`. -/
theorem integrable_sum_basis_mul_bs (s : ℝ) (X : Vel 3) (e : Fin 5 → ℝ) (j : Fin 5) :
    Integrable (fun V => (∑ i, e i * B.basis i s X V) * B.basis j s X V) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => (B.integrable_basis_mul i j s X).const_mul (e i)

/-- `F_E(g)(X) = feOf e` when `g(X, ·) = Σᵢ eᵢ Φᵢ`. -/
theorem FE_eq_feOf_bs {s : ℝ} {g : PhaseFn} {X : Vel 3} {e : Fin 5 → ℝ}
    (hg : ∀ V, g X V = ∑ i, e i * B.basis i s X V) : B.FE s g X = feOf e := by
  have hgX : g X = fun V => ∑ i, e i * B.basis i s X V := funext hg
  have hint : ∀ j, Integrable (fun V => g X V * B.basis j s X V) := fun j => by
    rw [hgX]; exact B.integrable_sum_basis_mul_bs s X e j
  rw [B.FE_eq_coords s g X hint]
  simp only [hgX, pairV_sum_basis]
  rfl

/-- `F_E ∘ F_M = Id` in coordinates. -/
theorem feOf_fmCoef_bs (v : Vel 3 × ℝ × ℝ) : feOf (fmCoef v) = v := by
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : √6 ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;> simp [feOf, fmCoef, hk]
  · simp only [feOf, fmCoef, Matrix.cons_val]; unfold kappa; field_simp; ring
  · simp only [feOf, fmCoef, Matrix.cons_val]; unfold kappa; field_simp; ring

/-- If `P_m g(X, ·)` is macroscopic, so is `g(X, ·)`. -/
theorem exists_eq_sum_of_projMicro_bs {s : ℝ} {g : PhaseFn} {X : Vel 3} {c : Fin 5 → ℝ}
    (hc : ∀ V, B.projMicro s g X V = ∑ i, c i * B.basis i s X V) :
    ∃ d : Fin 5 → ℝ, ∀ V, g X V = ∑ i, d i * B.basis i s X V := by
  refine ⟨fun i => c i + pairV (g X) (B.basis i s X), fun V => ?_⟩
  have := hc V
  simp only [projMicro, projMacro] at this
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

/-- `P_M(g + F_M(w)) = F_M(w)` for micro Schwartz `g`. -/
theorem projMacro_add_FM_bs {s : ℝ} {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X))
    (hm : B.projMicro s g = g) (w : MacroField) :
    B.projMacro s (fun Y U => g Y U + B.FM s w Y U) = B.FM s w := by
  funext X V
  have hp : ∀ j, pairV (fun U => g X U + B.FM s w X U) (B.basis j s X) =
      fmCoef (w X) j := by
    intro j
    have := integral_add (B.integrable_mul_basis_of_schwartz (hg X) j s X)
      (B.integrable_FM_mul s w X j)
    simp only [pairV, add_mul] at this ⊢
    rw [this, ← pairV, ← pairV, B.pairV_micro_zero hm, pairV_FM, zero_add]
  unfold projMacro
  simp only [hp]
  rw [FM_eq_sum]

/-- `P_m(g + F_M(w)) = g` for micro Schwartz `g`. -/
theorem projMicro_add_FM_bs {s : ℝ} {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X))
    (hm : B.projMicro s g = g) (w : MacroField) :
    B.projMicro s (fun Y U => g Y U + B.FM s w Y U) = g := by
  funext X V
  simp only [projMicro, B.projMacro_add_FM_bs hg hm w]
  ring

/-- `F_E` in the coordinates `⟨g, Φⱼ⟩` (`FE_eq_coords`). -/
theorem FE_eq_feOf_pair_bs {s : ℝ} {g : PhaseFn} {X : Vel 3}
    (hg : ∀ j, Integrable (fun V => g X V * B.basis j s X V)) :
    B.FE s g X = feOf (fun j => pairV (g X) (B.basis j s X)) := by
  rw [B.FE_eq_coords s g X hg]; rfl

private theorem feOf_add (f g : Fin 5 → ℝ) : feOf (f + g) = feOf f + feOf g := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [feOf, Pi.add_apply, Prod.fst_add, add_div, add_smul]; abel
  · simp only [feOf, Pi.add_apply, Prod.snd_add, Prod.fst_add]; ring
  · simp only [feOf, Pi.add_apply, Prod.snd_add]; ring

/-- `F_E` is additive on Schwartz functions. -/
theorem FE_add_bs (s : ℝ) {f g : PhaseFn} (hf : ∀ X, IsSchwartzFn (f X))
    (hg : ∀ X, IsSchwartzFn (g X)) :
    B.FE s (fun X V => f X V + g X V) = B.FE s f + B.FE s g := by
  funext X
  have hfi (j : Fin 5) : Integrable (fun V => f X V * B.basis j s X V) :=
    B.integrable_mul_basis_of_schwartz (hf X) j s X
  have hgi (j : Fin 5) : Integrable (fun V => g X V * B.basis j s X V) :=
    B.integrable_mul_basis_of_schwartz (hg X) j s X
  have hsum : ∀ j, Integrable (fun V => (fun X V => f X V + g X V) X V * B.basis j s X V) :=
    fun j => ((hfi j).add (hgi j)).congr (Filter.Eventually.of_forall fun V => by
      simp [add_mul])
  have hp : ∀ j, pairV ((fun X V => f X V + g X V) X) (B.basis j s X) =
      pairV (f X) (B.basis j s X) + pairV (g X) (B.basis j s X) := fun j => by
    unfold pairV; simp only [add_mul]; exact integral_add (hfi j) (hgi j)
  have hf' := B.FE_eq_feOf_pair_bs (g := f) (s := s) (X := X) hfi
  have hg' := B.FE_eq_feOf_pair_bs (g := g) (s := s) (X := X) hgi
  have hfg := B.FE_eq_feOf_pair_bs (g := fun X V => f X V + g X V) (s := s) (X := X) hsum
  rw [Pi.add_apply, hfg, hf', hg', ← feOf_add]
  exact congrArg feOf (funext hp)

/-- `F_E` of a micro Schwartz function vanishes. -/
theorem FE_eq_zero_of_micro_bs (s : ℝ) {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X))
    (hm : B.projMicro s g = g) : B.FE s g = 0 := by
  have h1 := B.FE_FM s (B.FE s g)
  rw [B.FM_FE s hg, B.projMacro_eq_zero_of_micro hm] at h1
  rw [← h1]
  funext X
  simp [FE]

/-- The coordinates `cᵢ` of (3.13) are linear, hence commute with `d/ds`. -/
theorem hasDerivAt_fmCoef_bs {f : ℝ → Vel 3 × ℝ × ℝ} {f' : Vel 3 × ℝ × ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (i : Fin 5) :
    HasDerivAt (fun τ => fmCoef (f τ) i) (fmCoef f' i) s := by
  have h1 : HasDerivAt (fun τ => (f τ).1) f'.1 s :=
    (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hf
  have h2 : HasDerivAt (fun τ => (f τ).2) f'.2 s :=
    (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hf
  have hP : HasDerivAt (fun τ => (f τ).2.1) f'.2.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have hB : HasDerivAt (fun τ => (f τ).2.2) f'.2.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have hU : ∀ j : Fin 3, HasDerivAt (fun τ => (f τ).1 j) (f'.1 j) s := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s h1
  fin_cases i
  · exact hP.add hB
  · exact (hU 0).const_mul _
  · exact (hU 1).const_mul _
  · exact (hU 2).const_mul _
  · exact (((hP.const_mul 2).sub (hB.const_mul 3)).div_const _)

/-- `Φᵢ` is differentiable in `s`. -/
theorem differentiableAt_basis_time_bs (i : Fin 5) (s : ℝ) (X V : Vel 3) :
    DifferentiableAt ℝ (fun τ => B.basis i τ X V) s := by
  have hd := ((B.contDiff_basis_bs i).differentiable (by simp) (s, X, V)).hasFDerivAt
  have hl : HasDerivAt (fun τ : ℝ => (τ, X, V)) ((1 : ℝ), (0 : Vel 3 × Vel 3)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const _ _)
  exact (hd.comp_hasDerivAt s hl).differentiableAt

/-- `∂_τ[F_M(W(τ)) − F_M(W(s))]` at `τ = s` is `F_M(∂_s W)`. -/
theorem hasDerivAt_FM_sub_bs {W : ℝ → MacroField} {v : Vel 3 × ℝ × ℝ} {s : ℝ} {X : Vel 3}
    (hW : HasDerivAt (fun τ => W τ X) v s) (V : Vel 3) :
    HasDerivAt (fun τ => B.FM τ (W τ) X V - B.FM τ (W s) X V)
      (∑ i, fmCoef v i * B.basis i s X V) s := by
  have e : (fun τ => B.FM τ (W τ) X V - B.FM τ (W s) X V) =
      fun τ => ∑ i, (fmCoef (W τ X) i - fmCoef (W s X) i) * B.basis i τ X V := by
    funext τ; simp only [FM_eq_sum, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasDerivAt_fmCoef_bs hW i).sub_const (fmCoef (W s X) i)).mul
      (B.differentiableAt_basis_time_bs i s X V).hasDerivAt
  exact this.congr_deriv (by simp)

/-- **Regularity of `F̃_m + F_M(w)`** for a fixed macro field `w`: `F_M(w) = Σᵢ cᵢ(w)Φᵢ` with
`Φᵢ` Gaussian in `V̊`; on every window `τ ∈ [−T, T]` (negative times included) `C̄_τ` is bounded
above and below and `|∂_τ^j ∂^α_X ∂^β_V Φᵢ| ≲_T ⟨X⟩^{−|α|} e^{−a|V − Ū|²}`
(`SymCalcT.basis_time_bound`, the symbol calculus on the window), so `τ ↦ F_M(w)` is regular
(`isRegularFamily_FM_rf`), and sums of regular families are regular (`IsRegularFamily.add_rf`). -/
theorem isRegularFamily_add_FM_bs {η : ℝ} {Fm : ℝ → PhaseFn} (hFm : IsRegularFamily η Fm)
    {w : MacroField} (hw : IsMacroRegular η w) :
    IsRegularFamily η (fun τ Y U => Fm τ Y U + B.FM τ w Y U) :=
  hFm.add_rf (B.isRegularFamily_FM_rf hw)

/-- **BCGJVY Lemma 6.2 as an identity, modulo the macroscopic subspace** (the computation in
the proof of Lemma 6.2 with Lemma C.10 (1)). For `F̃ = F̃_m + F_M(W)` with `F̃_m` a regular family
and `W` smooth, the micro part of the residual of (2.23b) is
`∂_s P_m F̃ − [L_mic P_m F̃ − P_m[(V·∇_X + 2d_M + d̃_M) P_M F̃] + ε_s⁻¹N(F̃, F̃) −
P_m[M₁^{−1/2}E_M]]`
up to an element `Σᵢ cᵢΦᵢ` of the macroscopic subspace. Proof (`projMicro_residual_rm`):
`L_M Φᵢ = 0` (`linColl_sub_macro_lb`, from `CollisionOperator.coercive` and `conservation`),
`A'Φᵢ − (d_M + d̃_M + (3/2)c̄_v)Φᵢ ∈ span{Φⱼ}` (`basis_ss_span_bt`), and the moments
`⟨F̃, Φᵢ⟩_V` are differentiable in `s` (`hasDerivAt_moment_time`, time-uniform bounds of regular
families) and `X` (`FMAux.LDX_mul`). Stated modulo the macroscopic subspace, the identity does not
depend on the coefficient of `d_M` in the `P_M`-term of `L_mic` (6.7a); `hs` is not needed. -/
theorem projMicro_residual_bs (Q : CollisionOperator) {η ε₀ : ℝ} {Fm : ℝ → PhaseFn}
    {W : ℝ → MacroField} (hFm : IsRegularFamily η Fm)
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2)) {s : ℝ} (hs : 0 < s) (X : Vel 3) :
    ∃ c : Fin 5 → ℝ, ∀ V,
      B.projMicro s (B.residual Q ε₀ (fun τ Y U => Fm τ Y U + B.FM τ (W τ) Y U) s) X V =
        deriv (fun τ => B.projMicro τ (fun Y U => Fm τ Y U + B.FM τ (W τ) Y U) X V) s -
          (B.Lmic Q ε₀ s (B.projMicro s (fun Y U => Fm s Y U + B.FM s (W s) Y U)) X V -
            B.macroForcing s (B.projMacro s (fun Y U => Fm s Y U + B.FM s (W s) Y U)) X V +
            (B.eps Q ε₀ s)⁻¹ * B.nonlinColl Q s (fun Y U => Fm s Y U + B.FM s (W s) Y U)
              (fun Y U => Fm s Y U + B.FM s (W s) Y U) X V -
            B.errorForcing s X V) +
        ∑ i, c i * B.basis i s X V :=
  B.projMicro_residual_rm Q (ε₀ := ε₀) hFm hW rfl s X

/-- `pᵢ(V̊)` is a collision invariant (affine in `V` plus a multiple of `|V|²`). -/
theorem isCollisionInvariant_refPoly_Vring_bs (s : ℝ) (X : Vel 3) (j : Fin 5) :
    IsCollisionInvariant (fun V => refPoly j (B.Vring s X V)) := by
  set c := (B.Cs s X)⁻¹
  set U := B.Ubar X
  have hV : ∀ V, B.Vring s X V = c • (V - U) := fun V => rfl
  have hco : ∀ (i : Fin 3) (V : Vel 3), (c • (V - U)) i =
      -(c * U i) + ⟪c • EuclideanSpace.single i (1 : ℝ), V⟫ := by
    intro i V
    simp [inner_smul_left, EuclideanSpace.inner_single_left, mul_sub]; ring
  fin_cases j
  · exact ⟨1, 0, 0, fun V => by simp [refPoly]⟩
  · refine ⟨-(√kappa * (c * U 0)), √kappa • c • EuclideanSpace.single 0 (1 : ℝ), 0,
      fun V => ?_⟩
    simp only [refPoly, hV, hco, inner_smul_left]; simp; ring
  · refine ⟨-(√kappa * (c * U 1)), √kappa • c • EuclideanSpace.single 1 (1 : ℝ), 0,
      fun V => ?_⟩
    simp only [refPoly, hV, hco, inner_smul_left]; simp; ring
  · refine ⟨-(√kappa * (c * U 2)), √kappa • c • EuclideanSpace.single 2 (1 : ℝ), 0,
      fun V => ?_⟩
    simp only [refPoly, hV, hco, inner_smul_left]; simp; ring
  · refine ⟨(kappa * c ^ 2 * ‖U‖ ^ 2 - 3) / √6, (-(2 * kappa * c ^ 2 / √6)) • U,
      kappa * c ^ 2 / √6, fun V => ?_⟩
    simp only [refPoly, hV, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
      inner_smul_left, real_inner_comm U V]
    simp only [RCLike.conj_to_real]
    ring

/-- `feOf` is linear. -/
theorem feOf_lin_bs (a b c d : Fin 5 → ℝ) (t : ℝ) :
    feOf (fun j => a j + b j - c j - t * d j) = feOf a + feOf b - feOf c - t • feOf d := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [feOf, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, add_div, sub_div, mul_div_assoc,
      add_smul, sub_smul, smul_add, smul_smul]
    module
  · simp only [feOf, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.fst_add, Prod.fst_sub,
      Prod.smul_fst, smul_eq_mul]; ring
  · simp only [feOf, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring

/-- `N(f, g) + N(g, f)` paired with `Φⱼ` vanishes (conservation), and is integrable. -/
theorem pairV_nonlinSym_bs (Q : CollisionOperator) (s : ℝ) {f g : PhaseFn} (X : Vel 3)
    (hf : IsSchwartzFn (f X)) (hg : IsSchwartzFn (g X)) (j : Fin 5) :
    Integrable (fun V => (B.nonlinColl Q s f g X V + B.nonlinColl Q s g f X V) *
      B.basis j s X V) ∧
    pairV (fun V => B.nonlinColl Q s f g X V + B.nonlinColl Q s g f X V) (B.basis j s X) = 0 := by
  set a := fun W => √(B.M1 s X W) * f X W
  set b := fun W => √(B.M1 s X W) * g X W
  have ha : IsSchwartzFn a := B.isSchwartzFn_sqrtM1_mul s X hf
  have hb : IsSchwartzFn b := B.isSchwartzFn_sqrtM1_mul s X hg
  have hqS : IsSchwartzFn (fun V => Q.Q a b V + Q.Q b a V) := by
    obtain ⟨φ, hφ⟩ := Q.schwartz ha hb; obtain ⟨ψ, hψ⟩ := Q.schwartz hb ha
    exact ⟨φ + ψ, by funext V; simp [hφ, hψ]⟩
  have hinv := B.isCollisionInvariant_refPoly_Vring_bs s X j
  have e : ∀ V, (B.nonlinColl Q s f g X V + B.nonlinColl Q s g f X V) * B.basis j s X V =
      (Q.Q a b V + Q.Q b a V) * refPoly j (B.Vring s X V) := by
    intro V
    have hq : √(B.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
    simp only [nonlinColl, basis, a, b]
    field_simp
  refine ⟨?_, ?_⟩
  · simp_rw [e]; exact integrable_schwartz_mul_inv_lb hqS hinv
  · unfold pairV; simp_rw [e]; exact Q.conservation ha hb _ hinv

/-- **`F_E(M₁^{−1/2} E_M) = (C̄_s³E_U, C̄_s³E_P, 0)`** (the moments of the profile error; the
last component vanishes by `E_ρ = E_P`, (A.3)). -/
theorem FE_errorTerm_bs (s : ℝ) (X : Vel 3) :
    B.FE s (fun Y U => (√(B.M1 s Y U))⁻¹ * B.errorM s Y U) X = B.errorMacro s X := by
  have hC := B.Cs_pos s X
  set C := B.Cs s X
  have hq : ∀ V, √(B.M1 s X V) ≠ 0 := fun V => (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
  have hnV : ∀ V, ‖B.Vring s X V‖ ^ 2 = C⁻¹ ^ 2 * ‖V - B.Ubar X‖ ^ 2 := fun V => by
    rw [Vring, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hC), mul_pow]
  have i0 : Integrable (fun V => B.errorM s X V) := by
    simpa using B.integrable_errorM_mul_ml s X (φ := fun _ => 1) (PolyGrowth.const 1)
  have i2 : Integrable (fun V => B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3)) :=
    B.integrable_errorM_mul_ml s X (by
      have h : PolyGrowth (fun V : Vel 3 => ‖V - B.Ubar X‖ ^ 2 * 3⁻¹) := by poly_growth
      simpa only [div_eq_mul_inv] using h)
  have hU : ∫ V, B.errorM s X V • (V - B.Ubar X) = C ^ 4 • B.errorU s X := by
    rw [errorU, smul_smul, ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow, one_smul]
  have hP : ∫ V, B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3) = C ^ 5 * B.errorP s X := by
    rw [errorP, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow, one_mul]
  have hR : ∫ V, B.errorM s X V = C ^ 3 * B.errorRho s X := by
    rw [errorRho, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow, one_mul]
  have hc2 : ∀ V, √(B.M1 s X V) * ((√(B.M1 s X V))⁻¹ * B.errorM s X V) * (‖B.Vring s X V‖ ^ 2 / 3)
      = C⁻¹ ^ 2 * (B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3)) := fun V => by
    rw [mul_inv_cancel_left₀ (hq V), hnV]; ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ∫ V, (√(B.M1 s X V) * ((√(B.M1 s X V))⁻¹ * B.errorM s X V)) • B.Vring s X V = _
    have e : ∀ V, (√(B.M1 s X V) * ((√(B.M1 s X V))⁻¹ * B.errorM s X V)) • B.Vring s X V =
        C⁻¹ • (B.errorM s X V • (V - B.Ubar X)) := fun V => by
      rw [mul_inv_cancel_left₀ (hq V), Vring, smul_comm]
    simp_rw [e]
    rw [integral_smul, hU, smul_smul, errorMacro]
    congr 1; field_simp; rfl
  · show ∫ V, √(B.M1 s X V) * ((√(B.M1 s X V))⁻¹ * B.errorM s X V) *
      (‖B.Vring s X V‖ ^ 2 / 3) = _
    simp_rw [hc2]
    rw [integral_const_mul, hP, errorMacro]
    field_simp; rw [mul_comm]
  · show ∫ V, √(B.M1 s X V) * ((√(B.M1 s X V))⁻¹ * B.errorM s X V) *
      (1 - ‖B.Vring s X V‖ ^ 2 / 3) = _
    have e : ∀ V, √(B.M1 s X V) * ((√(B.M1 s X V))⁻¹ * B.errorM s X V) *
        (1 - ‖B.Vring s X V‖ ^ 2 / 3) =
        B.errorM s X V - C⁻¹ ^ 2 * (B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3)) := fun V => by
      rw [mul_inv_cancel_left₀ (hq V), hnV]; ring
    simp_rw [e]
    rw [integral_sub i0 (i2.const_mul _), integral_const_mul, hP, hR,
      (B.errorRho_eq s X).1, errorMacro]
    field_simp; ring

/-- `M₁^{−1/2} E_M Φⱼ = E_M pⱼ(V̊)` is integrable. -/
theorem integrable_errorTerm_basis_bs (s : ℝ) (X : Vel 3) (j : Fin 5) :
    Integrable (fun V => (√(B.M1 s X V))⁻¹ * B.errorM s X V * B.basis j s X V) := by
  obtain ⟨a, b, c, hψ⟩ := B.isCollisionInvariant_refPoly_Vring_bs s X j
  have hφ : PolyGrowth (fun V : Vel 3 => a + ⟪b, V⟫ + c * ‖V‖ ^ 2) := by poly_growth
  refine (B.integrable_errorM_mul_ml s X hφ).congr (Filter.Eventually.of_forall fun V => ?_)
  have hq : √(B.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
  simp only [basis]
  rw [← hψ V]
  field_simp

/-- **The residual of `τ ↦ F_M(w)` is affine-quadratic in `w`**: the residual of (2.23b) at
`F̃ = F_M(w₁ + w₂)` is the sum of those at `F_M(w₁)`, `F_M(w₂)`, minus the constant
`M₁^{−1/2}E_M` and the cross terms `ε_s⁻¹(N(F_M w₁, F_M w₂) + N(F_M w₂, F_M w₁))`. -/
theorem residual_FM_add_bs (Q : CollisionOperator) (ε₀ : ℝ) {w₁ w₂ : MacroField}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) (s : ℝ) (X V : Vel 3) :
    B.residual Q ε₀ (fun τ Y U => B.FM τ (w₁ + w₂) Y U) s X V =
      B.residual Q ε₀ (fun τ Y U => B.FM τ w₁ Y U) s X V +
        B.residual Q ε₀ (fun τ Y U => B.FM τ w₂ Y U) s X V -
        (√(B.M1 s X V))⁻¹ * B.errorM s X V -
        (B.eps Q ε₀ s)⁻¹ * (B.nonlinColl Q s (B.FM s w₁) (B.FM s w₂) X V +
          B.nonlinColl Q s (B.FM s w₂) (B.FM s w₁) X V) := by
  have hadd : ∀ τ, B.FM τ (w₁ + w₂) = fun Y U => B.FM τ w₁ Y U + B.FM τ w₂ Y U := by
    intro τ; funext Y U
    simp only [FM, Pi.add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
  have hS : ∀ w : MacroField, ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.FM p.1 w p.2.1 p.2.2) := fun w hw =>
    B.contDiff_FM_rm (W := fun _ => w) (hw.comp contDiff_snd)
  have dτ : ∀ w : MacroField, ContDiff ℝ ∞ w →
      DifferentiableAt ℝ (fun τ => B.FM τ w X V) s := fun w hw =>
    (((hS w hw).comp (contDiff_id.prodMk (contDiff_const (c := (X, V))))).differentiable
      (by simp)) s
  have dY : ∀ w : MacroField, ContDiff ℝ ∞ w →
      DifferentiableAt ℝ (fun Y => B.FM s w Y V) X := fun w hw =>
    (((hS w hw).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp)) X
  have dV : ∀ w : MacroField, ContDiff ℝ ∞ w →
      DifferentiableAt ℝ (fun U => B.FM s w X U) V := fun w hw =>
    (((hS w hw).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by simp)) V
  have hM := B.isSchwartzFn_M s X
  have hu₁ := B.isSchwartzFn_sqrtM1_mul s X (B.isSchwartzFn_FM_rm s w₁ X)
  have hu₂ := B.isSchwartzFn_sqrtM1_mul s X (B.isSchwartzFn_FM_rm s w₂ X)
  have hu₁₂ : IsSchwartzFn ((fun W => √(B.M1 s X W) * B.FM s w₁ X W) +
      fun W => √(B.M1 s X W) * B.FM s w₂ X W) := by
    obtain ⟨φ, hφ⟩ := hu₁; obtain ⟨ψ, hψ⟩ := hu₂
    exact ⟨φ + ψ, by rw [← hφ, ← hψ]; rfl⟩
  have eu : (fun W => √(B.M1 s X W) * (B.FM s w₁ X W + B.FM s w₂ X W)) =
      (fun W => √(B.M1 s X W) * B.FM s w₁ X W) + fun W => √(B.M1 s X W) * B.FM s w₂ X W := by
    funext W; simp only [Pi.add_apply]; ring
  simp only [residual, transport, linColl, nonlinColl, hadd]
  rw [deriv_fun_add (dτ w₁ h₁) (dτ w₂ h₂), fderiv_fun_add (dY w₁ h₁) (dY w₂ h₂),
    fderiv_fun_add (dV w₁ h₁) (dV w₂ h₂), eu, Q.add_right hM hu₁ hu₂, Q.add_left hu₁ hu₂ hM,
    Q.add_left hu₁ hu₂ hu₁₂, Q.add_right hu₁ hu₁ hu₂, Q.add_right hu₂ hu₁ hu₂]
  simp only [Pi.add_apply, add_apply]
  ring

/-- The residual of `τ ↦ F_M(w)` times `Φⱼ` is integrable in `V`. -/
theorem integrable_residual_FM_basis_bs (Q : CollisionOperator) (ε₀ : ℝ) {w : MacroField}
    (hw : ContDiff ℝ ∞ w) (s : ℝ) (X : Vel 3) (j : Fin 5) :
    Integrable (fun V => B.residual Q ε₀ (fun τ Y U => B.FM τ w Y U) s X V *
      B.basis j s X V) := by
  have hM := B.isSchwartzFn_M s X
  have hu := B.isSchwartzFn_sqrtM1_mul s X (B.isSchwartzFn_FM_rm s w X)
  have hinv := B.isCollisionInvariant_refPoly_Vring_bs s X j
  have hS : ∀ {f g : Vel 3 → ℝ}, IsSchwartzFn f → IsSchwartzFn g →
      IsSchwartzFn (fun V => Q.Q f g V + Q.Q g f V) := fun hf hg => by
    obtain ⟨φ, hφ⟩ := Q.schwartz hf hg; obtain ⟨ψ, hψ⟩ := Q.schwartz hg hf
    exact ⟨φ + ψ, by funext V; simp [hφ, hψ]⟩
  have iL : Integrable (fun V => (B.linColl Q s (B.FM s w) X V +
      B.nonlinColl Q s (B.FM s w) (B.FM s w) X V) * B.basis j s X V) := by
    have i1 := integrable_schwartz_mul_inv_lb (hS hM hu) hinv
    have i2 := integrable_schwartz_mul_inv_lb (Q.schwartz hu hu) hinv
    refine (i1.add i2).congr (Filter.Eventually.of_forall fun V => ?_)
    have hq : √(B.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
    simp only [linColl, nonlinColl, basis, Pi.add_apply]
    field_simp
  have iT := B.integrable_transportPart_FM_basis_aux_bs hw s X j
  have iE := B.integrable_errorTerm_basis_bs s X j
  refine ((iT.sub (iL.const_mul (B.eps Q ε₀ s)⁻¹)).add iE).congr
    (Filter.Eventually.of_forall fun V => ?_)
  simp only [residual, Pi.add_apply, Pi.sub_apply]
  ring

/-- Sums of macro-regular fields are macro-regular. -/
theorem isMacroRegular_add_bs {η : ℝ} {W W' : MacroField} (hW : IsMacroRegular η W)
    (hW' : IsMacroRegular η W') : IsMacroRegular η (W + W') := by
  refine ⟨hW.1.add hW'.1, fun n => ?_⟩
  have cj : Continuous fun X : Vel 3 => bracket X ^ (η + 2 * (n : ℝ)) :=
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have hm : Measurable fun X : Vel 3 => ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n W X‖ ^ 2) :=
    (cj.mul ((hW.1.continuous_iteratedFDeriv (mod_cast le_top)).norm.pow 2)).measurable
      |>.ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n (W + W') X‖ ^ 2)
      ≤ ∫⁻ X, (2 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
          2 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W' X‖ ^ 2)) := by
        refine lintegral_mono fun X => ?_
        have hj := Real.rpow_nonneg (bracket_pos X).le (η + 2 * (n : ℝ))
        rw [iteratedFDeriv_add_apply (hW.1.contDiffAt.of_le (mod_cast le_top))
          (hW'.1.contDiffAt.of_le (mod_cast le_top))]
        set a := ‖iteratedFDeriv ℝ n W X‖
        set b := ‖iteratedFDeriv ℝ n W' X‖
        have h1 := norm_add_le (iteratedFDeriv ℝ n W X) (iteratedFDeriv ℝ n W' X)
        have h2 : ‖iteratedFDeriv ℝ n W X + iteratedFDeriv ℝ n W' X‖ ^ 2 ≤
            2 * a ^ 2 + 2 * b ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (a - b)]
        have h3 : bracket X ^ (η + 2 * (n : ℝ)) *
            ‖iteratedFDeriv ℝ n W X + iteratedFDeriv ℝ n W' X‖ ^ 2 ≤
            2 * (bracket X ^ (η + 2 * (n : ℝ)) * a ^ 2) +
              2 * (bracket X ^ (η + 2 * (n : ℝ)) * b ^ 2) := by
          have := mul_le_mul_of_nonneg_left h2 hj
          linarith
        refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
        have hA := mul_nonneg hj (sq_nonneg a)
        have hB := mul_nonneg hj (sq_nonneg b)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
          ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num), ENNReal.ofReal_ofNat]
    _ = 2 * (∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2)) +
          2 * ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
            ‖iteratedFDeriv ℝ n W' X‖ ^ 2) := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (hW.2 n),
          ENNReal.mul_lt_top (by simp) (hW'.2 n)⟩
end Background

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- The constant family `τ ↦ 0` is regular. -/
theorem isRegularFamily_zero_bs (η : ℝ) : IsRegularFamily η (fun _ => (0 : PhaseFn)) := by
  refine ⟨contDiff_const, fun T α β m j => ?_⟩
  simp [pdXV_zero_fn_ml]

/-- **`L_{E,s}` on regular fields through (3.11)**: by `macro_identity` for the family
`τ ↦ F_M(w)` (regular by `isRegularFamily_add_FM_bs`; `F_E F_M = Id`, `P_m F_M = 0`),
`L_{E,s} w = (C̄_s³E_U, C̄_s³E_P, 0) − F_E(residual of F_M(w))`. -/
theorem MacroStability.LEs_eq_bs (H : MacroStability B Q Wt P) {B' : Background}
    (hB : B.Sibling B') (ε₀ : ℝ) {s : ℝ} (hs : 0 < s) {w : MacroField}
    (hw : IsMacroRegular (etaBar B.r) w) (X : Vel 3) :
    H.LEs B' s w X = B'.errorMacro s X -
      B'.FE s (B'.residual Q ε₀ (fun τ Y U => B'.FM τ w Y U) s) X := by
  have hreg : IsRegularFamily (etaBar B.r) (fun τ Y U => B'.FM τ w Y U) := by
    have h := B'.isRegularFamily_add_FM_bs (isRegularFamily_zero_bs (etaBar B.r)) hw
    simpa only [Pi.zero_apply, zero_add] using h
  have hmi := H.macro_identity B' hB ε₀ _ hreg s hs X
  have hFE : ∀ τ, B'.FE τ (fun Y U => B'.FM τ w Y U) = w := fun τ => B'.FE_FM τ w
  have hd : deriv (fun τ => B'.FE τ ((fun τ Y U => B'.FM τ w Y U) τ) X) s = 0 := by
    simp only [hFE]; exact deriv_const _ _
  have hpm : B'.projMicro s (fun Y U => B'.FM s w Y U) = fun _ _ => 0 := by
    have h := B'.projMicro_add_FM_bs (g := fun _ _ => 0) (fun _ => ⟨0, rfl⟩)
      (by funext Y U; simp [Background.projMicro, Background.projMacro, pairV]) w (s := s)
    simpa only [zero_add] using h
  have hmf : B'.microForcing s (fun _ _ => 0) X = 0 := by
    simp [Background.microForcing, Background.momentI1, Background.momentI2]
  rw [hd, hFE, hpm, hmf] at hmi
  rw [← hmi]; abel

/-- **`L_{E,s}` is additive** on regular fields: from `LEs_eq_bs`, `residual_FM_add_bs`, the
conservation of the symmetrized collision term (`pairV_nonlinSym_bs`) and
`F_E(M₁^{−1/2}E_M) = (C̄_s³E_U, C̄_s³E_P, 0)` (`FE_errorTerm_bs`, i.e. `E_ρ = E_P`). Proved modulo
`isRegularFamily_add_FM_bs` and `integrable_transportPart_FM_basis_aux_bs`. -/
theorem MacroStability.LEs_add_bs (H : MacroStability B Q Wt P) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 < s) {w₁ w₂ : MacroField}
    (h₁ : IsMacroRegular (etaBar B.r) w₁) (h₂ : IsMacroRegular (etaBar B.r) w₂) :
    H.LEs B' s (w₁ + w₂) = H.LEs B' s w₁ + H.LEs B' s w₂ := by
  funext X
  have h₁₂ := Background.isMacroRegular_add_bs h₁ h₂
  rw [Pi.add_apply, H.LEs_eq_bs hB 1 hs h₁₂, H.LEs_eq_bs hB 1 hs h₁, H.LEs_eq_bs hB 1 hs h₂]
  have i₁ := B'.integrable_residual_FM_basis_bs Q 1 h₁.1 s X
  have i₂ := B'.integrable_residual_FM_basis_bs Q 1 h₂.1 s X
  have i₁₂ := B'.integrable_residual_FM_basis_bs Q 1 h₁₂.1 s X
  have ic := B'.integrable_errorTerm_basis_bs s X
  have hN := fun j => B'.pairV_nonlinSym_bs Q s (f := B'.FM s w₁) (g := B'.FM s w₂) X
    (B'.isSchwartzFn_FM_rm s w₁ X) (B'.isSchwartzFn_FM_rm s w₂ X) j
  set r₁ := B'.residual Q 1 (fun τ Y U => B'.FM τ w₁ Y U) s
  set r₂ := B'.residual Q 1 (fun τ Y U => B'.FM τ w₂ Y U) s
  set r := B'.residual Q 1 (fun τ Y U => B'.FM τ (w₁ + w₂) Y U) s
  set c : PhaseFn := fun Y U => (√(B'.M1 s Y U))⁻¹ * B'.errorM s Y U
  set N : PhaseFn := fun Y U => B'.nonlinColl Q s (B'.FM s w₁) (B'.FM s w₂) Y U +
    B'.nonlinColl Q s (B'.FM s w₂) (B'.FM s w₁) Y U
  set t := (B'.eps Q 1 s)⁻¹
  have hpair : ∀ j, pairV (r X) (B'.basis j s X) = pairV (r₁ X) (B'.basis j s X) +
      pairV (r₂ X) (B'.basis j s X) - pairV (c X) (B'.basis j s X) -
      t * pairV (N X) (B'.basis j s X) := by
    intro j
    have e : (fun V => r X V * B'.basis j s X V) = fun V =>
        r₁ X V * B'.basis j s X V + r₂ X V * B'.basis j s X V -
          c X V * B'.basis j s X V - t * (N X V * B'.basis j s X V) := by
      funext V
      rw [show r X V = _ from B'.residual_FM_add_bs Q 1 h₁.1 h₂.1 s X V]
      simp only [r₁, r₂, c, N, t]; ring
    have a12 : Integrable (fun V => r₁ X V * B'.basis j s X V + r₂ X V * B'.basis j s X V) :=
      (i₁ j).add (i₂ j)
    have a123 : Integrable (fun V => r₁ X V * B'.basis j s X V + r₂ X V * B'.basis j s X V -
        c X V * B'.basis j s X V) := a12.sub (ic j)
    have aN : Integrable (fun V => t * (N X V * B'.basis j s X V)) := (hN j).1.const_mul t
    unfold pairV
    rw [e, integral_sub a123 aN, integral_sub a12 (ic j), integral_add (i₁ j) (i₂ j),
      integral_const_mul]
  have hN0 : ∀ j, pairV (N X) (B'.basis j s X) = 0 := fun j => (hN j).2
  have hFr : B'.FE s r X = B'.FE s r₁ X + B'.FE s r₂ X - B'.FE s c X - t • (0 : Vel 3 × ℝ × ℝ) := by
    have h₂ := B'.FE_eq_feOf_pair_bs (s := s) (g := r) (X := X) i₁₂
    have h₁ := B'.FE_eq_feOf_pair_bs (s := s) (g := r₁) (X := X) i₁
    have h₃ := B'.FE_eq_feOf_pair_bs (s := s) (g := r₂) (X := X) i₂
    have hc := B'.FE_eq_feOf_pair_bs (s := s) (g := c) (X := X) ic
    rw [h₂, h₁, h₃, hc]
    simp_rw [hpair, hN0]
    rw [Background.feOf_lin_bs]
    congr 2
    simp [Background.feOf]
  rw [hFr, B'.FE_errorTerm_bs s X, smul_zero, sub_zero]
  abel

/-- **Grönwall with exponentially decaying forcing**: `E' ≤ −aE + b e^{−cs}` on `(0, T)`,
`c < a`, gives `E(s) ≤ e^{−as}E(0) + b/(a − c) e^{−cs}`. -/
theorem le_exp_mul_add_div_mul_exp_of_hasDerivAt_le_bs {E E' : ℝ → ℝ} {a b c T : ℝ} (hca : c < a)
    (hb : 0 ≤ b) (hcont : ContinuousOn E (Icc 0 T)) (hder : ∀ s ∈ Ioo 0 T, HasDerivAt E (E' s) s)
    (hineq : ∀ s ∈ Ioo 0 T, E' s ≤ -a * E s + b * exp (-(c * s))) :
    ∀ s ∈ Icc 0 T, E s ≤ exp (-(a * s)) * E 0 + b / (a - c) * exp (-(c * s)) := by
  have hac : 0 < a - c := sub_pos.2 hca
  set G : ℝ → ℝ := fun s => exp (a * s) * E s - b / (a - c) * exp ((a - c) * s) with hG
  have hGd : ∀ s ∈ Ioo 0 T, HasDerivAt G (a * exp (a * s) * E s + exp (a * s) * E' s -
      b / (a - c) * ((a - c) * exp ((a - c) * s))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => exp (a * s)) (exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id' s).const_mul a).exp
    have h2 : HasDerivAt (fun s => exp ((a - c) * s)) (exp ((a - c) * s) * (a - c)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (a - c)).exp
    exact ((h1.mul (hder s hs)).sub (h2.const_mul (b / (a - c)))).congr_deriv (by ring)
  have hanti : AntitoneOn G (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hcont).sub (continuous_const.mul
          (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · rw [interior_Icc]; exact fun s hs => (hGd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hGd s hs).deriv]
      have he : exp (a * s) * exp (-(c * s)) = exp ((a - c) * s) := by
        rw [← exp_add]; ring_nf
      have hpos := exp_pos (a * s)
      have := mul_le_mul_of_nonneg_left (hineq s hs) hpos.le
      have hbb : b / (a - c) * ((a - c) * exp ((a - c) * s)) = b * exp ((a - c) * s) := by
        field_simp
      rw [hbb]
      nlinarith [he]
  intro s hs
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have h := hanti hT hs hs.1
  simp only [hG, mul_zero, exp_zero, one_mul, mul_one] at h
  have hb' : 0 ≤ b / (a - c) := div_nonneg hb hac.le
  have h2 : exp (a * s) * E s ≤ E 0 + b / (a - c) * exp ((a - c) * s) := by linarith
  have h3 : E s = exp (-(a * s)) * (exp (a * s) * E s) := by
    rw [← mul_assoc, ← exp_add]; simp
  rw [h3]
  calc exp (-(a * s)) * (exp (a * s) * E s)
      ≤ exp (-(a * s)) * (E 0 + b / (a - c) * exp ((a - c) * s)) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (-(a * s)) * E 0 + b / (a - c) * exp (-(c * s)) := by
        rw [mul_add, mul_left_comm, ← exp_add]; ring_nf

/-- **Integration of `E' ≤ b e^{−cs}`**: `E(s) ≤ E(0) + b/c`. -/
theorem integrate_exp_bs {E E' : ℝ → ℝ} {b c T : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hcont : ContinuousOn E (Icc 0 T)) (hder : ∀ s ∈ Ioo 0 T, HasDerivAt E (E' s) s)
    (hineq : ∀ s ∈ Ioo 0 T, E' s ≤ b * exp (-(c * s))) :
    ∀ s ∈ Icc 0 T, E s ≤ E 0 + b / c := by
  set G : ℝ → ℝ := fun s => E s + b / c * exp (-(c * s)) with hG
  have hGd : ∀ s ∈ Ioo 0 T, HasDerivAt G (E' s + b / c * (exp (-(c * s)) * (-c))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => exp (-(c * s))) (exp (-(c * s)) * (-c)) s :=
      by simpa using ((hasDerivAt_id' s).const_mul c).neg.exp
    exact (hder s hs).add (h1.const_mul _)
  have hanti : AntitoneOn G (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact hcont.add (continuous_const.mul
        (continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
    · rw [interior_Icc]; exact fun s hs => (hGd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hGd s hs).deriv]
      have := hineq s hs
      field_simp
      linarith
  intro s hs
  have h := hanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  simp only [hG, mul_zero, neg_zero, exp_zero, mul_one] at h
  have : 0 ≤ b / c * exp (-(c * s)) := mul_nonneg (div_nonneg hb hc.le) (exp_pos _).le
  linarith

/-- **The continuity (bootstrap) argument**: if `f(0) ≤ 1` and the bound `f ≤ 1` on `[0, t]`
always improves to `f ≤ 1/2` on `[0, t]`, then `f ≤ 1/2` on `[0, T]`. -/
theorem bootstrap_bs {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) (h0 : f 0 ≤ 1)
    (himp : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, f s ≤ 1) → ∀ s ∈ Icc 0 t, f s ≤ 1 / 2) :
    ∀ s ∈ Icc 0 T, f s ≤ 1 / 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s₁, hs₁, hfs₁⟩ := hcon
  have hT : 0 ≤ T := hs₁.1.trans hs₁.2
  set A := {s ∈ Icc 0 T | 1 / 2 < f s} with hA
  have hAne : A.Nonempty := ⟨s₁, hs₁, hfs₁⟩
  have hAbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  set t₀ := sInf A with ht₀
  have ht₀0 : 0 ≤ t₀ := le_csInf hAne fun s hs => hs.1.1
  have ht₀T : t₀ ≤ T := (csInf_le hAbdd ⟨hs₁, hfs₁⟩).trans hs₁.2
  have hbelow : ∀ s ∈ Icc 0 T, s < t₀ → f s ≤ 1 / 2 := by
    intro s hs hst
    by_contra h
    exact absurd (csInf_le hAbdd ⟨hs, lt_of_not_ge h⟩) (not_le.2 hst)
  have hf00 : f 0 ≤ 1 / 2 := himp 0 ⟨le_rfl, hT⟩
    (fun s hs => by rw [show s = 0 from le_antisymm hs.2 hs.1]; exact h0) 0 ⟨le_rfl, le_rfl⟩
  -- continuity at `t₀`
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.1 (hf t₀ ⟨ht₀0, ht₀T⟩) (1 / 4)
    (by norm_num)
  have hft₀ : f t₀ < 3 / 4 := by
    rcases ht₀0.eq_or_lt with h | h
    · rw [← h]; linarith
    · set u := max 0 (t₀ - η / 2)
      have hu0 : 0 ≤ u := le_max_left _ _
      have hut : u < t₀ := max_lt h (by linarith)
      have hfu := hbelow u ⟨hu0, hut.le.trans ht₀T⟩ hut
      have hd : dist u t₀ < η := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        rcases le_total 0 (t₀ - η / 2) with h' | h'
        · rw [show u = t₀ - η / 2 from max_eq_right h']; linarith
        · rw [show u = 0 from max_eq_left h']; linarith
      have := hcont ⟨hu0, hut.le.trans ht₀T⟩ hd
      rw [Real.dist_eq] at this
      linarith [abs_lt.1 this]
  set t₁ := min T (t₀ + η / 2)
  have ht₁ : t₁ ∈ Icc 0 T := ⟨le_min hT (by linarith), min_le_left _ _⟩
  have hle1 : ∀ s ∈ Icc 0 t₁, f s ≤ 1 := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    rcases lt_or_ge s t₀ with h | h
    · linarith [hbelow s hsT h]
    · have hd : dist s t₀ < η := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [min_le_right T (t₀ + η / 2), hs.2]
      have := hcont hsT hd
      rw [Real.dist_eq] at this
      linarith [abs_lt.1 this]
  have himp' := himp t₁ ht₁ hle1
  -- every point of `A` lies beyond `t₁`
  have hAgt : ∀ s ∈ A, t₁ < s := by
    intro s hs
    by_contra h
    push Not at h
    have := himp' s ⟨hs.1.1, h⟩
    linarith [hs.2]
  rcases le_total T (t₀ + η / 2) with h | h
  · have ht1 : t₁ = T := min_eq_left h
    obtain ⟨s, hs⟩ := hAne
    have := hAgt s hs
    linarith [hs.1.2]
  · have ht1 : t₁ = t₀ + η / 2 := min_eq_right h
    have : t₁ ≤ t₀ := le_csInf hAne fun s hs => (hAgt s hs).le
    linarith

/-- `A δ^p ≤ 1/4` for `δ` small. -/
theorem exists_small_rpow_bs {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 < δ → δ < d → A * δ ^ p ≤ 1 / 4 := by
  refine ⟨(1 / (4 * A + 1)) ^ (1 / p), by positivity, fun δ hδ hδd => ?_⟩
  have h1 : δ ^ p < 1 / (4 * A + 1) := by
    calc δ ^ p < ((1 / (4 * A + 1)) ^ (1 / p)) ^ p := Real.rpow_lt_rpow hδ.le hδd hp
      _ = 1 / (4 * A + 1) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  calc A * δ ^ p ≤ A * (1 / (4 * A + 1)) := mul_le_mul_of_nonneg_left h1.le hA
    _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith

end SystemAux

end KineticTheory.Implosion

end
