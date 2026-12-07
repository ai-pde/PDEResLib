import PDEResearchLib.KineticTheory.Implosion.MicroLinear.MacroTransportGauss

/-!
# (6.8d): pointwise bounds for `D_{α,β}P_m[V·∇_X F_M]`

Helpers for `macro_transport_term_le` (`MacroForcing.lean`). With `V·∇_X F_M = Σₜ wₜ Gₜ`,
`wₜ = ∂^o cᵢ` (`ft_FM_sum`) and `P_M[V·∇_X F_M] = Σₜ wₜ P_M Gₜ` (`projMacro_ft_FM`):

* `Dab_sumK_le`: `|D_{α,β} Σₜ wₜ Kₜ| ≲ C̄_s⟨X⟩⁻¹ ⟨V̊⟩^N M₁^{1/2} (Σᵢ E_{|α|+1}(cᵢ))^{1/2}` for the
  kernels `Kₜ = Gₜ`, `P_M Gₜ` (one derivative of `cᵢ` costs `φ₁⁻¹`, which the scale `C̄_s` of
  `VₖΦᵢ` turns into `C̄_s φ₁⁻¹`);
* `Dab_sumK_rest_le`: for `β = 0`, the same with `E_{|α|}` after removing the top terms
  `φ₁^{|α|}∂^α∂ₖcᵢ · K_{(k, i)}`;
* `Dab_projMicro_ft_FM_le` (all `(α, β)`; used for `|α| < k`) and `top_rest_le`
  (`|α| = k`, `β = 0`): `D_{α,0}P_m[V·∇_X F_M] − V·∇_X D_{α,0}F_M + Σₖᵢ φ₁^{|α|}∂^α∂ₖcᵢ P_M[VₖΦᵢ]`
  is of order `|α|` in `F_M` (the commutator `[V·∇_X, D_{α,0}]`, `commutator_freeTransport`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace MacroTr

open SymCalc PhaseCalc

/-- The coefficients `wₜ = ∂^o cᵢ(W)` of `V·∇_X F_M = Σₜ wₜ Gₜ`. -/
def wT (W : MacroField) (t : Option (Fin 3) × Fin 5) : Vel 3 → ℝ :=
  dXL t.1.toList (FMAux.wc W t.2)

/-- If `W` is smooth, then `wT W t` is smooth. -/
theorem contDiff_wT {W : MacroField} (hW : ContDiff ℝ ∞ W) (t : Option (Fin 3) × Fin 5) :
    ContDiff ℝ ∞ (wT W t) :=
  contDiff_dXL (FMAux.contDiff_wc hW _) _

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `Gf t (B', s)` is jointly smooth. -/
theorem sm_Gf (t : Option (Fin 3) × Fin 5) {B' : Background} (hB' : B.Sibling B') {s : ℝ}
    (hs : 0 ≤ s) : Sm (Gf t (B', s)) := by
  obtain ⟨m, hG, -⟩ := gsym_Gf B Wt t
  exact hG.smooth _ ⟨hB', hs⟩

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `B'.projMacro s (Gf t (B', s))` is jointly smooth. -/
theorem sm_projMacro_Gf (t : Option (Fin 3) × Fin 5) {B' : Background} (hB' : B.Sibling B')
    {s : ℝ} (hs : 0 ≤ s) : Sm (B'.projMacro s (Gf t (B', s))) := by
  have e : B'.projMacro s (Gf t (B', s)) = fun X V => ∑ l, mulX (FMAux.Iv fun Y W =>
      Gf t (B', s) Y W * B'.basis l s Y W) (B'.basis l s) X V := by
    funext X V
    simp only [projMacro, pairV, mulX, FMAux.Iv]
  rw [e]
  have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ l, mulX (FMAux.Iv fun Y W =>
      Gf t (B', s) Y W * B'.basis l s Y W) (B'.basis l s) q.1 q.2) :=
    ContDiff.sum fun l _ => (FMAux.sm_basis B' l s).mulX
      (ldx_Gf_basis B Wt t hB' hs l).contDiff
  exact this

/-- `V·∇_X F_M = Σₜ wₜ Gₜ`. -/
theorem ft_FM_sum (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    freeTransport (B'.FM s W) = fun X V => ∑ t, mulX (wT W t) (Gf t (B', s)) X V :=
  funext fun X => funext fun V => ft_FM_eq B' s hW X V

include Wt in
/-- `P_M[V·∇_X F_M] = Σₜ wₜ P_M Gₜ`. -/
theorem projMacro_ft_FM {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    B'.projMacro s (freeTransport (B'.FM s W)) =
      fun X V => ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V := by
  rw [ft_FM_sum B' s hW]
  funext X V
  exact projMacro_sum_mulX B' s (fun t => wT W t) (fun t => Gf t (B', s))
    (fun t l X => (ldx_Gf_basis B Wt t hB' hs l).integrable X) X V

/-! ### Derivatives of the coefficients -/

/-- If `u.length ≤ m`, then the absolute value of `Wt.φ X ^ u.length * dXL u (wT W (none, i)) X`
is bounded above by `√(FMAux.En Wt m (FMAux.wc W i) X)`. -/
theorem wT_none_le (W : MacroField) (i : Fin 5) {m : ℕ} (X : Vel 3) {u : List (Fin 3)}
    (hu : u.length ≤ m) :
    |Wt.φ X ^ u.length * dXL u (wT W (none, i)) X| ≤ √(FMAux.En Wt m (FMAux.wc W i) X) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (FMAux.le_En Wt _ X hu)

/-- If `u.length + 1 ≤ m`, then the absolute value of `Wt.φ X ^ u.length * dXL u (wT W (some j,
i)) X` is bounded above by `(Wt.φ X)⁻¹ * √(FMAux.En Wt m (FMAux.wc W i) X)`. -/
theorem wT_some_le (W : MacroField) (j : Fin 3) (i : Fin 5) {m : ℕ} (X : Vel 3)
    {u : List (Fin 3)} (hu : u.length + 1 ≤ m) :
    |Wt.φ X ^ u.length * dXL u (wT W (some j, i)) X| ≤
      (Wt.φ X)⁻¹ * √(FMAux.En Wt m (FMAux.wc W i) X) := by
  have hφ := phi_pos Wt X
  have e : Wt.φ X ^ u.length * dXL u (wT W (some j, i)) X =
      (Wt.φ X)⁻¹ * (Wt.φ X ^ (u ++ [j]).length * dXL (u ++ [j]) (FMAux.wc W i) X) := by
    rw [dXL_append_ml, List.length_append, List.length_singleton, pow_succ]
    simp only [wT, Option.toList]
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hφ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hφ.le)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (FMAux.le_En Wt _ X (by simp; omega))

/-- `√(FMAux.En Wt m (FMAux.wc W i) X)` is bounded above by `√(∑ i, FMAux.En Wt m (FMAux.wc W i)
X)`. -/
theorem sqrt_En_le_sum (W : MacroField) (m : ℕ) (X : Vel 3) (i : Fin 5) :
    √(FMAux.En Wt m (FMAux.wc W i) X) ≤ √(∑ i, FMAux.En Wt m (FMAux.wc W i) X) :=
  Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => FMAux.En Wt m (FMAux.wc W i) X)
    (fun _ _ => FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))

/-- There exists `c : ℝ` such that `c` is positive and for every `X`, `(Wt.φ X)⁻¹` is bounded
above by `c⁻¹ * (bracket X)⁻¹`. -/
theorem phi_inv_le : ∃ c : ℝ, 0 < c ∧ ∀ X, (Wt.φ X)⁻¹ ≤ c⁻¹ * (bracket X)⁻¹ := by
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨cφ, hcφ, fun X => ?_⟩
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hcφ (bracket_pos X)) (hφ X).1

/-! ### The sums `Σₜ wₜ Kₜ` -/

/-- **The bound of `D_{α,β}Σₜ wₜKₜ`** for kernels `Kₜ` with `|D_{a,b}Kₜ| ≲ scₜ⟨V̊⟩^{2(|a|+|b|)+9}
M₁^{1/2}`. -/
theorem Dab_sumK_le {Kf : Option (Fin 3) × Fin 5 → Idx → PhaseFn}
    (hKS : ∀ t (B' : Background), B.Sibling B' → ∀ s : ℝ, 0 ≤ s → Sm (Kf t (B', s)))
    (hK : ∀ t (a b : MI), ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s a b (Kf t (B', s)) X V| ≤
        K * scG Wt t (B', s) X * bracket (B'.Vring s X V) ^ (2 * (a.abs + b.abs) + 9) *
          √(B'.M1 s X V))
    (α β : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField,
      ContDiff ℝ ∞ W → ∀ X V,
      |B'.Dab Wt s α β (fun X V => ∑ t, mulX (wT W t) (Kf t (B', s)) X V) X V| ≤
        K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (2 * (α.abs + β.abs) + 9) *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt (α.abs + 1) (FMAux.wc W i) X) := by
  obtain ⟨n, hn⟩ : ∃ n, n = α.abs + β.abs := ⟨_, rfl⟩
  choose Kp hKp0 hKp using hK
  obtain ⟨cφ, hcφ, hφi⟩ := phi_inv_le Wt
  set Kt : Option (Fin 3) × Fin 5 → ℝ := fun t => ∑ p ∈ miPairs n, Kp t p.1 p.2
  have hKt0 : ∀ t, 0 ≤ Kt t := fun t => Finset.sum_nonneg fun p _ => hKp0 t p.1 p.2
  refine ⟨∑ t, (1 + 2 ^ α.abs) * Kt t * cφ⁻¹, Finset.sum_nonneg fun t _ => by
    have := hKt0 t; positivity, fun B' hB' s hs W hW X V => ?_⟩
  rw [FMAux.Dab_finsum B' Wt s Finset.univ (fun t => (hKS t B' hB' s hs).mulX (contDiff_wT hW t))
    α β X V]
  obtain ⟨E, hE⟩ : ∃ E, E = √(∑ i, FMAux.En Wt (α.abs + 1) (FMAux.wc W i) X) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ Real.sqrt_nonneg _
  obtain ⟨G, hG⟩ : ∃ G, G = bracket (B'.Vring s X V) ^ (2 * (α.abs + β.abs) + 9) * √(B'.M1 s X V) :=
    ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ by have := bracket_pos (B'.Vring s X V); positivity
  have hC := B'.Cs_pos s X
  have hφ := phi_pos Wt X
  have hJ := bracket_pos X
  have hterm : ∀ t, |B'.Dab Wt s α β (mulX (wT W t) (Kf t (B', s))) X V| ≤
      (1 + 2 ^ α.abs) * Kt t * cφ⁻¹ * (B'.Cs s X * (bracket X)⁻¹) * G * E := by
    intro t
    have hsc : 0 < scG Wt t (B', s) X := by
      obtain ⟨o, i⟩ := t
      cases o <;> simp only [scG, Option.elim] <;> positivity
    have hKb : ∀ p ∈ miPairs (α.abs + β.abs), ∀ V,
        |B'.Dab Wt s p.1 p.2 (Kf t (B', s)) X V| ≤ (Kt t * scG Wt t (B', s) X) *
          bracket (B'.Vring s X V) ^ (2 * (α.abs + β.abs) + 9) * √(B'.M1 s X V) := by
      intro p hp W'
      refine (hKp t p.1 p.2 B' hB' s hs X W').trans ?_
      have hp' := mem_miPairs_iff_ml.1 hp
      have hj := one_le_bracket (B'.Vring s X W')
      have h1 : Kp t p.1 p.2 ≤ Kt t := Finset.single_le_sum (f := fun p => Kp t p.1 p.2)
        (fun p _ => hKp0 t p.1 p.2) (hn ▸ hp)
      have h2 : bracket (B'.Vring s X W') ^ (2 * (p.1.abs + p.2.abs) + 9) ≤
          bracket (B'.Vring s X W') ^ (2 * (α.abs + β.abs) + 9) := pow_le_pow_right₀ hj (by omega)
      have := Real.sqrt_nonneg (B'.M1 s X W')
      have := hKp0 t p.1 p.2
      have := scG_nonneg Wt t (B', s) X
      have := hKt0 t
      calc Kp t p.1 p.2 * scG Wt t (B', s) X *
            bracket (B'.Vring s X W') ^ (2 * (p.1.abs + p.2.abs) + 9) * √(B'.M1 s X W')
          ≤ Kt t * scG Wt t (B', s) X * bracket (B'.Vring s X W') ^ (2 * (α.abs + β.abs) + 9) *
            √(B'.M1 s X W') := by gcongr
        _ = _ := by ring
    -- the coefficient bound, with the scale absorbed
    have hEt : ∀ u : List (Fin 3), u.length ≤ α.abs →
        |Wt.φ X ^ u.length * dXL u (wT W t) X| ≤
          (scG Wt t (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E) := by
      intro u hu
      rw [le_inv_mul_iff₀ hsc]
      obtain ⟨o, i⟩ := t
      cases o with
      | none =>
        simp only [scG, Option.elim]
        have h1 := wT_none_le Wt W i X (m := α.abs + 1) (u := u) (by omega)
        have h2 := sqrt_En_le_sum Wt W (α.abs + 1) X i
        rw [← hE] at h2
        have : 0 < B'.Cs s X * (Wt.φ X)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_left (h1.trans h2) this.le
      | some j =>
        simp only [scG, Option.elim]
        have h1 := wT_some_le Wt W j i X (m := α.abs + 1) (u := u) (by omega)
        have h2 := sqrt_En_le_sum Wt W (α.abs + 1) X i
        rw [← hE] at h2
        calc B'.Cs s X * |Wt.φ X ^ u.length * dXL u (wT W (some j, i)) X|
            ≤ B'.Cs s X * ((Wt.φ X)⁻¹ * E) := by
              gcongr
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hφ.le))
          _ = _ := by ring
    have hE1 : 0 ≤ (scG Wt t (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E) := by positivity
    refine (Dab_mulX_le Wt B' s (contDiff_wT hW t) (hKS t B' hB' s hs) α β hE1 X hKb hEt V).trans ?_
    have hφ' := hφi X
    have e : (1 + 2 ^ α.abs) * (Kt t * scG Wt t (B', s) X) *
        ((scG Wt t (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E)) * G =
        (1 + 2 ^ α.abs) * Kt t * (Wt.φ X)⁻¹ * B'.Cs s X * G * E := by
      field_simp
    calc (1 + 2 ^ α.abs) * (Kt t * scG Wt t (B', s) X) *
          ((scG Wt t (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E)) *
          bracket (B'.Vring s X V) ^ (2 * (α.abs + β.abs) + 9) * √(B'.M1 s X V)
        = (1 + 2 ^ α.abs) * Kt t * (Wt.φ X)⁻¹ * B'.Cs s X * G * E := by
          rw [← e, hG]; ring
      _ ≤ (1 + 2 ^ α.abs) * Kt t * (cφ⁻¹ * (bracket X)⁻¹) * B'.Cs s X * G * E := by
          have := hKt0 t; gcongr
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hterm t).trans
    (le_of_eq ?_))
  rw [hG, hE]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring


/-- **The rest of `D_{α,0}Σₜ wₜKₜ`** after the top terms `φ₁^{|α|}∂^α∂ₖcᵢ K_{(k, i)}` is of order
`|α|` in the coefficients. -/
theorem Dab_sumK_rest_le {Kf : Option (Fin 3) × Fin 5 → Idx → PhaseFn}
    (hKS : ∀ t (B' : Background), B.Sibling B' → ∀ s : ℝ, 0 ≤ s → Sm (Kf t (B', s)))
    (hK : ∀ t (a b : MI), ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s a b (Kf t (B', s)) X V| ≤
        K * scG Wt t (B', s) X * bracket (B'.Vring s X V) ^ (2 * (a.abs + b.abs) + 9) *
          √(B'.M1 s X V))
    (α : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField,
      ContDiff ℝ ∞ W → ∀ X V,
      |B'.Dab Wt s α 0 (fun X V => ∑ t, mulX (wT W t) (Kf t (B', s)) X V) X V -
          ∑ j : Fin 3, ∑ i : Fin 5, (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
            Kf (some j, i) (B', s) X V| ≤
        K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (2 * α.abs + 9) *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := by
  choose Kp hKp0 hKp using hK
  obtain ⟨cφ, hcφ, hφi⟩ := phi_inv_le Wt
  obtain ⟨Kt, hKtd⟩ : ∃ Kt : Option (Fin 3) × Fin 5 → ℝ,
      Kt = fun t => ∑ p ∈ miPairs (α.abs + MI.abs 0), Kp t p.1 p.2 := ⟨_, rfl⟩
  have hKt0 : ∀ t, 0 ≤ Kt t := fun t => hKtd ▸ Finset.sum_nonneg fun p _ => hKp0 t p.1 p.2
  refine ⟨∑ t, (1 + 2 ^ α.abs) * Kt t * cφ⁻¹, Finset.sum_nonneg fun t _ => by
    have := hKt0 t; positivity, fun B' hB' s hs W hW X V => ?_⟩
  rw [FMAux.Dab_finsum B' Wt s Finset.univ (fun t => (hKS t B' hB' s hs).mulX (contDiff_wT hW t))
    α 0 X V]
  obtain ⟨E, hE⟩ : ∃ E, E = √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ Real.sqrt_nonneg _
  obtain ⟨G, hG⟩ : ∃ G, G = bracket (B'.Vring s X V) ^ (2 * α.abs + 9) * √(B'.M1 s X V) :=
    ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ by have := bracket_pos (B'.Vring s X V); positivity
  have hC := B'.Cs_pos s X
  have hφ := phi_pos Wt X
  have hJ := bracket_pos X
  have hKb : ∀ t, ∀ p ∈ miPairs (α.abs + MI.abs 0), ∀ V,
      |B'.Dab Wt s p.1 p.2 (Kf t (B', s)) X V| ≤ (Kt t * scG Wt t (B', s) X) *
        bracket (B'.Vring s X V) ^ (2 * α.abs + 9) * √(B'.M1 s X V) := by
    intro t p hp W'
    refine (hKp t p.1 p.2 B' hB' s hs X W').trans ?_
    have hp' := mem_miPairs_iff_ml.1 hp
    rw [FMAux.miabs_zero] at hp'
    have hj := one_le_bracket (B'.Vring s X W')
    have h1 : Kp t p.1 p.2 ≤ Kt t := hKtd ▸ Finset.single_le_sum (f := fun p => Kp t p.1 p.2)
      (fun p _ => hKp0 t p.1 p.2) hp
    have h2 : bracket (B'.Vring s X W') ^ (2 * (p.1.abs + p.2.abs) + 9) ≤
        bracket (B'.Vring s X W') ^ (2 * α.abs + 9) := pow_le_pow_right₀ hj (by omega)
    have := Real.sqrt_nonneg (B'.M1 s X W')
    have := hKp0 t p.1 p.2
    have := scG_nonneg Wt t (B', s) X
    have := hKt0 t
    calc Kp t p.1 p.2 * scG Wt t (B', s) X * bracket (B'.Vring s X W') ^ (2 * (p.1.abs + p.2.abs) +
        9) *
          √(B'.M1 s X W')
        ≤ Kt t * scG Wt t (B', s) X * bracket (B'.Vring s X W') ^ (2 * α.abs + 9) *
          √(B'.M1 s X W') := by gcongr
      _ = _ := by ring
  have hfin : ∀ t, (1 + 2 ^ α.abs) * (Kt t * scG Wt t (B', s) X) *
      ((scG Wt t (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E)) *
        bracket (B'.Vring s X V) ^ (2 * α.abs + 9) * √(B'.M1 s X V) ≤
      (1 + 2 ^ α.abs) * Kt t * cφ⁻¹ * (B'.Cs s X * (bracket X)⁻¹) * G * E := by
    intro t
    have hsc : 0 < scG Wt t (B', s) X := by
      obtain ⟨o, i⟩ := t
      cases o <;> simp only [scG, Option.elim] <;> positivity
    have e : (1 + 2 ^ α.abs) * (Kt t * scG Wt t (B', s) X) *
        ((scG Wt t (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E)) *
          bracket (B'.Vring s X V) ^ (2 * α.abs + 9) * √(B'.M1 s X V) =
        (1 + 2 ^ α.abs) * Kt t * (Wt.φ X)⁻¹ * B'.Cs s X * G * E := by
      rw [hG]; field_simp
    rw [e]
    have hφ' := hφi X
    have := hKt0 t
    calc (1 + 2 ^ α.abs) * Kt t * (Wt.φ X)⁻¹ * B'.Cs s X * G * E
        ≤ (1 + 2 ^ α.abs) * Kt t * (cφ⁻¹ * (bracket X)⁻¹) * B'.Cs s X * G * E := by gcongr
      _ = _ := by ring
  -- the terms without top part
  have hnone : ∀ i : Fin 5, |B'.Dab Wt s α 0 (mulX (wT W (none, i)) (Kf (none, i) (B', s))) X V|
      ≤ (1 + 2 ^ α.abs) * Kt (none, i) * cφ⁻¹ * (B'.Cs s X * (bracket X)⁻¹) * G * E := by
    intro i
    have hE1 : 0 ≤ (scG Wt (none, i) (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E) := by
      simp only [scG, Option.elim]; positivity
    refine (Dab_mulX_le Wt B' s (contDiff_wT hW (none, i)) (hKS (none, i) B' hB' s hs) α 0 hE1 X
      (hKb (none, i)) (fun u hu => ?_) V).trans (hfin _)
    simp only [scG, Option.elim]
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact (wT_none_le Wt W i X (u := u) hu).trans (hE ▸ sqrt_En_le_sum Wt W α.abs X i)
  have hsome : ∀ (j : Fin 3) (i : Fin 5),
      |B'.Dab Wt s α 0 (mulX (wT W (some j, i)) (Kf (some j, i) (B', s))) X V -
        (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) * Kf (some j, i) (B', s) X V| ≤
      (1 + 2 ^ α.abs) * Kt (some j, i) * cφ⁻¹ * (B'.Cs s X * (bracket X)⁻¹) * G * E := by
    intro j i
    have hE1 : 0 ≤ (scG Wt (some j, i) (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E) := by
      simp only [scG, Option.elim]; positivity
    have h := Dab_mulX_rest_le Wt B' s (contDiff_wT hW (some j, i)) (hKS (some j, i) B' hB' s hs)
      α 0 hE1 X (hKb (some j, i)) (fun u hu => ?_) V
    · rw [Background.FMAux.Dab_zero B' Wt s] at h
      refine h.trans (le_trans ?_ (hfin _))
      have : 0 ≤ (Kt (some j, i) * scG Wt (some j, i) (B', s) X) *
          ((scG Wt (some j, i) (B', s) X)⁻¹ * (B'.Cs s X * (Wt.φ X)⁻¹ * E)) *
          bracket (B'.Vring s X V) ^ (2 * α.abs + 9) * √(B'.M1 s X V) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hKt0 _) (scG_nonneg Wt _ _ X)) hE1)
          (pow_nonneg (bracket_pos _).le _)) (Real.sqrt_nonneg _)
      nlinarith
    · simp only [scG, Option.elim]
      rw [le_inv_mul_iff₀ hC]
      have h1 := (wT_some_le Wt W j i X (u := u) (m := α.abs) (by omega)).trans
        (mul_le_mul_of_nonneg_left (hE ▸ sqrt_En_le_sum Wt W α.abs X i) (inv_nonneg.2 hφ.le))
      calc B'.Cs s X * |Wt.φ X ^ u.length * dXL u (wT W (some j, i)) X|
          ≤ B'.Cs s X * ((Wt.φ X)⁻¹ * E) := mul_le_mul_of_nonneg_left h1 hC.le
        _ = _ := by ring
  -- assembling
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have e : ∑ i, B'.Dab Wt s α 0 (mulX (wT W (none, i)) (Kf (none, i) (B', s))) X V +
      ∑ j : Fin 3, ∑ i, B'.Dab Wt s α 0 (mulX (wT W (some j, i)) (Kf (some j, i) (B', s))) X V -
      ∑ j : Fin 3, ∑ i : Fin 5, (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
        Kf (some j, i) (B', s) X V =
      ∑ i, B'.Dab Wt s α 0 (mulX (wT W (none, i)) (Kf (none, i) (B', s))) X V +
      ∑ j : Fin 3, ∑ i, (B'.Dab Wt s α 0 (mulX (wT W (some j, i)) (Kf (some j, i) (B', s))) X V -
        (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) * Kf (some j, i) (B', s) X V) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 := (Finset.abs_sum_le_sum_abs (fun i => B'.Dab Wt s α 0
    (mulX (wT W (none, i)) (Kf (none, i) (B', s))) X V) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => hnone i)
  have h2 := (Finset.abs_sum_le_sum_abs (fun j : Fin 3 => ∑ i : Fin 5,
    (B'.Dab Wt s α 0 (mulX (wT W (some j, i)) (Kf (some j, i) (B', s))) X V -
      (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) * Kf (some j, i) (B', s) X V))
    Finset.univ).trans (Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hsome j i))
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [hG, hE, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [add_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


/-! ### The pointwise bounds for `P_m[V·∇_X F_M]` -/

include Wt in
/-- Assume `0 ≤ s`, `W` is smooth, and `B.Sibling B'`. Then `(fun X V => ∑ t, mulX (wT W t) (Gf t
(B', s)) X V)` is jointly smooth. -/
theorem sm_sum_Gf {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField}
    (hW : ContDiff ℝ ∞ W) : Sm (fun X V => ∑ t, mulX (wT W t) (Gf t (B', s)) X V) := by
  have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ t, mulX (wT W t) (Gf t (B', s)) q.1 q.2) :=
    ContDiff.sum fun t _ => (sm_Gf B Wt t hB' hs).mulX (contDiff_wT hW t)
  exact this

include Wt in
/-- Assume `0 ≤ s`, `W` is smooth, and `B.Sibling B'`. Then `(fun X V => ∑ t, mulX (wT W t)
(B'.projMacro s (Gf t (B', s))) X V)` is jointly smooth. -/
theorem sm_sum_PGf {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {W : MacroField}
    (hW : ContDiff ℝ ∞ W) :
    Sm (fun X V => ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V) := by
  have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 =>
      ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) q.1 q.2) :=
    ContDiff.sum fun t _ => (sm_projMacro_Gf B Wt t hB' hs).mulX (contDiff_wT hW t)
  exact this

/-- `D_{α,β}P_m[V·∇_X F_M] = D_{α,β}Σₜ wₜGₜ − D_{α,β}Σₜ wₜP_M Gₜ`. -/
theorem Dab_projMicro_ft_FM_eq {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : ContDiff ℝ ∞ W) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (B'.projMicro s (freeTransport (B'.FM s W))) X V =
      B'.Dab Wt s α β (fun X V => ∑ t, mulX (wT W t) (Gf t (B', s)) X V) X V -
        B'.Dab Wt s α β (fun X V => ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V)
          X V := by
  have hS1 := sm_sum_Gf B Wt hB' hs hW
  have hS2 := sm_sum_PGf B Wt hB' hs hW
  obtain ⟨H1, hH1⟩ : ∃ H1 : PhaseFn, H1 = fun X V => ∑ t, mulX (wT W t) (Gf t (B', s)) X V :=
    ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : PhaseFn,
      H2 = fun X V => ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V := ⟨_, rfl⟩
  rw [← hH1] at hS1 ⊢
  rw [← hH2] at hS2 ⊢
  have e : B'.projMicro s (freeTransport (B'.FM s W)) = fun Y U => H1 Y U + (-1) * H2 Y U := by
    funext Y U
    simp only [projMicro]
    rw [projMacro_ft_FM B Wt hB' hs hW, ft_FM_sum B' s hW, ← hH1, ← hH2]
    ring
  have hS2' : Sm (fun Y U => (-1 : ℝ) * H2 Y U) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => (-1 : ℝ) * H2 q.1 q.2) :=
      contDiff_const.mul hS2
    exact this
  rw [e, Dab_add_ml Wt B' s hS1 hS2', Dab_const_mul_ml Wt B' s hS2]
  ring

/-- **(P1)** `|D_{α,β}P_m[V·∇_X F_M]| ≲ C̄_s⟨X⟩⁻¹⟨V̊⟩^N M₁^{1/2} (Σᵢ E_{|α|+1}(cᵢ))^{1/2}`. -/
theorem Dab_projMicro_ft_FM_le (α β : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X V,
      |B'.Dab Wt s α β (B'.projMicro s (freeTransport (B'.FM s W))) X V| ≤
        K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (2 * (α.abs + β.abs) + 9) *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt (α.abs + 1) (FMAux.wc W i) X) := by
  obtain ⟨K1, hK1, h1⟩ := Dab_sumK_le B Wt (Kf := Gf) (fun t B' hB' s hs => sm_Gf B Wt t hB' hs)
    (fun t a b => Dab_Gf_le B Wt t a b) α β
  obtain ⟨K2, hK2, h2⟩ := Dab_sumK_le B Wt (Kf := fun t j => j.1.projMacro j.2 (Gf t j))
    (fun t B' hB' s hs => sm_projMacro_Gf B Wt t hB' hs)
    (fun t a b => Dab_projMacro_Gf_le B Wt t a b) α β
  refine ⟨K1 + K2, by positivity, fun B' hB' s hs W hW X V => ?_⟩
  rw [Dab_projMicro_ft_FM_eq B Wt hB' hs hW]
  refine (abs_sub _ _).trans ((add_le_add (h1 B' hB' s hs W hW X V)
    (h2 B' hB' s hs W hW X V)).trans (le_of_eq ?_))
  ring

/-- `|D_p F_M| ≲ ⟨V̊⟩^{2(n+2)}M₁^{1/2}(Σᵢ Eₙ(cᵢ))^{1/2}` for `|p| ≤ n`. -/
theorem Dab_FM_le (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X V, ∀ p ∈ miPairs n,
      |B'.Dab Wt s p.1 p.2 (B'.FM s W) X V| ≤
        K * bracket (B'.Vring s X V) ^ (2 * (n + 2)) * √(B'.M1 s X V) *
          √(∑ i, FMAux.En Wt n (FMAux.wc W i) X) := by
  choose KB hKB0 hKB using fun (l : Fin 5) (q : MI × MI) => FMAux.Dab_basis_le B Wt l q.1 q.2
  obtain ⟨KBn, hKBn⟩ : ∃ KBn : Fin 5 → ℝ, KBn = fun l => ∑ q ∈ miPairs n, KB l q := ⟨_, rfl⟩
  have hKBn0 : ∀ l, 0 ≤ KBn l := fun l => hKBn ▸ Finset.sum_nonneg fun q _ => hKB0 l q
  refine ⟨∑ l, (1 + 2 ^ n) * KBn l, Finset.sum_nonneg fun l _ => by
    have := hKBn0 l; positivity, fun B' hB' s hs W hW X V p hp => ?_⟩
  have hp' := mem_miPairs_iff_ml.1 hp
  rw [FMAux.FM_eq_mulX, FMAux.Dab_finsum B' Wt s Finset.univ
    (fun l => (FMAux.sm_basis B' l s).mulX (FMAux.contDiff_wc hW l)) p.1 p.2 X V]
  obtain ⟨E, hE⟩ : ∃ E, E = √(∑ i, FMAux.En Wt n (FMAux.wc W i) X) := ⟨_, rfl⟩
  have hl : ∀ l, |B'.Dab Wt s p.1 p.2 (mulX (FMAux.wc W l) (B'.basis l s)) X V| ≤
      (1 + 2 ^ n) * KBn l * bracket (B'.Vring s X V) ^ (2 * (n + 2)) * √(B'.M1 s X V) * E := by
    intro l
    refine (Dab_mulX_le Wt B' s (FMAux.contDiff_wc hW l) (FMAux.sm_basis B' l s) p.1 p.2
      (hE ▸ Real.sqrt_nonneg _) X (K := KBn l) (N := 2 * (n + 2)) (fun q hq W' => ?_)
      (fun u hu => ?_) V).trans ?_
    · refine (hKB l q B' hB' s hs X W').trans ?_
      have hq' := mem_miPairs_iff_ml.1 hq
      have hj := one_le_bracket (B'.Vring s X W')
      have h1 : KB l q ≤ KBn l := hKBn ▸ Finset.single_le_sum (f := fun q => KB l q)
        (fun q _ => hKB0 l q) (mem_miPairs_iff_ml.2 (by omega))
      have h2 : bracket (B'.Vring s X W') ^ (2 * (q.1.abs + q.2.abs + 2)) ≤
          bracket (B'.Vring s X W') ^ (2 * (n + 2)) := pow_le_pow_right₀ hj (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (pow_nonneg (bracket_pos _).le _)
        (hKBn0 l)) (Real.sqrt_nonneg _)
    · rw [hE, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (FMAux.le_En Wt _ X (by omega))).trans
        (sqrt_En_le_sum Wt W n X l)
    · have h2 : (1 + 2 ^ p.1.abs : ℝ) ≤ 1 + 2 ^ n := by
        gcongr; norm_num; omega
      have := hKBn0 l; have := Real.sqrt_nonneg (B'.M1 s X V)
      have := bracket_pos (B'.Vring s X V); have hE0 : 0 ≤ E := hE ▸ Real.sqrt_nonneg _
      calc (1 + 2 ^ p.1.abs) * KBn l * E * bracket (B'.Vring s X V) ^ (2 * (n + 2)) *
            √(B'.M1 s X V)
          ≤ (1 + 2 ^ n) * KBn l * E * bracket (B'.Vring s X V) ^ (2 * (n + 2)) *
            √(B'.M1 s X V) := by gcongr
        _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hl l).trans
    (le_of_eq ?_))
  rw [hE]
  simp only [Finset.sum_mul]

/-- **(P2)** For `β = 0`: `D_{α,0}P_m[V·∇_X F_M] − V·∇_X D_{α,0}F_M + Σₖᵢ φ₁^{|α|}∂^α∂ₖcᵢ
P_M[VₖΦᵢ]` is `≲ C̄_s⟨X⟩⁻¹⟨V̊⟩^N M₁^{1/2}(Σᵢ E_{|α|}(cᵢ))^{1/2}`. -/
theorem top_rest_le (α : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X V,
      |B'.Dab Wt s α 0 (B'.projMicro s (freeTransport (B'.FM s W))) X V -
          freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V +
          ∑ j : Fin 3, ∑ i : Fin 5, (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
            B'.projMacro s (Gf (some j, i) (B', s)) X V| ≤
        K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (2 * α.abs + 9) *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := by
  obtain ⟨K2, hK2, h2⟩ := Dab_sumK_rest_le B Wt (Kf := fun t j => j.1.projMacro j.2 (Gf t j))
    (fun t B' hB' s hs => sm_projMacro_Gf B Wt t hB' hs)
    (fun t a b => Dab_projMacro_Gf_le B Wt t a b) α
  obtain ⟨Cc, hCc⟩ := commutator_freeTransport B Wt α 0
  obtain ⟨KF, hKF0, hKF⟩ := Dab_FM_le B Wt α.abs
  set nP := ((miPairs (α.abs + MI.abs 0)).card : ℝ)
  refine ⟨|Cc| * nP * KF + K2, by positivity, fun B' hB' s hs W hW X V => ?_⟩
  have hSm : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.FM s W p.1 p.2) := FMAux.sm_FM B' s hW
  have hc := hCc B' hB' s hs (B'.FM s W) hSm X V
  rw [Dab_projMicro_ft_FM_eq B Wt hB' hs hW, ← ft_FM_sum B' s hW]
  obtain ⟨E, hE⟩ : ∃ E, E = √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ Real.sqrt_nonneg _
  have hC := B'.Cs_pos s X
  have hJ := bracket_pos X
  have hj1 := one_le_bracket (B'.Vring s X V)
  have hM := Real.sqrt_nonneg (B'.M1 s X V)
  -- the commutator
  have hsum : ∑ p ∈ miPairs (α.abs + MI.abs 0), (if p.1.abs + p.2.abs = α.abs + MI.abs 0 then
      |B'.Dab Wt s p.1 p.2 (B'.FM s W) X V| else 0) ≤
      nP * (KF * bracket (B'.Vring s X V) ^ (2 * (α.abs + 2)) * √(B'.M1 s X V) * E) := by
    have hb : ∀ p ∈ miPairs (α.abs + MI.abs 0), (if p.1.abs + p.2.abs = α.abs + MI.abs 0 then
        |B'.Dab Wt s p.1 p.2 (B'.FM s W) X V| else 0) ≤
        KF * bracket (B'.Vring s X V) ^ (2 * (α.abs + 2)) * √(B'.M1 s X V) * E := by
      intro p hp
      split_ifs with h
      · rw [FMAux.miabs_zero, add_zero] at hp
        exact hE ▸ hKF B' hB' s hs W hW X V p hp
      · have := bracket_pos (B'.Vring s X V); positivity
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcomm : |freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V -
      B'.Dab Wt s α 0 (freeTransport (B'.FM s W)) X V| ≤
      |Cc| * nP * KF * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (2 * α.abs + 9) *
        √(B'.M1 s X V) * E := by
    refine hc.trans ?_
    rw [Real.rpow_neg_one]
    have hp : bracket (B'.Vring s X V) * bracket (B'.Vring s X V) ^ (2 * (α.abs + 2)) ≤
        bracket (B'.Vring s X V) ^ (2 * α.abs + 9) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hj1 (by omega)
    have hnP : 0 ≤ nP := Nat.cast_nonneg _
    calc Cc * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) *
          ∑ p ∈ miPairs (α.abs + MI.abs 0), (if p.1.abs + p.2.abs = α.abs + MI.abs 0 then
            |B'.Dab Wt s p.1 p.2 (B'.FM s W) X V| else 0)
        ≤ |Cc| * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) *
          (nP * (KF * bracket (B'.Vring s X V) ^ (2 * (α.abs + 2)) * √(B'.M1 s X V) * E)) := by
          have h0 : 0 ≤ ∑ p ∈ miPairs (α.abs + MI.abs 0), (if p.1.abs + p.2.abs =
              α.abs + MI.abs 0 then |B'.Dab Wt s p.1 p.2 (B'.FM s W) X V| else 0) :=
            Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
          have := bracket_pos (B'.Vring s X V)
          calc _ ≤ |Cc| * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) *
                ∑ p ∈ miPairs (α.abs + MI.abs 0), (if p.1.abs + p.2.abs = α.abs + MI.abs 0 then
                  |B'.Dab Wt s p.1 p.2 (B'.FM s W) X V| else 0) := by
                gcongr; exact le_abs_self _
            _ ≤ _ := by gcongr
      _ = |Cc| * nP * KF * (B'.Cs s X * (bracket X)⁻¹) *
            (bracket (B'.Vring s X V) * bracket (B'.Vring s X V) ^ (2 * (α.abs + 2))) *
            √(B'.M1 s X V) * E := by ring
      _ ≤ _ := by gcongr
  have hr := h2 B' hB' s hs W hW X V
  rw [← hE] at hr
  have e : B'.Dab Wt s α 0 (freeTransport (B'.FM s W)) X V -
      B'.Dab Wt s α 0 (fun X V => ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V) X V -
      freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V +
      ∑ j : Fin 3, ∑ i : Fin 5, (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
        B'.projMacro s (Gf (some j, i) (B', s)) X V =
      -(freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V -
        B'.Dab Wt s α 0 (freeTransport (B'.FM s W)) X V) -
      (B'.Dab Wt s α 0 (fun X V => ∑ t, mulX (wT W t) (B'.projMacro s (Gf t (B', s))) X V) X V -
        ∑ j : Fin 3, ∑ i : Fin 5, (Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
          B'.projMacro s (Gf (some j, i) (B', s)) X V) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add hcomm hr).trans (le_of_eq ?_)
  rw [hE]
  ring

end MacroTr

end Background

end KineticTheory.Implosion
