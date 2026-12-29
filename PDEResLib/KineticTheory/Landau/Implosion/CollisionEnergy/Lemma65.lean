import PDEResLib.KineticTheory.Landau.Implosion.CollisionEnergy.T81Embedding
import PDEResLib.KineticTheory.Landau.Implosion.CollisionEnergy.L55Commutator

/-!
# BCGJVY (6.11): one weighted derivative of the linearized operator

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981, §6.2 (proof of Lemma 6.5).

`Dab_linColl_estimate'`: for `|α| + |β| ≤ k` and any `δ > 0`,
`⟨D_{α,β} L_M g, D_{α,β} g⟩_{Y_η} ≤ −C̄_γ‖P_m D_{α,β}g‖²_{Y_{Λ,η}} + δ‖D_{α,β}g‖²_{Y_{Λ,η}}
+ C_{k,δ} Σ_{|α'|+|β'| < |α|+|β|} ‖D_{α',β'}g‖²_{Y_{Λ,η}}`.

Proof (namespace `L65`), pointwise in `X`, with `m = ρ̄_s M₁^{1/2} = C̄_s³ Φ₀` (`L65.mm`):
`L_M g = N(m, g) + N(g, m)` (`linColl_eq_nonlinColl`), so
`D(L_M g) = L_M(Dg) + [D N(m, g) − N(m, Dg)] + [D N(g, m) − N(Dg, m)]`.

* the main term is Lemma 6.4 (`linColl_coercive_local`);
* the commutators are Lemma 5.5 (`L55.comm_right_core`, `L55.comm_left_core`; `m` is `LocDecay`,
  `L65.locDecay_mm`), with the factors `C̄_s^{−3}‖D_q m‖_{L²} ≲ 1` (`L65.l2_Dab_mm_le`) and
  `C̄_s^{−3}‖D_q m‖_σ ≲ C̄_s^{(γ+3)/2}` (`L65.sigma_Dab_mm_le`, (C.27)), and
  `C̄_s^{(γ+3)/2}‖h‖_{L²} ≲ ‖h‖_σ` (`L65.l2_le_sigma`, from (5.8));
* Young's inequality, then integration in `X` with the weight `⟨X⟩^η` (`L65.integral_sigma_eq`;
  the integrand is dominated by `σ`-norms, `L65.abs_slice_le`).

Also here (moved from `MicroCollision.lean` 2026-11-16, since they are downstream of Lemma 5.5):

* `Dab_linColl_estimate`: (6.11) (= `Dab_linColl_estimate'`);
* `linColl_Yk_estimate` (proved from `Dab_linColl_estimate` with `δ = C̄_γ/12`,
  `isPhaseRegular_projMacro` and the commutator (C.15) `commutator_projMacro_YLam` of
  `Spaces.lean`): BCGJVY Lemma 6.5, first claim (with the lower-order term
  `1_{k>0} C_k ‖g‖²_{Y^{k−1}_{Λ,η}}`). The algebra: `−‖P_m Dg‖² ≤ −(5/11)‖Dg‖² + ‖D P_M g‖² +
  5‖[D, P_M] g‖²` from the quadratic triangle inequalities `YLamNormSq_add_le_mc`,
  `YLamNormSq_sub_le_mc` (`t = 6/5`, `1/5`), and `yCoeff_le_fact_mc` for the lower-order sums;
* `landau_hk_coercive` (from `linColl_Yk_estimate`, `YkLamNormSq_pred_le` and the finiteness
  `YkLamNormSq_lt_top`): BCGJVY Lemma 6.5, second claim, exactly in the form of the field
  `CollisionYEstimates.hk_coercive`, with `ν_k = min(1, C̄_γ/(12(C_k + 1)))`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_bracket)

variable {γ : ℝ}

namespace L65

open KineticTheory.Implosion.PhaseCalc
open KineticTheory.Implosion.PhaseEmbedding (Idx ed)

/-! ### The Maxwellian factor `m = ρ̄_s M₁^{1/2}` -/

/-- `m = ρ̄_s M₁^{1/2}` (the second argument of `N` in `L_M g = N(m, g) + N(g, m)`). -/
def mm (B' : Background) (s : ℝ) : PhaseFn := fun X V ↦ B'.rhoS s X * √(B'.M1 s X V)

/-- `mm B' s` equals `mulX (fun X ↦ B'.Cs s X ^ 3) (B'.basis 0 s)`. -/
theorem mm_eq_mulX (B' : Background) (s : ℝ) :
    mm B' s = mulX (fun X ↦ B'.Cs s X ^ 3) (B'.basis 0 s) := by
  funext X V
  simp [mm, mulX, Background.basis, refPoly, Background.rhoS]

/-- `(1 + |V|)^N M₁^{1/2}` is bounded, locally uniformly in `X`. -/
theorem sqrtM1_weight_le (B' : Background) (s : ℝ) (N : ℕ) (R : ℝ) :
    ∃ C, ∀ X V, ‖X‖ ≤ R → (1 + ‖V‖) ^ N * √(B'.M1 s X V) ≤ C := by
  obtain ⟨K, hK0, hK⟩ := Background.SpAux.norm_V_le B'
  obtain ⟨Cμ, hCμ⟩ := Background.FMAux.bracket_pow_sqrt_mu_le N
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Vel 3) R).exists_bound_of_continuousOn
    (Background.SpAux.contDiff_Cs B' s).continuous.continuousOn
  obtain ⟨A', hA'⟩ := (isCompact_closedBall (0 : Vel 3) R).exists_bound_of_continuousOn
    ((L55.contDiff_Cs_inv B' s).pow 3).continuous.sqrt.continuousOn
  refine ⟨(1 + K * |A|) ^ N * |A'| * |Cμ|, fun X V hX ↦ ?_⟩
  have hXb : X ∈ Metric.closedBall (0 : Vel 3) R := by simpa using hX
  have hC := B'.Cs_pos s X
  have hCA : B'.Cs s X ≤ |A| := by
    have := hA X hXb; rw [Real.norm_of_nonneg hC.le] at this; exact this.trans (le_abs_self _)
  have hCA' : √((B'.Cs s X)⁻¹ ^ 3) ≤ |A'| := by
    have := hA' X hXb
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this; exact this.trans (le_abs_self _)
  set w := B'.Vring s X V
  have hJ : 1 ≤ bracket w := one_le_bracket w
  have hV := hK B' ⟨rfl, rfl⟩ s X V
  have h1 : 1 + ‖V‖ ≤ (1 + K * |A|) * bracket w := by
    have : K * B'.Cs s X * bracket w ≤ K * |A| * bracket w := by gcongr
    nlinarith
  have hmu : 0 ≤ mu w := by unfold mu maxwellian; positivity
  have hM : √(B'.M1 s X V) = √((B'.Cs s X)⁻¹ ^ 3) * √(mu w) := by
    rw [B'.M1_eq_mu, Real.sqrt_mul (by positivity)]
  have hμ : bracket w ^ N * √(mu w) ≤ |Cμ| := (hCμ w).trans (le_abs_self _)
  rw [hM]
  calc (1 + ‖V‖) ^ N * (√((B'.Cs s X)⁻¹ ^ 3) * √(mu w))
      ≤ ((1 + K * |A|) * bracket w) ^ N * (√((B'.Cs s X)⁻¹ ^ 3) * √(mu w)) := by
        gcongr
    _ = (1 + K * |A|) ^ N * √((B'.Cs s X)⁻¹ ^ 3) * (bracket w ^ N * √(mu w)) := by
        rw [mul_pow]; ring
    _ ≤ (1 + K * |A|) ^ N * |A'| * |Cμ| := by gcongr

/-- `LocDecay` from bounds on coordinate derivatives. -/
theorem locDecay_of_ddL {g : PhaseFn} (hg : Sm g)
    (h : ∀ (l : List (Vel 3 × Vel 3)) (m : ℕ) (R : ℝ), ∃ C : ℝ, ∀ X V, ‖X‖ ≤ R →
      (1 + ‖V‖) ^ m * |ddL l g X V| ≤ C) : LocDecay (jt g) := by
  refine ⟨hg, fun n m R ↦ ?_⟩
  choose C hC using fun r : Fin n → Idx ↦ h (List.ofFn fun i ↦ ed (r i)) m R
  refine ⟨∑ r, |C r|, fun X V hX ↦ ?_⟩
  have hV : 0 ≤ (1 + ‖V‖) ^ m := by positivity
  have e : ∀ r : Fin n → Idx, iteratedFDeriv ℝ n (jt g) (X, V) (fun k ↦ ed (r k)) =
      ddL (List.ofFn fun i ↦ ed (r i)) g X V := fun r ↦ by
    rw [ddL_eq hg, PDEResLib.iteratedFDeriv_ofFn_get]
  calc (1 + ‖V‖) ^ m * ‖iteratedFDeriv ℝ n (jt g) (X, V)‖
      ≤ (1 + ‖V‖) ^ m * ∑ r : Fin n → Idx,
          |iteratedFDeriv ℝ n (jt g) (X, V) (fun k ↦ ed (r k))| :=
        mul_le_mul_of_nonneg_left (Implosion.norm_le_sum_ed _) hV
    _ = ∑ r : Fin n → Idx, (1 + ‖V‖) ^ m * |ddL (List.ofFn fun i ↦ ed (r i)) g X V| := by
        rw [Finset.mul_sum]; simp_rw [e]
    _ ≤ ∑ r, |C r| := Finset.sum_le_sum fun r _ ↦ (hC r X V hX).trans (le_abs_self _)

/-- `M₁^{1/2}` is `LocDecay`. -/
theorem locDecay_smP (B' : Background) (s : ℝ) : LocDecay (jt (L55.smP B' s)) := by
  refine locDecay_of_ddL (L55.sm_smP B' s) fun l m R ↦ ?_
  obtain ⟨C, k, hC⟩ := (L55.locPoly_Rl B' s l).2 0 R
  obtain ⟨Cw, hCw⟩ := sqrtM1_weight_le B' s (m + k) R
  refine ⟨|C| * |Cw|, fun X V hX ↦ ?_⟩
  rw [L55.ddL_smP, Pi.mul_apply, Pi.mul_apply, abs_mul, abs_of_pos (L55.smP_pos B' s X V)]
  have h1 := hC X V hX
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hV : 0 ≤ (1 + ‖V‖) := by positivity
  have h2 := hCw X V hX
  have hs0 := (L55.smP_pos B' s X V).le
  calc (1 + ‖V‖) ^ m * (L55.smP B' s X V * |L55.Rl B' s l X V|)
      ≤ (1 + ‖V‖) ^ m * (L55.smP B' s X V * (|C| * (1 + ‖V‖) ^ k)) := by
        gcongr; exact h1.trans (by gcongr; exact le_abs_self _)
    _ = |C| * ((1 + ‖V‖) ^ (m + k) * √(B'.M1 s X V)) := by
        rw [pow_add]; simp only [L55.smP]; ring
    _ ≤ |C| * |Cw| := by gcongr; exact h2.trans (le_abs_self _)

/-- `m = ρ̄_s M₁^{1/2}` is `LocDecay` (although not phase-regular: `ρ̄_s` does not decay). -/
theorem locDecay_mm (B' : Background) (s : ℝ) : LocDecay (jt (mm B' s)) := by
  have h := (locDecay_smP B' s).mul
    (LocPoly.comp_fst (d := 3) ((Background.SpAux.contDiff_Cs B' s).pow 3))
  have e : jt (mm B' s) = fun p ↦ jt (L55.smP B' s) p * B'.Cs s p.1 ^ 3 := by
    funext p; simp only [mm, L55.smP, Background.rhoS]; ring
  rw [e]; exact h

/-! ### Weighted derivatives of `m` ((C.27)) -/

/-- The symbol bound `|φ₁^{|l|} ∂^l C̄_s³| ≲ C̄_s³` for `|l| ≤ n`, uniformly over siblings and
`s ≥ 0`. -/
theorem coef_Cs3_le (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X (l : List (Fin 3)), l.length ≤ n →
      |Wt.φ X ^ l.length * dXL l (fun Y ↦ B'.Cs s Y ^ 3) X| ≤ K * B'.Cs s X ^ 3 := by
  have hS := (Background.SpAux.symb_Cs B).pow (fun j X ↦ (j.1.Cs_pos j.2 X).le) 3
  choose A hA using hS.2
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  refine ⟨∑ k ∈ Finset.range (n + 1), |A k| * |Cφ| ^ k, by positivity,
    fun B' hB' s hs X l hl ↦ ?_⟩
  have hJ := bracket_pos X
  have hC := B'.Cs_pos s X
  have hφ0 : 0 ≤ Wt.φ X := (mul_pos hcφ hJ).le.trans (hφ X).1
  have hφ1 : Wt.φ X ≤ |Cφ| * bracket X := (hφ X).2.trans (by gcongr; exact le_abs_self _)
  have h1 := abs_dXL_le ((Background.SpAux.contDiff_Cs B' s).pow 3) l X
  have h2 : ‖iteratedFDeriv ℝ l.length (fun Y ↦ B'.Cs s Y ^ 3) X‖ ≤
      A l.length * B'.Cs s X ^ 3 * (bracket X)⁻¹ ^ l.length := hA l.length (B', s) ⟨hB', hs⟩ X
  have hk : |A l.length| * |Cφ| ^ l.length ≤
      ∑ k ∈ Finset.range (n + 1), |A k| * |Cφ| ^ k :=
    Finset.single_le_sum (f := fun k ↦ |A k| * |Cφ| ^ k) (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 (by omega))
  rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0 _)]
  calc Wt.φ X ^ l.length * |dXL l (fun Y ↦ B'.Cs s Y ^ 3) X|
      ≤ (|Cφ| * bracket X) ^ l.length * (|A l.length| * B'.Cs s X ^ 3 * (bracket X)⁻¹ ^ l.length) :=
          by
        gcongr
        exact h1.trans (h2.trans (by gcongr; exact le_abs_self _))
    _ = |A l.length| * |Cφ| ^ l.length * B'.Cs s X ^ 3 := by
        rw [mul_pow, inv_pow]; field_simp
    _ ≤ _ := by gcongr

/-- **The expansion of `D_{a,b} m`**: `D_{a,b}(C̄_s³ Φ₀) = Σₜ cₜ D_{pₜ}Φ₀` with `|cₜ| ≲ C̄_s³`
and `pₜ ∈ miPairs (|a| + |b|)` (Leibniz in `X`, `FMAux.Dab_mulX_eq`). -/
theorem Dab_mm_repr (B : Background) (Wt : SpatialWeight) (a b : MI) :
    ∃ (K : ℝ) (N : ℕ) (pp : Option (Fin N) → MI × MI), 0 ≤ K ∧
      (∀ t, pp t ∈ miPairs (a.abs + b.abs)) ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
        ∃ c : Option (Fin N) → ℝ, (∀ t, |c t| ≤ K * B'.Cs s X ^ 3) ∧
          ∀ V, B'.Dab Wt s a b (mm B' s) X V =
            ∑ t, c t * B'.Dab Wt s (pp t).1 (pp t).2 (B'.basis 0 s) X V := by
  obtain ⟨K, hK0, hK⟩ := coef_Cs3_le B Wt (a.abs + b.abs)
  set L := partsNR (lX a)
  refine ⟨K, L.length, fun t ↦ t.elim ((0 : MI), b) fun j ↦ (cnt L[j.val].2, b), hK0, ?_, ?_⟩
  · rintro (_ | j)
    · exact PhaseCalc.mem_miPairs.2 (by simp [Background.FMAux.miabs_zero])
    · have hc := Background.FMAux.cnt_le_of_parts (List.getElem_mem j.isLt)
      rw [length_lX] at hc
      exact PhaseCalc.mem_miPairs.2 (by change (cnt L[j.val].2).abs + b.abs ≤ a.abs + b.abs; omega)
  intro B' hB' s hs X
  have hw : ContDiff ℝ ∞ (fun Y ↦ B'.Cs s Y ^ 3) := (Background.SpAux.contDiff_Cs B' s).pow 3
  refine ⟨fun t ↦ t.elim (Wt.φ X ^ a.abs * dXL (lX a) (fun Y ↦ B'.Cs s Y ^ 3) X)
    fun j ↦ Wt.φ X ^ L[j.val].1.length * dXL L[j.val].1 (fun Y ↦ B'.Cs s Y ^ 3) X, ?_, ?_⟩
  · rintro (_ | j)
    · have h := hK B' hB' s hs X (lX a) (by rw [length_lX]; omega)
      rw [length_lX] at h
      exact h
    · obtain ⟨-, -, h3⟩ := partsNR_spec (lX a) _ (List.getElem_mem j.isLt)
      rw [length_lX] at h3
      exact hK B' hB' s hs X _ (by omega)
  · intro V
    rw [mm_eq_mulX, Background.FMAux.Dab_mulX_eq B' Wt s hw (Background.FMAux.sm_basis B' 0 s),
      Fintype.sum_option]
    rfl

/-- **`C̄_s^{−3}‖D_q m‖_{L²_V} ≲ 1`**: `‖D_{a,b} m(X)‖²_{L²_V} ≲ C̄_s⁶`. -/
theorem l2_Dab_mm_le (B : Background) (Wt : SpatialWeight) (a b : MI) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
      l2NormSq (B'.Dab Wt s a b (mm B' s) X) ≤ ENNReal.ofReal (K * (B'.Cs s X ^ 3) ^ 2) := by
  obtain ⟨K, N, pp, hK0, hpp, hrep⟩ := Dab_mm_repr B Wt a b
  obtain ⟨K2, hK20, hK2⟩ := Background.FMAux.basis_Dab_L2 B Wt (a.abs + b.abs)
  refine ⟨(Fintype.card (Option (Fin N)) : ℝ) ^ 2 * K2 * K ^ 2, by positivity,
    fun B' hB' s hs X ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := hrep B' hB' s hs X
  have hC := B'.Cs_pos s X
  unfold l2NormSq
  simp_rw [he]
  refine (Background.FMAux.lint_sq_sum_le c _ (fun t ↦ Background.FMAux.cont_Dab_slice B' Wt s
    _ _ (Background.FMAux.sm_basis B' 0 s) X) hK20 (fun t ↦ hK2 B' hB' s hs X 0 (pp t) (hpp t))
    (E := ENNReal.ofReal ((K * B'.Cs s X ^ 3) ^ 2)) fun t ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc t) 2
  · rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **(C.27) for `m`**: `‖D_{a,b} m(X)‖²_σ ≲ C̄_s⁶ C̄_s^{γ+3}`. -/
theorem sigma_Dab_mm_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (a b : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
      B'.sigmaNormSq Q s X (B'.Dab Wt s a b (mm B' s) X) ≤
        ENNReal.ofReal (K * (B'.Cs s X ^ 3) ^ 2 * B'.Cs s X ^ (Q.γ + 3)) := by
  obtain ⟨K, N, pp, hK0, hpp, hrep⟩ := Dab_mm_repr B Wt a b
  obtain ⟨Cψ, hCψ0, hCψ⟩ := Background.FMAux.sigma_Dab_basis_le B Q Wt (a.abs + b.abs)
  set n : ℝ := (Fintype.card (Option (Fin N)) : ℝ)
  refine ⟨n * (n * (K ^ 2 * Cψ)), by positivity, fun B' hB' s hs X ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := hrep B' hB' s hs X
  have hC := B'.Cs_pos s X
  have e : B'.Dab Wt s a b (mm B' s) X = fun V ↦
      ∑ t, c t * B'.Dab Wt s (pp t).1 (pp t).2 (B'.basis 0 s) X V := funext he
  rw [e]
  refine (Background.FMAux.sigma_sum_le B' Q s X c _ fun t ↦
    Background.FMAux.isSchwartzFn_Dab_basis B' Wt hs 0 (pp t).1 (pp t).2 X).trans ?_
  calc (Fintype.card (Option (Fin N)) : ℝ≥0∞) * ∑ t, ENNReal.ofReal (c t ^ 2) *
        B'.sigmaNormSq Q s X (B'.Dab Wt s (pp t).1 (pp t).2 (B'.basis 0 s) X)
      ≤ (Fintype.card (Option (Fin N)) : ℝ≥0∞) * ∑ _t : Option (Fin N),
          ENNReal.ofReal ((K * B'.Cs s X ^ 3) ^ 2) *
            (ENNReal.ofReal Cψ * ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3))) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun t _ ↦ mul_le_mul' ?_ ?_) _
        · exact ENNReal.ofReal_le_ofReal (by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc t) 2)
        · exact hCψ B' hB' s hs X 0 (pp t) (hpp t)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hCψ0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [n]; ring

/-! ### `L²` versus `σ` -/

/-- `C̄_s^{γ+3} ‖h‖²_{L²} ≲ ‖h‖²_σ` (the lower half of (5.8), `Λ ≥ C̄_s^{γ+3}`). -/
theorem l2_le_sigma (hγ : 0 ≤ γ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c → ∀ (u : Vel 3) (h : Vel 3 → ℝ),
    IsSchwartzFn h → ENNReal.ofReal (c ^ (γ + 3)) * l2NormSq h ≤
      ENNReal.ofReal K * sigmaLocSq γ c u h := by
  obtain ⟨C, hC, hlam⟩ := T81.lam_le_sigmaLocSq hγ
  refine ⟨C, hC.le, fun c hc u h hh ↦ (le_trans ?_ (hlam c hc u h hh))⟩
  unfold l2NormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun V ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold LamLoc
  have h1 : 1 ≤ bracket (ringV c u V) ^ (γ + 2) :=
    Real.one_le_rpow (one_le_bracket _) (by linarith)
  have h2 : 0 ≤ c ^ (γ + 3) := by positivity
  nlinarith

/-! ### Smoothness and integrability of `D_{α,β} N(f, g)` -/

section Landau

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)

/-- `N(f, g) = Σ_d Tm_d(f, g)` as phase functions ((5.10) in phase-space coordinates). -/
theorem nonlinColl_eq_list (B' : Background) (s : ℝ) {f g : PhaseFn} (hf : LocDecay (jt f))
    (hg : LocDecay (jt g)) : B'.nonlinColl (landau γ hγ hc ht) s f g =
      (L55.Dl.map fun d ↦ L55.Tm B' s γ d f g).sum :=
  funext fun Y ↦ funext fun W ↦ by
    rw [L55.nonlinColl_eq_Tm B' s hγ hc ht hf hg, L55.list_sum_apply]

/-- `N(f, g)` is smooth for `LocDecay` arguments. -/
theorem sm_nonlinColl (B' : Background) (s : ℝ) {f g : PhaseFn} (hf : LocDecay (jt f))
    (hg : LocDecay (jt g)) : Sm (B'.nonlinColl (landau γ hγ hc ht) s f g) := by
  rw [nonlinColl_eq_list hγ hc ht B' s hf hg]
  exact Sm.list_sum fun F hF ↦ by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hF; exact L55.sm_Tm hγ B' s d hf hg.1

/-- `D_{α,β} g(X, ·)` is Schwartz for `LocDecay` `g`. -/
theorem isSchwartzFn_Dab_locDecay (Wt : SpatialWeight) (B' : Background) (s : ℝ) {g : PhaseFn}
    (hg : LocDecay (jt g)) (α β : MI) (X : Vel 3) : IsSchwartzFn (B'.Dab Wt s α β g X) := by
  have e : B'.Dab Wt s α β g X = fun V ↦ L55.wt B' Wt s (PhaseEmbedding.idxList α β) X *
      ddL ((PhaseEmbedding.idxList α β).map ed) g X V :=
    funext fun V ↦ L55.Dab_eq_wt_ddL Wt hg.1 B' s α β X V
  rw [e]
  exact isSchwartzFn_const_mul (L55.isSchwartzFn_of_locDecay (L55.locDecay_ddL hg _) X) _

/-- **Integrability of `D_{α,β} N(f, g)(X, ·) h`** for `LocDecay` `f`, `g` and Schwartz `h`
(the commutator `D N(f, g) − N(f, D g)` is a finite sum of terms integrable against `h`,
`L55.comm_right_terms`, `L55.term_bound`). -/
theorem integrable_Dab_nonlinColl_mul (Wt : SpatialWeight) (B : Background) (α β : MI) :
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g : PhaseFn, LocDecay (jt f) → LocDecay (jt g) →
    ∀ h : Vel 3 → ℝ, IsSchwartzFn h → ∀ X,
      Integrable fun V ↦ B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V * h V := by
  intro B' hB' s hs f g hf hg h hh X
  set n := α.abs + β.abs
  set t₀ := PhaseEmbedding.idxList α β
  have hn : t₀.length = n := by rw [← L55.abs_aX_add_aV, L55.aX_idxList, L55.aV_idxList]
  obtain ⟨CI, hCI, -, hCIeq⟩ := L55.comm_right_terms Wt hγ t₀
  choose K hK0 hK using fun d : ℝ × L55.Pc × L55.Sl ↦ L55.term_bound Wt hγ B n d.2.1 d.2.2
  have hl₀ : LocDecay (jt (ddL (t₀.map ed) g)) := L55.locDecay_ddL hg _
  have hSm : Sm (L55.Dl.map fun d ↦ L55.Tm B' s γ d f g).sum := Sm.list_sum fun F hF ↦ by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hF; exact L55.sm_Tm hγ B' s d hf hg.1
  have hId : ∀ V, B'.Dab Wt s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V -
      B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V =
      (L55.Dl.map fun d ↦ (CI.map fun p ↦ L55.CT Wt γ B' s d f g p X V).sum).sum := by
    intro V
    have e2 : B'.nonlinColl (landau γ hγ hc ht) s f (B'.Dab Wt s α β g) X V =
        L55.wt B' Wt s t₀ X * B'.nonlinColl (landau γ hγ hc ht) s f (ddL (t₀.map ed) g) X V :=
      L55.nonlinColl_smul_right hγ hc ht B' s f _ _ _ X
        (fun W ↦ L55.Dab_eq_wt_ddL Wt hg.1 B' s α β X W) V
    rw [nonlinColl_eq_list hγ hc ht B' s hf hg, e2, L55.Dab_eq_wt_ddL Wt hSm,
      L55.ddL_list_sum L55.Dl (fun d _ ↦ L55.sm_Tm hγ B' s d hf hg.1),
      L55.list_sum_apply, L55.nonlinColl_eq_Tm B' s hγ hc ht hf hl₀, L55.list_mul_sum,
      L55.list_mul_sum, L55.list_sum_sub]
    refine congrArg List.sum (List.map_congr_left fun d _ ↦ ?_)
    exact hCIeq B' s d f g hf hg.1 X V
  have hterm : ∀ d, ∀ p ∈ CI, Integrable (fun V ↦ L55.CT Wt γ B' s d f g p X V * h V) := by
    intro d p hp
    obtain ⟨q, hq, h1, h2, -⟩ := hCI p hp
    have l1 := L55.mem_splits_length hq
    have l2 := L55.mem_splits_length h2
    exact (hK d B' hB' s hs X f g hf hg d.1 p.1 p.2 (by rw [h1]; omega) (by omega) (by omega)
      h hh).1
  have hA : Integrable fun V ↦
      (L55.Dl.map fun d ↦ (CI.map fun p ↦ L55.CT Wt γ B' s d f g p X V * h V).sum).sum :=
    (L55.integral_list_sum L55.Dl fun d _ ↦
      (L55.integral_list_sum CI fun p hp ↦ hterm d p hp).1).1
  have hB := T81.integrable_nonlinColl_mul hγ hc ht B' s X (g := B'.Dab Wt s α β g)
    (L55.isSchwartzFn_of_locDecay hf X) (isSchwartzFn_Dab_locDecay Wt B' s hg α β X) hh
  refine (hA.add hB).congr (Filter.Eventually.of_forall fun V ↦ ?_)
  have e2 : (L55.Dl.map fun d ↦ (CI.map fun p ↦ L55.CT Wt γ B' s d f g p X V * h V).sum).sum =
      (L55.Dl.map fun d ↦ (CI.map fun p ↦ L55.CT Wt γ B' s d f g p X V).sum).sum * h V := by
    simp only [L55.list_sum_mul]
  simp only [Pi.add_apply]
  rw [e2, ← hId V]; ring

end Landau

/-! ### Real-valued pointwise factors -/

/-- Assume `0 ≤ γ`, `0 < c`, and `h` is a Schwartz function. Then `sigmaLocSq γ c u h` is finite.
-/
theorem sigmaLocSq_ne_top (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (u : Vel 3) {h : Vel 3 → ℝ}
    (hh : IsSchwartzFn h) : sigmaLocSq γ c u h ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (landauDissNormSq_lt_top hγ (isSchwartzFn_ref hh hc.ne' u)).ne

/-- `sigmaLoc γ c u h ^ 2` equals `(sigmaLocSq γ c u h).toReal`. -/
theorem sigmaLoc_sq (c : ℝ) (u : Vel 3) (h : Vel 3 → ℝ) :
    sigmaLoc γ c u h ^ 2 = (sigmaLocSq γ c u h).toReal := Real.sq_sqrt ENNReal.toReal_nonneg

/-- `sigmaLoc γ c u h` is nonnegative. -/
theorem sigmaLoc_nonneg (c : ℝ) (u : Vel 3) (h : Vel 3 → ℝ) : 0 ≤ sigmaLoc γ c u h :=
  Real.sqrt_nonneg _

/-- `‖h‖_{L²} C̄_s^{(γ+3)/2} ≲ ‖h‖_σ` (real form of `l2_le_sigma`). -/
theorem l2Norm_mul_le (hγ : 0 ≤ γ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c → ∀ (u : Vel 3)
    (h : Vel 3 → ℝ), IsSchwartzFn h → l2Norm h * √(c ^ (γ + 3)) ≤ √K * sigmaLoc γ c u h := by
  obtain ⟨K, hK0, hK⟩ := l2_le_sigma hγ
  refine ⟨K, hK0, fun c hc u h hh ↦ ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (sigmaLocSq_ne_top hγ hc u hh)) (hK c hc u h hh)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hK0] at h1
  unfold l2Norm sigmaLoc
  rw [← Real.sqrt_mul ENNReal.toReal_nonneg, ← Real.sqrt_mul hK0]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **`C̄_s^{−3}‖D_q m‖_{L²_V} ≲ 1`**, uniformly over `q ∈ miPairs n`. -/
theorem l2_mm_factor (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X, ∀ q ∈ miPairs n,
      (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤ K := by
  choose K hK0 hK using fun q : MI × MI ↦ l2_Dab_mm_le B Wt q.1 q.2
  refine ⟨∑ q ∈ miPairs n, √(K q), by positivity, fun B' hB' s hs X q hq ↦ ?_⟩
  have hC := B'.Cs_pos s X
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK q B' hB' s hs X)
  rw [ENNReal.toReal_ofReal (by have := hK0 q; positivity)] at h1
  have h2 : l2Norm (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤ √(K q) * B'.Cs s X ^ 3 := by
    unfold l2Norm
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B'.Cs s X ^ 3), ← Real.sqrt_mul (hK0 q)]
    exact Real.sqrt_le_sqrt h1
  have h3 : √(K q) ≤ ∑ q ∈ miPairs n, √(K q) :=
    Finset.single_le_sum (f := fun q ↦ √(K q)) (fun _ _ ↦ Real.sqrt_nonneg _) hq
  calc (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1 q.2 (mm B' s) X)
      ≤ (B'.Cs s X)⁻¹ ^ 3 * (√(K q) * B'.Cs s X ^ 3) := by gcongr
    _ = √(K q) := by field_simp
    _ ≤ _ := h3

/-- **`C̄_s^{−3}‖D_q m‖_σ ≲ C̄_s^{(γ+3)/2}`** ((C.27)), uniformly over `q ∈ miPairs n`. -/
theorem sigma_mm_factor (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X, ∀ q ∈ miPairs n,
      (B'.Cs s X)⁻¹ ^ 3 * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤
        K * √(B'.Cs s X ^ (γ + 3)) := by
  choose K hK0 hK using fun q : MI × MI ↦ sigma_Dab_mm_le B (landau γ hγ hc ht) Wt q.1 q.2
  refine ⟨∑ q ∈ miPairs n, √(K q), by positivity, fun B' hB' s hs X q hq ↦ ?_⟩
  have hC := B'.Cs_pos s X
  have h0 := hK q B' hB' s hs X
  rw [sigmaNormSq_landau, landau_γ] at h0
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
  rw [ENNReal.toReal_ofReal (by have := hK0 q; positivity)] at h1
  have h2 : sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤
      √(K q) * B'.Cs s X ^ 3 * √(B'.Cs s X ^ (γ + 3)) := by
    unfold sigmaLoc
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B'.Cs s X ^ 3), ← Real.sqrt_mul (hK0 q),
      ← Real.sqrt_mul (by have := hK0 q; positivity)]
    exact Real.sqrt_le_sqrt h1
  have h3 : √(K q) ≤ ∑ q ∈ miPairs n, √(K q) :=
    Finset.single_le_sum (f := fun q ↦ √(K q)) (fun _ _ ↦ Real.sqrt_nonneg _) hq
  calc (B'.Cs s X)⁻¹ ^ 3 * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 (mm B' s) X)
      ≤ (B'.Cs s X)⁻¹ ^ 3 * (√(K q) * B'.Cs s X ^ 3 * √(B'.Cs s X ^ (γ + 3))) := by gcongr
    _ = √(K q) * √(B'.Cs s X ^ (γ + 3)) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Leibniz pairs -/

/-- The strictly lower pairs `|α'| + |β'| < |α| + |β|`. -/
def low (α β : MI) : Finset (MI × MI) :=
  (miPairs (α.abs + β.abs)).filter fun p ↦ p.1.abs + p.2.abs < α.abs + β.abs

/-- If `q ∈ leibnizPairs α β`, then `q.1` belongs to `miPairs (α.abs + β.abs)` and `q.2` belongs
to `miPairs (α.abs + β.abs)` and if `q.1` differs from `(α, β)`, then `q.1` belongs to `low α β`
and if `q.2` differs from `(α, β)`, then `q.2` belongs to `low α β`. -/
theorem mem_leibniz {α β : MI} {q : (MI × MI) × (MI × MI)} (hq : q ∈ leibnizPairs α β) :
    q.1 ∈ miPairs (α.abs + β.abs) ∧ q.2 ∈ miPairs (α.abs + β.abs) ∧
      (q.1 ≠ (α, β) → q.1 ∈ low α β) ∧ (q.2 ≠ (α, β) → q.2 ∈ low α β) := by
  simp only [leibnizPairs, Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨h1, h2⟩, h⟩ := hq
  refine ⟨h1, h2, fun hne ↦ Finset.mem_filter.2 ⟨h1, ?_⟩,
    fun hne ↦ Finset.mem_filter.2 ⟨h2, ?_⟩⟩
  · exact T81.abs_lt_of_ne (p := (α, β)) (fun i ↦ by have := h i; simp only; omega)
      (fun i ↦ by have := h i; simp only; omega) hne
  · exact T81.abs_lt_of_ne (p := (α, β)) (fun i ↦ by have := h i; simp only; omega)
      (fun i ↦ by have := h i; simp only; omega) hne

/-- Young: `A x y ≤ (δ/(2M)) y² + (M A²/(2δ)) x²`. -/
theorem mul_mul_le_div_mul_sq_add_div_mul_sq {A x y δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    A * x * y ≤ δ / (2 * M) * y ^ 2 + M * A ^ 2 / (2 * δ) * x ^ 2 := by
  have h := sq_nonneg (δ * y - M * A * x)
  have e : δ / (2 * M) * y ^ 2 + M * A ^ 2 / (2 * δ) * x ^ 2 - A * x * y =
      (δ * y - M * A * x) ^ 2 / (2 * δ * M) := by field_simp; ring
  have : 0 ≤ (δ * y - M * A * x) ^ 2 / (2 * δ * M) := by positivity
  linarith

/-- Young's inequality summed over a finite set (`|T| ≤ M`, `xᵢ² ≤ S`), and the crude bound. -/
theorem mul_sum_mul_le_and_le {ι : Type*} (T : Finset ι) {x : ι → ℝ} {y A δ M S : ℝ}
    (_hx : ∀ i ∈ T, 0 ≤ x i) (_hy : 0 ≤ y) (hA : 0 ≤ A) (hδ : 0 < δ) (hM : (T.card : ℝ) ≤ M)
    (hM0 : 0 < M) (hS0 : 0 ≤ S) (hS : ∀ i ∈ T, x i ^ 2 ≤ S) :
    A * ∑ i ∈ T, x i * y ≤ δ / 2 * y ^ 2 + M ^ 2 * A ^ 2 / (2 * δ) * S ∧
      A * ∑ i ∈ T, x i * y ≤ A * M * (S + y ^ 2) := by
  constructor
  · rw [Finset.mul_sum]
    calc ∑ i ∈ T, A * (x i * y)
        ≤ ∑ i ∈ T, (δ / (2 * M) * y ^ 2 + M * A ^ 2 / (2 * δ) * S) :=
          Finset.sum_le_sum fun i hi ↦ by
            have h1 := mul_mul_le_div_mul_sq_add_div_mul_sq (A := A) (x := x i) (y := y) hδ hM0
            have h2 : M * A ^ 2 / (2 * δ) * x i ^ 2 ≤ M * A ^ 2 / (2 * δ) * S :=
              mul_le_mul_of_nonneg_left (hS i hi) (by positivity)
            linarith
      _ = T.card * (δ / (2 * M) * y ^ 2) + T.card * (M * A ^ 2 / (2 * δ) * S) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
            nsmul_eq_mul]
      _ ≤ M * (δ / (2 * M) * y ^ 2) + M * (M * A ^ 2 / (2 * δ) * S) := by
          gcongr
      _ = _ := by field_simp
  · rw [Finset.mul_sum]
    calc ∑ i ∈ T, A * (x i * y) ≤ ∑ _i ∈ T, A * (S + y ^ 2) :=
          Finset.sum_le_sum fun i hi ↦ by
            have := hS i hi
            have : x i * y ≤ x i ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x i - y)]
            exact mul_le_mul_of_nonneg_left (by linarith) hA
      _ = T.card * (A * (S + y ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (A * (S + y ^ 2)) := by gcongr
      _ = _ := by ring

/-- If `F` is jointly smooth and `G` is jointly smooth, then `B'.Dab Wt s α β (fun Y W ↦ F Y W +
G Y W) X V` equals `B'.Dab Wt s α β F X V + B'.Dab Wt s α β G X V`. -/
theorem Dab_add' (B' : Background) (Wt : SpatialWeight) (s : ℝ) {F G : PhaseFn} (hF : Sm F)
    (hG : Sm G) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (fun Y W ↦ F Y W + G Y W) X V =
      B'.Dab Wt s α β F X V + B'.Dab Wt s α β G X V := by
  have e : (fun Y W ↦ F Y W + G Y W) = F + G := rfl
  unfold Background.Dab
  rw [e, pdXV_add hF hG]
  simp only [Pi.add_apply]; ring

/-! ### The pointwise estimate -/

section Slice

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)

include hc ht in
/-- Bound of the two main terms, with the derivative on one of the arguments of `N` (step in the
proof of `slice_est`). -/
private theorem slice_est_hmain' {Wt : SpatialWeight} {B : Background} {α β : MI} {n : ℕ}
    (hn_def : n = α.abs + β.abs) {L : CollisionOperator} (hL_def : L = landau γ hγ hc ht) {C0 : ℝ}
    (hC00 : 0 ≤ C0)
    (hC0 : ∀ (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (B : Background) (s : ℝ) (X : Vel 3)
    (f g : PhaseFn) (h : Vel 3 → ℝ), IsSchwartzFn (f X) → IsSchwartzFn (g X) → IsSchwartzFn h → |∫ V
    : Vel 3, B.nonlinColl (landau γ hγ hc ht) s f g X V * h V| ≤ C0 * (B.Cs s X)⁻¹ ^ 3 * l2Norm (f
    X) * sigmaLoc γ (B.Cs s X) (B.Ubar X) (g X) * sigmaLoc γ (B.Cs s X) (B.Ubar X) h) {Kl : ℝ}
    (hKl : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X : Vel 3), ∀ q ∈ miPairs n,
    (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤ Kl) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X : Vel 3), ∀ q ∈ miPairs n,
    (B'.Cs s X)⁻¹ ^ 3 * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤ Ks *
    √(B'.Cs s X ^ (γ + 3))) {K3 : ℝ}
    (hK3 : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (h : Vel 3 → ℝ), IsSchwartzFn h → l2Norm h * √(c ^ (γ +
    3)) ≤ √K3 * sigmaLoc γ c u h) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {g : PhaseFn} {X : Vel 3} {c : ℝ} (hc_def : c = B'.Cs s X) {u : Vel 3}
    (hu_def : u = B'.Ubar X) (hcpos : 0 < c) {m : PhaseFn} (hm_def : m = mm B' s)
    {D : PhaseFn → PhaseFn} (hD_def : D = B'.Dab Wt s α β) {h : Vel 3 → ℝ} (hh_def : h = D g X)
    {N : PhaseFn → PhaseFn → PhaseFn} (hN_def : N = B'.nonlinColl L s)
    (hDg : IsPhaseRegular η (B'.Dab Wt s α β g)) (hh : IsSchwartzFn h) (hmX : IsSchwartzFn (m X))
    {σ : (Vel 3 → ℝ) → ℝ} (hσ_def : σ = sigmaLoc γ c u) {b : ℝ}
    (hb_def : b = (sigmaLocSq γ c u h).toReal) (hyb : σ h ^ 2 = b) (hy0 : 0 ≤ σ h) :
    |∫ V, N m (D g) X V * h V| + |∫ V, N (D g) m X V * h V| ≤ C0 * (Kl + Ks * √K3) * b := by
  subst hb_def hσ_def hN_def hh_def hD_def hm_def hu_def hc_def hL_def hn_def
  set n : ℕ := α.abs + β.abs with hn_def
  set L : CollisionOperator := landau γ hγ hc ht with hL_def
  set c : ℝ := B'.Cs s X with hc_def
  set u : Vel 3 := B'.Ubar X with hu_def
  set m : PhaseFn := mm B' s with hm_def
  set D : PhaseFn → PhaseFn := B'.Dab Wt s α β with hD_def
  set h : Vel 3 → ℝ := D g X with hh_def
  set N : PhaseFn → PhaseFn → PhaseFn := B'.nonlinColl L s with hN_def
  set σ : (Vel 3 → ℝ) → ℝ := sigmaLoc γ c u with hσ_def
  set b : ℝ := (sigmaLocSq γ c u h).toReal with hb_def
  have e1 := hC0 hc ht B' s X m (D g) h hmX (hDg.schwartzFn X) hh
  have e2 := hC0 hc ht B' s X (D g) m h (hDg.schwartzFn X) hmX hh
  have f1 : c⁻¹ ^ 3 * l2Norm (m X) ≤ Kl := by
    have := hKl B' hB' s hs X (0, 0) (PhaseCalc.mem_miPairs.2 (by simp [MI.abs]))
    rwa [L55.Dab_zero] at this
  have f2 : c⁻¹ ^ 3 * σ (m X) ≤ Ks * √(c ^ (γ + 3)) := by
    have := hKs B' hB' s hs X (0, 0) (PhaseCalc.mem_miPairs.2 (by simp [MI.abs]))
    rwa [L55.Dab_zero] at this
  have f3 := hK3 c hcpos u h hh
  have hl0 : 0 ≤ l2Norm h := Real.sqrt_nonneg _
  have hlm : 0 ≤ l2Norm (m X) := Real.sqrt_nonneg _
  have hc3 : 0 ≤ c⁻¹ ^ 3 := by positivity
  have g1 : C0 * c⁻¹ ^ 3 * l2Norm (m X) * σ (D g X) * σ h ≤ C0 * Kl * b := by
    rw [← hyb]
    calc C0 * c⁻¹ ^ 3 * l2Norm (m X) * σ (D g X) * σ h =
          C0 * (c⁻¹ ^ 3 * l2Norm (m X)) * σ h ^ 2 := by simp only [h]; ring
      _ ≤ C0 * Kl * σ h ^ 2 := by gcongr
  have g2 : C0 * c⁻¹ ^ 3 * l2Norm h * σ (m X) * σ h ≤ C0 * (Ks * √K3) * b := by
    rw [← hyb]
    calc C0 * c⁻¹ ^ 3 * l2Norm h * σ (m X) * σ h =
          C0 * l2Norm h * (c⁻¹ ^ 3 * σ (m X)) * σ h := by ring
      _ ≤ C0 * l2Norm h * (Ks * √(c ^ (γ + 3))) * σ h := by gcongr
      _ = C0 * Ks * (l2Norm h * √(c ^ (γ + 3))) * σ h := by ring
      _ ≤ C0 * Ks * (√K3 * σ h) * σ h := by gcongr
      _ = C0 * (Ks * √K3) * σ h ^ 2 := by ring
  have : C0 * (Kl + Ks * √K3) * b = C0 * Kl * b + C0 * (Ks * √K3) * b := by ring
  rw [this]
  exact add_le_add (e1.trans g1) (e2.trans g2)

/-- Bound of the commutator of `D` with `N(·, m)` by lower-order terms (step in the proof of
`slice_est`). -/
private theorem slice_est_hE2 {Wt : SpatialWeight} {B : Background} {α β : MI} {n : ℕ}
    (hn_def : n = α.abs + β.abs) {L : CollisionOperator} (hL_def : L = landau γ hγ hc ht)
    {C2 Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (X : Vel 3), ∀ q ∈ miPairs n,
    (B'.Cs s X)⁻¹ ^ 3 * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.1 q.2 (mm B' s) X) ≤ Ks *
    √(B'.Cs s X ^ (γ + 3))) {K3 : ℝ}
    (hK3 : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (h : Vel 3 → ℝ), IsSchwartzFn h → l2Norm h * √(c ^ (γ +
    3)) ≤ √K3 * sigmaLoc γ c u h) {A2 : ℝ} (hA2_def : A2 = |C2| * (Ks * √K3)) {B' : Background}
    (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {g : PhaseFn} {X : Vel 3} {c : ℝ}
    (hc_def : c = B'.Cs s X) {u : Vel 3} (hu_def : u = B'.Ubar X) (hcpos : 0 < c) {m : PhaseFn}
    (hm_def : m = mm B' s) {D : PhaseFn → PhaseFn} (hD_def : D = B'.Dab Wt s α β) {h : Vel 3 → ℝ}
    (hh_def : h = D g X) {N : PhaseFn → PhaseFn → PhaseFn} (hN_def : N = B'.nonlinColl L s)
    (hmL : LocDecay (jt (mm B' s))) (hgL : LocDecay (jt g)) (hh : IsSchwartzFn h)
    (hgS : ∀ p : MI × MI, IsSchwartzFn (B'.Dab Wt s p.1 p.2 g X)) {σ : (Vel 3 → ℝ) → ℝ}
    (hσ_def : σ = sigmaLoc γ c u) (hy0 : 0 ≤ σ h) {F2 : Finset ((MI × MI) × MI × MI)}
    (hF2_def : F2 = (leibnizPairs α β).filter fun q ↦ q.1 ≠ (α, β))
    (hC2 : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (f g : PhaseFn), LocDecay (jt f)
    → LocDecay (jt g) → ∀ (h : Vel 3 → ℝ), IsSchwartzFn h → ∀ (X : Vel 3), |∫ V : Vel 3, (B'.Dab Wt
    s α β (B'.nonlinColl (landau γ hγ hc ht) s f g) X V - B'.nonlinColl (landau γ hγ hc ht) s
    (B'.Dab Wt s α β f) g X V) * h V| ≤ C2 * ∑ q ∈ F2, (B'.Cs s X)⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1
    q.1.2 f X) * sigmaLoc γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s q.2.1 q.2.2 g X) * sigmaLoc γ
    (B'.Cs s X) (B'.Ubar X) h) : |∫ V, (D (N g m) X V - N (D g) m X V) * h V| ≤ A2 * ∑ q ∈ F2, σ
    (B'.Dab Wt s q.1.1 q.1.2 g X) * σ h := by
  subst hF2_def hσ_def hN_def hh_def hD_def hm_def hu_def hc_def hA2_def hL_def hn_def
  set n : ℕ := α.abs + β.abs with hn_def
  set L : CollisionOperator := landau γ hγ hc ht with hL_def
  set A2 : ℝ := |C2| * (Ks * √K3) with hA2_def
  set c : ℝ := B'.Cs s X with hc_def
  set u : Vel 3 := B'.Ubar X with hu_def
  set m : PhaseFn := mm B' s with hm_def
  set D : PhaseFn → PhaseFn := B'.Dab Wt s α β with hD_def
  set h : Vel 3 → ℝ := D g X with hh_def
  set N : PhaseFn → PhaseFn → PhaseFn := B'.nonlinColl L s with hN_def
  set σ : (Vel 3 → ℝ) → ℝ := sigmaLoc γ c u with hσ_def
  set F2 : Finset ((MI × MI) × MI × MI) :=
    (leibnizPairs α β).filter fun q ↦ q.1 ≠ (α, β) with hF2_def
  refine (hC2 B' hB' s hs g m hgL hmL h hh X).trans ?_
  have hsum : ∑ q ∈ F2, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) *
      σ (B'.Dab Wt s q.2.1 q.2.2 m X) * σ h ≤
      (Ks * √K3) * ∑ q ∈ F2, σ (B'.Dab Wt s q.1.1 q.1.2 g X) * σ h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq' := (Finset.mem_filter.1 hq).1
    have f2 := hKs B' hB' s hs X q.2 (mem_leibniz hq').2.1
    have f3 := hK3 c hcpos u _ (hgS q.1)
    have hl0 : 0 ≤ l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) := Real.sqrt_nonneg _
    calc c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) * σ (B'.Dab Wt s q.2.1 q.2.2 m X) * σ h
        = l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) * (c⁻¹ ^ 3 * σ (B'.Dab Wt s q.2.1 q.2.2 m X)) *
            σ h := by ring
      _ ≤ l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) * (Ks * √(c ^ (γ + 3))) * σ h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f2 hl0) hy0
      _ = Ks * (l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) * √(c ^ (γ + 3))) * σ h := by ring
      _ ≤ Ks * (√K3 * σ (B'.Dab Wt s q.1.1 q.1.2 g X)) * σ h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f3 hKs0) hy0
      _ = _ := by ring
  have hpos : 0 ≤ ∑ q ∈ F2, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) *
      σ (B'.Dab Wt s q.2.1 q.2.2 m X) * σ h := Finset.sum_nonneg fun q _ ↦ by
    have := sigmaLoc_nonneg (γ := γ) c u (B'.Dab Wt s q.2.1 q.2.2 m X)
    have : 0 ≤ l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) := Real.sqrt_nonneg _
    positivity
  calc C2 * ∑ q ∈ F2, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) *
        σ (B'.Dab Wt s q.2.1 q.2.2 m X) * σ h
      ≤ |C2| * ∑ q ∈ F2, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 g X) *
        σ (B'.Dab Wt s q.2.1 q.2.2 m X) * σ h :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    _ ≤ |C2| * ((Ks * √K3) * ∑ q ∈ F2, σ (B'.Dab Wt s q.1.1 q.1.2 g X) * σ h) := by gcongr
    _ = _ := by ring

/-- **(6.11) pointwise in `X`**: with `h = D_{α,β}g(X, ·)`,
`∫ D_{α,β}(L_M g) h ≤ −C̄_γ‖P_m h‖²_σ + δ‖h‖²_σ + C Σ_{lower} ‖D_{α',β'}g‖²_σ`, and
`|∫ D_{α,β}(L_M g) h| ≲ ‖h‖²_σ + Σ_{lower} ‖D_{α',β'}g‖²_σ`. -/
theorem slice_est (Wt : SpatialWeight) (B : Background) (α β : MI) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
      IsPhaseRegular η g → ∀ X,
      (∫ V, B'.Dab Wt s α β (B'.linColl (landau γ hγ hc ht) s g) X V *
          B'.Dab Wt s α β g X V) ≤
        -hc.const * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
            (B'.projMicro s (B'.Dab Wt s α β g) X)).toReal +
          δ * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s α β g X)).toReal +
          C * ∑ p ∈ low α β, (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
            (B'.Dab Wt s p.1 p.2 g X)).toReal ∧
      |∫ V, B'.Dab Wt s α β (B'.linColl (landau γ hγ hc ht) s g) X V *
          B'.Dab Wt s α β g X V| ≤
        K * ((sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s α β g X)).toReal +
          ∑ p ∈ low α β, (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
            (B'.Dab Wt s p.1 p.2 g X)).toReal) := by
  set n := α.abs + β.abs
  set L := landau γ hγ hc ht
  obtain ⟨C1, hC1⟩ := L55.comm_right_core Wt hγ hc ht B α β
  obtain ⟨C2, hC2⟩ := L55.comm_left_core Wt hγ hc ht B α β
  obtain ⟨C0, hC00, hC0⟩ := abs_integral_nonlinColl_le hγ
  obtain ⟨Kl, hKl0, hKl⟩ := l2_mm_factor B Wt n
  obtain ⟨Ks, hKs0, hKs⟩ := sigma_mm_factor hγ hc ht B Wt n
  obtain ⟨K3, hK30, hK3⟩ := l2Norm_mul_le hγ
  set M : ℝ := (leibnizPairs α β).card + 1
  have hM0 : 0 < M := by positivity
  set A1 := |C1| * Kl
  set A2 := |C2| * (Ks * √K3)
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  refine ⟨M ^ 2 * A1 ^ 2 / (2 * δ) + M ^ 2 * A2 ^ 2 / (2 * δ),
    A1 * M + A2 * M + C0 * (Kl + Ks * √K3), by positivity, by positivity,
    fun B' hB' s hs η g hg X ↦ ?_⟩
  -- notation and regularity
  set c := B'.Cs s X
  set u := B'.Ubar X
  have hcpos : 0 < c := B'.Cs_pos s X
  set m := mm B' s
  set D : PhaseFn → PhaseFn := B'.Dab Wt s α β
  set h := D g X
  set N : PhaseFn → PhaseFn → PhaseFn := B'.nonlinColl L s
  have hmL := locDecay_mm B' s
  have hgL : LocDecay (jt g) := L55.locDecay_of_phaseRegular hg
  have hDg := Background.isPhaseRegular_Dab B' Wt hg hs α β
  have hDgL : LocDecay (jt (D g)) := L55.locDecay_of_phaseRegular hDg
  have hh : IsSchwartzFn h := hDg.schwartzFn X
  have hmX : IsSchwartzFn (m X) := L55.isSchwartzFn_of_locDecay hmL X
  have hgS : ∀ p : MI × MI, IsSchwartzFn (B'.Dab Wt s p.1 p.2 g X) := fun p ↦
    (Background.isPhaseRegular_Dab B' Wt hg hs p.1 p.2).schwartzFn X
  set σ : (Vel 3 → ℝ) → ℝ := sigmaLoc γ c u
  set S := ∑ p ∈ low α β, (sigmaLocSq γ c u (B'.Dab Wt s p.1 p.2 g X)).toReal
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hSle : ∀ p ∈ low α β, σ (B'.Dab Wt s p.1 p.2 g X) ^ 2 ≤ S := fun p hp ↦ by
    rw [sigmaLoc_sq]
    exact Finset.single_le_sum (f := fun p : MI × MI ↦
      (sigmaLocSq γ c u (B'.Dab Wt s p.1 p.2 g X)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) hp
  set b := (sigmaLocSq γ c u h).toReal
  have hyb : σ h ^ 2 = b := sigmaLoc_sq c u h
  have hy0 : 0 ≤ σ h := sigmaLoc_nonneg c u h
  have hcard : ∀ T ⊆ leibnizPairs α β, (T.card : ℝ) ≤ M := fun T hT ↦ by
    have := Finset.card_le_card hT
    simp only [M]; exact_mod_cast (show T.card ≤ (leibnizPairs α β).card + 1 by omega)
  -- the decomposition of the integrand
  have hlin : ∀ F : PhaseFn, B'.linColl L s F = fun Y W ↦ N m F Y W + N F m Y W := fun F ↦
    funext fun Y ↦ funext fun W ↦ linColl_eq_nonlinColl B' L s F Y W
  have hsplit : ∀ V, D (B'.linColl L s g) X V * h V =
      (D (N m g) X V - N m (D g) X V) * h V + ((D (N g m) X V - N (D g) m X V) * h V +
        (N m (D g) X V * h V + N (D g) m X V * h V)) := fun V ↦ by
    rw [hlin g]
    simp only [D]
    rw [Dab_add' B' Wt s (sm_nonlinColl hγ hc ht B' s hmL hgL)
      (sm_nonlinColl hγ hc ht B' s hgL hmL)]
    ring
  have i3 : Integrable fun V ↦ N m (D g) X V * h V :=
    T81.integrable_nonlinColl_mul hγ hc ht B' s X hmX (hDg.schwartzFn X) hh
  have i4 : Integrable fun V ↦ N (D g) m X V * h V :=
    T81.integrable_nonlinColl_mul hγ hc ht B' s X (hDg.schwartzFn X) hmX hh
  have i1 : Integrable fun V ↦ (D (N m g) X V - N m (D g) X V) * h V :=
    ((integrable_Dab_nonlinColl_mul hγ hc ht Wt B α β B' hB' s hs m g hmL hgL h hh X).sub
      i3).congr (Filter.Eventually.of_forall fun V ↦ by simp only [Pi.sub_apply]; ring)
  have i2 : Integrable fun V ↦ (D (N g m) X V - N (D g) m X V) * h V :=
    ((integrable_Dab_nonlinColl_mul hγ hc ht Wt B α β B' hB' s hs g m hgL hmL h hh X).sub
      i4).congr (Filter.Eventually.of_forall fun V ↦ by simp only [Pi.sub_apply]; ring)
  have hI : (∫ V, D (B'.linColl L s g) X V * h V) =
      (∫ V, (D (N m g) X V - N m (D g) X V) * h V) +
        ((∫ V, (D (N g m) X V - N (D g) m X V) * h V) +
          ((∫ V, N m (D g) X V * h V) + ∫ V, N (D g) m X V * h V)) := by
    simp_rw [hsplit]
    have e1 := integral_add i1 (i2.add (i3.add i4))
    have e2 := integral_add i2 (i3.add i4)
    have e3 := integral_add i3 i4
    simp only [Pi.add_apply] at e1 e2 e3
    rw [e1, e2, e3]
  -- the main term (Lemma 6.4)
  have hmain : (∫ V, N m (D g) X V * h V) + ∫ V, N (D g) m X V * h V ≤
      -hc.const * (sigmaLocSq γ c u (B'.projMicro s (D g) X)).toReal := by
    rw [← integral_add i3 i4]
    have e : (fun V ↦ N m (D g) X V * h V + N (D g) m X V * h V) =
        fun V ↦ B'.linColl L s (D g) X V * D g X V := by
      funext V; rw [hlin (D g)]; simp only [h]; ring
    rw [e]
    have := linColl_coercive_local hγ hc ht B' s (D g) X fun Y ↦ hDg.schwartzFn Y
    rwa [sigmaNormSq_landau] at this
  have hmain' : |∫ V, N m (D g) X V * h V| + |∫ V, N (D g) m X V * h V| ≤ C0 * (Kl + Ks * √K3) * b
      := slice_est_hmain' hγ hc ht rfl rfl hC00 hC0 hKl hKs0 hKs hK3 hB' hs rfl rfl hcpos rfl rfl
      rfl rfl hDg hh hmX rfl rfl hyb hy0
  -- the commutators (Lemma 5.5)
  set F1 := (leibnizPairs α β).filter fun q ↦ q.2 ≠ (α, β)
  set F2 := (leibnizPairs α β).filter fun q ↦ q.1 ≠ (α, β)
  have hE1 : |∫ V, (D (N m g) X V - N m (D g) X V) * h V| ≤
      A1 * ∑ q ∈ F1, σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h := by
    refine (hC1 B' hB' s hs m g hmL hgL h hh X).trans ?_
    have hsum : ∑ q ∈ F1, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 m X) *
        σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h ≤
        Kl * ∑ q ∈ F1, σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq' := (Finset.mem_filter.1 hq).1
      have f1 := hKl B' hB' s hs X q.1 (mem_leibniz hq').1
      have := sigmaLoc_nonneg (γ := γ) c u (B'.Dab Wt s q.2.1 q.2.2 g X)
      calc c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 m X) * σ (B'.Dab Wt s q.2.1 q.2.2 g X) *
            σ h ≤ Kl * σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h := by gcongr
        _ = _ := by ring
    have hpos : 0 ≤ ∑ q ∈ F1, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 m X) *
        σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h := Finset.sum_nonneg fun q _ ↦ by
      have := sigmaLoc_nonneg (γ := γ) c u (B'.Dab Wt s q.2.1 q.2.2 g X)
      have : 0 ≤ l2Norm (B'.Dab Wt s q.1.1 q.1.2 m X) := Real.sqrt_nonneg _
      positivity
    calc C1 * ∑ q ∈ F1, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 m X) *
          σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h
        ≤ |C1| * ∑ q ∈ F1, c⁻¹ ^ 3 * l2Norm (B'.Dab Wt s q.1.1 q.1.2 m X) *
          σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ ≤ |C1| * (Kl * ∑ q ∈ F1, σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h) := by gcongr
      _ = _ := by ring
  have hE2 : |∫ V, (D (N g m) X V - N (D g) m X V) * h V| ≤ A2 * ∑ q ∈ F2, σ (B'.Dab Wt s q.1.1
      q.1.2 g X) * σ h := slice_est_hE2 hγ hc ht rfl rfl hKs0 hKs hK3 rfl hB' hs rfl rfl hcpos rfl
      rfl rfl rfl hmL hgL hh hgS rfl hy0 rfl hC2
  -- Young
  have Y1 : A1 * ∑ q ∈ F1, σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h ≤
        δ / 2 * b + M ^ 2 * A1 ^ 2 / (2 * δ) * S ∧
      A1 * ∑ q ∈ F1, σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h ≤ A1 * M * (S + b) := by
    have := mul_sum_mul_le_and_le F1 (x := fun q ↦ σ (B'.Dab Wt s q.2.1 q.2.2 g X))
      (fun q _ ↦ sigmaLoc_nonneg c u _) hy0 hA1 hδ (hcard F1 (Finset.filter_subset _ _)) hM0
      hS0 (fun q hq ↦ hSle q.2 ((mem_leibniz (Finset.mem_filter.1 hq).1).2.2.2
        (Finset.mem_filter.1 hq).2))
    rw [hyb] at this; exact this
  have Y2 : A2 * ∑ q ∈ F2, σ (B'.Dab Wt s q.1.1 q.1.2 g X) * σ h ≤
        δ / 2 * b + M ^ 2 * A2 ^ 2 / (2 * δ) * S ∧
      A2 * ∑ q ∈ F2, σ (B'.Dab Wt s q.1.1 q.1.2 g X) * σ h ≤ A2 * M * (S + b) := by
    have := mul_sum_mul_le_and_le F2 (x := fun q ↦ σ (B'.Dab Wt s q.1.1 q.1.2 g X))
      (fun q _ ↦ sigmaLoc_nonneg c u _) hy0 hA2 hδ (hcard F2 (Finset.filter_subset _ _)) hM0
      hS0 (fun q hq ↦ hSle q.1 ((mem_leibniz (Finset.mem_filter.1 hq).1).2.2.1
        (Finset.mem_filter.1 hq).2))
    rw [hyb] at this; exact this
  set P1 := ∫ V, (D (N m g) X V - N m (D g) X V) * h V
  set P2 := ∫ V, (D (N g m) X V - N (D g) m X V) * h V
  set P3 := ∫ V, N m (D g) X V * h V
  set P4 := ∫ V, N (D g) m X V * h V
  set T1 := A1 * ∑ q ∈ F1, σ (B'.Dab Wt s q.2.1 q.2.2 g X) * σ h
  set T2 := A2 * ∑ q ∈ F2, σ (B'.Dab Wt s q.1.1 q.1.2 g X) * σ h
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  rw [hI]
  constructor
  · have k1 : P1 ≤ T1 := (le_abs_self _).trans hE1
    have k2 : P2 ≤ T2 := (le_abs_self _).trans hE2
    have e : (M ^ 2 * A1 ^ 2 / (2 * δ) + M ^ 2 * A2 ^ 2 / (2 * δ)) * S =
        M ^ 2 * A1 ^ 2 / (2 * δ) * S + M ^ 2 * A2 ^ 2 / (2 * δ) * S := by ring
    rw [e]
    linarith [Y1.1, Y2.1]
  · refine (abs_add_le _ _).trans ?_
    refine (add_le_add hE1 ((abs_add_le _ _).trans (add_le_add hE2 (abs_add_le _ _)))).trans ?_
    have e : (A1 * M + A2 * M + C0 * (Kl + Ks * √K3)) * (b + S) =
        A1 * M * (S + b) + A2 * M * (S + b) + C0 * (Kl + Ks * √K3) * b +
          C0 * (Kl + Ks * √K3) * S := by ring
    have hC0S : 0 ≤ C0 * (Kl + Ks * √K3) * S :=
      mul_nonneg (mul_nonneg hC00 (add_nonneg hKl0 (mul_nonneg hKs0 (Real.sqrt_nonneg _)))) hS0
    rw [e]
    linarith [Y1.2, Y2.2, hmain']

end Slice

/-! ### The macroscopic projection: smoothness, slices, `Y_{Λ,η}` bound -/

/-- The slices of the basis are Schwartz. -/
theorem isSchwartzFn_basis_slice (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin 5) (X : Vel 3) : IsSchwartzFn (B'.basis i s X) := by
  have hC := B'.Cs_pos s X
  have h := isSchwartzFn_ref (Background.FMAux.isSchwartzFn_Dab_basis B' Wt hs i 0 0 X)
    (inv_ne_zero hC.ne') (-((B'.Cs s X)⁻¹ • B'.Ubar X))
  have e : (fun x ↦ B'.Dab Wt s 0 0 (B'.basis i s) X (B'.Ubar X + B'.Cs s X •
      (-((B'.Cs s X)⁻¹ • B'.Ubar X) + (B'.Cs s X)⁻¹ • x))) = B'.basis i s X := by
    funext x
    rw [L55.Dab_zero, smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hC.ne', one_smul,
      one_smul, add_neg_cancel_left]
  rwa [e] at h

/-- The slices of `P_M G` are Schwartz. -/
theorem isSchwartzFn_projMacro_slice (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    (G : PhaseFn) (X : Vel 3) : IsSchwartzFn (B'.projMacro s G X) :=
  Background.FMAux.isSchwartzFn_sum Finset.univ fun i ↦
    isSchwartzFn_const_mul (isSchwartzFn_basis_slice B' Wt hs i X) _

/-- `P_M G` is smooth for phase-regular `G` (the coefficients `⟨G, Φᵢ⟩_V` are smooth by
differentiation under the integral, `FMAux.LDX_basis`). -/
theorem sm_projMacro (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {G : PhaseFn} (hG : IsPhaseRegular η G) : Sm (B'.projMacro s G) := by
  have e : B'.projMacro s G = ∑ i, mulX (Background.FMAux.Iv fun Y W ↦ G Y W *
      B'.basis i s Y W) (B'.basis i s) := by
    funext Y V; simp only [Finset.sum_apply]; rfl
  rw [e]
  exact L55.Sm.finsum fun i _ ↦ (Background.FMAux.sm_basis B' i s).mulX
    (Background.FMAux.LDX_basis B' Wt i hs hG).contDiff

/-- `‖P_M G‖²_{Y_{Λ,η}} ≲ ‖G‖²_{Y_{Λ,η}}` (pointwise: `‖P_M G‖²_σ ≲ C̄_s^{γ+3}‖G‖²_{L²}` and
(5.8)). -/
theorem YLam_projMacro_le (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B : Background) (Wt : SpatialWeight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ (η : ℝ) (G : PhaseFn), IsPhaseRegular η G →
      B'.YLamNormSq (landau γ hγ hc ht) s η (B'.projMacro s G) ≤
        ENNReal.ofReal C * B'.YLamNormSq (landau γ hγ hc ht) s η G := by
  obtain ⟨C, hC0, hC⟩ := PMRep.sigma_Dab_projMacro_le B (landau γ hγ hc ht) Wt 0 0
  obtain ⟨K3, hK30, hK3⟩ := l2_le_sigma hγ
  refine ⟨C * K3, by positivity, fun B' hB' s hs η G hG ↦ ?_⟩
  unfold Background.YLamNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X ↦ ?_
  have h1 := hC B' hB' s hs η G hG X
  have hSn : PMRep.Sn B' Wt s (MI.abs 0 + MI.abs 0) G X = l2NormSq (G X) := by
    simp only [PMRep.Sn, show MI.abs 0 + MI.abs 0 = 0 by simp [MI.abs], miPairs_zero_ml,
      Finset.sum_singleton, L55.Dab_zero, l2NormSq]
  rw [hSn, L55.Dab_zero, sigmaNormSq_landau, landau_γ] at h1
  have h2 := hK3 (B'.Cs s X) (B'.Cs_pos s X) (B'.Ubar X) (G X) (hG.schwartzFn X)
  rw [sigmaNormSq_landau, sigmaNormSq_landau, ENNReal.ofReal_mul hC0]
  calc ENNReal.ofReal (bracket X ^ η) * sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.projMacro s G X)
      ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal C *
          (ENNReal.ofReal (B'.Cs s X ^ (γ + 3)) * l2NormSq (G X))) := by
        gcongr; rw [← mul_assoc]; exact h1
    _ ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal C *
          (ENNReal.ofReal K3 * sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X))) := by gcongr
    _ = _ := by ring

/-! ### Integration in `X` -/

/-- Assume `0 ≤ γ`, `∀ X, IsSchwartzFn (G X)`, `LandauCoercive γ`, and `LandauTrilinear γ`. Then
`∫⁻ X, ENNReal.ofReal (bracket X ^ η * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)).toReal)`
equals `B'.YLamNormSq (landau γ hγ hc ht) s η G`. -/
theorem lintegral_sigma_eq (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B' : Background) (s η : ℝ) {G : PhaseFn} (hGS : ∀ X, IsSchwartzFn (G X)) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)).toReal) =
      B'.YLamNormSq (landau γ hγ hc ht) s η G := by
  unfold Background.YLamNormSq
  refine lintegral_congr fun X ↦ ?_
  rw [sigmaNormSq_landau, ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos X).le _),
    ENNReal.ofReal_toReal (sigmaLocSq_ne_top hγ (B'.Cs_pos s X) _ (hGS X))]

/-- If `0 ≤ γ` and `G` is jointly smooth, then the map `fun X ↦ bracket X ^ η * (sigmaLocSq γ
(B'.Cs s X) (B'.Ubar X) (G X)).toReal` is measurable. -/
theorem measurable_sigma (hγ : 0 ≤ γ) (B' : Background) (s η : ℝ) {G : PhaseFn} (hG : Sm G) :
    Measurable fun X ↦ bracket X ^ η * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)).toReal :=
  (continuous_bracket_rpow η).measurable.mul
    (T81.measurable_sigmaLocSq_slice hγ B' s hG).ennreal_toReal

/-- `∫ ⟨X⟩^η ‖G(X)‖²_σ dX = ‖G‖²_{Y_{Λ,η}}` (as real numbers). -/
theorem integral_sigma_eq (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B' : Background) (s η : ℝ) {G : PhaseFn} (hG : Sm G) (hGS : ∀ X, IsSchwartzFn (G X)) :
    ∫ X, bracket X ^ η * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)).toReal =
      (B'.YLamNormSq (landau γ hγ hc ht) s η G).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun X ↦ by
      have := bracket_pos X; positivity)
    (measurable_sigma hγ B' s η hG).aestronglyMeasurable, lintegral_sigma_eq hγ hc ht B' s η hGS]

/-- Assume `0 ≤ γ`, `G` is jointly smooth, `∀ X, IsSchwartzFn (G X)`, `B'.YLamNormSq (landau γ hγ
hc ht) s η G ≠ ⊤`, `LandauCoercive γ`, and `LandauTrilinear γ`. Then `fun X ↦ bracket X ^ η *
(sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)) .toReal` is integrable. -/
theorem integrable_sigma (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B' : Background) (s η : ℝ) {G : PhaseFn} (hG : Sm G) (hGS : ∀ X, IsSchwartzFn (G X))
    (hfin : B'.YLamNormSq (landau γ hγ hc ht) s η G ≠ ⊤) :
    Integrable fun X ↦ bracket X ^ η * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (G X)).toReal := by
  refine ⟨(measurable_sigma hγ B' s η hG).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun X ↦ by
      have := bracket_pos X; positivity), lintegral_sigma_eq hγ hc ht B' s η hGS]
  exact lt_top_iff_ne_top.2 hfin

/-- `L_M g` is smooth for phase-regular `g`. -/
theorem sm_linColl (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
    (B' : Background) (s : ℝ) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    Sm (B'.linColl (landau γ hγ hc ht) s g) := by
  have hgL : LocDecay (jt g) := L55.locDecay_of_phaseRegular hg
  have e : B'.linColl (landau γ hγ hc ht) s g = fun Y W ↦
      B'.nonlinColl (landau γ hγ hc ht) s (mm B' s) g Y W +
        B'.nonlinColl (landau γ hγ hc ht) s g (mm B' s) Y W :=
    funext fun Y ↦ funext fun W ↦ linColl_eq_nonlinColl B' _ s g Y W
  rw [e]
  exact ContDiff.add (sm_nonlinColl hγ hc ht B' s (locDecay_mm B' s) hgL)
    (sm_nonlinColl hγ hc ht B' s hgL (locDecay_mm B' s))

/-- Measurability of `X ↦ ⟨X⟩^η ∫ F(X, V) G(X, V) dV` for jointly continuous `F`, `G`. -/
theorem aesm_weighted_inner (η : ℝ) {F G : PhaseFn}
    (hF : Continuous fun q : Vel 3 × Vel 3 ↦ F q.1 q.2)
    (hG : Continuous fun q : Vel 3 × Vel 3 ↦ G q.1 q.2) :
    AEStronglyMeasurable fun X ↦ bracket X ^ η * ∫ V, F X V * G X V := by
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vel 3)))
    (f := fun q : Vel 3 × Vel 3 ↦ F q.1 q.2 * G q.1 q.2) (hF.mul hG).stronglyMeasurable
  exact (continuous_bracket_rpow η).aestronglyMeasurable.mul h.aestronglyMeasurable

end L65

section Landau

variable (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ)
  (B : Background) (Wt : SpatialWeight)

/-- **BCGJVY (6.11)**, with an arbitrary `δ > 0`: for `|α| + |β| ≤ k`,
`⟨D_{α,β} L_M g, D_{α,β} g⟩_{Y_η} ≤ −C̄_γ‖P_m D_{α,β}g‖²_{Y_{Λ,η}} + δ‖D_{α,β}g‖²_{Y_{Λ,η}}
+ C_{k,δ} Σ_{|α'|+|β'| < |α|+|β|} ‖D_{α',β'}g‖²_{Y_{Λ,η}}` (the statement of
`Dab_linColl_estimate`; proof: `L65.slice_est` integrated in `X`). -/
theorem Dab_linColl_estimate' (k : ℕ) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ck : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ α β : MI, α.abs + β.abs ≤ k → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s 1 0 η (B'.Dab Wt s α β (B'.linColl (landau γ hγ hc ht) s g))
          (B'.Dab Wt s α β g) ≤
        -hc.const * (B'.YLamNormSq (landau γ hγ hc ht) s η
            (B'.projMicro s (B'.Dab Wt s α β g))).toReal +
          δ * (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s α β g)).toReal +
          Ck * ∑ p ∈ (miPairs k).filter (fun p ↦ p.1.abs + p.2.abs < α.abs + β.abs),
            (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 g)).toReal := by
  choose C K hC0 hK0 hest using fun p : MI × MI ↦ L65.slice_est hγ hc ht Wt B p.1 p.2 hδ
  obtain ⟨CP, hCP0, hCP⟩ := L65.YLam_projMacro_le hγ hc ht B Wt
  refine ⟨∑ p ∈ miPairs k, C p, fun B' hB' s hs α β hk g hg ↦ ?_⟩
  set L := landau γ hγ hc ht
  set q₀ : MI × MI := (α, β)
  have hpt := hest q₀ B' hB' s hs η g hg
  rw [Implosion.Background.YkInner_zero_ml]
  -- the functions of `X`
  have hDg := Background.isPhaseRegular_Dab B' Wt hg hs α β
  have hDgp : ∀ p : MI × MI, IsPhaseRegular η (B'.Dab Wt s p.1 p.2 g) := fun p ↦
    Background.isPhaseRegular_Dab B' Wt hg hs p.1 p.2
  set Dg := B'.Dab Wt s α β g
  set PM := B'.projMacro s Dg
  have sDg : SmS Dg := SmS.of_phaseRegular hDg
  have sPM : SmS PM := ⟨L65.sm_projMacro B' Wt hs hDg,
    fun X ↦ L65.isSchwartzFn_projMacro_slice B' Wt hs Dg X⟩
  have sPm : SmS (B'.projMicro s Dg) := sDg.sub sPM
  have fDg : B'.YLamNormSq L s η Dg ≠ ⊤ := (Background.YLamNormSq_lt_top_ml B' L hDg hs).ne
  have fp : ∀ p : MI × MI, B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g) ≠ ⊤ := fun p ↦
    (Background.YLamNormSq_lt_top_ml B' L (hDgp p) hs).ne
  have fPm : B'.YLamNormSq L s η (B'.projMicro s Dg) ≠ ⊤ := by
    have h1 := YLamNormSq_sub_le_mc hγ hc ht B' s η sDg sPM (t := 1) one_pos
    have h2 := hCP B' hB' s hs η Dg hDg
    refine ne_top_of_le_ne_top ?_ h1
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top fDg,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fDg) h2)⟩
  set σa : Vel 3 → ℝ := fun X ↦ bracket X ^ η *
    (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.projMicro s Dg X)).toReal
  set σb : Vel 3 → ℝ := fun X ↦ bracket X ^ η *
      (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (Dg X)).toReal
  set σc : MI × MI → Vel 3 → ℝ := fun p X ↦ bracket X ^ η *
    (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (B'.Dab Wt s p.1 p.2 g X)).toReal
  have ia : Integrable σa := L65.integrable_sigma hγ hc ht B' s η sPm.1 sPm.2 fPm
  have ib : Integrable σb := L65.integrable_sigma hγ hc ht B' s η sDg.1 sDg.2 fDg
  have ic : ∀ p, Integrable (σc p) := fun p ↦ L65.integrable_sigma hγ hc ht B' s η
    (hDgp p).1 (hDgp p).schwartzFn (fp p)
  have Ea : ∫ X, σa X = (B'.YLamNormSq L s η (B'.projMicro s Dg)).toReal :=
    L65.integral_sigma_eq hγ hc ht B' s η sPm.1 sPm.2
  have Eb : ∫ X, σb X = (B'.YLamNormSq L s η Dg).toReal :=
    L65.integral_sigma_eq hγ hc ht B' s η sDg.1 sDg.2
  have Ec : ∀ p, ∫ X, σc p X = (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal := fun p ↦
    L65.integral_sigma_eq hγ hc ht B' s η (hDgp p).1 (hDgp p).schwartzFn
  -- the integrand
  set F : Vel 3 → ℝ := fun X ↦ bracket X ^ η *
    ∫ V, B'.Dab Wt s α β (B'.linColl L s g) X V * Dg X V
  set Gu : Vel 3 → ℝ := fun X ↦ -hc.const * σa X + δ * σb X +
    C q₀ * ∑ p ∈ L65.low α β, σc p X
  set Hd : Vel 3 → ℝ := fun X ↦ K q₀ * (σb X + ∑ p ∈ L65.low α β, σc p X)
  have iG : Integrable Gu := ((ia.const_mul _).add (ib.const_mul _)).add
    ((integrable_finsetSum _ fun p _ ↦ ic p).const_mul _)
  have iH : Integrable Hd := (ib.add (integrable_finsetSum _ fun p _ ↦ ic p)).const_mul _
  have mF : AEStronglyMeasurable F := L65.aesm_weighted_inner η
    (Background.SpAux.continuous_Dab B' Wt s α β (L65.sm_linColl hγ hc ht B' s hg))
    (Background.SpAux.continuous_Dab B' Wt s α β hg.1)
  have hFG : ∀ X, F X ≤ Gu X := fun X ↦ by
    have hJ : 0 ≤ bracket X ^ η := Real.rpow_nonneg (bracket_pos X).le _
    have h1 := mul_le_mul_of_nonneg_left (hpt X).1 hJ
    have e : bracket X ^ η * (-hc.const * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
        (B'.projMicro s Dg X)).toReal + δ * (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (Dg X)).toReal +
        C q₀ * ∑ p ∈ L65.low α β, (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
          (B'.Dab Wt s p.1 p.2 g X)).toReal) = Gu X := by
      simp only [Gu, σa, σb, σc]; rw [← Finset.mul_sum]; ring
    rw [← e]; exact h1
  have hFH : ∀ X, ‖F X‖ ≤ Hd X := fun X ↦ by
    have hJ : 0 ≤ bracket X ^ η := Real.rpow_nonneg (bracket_pos X).le _
    have h1 := mul_le_mul_of_nonneg_left (hpt X).2 hJ
    have e : bracket X ^ η * (K q₀ * ((sigmaLocSq γ (B'.Cs s X) (B'.Ubar X) (Dg X)).toReal +
        ∑ p ∈ L65.low α β, (sigmaLocSq γ (B'.Cs s X) (B'.Ubar X)
          (B'.Dab Wt s p.1 p.2 g X)).toReal)) = Hd X := by
      simp only [Hd, σb, σc]; rw [← Finset.mul_sum]; ring
    rw [← e, Real.norm_eq_abs]
    simp only [F]
    rw [abs_mul, abs_of_nonneg hJ]; exact h1
  have iF : Integrable F := Integrable.mono' iH mF (Filter.Eventually.of_forall hFH)
  -- integrate
  have hint : ∫ X, F X ≤ ∫ X, Gu X := integral_mono iF iG hFG
  have hGu : ∫ X, Gu X = -hc.const * (B'.YLamNormSq L s η (B'.projMicro s Dg)).toReal +
      δ * (B'.YLamNormSq L s η Dg).toReal +
      C q₀ * ∑ p ∈ L65.low α β, (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal := by
    have e1 := integral_add ((ia.const_mul (-hc.const)).add (ib.const_mul δ))
      ((integrable_finsetSum (L65.low α β) fun p _ ↦ ic p).const_mul (C q₀))
    have e2 := integral_add (ia.const_mul (-hc.const)) (ib.const_mul δ)
    simp only [Pi.add_apply] at e1 e2
    simp only [Gu]
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun p _ ↦ ic p, Ea, Eb]
    simp_rw [Ec]
  -- the constants
  have hsub : L65.low α β ⊆ (miPairs k).filter (fun p ↦ p.1.abs + p.2.abs < α.abs + β.abs) :=
    fun p hp ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨Implosion.Background.FMAux.miPairs_mono hk h1, h2⟩
  have hx0 : ∀ p : MI × MI, 0 ≤ (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal := fun p ↦
    ENNReal.toReal_nonneg
  have hC : C q₀ ≤ ∑ p ∈ miPairs k, C p :=
    Finset.single_le_sum (f := C) (fun p _ ↦ hC0 p) (PhaseCalc.mem_miPairs.2 hk)
  have hS1 : ∑ p ∈ L65.low α β, (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal ≤
      ∑ p ∈ (miPairs k).filter (fun p ↦ p.1.abs + p.2.abs < α.abs + β.abs),
        (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hx0 p
  have hS0 : 0 ≤ ∑ p ∈ L65.low α β, (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal :=
    Finset.sum_nonneg fun p _ ↦ hx0 p
  have hfin : C q₀ * ∑ p ∈ L65.low α β, (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal ≤
      (∑ p ∈ miPairs k, C p) * ∑ p ∈ (miPairs k).filter
        (fun p ↦ p.1.abs + p.2.abs < α.abs + β.abs),
        (B'.YLamNormSq L s η (B'.Dab Wt s p.1 p.2 g)).toReal :=
    mul_le_mul hC hS1 hS0 ((hC0 q₀).trans hC)
  change ∫ X, F X ≤ _
  linarith [hint, hGu, hfin]

/-! ### Lemma 6.5 (moved from `MicroCollision.lean`, downstream of Lemma 5.5) -/

/-- **BCGJVY (6.11)**, with an arbitrary `δ > 0`: for `|α| + |β| ≤ k`,
`⟨D_{α,β} L_M g, D_{α,β} g⟩_{Y_η} ≤ −C̄_γ‖P_m D_{α,β}g‖²_{Y_{Λ,η}} + δ‖D_{α,β}g‖²_{Y_{Λ,η}}
+ C_{k,δ} Σ_{|α'|+|β'| < |α|+|β|} ‖D_{α',β'}g‖²_{Y_{Λ,η}}` (Lemma 5.5 for the commutator).

BCGJVY state it with the fixed constant `δ = C̄_γ/6`. That choice is exactly tight in the proof of
Lemma 6.5 (`linColl_Yk_estimate`): it leaves no room for the commutator
`P_M D_{α,β} − D_{α,β} P_M`. The statement was therefore changed to an arbitrary `δ > 0`, with
`C_k` depending on `δ` (the commutator terms of Lemma 5.5 are absorbed by Young's inequality).

Proved as `Dab_linColl_estimate'` (see the module docstring). -/
theorem Dab_linColl_estimate (k : ℕ) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ck : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ α β : MI, α.abs + β.abs ≤ k → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s 1 0 η (B'.Dab Wt s α β (B'.linColl (landau γ hγ hc ht) s g))
          (B'.Dab Wt s α β g) ≤
        -hc.const * (B'.YLamNormSq (landau γ hγ hc ht) s η
            (B'.projMicro s (B'.Dab Wt s α β g))).toReal +
          δ * (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s α β g)).toReal +
          Ck * ∑ p ∈ (miPairs k).filter (fun p ↦ p.1.abs + p.2.abs < α.abs + β.abs),
            (B'.YLamNormSq (landau γ hγ hc ht) s η (B'.Dab Wt s p.1 p.2 g)).toReal := by
  exact Dab_linColl_estimate' hγ hc ht B Wt k η hδ

include γ hγ hc ht in
/-- Sums of lower-order terms are bounded by `S`, with the coefficient `yCoeff` (step in the proof
of `linColl_Yk_estimate`). -/
private theorem linColl_Yk_estimate_hlow {k : ℕ} {η : ℝ} {L : CollisionOperator}
    (hL_def : L = landau γ hγ hc ht) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {B' : Background} {s : ℝ}
    {g : PhaseFn} {D : MI × MI → PhaseFn → PhaseFn} (hD_def : D = fun p h ↦ B'.Dab Wt s p.1 p.2 h)
    {N : PhaseFn → ℝ} (hN_def : N = fun h ↦ (B'.YLamNormSq L s η h).toReal)
    (hPR : ∀ p : MI × MI, IsPhaseRegular η (D p g))
    (hfin : ∀ {h : PhaseFn}, IsPhaseRegular η h → B'.YLamNormSq L s η h < ⊤) {x : MI × MI → ℝ}
    (hx_def : x = fun p ↦ N (D p g)) (hx0 : ∀ p, 0 ≤ x p) {S : ℝ}
    (hS : S = if k = 0 then 0 else (B'.YkLamNormSq L Wt s ν (k - 1) η g).toReal) :
    ∀ p ∈ miPairs k, ∀ A : Finset (MI × MI), (∀ q ∈ A, q.1.abs + q.2.abs < p.1.abs + p.2.abs) →
    Background.yCoeff ν k p.1 p.2 * ∑ q ∈ A, x q ≤ (k.factorial : ℝ) * S := by
  subst hS hx_def hN_def hD_def hL_def
  set L : CollisionOperator := landau γ hγ hc ht with hL_def
  set D : MI × MI → PhaseFn → PhaseFn := fun p h ↦ B'.Dab Wt s p.1 p.2 h with hD_def
  set N : PhaseFn → ℝ := fun h ↦ (B'.YLamNormSq L s η h).toReal with hN_def
  set x : MI × MI → ℝ := fun p ↦ N (D p g) with hx_def
  set S : ℝ := if k = 0 then 0 else (B'.YkLamNormSq L Wt s ν (k - 1) η g).toReal with hS
  intro p hp A hA
  have hpk := PhaseCalc.mem_miPairs.1 hp
  by_cases hk : k = 0
  · have : A = ∅ := Finset.eq_empty_of_forall_notMem fun q hq ↦ by
      have := hA q hq; omega
    simp [this, hS, hk]
  have hAsub : A ⊆ miPairs (k - 1) := fun q hq ↦
    PhaseCalc.mem_miPairs.2 (by have := hA q hq; omega)
  have hS' : S = ∑ q ∈ miPairs (k - 1), Background.yCoeff ν (k - 1) q.1 q.2 * x q := by
    rw [hS, ite_eq_right hk]
    exact YkLamNormSq_toReal_mc B' L Wt s hν (k - 1) η fun q _ ↦ hfin (hPR q)
  rw [hS', Finset.mul_sum, Finset.mul_sum]
  calc ∑ q ∈ A, Background.yCoeff ν k p.1 p.2 * x q
      ≤ ∑ q ∈ A, (k.factorial : ℝ) * (Background.yCoeff ν (k - 1) q.1 q.2 * x q) :=
        Finset.sum_le_sum fun q hq ↦ by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (yCoeff_le_fact_mc hν hν1 hpk (hA q hq)) (hx0 q)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAsub fun q _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Implosion.Background.yCoeff_nonneg_ml hν _ _
            _) (hx0 q))

include γ hγ hc ht in
/-- Bound of `N cm` by `Ms` (step in the proof of `linColl_Yk_estimate`). -/
private theorem linColl_Yk_estimate_R3 {η : ℝ} {L : CollisionOperator}
    (hL_def : L = landau γ hγ hc ht) {C2 : MI × MI → ℝ} {B' : Background} {s : ℝ} {g : PhaseFn}
    {D : MI × MI → PhaseFn → PhaseFn} (hD : D = fun p h ↦ B'.Dab Wt s p.1 p.2 h) {N : PhaseFn → ℝ}
    (hN : N = fun h ↦ (B'.YLamNormSq L s η h).toReal)
    (hPR : ∀ p : MI × MI, IsPhaseRegular η (D p g))
    (hfin : ∀ {h : PhaseFn}, IsPhaseRegular η h → B'.YLamNormSq L s η h < ⊤) {x : MI × MI → ℝ}
    (hx : x = fun p ↦ N (D p g)) {p : MI × MI} {Dg : PhaseFn} (hDg_def : Dg = D p g)
    {PDg : Vel 3 → Vel 3 → ℝ} (hPDg_def : PDg = B'.projMacro s Dg) {DPg : PhaseFn}
    (hDPg_def : DPg = D p (B'.projMacro s g)) {cm : PhaseFn}
    (hcm_def : cm = fun X V ↦ DPg X V - PDg X V)
    (h3 : (B'.YLamNormSq L s η fun X V ↦ B'.Dab Wt s p.1 p.2 (B'.projMacro s g) X V - B'.projMacro s
    (B'.Dab Wt s p.1 p.2 g) X V) ≤ ENNReal.ofReal (C2 p) * ∑ p_1 ∈ miPairs (p.1.abs + p.2.abs - 1),
    if p.1.abs + p.2.abs = 0 then 0 else B'.YLamNormSq L s η (B'.Dab Wt s p_1.1 p_1.2 g)) {Ms : ℝ}
    (hMs : Ms = ∑ q ∈ miPairs (p.1.abs + p.2.abs - 1), if p.1.abs + p.2.abs = 0 then 0 else x q) :
    N cm ≤ max (C2 p) 0 * Ms := by
  subst hMs hcm_def hDPg_def hPDg_def hDg_def hx hN hD hL_def
  set L : CollisionOperator := landau γ hγ hc ht with hL_def
  set D : MI × MI → PhaseFn → PhaseFn := fun p h ↦ B'.Dab Wt s p.1 p.2 h with hD
  set N : PhaseFn → ℝ := fun h ↦ (B'.YLamNormSq L s η h).toReal with hN
  set x : MI × MI → ℝ := fun p ↦ N (D p g) with hx
  set Dg : PhaseFn := D p g with hDg_def
  set PDg : Vel 3 → Vel 3 → ℝ := B'.projMacro s Dg with hPDg_def
  set DPg : PhaseFn := D p (B'.projMacro s g) with hDPg_def
  set cm : PhaseFn := fun X V ↦ DPg X V - PDg X V with hcm_def
  set Ms : ℝ := ∑ q ∈ miPairs (p.1.abs + p.2.abs - 1), if p.1.abs + p.2.abs = 0 then 0 else x q with
      hMs
  have hfs : ∑ q ∈ miPairs (p.1.abs + p.2.abs - 1), (if p.1.abs + p.2.abs = 0 then 0 else
      B'.YLamNormSq L s η (B'.Dab Wt s q.1 q.2 g)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun q _ ↦ by
      split_ifs
      · exact ENNReal.zero_lt_top
      · exact hfin (hPR q)).ne
  have := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.2 hfs)).ne h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_sum fun q _ ↦ by
    split_ifs
    · exact ENNReal.zero_ne_top
    · exact (hfin (hPR q)).ne] at this
  refine this.trans (le_of_eq ?_)
  rw [hMs]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> simp [hx, hN, hD]

/-- **BCGJVY Lemma 6.5**, first claim: `⟨L_M g, g⟩_{Y^k_η} ≤ −(C̄_γ/3)‖g‖²_{Y^k_{Λ,η}} +
C̄_γ‖P_M g‖²_{Y^k_{Λ,η}} + 1_{k>0} C_k ‖g‖²_{Y^{k−1}_{Λ,η}}`, with `C_k` independent of
`ν ∈ (0, 1]`, `s ≥ 0` and `R₀ ≥ 1`. -/
theorem linColl_Yk_estimate (k : ℕ) (η : ℝ) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ ν, 0 < ν → ν ≤ 1 →
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s ν k η (B'.linColl (landau γ hγ hc ht) s g) g ≤
        -(hc.const / 3) * (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g).toReal +
          hc.const * (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η (B'.projMacro s g)).toReal +
          (if k = 0 then 0 else
            Ck * (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν (k - 1) η g).toReal) := by
  set L := landau γ hγ hc ht with hLdef
  set Cg := hc.const
  have hCg : 0 < Cg := hc.const_pos
  obtain ⟨C1, hC1⟩ := Dab_linColl_estimate hγ hc ht B Wt k η (δ := Cg / 12) (by positivity)
  choose C2 hC2 using fun p : MI × MI ↦ Background.commutator_projMacro_YLam B L Wt p.1 p.2 η
  set C2' : ℝ := ∑ p ∈ miPairs k, max (C2 p) 0
  have hC2' : 0 ≤ C2' := Finset.sum_nonneg fun p _ ↦ le_max_right _ _
  set K : ℝ := (5 * Cg * C2' + |C1|) * (k.factorial : ℝ) * (miPairs k).card
  refine ⟨K, by positivity, fun ν hν hν1 B' hB s hs g hg ↦ ?_⟩
  have hmeas : ∀ h : PhaseFn, ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ h p.1 p.2) →
      Measurable fun X ↦ B'.sigmaNormSq L s X (h X) := fun h hh ↦
    measurable_sigmaNormSq_landau hγ hc ht B' s hh
  -- notation
  set D : MI × MI → PhaseFn → PhaseFn := fun p h ↦ B'.Dab Wt s p.1 p.2 h with hD
  set N : PhaseFn → ℝ := fun h ↦ (B'.YLamNormSq L s η h).toReal with hN
  have hPR : ∀ p : MI × MI, IsPhaseRegular η (D p g) := fun p ↦
    Background.isPhaseRegular_Dab B' Wt hg hs p.1 p.2
  have hPRM : IsPhaseRegular η (B'.projMacro s g) := isPhaseRegular_projMacro hg B' hs
  have hfin : ∀ {h : PhaseFn}, IsPhaseRegular η h → B'.YLamNormSq L s η h < ⊤ := fun hh ↦
    Background.YLamNormSq_lt_top_ml B' L hh hs
  set x : MI × MI → ℝ := fun p ↦ N (D p g) with hx
  set y : MI × MI → ℝ := fun p ↦ N (D p (B'.projMacro s g)) with hy
  have hx0 : ∀ p, 0 ≤ x p := fun p ↦ ENNReal.toReal_nonneg
  -- the lower-order sums
  set S : ℝ := if k = 0 then 0 else (B'.YkLamNormSq L Wt s ν (k - 1) η g).toReal with hS
  have hlow : ∀ p ∈ miPairs k, ∀ A : Finset (MI × MI), (∀ q ∈ A, q.1.abs + q.2.abs < p.1.abs +
      p.2.abs) → Background.yCoeff ν k p.1 p.2 * ∑ q ∈ A, x q ≤ (k.factorial : ℝ) * S :=
      linColl_Yk_estimate_hlow hγ hc ht Wt rfl hν hν1 rfl rfl hPR hfin rfl hx0 hS
  -- the estimate for one pair
  have hpair : ∀ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
      B'.YkInner Wt s 1 0 η (D p (B'.linColl L s g)) (D p g) ≤
      Background.yCoeff ν k p.1 p.2 * (-(Cg / 3) * x p + Cg * y p) +
        (5 * Cg * max (C2 p) 0 + |C1|) * ((k.factorial : ℝ) * S) := by
    intro p hp
    have hpk := PhaseCalc.mem_miPairs.1 hp
    have hyc := Implosion.Background.yCoeff_nonneg_ml hν k p.1 p.2
    have h1 := hC1 B' hB s hs p.1 p.2 hpk g hg
    -- the functions
    set Dg := D p g
    set PDg := B'.projMacro s Dg
    set mDg := B'.projMicro s Dg
    set DPg := D p (B'.projMacro s g)
    set cm : PhaseFn := fun X V ↦ DPg X V - PDg X V with hcm
    have hPDg : IsPhaseRegular η PDg := isPhaseRegular_projMacro (hPR p) B' hs
    have hDPg : IsPhaseRegular η DPg := Background.isPhaseRegular_Dab B' Wt hPRM hs p.1 p.2
    have sDg := SmS.of_phaseRegular (hPR p)
    have sPDg := SmS.of_phaseRegular hPDg
    have sDPg := SmS.of_phaseRegular hDPg
    have smDg : SmS mDg := sDg.sub sPDg
    have scm : SmS cm := sDPg.sub sPDg
    -- `D g = P_m D g + P_M D g`, `P_M D g = D P_M g − [D, P_M] g`
    have e1 : Dg = fun X V ↦ mDg X V + PDg X V := by
      funext X V; simp only [mDg, PDg, Background.projMicro]; ring
    have e2 : PDg = fun X V ↦ DPg X V - cm X V := by
      funext X V; simp only [cm]; ring
    have E1 := YLamNormSq_add_le_mc hγ hc ht B' s η smDg sPDg (t := 6 / 5) (by norm_num)
    rw [← e1] at E1
    have E2 := YLamNormSq_sub_le_mc hγ hc ht B' s η sDPg scm (t := 1 / 5) (by norm_num)
    rw [← e2] at E2
    have fDg := hfin (hPR p)
    have fPDg := hfin hPDg
    have fDPg := hfin hDPg
    have fmDg : B'.YLamNormSq L s η mDg < ⊤ := by
      refine lt_of_le_of_lt (YLamNormSq_sub_le_mc hγ hc ht B' s η sDg sPDg (t := 1) one_pos) ?_
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fDg,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top fPDg⟩
    have fcm : B'.YLamNormSq L s η cm < ⊤ :=
      lt_of_le_of_lt (YLamNormSq_sub_le_mc hγ hc ht B' s η sDPg sPDg (t := 1) one_pos)
        (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fDPg,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top fPDg⟩)
    have R1 := ENNReal.toReal_mono (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fmDg,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top fPDg⟩).ne E1
    have R2 := ENNReal.toReal_mono (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fDPg,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top fcm⟩).ne E2
    rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fmDg).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fPDg).ne, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] at R1
    rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fDPg).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fcm).ne, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] at R2
    -- the commutator
    have h3 := hC2 p B' hB s hs hmeas g hg
    set Ms : ℝ := ∑ q ∈ miPairs (p.1.abs + p.2.abs - 1),
      if p.1.abs + p.2.abs = 0 then 0 else x q with hMs
    have R3 : N cm ≤ max (C2 p) 0 * Ms := linColl_Yk_estimate_R3 hγ hc ht Wt rfl hD hN hPR hfin hx
        rfl rfl rfl rfl h3 hMs
    have hMs0 : 0 ≤ Ms := Finset.sum_nonneg fun q _ ↦ by
      split_ifs
      · exact le_rfl
      · exact hx0 q
    have hMlow : Background.yCoeff ν k p.1 p.2 * Ms ≤ (k.factorial : ℝ) * S := by
      by_cases hp0 : p.1.abs + p.2.abs = 0
      · have : Ms = 0 := by rw [hMs]; exact Finset.sum_eq_zero fun q _ ↦ ite_eq_left hp0
        rw [this, mul_zero]
        have : 0 ≤ S := by
          rw [hS]; split_ifs
          · exact le_rfl
          · exact ENNReal.toReal_nonneg
        positivity
      · have : Ms = ∑ q ∈ miPairs (p.1.abs + p.2.abs - 1), x q := by
          rw [hMs]; exact Finset.sum_congr rfl fun q _ ↦ ite_eq_right hp0
        rw [this]
        exact hlow p hp _ fun q hq ↦ by have := PhaseCalc.mem_miPairs.1 hq; omega
    have hLlow := hlow p hp ((miPairs k).filter fun q ↦
      q.1.abs + q.2.abs < p.1.abs + p.2.abs) fun q hq ↦ (Finset.mem_filter.1 hq).2
    -- assemble
    set a := N mDg
    set w := N PDg
    set z := N cm
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hw : 0 ≤ w := ENNReal.toReal_nonneg
    have hz : 0 ≤ z := ENNReal.toReal_nonneg
    have hy0 : 0 ≤ y p := ENNReal.toReal_nonneg
    set Ls := ∑ q ∈ (miPairs k).filter (fun q ↦ q.1.abs + q.2.abs < p.1.abs + p.2.abs), x q
    have hLs0 : 0 ≤ Ls := Finset.sum_nonneg fun q _ ↦ hx0 q
    have h1' : B'.YkInner Wt s 1 0 η (D p (B'.linColl L s g)) (D p g) ≤
        -Cg * a + Cg / 12 * x p + C1 * Ls := h1
    have hC1L : C1 * Ls ≤ |C1| * Ls := mul_le_mul_of_nonneg_right (le_abs_self _) hLs0
    have hkey : B'.YkInner Wt s 1 0 η (D p (B'.linColl L s g)) (D p g) ≤
        -(Cg / 3) * x p + Cg * y p + 5 * Cg * max (C2 p) 0 * Ms + |C1| * Ls := by
      have hxp : x p ≤ (1 + 6 / 5) * a + (1 + (6 / 5)⁻¹) * w := R1
      have hwp : w ≤ (1 + 1 / 5) * y p + (1 + (1 / 5)⁻¹) * z := R2
      nlinarith [mul_le_mul_of_nonneg_left R3 hCg.le, hx0 p]
    have hc2 : 0 ≤ max (C2 p) 0 := le_max_right _ _
    calc Background.yCoeff ν k p.1 p.2 * B'.YkInner Wt s 1 0 η (D p (B'.linColl L s g)) (D p g)
        ≤ Background.yCoeff ν k p.1 p.2 * (-(Cg / 3) * x p + Cg * y p +
          5 * Cg * max (C2 p) 0 * Ms + |C1| * Ls) := mul_le_mul_of_nonneg_left hkey hyc
      _ = Background.yCoeff ν k p.1 p.2 * (-(Cg / 3) * x p + Cg * y p) +
          5 * Cg * max (C2 p) 0 * (Background.yCoeff ν k p.1 p.2 * Ms) +
          |C1| * (Background.yCoeff ν k p.1 p.2 * Ls) := by ring
      _ ≤ _ := by
          have h5 : 0 ≤ 5 * Cg * max (C2 p) 0 := mul_nonneg (mul_nonneg (by norm_num) hCg.le) hc2
          have i1 := mul_le_mul_of_nonneg_left hMlow h5
          have i2 := mul_le_mul_of_nonneg_left hLlow (abs_nonneg C1)
          linarith
  -- summation
  have hInner : B'.YkInner Wt s ν k η (B'.linColl L s g) g = ∑ p ∈ miPairs k,
      Background.yCoeff ν k p.1 p.2 * B'.YkInner Wt s 1 0 η (D p (B'.linColl L s g)) (D p g) := by
    conv_lhs => unfold Background.YkInner
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Implosion.Background.YkInner_zero_ml]
  have hX : (B'.YkLamNormSq L Wt s ν k η g).toReal =
      ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * x p :=
    YkLamNormSq_toReal_mc B' L Wt s hν k η fun q _ ↦ hfin (hPR q)
  have hY : (B'.YkLamNormSq L Wt s ν k η (B'.projMacro s g)).toReal =
      ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * y p :=
    YkLamNormSq_toReal_mc B' L Wt s hν k η fun q _ ↦
      hfin (Background.isPhaseRegular_Dab B' Wt hPRM hs q.1 q.2)
  have hS0 : 0 ≤ S := by
    rw [hS]; split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hlast : (if k = 0 then 0 else
      K * (B'.YkLamNormSq L Wt s ν (k - 1) η g).toReal) = K * S := by
    rw [hS]; split_ifs <;> simp
  rw [hInner, hX, hY, hlast]
  calc ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
        B'.YkInner Wt s 1 0 η (D p (B'.linColl L s g)) (D p g)
      ≤ ∑ p ∈ miPairs k, (Background.yCoeff ν k p.1 p.2 * (-(Cg / 3) * x p + Cg * y p) +
          (5 * Cg * max (C2 p) 0 + |C1|) * ((k.factorial : ℝ) * S)) :=
        Finset.sum_le_sum hpair
    _ ≤ ∑ p ∈ miPairs k, (Background.yCoeff ν k p.1 p.2 * (-(Cg / 3) * x p + Cg * y p) +
          (5 * Cg * C2' + |C1|) * ((k.factorial : ℝ) * S)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have : max (C2 p) 0 ≤ C2' :=
          Finset.single_le_sum (f := fun p ↦ max (C2 p) 0) (fun _ _ ↦ le_max_right _ _) hp
        gcongr
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [mul_add, Finset.sum_add_distrib]
        simp only [K]
        rw [show ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * (-(Cg / 3) * x p) =
            -(Cg / 3) * ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * x p by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring,
          show ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * (Cg * y p) =
            Cg * ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 * y p by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring]
        ring

/-- **BCGJVY Lemma 6.5**, second claim, in the form of `CollisionYEstimates.hk_coercive`: for
`ν ≤ ν_k`, `⟨L_M g, g⟩_{Y^k_η} ≤ −(C̄_γ/4)‖g‖²_{Y^k_{Λ,η}} + C̄_γ‖P_M g‖²_{Y^k_{Λ,η}}`. -/
theorem landau_hk_coercive : ∀ (k : ℕ) (η : ℝ), ∃ νk : ℝ, 0 < νk ∧ νk ≤ 1 ∧
    ∀ ν, 0 < ν → ν ≤ νk → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s ν k η (B'.linColl (landau γ hγ hc ht) s g) g ≤
        -(hc.const / 4) * (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g).toReal +
          hc.const * (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η (B'.projMacro s g)).toReal := by
  intro k η
  obtain ⟨Ck, hCk, hest⟩ := linColl_Yk_estimate hγ hc ht B Wt k η
  have hC := hc.const_pos
  set C := hc.const
  have hd : 0 < 12 * (Ck + 1) := by positivity
  refine ⟨min 1 (C / (12 * (Ck + 1))), lt_min one_pos (div_pos hC hd), min_le_left _ _, ?_⟩
  intro ν hν hνk B' hB s hs g hg
  have hν1 : ν ≤ 1 := le_trans hνk (min_le_left _ _)
  have hνC : ν ≤ C / (12 * (Ck + 1)) := le_trans hνk (min_le_right _ _)
  have h := hest ν hν hν1 B' hB s hs g hg
  set a := (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν k η g).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  split_ifs at h with hk
  · nlinarith
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have hfin := YkLamNormSq_lt_top hγ hc ht Wt hg B' hs ν k
    have hpred : (B'.YkLamNormSq (landau γ hγ hc ht) Wt s ν (k - 1) η g).toReal ≤ ν * a := by
      have h1 := YkLamNormSq_pred_le B' (landau γ hγ hc ht) Wt s hν hk1 η g
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hν.le] at h2
    have h3 : Ck * (ν * a) ≤ C / 12 * a := by
      have : Ck * ν ≤ C / 12 := by
        calc Ck * ν ≤ (Ck + 1) * (C / (12 * (Ck + 1))) :=
              mul_le_mul (by linarith) hνC hν.le (by linarith)
          _ = C / 12 := by field_simp
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left hpred hCk
    nlinarith

end Landau

end KineticTheory.Landau.Implosion
