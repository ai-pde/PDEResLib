import PDEResLib.KineticTheory.Implosion.Spaces

/-!
# Weighted derivatives of the macroscopic projection

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

`P_M f = Σᵢ cᵢ Φᵢ` with `cᵢ = ⟨f, Φᵢ⟩_V`; by Leibniz in `X` and differentiation under the
integral, `D_{α,β} P_M f(X, ·)` is a finite combination of the velocity factors `D_{α',β}Φᵢ(X, ·)`,
`|α'| + |β| ≤ |α| + |β|`, with coefficients bounded by `‖D^{≤|α|+|β|} f(X)‖_{L²_V}`
(`PMRep.Dab_projMacro_repr`, from the expansion `FMAux.comm_expand` of (C.12)). Consequences:

* `PMRep.sigma_Dab_projMacro_le`: `‖D_{α,β} P_M f(X)‖²_σ ≲ C̄_s^{γ+3} Σ_{|p| ≤ |α|+|β|}
  ‖D_p f(X)‖²_{L²_V}` (with (C.27), `FMAux.sigma_Dab_basis_le`), uniformly over siblings and
  `s ≥ 0`; for macroscopic `g = P_M g` this is
  `‖D_{α,β} g‖_σ ≲ C̄_s^{(γ+3)/2} ‖D^{≤|α|+|β|} g‖_{L²}` (BCGJVY proof of (8.4)).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

namespace PMRep

open Background Background.FMAux PhaseCalc

/-- The index set of the expansion of `D_{α,β} P_M f`. -/
abbrev Ix (N : ℕ) := Fin 5 ⊕ (Fin 5 × Fin N)

/-- The basis index of a term of the expansion. -/
def ix (N : ℕ) : Ix N → Fin 5 := Sum.elim id Prod.fst

/-- `S_n f(X) = Σ_{|α|+|β| ≤ n} ‖D_{α,β} f(X)‖²_{L²_V}`. -/
def Sn (B' : Background) (Wt : SpatialWeight) (s : ℝ) (n : ℕ) (f : PhaseFn) (X : Vel 3) :
    ℝ≥0∞ :=
  ∑ p ∈ miPairs n, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)

/-- If `p ∈ miPairs n`, then `∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)` is bounded
above by `Sn B' Wt s n f X`. -/
theorem le_Sn (B' : Background) (Wt : SpatialWeight) (s : ℝ) {n : ℕ} (f : PhaseFn) (X : Vel 3)
    {p : MI × MI} (hp : p ∈ miPairs n) :
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) ≤ Sn B' Wt s n f X :=
  Finset.single_le_sum (f := fun p : MI × MI ↦
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) (fun _ _ ↦ zero_le) hp

/-- If `m ≤ n`, then `Sn B' Wt s m f X` is bounded above by `Sn B' Wt s n f X`. -/
theorem Sn_mono (B' : Background) (Wt : SpatialWeight) (s : ℝ) {m n : ℕ} (h : m ≤ n)
    (f : PhaseFn) (X : Vel 3) : Sn B' Wt s m f X ≤ Sn B' Wt s n f X :=
  Finset.sum_le_sum_of_subset_of_nonneg (miPairs_mono h) fun _ _ _ ↦ zero_le

/-- **The expansion of `D_{α,β} P_M f`**: pointwise in `X`, `D_{α,β} P_M f(X, ·) =
Σₜ cₜ D_{bₜ}Φ_{iₜ}(X, ·)` with `bₜ ∈ miPairs (|α| + |β|)` and `cₜ² ≲ S_{|α|+|β|} f(X)`,
uniformly over siblings and `s ≥ 0`. -/
theorem Dab_projMacro_repr (B : Background) (Wt : SpatialWeight) (α β : MI) :
    ∃ (C : ℝ) (N : ℕ) (b : Ix N → MI × MI), 0 ≤ C ∧ (∀ t, b t ∈ miPairs (α.abs + β.abs)) ∧
      ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (f : PhaseFn), IsPhaseRegular η f → ∀ X,
        ∃ c : Ix N → ℝ, (∀ t, ENNReal.ofReal (c t ^ 2) ≤
            ENNReal.ofReal C * Sn B' Wt s (α.abs + β.abs) f X) ∧
          ∀ V, B'.Dab Wt s α β (B'.projMacro s f) X V =
            ∑ t, c t * B'.Dab Wt s (b t).1 (b t).2 (B'.basis (ix N t) s) X V := by
  set n := α.abs + β.abs with hn_def
  obtain ⟨K, hK0, hK⟩ := basis_Dab_L2 B Wt n
  set N := (partsNR (lX α)).length
  refine ⟨2 * K + 2 * (4 ^ n * K), N, Sum.elim (fun _ ↦ ((0 : MI), β))
    (fun q ↦ (cnt (partsNR (lX α))[q.2.val].2, β)), by positivity, ?_, ?_⟩
  · rintro (i | q)
    · exact mem_miPairs.2 (by simp [miabs_zero, n])
    · have hc := cnt_le_of_parts (List.getElem_mem q.2.isLt)
      rw [length_lX] at hc
      exact mem_miPairs.2 (by
        change (cnt (partsNR (lX α))[q.2.val].2).abs + β.abs ≤ n
        omega)
  intro B' hB' s hs η f hf X
  have hfS : Sm f := hf.1
  set S := Sn B' Wt s n f X
  have hS1 : ∀ a : MI, a.abs ≤ n → ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s a 0 f X V ^ 2) ≤ S :=
    fun a ha ↦ le_Sn B' Wt s f X (p := (a, 0)) (mem_miPairs.2 (by
        simp only [miabs_zero, add_zero]
        exact ha))
  have hS2 : ∀ m ≤ n, ∑ p ∈ miPairs m,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) ≤ S := fun m hm ↦
    Sn_mono B' Wt s hm f X
  have hKi : ∀ i : Fin 5, ∀ p ∈ miPairs n,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.basis i s) X V ^ 2) ≤ ENNReal.ofReal K :=
    fun i p hp ↦ hK B' hB' s hs X i p hp
  have hΦL2 : ∀ i : Fin 5, ∫⁻ V, ENNReal.ofReal (B'.basis i s X V ^ 2) ≤ ENNReal.ofReal K := by
    intro i
    have h := hKi i (0, 0) (mem_miPairs.2 (by simp [miabs_zero]))
    simp only [Dab_zero] at h
    exact h
  have hlα : (lX α).length ≤ n := by rw [length_lX]; omega
  set r : Fin 5 → ℝ := fun i ↦ ∫ W, ∑ j : Fin N,
      B'.Dab Wt s (cnt (partsNR (lX α))[j.val].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR (lX α))[j.val].2) 0 (B'.basis i s) X W with hr
  set c2 : Fin 5 × Fin N → ℝ := fun q ↦
      (∫ W, B'.Dab Wt s (cnt (partsNR (lX α))[q.2.val].1) 0 f X W * B'.basis q.1 s X W) +
        ∫ W, ∑ j : Fin (partsNR (partsNR (lX α))[q.2.val].1).length,
          B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.val].1)[j.val].1) 0 f X W *
            B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.val].1)[j.val].2) 0
              (B'.basis q.1 s) X W with hc2
  set a1 : Fin 5 → ℝ := fun i ↦ ∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W with ha1
  -- a generic coefficient bound: first part plus lower-order part
  have hsplit : ∀ (x y : ℝ) (l : ℕ), l ≤ n →
      ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal K * S →
      ENNReal.ofReal (y ^ 2) ≤ ENNReal.ofReal (4 ^ l * K) * S →
      ENNReal.ofReal ((x + y) ^ 2) ≤ ENNReal.ofReal (2 * K + 2 * (4 ^ n * K)) * S := by
    intro x y l hl hx hy
    have h4 : (4 : ℝ) ^ l * K ≤ 4 ^ n * K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hK0
    refine (ofReal_sq_add_le x y).trans ?_
    calc 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2)
        ≤ 2 * (ENNReal.ofReal K * S) + 2 * (ENNReal.ofReal (4 ^ n * K) * S) := by
          gcongr
          exact hy.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) S)
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          ring
  refine ⟨Sum.elim (fun i ↦ a1 i + r i) c2, ?_, ?_⟩
  · rintro (i | q)
    · refine hsplit _ _ (lX α).length hlα ?_ ?_
      · exact (coef_first_le B' Wt s α X hfS (sm_basis B' i s) (hΦL2 i)).trans
          (mul_le_mul_right (hS1 α (by omega)) _)
      · exact (coef_rest_le B' Wt s f (lX α) X hlα hK0 hfS (sm_basis B' i s) (hKi i)).trans
          (mul_le_mul_right (hS2 _ (by omega)) _)
    · obtain ⟨-, -, h3⟩ := partsNR_spec (lX α) _ (List.getElem_mem q.2.isLt)
      rw [length_lX] at h3
      have hl : ((partsNR (lX α))[q.2.val].1).length ≤ n := by omega
      refine hsplit _ _ _ hl ?_ ?_
      · exact (coef_first_le B' Wt s _ X hfS (sm_basis B' q.1 s) (hΦL2 q.1)).trans
          (mul_le_mul_right (hS1 _ (by rw [miabs_cnt]; omega)) _)
      · exact (coef_rest_le B' Wt s f _ X hl hK0 hfS (sm_basis B' q.1 s) (hKi q.1)).trans
          (mul_le_mul_right (hS2 _ (by omega)) _)
  · intro V
    have h := comm_expand B' Wt hs hf α β X V
    have hPM : B'.projMacro s (B'.Dab Wt s α β f) X V =
        ∑ i, (∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) * B'.basis i s X V := rfl
    rw [hPM] at h
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ix, id, add_mul, Finset.sum_add_distrib]
    linarith

/-- **`σ`-norm of `D_{α,β} P_M f`** (BCGJVY proof of (8.4), with (C.27)):
`‖D_{α,β} P_M f(X)‖²_σ ≲ C̄_s^{γ+3} S_{|α|+|β|} f(X)`, uniformly over siblings and `s ≥ 0`. -/
theorem sigma_Dab_projMacro_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (α β : MI) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (f : PhaseFn),
      IsPhaseRegular η f → ∀ X,
        B'.sigmaNormSq Q s X (B'.Dab Wt s α β (B'.projMacro s f) X) ≤
          ENNReal.ofReal C * ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) *
            Sn B' Wt s (α.abs + β.abs) f X := by
  obtain ⟨C, N, b, hC0, hb, hrep⟩ := Dab_projMacro_repr B Wt α β
  obtain ⟨Cψ, hCψ0, hCψ⟩ := sigma_Dab_basis_le B Q Wt (α.abs + β.abs)
  refine ⟨Fintype.card (Ix N) * (Fintype.card (Ix N) * (Cψ * C)), by positivity,
    fun B' hB' s hs η f hf X ↦ ?_⟩
  obtain ⟨c, hc, heq⟩ := hrep B' hB' s hs η f hf X
  set S := Sn B' Wt s (α.abs + β.abs) f X
  set Λ := ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3))
  have e : B'.Dab Wt s α β (B'.projMacro s f) X = fun V ↦
      ∑ t, c t * B'.Dab Wt s (b t).1 (b t).2 (B'.basis (ix N t) s) X V := funext heq
  rw [e]
  refine (sigma_sum_le B' Q s X c _ fun t ↦
    isSchwartzFn_Dab_basis B' Wt hs (ix N t) (b t).1 (b t).2 X).trans ?_
  calc (Fintype.card (Ix N) : ℝ≥0∞) * ∑ t, ENNReal.ofReal (c t ^ 2) *
        B'.sigmaNormSq Q s X (B'.Dab Wt s (b t).1 (b t).2 (B'.basis (ix N t) s) X)
      ≤ (Fintype.card (Ix N) : ℝ≥0∞) * ∑ _t : Ix N, (ENNReal.ofReal C * S) *
          (ENNReal.ofReal Cψ * Λ) := by
        gcongr with t
        · exact hc t
        · exact hCψ B' hB' s hs X (ix N t) (b t) (hb t)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        ring

end PMRep

end KineticTheory.Landau.Implosion
