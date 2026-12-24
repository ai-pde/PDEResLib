import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.PrincipalPart

/-!
# Top order (4.14), (4.15) and Theorem 4.2 (BCGJVY §4.1)

`remainder_absorb` ((4.14), from Lemmas B.2, B.3), `coercivity_top` ((4.15)); Theorem 4.2:
`coercivity_strong`, `coercivity` ((4.5a)), `coercivity_LE`, `coercivity_critical` ((4.5c)).
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_bracket)
open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

section TopOrder

variable {χ : R3 → ℝ}

open HyperbolicEquations.WeightedL2 (Good pdw wSys)

open HyperbolicEquations (pd) in
/-- **(4.8)**: the remainder of (4.7) is of lower order,
`|R_k W| ≲ₖ Σ_{i<2k} ⟨X⟩^{−2k+i−r}|∇ⁱW|`, uniformly in `s ≥ 0`, `R₀ ≥ 1`, for radially symmetric
`W`. Proof (paper): the radial Leibniz rule Lemma B.1 (the `∇F`-term of `Δᵏ(F·∇G)` is exactly
`2k∂_ξF ΔᵏG` for radial `F, G`), and the decay (3.1a), (3.3a), (A.4), (A.5) of the coefficients. -/
theorem topRem_le (hχ : IsRadialCutoff χ) (k : ℕ) :
    ∃ C : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest, ∀ X : R3,
      ‖topRem P χ R0 s k W X‖ ≤ C * remSum P k W X := by
  rcases k with _ | k
  · refine ⟨0, fun R0 s _ _ W _ X => ?_⟩
    simp [topRem, principalOp, lapIter]
  obtain ⟨KA, hKA⟩ := Acoef_iteratedFDeriv_le P hχ
  obtain ⟨KZ, hKZ⟩ := Zcoef_iteratedFDeriv_le P hχ
  obtain ⟨K1, hK1⟩ := exists_U_aniso_le P
  obtain ⟨K2, hK2⟩ := exists_Cs_grad_le P hχ
  set N := 2 * (k + 1)
  set SA := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * |KA i|
  set SZ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * |KZ i|
  refine ⟨(3 * (3 ^ (k + 1) * SA) + 3 ^ (k + 1) * SZ +
    (N : ℝ) * (5 * (12 * |K1| + 6 * |K2|) * 3 ^ k)) * 3 ^ N, fun R0 s hR0 hs W hW X => ?_⟩
  obtain ⟨hW1, -, hW3⟩ := hW
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hsm := modBg_smooth P hχ hR0' s
  have hSr := radStr_of_isRadialField hW1 hW3
  have hcont : Continuous (fun X => ‖topRem P χ R0 s (k + 1) W X‖) := by
    refine continuous_norm.comp ?_
    have h1 := (contDiff_lapIter (k + 1) (hsm.contDiff_opE hW1)).continuous
    have hV := contDiff_lapIter (k + 1) hW1
    have h2 := (hsm.contDiff_opE hV).continuous
    have h3 : Continuous fun X => commMat P χ R0 s X (lapIter (k + 1) W X) :=
      (continuous_commMat P hχ R0 s).clm_apply hV.continuous
    have h4 : Continuous fun X => ((2 * (k + 1) : ℕ) : ℂ) •
        commMat P χ R0 s X (lapIter (k + 1) W X) :=
      Continuous.smul (f := fun _ => ((2 * (k + 1) : ℕ) : ℂ)) continuous_const h3
    exact h1.sub (h2.sub h4)
  have hS0 := remSum_nonneg P (k + 1) W
  -- the bound away from `0`
  have key : ∀ X : R3, X ≠ 0 → ‖topRem P χ R0 s (k + 1) W X‖ ≤
      (3 * (3 ^ (k + 1) * SA) + 3 ^ (k + 1) * SZ +
        (N : ℝ) * (5 * (12 * |K1| + 6 * |K2|) * 3 ^ k)) * 3 ^ N * remSum P (k + 1) W X := by
    intro X hX
    set T := 3 ^ N * remSum P (k + 1) W X
    have hT : 0 ≤ T := by have := hS0 X; positivity
    have hmain := norm_lapIter_opE_sub_le (bg := P.modBg χ R0) (s := s)
      (fun j => hsm.contDiff_Acoef j) hsm.contDiff_Zcoef hW1 k (commMat P χ R0 s X) X
    have eT : topRem P χ R0 s (k + 1) W X = lapIter (k + 1) (opE (P.modBg χ R0) s W) X -
        (opE (P.modBg χ R0) s (lapIter (k + 1) W) X -
          ((2 * (k + 1) : ℕ) : ℂ) • commMat P χ R0 s X (lapIter (k + 1) W X)) := rfl
    rw [eT]
    refine hmain.trans ?_
    -- the `A_j` remainders
    have hAj : ∀ j : Fin 3, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (if 2 ≤ i then ‖iteratedFDeriv ℝ i (Acoef (P.modBg χ R0) s j) X‖ else 0) *
          ‖iteratedFDeriv ℝ (N - i) (pd j W) X‖ ≤ SA * T := by
      intro j
      refine leib_sum_le fun i hi => ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      split_ifs with h2
      · have hp := norm_iteratedFDeriv_pd_le hW1 j (N - i) X
        have ha := hKA R0 s hR0 hs X j i h2
        have ht := term_le_remSum P (k + 1) W X (n := N - i + 1) (by omega)
          (e := -P.r + 1 - i) (by
            have h0 : (N - i + 1 : ℕ) + i = 2 * (k + 1) + 1 := by omega
            have h1 := congrArg (Nat.cast : ℕ → ℝ) h0
            push_cast at h1 ⊢
            linarith)
        rw [show N - i + 1 = N - i + 1 from rfl] at ht
        have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r + 1 - i)).le
        calc ‖iteratedFDeriv ℝ i (Acoef (P.modBg χ R0) s j) X‖ *
              ‖iteratedFDeriv ℝ (N - i) (pd j W) X‖
            ≤ (|KA i| * bracket X ^ (-P.r + 1 - i)) * ‖iteratedFDeriv ℝ (N - i + 1) W X‖ :=
              mul_le_mul (ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hj)) hp
                (norm_nonneg _) (by positivity)
          _ = |KA i| * (bracket X ^ (-P.r + 1 - i) * ‖iteratedFDeriv ℝ (N - i + 1) W X‖) := by ring
          _ ≤ |KA i| * T := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      · simp only [zero_mul]; positivity
    -- the `Z` remainder
    have hZs : ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (if 1 ≤ i then ‖iteratedFDeriv ℝ i (Zcoef (P.modBg χ R0) s) X‖ else 0) *
          ‖iteratedFDeriv ℝ (N - i) W X‖ ≤ SZ * T := by
      refine leib_sum_le fun i hi => ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      split_ifs with h1
      · have ha := hKZ R0 s hR0 hs X i h1
        have ht := term_le_remSum P (k + 1) W X (n := N - i) (by omega)
          (e := -P.r - i) (by
            have h0 : (N - i : ℕ) + i = 2 * (k + 1) := by omega
            have h1 := congrArg (Nat.cast : ℕ → ℝ) h0
            push_cast at h1 ⊢
            linarith)
        have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r - i)).le
        calc ‖iteratedFDeriv ℝ i (Zcoef (P.modBg χ R0) s) X‖ * ‖iteratedFDeriv ℝ (N - i) W X‖
            ≤ (|KZ i| * bracket X ^ (-P.r - i)) * ‖iteratedFDeriv ℝ (N - i) W X‖ :=
              mul_le_mul_of_nonneg_right (ha.trans
                (mul_le_mul_of_nonneg_right (le_abs_self _) hj)) (norm_nonneg _)
          _ = |KZ i| * (bracket X ^ (-P.r - i) * ‖iteratedFDeriv ℝ (N - i) W X‖) := by ring
          _ ≤ |KZ i| * T := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      · simp only [zero_mul]; positivity
    -- the radial cancellation
    have hV := contDiff_lapIter k hW1
    have hSV := hSr.applyLapIter k hW1
    have hQ := norm_commErr_le P hχ R0 s hV hSV (hSV.applyLap hV) hX
    have hDV : ‖fderiv ℝ (lapIter k W) X‖ ≤ 3 ^ k * ‖iteratedFDeriv ℝ (2 * k + 1) W X‖ := by
      have := norm_iteratedFDeriv_lapIter_le k hW1 1 X
      rwa [norm_iteratedFDeriv_one, show 1 + 2 * k = 2 * k + 1 by ring] at this
    have hc1 := hK1 X hX
    have hc2 := hK2 R0 s hR0 hs X hX
    have ht := term_le_remSum P (k + 1) W X (n := 2 * k + 1) (by omega) (e := -P.r - 1)
      (by push_cast; ring)
    have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r - 1)).le
    have hQ' : ‖∑ j : Fin 3, ∑ m : Fin 3, fderiv ℝ (Acoef (P.modBg χ R0) s j) X (e3 m)
        (pd m (pd j (lapIter k W)) X) - commMat P χ R0 s X (lap (lapIter k W) X)‖ ≤
          5 * (12 * |K1| + 6 * |K2|) * 3 ^ k * T := by
      refine hQ.trans ?_
      have e1 : 12 * (|deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖| / ‖X‖) +
          6 * (‖fderiv ℝ (modSound P χ R0 s) X‖ / ‖X‖) ≤
            (12 * |K1| + 6 * |K2|) * bracket X ^ (-P.r - 1) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self K1) hj
        have := mul_le_mul_of_nonneg_right (le_abs_self K2) hj
        nlinarith
      have hD0 := norm_nonneg (iteratedFDeriv ℝ (2 * k + 1) W X)
      calc 5 * (12 * (|deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖| / ‖X‖) +
            6 * (‖fderiv ℝ (modSound P χ R0 s) X‖ / ‖X‖)) * ‖fderiv ℝ (lapIter k W) X‖
          ≤ 5 * ((12 * |K1| + 6 * |K2|) * bracket X ^ (-P.r - 1)) *
              (3 ^ k * ‖iteratedFDeriv ℝ (2 * k + 1) W X‖) := by
            gcongr
        _ = 5 * (12 * |K1| + 6 * |K2|) * 3 ^ k *
              (bracket X ^ (-P.r - 1) * ‖iteratedFDeriv ℝ (2 * k + 1) W X‖) := by ring
        _ ≤ 5 * (12 * |K1| + 6 * |K2|) * 3 ^ k * T :=
            mul_le_mul_of_nonneg_left ht (by positivity)
    have h3pow : (0 : ℝ) ≤ 3 ^ (k + 1) := by positivity
    have hsumA : ∑ j : Fin 3, 3 ^ (k + 1) * ∑ i ∈ Finset.range (N + 1),
        (N.choose i : ℝ) * (if 2 ≤ i then ‖iteratedFDeriv ℝ i (Acoef (P.modBg χ R0) s j) X‖
          else 0) * ‖iteratedFDeriv ℝ (N - i) (pd j W) X‖ ≤
          3 * (3 ^ (k + 1) * (SA * T)) := by
      have : ∀ j : Fin 3, 3 ^ (k + 1) * ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * (if 2 ≤ i then ‖iteratedFDeriv ℝ i (Acoef (P.modBg χ R0) s j) X‖
            else 0) * ‖iteratedFDeriv ℝ (N - i) (pd j W) X‖ ≤
            3 ^ (k + 1) * (SA * T) := fun j =>
        mul_le_mul_of_nonneg_left (hAj j) h3pow
      refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
      simp
    have hZ' : 3 ^ (k + 1) * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (if 1 ≤ i then ‖iteratedFDeriv ℝ i (Zcoef (P.modBg χ R0) s) X‖ else 0) *
          ‖iteratedFDeriv ℝ (N - i) W X‖ ≤ 3 ^ (k + 1) * (SZ * T) :=
      mul_le_mul_of_nonneg_left hZs h3pow
    have hN0 : (0 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hQ'' := mul_le_mul_of_nonneg_left hQ' hN0
    calc _ ≤ 3 * (3 ^ (k + 1) * (SA * T)) + 3 ^ (k + 1) * (SZ * T) +
          ((2 * (k + 1) : ℕ) : ℝ) * (5 * (12 * |K1| + 6 * |K2|) * 3 ^ k * T) := by
          gcongr
      _ = _ := by simp only [T, N]; push_cast; ring
  -- extend to `X = 0` by continuity
  have hcl : IsClosed {X : R3 | ‖topRem P χ R0 s (k + 1) W X‖ ≤
      (3 * (3 ^ (k + 1) * SA) + 3 ^ (k + 1) * SZ +
        (N : ℝ) * (5 * (12 * |K1| + 6 * |K2|) * 3 ^ k)) * 3 ^ N * remSum P (k + 1) W X} :=
    isClosed_le hcont (continuous_const.mul (continuous_remSum P (k + 1) hW1))
  have hsub : ({0}ᶜ : Set R3) ⊆ {X : R3 | ‖topRem P χ R0 s (k + 1) W X‖ ≤
      (3 * (3 ^ (k + 1) * SA) + 3 ^ (k + 1) * SZ +
        (N : ℝ) * (5 * (12 * |K1| + 6 * |K2|) * 3 ^ k)) * 3 ^ N * remSum P (k + 1) W X} :=
    fun X hX => key X hX
  have := hcl.closure_subset_iff.2 hsub
  rw [(dense_compl_singleton (0 : R3)).closure_eq] at this
  exact this (mem_univ X)

/-! #### Proof of (4.14) from Lemmas B.2, B.3 -/

/-- Assume `f` is continuous, `K` is compact, and `∀ X, X ∉ K → f X = 0`. Then `f` is integrable.
-/
theorem integrable_of_vanish {f : R3 → ℝ} (hf : Continuous f) {K : Set R3} (hK : IsCompact K)
    (h : ∀ X, X ∉ K → f X = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)

/-- Weighted Young inequality: `a x y ≤ ε (a y²) + a x² / (4ε)` for `a ≥ 0`, `ε > 0`. -/
theorem mul_mul_le_mul_mul_sq_add_mul_sq_div_four_mul (a x y ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    a * x * y ≤ ε * (a * y ^ 2) + a * x ^ 2 / (4 * ε) := by
  have h1 : x * y ≤ ε * y ^ 2 + x ^ 2 / (4 * ε) := by
    have h2 : 0 ≤ (2 * ε * y - x) ^ 2 / (4 * ε) := by positivity
    have h3 : (2 * ε * y - x) ^ 2 / (4 * ε) = ε * y ^ 2 + x ^ 2 / (4 * ε) - x * y := by
      field_simp; ring
    linarith
  have := mul_le_mul_of_nonneg_left h1 ha
  calc a * x * y = a * (x * y) := by ring
    _ ≤ a * (ε * y ^ 2 + x ^ 2 / (4 * ε)) := this
    _ = _ := by ring

/-- The pointwise Young step of (4.14), for one `i < 2k`. -/
theorem remainder_pt {φv jv K C ε g V η : ℝ} (hj : 1 ≤ jv) (hφ0 : 0 ≤ φv) (hφ : φv ≤ K * jv)
    (hε : 0 < ε) (hg : 0 ≤ g) (i k : ℕ) :
    φv ^ (2 * (2 * k)) * jv ^ η * (C * (jv ^ (-(2 * k : ℝ) + i - P.r) * √g) * V) ≤
      ε * (φv ^ (2 * (2 * k)) * jv ^ (η - P.r) * V ^ 2) +
        C ^ 2 / (4 * ε) * K ^ (2 * (2 * k)) * (jv ^ (2 * (i : ℝ) * 1 + (η - P.r)) * g) := by
  have hj0 : 0 < jv := by linarith
  set u := jv ^ (-(2 * k : ℝ) + i)
  set a := φv ^ (2 * (2 * k)) * jv ^ (η - P.r)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (Real.rpow_pos_of_pos hj0 _).le
  have e1 : φv ^ (2 * (2 * k)) * jv ^ η * (C * (jv ^ (-(2 * k : ℝ) + i - P.r) * √g) * V) =
      a * (C * u * √g) * V := by
    have : jv ^ η * jv ^ (-(2 * k : ℝ) + i - P.r) = jv ^ (η - P.r) * u := by
      rw [← Real.rpow_add hj0, ← Real.rpow_add hj0]; ring_nf
    simp only [a]
    linear_combination (φv ^ (2 * (2 * k)) * C * √g * V) * this
  rw [e1]
  refine (mul_mul_le_mul_mul_sq_add_mul_sq_div_four_mul a (C * u * √g) V ε ha hε).trans
      (add_le_add le_rfl ?_)
  have hu2 : u ^ 2 * jv ^ ((2 * (2 * k) : ℕ) : ℝ) = jv ^ (2 * (i : ℝ)) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hj0.le, ← Real.rpow_add hj0]
    push_cast; ring_nf
  have hφK : φv ^ (2 * (2 * k)) ≤ K ^ (2 * (2 * k)) * jv ^ ((2 * (2 * k) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ hφ0 hφ _
  have hpos : 0 ≤ jv ^ (η - P.r) * (u ^ 2 * g) :=
    mul_nonneg (Real.rpow_pos_of_pos hj0 _).le (mul_nonneg (sq_nonneg _) hg)
  have e2 : a * (C * u * √g) ^ 2 / (4 * ε) =
      C ^ 2 / (4 * ε) * (φv ^ (2 * (2 * k)) * (jv ^ (η - P.r) * (u ^ 2 * g))) := by
    simp only [a]; rw [mul_pow, mul_pow, Real.sq_sqrt hg]; ring
  have e3 : jv ^ (2 * (i : ℝ) * 1 + (η - P.r)) =
      jv ^ (η - P.r) * jv ^ (2 * (i : ℝ)) := by
    rw [← Real.rpow_add hj0]; ring_nf
  rw [e2, e3, ← hu2]
  have hC : 0 ≤ C ^ 2 / (4 * ε) := by positivity
  calc C ^ 2 / (4 * ε) * (φv ^ (2 * (2 * k)) * (jv ^ (η - P.r) * (u ^ 2 * g)))
      ≤ C ^ 2 / (4 * ε) * ((K ^ (2 * (2 * k)) * jv ^ ((2 * (2 * k) : ℕ) : ℝ)) *
          (jv ^ (η - P.r) * (u ^ 2 * g))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφK hpos) hC
    _ = _ := by ring

/-- **(4.14)**: the remainder pairing is absorbed, by Lemmas B.2, B.3 (`δ₁ = 1`, `δ₂ = η − r`). -/
theorem remainder_absorb (w : Phi1Weight P χ) (η : ℝ) {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    ∃ C' : ℝ, ∀ W : R3 → St5, IsTestField W →
      ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * (C * remSum P k W X * ‖lapIter k W X‖) ≤
        1 / 2 * (∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) * ‖lapIter k W X‖ ^ 2) +
          C' * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 := by
  obtain ⟨c, K, hc, hφ⟩ := w.comparable
  have hK : 0 < K := by
    have h := hφ 0
    have := w.field_pos 0
    have hj := bracket_pos (0 : R3)
    by_contra hK; push Not at hK; nlinarith
  set N := 2 * k
  set ε : ℝ := 1 / (8 * k)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε : 0 < ε := by positivity
  set A : ℝ := C ^ 2 / (4 * ε) * K ^ (2 * N)
  have hA : 0 ≤ A := by positivity
  set D : ℝ := (c ^ (2 * N))⁻¹
  have hD : 0 < D := by positivity
  set ν : ℝ := 1 / (8 * A * N * D + 1)
  have hNν : 0 < (N : ℝ) := by positivity
  have hν : 0 < ν := by positivity
  have hkey : A * N * ν * 2 * D ≤ 1 / 4 := by
    have h1 : A * N * ν * 2 * D = 2 * (A * N * D) / (8 * (A * N * D) + 1) := by
      simp only [ν]; field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hA hNν.le) hD.le]
  have hB2 : ∀ i : ℕ, ∃ Ci : ℝ, i < N → ∀ f : R3 → St5, IsTestField f →
      Iw 1 (η - P.r) i f ≤ ν * Iw 1 (η - P.r) N f + Ci * Iw 1 (η - P.r) 0 f := fun i => by
    by_cases hi : i < N
    · obtain ⟨Ci, h⟩ := interp_B2 one_pos le_rfl (η - P.r) hi hν
      exact ⟨Ci, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Ci hCi using hB2
  obtain ⟨C3, hC3⟩ := interp_B3 one_pos le_rfl (η - P.r) k one_pos
  refine ⟨A * (N * ν * |C3| + ∑ i ∈ Finset.range N, |Ci i|), fun W hW => ?_⟩
  have hc1 := hW.1
  have hcW := hc1.continuous
  set V := lapIter k W
  have hcV : Continuous V := (contDiff_lapIter k hc1).continuous
  set KS := tsupport W ∪ tsupport V
  have hKS : IsCompact KS := hW.2.isCompact.union (hasCompactSupport_lapIter k hW.2)
  have hW0 : ∀ X, X ∉ KS → W X = 0 := fun X hX =>
    image_eq_zero_of_notMem_tsupport fun h => hX (Or.inl h)
  have hV0 : ∀ X, X ∉ KS → V X = 0 := fun X hX =>
    image_eq_zero_of_notMem_tsupport fun h => hX (Or.inr h)
  have hg0 : ∀ X, X ∉ KS → ∀ j, gradSq j W X = 0 := fun X hX j =>
    gradSq_eq_zero (fun h => hX (Or.inl h)) j
  have hφc : Continuous w.field := w.contDiff_field'.continuous
  set I0 := ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2
  have hI0 : Iw 1 (η - P.r) 0 W = I0 := by
    simp only [Iw, gradSq_zero, I0, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add]
  set S := ∫ X, w.field X ^ (2 * N) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2
  have hS0 : 0 ≤ S := integral_nonneg fun X => mul_nonneg (mul_nonneg
    (pow_nonneg (w.field_pos X).le _) (Real.rpow_pos_of_pos (bracket_pos X) _).le) (sq_nonneg _)
  have hI00 : 0 ≤ I0 :=
    integral_nonneg fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (sq_nonneg _)
  -- integrability
  have iL : Integrable fun X => w.field X ^ (2 * N) * bracket X ^ η *
      (C * remSum P k W X * ‖V X‖) :=
    integrable_of_vanish (((hφc.pow _).mul (continuous_bracket_rpow _)).mul
      ((continuous_const.mul (continuous_remSum P k hc1)).mul hcV.norm)) hKS
      fun X hX => by simp [hV0 X hX]
  have iS : Integrable fun X => w.field X ^ (2 * N) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2 :=
    integrable_of_vanish (((hφc.pow _).mul (continuous_bracket_rpow _)).mul (hcV.norm.pow 2)) hKS
      fun X hX => by simp [hV0 X hX]
  have iG : ∀ i ∈ Finset.range N,
      Integrable fun X => bracket X ^ (2 * (i : ℝ) * 1 + (η - P.r)) * gradSq i W X :=
    fun i _ => integrable_of_vanish ((continuous_bracket_rpow _).mul
      (continuous_gradSq i (hc1.of_le (by exact_mod_cast le_top)))) hKS fun X hX => by
        simp [hg0 X hX]
  -- pointwise
  have hpt : ∀ X, w.field X ^ (2 * N) * bracket X ^ η * (C * remSum P k W X * ‖V X‖) ≤
      1 / 4 * (w.field X ^ (2 * N) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2) +
        A * ∑ i ∈ Finset.range N, bracket X ^ (2 * (i : ℝ) * 1 + (η - P.r)) * gradSq i W X := by
    intro X
    have h1 : w.field X ^ (2 * N) * bracket X ^ η * (C * remSum P k W X * ‖V X‖) =
        ∑ i ∈ Finset.range N, w.field X ^ (2 * (2 * k)) * bracket X ^ η *
          (C * (bracket X ^ (-(2 * k : ℝ) + i - P.r) * √(gradSq i W X)) * ‖V X‖) := by
      simp only [remSum, Finset.mul_sum, Finset.sum_mul]; rfl
    rw [h1]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) =>
      remainder_pt P (one_le_bracket X) (w.field_pos X).le (hφ X).2 hε (gradSq_nonneg i W X) i k
        (C := C) (V := ‖V X‖) (η := η)
    refine h2.trans (le_of_eq ?_)
    have hNε : (N : ℝ) * ε = 1 / 4 := by
      simp only [N, ε]; push_cast; field_simp; norm_num
    have hNε' : ∀ x : ℝ, (N : ℝ) * (ε * x) = 1 / 4 * x := fun x => by rw [← mul_assoc, hNε]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.mul_sum, hNε']
  -- integrate
  have hint := integral_mono iL ((iS.const_mul _).add
    ((integrable_finsetSum _ iG).const_mul A)) hpt
  have hRHS : ∫ X, (1 / 4 * (w.field X ^ (2 * N) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2) +
      A * ∑ i ∈ Finset.range N, bracket X ^ (2 * (i : ℝ) * 1 + (η - P.r)) * gradSq i W X) =
      1 / 4 * S + A * ∑ i ∈ Finset.range N,
        ∫ X, bracket X ^ (2 * (i : ℝ) * 1 + (η - P.r)) * gradSq i W X := by
    rw [integral_add (iS.const_mul _) ((integrable_finsetSum _ iG).const_mul A),
      integral_const_mul, integral_const_mul, integral_finsetSum _ iG]
  simp only [Pi.add_apply] at hint
  rw [hRHS] at hint
  -- Lemma B.2 and B.3
  have hsum : ∑ i ∈ Finset.range N, ∫ X, bracket X ^ (2 * (i : ℝ) * 1 + (η - P.r)) * gradSq i W X ≤
      N * ν * Iw 1 (η - P.r) N W + (∑ i ∈ Finset.range N, |Ci i|) * I0 := by
    have h := Finset.sum_le_sum fun i (hi : i ∈ Finset.range N) =>
      ((hCi i (Finset.mem_range.1 hi) W hW).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_abs_self (Ci i)) (Iw_nonneg _ _ _ _))))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, hI0] at h
    refine (le_of_eq ?_).trans (h.trans (le_of_eq (by ring)))
    rfl
  have hN3 : Iw 1 (η - P.r) N W ≤ (1 + 1) * (∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 +
      (η - P.r)) * ‖V X‖ ^ 2) + C3 * I0 := by
    have := hC3 W hW; rw [hI0] at this; exact this
  have hJ : ∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η - P.r)) * ‖V X‖ ^ 2 ≤ D * S := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_vanish ((continuous_bracket_rpow _).mul (hcV.norm.pow 2))
      hKS fun X hX => by simp [hV0 X hX]) (iS.const_mul _) fun X => ?_
    have hj := bracket_pos X
    have hcj : c ^ (2 * N) * bracket X ^ (2 * N) ≤ w.field X ^ (2 * N) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hφ X).1 _
    have e : bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η - P.r)) =
        bracket X ^ (2 * N) * bracket X ^ (η - P.r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hj]; simp only [N]; push_cast; ring_nf
    rw [e]
    have hp : 0 ≤ bracket X ^ (η - P.r) * ‖V X‖ ^ 2 :=
      mul_nonneg (Real.rpow_pos_of_pos hj _).le (sq_nonneg _)
    have hcD : D * c ^ (2 * N) = 1 := inv_mul_cancel₀ (by positivity)
    calc bracket X ^ (2 * N) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2
        = D * (c ^ (2 * N) * bracket X ^ (2 * N)) * (bracket X ^ (η - P.r) * ‖V X‖ ^ 2) := by
          rw [← mul_assoc D, hcD]; ring
      _ ≤ D * w.field X ^ (2 * N) * (bracket X ^ (η - P.r) * ‖V X‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcj hD.le) hp
      _ = _ := by ring
  have hIN : Iw 1 (η - P.r) N W ≤ 2 * (D * S) + |C3| * I0 := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C3) hI00
    have h2 : (1 + 1 : ℝ) * ∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η - P.r)) *
        ‖V X‖ ^ 2 ≤ 2 * (D * S) := by linarith
    exact hN3.trans (by linarith)
  have hIN0 := Iw_nonneg 1 (η - P.r) N W
  -- combine
  change ∫ X, w.field X ^ (2 * N) * bracket X ^ η * (C * remSum P k W X * ‖V X‖) ≤ 1 / 2 * S +
    A * (N * ν * |C3| + ∑ i ∈ Finset.range N, |Ci i|) * I0
  have hsumC : 0 ≤ ∑ i ∈ Finset.range N, |Ci i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e1 : A * (N * ν * Iw 1 (η - P.r) N W) ≤ A * (N * ν * (2 * (D * S) + |C3| * I0)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIN (by positivity)) hA
  have e2 : A * (N * ν * (2 * (D * S))) ≤ 1 / 4 * S := by
    have := mul_le_mul_of_nonneg_right hkey hS0
    linarith
  have e3 := mul_le_mul_of_nonneg_left hsum hA
  nlinarith

/-- The norm of `wInner a b` is bounded above by `3 / 2 * (‖a‖ * ‖b‖)`. -/
theorem norm_wInner_le (a b : St5) : ‖wInner a b‖ ≤ 3 / 2 * (‖a‖ * ‖b‖) := by
  unfold wInner
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ c ∈ Finset.univ, ‖(wt c : ℂ) * (conj (a c) * b c)‖ ≤ 3 / 2 * (‖a c‖ * ‖b c‖) :=
    fun c _ => by
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (wt_pos c)]
      exact mul_le_mul_of_nonneg_right (by unfold wt; split_ifs <;> norm_num)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]

end TopOrder

/-- **(4.15)**: the top-order weighted `H^{2k}` estimate, for `k ≥ k₀` (with `k₀` depending only on
the weight of Lemma 4.1 and the profile). -/
theorem coercivity_top {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Icc (-6) (etaBar P), ∀ k : ℕ, k0 ≤ k → ∃ C : ℝ,
      ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
        RCLike.re (topInner w.field η (2 * k) (LEs P χ R0 s W) W) ≤
          -(2 * lamEta P η) * RCLike.re (topInner w.field η (2 * k) W W) +
            C * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 := by
  obtain ⟨a1, ha1, hP1⟩ := top_principal_le P hχ w hr
  have hμ := w.μ1_pos
  refine ⟨max 6 ⌈(2 * a1 + 1) / (2 * w.μ1)⌉₊, le_max_left _ _, fun η hη k hk => ?_⟩
  have hk1 : 1 ≤ k := by have := le_max_left 6 ⌈(2 * a1 + 1) / (2 * w.μ1)⌉₊; omega
  have hkμ : 2 * a1 + 1 ≤ 2 * k * w.μ1 := by
    have h1 : (2 * a1 + 1) / (2 * w.μ1) ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨C2, hC2⟩ := topRem_le P hχ k
  obtain ⟨C', hC'⟩ := remainder_absorb P w η hk1 (3 / 2 * |C2|)
  refine ⟨C', fun R0 s hR01 hR0 hs W hW => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hcs := coeffSmooth_modBg P hχ hR0' s
  set V := lapIter k W
  have hV : IsTestField V := ⟨contDiff_lapIter k hW.1, hasCompactSupport_lapIter k hW.2.1⟩
  set om : R3 → ℝ := fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η
  have homc : Continuous om := (w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow _)
  have hom0 : ∀ X, 0 ≤ om X := fun X => mul_nonneg (pow_nonneg (w.field_pos X).le _)
    (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have htop : ∀ U : R3 → St5, topInner w.field η (2 * k) U W =
      ∫ X, ((om X : ℝ) : ℂ) * wInner (lapIter k U X) (V X) := by
    intro U
    unfold topInner
    rw [if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]
  rw [htop, htop]
  -- continuity
  have hcL : ContDiff ℝ ∞ (LEs P χ R0 s W) := contDiff_opE hcs hW.1
  have hcLV : Continuous (LEs P χ R0 s V) := (contDiff_opE hcs hV.1).continuous
  have hcP : Continuous (principalOp P χ R0 s k V) :=
    hcLV.sub (((continuous_commMat P hχ R0 s).clm_apply hV.1.continuous).const_smul
      ((2 * k : ℕ) : ℂ))
  have hcR : Continuous (topRem P χ R0 s k W) :=
    (contDiff_lapIter k hcL).continuous.sub hcP
  have hsplit : ∀ X, lapIter k (LEs P χ R0 s W) X =
      principalOp P χ R0 s k V X + topRem P χ R0 s k W X := fun X => by
    simp [topRem, V]
  simp only [hsplit, wInner_add_left, mul_add]
  rw [integral_add (integrable_wInner homc hcP hV.1.continuous hV.2)
    (integrable_wInner homc hcR hV.1.continuous hV.2), map_add]
  -- the remainder
  have hR : RCLike.re (∫ X, ((om X : ℝ) : ℂ) * wInner (topRem P χ R0 s k W X) (V X)) ≤
      ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η *
        (3 / 2 * |C2| * remSum P k W X * ‖lapIter k W X‖) := by
    refine (RCLike.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hKS : IsCompact (tsupport W ∪ tsupport V) := hW.2.1.isCompact.union hV.2
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => norm_nonneg _)
      (integrable_of_vanish (homc.mul ((continuous_const.mul
        (continuous_remSum P k hW.1)).mul hV.1.continuous.norm)) hKS fun X hX => ?_)
      (Filter.Eventually.of_forall fun X => ?_)
    · have : lapIter k W X = 0 := image_eq_zero_of_notMem_tsupport fun h => hX (Or.inr h)
      simp [this]
    · dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hom0 X)]
      refine mul_le_mul_of_nonneg_left ((norm_wInner_le _ _).trans ?_) (hom0 X)
      have h1 := (hC2 R0 s hR0 hs W hW X).trans (mul_le_mul_of_nonneg_right (le_abs_self C2)
        (remSum_nonneg P k W X))
      have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (V X))
      nlinarith [norm_nonneg (V X)]
  have hA := hC' W ⟨hW.1, hW.2.1⟩
  have hP := hP1 η hη k R0 s hR01 hR0 hs V hV
  -- the combination of the top-order terms
  set ρ := Rs R0 P.cx s ^ (-P.r + 1)
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_Rs P hR0 hs)
    (by linarith [P.one_lt_r])
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos (Rs_pos hR0' _ _) _).le
  have hKS : IsCompact (tsupport V) := hV.2
  have hV0 : ∀ X, X ∉ tsupport V → V X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have iP : Integrable fun X => (-2 * lamEta P η - 2 * k * w.μ1 / bracket X +
      a1 * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * om X * wNormSq (V X) :=
    integrable_of_vanish ((((continuous_const.sub (continuous_const.div (continuous_bracket_rpow 1
      |>.congr fun X => Real.rpow_one _) fun X => (bracket_pos X).ne')).add (continuous_const.mul
      ((continuous_bracket_rpow _).add (continuous_const.mul (continuous_bracket_rpow _))))).mul
      homc).mul (LinearStability.continuous_wNormSq' hV.1.continuous)) hKS fun X hX => by
        simp [hV0 X hX, wNormSq]
  have iS : Integrable fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2 :=
    integrable_of_vanish (((w.contDiff_field'.continuous.pow _).mul
      (continuous_bracket_rpow _)).mul (hV.1.continuous.norm.pow 2)) hKS fun X hX => by
        simp [hV0 X hX]
  have iT : Integrable fun X => om X * wNormSq (V X) :=
    integrable_of_vanish (homc.mul (LinearStability.continuous_wNormSq' hV.1.continuous)) hKS fun X
        hX => by
      simp [hV0 X hX, wNormSq]
  have hcomb : (∫ X, (-2 * lamEta P η - 2 * k * w.μ1 / bracket X +
      a1 * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * om X * wNormSq (V X)) +
      1 / 2 * ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2 ≤
      -(2 * lamEta P η) * ∫ X, om X * wNormSq (V X) := by
    rw [← integral_const_mul, ← integral_add iP (iS.const_mul _), ← integral_const_mul]
    refine integral_mono (iP.add (iS.const_mul _)) (iT.const_mul _) fun X => ?_
    have hj := bracket_pos X
    have hj1 := one_le_bracket X
    have hwN := wNormSq_nonneg (V X)
    have hG : bracket X ^ (-P.r) ≤ bracket X ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hj1 (by linarith [P.one_lt_r])
    have hG0 : 0 ≤ bracket X ^ (-P.r) := (Real.rpow_pos_of_pos hj _).le
    have hI : bracket X ^ (-1 : ℝ) = 1 / bracket X := by rw [Real.rpow_neg_one]; ring
    have e1 : w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) = om X * bracket X ^ (-P.r) := by
      simp only [om]; rw [mul_assoc, ← Real.rpow_add hj]; ring_nf
    have hS : w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2 ≤
        om X * bracket X ^ (-P.r) * wNormSq (V X) := by
      rw [e1]; exact mul_le_mul_of_nonneg_left (norm_sq_le_wNormSq _)
        (mul_nonneg (hom0 X) hG0)
    have hc : -2 * k * w.μ1 / bracket X + a1 * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ)) +
        1 / 2 * bracket X ^ (-P.r) ≤ 0 := by
      rw [hI] at hG ⊢
      have h1 : a1 * (bracket X ^ (-P.r) + ρ * (1 / bracket X)) ≤ a1 * (2 * (1 / bracket X)) := by
        refine mul_le_mul_of_nonneg_left ?_ ha1
        have : ρ * (1 / bracket X) ≤ 1 / bracket X := mul_le_of_le_one_left (by positivity) hρ1
        linarith
      have h2 : -2 * k * w.μ1 / bracket X = -(2 * k * w.μ1) * (1 / bracket X) := by ring
      have h3 : 0 < 1 / bracket X := by positivity
      nlinarith
    have homN := mul_nonneg (hom0 X) hwN
    have := mul_le_mul_of_nonneg_right hc homN
    have key : (-2 * lamEta P η - 2 * k * w.μ1 / bracket X + a1 * (bracket X ^ (-P.r) +
        ρ * bracket X ^ (-1 : ℝ))) * om X * wNormSq (V X) +
        1 / 2 * (w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2) =
        -(2 * lamEta P η) * (om X * wNormSq (V X)) + (-2 * k * w.μ1 / bracket X +
          a1 * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ)) + 1 / 2 * bracket X ^ (-P.r)) *
            (om X * wNormSq (V X)) + 1 / 2 * (w.field X ^ (2 * (2 * k)) *
              bracket X ^ (η - P.r) * ‖V X‖ ^ 2 - om X * bracket X ^ (-P.r) * wNormSq (V X)) := by
      ring
    show _ ≤ -(2 * lamEta P η) * (om X * wNormSq (V X))
    linarith [mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hTT : RCLike.re (∫ X, ((om X : ℝ) : ℂ) * wInner (lapIter k W X) (V X)) =
      ∫ X, om X * wNormSq (V X) := by
    simp only [V, wInner_self, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]; rfl
  rw [hTT]
  calc _ ≤ (∫ X, (-2 * lamEta P η - 2 * k * w.μ1 / bracket X +
          a1 * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * om X * wNormSq (V X)) +
        ((1 / 2 * ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ (η - P.r) * ‖V X‖ ^ 2) +
          C' * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2) := add_le_add hP (hR.trans hA)
    _ ≤ _ := by linarith [hcomb]

/-! ### Theorem 4.2 -/

/-- (4.5a) with the stronger rate `5λ_η/4`, for every `ϖ ≥ ϖ₁`, with the localized constant
`ϖ C_η` (`C_η` from (4.17), independent of `k` and `ϖ`): the slack used in Proposition 4.6. -/
theorem coercivity_strong {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη Cη : ℝ, 0 < Rη ∧ 0 < Cη ∧
      ∀ k : ℕ, k0 ≤ k → ∃ ϖ1 : ℝ, 0 < ϖ1 ∧ ∀ ϖ : ℝ, ϖ1 ≤ ϖ →
        ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
          RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) ≤
            -(5 / 4) * lamEta P η * xNormSq w.field η ϖ (2 * k) W +
              ϖ * Cη * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 := by
  obtain ⟨k0, hk0, htop⟩ := coercivity_top P hχ w hr
  refine ⟨k0, hk0, fun η hη => ?_⟩
  obtain ⟨Rη, Cη', hRη, hloc⟩ := coercivity_l2_local P hχ hr η hη
  have hlam := lamEta_pos P hη.2
  refine ⟨Rη, |Cη'| + 1, hRη, by positivity, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := htop η ⟨hη.1, hη.2.le⟩ k hk
  refine ⟨4 * (|C| + 1) / lamEta P η, by positivity, fun ϖ hϖ R0 s hR01 hR0 hs W hW => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hϖ0 : 0 < ϖ := lt_of_lt_of_le (by positivity) hϖ
  have hT := hC R0 s hR01 hR0 hs W hW
  have hL := hloc R0 s hR0 hs W ⟨hW.1, hW.2.1⟩
  rw [re_xInner_two_mul _ _ _ hk1, xNormSq, re_xInner_two_mul _ _ _ hk1]
  have hT0 := re_topInner_self_nonneg w.field η (2 * k) W
  have hB0 : 0 ≤ ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 :=
    integral_nonneg fun X => sq_nonneg _
  have hI := integral_bracket_sub_le P η (W := W) ⟨hW.1, hW.2.1⟩
  have hI0 := integral_bracket_sub_nonneg (η - P.r) W
  have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := hI0.trans hI
  have hϖC : 4 * (|C| + 1) ≤ ϖ * lamEta P η := by rwa [div_le_iff₀ hlam] at hϖ
  have h1 : C * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ |C| * RCLike.re (l2Inner η W W) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hI0).trans
      (mul_le_mul_of_nonneg_left hI (abs_nonneg C))
  have h2 : |C| * RCLike.re (l2Inner η W W) ≤ ϖ * lamEta P η / 4 * RCLike.re (l2Inner η W W) :=
    mul_le_mul_of_nonneg_right (by linarith) hL0
  have h3 := mul_le_mul_of_nonneg_left hL hϖ0.le
  have h4 : ϖ * (Cη' * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2) ≤
      ϖ * ((|Cη'| + 1) * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cη']) hB0)
      hϖ0.le
  have h5 : 0 ≤ lamEta P η * RCLike.re (topInner w.field η (2 * k) W W) := by positivity
  nlinarith

/-- **Theorem 4.2, (4.5a)**: weighted `H^{2k}` coercivity of `L_{E,s}` up to a localized `L²`
term, at the rate `λ_η` independent of `k`, uniformly in `s ≥ 0` and `R₀ ≥ R₀₁`. -/
theorem coercivity {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ) (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη : ℝ, 0 < Rη ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ ϖ Cb : ℝ, 0 < ϖ ∧ 0 < Cb ∧ ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s →
        ∀ W ∈ radialTest,
          RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) ≤
            -lamEta P η * xNormSq w.field η ϖ (2 * k) W +
              Cb * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 := by
  obtain ⟨k0, hk0, h⟩ := coercivity_strong P hχ w hr
  refine ⟨k0, hk0, fun η hη => ?_⟩
  obtain ⟨Rη, Cη, hRη, hCη, h2⟩ := h η hη
  refine ⟨Rη, hRη, fun k hk => ?_⟩
  obtain ⟨ϖ1, hϖ1, h3⟩ := h2 k hk
  refine ⟨ϖ1, ϖ1 * Cη, hϖ1, by positivity, fun R0 s hR01 hR0 hs W hW => ?_⟩
  have := h3 ϖ1 le_rfl R0 s hR01 hR0 hs W hW
  have hN : 0 ≤ xNormSq w.field η ϖ1 (2 * k) W := (xInner_self_eq (w.par η ϖ1 hϖ1) (2 * k) W).2
  have hlam := lamEta_pos P hη.2
  nlinarith

/-- `lamEta P (etaBar P)` vanishes. -/
theorem lamEta_etaBar : lamEta P (etaBar P) = 0 := by rw [lamEta_eq]; ring

/-- `-6` is bounded above by `etaBar P`. -/
theorem neg_six_le_etaBar : -6 ≤ etaBar P := by unfold etaBar; linarith [P.one_lt_r]

/-- **Theorem 4.2, (4.5c)** (critical exponent `η = η̄`, corrected right side). -/
theorem coercivity_critical {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k → ∃ ϖ Cb : ℝ, 0 < ϖ ∧ 0 < Cb ∧
      ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
        RCLike.re (xInner w.field (etaBar P) ϖ (2 * k) (LEs P χ R0 s W) W) ≤
          Cb * ∫ X, (bracket X ^ (etaBar P - P.r) +
            Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (etaBar P - 1)) * ‖W X‖ ^ 2 := by
  obtain ⟨k0, hk0, htop⟩ := coercivity_top P hχ w hr
  obtain ⟨C', hC'⟩ := coercivity_l2 P hχ hr
  refine ⟨k0, hk0, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := htop (etaBar P) ⟨neg_six_le_etaBar P, le_rfl⟩ k hk
  refine ⟨1, |C| + 3 / 2 * |C'| + 1, one_pos, by positivity,
    fun R0 s hR01 hR0 hs W hW => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hR0' : (0 : ℝ) < R0 := by linarith
  set η := etaBar P
  set ρ := Rs R0 P.cx s ^ (-P.r + 1)
  have hρ : 0 ≤ ρ := (Real.rpow_pos_of_pos (Rs_pos hR0' _ _) _).le
  have hc := hW.1.continuous
  have hT := hC R0 s hR01 hR0 hs W hW
  rw [lamEta_etaBar, mul_zero, neg_zero, zero_mul, zero_add] at hT
  have hL := hC' η ⟨neg_six_le_etaBar P, le_rfl⟩ R0 s hR0 hs W ⟨hW.1, hW.2.1⟩
  have hm : 3 * P.cv + P.cx / 2 * (η + 3) = 0 := by
    have := lamEta_etaBar P; simp only [lamEta] at this; linarith
  rw [hm] at hL
  set F : R3 → ℝ := fun X => (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * ‖W X‖ ^ 2
  have hF0 : ∀ X, 0 ≤ F X := fun X => mul_nonneg (add_nonneg
    (Real.rpow_pos_of_pos (bracket_pos X) _).le
    (mul_nonneg hρ (Real.rpow_pos_of_pos (bracket_pos X) _).le)) (sq_nonneg _)
  have hFi : Integrable F := integrable_of_test (((continuous_bracket_rpow _).add
    (continuous_const.mul (continuous_bracket_rpow _))).mul (hc.norm.pow 2)) hW.2.1
      fun X h0 => by simp [F, h0]
  have hI0 : 0 ≤ ∫ X, F X := integral_nonneg hF0
  -- the top-order term
  have h1 : ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ ∫ X, F X := by
    refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul (hc.norm.pow 2))
      hW.2.1 fun X h0 => by simp [h0]) hFi fun X => ?_
    have := mul_nonneg (mul_nonneg hρ (Real.rpow_pos_of_pos (bracket_pos X) (η - 1)).le)
      (sq_nonneg ‖W X‖)
    simp only [F]; nlinarith
  -- the weighted `L²` term
  have h2 : ∫ X, (0 + C' * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * bracket X ^ η *
      wNormSq (W X) ≤ ∫ X, 3 / 2 * |C'| * F X := by
    refine integral_mono (integrable_of_test (((continuous_const.add (continuous_const.mul
      ((continuous_bracket_rpow _).add (continuous_const.mul (continuous_bracket_rpow _))))).mul
      (continuous_bracket_rpow _)).mul (LinearStability.continuous_wNormSq' hc)) hW.2.1
      fun X h0 => by simp [h0, wNormSq]) (hFi.const_mul _) fun X => ?_
    have hj := bracket_pos X
    have e1 : bracket X ^ (-P.r) * bracket X ^ η = bracket X ^ (η - P.r) := by
      rw [← Real.rpow_add hj]; ring_nf
    have e2 : bracket X ^ (-1 : ℝ) * bracket X ^ η = bracket X ^ (η - 1) := by
      rw [← Real.rpow_add hj]; ring_nf
    have hG : 0 ≤ bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1) := add_nonneg
      (Real.rpow_pos_of_pos hj _).le (mul_nonneg hρ (Real.rpow_pos_of_pos hj _).le)
    have hl : (0 + C' * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * bracket X ^ η =
        C' * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) := by
      rw [← e1, ← e2]; ring
    rw [hl]
    have hw := wNormSq_le (W X)
    have hw0 := wNormSq_nonneg (W X)
    calc C' * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * wNormSq (W X)
        ≤ |C'| * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * wNormSq (W X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hG) hw0
      _ ≤ |C'| * (bracket X ^ (η - P.r) + ρ * bracket X ^ (η - 1)) * (3 / 2 * ‖W X‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) hG)
      _ = 3 / 2 * |C'| * F X := by simp only [F]; ring
  rw [integral_const_mul] at h2
  rw [re_xInner_two_mul _ _ _ hk1, one_mul]
  have h3 : C * ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ |C| * ∫ X, F X :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_bracket_sub_nonneg _ W)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  nlinarith [abs_nonneg C']

/-- For `W` supported in `{|X| < R_s}`, `L_{E,s}W = L_E W`: the modified profile and the errors
agree with the limiting ones there (Lemma A.1). -/
theorem LEs_eq_LE {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 s : ℝ} (hR0 : 0 < R0) {W : R3 → St5}
    (hW : tsupport W ⊆ Metric.ball 0 (Rs R0 P.cx s)) : LEs P χ R0 s W = LE P W := by
  funext X
  by_cases hX : X ∈ tsupport W
  · have hXb : ‖X‖ < Rs R0 P.cx s := by simpa using hW hX
    have hx := P.modSound_eventuallyEq (fun Y hY => hχ.eq_one Y hY.le) hR0 hXb
    have hEC := EC_eq_zero_of_lt P hχ hR0 s hXb
    have hEU := EU_eq_zero_of_lt P hχ hR0 s hXb
    have hA : ∀ k, Acoef (P.modBg χ R0) s k X = Acoef (limBg P) 0 k X := fun k => by
      simp only [Acoef]
      congr 2
      exact hx.self_of_nhds
    have hZ : Zcoef (P.modBg χ R0) s X = Zcoef (limBg P) 0 X := by
      simp only [Zcoef]
      rw [hEC, hEU, limBg_EC, limBg_EU]
      have h1 : (P.modBg χ R0).Cs s X = soundField P.C X := hx.self_of_nhds
      have h2 : fderiv ℝ ((P.modBg χ R0).Cs s) X = fderiv ℝ (soundField P.C) X := hx.fderiv_eq
      rw [h1, h2]
      rfl
    simp only [LEs, LE, opE, hA, hZ]
  · simp [LEs, LE, opE, HyperbolicEquations.pd_eq_zero_of_notMem_tsupport hX,
      image_eq_zero_of_notMem_tsupport hX]

/-- **(4.5a) for the limiting operator `L_E`** (the same estimate): for a test field `W`,
`L_{E,s}W = L_E W` once `R_s` exceeds the support of `W` (`LEs_eq_LE`). -/
theorem coercivity_LE {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ) (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη : ℝ, 0 < Rη ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ ϖ Cb : ℝ, 0 < ϖ ∧ 0 < Cb ∧ ∀ W ∈ radialTest,
        RCLike.re (xInner w.field η ϖ (2 * k) (LE P W) W) ≤
          -lamEta P η * xNormSq w.field η ϖ (2 * k) W +
            Cb * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 := by
  obtain ⟨k0, hk0, h⟩ := coercivity P hχ w hr
  refine ⟨k0, hk0, fun η hη => ?_⟩
  obtain ⟨Rη, hRη, h2⟩ := h η hη
  refine ⟨Rη, hRη, fun k hk => ?_⟩
  obtain ⟨ϖ, Cb, hϖ, hCb, h3⟩ := h2 k hk
  refine ⟨ϖ, Cb, hϖ, hCb, fun W hW => ?_⟩
  obtain ⟨ρ, hρ⟩ := hW.2.1.isCompact.isBounded.subset_ball (0 : R3)
  set R0 := max w.R01 1
  have hR0 : 1 ≤ R0 := le_max_right _ _
  have hcx := cx_pos P
  set s := |ρ| / P.cx
  have hs : 0 ≤ s := by positivity
  have hRs : ρ < Rs R0 P.cx s := by
    unfold Rs
    have he : P.cx * s = |ρ| := by simp only [s]; field_simp
    rw [he]
    have h1 := Real.add_one_le_exp |ρ|
    have h2 : Real.exp |ρ| ≤ R0 * Real.exp |ρ| := le_mul_of_one_le_left (Real.exp_pos _).le hR0
    linarith [le_abs_self ρ]
  have hsupp : tsupport W ⊆ Metric.ball 0 (Rs R0 P.cx s) :=
    hρ.trans (Metric.ball_subset_ball hRs.le)
  have := h3 R0 s (le_max_left _ _) hR0 hs W hW
  rwa [LEs_eq_LE P hχ (by linarith) hsupp] at this

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
