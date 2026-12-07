import PDEResearchLib.KineticTheory.Implosion.MicroLinear.TopTerms
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.PairingSplit
import PDEResearchLib.KineticTheory.Implosion.Calculus.CollisionWeighted

/-!
# §6.4: the projection terms; Theorem 6.3

`projMacro_transport_estimate`, `projMacro_dM_estimate` (Lemma 6.8, Corollary 6.9);
`Lmic_estimate`, `Lmic_estimate'` (Theorem 6.3, (6.8a)–(6.8b)); helpers for (6.8c).
-/

open PDEResLib (bracket bracket_pos measurable_ofReal_bracket one_le_bracket)
open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-! ### §6.4: the projection terms -/

/-- **The `(α, β)` term of (6.18)** (BCGJVY Lemma 6.8, (6.14), and the commutator bounds
(6.21)–(6.22) in the proof of Corollary 6.9): for `g = P_m g`,
`|⟨D_{α,β}P_M[V·∇_X g], D_{α,β}g⟩_{Y_η}| ≲ ‖D^{≤|α|+|β|}g‖_{Y_η} ‖D^{≤|α|+|β|}g‖_{Y_{Λ,η}}`.
Proved in `ProjTransport.lean` and `TopTerms.lean` from the moment expansion (the top-order part
for `β = 0` is `top_terms_le`, proved 2026-11-17). -/
theorem projMacro_transport_term_le (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (B'.projMacro s (freeTransport g)) X V *
          B'.Dab Wt s α β g X V| ≤
        C * (∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 / 2 : ℝ) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) :=
  B.projMacro_transport_term_le_ml Q Wt hQ α β η

/-- **The `(α, β)` term of (6.19)** (BCGJVY Lemma 6.8, (6.16), and (6.23)–(6.24), for the
multiplier `d̃_M` that enters the corrected `L_mic`): for `g = P_m g`,
`|⟨D_{α,β}P_M[d̃_M g], D_{α,β}g⟩_{Y_η}| ≲
‖D^{≤|α|+|β|}g‖^{2(1−θ)}_{Y_η} ‖D^{≤|α|+|β|}g‖^{2θ}_{Y_{Λ,η}}`. -/
theorem projMacro_dM_term_le (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β
          (B'.projMacro s fun X V => B'.dMtilde s X V * g X V) X V *
          B'.Dab Wt s α β g X V| ≤
        C * (∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 - Q.theta) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ Q.theta := by
  have hg3 := hQ.three_lt_gain
  have hθ0 : 0 < Q.theta := div_pos (by norm_num) (by linarith)
  have hθ1 : Q.theta < 1 := by rw [CollisionOperator.theta, div_lt_one (by linarith)]; exact hg3
  have hθg : Q.gain * Q.theta = 3 := by
    rw [CollisionOperator.theta]; field_simp
  obtain ⟨K₀, hK₀, hpair⟩ := B.sq_pairing_macro_le Q Wt (θ := Q.theta) (by rw [hθg]; norm_num) α β
  choose Kd hKd0 hKd using fun p : Fin 5 × MI => B.dMt_basis_gauss Wt p.1 p.2
  set KD := ∑ i : Fin 5, ∑ q ∈ miPairs α.abs, Kd (i, q.1)
  have hKD : ∀ i (a : MI), a.abs ≤ α.abs → Kd (i, a) ≤ KD := by
    intro i a ha
    have h1 : Kd (i, a) ≤ ∑ q ∈ miPairs α.abs, Kd (i, q.1) :=
      Finset.single_le_sum (f := fun q : MI × MI => Kd (i, q.1)) (fun q _ => hKd0 (i, q.1))
        (show (a, (0 : MI)) ∈ miPairs α.abs from
          mem_miPairs_iff_ml.2 (show a.abs + MI.abs 0 ≤ α.abs by rw [FMAux.miabs_zero]; omega))
    exact h1.trans (Finset.single_le_sum (f := fun i => ∑ q ∈ miPairs α.abs, Kd (i, q.1))
      (fun i _ => Finset.sum_nonneg fun q _ => hKd0 (i, q.1)) (Finset.mem_univ i))
  have hKD0 : 0 ≤ KD := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => hKd0 (i, q.1)
  obtain ⟨C2, hC2⟩ := B.lam_interp_cubic Q hQ
  obtain ⟨Ci, hCi, hint⟩ := sum_lintegral_lam_le Q Wt hθ0 hθ1
  set N := 2 * α.abs + 5
  set M := 2 * (α.abs + β.abs + 2)
  set Kc : ℝ := K₀ * (KD * C2) ^ 2 * (gaussMom N).toReal * (gaussMom M).toReal
  have hKc : 0 ≤ Kc := by positivity
  set cardA : ℝ := ((miPairs α.abs).card : ℝ)
  refine ⟨√Kc * √(cardA * Ci ^ Q.theta) * √(1 * Ci ^ Q.theta),
    fun B' hB' s hs g hg hm => ?_⟩
  set G : Fin 5 → PhaseFn := fun i Y W => B'.dMtilde s Y W * B'.basis i s Y W
  have hP : B'.projMacro s (fun X V => B'.dMtilde s X V * g X V) =
      fun Y V => ∑ i, FMAux.Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V := by
    funext Y V
    simp only [projMacro, pairV, FMAux.Iv, G]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun W => by ring)
  rw [hP]
  -- the pointwise bound
  set A : MI × MI → Vel 3 → ℝ≥0∞ := fun q X => ∫⁻ V, ENNReal.ofReal
    (B'.Lam Q s X V ^ Q.theta * B'.Dab Wt s q.1 q.2 g X V ^ 2)
  have hAm : ∀ q, Measurable (A q) := fun q =>
    (ENNReal.measurable_ofReal.comp (((B'.continuous_Lam_ml Q s).rpow_const fun p =>
      Or.inl (B'.Lam_pos_pt Q s p.1 p.2).ne').mul ((SpAux.continuous_Dab B' Wt s q.1 q.2
        hg.1).pow 2)).measurable).lintegral_prod_right'
  have hpt : ∀ X, ENNReal.ofReal ((∫ V, B'.Dab Wt s α β (fun Y V => ∑ i,
      FMAux.Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V) X V *
        B'.Dab Wt s α β g X V) ^ 2) ≤
      ENNReal.ofReal Kc * (∑ q ∈ miPairs α.abs, A q X) * A (α, β) X := by
    intro X
    set c : ℝ := KD * (B'.Cs s X * (bracket X)⁻¹)
    have hc : ∀ i (a : MI), a.abs ≤ α.abs → ∀ W, |B'.Dab Wt s a 0 (G i) X W| ≤
        c * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W)) := by
      intro i a ha W
      have hC := B'.Cs_pos s X
      have hJ := bracket_pos X
      have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
      refine (hKd (i, a) B' hB' s hs X W).trans ?_
      have h1 : bracket (B'.Vring s X W) ^ (2 * a.abs + 5) ≤ bracket (B'.Vring s X W) ^ N :=
        pow_le_pow_right₀ hJ1 (by omega)
      have hM := Real.sqrt_nonneg (B'.M1 s X W)
      calc Kd (i, a) * (B'.Cs s X * (bracket X)⁻¹) *
            (bracket (B'.Vring s X W) ^ (2 * a.abs + 5) * √(B'.M1 s X W))
          ≤ KD * (B'.Cs s X * (bracket X)⁻¹) * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W)) := by
            gcongr
            · exact hKD i a ha
      _ = _ := rfl
    have h1 := hpair B' hB' s hs η g hg G (fun i => B'.sm_dMt_basis i s)
      (fun i => B.locPoly_dMt_basis Wt hB' hs i) X N c hc _
      (FMAux.cont_Dab_slice B' Wt s α β hg.1 X)
    refine h1.trans ?_
    -- `c² C̄_s^{−2(γ+3)θ} ≤ (KD C2)²`
    have hCθ : 0 < B'.Cs s X ^ ((Q.γ + 3) * Q.theta) := Real.rpow_pos_of_pos (B'.Cs_pos s X) _
    have hcub : B'.Cs s X * (bracket X)⁻¹ ≤ C2 * B'.Cs s X ^ ((Q.γ + 3) * Q.theta) := by
      have h := (hC2 B' hB' s hs X (B'.Ubar X)).2
      have hv : B'.Vring s X (B'.Ubar X) = 0 := by simp [Vring]
      rw [hv, show bracket (0 : Vel 3) = 1 by simp [bracket], one_pow, mul_one, Real.rpow_neg_one,
        SpAux.Lam_rpow, hv, show bracket (0 : Vel 3) = 1 by simp [bracket], Real.one_rpow, mul_one,
        mul_comm (bracket X)⁻¹] at h
      exact h
    have hx : K₀ * (c ^ 2 / (B'.Cs s X ^ ((Q.γ + 3) * Q.theta)) ^ 2) ≤ K₀ * (KD * C2) ^ 2 := by
      gcongr
      rw [div_le_iff₀ (by positivity), show (KD * C2) ^ 2 * (B'.Cs s X ^ ((Q.γ + 3) * Q.theta)) ^ 2
        = (KD * (C2 * B'.Cs s X ^ ((Q.γ + 3) * Q.theta))) ^ 2 by ring]
      have h0 : 0 ≤ B'.Cs s X * (bracket X)⁻¹ :=
        mul_nonneg (B'.Cs_pos s X).le (inv_nonneg.2 (bracket_pos X).le)
      exact pow_le_pow_left₀ (mul_nonneg hKD0 h0) (mul_le_mul_of_nonneg_left hcub hKD0) 2
    have eKc : ENNReal.ofReal Kc = ENNReal.ofReal (K₀ * (KD * C2) ^ 2) * gaussMom N *
        gaussMom M := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (gaussMom_lt_top N).ne, ENNReal.ofReal_toReal (gaussMom_lt_top M).ne]
    rw [eKc]
    gcongr
  have key := ofReal_abs_integral_le_of_sq η (Finset.measurable_sum _ fun q _ => hAm q)
    (hAm (α, β)) hpt
  set Nr := ∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal
  set Lr := ∑ q ∈ miPairs (α.abs + β.abs), (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal
  have hN0 : 0 ≤ Nr := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hL0 : 0 ≤ Lr := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  set P : ℝ := Ci ^ Q.theta * Nr ^ (1 - Q.theta) * Lr ^ Q.theta
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (Real.rpow_nonneg hCi.le _)
    (Real.rpow_nonneg hN0 _)) (Real.rpow_nonneg hL0 _)
  have hcA : 0 ≤ cardA := Nat.cast_nonneg _
  have hS : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs α.abs, A q X ≤
      ENNReal.ofReal (cardA * P) := by
    simp_rw [Finset.mul_sum]
    have e := lintegral_finsetSum' (μ := volume) (miPairs α.abs)
      (f := fun q X => ENNReal.ofReal (bracket X ^ η) * A q X)
      (fun q _ => ((measurable_ofReal_bracket η).mul (hAm q)).aemeasurable)
    refine (le_of_eq e).trans ?_
    refine (hint B' s η hs g hg (miPairs α.abs) (miPairs (α.abs + β.abs))
      (FMAux.miPairs_mono (by omega))).trans (le_of_eq ?_)
    congr 1; simp only [P, cardA]; ring
  have hA : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * A (α, β) X ≤ ENNReal.ofReal (1 * P) := by
    have h := hint B' s η hs g hg {(α, β)} (miPairs (α.abs + β.abs))
      (Finset.singleton_subset_iff.2 (mem_miPairs_iff_ml.2 le_rfl))
    rw [Finset.sum_singleton, Finset.card_singleton] at h
    refine h.trans (le_of_eq ?_)
    congr 1; simp only [P]; push_cast; ring
  have key2 : ENNReal.ofReal |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (fun Y V => ∑ i,
      FMAux.Iv (fun Y W => g Y W * G i Y W) Y * B'.basis i s Y V) X V *
        B'.Dab Wt s α β g X V| ≤ ENNReal.ofReal (√Kc * (√(cardA * P) * √(1 * P))) := by
    refine key.trans ?_
    rw [ofReal_rpow_half hKc, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
    · rw [← ofReal_rpow_half (mul_nonneg hcA hP0)]
      exact ENNReal.rpow_le_rpow hS (by norm_num)
    · rw [← ofReal_rpow_half (mul_nonneg zero_le_one hP0)]
      exact ENNReal.rpow_le_rpow hA (by norm_num)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))] at key2
  refine key2.trans (le_of_eq ?_)
  have hPP : √P * √P = P := Real.mul_self_sqrt hP0
  have hc2 : √(Ci ^ Q.theta) * √(Ci ^ Q.theta) = Ci ^ Q.theta :=
    Real.mul_self_sqrt (Real.rpow_nonneg hCi.le _)
  rw [Real.sqrt_mul hcA, Real.sqrt_mul zero_le_one, Real.sqrt_mul hcA,
    Real.sqrt_mul zero_le_one]
  calc √Kc * (√cardA * √P * (√1 * √P)) = √Kc * √cardA * √1 * (√P * √P) := by ring
    _ = √Kc * √cardA * √1 * (√(Ci ^ Q.theta) * √(Ci ^ Q.theta) *
          (Nr ^ (1 - Q.theta) * Lr ^ Q.theta)) := by rw [hPP, hc2]; ring
    _ = _ := by ring

/-- **BCGJVY Corollary 6.9, (6.18)** (from Lemma 6.8, (6.14)): for `g = P_m g`,
`⟨P_M[V·∇_X g], g⟩_{Y^k_η} ≲ ‖g‖_{Y^k_η} ‖g‖_{Y^k_{Λ,η}}`. -/
theorem projMacro_transport_estimate (hQ : TransportAdmissible Q B.r) (k : ℕ) (η ν : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      B'.YkInner Wt s ν k η (B'.projMacro s (freeTransport g)) g ≤
        C * B'.YkNorm Wt s ν k η g * B'.YkLamNorm Q Wt s ν k η g := by
  have hterm := fun p : MI × MI => B.projMacro_transport_term_le Q Wt hQ p.1 p.2 η
  choose C hC using hterm
  set A := ∑ p ∈ miPairs k, |C p|
  have hA : 0 ≤ A := Finset.sum_nonneg fun p _ => abs_nonneg (C p)
  refine ⟨(miPairs k).card * A * k.factorial, fun B' hB s hs g hg hm => ?_⟩
  have key := B'.abs_YkInner_le_of_terms Q Wt hg hs hν hν1 k (B'.projMacro s (freeTransport g))
    (θ := 1 / 2) (by norm_num) (by norm_num) hA (fun p hp => by
      refine (hC p B' hB s hs g hg hm).trans ?_
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      gcongr
      exact (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) hp))
  refine (le_abs_self _).trans (key.trans (le_of_eq ?_))
  norm_num

/-- **BCGJVY Corollary 6.9, (6.19)** (from Lemma 6.8, (6.16)), for the multiplier `d̃_M` of the
corrected `L_mic` and with an absolute value (the term enters `⟨(∂_s − L_mic)g, g⟩` in
Theorem 6.3 with a plus sign, so a two-sided bound is needed): for `g = P_m g`,
`|⟨P_M[d̃_M g], g⟩_{Y^k_η}| ≲ ‖g‖^{2(1−θ)}_{Y^k_η} ‖g‖^{2θ}_{Y^k_{Λ,η}}`. -/
theorem projMacro_dM_estimate (hQ : TransportAdmissible Q B.r) (k : ℕ) (η ν : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      |B'.YkInner Wt s ν k η (B'.projMacro s fun X V => B'.dMtilde s X V * g X V) g| ≤
        C * B'.YkNorm Wt s ν k η g ^ (2 * (1 - Q.theta)) *
          B'.YkLamNorm Q Wt s ν k η g ^ (2 * Q.theta) := by
  have hg3 := hQ.three_lt_gain
  have hθ0 : 0 ≤ Q.theta := (div_pos (by norm_num) (by linarith)).le
  have hθ1 : Q.theta ≤ 1 := by
    rw [CollisionOperator.theta, div_le_one (by linarith)]; linarith
  have hterm := fun p : MI × MI => B.projMacro_dM_term_le Q Wt hQ p.1 p.2 η
  choose C hC using hterm
  set A := ∑ p ∈ miPairs k, |C p|
  have hA : 0 ≤ A := Finset.sum_nonneg fun p _ => abs_nonneg (C p)
  refine ⟨(miPairs k).card * A * k.factorial, fun B' hB s hs g hg hm => ?_⟩
  have key := B'.abs_YkInner_le_of_terms Q Wt hg hs hν hν1 k
    (B'.projMacro s fun X V => B'.dMtilde s X V * g X V)
    hθ0 hθ1 hA (fun p hp => by
      refine (hC p B' hB s hs g hg hm).trans ?_
      gcongr
      exact (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) hp))
  exact key

/-! ### Theorem 6.3 -/

/-- **Splitting of the `L_mic` pairing** (linearity of `⟨·, g⟩_{Y^k_η}` on the four parts of
(6.7a)): `⟨(∂_s − L_mic) g, g⟩ = ⟨(∂_s + T + d_M − (3/2)c̄_v) g, g⟩ − ε_s⁻¹⟨L_M g, g⟩
− ⟨P_M[V·∇_X g], g⟩ + ⟨P_M[d̃_M g], g⟩`.

This needs the regularity of each part: `D_{α,β}` is additive only on differentiable functions
and the pairings must be absolutely convergent. For the transport and `d_M` parts this follows
from `IsRegularFamily`; for `P_M[·]` from differentiation under the integral sign; for `L_M g`
it needs that `L_M` maps `IsPhaseRegular` into smooth functions with finite weighted norms,
which follows from the continuity of `Q` on the Schwartz space: the interface field
`CollisionOperator.schwartz_continuous` (added 2026-11-16; seminorm bound for `Q` as a bilinear
map `𝓢 × 𝓢 → 𝓢`) makes `X ↦ L_µ(slice)` smooth for an `X`-smooth family of Schwartz slices
`M₁^{1/2}g(X, ·)` and bounds the weighted norms of its derivatives. Proved (2026-11-17) from
`PairSplit.Lmic_pairing_split_of_linColl` (`PairingSplit.lean`), with the smoothness of `L_M g`
from `contDiff_linColl_of_regular` (`Calculus/CollisionSmoothPhase.lean`) and the finite
`Y_η` norms of `D_{α,β} L_M g` from `CollisionOperator.gamma_continuous`
(`YNormSq_Dab_linColl_lt_top`, `Calculus/CollisionWeighted.lean`). -/
theorem Lmic_pairing_split {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ}
    (hs : 0 < s) (ε₀ ν : ℝ) (k : ℕ) :
    B.YkInner Wt s ν k η
        (fun X V => deriv (fun τ => g τ X V) s - B.Lmic Q ε₀ s (g s) X V) (g s) =
      B.YkInner Wt s ν k η (fun X V => deriv (fun τ => g τ X V) s + B.transport (g s) X V +
          (B.dM s X V - 3 / 2 * B.cv) * g s X V) (g s) -
        (B.eps Q ε₀ s)⁻¹ * B.YkInner Wt s ν k η (B.linColl Q s (g s)) (g s) -
        B.YkInner Wt s ν k η (B.projMacro s (freeTransport (g s))) (g s) +
        B.YkInner Wt s ν k η
          (B.projMacro s fun X V => B.dMtilde s X V * g s X V) (g s) :=
  PairSplit.Lmic_pairing_split_of_linColl B Q Wt hg hs ε₀ ν k
    (B.contDiff_linColl_of_regular Wt Q hs.le (hg.isPhaseRegular s))
    fun p _ => B.YNormSq_Dab_linColl_lt_top Wt Q hs.le (hg.isPhaseRegular s) p.1 p.2

/-- **Core of Theorem 6.3, (6.8a)**, at a given `ν`, with the coercivity of `L_M` at `ν`
(Lemma 6.5) as a hypothesis and micro-ness at `s` only (for `Lmic_estimate` and
`Lmic_estimate_loc_bs`). -/
theorem Lmic_estimate_core (hQ : TransportAdmissible Q B.r) {Cγ ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r)
    (hY : ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s ν k η (B'.linColl Q s g) g ≤
        -(Cγ / 4) * (B'.YkLamNormSq Q Wt s ν k η g).toReal +
          Cγ * (B'.YkLamNormSq Q Wt s ν k η (B'.projMacro s g)).toReal) :
    ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ∀ g : ℝ → PhaseFn, IsRegularFamily η g → ∀ s, 0 < s →
      B'.projMicro s (g s) = g s →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            B.cx / 2 * (etaBar B.r - η) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            Cγ / (4 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 -
            C * B'.YkNorm Wt s ν k η (g s) ^ (2 * (1 - Q.theta)) *
              B'.YkLamNorm Q Wt s ν k η (g s) ^ (2 * Q.theta) -
            C * B'.YkNorm Wt s ν k η (g s) * B'.YkLamNorm Q Wt s ν k η (g s) := by
  obtain ⟨C1, hC1⟩ := B.transport_estimate_k Q Wt hQ k hη ν hν hν1
  obtain ⟨C2, hC2⟩ := B.projMacro_transport_estimate Q Wt hQ k η ν hν hν1
  obtain ⟨C3, hC3⟩ := B.projMacro_dM_estimate Q Wt hQ k η ν hν hν1
  refine ⟨|C1| + |C2| + |C3|, fun B' hB ε₀ hε₀ g hg s hs hms => ?_⟩
  have hgs := hg.isPhaseRegular s
  have hrr : B'.r = B.r := by simp only [Background.r, hB.1]
  have hcv : B'.cv = B.cv := by simp only [Background.cv, hrr]
  rw [B'.Lmic_pairing_split Q Wt hg hs ε₀ ν k, hcv]
  set N := B'.YkNorm Wt s ν k η (g s)
  set L := B'.YkLamNorm Q Wt s ν k η (g s)
  have hN : 0 ≤ N := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  set P := N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta)
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hL _)
  have hNL : 0 ≤ N * L := mul_nonneg hN hL
  have h1 := hC1 B' hB g hg s hs
  have h2 := hC2 B' hB s hs.le (g s) hgs hms
  have h3 := abs_le.mp (hC3 B' hB s hs.le (g s) hgs hms)
  have h4 := hY B' hB s hs.le (g s) hgs
  rw [B'.projMacro_eq_zero_of_micro hms, YkLamNormSq_zero_fn, ENNReal.toReal_zero,
    mul_zero, add_zero] at h4
  have hε : 0 < B'.eps Q ε₀ s := mul_pos hε₀ (Real.exp_pos _)
  have hL2 : (B'.YkLamNormSq Q Wt s ν k η (g s)).toReal = L ^ 2 :=
    (Real.sq_sqrt ENNReal.toReal_nonneg).symm
  rw [hL2] at h4
  have h5 : -((B'.eps Q ε₀ s)⁻¹ * B'.YkInner Wt s ν k η (B'.linColl Q s (g s)) (g s)) ≥
      Cγ / (4 * B'.eps Q ε₀ s) * L ^ 2 := by
    have hi := inv_pos.mpr hε
    have := mul_le_mul_of_nonneg_left h4 hi.le
    rw [show Cγ / (4 * B'.eps Q ε₀ s) = (B'.eps Q ε₀ s)⁻¹ * (Cγ / 4) by field_simp]
    linarith
  have hc1 : C1 * P ≤ |C1| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hc1' : C1 * N * L ≤ |C1| * (N * L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hNL
  have hc2 : C2 * N * L ≤ |C2| * (N * L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hNL
  have hc3 : C3 * P ≤ |C3| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hP' : C1 * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) = C1 * P := by ring
  have hP3 : C3 * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) = C3 * P := by ring
  rw [hP'] at h1
  rw [hP3] at h3
  have e1 : (|C1| + |C2| + |C3|) * P ≥ |C1| * P + |C3| * P := by
    linarith [mul_nonneg (abs_nonneg C2) hP]
  have e2 : (|C1| + |C2| + |C3|) * N * L ≥ |C1| * (N * L) + |C2| * (N * L) := by
    linarith [mul_nonneg (abs_nonneg C3) hNL]
  have hP4 : (|C1| + |C2| + |C3|) * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) =
      (|C1| + |C2| + |C3|) * P := by ring
  rw [hP4]
  linarith [h3.1]

/-- **Core of Theorem 6.3, (6.8b)**: (6.8a) (`Lmic_estimate_core`) and Young's inequality, for
`ε_s ≤ 1` and `gain ≤ 6` (for `Lmic_estimate'` and `Lmic_estimate_loc'_bs`). -/
theorem Lmic_estimate_core' (hQ : TransportAdmissible Q B.r) (hgain : Q.gain ≤ 6) {Cγ ν : ℝ}
    (hCγ : 0 < Cγ) (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r)
    (hY : ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s ν k η (B'.linColl Q s g) g ≤
        -(Cγ / 4) * (B'.YkLamNormSq Q Wt s ν k η g).toReal +
          Cγ * (B'.YkLamNormSq Q Wt s ν k η (B'.projMacro s g)).toReal) :
    ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ∀ g : ℝ → PhaseFn, IsRegularFamily η g → ∀ s, 0 < s →
      B'.projMicro s (g s) = g s → B'.eps Q ε₀ s ≤ 1 →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            (2 * B.lamEta η - C * B'.eps Q ε₀ s) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            Cγ / (6 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 := by
  have hg3 := hQ.three_lt_gain
  have hθ1 : Q.theta < 1 := by rw [CollisionOperator.theta, div_lt_one (by linarith)]; exact hg3
  have hθh : 1 / 2 ≤ Q.theta := by
    rw [CollisionOperator.theta, le_div_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC⟩ := B.Lmic_estimate_core Q Wt hQ hν hν1 k hη hY
  have ha : 0 < Cγ / 24 := by positivity
  obtain ⟨K, hK, hYg⟩ := young_eps (abs_nonneg C) ha hθh hθ1
  refine ⟨K + C ^ 2 / (4 * (Cγ / 24)), fun B' hB ε₀ hε0 g hg s hs hm hε1' => ?_⟩
  have hmain := hC B' hB ε₀ hε0 g hg s hs hm
  set ε := B'.eps Q ε₀ s
  have hε : 0 < ε := mul_pos hε0 (Real.exp_pos _)
  set N := B'.YkNorm Wt s ν k η (g s)
  set L := B'.YkLamNorm Q Wt s ν k η (g s)
  have hN : 0 ≤ N := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  have hNr : N ^ (2 * (1 - Q.theta)) = (N ^ 2) ^ (1 - Q.theta) := by
    rw [Real.rpow_mul hN, Real.rpow_two]
  have hLr : L ^ (2 * Q.theta) = (L ^ 2) ^ Q.theta := by rw [Real.rpow_mul hL, Real.rpow_two]
  have hP := hYg (N ^ 2) (L ^ 2) ε (sq_nonneg _) (sq_nonneg _) hε hε1'
  have hQ2 := young_eps_half (C := |C|) (N := N) (L := L) ha hε
  have hP0 : 0 ≤ N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) :=
    mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hL _)
  have hc1 : C * N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta) ≤
      |C| * ((N ^ 2) ^ (1 - Q.theta) * (L ^ 2) ^ Q.theta) := by
    rw [← hNr, ← hLr, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hP0
  have hc2 : C * N * L ≤ |C| * N * L := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hN hL)
  have hlam : 2 * B.lamEta η = B.cx / 2 * (etaBar B.r - η) := by unfold lamEta; ring
  have hsplit : Cγ / (4 * ε) * L ^ 2 =
      Cγ / (6 * ε) * L ^ 2 + Cγ / 24 / ε * L ^ 2 + Cγ / 24 / ε * L ^ 2 := by
    field_simp; ring
  rw [sq_abs] at hQ2
  rw [hlam]
  have e : (K + C ^ 2 / (4 * (Cγ / 24))) * ε * N ^ 2 =
      K * ε * N ^ 2 + C ^ 2 / (4 * (Cγ / 24)) * ε * N ^ 2 := by ring
  linarith

/-- **BCGJVY Theorem 6.3, (6.8a)**: for `η ≤ η̄`, `ν ≤ ν_k` and micro `g`,
`⟨(∂_s − L_mic) g, g⟩_{Y^k_η} ≥ ½ d/ds‖g‖²_{Y^k_η} + (c̄_x/2)(η̄ − η)‖g‖²_{Y^k_η}
+ C̄_γ/(4ε_s) ‖g‖²_{Y^k_{Λ,η}} − C ‖g‖^{2(1−θ)}_{Y^k_η} ‖g‖^{2θ}_{Y^k_{Λ,η}}
− C ‖g‖_{Y^k_η} ‖g‖_{Y^k_{Λ,η}}`, uniformly in `R₀ ≥ 1`, `s > 0`, `ε₀ ∈ (0, 1]`. -/
theorem Lmic_estimate (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r) :
    ∃ νk : ℝ, 0 < νk ∧ νk ≤ 1 ∧ ∀ ν, 0 < ν → ν ≤ νk → ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ g : ℝ → PhaseFn, IsRegularFamily η g →
      (∀ s, 0 ≤ s → B'.projMicro s (g s) = g s) → ∀ s, 0 < s →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            B.cx / 2 * (etaBar B.r - η) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            E.Cγ / (4 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 -
            C * B'.YkNorm Wt s ν k η (g s) ^ (2 * (1 - Q.theta)) *
              B'.YkLamNorm Q Wt s ν k η (g s) ^ (2 * Q.theta) -
            C * B'.YkNorm Wt s ν k η (g s) * B'.YkLamNorm Q Wt s ν k η (g s) := by
  obtain ⟨νk, hνk0, hνk1, hcoer⟩ := E.hk_coercive k η
  refine ⟨νk, hνk0, hνk1, fun ν hν hνk => ?_⟩
  obtain ⟨C, hC⟩ := B.Lmic_estimate_core Q Wt hQ hν (hνk.trans hνk1) k hη (hcoer ν hν hνk)
  exact ⟨C, fun B' hB ε₀ hε₀ _ g hg hm s hs => hC B' hB ε₀ hε₀ g hg s hs (hm s hs.le)⟩

/-- **BCGJVY Theorem 6.3, (6.8b)**: `⟨(∂_s − L_mic) g, g⟩_{Y^k_η} ≥ ½ d/ds‖g‖²_{Y^k_η} +
(2λ_η − Cε_s)‖g‖²_{Y^k_η} + C̄_γ/(6ε_s) ‖g‖²_{Y^k_{Λ,η}}` (uses `ε_s ≤ 1`, i.e. `ω > 0`).
It follows from (6.8a) by Young's inequality
`C‖g‖^{2(1−θ)}‖g‖^{2θ}_Λ ≤ (C̄_γ/(24ε_s))‖g‖²_Λ + C ε_s^{θ/(1−θ)}‖g‖²` and `ε_s^{θ/(1−θ)} ≤ ε_s`,
which needs `θ = 3/gain ≥ 1/2`, i.e. `gain ≤ 6` (Landau: `gain = γ + 2 ≤ 5`). -/
theorem Lmic_estimate' (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (hω : 0 < omega Q.γ B.r) (hgain : Q.gain ≤ 6) (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r) :
    ∃ νk : ℝ, 0 < νk ∧ νk ≤ 1 ∧ ∀ ν, 0 < ν → ν ≤ νk → ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ε₀ ≤ 1 → ∀ g : ℝ → PhaseFn, IsRegularFamily η g →
      (∀ s, 0 ≤ s → B'.projMicro s (g s) = g s) → ∀ s, 0 < s →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            (2 * B.lamEta η - C * B'.eps Q ε₀ s) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            E.Cγ / (6 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 := by
  obtain ⟨νk, hνk0, hνk1, hcoer⟩ := E.hk_coercive k η
  refine ⟨νk, hνk0, hνk1, fun ν hν hνk => ?_⟩
  obtain ⟨C, hC⟩ := B.Lmic_estimate_core' Q Wt hQ hgain E.Cγ_pos hν (hνk.trans hνk1) k hη
    (hcoer ν hν hνk)
  refine ⟨C, fun B' hB ε₀ hε0 hε1 g hg hm s hs => hC B' hB ε₀ hε0 g hg s hs (hm s hs.le) ?_⟩
  have hrr : B'.r = B.r := by simp only [Background.r, hB.1]
  have : Real.exp (-(omega Q.γ B'.r * s)) ≤ 1 := by rw [Real.exp_le_one_iff, hrr]; nlinarith
  exact mul_le_one₀ hε1 (Real.exp_pos _).le this

/-! ### Helpers for (6.8c) -/

/-- The weighted norms of `F_M(W)` are finite for macro-regular `W` (`F_M(W) = Σ cᵢ(W)Φᵢ`,
the `Φᵢ` are Gaussian in `V̊` with polynomially bounded weighted derivatives). -/
theorem YNormSq_Dab_FM_lt_top {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) {s : ℝ}
    (hs : 0 ≤ s) (α β : MI) : YNormSq η (B.Dab Wt s α β (B.FM s W)) < ⊤ := by
  -- Lemma C.13 (upper bound) at order `2(|α| + |β|)`, which contains the pair `(α, β)`
  obtain ⟨Cu, -, hCu⟩ := FMAux.upper B Wt 1 (α.abs + β.abs) η 1 one_pos
  have hp : (α, β) ∈ miPairs (2 * (α.abs + β.abs)) := PhaseCalc.mem_miPairs.2 (by dsimp only; omega)
  have hS : B.Sibling B := ⟨rfl, rfl⟩
  have h1 := hCu B hS s hs W hW
  have h2 := (FMAux.integrand_facts Wt (α.abs + β.abs) η 1 zero_le_one hW).2.lintegral_lt_top
  have h3 := Finset.single_le_sum (f := fun p => ENNReal.ofReal (yCoeff 1 (2 * (α.abs + β.abs)) p.1
      p.2) * YNormSq η (B.Dab Wt s p.1 p.2 (B.FM s W))) (fun _ _ => bot_le) hp
  exact ENNReal.lt_top_of_mul_ne_top_right ((h3.trans h1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2)).ne
      (ENNReal.ofReal_pos.2 (FMAux.yCoeff_pos one_pos _ _ _)).ne'

/-- `fun p : Vel 3 × Vel 3 => B.M1 s p.1 p.2` is continuous. -/
theorem continuous_M1_ml (s : ℝ) : Continuous fun p : Vel 3 × Vel 3 => B.M1 s p.1 p.2 := by
  have hC := B.continuous_Cs_ml s
  have hU := B.continuous_Ubar_ml
  have hmu : Continuous mu := by unfold mu maxwellian; fun_prop
  simp_rw [M1_eq_mu]
  refine ((hC.comp continuous_fst).inv₀ fun p => (B.Cs_pos s p.1).ne').pow 3 |>.mul ?_
  unfold Vring
  exact hmu.comp (((hC.comp continuous_fst).inv₀ fun p => (B.Cs_pos s p.1).ne').smul
    (continuous_snd.sub (hU.comp continuous_fst)))

/-- **Cauchy–Schwarz against the dissipation**: if `|f| ≤ G` with `G` continuous, then
`|⟨f, h⟩_{Y_η}| ≤ (∫⟨X⟩^η ∫ G²/Λ)^{1/2} (C ‖h‖²_{Y_{Λ,η}})^{1/2}`. -/
theorem abs_pairing_le_lam : ∃ C : ℝ, 0 < C ∧ ∀ (B : Background) (s η : ℝ) (f G h : PhaseFn),
    IsPhaseRegular η h → Continuous (fun p : Vel 3 × Vel 3 => G p.1 p.2) →
    (∀ X V, |f X V| ≤ G X V) →
    ENNReal.ofReal |∫ X, bracket X ^ η * ∫ V, f X V * h X V| ≤
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B.Lam Q s X V)) ^
        (1 / 2 : ℝ) * (ENNReal.ofReal C * B.YLamNormSq Q s η h) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hlam⟩ := lintegral_lam_le_sigma Q
  refine ⟨C, hC, fun B s η f G h hh hG hfG => ?_⟩
  have hhc : Continuous fun p : Vel 3 × Vel 3 => h p.1 p.2 := hh.1.continuous
  have hLc := B.continuous_Lam_ml Q s
  refine (ofReal_abs_integral_integral_le (fun X => Real.rpow_nonneg (bracket_pos X).le η)
    _).trans ?_
  have hpt : ∀ X V, ENNReal.ofReal |f X V * h X V| ≤
      ENNReal.ofReal (G X V ^ 2 / B.Lam Q s X V) ^ (1 - 1 / 2 : ℝ) *
        ENNReal.ofReal (B.Lam Q s X V * h X V ^ 2) ^ (1 / 2 : ℝ) := by
    intro X V
    have hL := B.Lam_pos_pt Q s X V
    have hG0 : 0 ≤ G X V := (abs_nonneg _).trans (hfG X V)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow (by positivity) (by positivity),
      show G X V ^ 2 / B.Lam Q s X V * (B.Lam Q s X V * h X V ^ 2) = (G X V * |h X V|) ^ 2 by
        rw [mul_pow, sq_abs]; field_simp, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity),
      abs_mul]
    exact mul_le_mul_of_nonneg_right (hfG X V) (abs_nonneg _)
  have ha : Measurable (Function.uncurry fun X V =>
      ENNReal.ofReal (G X V ^ 2 / B.Lam Q s X V)) :=
    ENNReal.measurable_ofReal.comp ((hG.pow 2).div hLc
      fun p => (B.Lam_pos_pt Q s p.1 p.2).ne').measurable
  have hb : Measurable (Function.uncurry fun X V =>
      ENNReal.ofReal (B.Lam Q s X V * h X V ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hLc.mul (hhc.pow 2)).measurable
  refine (lintegral_mono fun X => ?_).trans ((lintegral_interp ha hb (measurable_ofReal_bracket η)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans ?_)
  · gcongr with V; exact hpt X V
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    gcongr
    unfold YLamNormSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun X => ?_
    rw [mul_left_comm]
    gcongr
    exact hlam B s X (h X) (B.isSchwartzFn_local_ml hh s X)

end Background

end KineticTheory.Implosion
