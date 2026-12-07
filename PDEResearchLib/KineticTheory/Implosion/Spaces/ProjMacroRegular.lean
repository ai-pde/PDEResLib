import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacroRep
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Transport
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Bracket

/-!
# The macroscopic projection preserves phase regularity

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

`PMReg.isPhaseRegular_projMacro'`: if `g` is phase-regular, so is `P_M g = Σᵢ ⟨g, Φᵢ⟩_V Φᵢ`, at
every time `s ≥ 0` (the helper `isPhaseRegular_projMacro` of `MicroCollision.lean`). Proof:

* smoothness: `P_M g = Σᵢ cᵢ Φᵢ` with `cᵢ = ∫ g Φᵢ dV` smooth by differentiation under the integral
  (`FMAux.LDX_basis`, from `IsPhaseRegular.locUnif`);
* integrability: with the auxiliary weight `φ₁ = ⟨X⟩` (`PMReg.bracketWeight`), the expansion
  `PMRep.Dab_projMacro_repr` writes `D_{α,β} P_M g(X, ·)` as a combination of `D_{α',β'}Φᵢ(X, ·)`
  with coefficients `≲ ‖D^{≤|α|+|β|} g(X)‖_{L²_V}`; the velocity factors are Gaussian in `V̊`
  (`FMAux.Dab_basis_unif`), `⟨V⟩ ≲ ⟨V̊⟩` (`C̄_s ≲ 1`, `|Ū| ≲ C̄_s`), and at fixed `s` the factor
  `C̄_s^{−|β|}` of `∂^β_V = C̄_s^{−|β|} D_{0,β}` is bounded since `C̄_s ≳ R_s^{1−r}`
  (`PMReg.Cs_lower_fixed`, from `Cs_comparable`). The `X`-integral is then bounded by
  `Σ_p ‖D_p g‖²_{Y_η} < ∞` (`isPhaseRegular_Dab`, `YNormSq_lt_top_ml`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_le_one_add bracket_pos contDiff_bracket_rpow
  fderiv_bracket_apply_self one_le_bracket)

namespace PMReg

namespace LS
export FluidEquations.CompressibleEuler.Implosion.LinearStability (gsq gsq_pos
  norm_iteratedFDeriv_gpow_le)
end LS

open Background Background.FMAux PhaseCalc

/-- `⟨X⟩ = (1 + |X|²)^{1/2}` as a function. -/
theorem bracket_eq_gsq_rpow :
    (fun X : Vel 3 => bracket X) =
      fun X => LS.gsq X ^ (1 / 2 : ℝ) := by
  funext X
  rw [← Real.sqrt_eq_rpow]; rfl

/-- **The weight `φ₁ = ⟨X⟩`** as a spatial weight (auxiliary: phase regularity does not involve
`φ₁`, but the expansion of `D_{α,β} P_M g` is stated for a spatial weight). -/
def bracketWeight : SpatialWeight where
  φ := fun X => bracket X
  contDiff := by simpa using contDiff_bracket_rpow 1
  radial := fun X Y h => by simp only [bracket, h]
  comparable := ⟨1, 1, one_pos, fun X => ⟨by simp, by simp⟩⟩
  deriv_le := fun k => by
    obtain ⟨C, hC⟩ := LS.norm_iteratedFDeriv_gpow_le k
      (1 / 2)
    refine ⟨C, fun X => ?_⟩
    rw [bracket_eq_gsq_rpow]
    refine (hC X).trans (le_of_eq ?_)
    congr 1
    rw [show bracket X = LS.gsq X ^ (1 / 2 : ℝ) from
      congrFun bracket_eq_gsq_rpow X, ← Real.rpow_mul
        (LS.gsq_pos X).le]
    ring_nf
  log_deriv := ⟨1, fun X => by
    rw [fderiv_bracket_apply_self, abs_neg, abs_of_pos (inv_pos.2 (bracket_pos X))]
    exact inv_le_one_of_one_le₀ (one_le_bracket X)⟩

/-- `bracketWeight.φ X` equals the velocity bracket of `X`. -/
@[simp] theorem bracketWeight_φ (X : Vel 3) : bracketWeight.φ X = bracket X := rfl

/-- At fixed `s ≥ 0`, `C̄_s` is bounded below (`C̄_s ≳ R_s^{1−r}`, BCGJVY (3.3a)). -/
theorem Cs_lower_fixed (B' : Background) {s : ℝ} (hs : 0 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ X, c ≤ B'.Cs s X := by
  obtain ⟨c, C, hc, h⟩ := B'.Cs_comparable
  have e : B'.withR0 B'.R0 B'.one_le_R0 = B' := by cases B'; rfl
  refine ⟨c * B'.Rs s ^ (-B'.r + 1), by have := B'.Rs_pos s; positivity, fun X => ?_⟩
  have h1 := (h B'.R0 B'.one_le_R0 s hs X).1
  rw [e] at h1
  have : 0 ≤ bracket X ^ (-B'.r + 1) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  nlinarith

/-- `P_M g` is jointly smooth for phase-regular `g`. -/
theorem sm_projMacro (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) : Sm (B'.projMacro s g) := by
  have hc : ∀ i, ContDiff ℝ ∞ (Iv fun Y W => g Y W * B'.basis i s Y W) := fun i =>
    (LDX_basis B' bracketWeight i hs hg).contDiff
  have hsm : ∀ i, Sm (mulX (Iv fun Y W => g Y W * B'.basis i s Y W) (B'.basis i s)) :=
    fun i => (sm_basis B' i s).mulX (hc i)
  have e : jt (B'.projMacro s g) = fun p => ∑ i,
      jt (mulX (Iv fun Y W => g Y W * B'.basis i s Y W) (B'.basis i s)) p := rfl
  show ContDiff ℝ ∞ (jt (B'.projMacro s g))
  rw [e]
  exact ContDiff.sum fun i _ => hsm i

/-- `⟨V⟩ ≲ ⟨V̊⟩` at `s ≥ 0` (`|V| ≲ C̄_s⟨V̊⟩`, `C̄_s ≲ 1`). -/
theorem bracket_le_bracket_Vring (B' : Background) : ∃ A : ℝ, 1 ≤ A ∧ ∀ s, 0 ≤ s → ∀ X V,
    bracket V ≤ A * bracket (B'.Vring s X V) := by
  obtain ⟨KV, hKV0, hKV⟩ := SpAux.norm_V_le B'
  obtain ⟨c0, Kc, hc0, hKc, hb⟩ := SpAux.Cs_bounds B'
  have hsib : B'.Sibling B' := ⟨rfl, rfl⟩
  refine ⟨1 + KV * Kc, by nlinarith, fun s hs X V => ?_⟩
  have h1 := hKV B' hsib s X V
  have h2 := (hb B' hsib s X).2 hs
  have hJ := one_le_bracket (B'.Vring s X V)
  have hC := B'.Cs_pos s X
  calc bracket V ≤ 1 + ‖V‖ := bracket_le_one_add V
    _ ≤ 1 + KV * Kc * bracket (B'.Vring s X V) := by
        have : KV * B'.Cs s X ≤ KV * Kc := mul_le_mul_of_nonneg_left h2 hKV0
        nlinarith
    _ ≤ _ := by nlinarith

/-- The weighted velocity factor `∫ ⟨V⟩^m |D_p Φᵢ|² dV` is bounded at fixed `s ≥ 0`, uniformly in
`X`, `i` and `p ∈ miPairs n`: pointwise
`⟨V⟩^m (D_pΦᵢ)² ≤ K (⟨V̊⟩^N √M₁)²` with `∫ (⟨V̊⟩^N √M₁)² dV = ∫ ⟨w⟩^{2N} µ`. -/
theorem basis_weight_le (B' : Background) (n m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ,
    ∀ s, 0 ≤ s → ∀ X V i, ∀ p ∈ miPairs n,
      bracket V ^ m * B'.Dab bracketWeight s p.1 p.2 (B'.basis i s) X V ^ 2 ≤
        K * (bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := Dab_basis_unif B' bracketWeight n
  obtain ⟨A, hA1, hA⟩ := bracket_le_bracket_Vring B'
  refine ⟨A ^ m * K ^ 2, by positivity, 2 * (n + 2) + m, fun s hs X V i p hp => ?_⟩
  have hsib : B'.Sibling B' := ⟨rfl, rfl⟩
  have h1 := hK B' hsib s hs X V i p hp
  set J := bracket (B'.Vring s X V)
  have hJ1 : 1 ≤ J := one_le_bracket _
  have hJ0 : 0 ≤ J := by linarith
  have hM : 0 ≤ √(B'.M1 s X V) := Real.sqrt_nonneg _
  have hV : bracket V ^ m ≤ A ^ m * J ^ m :=
    (pow_le_pow_left₀ (bracket_pos V).le (hA s hs X V) m).trans (le_of_eq (mul_pow _ _ _))
  have h2 : B'.Dab bracketWeight s p.1 p.2 (B'.basis i s) X V ^ 2 ≤
      (K * J ^ (2 * (n + 2)) * √(B'.M1 s X V)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hJm : J ^ m ≤ (J ^ m) ^ 2 := by
    have : 1 ≤ J ^ m := one_le_pow₀ hJ1
    nlinarith
  calc bracket V ^ m * B'.Dab bracketWeight s p.1 p.2 (B'.basis i s) X V ^ 2
      ≤ (A ^ m * J ^ m) * (K * J ^ (2 * (n + 2)) * √(B'.M1 s X V)) ^ 2 :=
        mul_le_mul hV h2 (sq_nonneg _) (by positivity)
    _ = A ^ m * K ^ 2 * (J ^ m * (J ^ (2 * (n + 2)) * √(B'.M1 s X V)) ^ 2) := by ring
    _ ≤ A ^ m * K ^ 2 * ((J ^ m) ^ 2 * (J ^ (2 * (n + 2)) * √(B'.M1 s X V)) ^ 2) := by
        gcongr
    _ = _ := by rw [pow_add]; ring

/-- The pointwise weight identity: `⟨X⟩^{η+2|α|} (∂^α_X ∂^β_V h)² ≤ c^{−2|β|} ⟨X⟩^η (D_{α,β}h)²`
for `C̄_s ≥ c > 0` (with `φ₁ = ⟨X⟩`). -/
theorem weight_pdXV_le (B' : Background) (s : ℝ) {c : ℝ} (hc : 0 < c)
    (hcs : ∀ X, c ≤ B'.Cs s X) (η : ℝ) (α β : MI) (h : PhaseFn) (X V : Vel 3) :
    bracket X ^ (η + 2 * α.abs) * pdXV α β h X V ^ 2 ≤
      ((c ^ β.abs) ^ 2)⁻¹ * (bracket X ^ η * B'.Dab bracketWeight s α β h X V ^ 2) := by
  have hJ := bracket_pos X
  have hC := B'.Cs_pos s X
  have e1 : bracket X ^ (η + 2 * α.abs) = bracket X ^ η * (bracket X ^ α.abs) ^ 2 := by
    rw [Real.rpow_add hJ, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
  have e2 : B'.Dab bracketWeight s α β h X V ^ 2 =
      (bracket X ^ α.abs) ^ 2 * (B'.Cs s X ^ β.abs) ^ 2 * pdXV α β h X V ^ 2 := by
    simp only [Dab, bracketWeight_φ]; ring
  have hcpow : (c ^ β.abs) ^ 2 ≤ (B'.Cs s X ^ β.abs) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hc.le (hcs X) _) 2
  rw [e1, e2, le_inv_mul_iff₀ (by positivity)]
  have : 0 ≤ bracket X ^ η * (bracket X ^ α.abs) ^ 2 * pdXV α β h X V ^ 2 := by positivity
  calc (c ^ β.abs) ^ 2 * (bracket X ^ η * (bracket X ^ α.abs) ^ 2 * pdXV α β h X V ^ 2)
      ≤ (B'.Cs s X ^ β.abs) ^ 2 * (bracket X ^ η * (bracket X ^ α.abs) ^ 2 * pdXV α β h X V ^ 2) :=
        mul_le_mul_of_nonneg_right hcpow this
    _ = _ := by ring

/-- **`P_M` preserves phase regularity** at every `s ≥ 0` (the statement of
`isPhaseRegular_projMacro`). -/
theorem isPhaseRegular_projMacro' {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (B' : Background) {s : ℝ} (hs : 0 ≤ s) : IsPhaseRegular η (B'.projMacro s g) := by
  refine ⟨sm_projMacro B' hs hg, fun α β m => ?_⟩
  set Wt := bracketWeight
  set n := α.abs + β.abs
  have hsib : B'.Sibling B' := ⟨rfl, rfl⟩
  obtain ⟨C, N, b, hC0, hb, hrep⟩ := PMRep.Dab_projMacro_repr B' Wt α β
  obtain ⟨K, hK0, M, hK⟩ := basis_weight_le B' n m
  obtain ⟨c, hc, hcs⟩ := Cs_lower_fixed B' hs
  have hMf := lintegral_bracket_pow_mu_lt_top M
  set Mμ := (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * M) * mu w)).toReal
  set card : ℝ := (Fintype.card (PMRep.Ix N) : ℝ)
  set Kt : ℝ := ((c ^ β.abs) ^ 2)⁻¹ * (card * K * Mμ * (card * C))
  have hKt : 0 ≤ Kt := by positivity
  -- the pointwise-in-`X` bound
  have hX : ∀ X : Vel 3, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
      pdXV α β (B'.projMacro s g) X V ^ 2) ≤
      ENNReal.ofReal Kt * (ENNReal.ofReal (bracket X ^ η) * PMRep.Sn B' Wt s n g X) := by
    intro X
    obtain ⟨cc, hcc, heq⟩ := hrep B' hsib s hs η g hg X
    set T : ℝ := ∑ t, cc t ^ 2
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun t _ => sq_nonneg _
    have hT : ENNReal.ofReal T ≤ ENNReal.ofReal (card * C) * PMRep.Sn B' Wt s n g X := by
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ => sq_nonneg _]
      calc ∑ t, ENNReal.ofReal (cc t ^ 2) ≤ ∑ _t : PMRep.Ix N,
            ENNReal.ofReal C * PMRep.Sn B' Wt s n g X := Finset.sum_le_sum fun t _ => hcc t
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have hpt : ∀ V : Vel 3, bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
        pdXV α β (B'.projMacro s g) X V ^ 2 ≤
        (((c ^ β.abs) ^ 2)⁻¹ * (bracket X ^ η * (card * K * T))) *
          (bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V)) ^ 2 := by
      intro V
      have hw := weight_pdXV_le B' s hc hcs η α β (B'.projMacro s g) X V
      have hD : B'.Dab Wt s α β (B'.projMacro s g) X V ^ 2 ≤
          card * ∑ t, cc t ^ 2 *
            B'.Dab Wt s (b t).1 (b t).2 (B'.basis (PMRep.ix N t) s) X V ^ 2 := by
        rw [heq V]
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun t => cc t * B'.Dab Wt s (b t).1 (b t).2
            (B'.basis (PMRep.ix N t) s) X V)).trans (le_of_eq ?_)
        simp only [Finset.card_univ, card, mul_pow]
      set E := (bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V)) ^ 2
      have hDm : bracket V ^ m * B'.Dab Wt s α β (B'.projMacro s g) X V ^ 2 ≤ card * K * T * E := by
        have hVm : 0 ≤ bracket V ^ m := pow_nonneg (bracket_pos V).le m
        calc bracket V ^ m * B'.Dab Wt s α β (B'.projMacro s g) X V ^ 2
            ≤ bracket V ^ m * (card * ∑ t, cc t ^ 2 *
              B'.Dab Wt s (b t).1 (b t).2 (B'.basis (PMRep.ix N t) s) X V ^ 2) :=
              mul_le_mul_of_nonneg_left hD hVm
          _ = card * ∑ t, cc t ^ 2 * (bracket V ^ m *
              B'.Dab Wt s (b t).1 (b t).2 (B'.basis (PMRep.ix N t) s) X V ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => by ring
          _ ≤ card * ∑ t, cc t ^ 2 * (K * E) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (hK s hs X V (PMRep.ix N t) (b t) (hb t))
                  (sq_nonneg _)) (by positivity)
          _ = card * K * T * E := by
              rw [← Finset.sum_mul]; ring
      have hJ := bracket_pos X
      calc bracket X ^ (η + 2 * α.abs) * bracket V ^ m * pdXV α β (B'.projMacro s g) X V ^ 2
          = bracket V ^ m * (bracket X ^ (η + 2 * α.abs) * pdXV α β (B'.projMacro s g) X V ^ 2) :=
              by
            ring
        _ ≤ bracket V ^ m * (((c ^ β.abs) ^ 2)⁻¹ *
              (bracket X ^ η * B'.Dab Wt s α β (B'.projMacro s g) X V ^ 2)) :=
            mul_le_mul_of_nonneg_left hw (pow_nonneg (bracket_pos V).le m)
        _ = ((c ^ β.abs) ^ 2)⁻¹ * bracket X ^ η *
              (bracket V ^ m * B'.Dab Wt s α β (B'.projMacro s g) X V ^ 2) := by ring
        _ ≤ ((c ^ β.abs) ^ 2)⁻¹ * bracket X ^ η * (card * K * T * E) := by
            gcongr
        _ = _ := by ring
    have hJη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) η).le
    have hMμ : 0 ≤ Mμ := ENNReal.toReal_nonneg
    have hcard : 0 ≤ card := Nat.cast_nonneg _
    have hA : 0 ≤ ((c ^ β.abs) ^ 2)⁻¹ := by positivity
    have hKM : 0 ≤ ((c ^ β.abs) ^ 2)⁻¹ * (card * K * Mμ) :=
      mul_nonneg hA (mul_nonneg (mul_nonneg hcard hK0) hMμ)
    have hP : 0 ≤ ((c ^ β.abs) ^ 2)⁻¹ * (bracket X ^ η * (card * K * T)) :=
      mul_nonneg hA (mul_nonneg hJη (mul_nonneg (mul_nonneg hcard hK0) hT0))
    calc ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
          pdXV α β (B'.projMacro s g) X V ^ 2)
        ≤ ∫⁻ V, ENNReal.ofReal (((c ^ β.abs) ^ 2)⁻¹ * (bracket X ^ η * (card * K * T))) *
            ENNReal.ofReal ((bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V)) ^ 2) :=
          lintegral_mono fun V => by
            rw [← ENNReal.ofReal_mul hP]
            exact ENNReal.ofReal_le_ofReal (hpt V)
      _ = ENNReal.ofReal (((c ^ β.abs) ^ 2)⁻¹ * (bracket X ^ η * (card * K * T))) *
            ENNReal.ofReal Mμ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Vring_sqrtM1,
            ENNReal.ofReal_toReal hMf.ne]
      _ = ENNReal.ofReal (((c ^ β.abs) ^ 2)⁻¹ * (card * K * Mμ)) *
            (ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal T) := by
          rw [← ENNReal.ofReal_mul hJη, ← ENNReal.ofReal_mul hKM, ← ENNReal.ofReal_mul hP]
          congr 1; ring
      _ ≤ ENNReal.ofReal (((c ^ β.abs) ^ 2)⁻¹ * (card * K * Mμ)) *
            (ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (card * C) *
              PMRep.Sn B' Wt s n g X)) := by gcongr
      _ = _ := by
          simp only [Kt]
          rw [show ((c ^ β.abs) ^ 2)⁻¹ * (card * K * Mμ * (card * C)) =
            ((c ^ β.abs) ^ 2)⁻¹ * (card * K * Mμ) * (card * C) by ring,
            ENNReal.ofReal_mul hKM]
          ring
  -- the `X`-integral
  have hmeas : ∀ p ∈ miPairs n, Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 g X V ^ 2) := fun p _ =>
    (ENNReal.measurable_ofReal.comp (contDiff_bracket_rpow η).continuous.measurable).mul
      (Measurable.lintegral_prod_right' (f := fun q : Vel 3 × Vel 3 =>
        ENNReal.ofReal (B'.Dab Wt s p.1 p.2 g q.1 q.2 ^ 2))
        (ENNReal.measurable_ofReal.comp
          ((SpAux.continuous_Dab B' Wt s p.1 p.2 hg.1).pow 2).measurable))
  have hfin : ∀ p ∈ miPairs n, YNormSq η (B'.Dab Wt s p.1 p.2 g) < ⊤ := fun p _ =>
    YNormSq_lt_top_ml (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2)
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
        pdXV α β (B'.projMacro s g) X V ^ 2)
      ≤ ∫⁻ X, ENNReal.ofReal Kt * (ENNReal.ofReal (bracket X ^ η) * PMRep.Sn B' Wt s n g X) :=
        lintegral_mono hX
    _ = ENNReal.ofReal Kt * ∑ p ∈ miPairs n, YNormSq η (B'.Dab Wt s p.1 p.2 g) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        simp only [PMRep.Sn, Finset.mul_sum]
        rw [lintegral_finsetSum _ hmeas]
        rfl
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 hfin)

end PMReg

end KineticTheory.Landau.Implosion
