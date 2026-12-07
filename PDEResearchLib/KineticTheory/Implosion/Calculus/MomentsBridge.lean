import PDEResearchLib.KineticTheory.Calculus.PhaseSpace.Moments
import PDEResearchLib.KineticTheory.Implosion.Spaces.Basic

/-!
# Parametric moments of the framework's regular classes

The `d = 3` bridge from the regularity classes of BCGJVY (arXiv 2602.05981) §2.4
(`IsPhaseRegular`, `IsRegularFamily`, `KineticTheory/Implosion/Spaces/Basic.lean`) to the
moment-differentiation tool `KineticTheory/Calculus/PhaseSpace/Moments.lean`.

## Main statements

* `IsPhaseRegular.locDom` — a phase-regular `g` is `LocDom volume (wt k) g` for every `k`
(from `PhaseEmbedding.locUnif_bound`); `IsPhaseRegular.locDom_bracket` with weight `⟨V⟩ᵏ = bracket V
  ^ k`.
* `IsPhaseRegular.contDiff_moment` — `X ↦ ∫ g(X, V) φ(V) dV` is `C^∞` for `|φ| ≤ C⟨V⟩ᵏ`;
  `IsPhaseRegular.pdXV_moment` — `∂^α_X ∫ g φ dV = ∫ (∂^α_X g) φ dV` (in the `pdXV` form).
* `IsRegularFamily.locUnif` — `⟨V⟩ᵐ |∂^α_X ∂^β_V g(s)|` and `⟨V⟩ᵐ |∂^α_X ∂^β_V ∂_s g(s)|` are
  bounded uniformly for `|s| ≤ T`, `X ∈ B(X₀, r)`, `V ∈ ℝ³` (a uniform version of the weighted
  Sobolev embedding, `iteratedFDeriv_bound_unif`).
* `IsRegularFamily.hasDerivAt_moment_pdXV` — `∂_s ∫ ∂^α_X ∂^β_V g(s) φ dV =
  ∫ ∂^α_X ∂^β_V (∂_s g)(s) φ dV` (with `∂_s g = PhaseCalc.dt g s`).
* `aug_smT_iterDtF`, `rf_pdXV_iterDtF` — time derivatives `∂_s^j F` of all orders of a jointly
  smooth family are jointly smooth and commute with `∂^α_X ∂^β_V` (moved here from
  `Construction/RegularFamily/RfFamilyCalc.lean`).

## Usage recipe

* `C^∞` in `X` of a velocity moment of a phase-regular `g` with a weight `|φ| ≤ C⟨V⟩ᵏ`:
  `hg.contDiff_moment hφm hφ`; its `X`-derivatives: `hg.pdXV_moment hφm hφ α X V₀`.
* `s`-derivative of a velocity moment of a regular family:
  `hg.hasDerivAt_moment_pdXV α β X hφm hφ s₀` (take `α = β = 0` for the moment itself;
  `pdXV 0 0 g = g` holds by `rfl`); locally uniform pointwise bounds: `hg.locUnif T X₀ r m α β`.
* Differentiating a conservation law `∫ U(Y, V) φ(V) dV ≡ c` in `Y`:
  `PhaseSpace.integral_fderiv_mul_eq_zero` (e.g. the vanishing momentum
  `∫ M₁^{1/2} g Vⱼ dV ≡ 0` of (3.14), differentiated under the integral).
* For a moment against a weight depending on `(s, X)` (e.g. the basis `Φᵢ(s, X, V)`), first
  rescale (`KineticTheory/Implosion/Calculus/ScalingTransfer.lean`) or expand the weight, or apply
  the generic `PhaseSpace.hasFDerivAt_moment` directly with `G = g Φ`.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_le_four_mul bracket_pos continuous_bracket exists_le_bracket_rpow)

/-! ### Weights -/

namespace MomentsBridge

/-- `bracket V ^ k` equals `PhaseSpace.wt k V`. -/
theorem bracket_pow_eq_wt (k : ℕ) (V : Vel 3) : bracket V ^ k = PhaseSpace.wt k V := by
  rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    PhaseSpace.wt]
  congr 1; ring

/-- `PhaseSpace.wt (-k) V` equals `(PhaseSpace.wt k V)⁻¹`. -/
theorem wt_neg_eq_inv (k : ℝ) (V : Vel 3) : PhaseSpace.wt (-k) V = (PhaseSpace.wt k V)⁻¹ := by
  rw [PhaseSpace.wt, PhaseSpace.wt, neg_div, Real.rpow_neg (by positivity)]

/-- `⟨V⟩^{−4} ∈ L¹(ℝ³)`. -/
theorem integrable_inv_bracket_pow_four : Integrable fun V : Vel 3 => (bracket V ^ 4)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Vel 3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (ae_of_all _ fun V => ?_)
  show (1 + ‖V‖ ^ 2) ^ ((-4 : ℝ) / 2) = (bracket V ^ 4)⁻¹
  rw [bracket_pow_eq_wt, ← wt_neg_eq_inv]
  simp [PhaseSpace.wt, neg_div]

/-- `⟨V⟩ᵏ · C ⟨V⟩^{−(k+4)} = C ⟨V⟩^{−4}` is integrable. -/
theorem integrable_bracket_mul (k : ℕ) (C : ℝ) :
    Integrable fun V : Vel 3 => bracket V ^ k * (C * (bracket V ^ (k + 4))⁻¹) := by
  refine (integrable_inv_bracket_pow_four.const_mul C).congr (ae_of_all _ fun V => ?_)
  have h := (bracket_pos V).ne'
  simp only
  rw [pow_add]; field_simp

end MomentsBridge

open MomentsBridge

/-! ### Phase-regular functions -/

/-- **Phase-regular functions are locally dominated** for every polynomial weight `⟨V⟩ᵏ`. -/
theorem IsPhaseRegular.locDom {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (k : ℝ) :
    PhaseSpace.LocDom volume (PhaseSpace.wt k) g := by
  refine PhaseSpace.LocDom.of_pdX_decay hg.1 (fun α X₀ k' => ?_) k
  obtain ⟨C, hC⟩ := hg.locUnif X₀ 1 ⌈k'⌉₊ α 0
  refine ⟨C, fun X hX V => ?_⟩
  have h := hC X hX V
  rw [PhaseCalc.pdXV_gen, bracket_pow_eq_wt] at h
  have hw := PhaseSpace.wt_pos (⌈k'⌉₊ : ℝ) V
  have hC0 : 0 ≤ C := (mul_nonneg hw.le (abs_nonneg _)).trans h
  have hle : PhaseSpace.wt (-(⌈k'⌉₊ : ℝ)) V ≤ PhaseSpace.wt (-k') V :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg V])
      (by linarith [Nat.le_ceil k'])
  calc |PhaseSpace.pdXV α 0 g X V| ≤ C * PhaseSpace.wt (-(⌈k'⌉₊ : ℝ)) V := by
        rw [wt_neg_eq_inv, ← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]; exact h
    _ ≤ C * PhaseSpace.wt (-k') V := mul_le_mul_of_nonneg_left hle hC0

/-- `IsPhaseRegular.locDom` with the weight `bracket V ^ k`. -/
theorem IsPhaseRegular.locDom_bracket {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (k : ℕ) :
    PhaseSpace.LocDom volume (fun V => bracket V ^ k) g := by
  have e : (fun V : Vel 3 => bracket V ^ k) = PhaseSpace.wt k := funext (bracket_pow_eq_wt k)
  rw [e]; exact hg.locDom k

/-- **Velocity moments of phase-regular functions are `C^∞` in `X`.** -/
theorem IsPhaseRegular.contDiff_moment {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    {φ : Vel 3 → ℝ} (hφm : AEStronglyMeasurable φ volume) {C : ℝ} {k : ℕ}
    (hφ : ∀ V, |φ V| ≤ C * bracket V ^ k) : ContDiff ℝ ∞ fun X => ∫ V, g X V * φ V :=
  (hg.locDom_bracket k).contDiff_moment hφm hφ

/-- **`∂^α_X ∫ g φ dV = ∫ (∂^α_X g) φ dV`** for phase-regular `g` (the moment as an `X`-only phase
function). -/
theorem IsPhaseRegular.pdXV_moment {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    {φ : Vel 3 → ℝ} (hφm : AEStronglyMeasurable φ volume) {C : ℝ} {k : ℕ}
    (hφ : ∀ V, |φ V| ≤ C * bracket V ^ k) (α : MI) (X V₀ : Vel 3) :
    pdXV α 0 (fun Y _ => ∫ V, g Y V * φ V) X V₀ = ∫ V, pdXV α 0 g X V * φ V := by
  have hm : ContDiff ℝ ∞ (PhaseSpace.moment volume g φ) := hg.contDiff_moment hφm hφ
  have e : (fun Y (_ : Vel 3) => ∫ V, g Y V * φ V) =
      PhaseSpace.liftX (PhaseSpace.moment volume g φ) := rfl
  rw [PhaseCalc.pdXV_gen, e, PhaseSpace.pdXV_eq (PhaseSpace.Sm.liftX hm), PhaseSpace.lst_eq,
    PhaseSpace.lX_zero, List.map_nil, List.append_nil, PhaseSpace.ddL_liftX hm]
  simp_rw [PhaseCalc.pdXV_gen]
  exact (hg.locDom_bracket k).pdX_moment hg.1 hφm hφ α X

/-! ### Regular families: uniform pointwise bounds -/

section Uniform

open PhaseEmbedding

/-- Count indices with decidable equality (as in `PhaseEmbedding`). -/
local instance (priority := high) idxBEq' : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq

/-- The derivative of `h` along a tuple `s` of coordinate directions is `∂^α_X ∂^β_V h` with the
counts `α, β` of the directions. -/
theorem iteratedFDeriv_ed_eq_pdXV {h : PhaseFn} (hh : PhaseCalc.Sm h) {k : ℕ} (s : Fin k → Idx)
    (X V : Vel 3) :
    iteratedFDeriv ℝ k (fun p : Vel 3 × Vel 3 => h p.1 p.2) (X, V) (fun j => ed (s j)) =
      pdXV (fun i => (List.ofFn s).count (.inl i)) (fun i => (List.ofFn s).count (.inr i))
        h X V :=
  iteratedFDeriv_ed_eq (P := fun α β => pdXV α β h) hh
    (fun α β X V => by rw [PhaseCalc.pdXV_eq hh, PhaseCalc.ddL_eq hh]; rfl) s X V

/-- **Weighted Sobolev embedding in phase space, uniformly over a family**: the bound of
`PhaseEmbedding.iteratedFDeriv_bound` depends on `G` only through the weighted `L²` norms of its
derivatives, so it is uniform over families with uniformly bounded norms. -/
theorem iteratedFDeriv_bound_unif {ι : Type*} {S : Set ι} {G : ι → Vel 3 × Vel 3 → ℝ}
    (hG : ∀ i ∈ S, ContDiff ℝ ∞ (G i))
    (hall : ∀ (k : ℕ) (s : Fin k → Idx) (m : ℕ), ∃ p : ℝ, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ i ∈ S,
      ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ p * bracket V ^ m *
        iteratedFDeriv ℝ k (G i) (X, V) (fun j => ed (s j)) ^ 2) ≤ K)
    {k : ℕ} (s : Fin k → Idx) (X₀ : Vel 3) (r : ℝ) (m : ℕ) :
    ∃ C, ∀ i ∈ S, ∀ X ∈ ball X₀ r, ∀ V,
      bracket V ^ m * |iteratedFDeriv ℝ k (G i) (X, V) (fun j => ed (s j))| ≤ C := by
  set W : (Idx → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (bracket (phi y).2 ^ m) with hW_def
  have hWm : Measurable W :=
    ((continuous_bracket.comp (continuous_snd.comp phi.continuous)).pow
      m).measurable.ennreal_ofReal
  have hT : ∀ T : Finset Idx, ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ i ∈ S, ∀ z : Idx → ℝ,
      (phi z).1 ∈ ball X₀ r → ∫⁻ y in Icc z (z + 1),
        (W y * ‖iteratedFDeriv ℝ T.card
          (fun y => iteratedFDeriv ℝ k (G i) (phi y) (fun j => ed (s j))) y
          (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ))‖ₑ) ^ 2 ≤ B := by
    intro T
    set sT : Fin (T.card + k) → Idx := Fin.append (fun j => (T.equivFin.symm j : Idx)) s
    obtain ⟨p, K, hK, hp⟩ := hall (T.card + k) sT (2 * m)
    obtain ⟨c, hc, hcY⟩ := exists_le_bracket_rpow (E := Vel 3) p (‖X₀‖ + r + 2)
    refine ⟨ENNReal.ofReal c⁻¹ * K, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK,
      fun i hi z hz => ?_⟩
    have hpdS : ∀ y, iteratedFDeriv ℝ T.card
        (fun y => iteratedFDeriv ℝ k (G i) (phi y) (fun j => ed (s j))) y
        (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ)) =
          iteratedFDeriv ℝ (T.card + k) (G i) (phi y) (fun j => ed (sT j)) :=
      fun y => iteratedFDeriv_comp_phi_single (hG i hi) s T y
    set D := fun q => iteratedFDeriv ℝ (T.card + k) (G i) q (fun j => ed (sT j))
    set F : Vel 3 × Vel 3 → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (bracket q.1 ^ p * bracket q.2 ^ (2 * m) * D q ^ 2) with hF_def
    have hFm : Measurable F := by
      refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
      have hD : Continuous D :=
        (PDEResLib.contDiff_iteratedFDeriv_apply (hG i hi) _ _).continuous
      have h1 : Continuous fun q : Vel 3 × Vel 3 => bracket q.1 ^ p :=
        (continuous_bracket.comp continuous_fst).rpow_const fun q =>
          Or.inl (bracket_pos _).ne'
      exact (h1.mul ((continuous_bracket.comp continuous_snd).pow _)).mul (hD.pow 2)
    calc ∫⁻ y in Icc z (z + 1), (W y * ‖iteratedFDeriv ℝ T.card
          (fun y => iteratedFDeriv ℝ k (G i) (phi y) (fun j => ed (s j))) y
          (fun j => Pi.single (T.equivFin.symm j : Idx) (1 : ℝ))‖ₑ) ^ 2
        ≤ ∫⁻ y in Icc z (z + 1), ENNReal.ofReal c⁻¹ * F (phi y) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          have hY : ‖(phi y).1‖ ≤ ‖X₀‖ + r + 2 := by
            have h1 := norm_fst_sub_le hy
            have h2 : ‖(phi z).1 - X₀‖ < r := by rw [← dist_eq_norm]; exact hz
            have h3 := norm_sub_le_norm_sub_add_norm_sub (phi y).1 (phi z).1 X₀
            have h4 := norm_sub_norm_le (phi y).1 X₀
            linarith
          have h1 : 1 ≤ c⁻¹ * bracket (phi y).1 ^ p := by
            rw [le_inv_mul_iff₀ hc, mul_one]; exact hcY _ hY
          have ha := pow_nonneg (bracket_pos (phi y).2).le m
          rw [hW_def, hpdS, hF_def, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul ha,
            ← ENNReal.ofReal_pow (mul_nonneg ha (abs_nonneg _)),
            ← ENNReal.ofReal_mul (inv_pos.2 hc).le]
          refine ENNReal.ofReal_le_ofReal ?_
          set a := bracket (phi y).2
          set d := D (phi y)
          calc (a ^ m * |d|) ^ 2 = 1 * (a ^ (2 * m) * d ^ 2) := by
                rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2, one_mul]
            _ ≤ (c⁻¹ * bracket (phi y).1 ^ p) * (a ^ (2 * m) * d ^ 2) :=
                mul_le_mul_of_nonneg_right h1
                  (mul_nonneg (pow_nonneg (bracket_pos _).le _) (sq_nonneg _))
            _ = _ := by ring
      _ ≤ ∫⁻ y, ENNReal.ofReal c⁻¹ * F (phi y) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ q, F q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            measurePreserving_phi.lintegral_comp hFm]
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ X, ∫⁻ V, F (X, V) := by
          rw [Measure.volume_eq_prod, lintegral_prod _ hFm.aemeasurable]
      _ ≤ ENNReal.ofReal c⁻¹ * K := by gcongr; exact hp i hi
  choose B hB using hT
  refine ⟨(ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ)).toReal, ?_⟩
  intro i hi X hX V
  have hfin : ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun T _ =>
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hB T).1.ne)).ne
  set v : (Idx → ℝ) → ℝ := fun y => iteratedFDeriv ℝ k (G i) (phi y) (fun j => ed (s j))
    with hv_def
  have hv : ContDiff ℝ ∞ v :=
    (PDEResLib.contDiff_iteratedFDeriv_apply (hG i hi) _ _).comp phi.contDiff
  set z := coords X V
  have hz : phi z = (X, V) := phi_coords X V
  have hK : ∀ y ∈ Icc z (z + 1), W z ≤ ENNReal.ofReal (4 ^ m) * W y := by
    intro y hy
    rw [hW_def, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (bracket_pos _).le (bracket_le_four_mul (norm_snd_sub_le hy)) m
  have key := PDEResLib.mul_enorm_le_sum_sqrt_setLIntegral_Icc_iteratedFDeriv hv hWm z hK
  have hz1 : (phi z).1 ∈ ball X₀ r := by rw [hz]; exact hX
  have key2 : W z * ‖v z‖ₑ ≤ ENNReal.ofReal (4 ^ m) * ∑ T : Finset Idx, B T ^ (1 / 2 : ℝ) := by
    refine key.trans ?_
    gcongr with T
    exact (hB T).2 i hi z hz1
  rw [hW_def, hv_def] at key2
  simp only [hz] at key2
  rw [Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (pow_nonneg (bracket_pos V).le m)] at key2
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key2

/-- `∂^α_X ∂^β_V ∂_s g(s) = ∂_s ∂^α_X ∂^β_V g(s)` (`d = 3` form of `PhaseSpace.pdXV_dt`). -/
theorem pdXV_dt_apply {g : ℝ → PhaseFn} (hg : PhaseCalc.SmT g) (s : ℝ) (α β : MI)
    (X V : Vel 3) :
    pdXV α β (PhaseCalc.dt g s) X V = deriv (fun τ => pdXV α β (g τ) X V) s := by
  rw [PhaseCalc.pdXV_gen, PhaseSpace.pdXV_dt hg]
  simp_rw [← PhaseCalc.pdXV_gen]
  rfl

/-! #### Time derivatives of all orders (moved here from `RfFamilyCalc.lean`) -/

/-- The time derivatives `s ↦ ∂_s^j F(s)` of a jointly smooth family are jointly smooth. -/
theorem aug_smT_iterDtF {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) (j : ℕ) :
    PhaseCalc.SmT (iterDtF j F) := by
  induction j with
  | zero =>
    have e : iterDtF 0 F = F := by funext s X V; simp [iterDtF]
    rw [e]; exact hF
  | succ j ih =>
    have e : PhaseCalc.jtT (iterDtF (j + 1) F) =
        fun p => fderiv ℝ (PhaseCalc.jtT (iterDtF j F)) p ((1 : ℝ), (0 : Vel 3 × Vel 3)) := by
      funext p
      have h := PhaseCalc.dt_eq_T ih p.1 p.2.1 p.2.2
      simp only [PhaseCalc.dt] at h
      rw [← h]
      simp only [PhaseCalc.jtT, iterDtF, iteratedDeriv_succ]
    unfold PhaseCalc.SmT; rw [e]
    exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- `iterDtF 0 F` equals `F`. -/
theorem rf_iterDtF_zero (F : ℝ → PhaseFn) : iterDtF 0 F = F := by
  funext s X V; simp [iterDtF]

/-- `iterDtF (j + 1) F τ` equals `PhaseCalc.dt (iterDtF j F) τ`. -/
theorem rf_iterDtF_succ (F : ℝ → PhaseFn) (j : ℕ) (τ : ℝ) :
    iterDtF (j + 1) F τ = PhaseCalc.dt (iterDtF j F) τ := by
  funext X V; simp only [iterDtF, PhaseCalc.dt, iteratedDeriv_succ]

/-- `∂^α_X ∂^β_V ∂_s^j F = ∂_s^j ∂^α_X ∂^β_V F` for jointly smooth `F`. -/
theorem rf_pdXV_iterDtF {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) (j : ℕ) (α β : MI) (τ : ℝ)
    (X V : Vel 3) :
    pdXV α β (iterDtF j F τ) X V = iteratedDeriv j (fun σ => pdXV α β (F σ) X V) τ := by
  induction j generalizing τ with
  | zero => simp [rf_iterDtF_zero]
  | succ j ih =>
    rw [rf_iterDtF_succ, pdXV_dt_apply (aug_smT_iterDtF hF j), iteratedDeriv_succ]
    congr 1; funext σ; exact ih σ

/-- The derivative of order `k` of `iteratedDeriv j f` equals the derivative of order `k + j` of
`f`. -/
theorem rf_iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (k j : ℕ) :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (k + j) f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, show k + 1 + j = (k + j) + 1 by omega,
      iteratedDeriv_succ]

/-- **Uniform pointwise bounds for regular families**: for `|s| ≤ T`, `X ∈ B(X₀, r)`, `V ∈ ℝ³`,
`⟨V⟩ᵐ |∂^α_X ∂^β_V g(s)| ≤ C` and `⟨V⟩ᵐ |∂^α_X ∂^β_V ∂_s g(s)| ≤ C`. -/
theorem IsRegularFamily.locUnif {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) (T : ℝ)
    (X₀ : Vel 3) (r : ℝ) (m : ℕ) (α β : MI) :
    ∃ C, ∀ s ∈ Icc (-T) T, ∀ X ∈ ball X₀ r, ∀ V,
      bracket V ^ m * |pdXV α β (g s) X V| ≤ C ∧
        bracket V ^ m * |pdXV α β (PhaseCalc.dt g s) X V| ≤ C := by
  have hS : PhaseCalc.SmT g := hg.1
  have hsl : ∀ s, PhaseCalc.Sm (g s) := fun s => PhaseCalc.SmT.slice hS s
  have hdl : ∀ s, PhaseCalc.Sm (PhaseCalc.dt g s) := fun s =>
    PhaseCalc.SmT.slice (PhaseCalc.SmT.dts hS s) s
  -- the uniform weighted `L²` bounds, from the `j = 0, 1` parts of `IsRegularFamily`
  have hall : ∀ (j : ℕ), j ≤ 1 → ∀ (k : ℕ) (σ : Fin k → Idx) (m : ℕ), ∃ p : ℝ, ∃ K : ℝ≥0∞,
      K < ⊤ ∧ ∀ s ∈ Icc (-T) T, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ p * bracket V ^ m *
        iteratedFDeriv ℝ k (fun q : Vel 3 × Vel 3 =>
          (if j = 0 then g s else PhaseCalc.dt g s) q.1 q.2) (X, V) (fun i => ed (σ i)) ^ 2) ≤
            K := by
    intro j hj k σ m
    set a : MI := fun i => (List.ofFn σ).count (.inl i)
    set b : MI := fun i => (List.ofFn σ).count (.inr i)
    refine ⟨η + 2 * a.abs, _, hg.2 T a b m j, fun s hs => ?_⟩
    refine lintegral_mono fun X => lintegral_mono fun V => ?_
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun s (_ : s ∈ Icc (-T) T) =>
      ENNReal.ofReal (bracket X ^ (η + 2 * a.abs) * bracket V ^ m *
        iteratedDeriv j (fun τ => pdXV a b (g τ) X V) s ^ 2)) s hs)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · simp only [if_true]
      rw [iteratedFDeriv_ed_eq_pdXV (hsl s), iteratedDeriv_zero]
    · simp only [one_ne_zero, if_false]
      rw [iteratedFDeriv_ed_eq_pdXV (hdl s), iteratedDeriv_one, pdXV_dt_apply hS]
  set l := PhaseEmbedding.idxList α β
  obtain ⟨C₀, hC₀⟩ := iteratedFDeriv_bound_unif (S := Icc (-T) T)
    (G := fun s q => (if 0 = 0 then g s else PhaseCalc.dt g s) q.1 q.2)
    (fun s _ => by simp only [↓reduceIte]; exact hsl s) (hall 0 zero_le_one)
    (fun j => l.get j) X₀ r m
  obtain ⟨C₁, hC₁⟩ := iteratedFDeriv_bound_unif (S := Icc (-T) T)
    (G := fun s q => (if 1 = 0 then g s else PhaseCalc.dt g s) q.1 q.2)
    (fun s _ => by simp only [one_ne_zero, ↓reduceIte]; exact hdl s) (hall 1 le_rfl)
    (fun j => l.get j) X₀ r m
  have hcnt : ∀ h : PhaseFn, PhaseCalc.Sm h → ∀ X V,
      iteratedFDeriv ℝ l.length (fun q : Vel 3 × Vel 3 => h q.1 q.2) (X, V)
        (fun j => ed (l.get j)) = pdXV α β h X V := by
    intro h hh X V
    rw [iteratedFDeriv_idxList_get, PhaseCalc.pdXV_eq hh, PhaseCalc.ddL_eq hh]
    rfl
  refine ⟨max C₀ C₁, fun s hs X hX V => ⟨?_, ?_⟩⟩
  · have h := hC₀ s hs X hX V
    simp only [if_true] at h
    rw [hcnt _ (hsl s)] at h
    exact h.trans (le_max_left _ _)
  · have h := hC₁ s hs X hX V
    simp only [one_ne_zero, if_false] at h
    rw [hcnt _ (hdl s)] at h
    exact h.trans (le_max_right _ _)

end Uniform

/-! ### Regular families: time derivatives of moments -/

/-- **Time derivative of the velocity moments of a regular family**:
`∂_s ∫ ∂^α_X ∂^β_V g(s, X, V) φ(V) dV = ∫ ∂^α_X ∂^β_V ∂_s g(s, X, V) φ(V) dV` for
`|φ| ≤ C⟨V⟩ᵏ`. -/
theorem IsRegularFamily.hasDerivAt_moment_pdXV {η : ℝ} {g : ℝ → PhaseFn}
    (hg : IsRegularFamily η g) (α β : MI) (X : Vel 3) {φ : Vel 3 → ℝ}
    (hφm : AEStronglyMeasurable φ volume) {C : ℝ} {k : ℕ} (hφ : ∀ V, |φ V| ≤ C * bracket V ^ k)
    (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ V, pdXV α β (g s) X V * φ V)
      (∫ V, pdXV α β (PhaseCalc.dt g s₀) X V * φ V) s₀ := by
  have hS : PhaseCalc.SmT g := hg.1
  have hP : PhaseCalc.SmT fun τ => pdXV α β (g τ) := by
    have h := PhaseSpace.SmT.pdXVs hS α β
    simp_rw [← PhaseCalc.pdXV_gen] at h
    exact h
  obtain ⟨K, hK⟩ := hg.locUnif (|s₀| + 1) X 1 (k + 4) α β
  have hball : ∀ s ∈ ball s₀ 1, s ∈ Icc (-(|s₀| + 1)) (|s₀| + 1) := fun s hs => by
    rw [Real.ball_eq_Ioo] at hs
    constructor <;> linarith [hs.1, hs.2, neg_abs_le s₀, le_abs_self s₀]
  have hjp : ∀ V : Vel 3, 0 < bracket V ^ (k + 4) := fun V => pow_pos (bracket_pos V) _
  have hbd : ∀ s ∈ ball s₀ 1, ∀ V, |pdXV α β (g s) X V| ≤ K * (bracket V ^ (k + 4))⁻¹ ∧
      |pdXV α β (PhaseCalc.dt g s) X V| ≤ K * (bracket V ^ (k + 4))⁻¹ := fun s hs V => by
    obtain ⟨h1, h2⟩ := hK s (hball s hs) X (mem_ball_self one_pos) V
    rw [← div_eq_mul_inv, le_div_iff₀ (hjp V), mul_comm]
    exact ⟨h1, by rw [le_div_iff₀ (hjp V), mul_comm]; exact h2⟩
  have hcV : ∀ (h : PhaseFn), PhaseCalc.Sm h → Continuous fun V => h X V := fun h hh =>
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hsl : ∀ s, PhaseCalc.Sm (pdXV α β (g s)) := fun s => PhaseCalc.SmT.slice hP s
  have hdl : PhaseCalc.Sm (pdXV α β (PhaseCalc.dt g s₀)) := by
    rw [PhaseCalc.pdXV_eq (PhaseCalc.SmT.slice (PhaseCalc.SmT.dts hS s₀) s₀)]
    exact PhaseCalc.Sm.ddLs (PhaseCalc.SmT.slice (PhaseCalc.SmT.dts hS s₀) s₀) _
  have hwb := integrable_bracket_mul k K
  refine PhaseSpace.hasDerivAt_moment (G := fun s V => pdXV α β (g s) X V)
    (G' := fun s V => pdXV α β (PhaseCalc.dt g s) X V) (w := fun V => bracket V ^ k)
    (b := fun V => K * (bracket V ^ (k + 4))⁻¹) one_pos (fun s _ V => ?_)
    (fun s _ => (hcV _ (hsl s)).aestronglyMeasurable) (hcV _ hdl).aestronglyMeasurable hφm hφ
    (fun s hs V => (hbd s hs V).2) hwb ?_
  · have h := PhaseCalc.hasDerivAt_T hP s X V
    rw [← PhaseCalc.dt_eq_T hP] at h
    rw [pdXV_dt_apply hS]
    exact h
  · refine (hwb.const_mul C).mono' ((hcV _ (hsl s₀)).aestronglyMeasurable.mul hφm)
      (ae_of_all _ fun V => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm, ← mul_assoc]
    exact mul_le_mul (hφ V) (hbd s₀ (mem_ball_self one_pos) V).1 (abs_nonneg _)
      ((abs_nonneg _).trans (hφ V))

/-! ### Demonstration: the transport moments of a micro function (3.14) -/

section Demo

open FluidEquations.CompressibleEuler.Implosion

namespace Background

variable (B : Background)

end Background

end Demo

end KineticTheory.Implosion
