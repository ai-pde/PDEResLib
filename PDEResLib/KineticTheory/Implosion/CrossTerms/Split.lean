import PDEResLib.KineticTheory.Implosion.CrossTerms.Moments
import PDEResLib.KineticTheory.Implosion.MicroLinear.MacroForcing
import PDEResLib.KineticTheory.Implosion.Spaces.FMComparable

/-!
# Cross terms: additivity of the `Y^k_η` pairing in the macro forcing

Part of `KineticTheory/Implosion/CrossTerms.lean`. `CrossAux.YkInner_macroForcing_split`:
`⟨P_m[V·∇_X F_M + (2d_M + d̃_M)F_M], g⟩_{Y^k_η} = ⟨P_m[V·∇_X F_M], g⟩ + ⟨P_m[(2d_M + d̃_M)F_M], g⟩`.
The two pieces have finite `Y^k_η` norms: `P_m[V·∇_X F_M] = Σ ∂ⱼcᵢ P_m[VⱼΦᵢ] + Σ cᵢ P_m[V·∇_X Φᵢ]`,
and `P_m G` of a Gaussian symbol `G` is Gaussian (`Dab_projMicro_gauss_le`: the coefficients
`⟨G, Φₗ⟩_V` are differentiated under the integral, `MacroTr.iv_coef_le`); the weighted derivatives
of `cᵢ(W)`, `∂ⱼcᵢ(W)` are square integrable for macro-regular `W`. The Gaussian helpers
(`MacroTr.gauss_local_decay`, `LDX_gauss`, `Dab_mulX_gauss_le`, …) are in
`MicroLinear/MacroTransportGauss.lean`; `CrossAux.YkInner_add` is in
`MicroLinear/PairingSplit.lean`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace CrossAux

open SymCalc PhaseCalc

/-! ### Gaussian-bounded phase functions -/

/-- `h` is smooth and every `D_{a,b}h` is bounded by `K⟨V̊⟩^N M₁^{1/2}` (at fixed `B'`, `s`). -/
def GaussB (B' : Background) (s : ℝ) (h : PhaseFn) : Prop :=
  Sm h ∧ ∀ a b : MI, ∃ K : ℝ, ∃ N : ℕ, ∀ X V,
    |B'.Dab Wt s a b h X V| ≤ K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)

/-- Uniform constants for `|a| + |b| ≤ k`. -/
theorem GaussB.unif {B' : Background} {s : ℝ} {h : PhaseFn} (hh : GaussB Wt B' s h) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ p ∈ miPairs k, ∀ X V,
      |B'.Dab Wt s p.1 p.2 h X V| ≤ K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := by
  choose K N hK using fun p : MI × MI => hh.2 p.1 p.2
  refine ⟨∑ p ∈ miPairs k, |K p|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    ∑ p ∈ miPairs k, N p, fun p hp X V => (hK p X V).trans ?_⟩
  have hj := one_le_bracket (B'.Vring s X V)
  have hM := Real.sqrt_nonneg (B'.M1 s X V)
  have h1 : |K p| ≤ ∑ p ∈ miPairs k, |K p| :=
    Finset.single_le_sum (f := fun p => |K p|) (fun _ _ => abs_nonneg _) hp
  have h2 : bracket (B'.Vring s X V) ^ N p ≤ bracket (B'.Vring s X V) ^ (∑ p ∈ miPairs k, N p) :=
    pow_le_pow_right₀ hj (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hp)
  have h0 : 0 ≤ ∑ p ∈ miPairs k, |K p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc K p * bracket (B'.Vring s X V) ^ N p * √(B'.M1 s X V)
      ≤ |K p| * bracket (B'.Vring s X V) ^ N p * √(B'.M1 s X V) := by
        gcongr; exact le_abs_self _
    _ ≤ _ := by gcongr

/-- Gaussian symbols of order `≲ ⟨V̊⟩ⁿM₁^{1/2}` are Gaussian-bounded. -/
theorem gaussB_of_gsym {m G : Idx → PhaseFn} (hG : GaussSym B Wt m G) {K0 : ℝ} {n : ℕ}
    (hm : ∀ j : Idx, SpAux.Adm B j → ∀ X V, m j X V ≤ K0 * jv j X V ^ n * √(j.1.M1 j.2 X V))
    {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) : GaussB Wt B' s (G (B', s)) := by
  refine ⟨hG.smooth (B', s) ⟨hB', hs⟩, fun a b => ?_⟩
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le hG a b
  refine ⟨C * K0, b.abs + 2 * a.abs + n, fun X V => (h B' hB' s hs X V).trans ?_⟩
  have := hm (B', s) ⟨hB', hs⟩ X V
  simp only [jv, vr] at this
  calc C * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs) * m (B', s) X V
      ≤ C * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs) *
          (K0 * bracket (B'.Vring s X V) ^ n * √(B'.M1 s X V)) := by
        have := bracket_pos (B'.Vring s X V); gcongr
    _ = _ := by rw [pow_add]; ring

private theorem gauss_basis_product_bound {m G : Idx → PhaseFn} (hG : GaussSym B Wt m G)
    {K0 : ℝ} (hK0 : 0 ≤ K0) {n : ℕ}
    (hm : ∀ j : Idx, SpAux.Adm B j → ∀ X V, m j X V ≤ K0 * jv j X V ^ n * √(j.1.M1 j.2 X V))
    {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    (l : Fin 5) (a : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X V,
      |B'.Dab Wt s a 0 (fun Y W => G (B', s) Y W * B'.basis l s Y W) X V| ≤
        K * bracket (B'.Vring s X V) ^ (2 * (a.abs + n + 2)) * B'.M1 s X V := by
  have hadm : SpAux.Adm B (B', s) := ⟨hB', hs⟩
  have hprod : GaussSym B Wt
      (fun j X V => m j X V * (jv j X V ^ 2 * √(j.1.M1 j.2 X V)))
      (fun j Y W => G j Y W * j.1.basis l j.2 Y W) := hG.mul (gsym_basis B Wt l)
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le hprod a 0
  refine ⟨C * K0, by positivity, fun X V => (h B' hB' s hs X V).trans ?_⟩
  have hmX := hm (B', s) hadm X V
  simp only [jv, vr] at hmX ⊢
  have hj := one_le_bracket (B'.Vring s X V)
  have hM := B'.M1_pos s X V
  have hq : √(B'.M1 s X V) * √(B'.M1 s X V) = B'.M1 s X V := Real.mul_self_sqrt hM.le
  calc C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs) * (m (B', s) X V *
        (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V)))
      ≤ C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs) * ((K0 *
          bracket (B'.Vring s X V) ^ n * √(B'.M1 s X V)) *
            (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V))) := by gcongr
    _ = C * K0 * bracket (B'.Vring s X V) ^ (2 * a.abs + n + 2) *
          (√(B'.M1 s X V) * √(B'.M1 s X V)) := by rw [FMAux.miabs_zero]; ring
    _ = C * K0 * bracket (B'.Vring s X V) ^ (2 * a.abs + n + 2) * B'.M1 s X V := by rw [hq]
    _ ≤ _ := by
        gcongr
        omega

/-- **`P_m` of a Gaussian symbol is Gaussian-bounded**: the coefficients `⟨G, Φₗ⟩_V` have bounded
weighted derivatives (`iv_gauss_deriv_le`). -/
theorem gaussB_projMicro {m G : Idx → PhaseFn} (hG : GaussSym B Wt m G) {K0 : ℝ} (hK0 : 0 ≤ K0)
    {n : ℕ}
    (hm : ∀ j : Idx, SpAux.Adm B j → ∀ X V, m j X V ≤ K0 * jv j X V ^ n * √(j.1.M1 j.2 X V))
    {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) :
    GaussB Wt B' s (B'.projMicro s (G (B', s))) := by
  have hadm : SpAux.Adm B (B', s) := ⟨hB', hs⟩
  set g0 := G (B', s)
  have hg0 : Sm g0 := hG.smooth _ hadm
  have hbd := gauss_basis_product_bound B Wt hG hK0 hm hB' hs
  have hL : ∀ l : Fin 5, FMAux.LDX (fun Y W => g0 Y W * B'.basis l s Y W) := fun l =>
    MacroTr.LDX_gauss Wt B' s (hg0.mul (FMAux.sm_basis B' l s)) fun a => by
      obtain ⟨K, -, h⟩ := hbd l a; exact ⟨K, _, h⟩
  set w : Fin 5 → Vel 3 → ℝ := fun l => FMAux.Iv (fun Y W => g0 Y W * B'.basis l s Y W)
  have hw : ∀ l, ContDiff ℝ ∞ (w l) := fun l => (hL l).contDiff
  choose Kw hKw0 hKw using hbd
  set Iμ : ℕ → ℝ := fun N => (∫⁻ u : Vel 3, ENNReal.ofReal (bracket u ^ (2 * N) * mu u)).toReal
  have hwb : ∀ l (t : List (Fin 3)) X, |Wt.φ X ^ t.length * dXL t (w l) X| ≤
      Kw l (cnt t) * Iμ ((cnt t).abs + n + 2) := fun l t X =>
    MacroTr.iv_coef_le Wt B' s (hL l) t (hKw0 l (cnt t)) X (hKw l (cnt t) X)
  -- `P_m g₀ = g₀ − Σₗ wₗ Φₗ`
  have hP : B'.projMicro s g0 = g0 + (-1 : ℝ) • fun X V => ∑ l, mulX (w l) (B'.basis l s) X V := by
    funext X V
    simp only [projMicro, projMacro, pairV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulX, w,
      FMAux.Iv]
    ring
  have hS : ∀ l, Sm (mulX (w l) (B'.basis l s)) := fun l =>
    (FMAux.sm_basis B' l s).mulX (hw l)
  have hSum : Sm (fun X V => ∑ l, mulX (w l) (B'.basis l s) X V) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ l, mulX (w l) (B'.basis l s) q.1 q.2) :=
      ContDiff.sum fun l _ => hS l
    exact this
  refine ⟨by rw [hP]; exact hg0.add (hSum.smul _), fun a b => ?_⟩
  obtain ⟨K1, N1, h1⟩ := (gaussB_of_gsym B Wt hG hm hB' hs).2 a b
  -- every basis element has the same bound
  have hball : ∀ l : Fin 5, ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ p ∈ miPairs (a.abs + b.abs), ∀ X V,
      |B'.Dab Wt s p.1 p.2 (B'.basis l s) X V| ≤
        K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := fun l =>
    GaussB.unif Wt (gaussB_of_gsym B Wt (gsym_basis B Wt l) (K0 := 1) (n := 2)
      (fun j _ X V => by rw [one_mul]) hB' hs) _
  choose KB hKB0 NB hB using hball
  set Ew : Fin 5 → ℝ := fun l => ∑ j ∈ Finset.range (a.abs + 1), ∑ r : Fin j → Fin 3,
    (Kw l (cnt (List.ofFn r)) * Iμ ((cnt (List.ofFn r)).abs + n + 2)) ^ 2
  have hEw : ∀ l X, FMAux.En Wt a.abs (w l) X ≤ Ew l := fun l X =>
    MacroTr.En_le_of_bdd Wt a.abs X (fun t => Kw l (cnt t) * Iμ ((cnt t).abs + n + 2))
      (fun t => hwb l t X)
  set N := N1 + ∑ l, NB l
  set K := |K1| + ∑ l, (1 + 2 ^ a.abs) * KB l * √(Ew l)
  refine ⟨K, N, fun X V => ?_⟩
  have hj := one_le_bracket (B'.Vring s X V)
  have hM := Real.sqrt_nonneg (B'.M1 s X V)
  set J := bracket (B'.Vring s X V)
  rw [hP]
  simp only [Dab, pdXV_add hg0 (hSum.smul _), pdXV_smul hSum, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have e2 : Wt.φ X ^ a.abs * B'.Cs s X ^ b.abs * (-1 * pdXV a b
      (fun X V => ∑ l, mulX (w l) (B'.basis l s) X V) X V) =
      -∑ l, B'.Dab Wt s a b (mulX (w l) (B'.basis l s)) X V := by
    rw [← FMAux.Dab_finsum B' Wt s Finset.univ hS a b X V]; simp only [Dab]; ring
  rw [mul_add, e2]
  have hl : ∀ l, |B'.Dab Wt s a b (mulX (w l) (B'.basis l s)) X V| ≤
      (1 + 2 ^ a.abs) * KB l * √(Ew l) * J ^ N * √(B'.M1 s X V) := by
    intro l
    refine (MacroTr.Dab_mulX_gauss_le Wt B' s (hw l) (FMAux.sm_basis B' l s) a b X
      (fun p hp => hB l p hp X) V).trans ?_
    have hNl : NB l ≤ N := (Finset.single_le_sum (f := NB) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    have hE' := Real.sqrt_le_sqrt (hEw l X)
    have hJN : J ^ NB l ≤ J ^ N := pow_le_pow_right₀ hj hNl
    have hJ0 : 0 ≤ J ^ NB l := by positivity
    have hc0 : 0 ≤ (1 + 2 ^ a.abs) * KB l := by have := hKB0 l; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hE' hc0)
      hJN hJ0 (by positivity)) hM
  have h1' : |Wt.φ X ^ a.abs * B'.Cs s X ^ b.abs * pdXV a b g0 X V| ≤
      |K1| * J ^ N * √(B'.M1 s X V) := by
    refine (h1 X V).trans ?_
    have hJN1 : J ^ N1 ≤ J ^ N := pow_le_pow_right₀ hj (Nat.le_add_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hJN1 (by positivity)
      (abs_nonneg _)) hM
  calc |Wt.φ X ^ a.abs * B'.Cs s X ^ b.abs * pdXV a b g0 X V +
        -∑ l, B'.Dab Wt s a b (mulX (w l) (B'.basis l s)) X V|
      ≤ |K1| * J ^ N * √(B'.M1 s X V) +
          ∑ l, (1 + 2 ^ a.abs) * KB l * √(Ew l) * J ^ N * √(B'.M1 s X V) := by
        refine (abs_add_le _ _).trans (add_le_add h1' ?_)
        rw [abs_neg]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hl l)
    _ = K * J ^ N * √(B'.M1 s X V) := by simp only [K, Finset.sum_mul, add_mul]

/-! ### Square integrability of the weighted derivatives of the coefficients -/

/-- `u` has `⟨X⟩^{η/2+j} Dʲu ∈ L²` for all `j`. -/
def ScalarReg (η : ℝ) (u : Vel 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ j : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * j) *
    ‖iteratedFDeriv ℝ j u X‖ ^ 2) < ⊤

/-- Each scalar component of a regular macro field satisfies the scalar weighted regularity
estimates. -/
theorem scalarReg_wc {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) (i : Fin 5) :
    ScalarReg η (FMAux.wc W i) := by
  refine ⟨FMAux.contDiff_wc hW.1 i, fun j => ?_⟩
  have hfin : ∫⁻ X, ENNReal.ofReal (‖FMAux.fmL i‖ ^ 2) * ENNReal.ofReal
      (bracket X ^ (η + 2 * j) * ‖iteratedFDeriv ℝ j W X‖ ^ 2) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hW.2 j)
  refine lt_of_le_of_lt (lintegral_mono fun X => ?_) hfin
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : FMAux.wc W i = FMAux.fmL i ∘ W := rfl
  have h := (FMAux.fmL i).norm_iteratedFDeriv_comp_left (hW.1.contDiffAt) (n := j)
    (by exact_mod_cast le_top) (x := X)
  rw [e]
  have hJ := Real.rpow_nonneg (bracket_pos X).le (η + 2 * j)
  calc bracket X ^ (η + 2 * j) * ‖iteratedFDeriv ℝ j (FMAux.fmL i ∘ W) X‖ ^ 2
      ≤ bracket X ^ (η + 2 * j) * (‖FMAux.fmL i‖ * ‖iteratedFDeriv ℝ j W X‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- `∫ ⟨X⟩^η (φ₁^j ∂^l u)² < ∞` for `|l| ≥ j`. -/
theorem lintegral_dXL_sq_lt_top {η : ℝ} {u : Vel 3 → ℝ} (hu : ScalarReg η u) {j : ℕ}
    (l : List (Fin 3)) (hl : j ≤ l.length) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ j * dXL l u X) ^ 2) < ⊤ := by
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  set C := max Cφ 0
  have hfin : ∫⁻ X, ENNReal.ofReal (C ^ (2 * j)) * ENNReal.ofReal
      (bracket X ^ (η + 2 * (l.length : ℝ)) * ‖iteratedFDeriv ℝ l.length u X‖ ^ 2) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.2 l.length)
  refine lt_of_le_of_lt (lintegral_mono fun X => ?_) hfin
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ1 := one_le_bracket X
  have hJ := bracket_pos X
  have hφX : Wt.φ X ≤ C * bracket X := (hφ X).2.1.trans (by gcongr; exact le_max_left _ _)
  have hφ0 := (phi_pos Wt X).le
  have hd := abs_dXL_le hu.1 l X
  have e1 : bracket X ^ (η + 2 * (l.length : ℝ)) = bracket X ^ η * bracket X ^ (2 * l.length) := by
    rw [Real.rpow_add hJ, ← Real.rpow_natCast]; congr 2; push_cast; ring
  rw [e1, mul_pow, ← pow_mul]
  have h2 : Wt.φ X ^ (j * 2) ≤ C ^ (2 * j) * bracket X ^ (2 * l.length) := by
    calc Wt.φ X ^ (j * 2) ≤ (C * bracket X) ^ (j * 2) := pow_le_pow_left₀ hφ0 hφX _
      _ = C ^ (2 * j) * bracket X ^ (2 * j) := by rw [mul_pow, mul_comm j 2]
      _ ≤ C ^ (2 * j) * bracket X ^ (2 * l.length) := by gcongr
  have h3 : dXL l u X ^ 2 ≤ ‖iteratedFDeriv ℝ l.length u X‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hη := Real.rpow_nonneg hJ.le η
  calc bracket X ^ η * (Wt.φ X ^ (j * 2) * dXL l u X ^ 2)
      ≤ bracket X ^ η * ((C ^ (2 * j) * bracket X ^ (2 * l.length)) *
          ‖iteratedFDeriv ℝ l.length u X‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- If `ScalarReg η u`, then `∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m (dXL extra u)
X)` is finite. -/
theorem lintegral_En_lt_top {η : ℝ} {u : Vel 3 → ℝ} (hu : ScalarReg η u) (m : ℕ)
    (extra : List (Fin 3)) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m (dXL extra u) X) < ⊤ := by
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m (dXL extra u) X) =
      ∑ j ∈ Finset.range (m + 1), ∑ r : Fin j → Fin 3,
        ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ j * dXL (List.ofFn r ++ extra) u X) ^ 2) := by
    intro X
    have hη := Real.rpow_nonneg (bracket_pos X).le η
    rw [FMAux.En, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [dXL, List.foldr_append]
  simp_rw [hpt]
  have hm : ∀ j (r : Fin j → Fin 3), Measurable fun X => ENNReal.ofReal (bracket X ^ η *
      (Wt.φ X ^ j * dXL (List.ofFn r ++ extra) u X) ^ 2) := fun j r =>
    ENNReal.measurable_ofReal.comp (((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow j).mul (contDiff_dXL hu.1 _).continuous).pow 2))).measurable
  rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun r _ => hm j r]
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  rw [lintegral_finsetSum _ fun r _ => hm j r]
  exact ENNReal.sum_lt_top.2 fun r _ => lintegral_dXL_sq_lt_top Wt hu _ (by simp)

/-- **Finite `Y_η` norms** of `D_{a,b} Σₜ wₜ Hₜ` for Gaussian-bounded `Hₜ` and coefficients with
`∫ ⟨X⟩^η E_m(wₜ) < ∞`. -/
theorem yfin_of_sum (B' : Background) (s : ℝ) {η : ℝ} {ι : Type*} [Fintype ι] (w : ι → Vel 3 → ℝ)
    (H : ι → PhaseFn) (hw : ∀ t, ContDiff ℝ ∞ (w t)) (hH : ∀ t, GaussB Wt B' s (H t))
    (a b : MI) (hE : ∀ t, ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt a.abs (w t) X) < ⊤) :
    YNormSq η (B'.Dab Wt s a b (fun X V => ∑ t, mulX (w t) (H t) X V)) < ⊤ := by
  choose K hK0 N hK using fun t => GaussB.unif Wt (hH t) (a.abs + b.abs)
  set M := ∑ t, N t
  set A : ι → ℝ := fun t => (1 + 2 ^ a.abs) * K t
  have hS : ∀ t, Sm (mulX (w t) (H t)) := fun t => (hH t).1.mulX (hw t)
  have hpt : ∀ X V, |B'.Dab Wt s a b (fun X V => ∑ t, mulX (w t) (H t) X V) X V| ≤
      ∑ t, A t * √(FMAux.En Wt a.abs (w t) X) *
        (bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V)) := by
    intro X V
    rw [FMAux.Dab_finsum B' Wt s Finset.univ hS a b X V]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    refine (MacroTr.Dab_mulX_gauss_le Wt B' s (hw t) (hH t).1 a b X (fun p hp => hK t p hp X)
      V).trans ?_
    have hj := one_le_bracket (B'.Vring s X V)
    have hNt : N t ≤ M := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
    have := pow_le_pow_right₀ hj hNt
    have hc : 0 ≤ (1 + 2 ^ a.abs) * K t * √(FMAux.En Wt a.abs (w t) X) := by
      have := hK0 t; positivity
    calc (1 + 2 ^ a.abs) * K t * √(FMAux.En Wt a.abs (w t) X) *
          bracket (B'.Vring s X V) ^ N t * √(B'.M1 s X V)
        ≤ (1 + 2 ^ a.abs) * K t * √(FMAux.En Wt a.abs (w t) X) *
          bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V) := by gcongr
      _ = _ := by simp only [A]; ring
  -- square and integrate
  set Iμ := ∫⁻ u : Vel 3, ENNReal.ofReal (bracket u ^ (2 * M) * mu u)
  have hIμ : Iμ < ⊤ := FMAux.lintegral_bracket_pow_mu_lt_top M
  have hsq : ∀ X V, B'.Dab Wt s a b (fun X V => ∑ t, mulX (w t) (H t) X V) X V ^ 2 ≤
      ((Fintype.card ι : ℝ) * ∑ t, A t ^ 2 * FMAux.En Wt a.abs (w t) X) *
        (bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V)) ^ 2 := by
    intro X V
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt X V) 2
    rw [sq_abs, ← Finset.sum_mul, mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun t => A t * √(FMAux.En Wt a.abs (w t) X))
    simp only [Finset.card_univ, mul_pow,
      Real.sq_sqrt (FMAux.En_nonneg Wt _ _ X)] at h2
    exact h2
  have hmE : ∀ t, Measurable fun X => ENNReal.ofReal (bracket X ^ η * FMAux.En Wt a.abs (w t) X) :=
    fun t => ENNReal.measurable_ofReal.comp (((contDiff_bracket_rpow η).continuous.mul
      (FMAux.continuous_En Wt _ (hw t))).measurable)
  calc YNormSq η (B'.Dab Wt s a b (fun X V => ∑ t, mulX (w t) (H t) X V))
      ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal
          ((Fintype.card ι : ℝ) * ∑ t, A t ^ 2 * FMAux.En Wt a.abs (w t) X) * Iμ) := by
        unfold YNormSq
        refine lintegral_mono fun X => ?_
        gcongr
        rw [show Iμ = ∫⁻ V, ENNReal.ofReal ((bracket (B'.Vring s X V) ^ M * √(B'.M1 s X V)) ^ 2)
          from (FMAux.lintegral_Vring_sqrtM1 B' s X M).symm,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun V => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg
          fun t _ => mul_nonneg (sq_nonneg _) (FMAux.En_nonneg Wt _ _ X)))]
        exact ENNReal.ofReal_le_ofReal (hsq X V)
    _ = ∫⁻ X, ∑ t, ENNReal.ofReal ((Fintype.card ι : ℝ) * A t ^ 2) *
          ENNReal.ofReal (bracket X ^ η * FMAux.En Wt a.abs (w t) X) * Iμ := by
        refine lintegral_congr fun X => ?_
        have hJ := Real.rpow_nonneg (bracket_pos X).le η
        have hE0 := fun t => FMAux.En_nonneg Wt a.abs (w t) X
        rw [← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_mul hJ, Finset.mul_sum,
          Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ => by have := hE0 t; positivity]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ∑ t, ENNReal.ofReal ((Fintype.card ι : ℝ) * A t ^ 2) *
          (∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt a.abs (w t) X)) * Iμ := by
        rw [lintegral_finsetSum _ fun t _ => ((hmE t).const_mul _).mul_const _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [lintegral_mul_const _ ((hmE t).const_mul _), lintegral_const_mul _ (hmE t)]
    _ < ⊤ := ENNReal.sum_lt_top.2 fun t _ => ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE t)) hIμ

/-! ### The pieces of the macro forcing -/

/-- The Gaussian kernels `V·∇_XΦᵢ` (`t = (none, i)`) and `VₖΦᵢ` (`t = (some k, i)`). -/
def Gf (t : Option (Fin 3) × Fin 5) : Idx → PhaseFn := fun j =>
  t.1.elim (freeTransport (j.1.basis t.2 j.2)) fun k => mulV k (j.1.basis t.2 j.2)

/-- The family `Gf t` has a Gaussian symbol majorant bounded on admissible indices by a fixed
multiple of the fifth power of the velocity bracket times the square root of the Maxwellian. -/
theorem gsym_Gf (t : Option (Fin 3) × Fin 5) : ∃ (m : Idx → PhaseFn) (K0 : ℝ), 0 ≤ K0 ∧
    GaussSym B Wt m (Gf t) ∧
    ∀ j : Idx, SpAux.Adm B j → ∀ X V, m j X V ≤ K0 * jv j X V ^ 5 * √(j.1.M1 j.2 X V) := by
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  obtain ⟨o, i⟩ := t
  cases o with
  | none =>
    refine ⟨_, cφ⁻¹ * Kc, by positivity, MacroTr.gsym_FTPhi B Wt i, fun j hj X V => ?_⟩
    have hCs := (hb j.1 hj.1 j.2 X).2 hj.2
    have hφ' : (Wt.φ X)⁻¹ ≤ cφ⁻¹ :=
      inv_anti₀ hcφ ((le_mul_of_one_le_right hcφ.le (one_le_bracket X)).trans (hφ X).1)
    have := Cs_pos' j X; have := jv_pos j X V; have := phi_pos Wt X
    have hM := Real.sqrt_nonneg (j.1.M1 j.2 X V)
    calc (Wt.φ X)⁻¹ * j.1.Cs j.2 X * jv j X V ^ 5 * √(j.1.M1 j.2 X V)
        ≤ cφ⁻¹ * Kc * jv j X V ^ 5 * √(j.1.M1 j.2 X V) := by gcongr
      _ = _ := rfl
  | some k =>
    refine ⟨_, Kc, hKc.le, gsym_VPhi B Wt i k, fun j hj X V => ?_⟩
    have hCs := (hb j.1 hj.1 j.2 X).2 hj.2
    have := Cs_pos' j X; have hj1 := one_le_jv j X V
    have hM := Real.sqrt_nonneg (j.1.M1 j.2 X V)
    calc j.1.Cs j.2 X * jv j X V ^ 3 * √(j.1.M1 j.2 X V)
        ≤ Kc * jv j X V ^ 5 * √(j.1.M1 j.2 X V) := by
          gcongr
          norm_num

/-- `Gₜ Φₗ` is integrable in `V` (and `∫ Gₜ Φₗ dV` is smooth). -/
theorem ldx_gsym_basis {m G : Idx → PhaseFn} (hG : GaussSym B Wt m G) {K0 : ℝ} (_hK0 : 0 ≤ K0)
    {n : ℕ}
    (hm : ∀ j : Idx, SpAux.Adm B j → ∀ X V, m j X V ≤ K0 * jv j X V ^ n * √(j.1.M1 j.2 X V))
    {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (l : Fin 5) :
    FMAux.LDX (fun Y W => G (B', s) Y W * B'.basis l s Y W) := by
  have hadm : SpAux.Adm B (B', s) := ⟨hB', hs⟩
  refine MacroTr.LDX_gauss Wt B' s ((hG.smooth _ hadm).mul (FMAux.sm_basis B' l s)) fun a => ?_
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (hG.mul (gsym_basis B Wt l)) a 0
  refine ⟨C * K0, MI.abs 0 + 2 * a.abs + n + 2, fun X V => (h B' hB' s hs X V).trans ?_⟩
  have hmX := hm (B', s) hadm X V
  simp only [jv, vr] at hmX ⊢
  have hM := B'.M1_pos s X V
  have hq : √(B'.M1 s X V) * √(B'.M1 s X V) = B'.M1 s X V := Real.mul_self_sqrt hM.le
  have hj := bracket_pos (B'.Vring s X V)
  calc C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs) * (m (B', s) X V *
        (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V)))
      ≤ C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs) * ((K0 *
          bracket (B'.Vring s X V) ^ n * √(B'.M1 s X V)) *
            (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V))) := by gcongr
    _ = C * K0 * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs + n + 2) *
          (√(B'.M1 s X V) * √(B'.M1 s X V)) := by rw [pow_add, pow_add, pow_add]; ring
    _ = _ := by rw [hq]

/-- `P_m` commutes with multiplication by functions of `X`, and is additive on summands whose
products with the `Φₗ` are integrable. -/
theorem projMicro_sum_mulX (B' : Background) (s : ℝ) {ι : Type*} [Fintype ι]
    (w : ι → Vel 3 → ℝ) (G : ι → PhaseFn)
    (hG : ∀ t l X, Integrable fun V => G t X V * B'.basis l s X V) (X V : Vel 3) :
    B'.projMicro s (fun X V => ∑ t, w t X * G t X V) X V =
      ∑ t, mulX (w t) (B'.projMicro s (G t)) X V := by
  have hp : ∀ l, pairV (fun V => ∑ t, w t X * G t X V) (B'.basis l s X) =
      ∑ t, w t X * pairV (G t X) (B'.basis l s X) := by
    intro l
    unfold pairV
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun t _ => ((hG t l X).const_mul (w t X)).congr
      (Filter.Eventually.of_forall fun V => by ring)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
  simp only [projMicro, projMacro, hp, mulX, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l t => w t X * pairV (G t X) (B'.basis l s X) *
    B'.basis l s X V)]
  congr 1
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring

/-- `V·∇_X F_M(W) = Σ_{(o, i)} ∂^o cᵢ · Gₒᵢ`. -/
theorem ft_FM_eq (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W)
    (X V : Vel 3) :
    freeTransport (B'.FM s W) X V = ∑ t : Option (Fin 3) × Fin 5,
      dXL t.1.toList (FMAux.wc W t.2) X * Gf t (B', s) X V :=
  MacroTr.ft_FM_eq B' s hW X V

/-! ### The split -/

/-- **Linearity of the pairing.** `⟨P_m[V·∇_X F_M + (2d_M + d̃_M)F_M], g⟩_{Y^k_η} =
⟨P_m[V·∇_X F_M], g⟩_{Y^k_η} + ⟨P_m[(2d_M + d̃_M)F_M], g⟩_{Y^k_η}`. The additivity of `P_m` uses
the Gaussian decay of `Φᵢ`; the additivity of the pairing uses that both pieces have finite
`Y_η` norms of all `D_{a,b}` (`yfin_of_sum`: `P_m[V·∇_X F_M] = Σ ∂^o cᵢ P_m Gₒᵢ` with Gaussian
`P_m Gₒᵢ` (`gaussB_projMicro`), and `P_m[(2d_M + d̃_M)F_M] = Σ cᵢ Ψᵢ`). -/
theorem YkInner_macroForcing_split (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    (ν : ℝ) (k : ℕ) {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) {g : PhaseFn}
    (hg : IsPhaseRegular η g) :
    B'.YkInner Wt s ν k η (B'.macroForcing s (B'.FM s W)) g =
      B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s W))) g +
        B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) g := by
  have hB' : B'.Sibling B' := ⟨rfl, rfl⟩
  choose m K0 hK0 hGs hm using gsym_Gf B' Wt
  set w : Option (Fin 3) × Fin 5 → Vel 3 → ℝ := fun t => dXL t.1.toList (FMAux.wc W t.2)
  have hw : ∀ t, ContDiff ℝ ∞ (w t) := fun t => contDiff_dXL (FMAux.contDiff_wc hW.1 _) _
  set G : Option (Fin 3) × Fin 5 → PhaseFn := fun t => Gf t (B', s)
  have hGL : ∀ t l X, Integrable fun V => G t X V * B'.basis l s X V := fun t l X =>
    (ldx_gsym_basis B' Wt (hGs t) (hK0 t) (hm t) hB' hs l).integrable X
  set H : Option (Fin 3) × Fin 5 → PhaseFn := fun t => B'.projMicro s (G t)
  have hH : ∀ t, GaussB Wt B' s (H t) := fun t =>
    gaussB_projMicro B' Wt (hGs t) (hK0 t) (hm t) hB' hs
  -- the transport piece
  have hA : B'.projMicro s (freeTransport (B'.FM s W)) =
      fun X V => ∑ t, mulX (w t) (H t) X V := by
    funext X V
    have e : freeTransport (B'.FM s W) = fun X V => ∑ t, w t X * G t X V :=
      funext fun X => funext fun V => ft_FM_eq B' s hW.1 X V
    rw [e]
    exact projMicro_sum_mulX B' s w G hGL X V
  -- the `d_M` piece
  set Ψ : Fin 5 → PhaseFn := fun i => B'.ddMicro s i
  have hΨ : ∀ i, GaussB Wt B' s (Ψ i) := by
    intro i
    refine ⟨B'.sm_ddMicro s i, fun a b => ?_⟩
    obtain ⟨K, hK⟩ := B'.deriv_ddMicro_le Wt i a b
    obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B'
    refine ⟨|K| * Kc, b.abs + 2 * a.abs + 5, fun X V => (hK B' hB' s hs X V).trans ?_⟩
    have hCs := (hb B' hB' s X).2 hs
    have hJ := one_le_bracket X
    have hC := B'.Cs_pos s X
    have hq : B'.Cs s X * (bracket X)⁻¹ ≤ Kc :=
      (mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀ hJ)).trans hCs
    have := bracket_pos (B'.Vring s X V)
    have hM := Real.sqrt_nonneg (B'.M1 s X V)
    calc K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs + 5) *
          √(B'.M1 s X V)
        ≤ |K| * Kc * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs + 5) * √(B'.M1 s X V) := by
          gcongr
          · exact le_abs_self _
    _ = _ := rfl
  have hD : (B'.projMicro s fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) =
      fun X V => ∑ i, mulX (FMAux.wc W i) (Ψ i) X V := by
    funext X V
    rw [B'.projMicro_dd_FM_eq s W X V]
    rfl
  -- `P_m` is additive here
  have hmf : B'.macroForcing s (B'.FM s W) = fun X V =>
      B'.projMicro s (freeTransport (B'.FM s W)) X V +
        B'.projMicro s (fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V := by
    funext X V
    have iA : ∀ l, Integrable fun V => freeTransport (B'.FM s W) X V * B'.basis l s X V := by
      intro l
      refine (integrable_finsetSum Finset.univ fun t _ => (hGL t l X).const_mul (w t X)).congr
        (Filter.Eventually.of_forall fun V => ?_)
      simp only [ft_FM_eq B' s hW.1 X V, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by simp only [w, G]; ring
    have iD : ∀ l, Integrable fun V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V *
        B'.basis l s X V := by
      intro l
      refine (integrable_finsetSum Finset.univ fun i _ =>
        (B'.integrable_dd_basis_ml s X i l).const_mul (FMAux.wc W i X)).congr
        (Filter.Eventually.of_forall fun V => ?_)
      simp only [B'.FM_eq_sum s W X V, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [FMAux.wc]; ring
    have hp : ∀ l, pairV (fun V => freeTransport (B'.FM s W) X V +
        (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) (B'.basis l s X) =
        pairV (freeTransport (B'.FM s W) X) (B'.basis l s X) +
          pairV (fun V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V)
            (B'.basis l s X) := by
      intro l
      unfold pairV
      rw [← integral_add (iA l) (iD l)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun V => by simp only; ring)
    simp only [macroForcing, projMicro, projMacro, hp]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hSA : Sm (fun X V => ∑ t, mulX (w t) (H t) X V) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ t, mulX (w t) (H t) q.1 q.2) :=
      ContDiff.sum fun t _ => ((hH t).1.mulX (hw t))
    exact this
  have hSD : Sm (fun X V => ∑ i, mulX (FMAux.wc W i) (Ψ i) X V) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ i, mulX (FMAux.wc W i) (Ψ i) q.1 q.2) :=
      ContDiff.sum fun i _ => ((hΨ i).1.mulX (FMAux.contDiff_wc hW.1 i))
    exact this
  rw [hmf, hA, hD]
  refine YkInner_add Wt B' s ν k hSA hSD hg hs (fun p _ => ?_) (fun p _ => ?_)
  · exact yfin_of_sum Wt B' s w H hw hH p.1 p.2 fun t =>
      lintegral_En_lt_top Wt (scalarReg_wc hW t.2) _ _
  · exact yfin_of_sum Wt B' s (fun i => FMAux.wc W i) Ψ (fun i => FMAux.contDiff_wc hW.1 i) hΨ
      p.1 p.2 fun i => by
        have := lintegral_En_lt_top Wt (scalarReg_wc hW i) p.1.abs []
        simpa [dXL] using this

end CrossAux

end Background

end KineticTheory.Implosion

end
