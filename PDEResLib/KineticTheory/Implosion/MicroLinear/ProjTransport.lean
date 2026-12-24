import PDEResLib.KineticTheory.Implosion.MicroLinear.TransportK

/-!
# §6.4: the transport projection term (helpers for Lemma 6.8, (6.14), and Corollary 6.9, (6.18))

For `g = P_m g` phase-regular, `P_M[V·∇_X g] = Σᵢ (Σⱼ ∂ⱼ⟨g, VⱼΦᵢ⟩_V − ⟨g, V·∇_X Φᵢ⟩_V) Φᵢ`
(`pairV_freeTransport_eq`). All the terms of `⟨D_{α,β}P_M[V·∇_X g], D_{α,β}g⟩_V` are moments of
`g` against Gaussian test functions of order `C̄_s` (`VⱼΦᵢ`) or `C̄_s⟨X⟩⁻¹` (`V·∇_XΦᵢ`), estimated
by
`coef_sq_le` / `sq_pairing_macro_le` with `θ = 1/2` and Lemma 6.1 (6.1b), except the top-order term
`Σᵢⱼ φ₁^{|α|}∂^α∂ⱼ⟨g, VⱼΦᵢ⟩ ⟨Φᵢ, D_{α,0}g⟩` when `β = 0`, which carries `|α| + 1` derivatives:
it is integrated by parts in `Xⱼ`, and `∂ⱼ⟨Φᵢ, D_{α,0}g⟩` is of order `|α|` because `g` is micro.
-/

open MeasureTheory Real Set Finset
open PDEResLib (bracket bracket_pos continuous_bracket measurable_ofReal_bracket one_le_bracket)
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace SymCalc

variable (B : Background) (Wt : SpatialWeight)

/-- For every `j X V`, `gX Wt j X V` is nonnegative and `gX Wt j X V` is bounded above by `Wt.φ
X`. -/
theorem gX_adm' : ∀ j X V, 0 ≤ gX Wt j X V ∧ gX Wt j X V ≤ Wt.φ X :=
  fun j X V => ⟨gX_nonneg Wt j X V, gX_le Wt j X V⟩

/-- `gX Wt j X V` is positive. -/
theorem gX_pos (j : Idx) (X V : Vel 3) : 0 < gX Wt j X V := by
  have := phi_pos Wt X; have := jv_pos j X V; simp only [gX]; positivity

/-- `Vⱼ = Ūⱼ + C̄_s V̊ⱼ` is a symbol of order `C̄_s⟨V̊⟩` at the Gaussian scales. -/
theorem gsym_coordV (k : Fin 3) : GaussSym B Wt (fun j X V => j.1.Cs j.2 X * jv j X V)
    (fun _ _ V => V k) := by
  have h1 := (sym_Ubar B Wt (b := gV) (gX_adm' Wt) k).mono
    (m' := fun j X V => j.1.Cs j.2 X * jv j X V) zero_le_one fun j _ X V => by
      rw [one_mul]; exact le_mul_of_one_le_right (Cs_pos' j X).le (one_le_jv j X V)
  have h2 := (sym_Cs B Wt (b := gV) (gX_adm' Wt)).mul (gsym_Vring B Wt k)
  refine (h1.add h2).congr fun j _ X V => ?_
  rw [vr_apply]
  have := Cs_pos' j X
  field_simp
  ring

/-- `VₖΦᵢ` is a symbol of order `C̄_s⟨V̊⟩³M₁^{1/2}` at the Gaussian scales. -/
theorem gsym_VPhi (i : Fin 5) (k : Fin 3) : GaussSym B Wt
    (fun j X V => j.1.Cs j.2 X * jv j X V ^ 3 * √(j.1.M1 j.2 X V))
    (fun j X V => V k * j.1.basis i j.2 X V) :=
  ((gsym_coordV B Wt k).mul (gsym_basis B Wt i)).congr_order fun j _ X V => by ring

/-- `V·∇_XΦᵢ` is a symbol of order `C̄_s φ₁⁻¹⟨V̊⟩⁵M₁^{1/2}` at the Gaussian scales. -/
theorem gsym_freeTransport_basis (i : Fin 5) : GaussSym B Wt
    (fun j X V => j.1.Cs j.2 X * (Wt.φ X)⁻¹ * jv j X V ^ 5 * √(j.1.M1 j.2 X V))
    (fun j => freeTransport (j.1.basis i j.2)) := by
  have hd : ∀ k : Fin 3, GaussSym B Wt
      (fun j X V => j.1.Cs j.2 X * (Wt.φ X)⁻¹ * jv j X V ^ 5 * √(j.1.M1 j.2 X V))
      (fun j X V => V k * pdX k (j.1.basis i j.2) X V) := by
    intro k
    have h := (gsym_coordV B Wt k).mul ((gsym_basis B Wt i).pdX k fun j _ X V => gX_pos Wt j X V)
    refine h.congr_order fun j _ X V => ?_
    have := phi_pos Wt X; have := jv_pos j X V
    simp only [gX]; field_simp
  refine (PhaseSpace.IsSymbol.sum Finset.univ fun k _ => hd k).congr fun j _ X V => ?_
  rw [PhaseCalc.freeTransport_eq_sum]

end SymCalc

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open PhaseCalc FMAux

/-- If `g` is jointly smooth and `G` is jointly smooth, then `pdX k (fun Y W => g Y W * G Y W) X
W` equals `pdX k g X W * G X W + g X W * pdX k G X W`. -/
theorem pdX_mul_ml {g G : PhaseFn} (hg : Sm g) (hG : Sm G) (k : Fin 3) (X W : Vel 3) :
    pdX k (fun Y W => g Y W * G Y W) X W = pdX k g X W * G X W + g X W * pdX k G X W := by
  show fderiv ℝ (fun Y => g Y W * G Y W) X _ = fderiv ℝ (fun Y => g Y W) X _ * G X W +
    g X W * fderiv ℝ (fun Y => G Y W) X _
  have h1 : DifferentiableAt ℝ (fun Y => g Y W) X :=
    ((contDiff_sliceX hg W).differentiable (by simp)) X
  have h2 : DifferentiableAt ℝ (fun Y => G Y W) X :=
    ((contDiff_sliceX hG W).differentiable (by simp)) X
  rw [fderiv_fun_mul h1 h2]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `∂ₖ ∫ g G dV = ∫ (∂ₖ g G + g ∂ₖ G) dV`. -/
theorem dXL_single_Iv {g G : PhaseFn} (hg : Sm g) (hG : Sm G)
    (hL : LDX (fun Y W => g Y W * G Y W)) (k : Fin 3) (X : Vel 3) :
    dXL [k] (Iv fun Y W => g Y W * G Y W) X =
      ∫ W, (pdX k g X W * G X W + g X W * pdX k G X W) := by
  rw [hL.dXL_Iv [k], Iv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show ddL [eX k] (fun Y W => g Y W * G Y W) X W = _
  have hgG : Sm (fun Y W => g Y W * G Y W) := hg.mul hG
  rw [show ddL [eX k] (fun Y W => g Y W * G Y W) = dd (eX k) (fun Y W => g Y W * G Y W) from rfl,
    ← pdX_eq hgG, pdX_mul_ml hg hG]

/-- `fun Y W => W k * B'.basis i s Y W` is jointly smooth. -/
theorem sm_VPhi (B' : Background) (s : ℝ) (i : Fin 5) (k : Fin 3) :
    Sm (fun Y W => W k * B'.basis i s Y W) := by
  have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => p.2 k * B'.basis i s p.1 p.2) :=
    (PhaseSpace.contDiff_coordV k).mul (sm_basis B' i s)
  exact h

/-- `pdX k (fun Y W => W k * B'.basis i s Y W) X W` equals `W k * pdX k (B'.basis i s) X W`. -/
theorem pdX_VPhi (B' : Background) (s : ℝ) (i : Fin 5) (k : Fin 3) (X W : Vel 3) :
    pdX k (fun Y W => W k * B'.basis i s Y W) X W = W k * pdX k (B'.basis i s) X W := by
  have hc : Sm (fun (_ : Vel 3) (W : Vel 3) => W k) := PhaseSpace.contDiff_coordV k
  rw [pdX_mul_ml hc (sm_basis B' i s)]
  have : pdX k (fun (_ : Vel 3) (W : Vel 3) => W k) X W = 0 := by
    show fderiv ℝ (fun _ : Vel 3 => W k) X _ = 0; simp
  rw [this]; ring

/-- **The transport moments**: `⟨V·∇_X g, Φᵢ⟩_V = Σₖ ∂ₖ⟨g, VₖΦᵢ⟩_V − ⟨g, V·∇_X Φᵢ⟩_V`. -/
theorem pairV_freeTransport_eq (B' : Background) (s : ℝ) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (i : Fin 5)
    (hG : ∀ k, LocPoly (fun Y W => W k * B'.basis i s Y W))
    (hR : LocPoly (freeTransport (B'.basis i s))) (X : Vel 3) :
    pairV (freeTransport g X) (B'.basis i s X) =
      ∑ k, dXL [k] (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X -
        Iv (fun Y W => g Y W * freeTransport (B'.basis i s) Y W) X := by
  have hgS : Sm g := hg.1
  have hΦ := sm_basis B' i s
  have hL : ∀ k, LDX (fun Y W => g Y W * (W k * B'.basis i s Y W)) :=
    fun k => LDX_mul hg (sm_VPhi B' s i k) (hG k)
  have hLR : LDX (fun Y W => g Y W * freeTransport (B'.basis i s) Y W) :=
    LDX_mul hg (Background.sm_freeTransport_ml hΦ) hR
  have hint : ∀ k, Integrable (fun W => pdX k g X W * (W k * B'.basis i s X W) +
      g X W * pdX k (fun Y W => W k * B'.basis i s Y W) X W) := by
    intro k
    have h := ((hL k).dd k).integrable X
    have hS : Sm (fun Y W => g Y W * (W k * B'.basis i s Y W)) := hgS.mul (sm_VPhi B' s i k)
    rw [← pdX_eq hS] at h
    refine h.congr (Filter.Eventually.of_forall fun W => ?_)
    exact pdX_mul_ml hgS (sm_VPhi B' s i k) k X W
  simp_rw [dXL_single_Iv hgS (sm_VPhi B' s i _) (hL _)]
  rw [← integral_finsetSum _ fun k _ => hint k, Iv, ← integral_sub
    (integrable_finsetSum _ fun k _ => hint k) (hLR.integrable X), pairV]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [pdX_VPhi, freeTransport_eq_sum, Fin.sum_univ_three]
  ring

/-- **A finite sum of moment terms against `u`** (pointwise in `X`): for terms
`coef_t ψ_t` with `coef_t = φ₁^{|l_t|}∂^{l_t}⟨g, G_t⟩_V`, `|D_{a,0}G_t| ≤ c_t⟨V̊⟩^N M₁^{1/2}`
(`|a| ≤ |l_t| ≤ n`) and `|ψ_t| ≤ d_t⟨V̊⟩^M M₁^{1/2}`, `c_t d_t ≤ K₀`:
`|∫ Σ_t coef_t ψ_t u|² ≤ #S² (2 + 2·4ⁿ) K₀² C̄_s^{−2(γ+3)θ} Iμ_N Iμ_M
(Σ_{|q|≤n} ∫Λ^θ|D_q g|²) ∫Λ^θu²`. -/
theorem sq_terms_le {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (B' : Background) (s : ℝ) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) {ι : Type*} (S : Finset ι) (l : ι → List (Fin 3))
    (G : ι → PhaseFn) (hGs : ∀ t, Sm (G t)) (hGb : ∀ t, LocPoly (G t)) (n N M : ℕ)
    (hl : ∀ t ∈ S, (l t).length ≤ n) (X : Vel 3) (c d : ι → ℝ) (K₀ : ℝ)
    (hcd : ∀ t ∈ S, |c t| * |d t| ≤ K₀)
    (hc : ∀ t ∈ S, ∀ a : MI, a.abs ≤ (l t).length → ∀ W,
      |B'.Dab Wt s a 0 (G t) X W| ≤ c t * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W)))
    (ψ : ι → Vel 3 → ℝ) (hψc : ∀ t, Continuous (ψ t))
    (hψ : ∀ t ∈ S, ∀ W, |ψ t W| ≤ d t * (bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W)))
    (u : Vel 3 → ℝ) (hu : Continuous u) :
    ENNReal.ofReal ((∫ W, ∑ t ∈ S, (Wt.φ X ^ (l t).length *
        dXL (l t) (Iv fun Y W => g Y W * G t Y W) X) * ψ t W * u W) ^ 2) ≤
      ENNReal.ofReal ((S.card : ℝ) ^ 2 * (2 + 2 * 4 ^ n) * K₀ ^ 2 /
          (B'.Cs s X ^ ((Q.γ + 3) * θ)) ^ 2) * gaussMom N * gaussMom M *
        (∑ q ∈ miPairs n, ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)) *
        ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * u W ^ 2) := by
  set coef : ι → ℝ := fun t => Wt.φ X ^ (l t).length *
    dXL (l t) (Iv fun Y W => g Y W * G t Y W) X
  set A := ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * u W ^ 2)
  set SA := ∑ q ∈ miPairs n, ∫⁻ W, ENNReal.ofReal
    (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)
  set Cθ := B'.Cs s X ^ ((Q.γ + 3) * θ)
  have hCθ : 0 < Cθ := Real.rpow_pos_of_pos (B'.Cs_pos s X) _
  have hK0 : ∀ t ∈ S, 0 ≤ K₀ := fun t ht => (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (hcd t ht)
  have hterm : ∀ t ∈ S, ∫⁻ W, ENNReal.ofReal ((coef t * ψ t W) ^ 2 / B'.Lam Q s X W ^ θ) ≤
      ENNReal.ofReal ((2 + 2 * 4 ^ n) * K₀ ^ 2 / Cθ ^ 2) * gaussMom N * gaussMom M * SA := by
    intro t ht
    have hb : ∀ W, |coef t * ψ t W| ≤ (|coef t| * |d t|) *
        (bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W)) := by
      intro W
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hψ t ht W).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (pow_nonneg (bracket_pos _).le _) (Real.sqrt_nonneg _))
    refine (B'.lintegral_sq_div_lam_le Q hθ s X M hb).trans ?_
    have hc2 := coef_sq_le Q Wt hθ B' s hg (hGs t) (hGb t) (l t) X N (c := c t)
      (fun a ha W => hc t ht a ha W)
    have hS : ∑ q ∈ miPairs (l t).length, ∫⁻ W, ENNReal.ofReal
        (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2) ≤ SA :=
      Finset.sum_le_sum_of_subset (miPairs_mono (hl t ht))
    have hreal : (|coef t| * |d t|) ^ 2 / Cθ = coef t ^ 2 * (d t ^ 2 / Cθ) := by
      rw [mul_pow, sq_abs, sq_abs]; ring
    rw [hreal, ENNReal.ofReal_mul (sq_nonneg _)]
    calc ENNReal.ofReal (coef t ^ 2) * ENNReal.ofReal (d t ^ 2 / Cθ) * gaussMom M
        ≤ (ENNReal.ofReal ((2 + 2 * 4 ^ (l t).length) * (c t ^ 2 / Cθ)) * gaussMom N * SA) *
            ENNReal.ofReal (d t ^ 2 / Cθ) * gaussMom M := by
          gcongr; exact hc2.trans (by gcongr)
      _ = ENNReal.ofReal ((2 + 2 * 4 ^ (l t).length) * (c t ^ 2 / Cθ) * (d t ^ 2 / Cθ)) *
            gaussMom N * gaussMom M * SA := by
          rw [ENNReal.ofReal_mul (by positivity) (q := d t ^ 2 / Cθ)]; ring
      _ ≤ _ := by
          gcongr
          have h4 : (2 + 2 * 4 ^ (l t).length : ℝ) ≤ 2 + 2 * 4 ^ n := by
            gcongr; · norm_num
            · exact hl t ht
          have hcd2 : c t ^ 2 * d t ^ 2 ≤ K₀ ^ 2 := by
            rw [← sq_abs (c t), ← sq_abs (d t), ← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hcd t ht) 2
          calc (2 + 2 * 4 ^ (l t).length) * (c t ^ 2 / Cθ) * (d t ^ 2 / Cθ)
              = (2 + 2 * 4 ^ (l t).length) * (c t ^ 2 * d t ^ 2) / Cθ ^ 2 := by ring
            _ ≤ (2 + 2 * 4 ^ n) * K₀ ^ 2 / Cθ ^ 2 := by gcongr
  have e : ∫ W, ∑ t ∈ S, (Wt.φ X ^ (l t).length *
      dXL (l t) (Iv fun Y W => g Y W * G t Y W) X) * ψ t W * u W =
      ∫ W, ∑ t ∈ S, u W * (coef t * ψ t W) :=
    integral_congr_ae (Filter.Eventually.of_forall fun W =>
      Finset.sum_congr rfl fun t _ => by simp only [coef]; ring)
  rw [e]
  refine (B'.sq_integral_sum_le_lam Q S θ s X (fun _ => hu)
    (fun t => continuous_const.mul (hψc t))).trans ?_
  calc (S.card : ℝ≥0∞) * ∑ t ∈ S, A * ∫⁻ W, ENNReal.ofReal ((coef t * ψ t W) ^ 2 /
        B'.Lam Q s X W ^ θ)
      ≤ (S.card : ℝ≥0∞) * ∑ _t ∈ S, A * (ENNReal.ofReal ((2 + 2 * 4 ^ n) * K₀ ^ 2 / Cθ ^ 2) *
          gaussMom N * gaussMom M * SA) := by
        gcongr with t ht; exact hterm t ht
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [show ((S.card : ℝ) ^ 2 * (2 + 2 * 4 ^ n) * K₀ ^ 2 / Cθ ^ 2) =
          (S.card : ℝ) ^ 2 * ((2 + 2 * 4 ^ n) * K₀ ^ 2 / Cθ ^ 2) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        ring

open SymCalc in
/-- Derivatives of a velocity coordinate times a basis mode admit a Gaussian bound with polynomial
exponent `2 * a.abs + 3`, uniformly over sibling backgrounds and nonnegative times. -/
theorem VPhi_gauss (i : Fin 5) (k : Fin 3) (a : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X W, |B'.Dab Wt s a 0 (fun Y W => W k * B'.basis i s Y W) X W| ≤
      K * B'.Cs s X * (bracket (B'.Vring s X W) ^ (2 * a.abs + 3) * √(B'.M1 s X W)) := by
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (gsym_VPhi B Wt i k) a 0
  refine ⟨C, hC, fun B' hB' s hs X W => (h B' hB' s hs X W).trans (le_of_eq ?_)⟩
  simp only [jv, vr, FMAux.miabs_zero, zero_add]
  ring

open SymCalc in
/-- The transformed coefficient family satisfies the Gaussian-scale bound at the indicated
velocity bracket order. -/
theorem FTPhi_gauss (i : Fin 5) (a : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X W, |B'.Dab Wt s a 0 (freeTransport (B'.basis i s)) X W| ≤
      K * (B'.Cs s X * (Wt.φ X)⁻¹) * (bracket (B'.Vring s X W) ^ (2 * a.abs + 5) *
        √(B'.M1 s X W)) := by
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (gsym_freeTransport_basis B Wt i) a 0
  refine ⟨C, hC, fun B' hB' s hs X W => (h B' hB' s hs X W).trans (le_of_eq ?_)⟩
  simp only [jv, vr, FMAux.miabs_zero, zero_add]
  ring

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `fun Y W => W k * B'.basis i s Y W` has locally uniform
polynomial velocity bounds on its derivatives. -/
theorem locPoly_VPhi {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (i : Fin 5)
    (k : Fin 3) : LocPoly (fun Y W => W k * B'.basis i s Y W) := by
  refine locPoly_of_gauss B' Wt s (w := fun X => B'.Cs s X)
    (SpAux.contDiff_Cs B' s).continuous fun a => ?_
  obtain ⟨K, -, hK⟩ := B.VPhi_gauss Wt i k a
  exact ⟨K, 2 * a.abs + 3, fun X W => hK B' hB' s hs X W⟩

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `freeTransport (B'.basis i s)` has locally uniform
polynomial velocity bounds on its derivatives. -/
theorem locPoly_FTPhi {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (i : Fin 5) :
    LocPoly (freeTransport (B'.basis i s)) := by
  have hφ : ∀ X, 0 < Wt.φ X := SymCalc.phi_pos Wt
  refine locPoly_of_gauss B' Wt s (w := fun X => B'.Cs s X * (Wt.φ X)⁻¹)
    ((SpAux.contDiff_Cs B' s).continuous.mul
      (Wt.contDiff.continuous.inv₀ fun X => (hφ X).ne')) fun a => ?_
  obtain ⟨K, -, hK⟩ := B.FTPhi_gauss Wt i a
  exact ⟨K, 2 * a.abs + 5, fun X W => hK B' hB' s hs X W⟩

/-- The index set of the terms of `D_{α,β}P_M[V·∇_X g]`. -/
abbrev TIdx (α : MI) : Type :=
  (Fin 5 × Fin 3 × Option (Fin (partsNR (lX α)).length)) ⊕
    (Fin 5 × Option (Fin (partsNR (lX α)).length))

/-- The derivative lists of the coefficients. -/
def lT (α : MI) : TIdx α → List (Fin 3)
  | .inl (_, k, o) => (lstPart α o).1 ++ [k]
  | .inr (_, o) => (lstPart α o).1

/-- The test functions of the coefficients. -/
def GT (B' : Background) (s : ℝ) (α : MI) : TIdx α → PhaseFn
  | .inl (i, k, _) => fun Y W => W k * B'.basis i s Y W
  | .inr (i, _) => freeTransport (B'.basis i s)

/-- The velocity factors. -/
def ψT (B' : Background) (s : ℝ) (α β : MI) (X : Vel 3) : TIdx α → Vel 3 → ℝ
  | .inl (i, _, o) => fun V => (Wt.φ X)⁻¹ * B'.Dab Wt s (lstPart α o).2 β (B'.basis i s) X V
  | .inr (i, o) => fun V => -B'.Dab Wt s (lstPart α o).2 β (B'.basis i s) X V

/-- `dXL (l₁ ++ l₂) w` equals `dXL l₁ (dXL l₂ w)`. -/
theorem dXL_append_ml (l₁ l₂ : List (Fin 3)) (w : Vel 3 → ℝ) :
    dXL (l₁ ++ l₂) w = dXL l₁ (dXL l₂ w) := by
  simp [dXL, List.foldr_append]

/-- **The expansion of `D_{α,β}P_M[V·∇_X g]`** into moment terms. -/
theorem Dab_projMacro_freeTransport_eq {B' : Background} (hB' : B.Sibling B') {s : ℝ}
    (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (B'.projMacro s (freeTransport g)) X V =
      ∑ t : TIdx α, (Wt.φ X ^ (lT α t).length *
        dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V := by
  have hgS : Sm g := hg.1
  set m : Fin 5 → Fin 3 → Vel 3 → ℝ := fun i k =>
    Iv fun Y W => g Y W * (W k * B'.basis i s Y W)
  set r : Fin 5 → Vel 3 → ℝ := fun i => Iv fun Y W => g Y W * freeTransport (B'.basis i s) Y W
  have hm : ∀ i k, ContDiff ℝ ∞ (m i k) := fun i k =>
    (LDX_mul hg (sm_VPhi B' s i k) (B.locPoly_VPhi Wt hB' hs i k)).contDiff
  have hm' : ∀ i k, ContDiff ℝ ∞ (dXL [k] (m i k)) := fun i k => contDiff_dXL (hm i k) _
  have hr : ∀ i, ContDiff ℝ ∞ (r i) := fun i =>
    (LDX_mul hg (sm_freeTransport_ml (sm_basis B' i s)) (B.locPoly_FTPhi Wt hB' hs i)).contDiff
  have hP : B'.projMacro s (freeTransport g) = fun Y V =>
      (∑ i, ∑ k, mulX (dXL [k] (m i k)) (B'.basis i s) Y V) +
        (-1) * ∑ i, mulX (r i) (B'.basis i s) Y V := by
    funext Y V
    simp only [projMacro, mulX]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [B'.pairV_freeTransport_eq s hg i (fun k => B.locPoly_VPhi Wt hB' hs i k)
      (B.locPoly_FTPhi Wt hB' hs i) Y, sub_mul, Finset.sum_mul]
    ring
  have hA : ∀ i k, Sm (mulX (dXL [k] (m i k)) (B'.basis i s)) := fun i k =>
    (sm_basis B' i s).mulX (hm' i k)
  have hB : ∀ i, Sm (mulX (r i) (B'.basis i s)) := fun i => (sm_basis B' i s).mulX (hr i)
  have hAs : ∀ i, Sm (fun Y V => ∑ k, mulX (dXL [k] (m i k)) (B'.basis i s) Y V) := fun i => by
    have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 =>
        ∑ k, mulX (dXL [k] (m i k)) (B'.basis i s) p.1 p.2) := ContDiff.sum fun k _ => hA i k
    exact h
  have hAA : Sm (fun Y V => ∑ i, ∑ k, mulX (dXL [k] (m i k)) (B'.basis i s) Y V) := by
    have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 =>
        ∑ i, ∑ k, mulX (dXL [k] (m i k)) (B'.basis i s) p.1 p.2) := ContDiff.sum fun i _ => hAs i
    exact h
  have hBB : Sm (fun Y V => ∑ i, mulX (r i) (B'.basis i s) Y V) := by
    have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 =>
        ∑ i, mulX (r i) (B'.basis i s) p.1 p.2) := ContDiff.sum fun i _ => hB i
    exact h
  have hBB' : Sm (fun Y V => (-1) * ∑ i, mulX (r i) (B'.basis i s) Y V) := by
    have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 =>
        (-1) * ∑ i, mulX (r i) (B'.basis i s) p.1 p.2) := contDiff_const.mul hBB
    exact h
  rw [hP, B'.Dab_add_ml Wt s hAA hBB',
    B'.Dab_const_mul_ml Wt s hBB, Dab_finsum B' Wt s Finset.univ hAs,
    Dab_finsum B' Wt s Finset.univ hB, Fintype.sum_sum_type]
  simp_rw [Dab_finsum B' Wt s Finset.univ (hA _), B'.Dab_mulX_option Wt s (hm' _ _)
    (sm_basis B' _ s), B'.Dab_mulX_option Wt s (hr _) (sm_basis B' _ s),
    Fintype.sum_prod_type]
  have hφ := SymCalc.phi_pos Wt X
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun o _ => ?_
    simp only [lT, GT, ψT, List.length_append, List.length_singleton, dXL_append_ml, m]
    field_simp
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [lT, GT, ψT, r]
    ring

/-- **Integrating a pointwise bound** `|F(X)|² ≤ K Σ_{|q|≤n} ∫Λ^θ|D_q g|² · ∫Λ^θ|D_{q₀}g|²`
(`q₀ ∈ miPairs n`): `|∫⟨X⟩^η F| ≤ C^θ √K √#(miPairs n) N^{1−θ} L^θ`. -/
theorem abs_integral_le_of_sq_pt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (B' : Background) (s η : ℝ), 0 ≤ s → ∀ g, IsPhaseRegular η g → ∀ (n : ℕ) (q₀ : MI × MI),
    q₀ ∈ miPairs n → ∀ K : ℝ, 0 ≤ K → ∀ F : Vel 3 → ℝ,
    (∀ X, ENNReal.ofReal (F X ^ 2) ≤ ENNReal.ofReal K *
      (∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2)) *
      ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ * B'.Dab Wt s q₀.1 q₀.2 g X V ^ 2)) →
    |∫ X, bracket X ^ η * F X| ≤ C ^ θ * √K * √((miPairs n).card : ℝ) *
      ((∑ q ∈ miPairs n, (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 - θ) *
        (∑ q ∈ miPairs n, (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ θ) := by
  obtain ⟨Ci, hCi, hint⟩ := sum_lintegral_lam_le Q Wt h0 h1
  refine ⟨Ci, hCi, fun B' s η hs g hg n q₀ hq₀ K hK F hF => ?_⟩
  set A : MI × MI → Vel 3 → ℝ≥0∞ := fun q X => ∫⁻ V, ENNReal.ofReal
    (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) with hAdef
  have hAm : ∀ q, Measurable (A q) := fun q =>
    (ENNReal.measurable_ofReal.comp (((B'.continuous_Lam_ml Q s).rpow_const fun p =>
      Or.inl (B'.Lam_pos_pt Q s p.1 p.2).ne').mul ((SpAux.continuous_Dab B' Wt s q.1 q.2
        hg.1).pow 2)).measurable).lintegral_prod_right'
  have key := ofReal_abs_integral_le_of_sq η (Finset.measurable_sum _ fun q _ => hAm q)
    (hAm q₀) hF
  obtain ⟨Nr, hNr⟩ : ∃ x, x = ∑ q ∈ miPairs n, (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal :=
    ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x, x = ∑ q ∈ miPairs n,
      (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal := ⟨_, rfl⟩
  rw [← hNr, ← hLr]
  have hN0 : 0 ≤ Nr := hNr ▸ Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hL0 : 0 ≤ Lr := hLr ▸ Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = Ci ^ θ * Nr ^ (1 - θ) * Lr ^ θ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg (mul_nonneg (Real.rpow_nonneg hCi.le _)
    (Real.rpow_nonneg hN0 _)) (Real.rpow_nonneg hL0 _)
  obtain ⟨cd, hcd⟩ : ∃ x : ℝ, x = ((miPairs n).card : ℝ) := ⟨_, rfl⟩
  have hcd0 : 0 ≤ cd := hcd ▸ Nat.cast_nonneg _
  have hS : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs n, A q X ≤
      ENNReal.ofReal (cd * P) := by
    simp_rw [Finset.mul_sum]
    have e := lintegral_finsetSum' (μ := volume) (miPairs n)
      (f := fun q X => ENNReal.ofReal (bracket X ^ η) * A q X)
      (fun q _ => ((measurable_ofReal_bracket η).mul (hAm q)).aemeasurable)
    refine (le_of_eq e).trans ?_
    refine (hint B' s η hs g hg (miPairs n) (miPairs n) le_rfl).trans (le_of_eq ?_)
    rw [← hNr, ← hLr, hP, hcd]; ring_nf
  have hA : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * A q₀ X ≤ ENNReal.ofReal (1 * P) := by
    have h := hint B' s η hs g hg {q₀} (miPairs n) (Finset.singleton_subset_iff.2 hq₀)
    rw [Finset.sum_singleton, Finset.card_singleton, ← hNr, ← hLr] at h
    refine h.trans (le_of_eq ?_)
    rw [hP]; push_cast; ring_nf
  have key2 : ENNReal.ofReal |∫ X, bracket X ^ η * F X| ≤
      ENNReal.ofReal (√K * (√(cd * P) * √(1 * P))) := by
    refine key.trans ?_
    rw [ofReal_rpow_half hK, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
    · rw [← ofReal_rpow_half (mul_nonneg hcd0 hP0)]
      exact ENNReal.rpow_le_rpow hS (by norm_num)
    · rw [← ofReal_rpow_half (mul_nonneg zero_le_one hP0)]
      exact ENNReal.rpow_le_rpow hA (by norm_num)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))] at key2
  refine key2.trans (le_of_eq ?_)
  have hPP : √P * √P = P := Real.mul_self_sqrt hP0
  rw [Real.sqrt_mul hcd0, Real.sqrt_mul zero_le_one, Real.sqrt_one, ← hcd]
  calc √K * (√cd * √P * (1 * √P)) = √K * √cd * (√P * √P) := by ring
    _ = _ := by rw [hPP, hP]; ring

/-- If `∀ a, 0 ≤ f a` and `a.abs ≤ n`, then `f a` is bounded above by `∑ q ∈ miPairs n, f q.1`. -/
theorem le_sum_miPairs {f : MI → ℝ} (hf : ∀ a, 0 ≤ f a) {n : ℕ} {a : MI} (ha : a.abs ≤ n) :
    f a ≤ ∑ q ∈ miPairs n, f q.1 :=
  Finset.single_le_sum (f := fun q : MI × MI => f q.1) (fun q _ => hf q.1)
    (show (a, (0 : MI)) ∈ miPairs n from
      mem_miPairs_iff_ml.2 (show a.abs + MI.abs 0 ≤ n by rw [FMAux.miabs_zero]; omega))

/-- The terms of `D_{α,β}P_M[V·∇_X g]` with at most `|α| + |β|` derivatives on `g` (all of them
unless `β = 0`). -/
def goodS (α β : MI) : Finset (TIdx α) :=
  Finset.univ.filter fun t => (lT α t).length ≤ α.abs + β.abs

/-- **The terms with at most `|α| + |β|` derivatives on `g`, pointwise in `X`**:
`|∫ Σ_{good} coef ψ D_{α,β}g dV|² ≤ K Σ_{|q|≤n} ∫Λ^{1/2}|D_q g|² ∫Λ^{1/2}|D_{α,β}g|²`
(Lemma 6.1 (6.1b)). -/
theorem good_terms_sq (hQ : TransportAdmissible Q B.r) (α β : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn),
      IsPhaseRegular η g → ∀ X,
      ENNReal.ofReal ((∫ V, ∑ t ∈ goodS α β, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V) ^ 2) ≤
        ENNReal.ofReal K * (∑ q ∈ miPairs (α.abs + β.abs), ∫⁻ V, ENNReal.ofReal
          (B'.Lam Q s X V ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2)) *
        ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ (1 / 2 : ℝ) * B'.Dab Wt s α β g X V ^ 2) := by
  set n := α.abs + β.abs
  have hg3 := hQ.three_lt_gain
  have hθ : 0 ≤ Q.gain * (1 / 2 : ℝ) := by positivity
  choose KVf hKV0 hKVb using fun p : Fin 5 × Fin 3 × MI => B.VPhi_gauss Wt p.1 p.2.1 p.2.2
  choose KRf hKR0 hKRb using fun p : Fin 5 × MI => B.FTPhi_gauss Wt p.1 p.2
  choose KPf hKP0 hKPb using fun p : Fin 5 × MI => Dab_basis_le B Wt p.1 p.2 β
  obtain ⟨KV, hKVd⟩ : ∃ x, x = ∑ i : Fin 5, ∑ k : Fin 3, ∑ q ∈ miPairs n, KVf (i, k, q.1) :=
    ⟨_, rfl⟩
  obtain ⟨KR, hKRd⟩ : ∃ x, x = ∑ i : Fin 5, ∑ q ∈ miPairs n, KRf (i, q.1) := ⟨_, rfl⟩
  obtain ⟨KP, hKPd⟩ : ∃ x, x = ∑ i : Fin 5, ∑ q ∈ miPairs n, KPf (i, q.1) := ⟨_, rfl⟩
  have hKV : ∀ i k a, a.abs ≤ n → KVf (i, k, a) ≤ KV := fun i k a ha => hKVd ▸
    (le_sum_miPairs (f := fun a => KVf (i, k, a)) (fun a => hKV0 _) ha).trans
      ((Finset.single_le_sum (f := fun k => ∑ q ∈ miPairs n, KVf (i, k, q.1))
        (fun k _ => Finset.sum_nonneg fun q _ => hKV0 _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k : Fin 3, ∑ q ∈ miPairs n, KVf (i, k, q.1))
        (fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q _ => hKV0 _)
        (Finset.mem_univ i)))
  have hKR : ∀ i a, a.abs ≤ n → KRf (i, a) ≤ KR := fun i a ha => hKRd ▸
    (le_sum_miPairs (f := fun a => KRf (i, a)) (fun a => hKR0 _) ha).trans
      (Finset.single_le_sum (f := fun i => ∑ q ∈ miPairs n, KRf (i, q.1))
        (fun i _ => Finset.sum_nonneg fun q _ => hKR0 _) (Finset.mem_univ i))
  have hKP : ∀ i a, a.abs ≤ n → KPf (i, a) ≤ KP := fun i a ha => hKPd ▸
    (le_sum_miPairs (f := fun a => KPf (i, a)) (fun a => hKP0 _) ha).trans
      (Finset.single_le_sum (f := fun i => ∑ q ∈ miPairs n, KPf (i, q.1))
        (fun i _ => Finset.sum_nonneg fun q _ => hKP0 _) (Finset.mem_univ i))
  have hKV0' : 0 ≤ KV := hKVd ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hKV0 _
  have hKR0' : 0 ≤ KR := hKRd ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hKR0 _
  have hKP0' : 0 ≤ KP := hKPd ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hKP0 _
  obtain ⟨CL, hCL⟩ := B.lam_interp_linear Q hQ
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφb⟩ := SpAux.phi_bounds Wt
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = (Fintype.card (TIdx α) : ℝ) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ Nat.cast_nonneg _
  obtain ⟨K, hKd⟩ : ∃ x : ℝ, x = T ^ 2 * (2 + 2 * 4 ^ n) * ((KV + KR) * KP * (|CL| / cφ)) ^ 2 *
    (gaussMom (2 * n + 5)).toReal * (gaussMom (2 * (n + 2))).toReal := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKd]; positivity
  refine ⟨K, hK, fun B' hB' s hs η g hg X => ?_⟩
  have hC := B'.Cs_pos s X
  have hφ := SymCalc.phi_pos Wt X
  have hJ := bracket_pos X
  set w : ℝ := B'.Cs s X * (Wt.φ X)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  clear_value w
  let c : TIdx α → ℝ := fun t => match t with
    | .inl _ => KV * B'.Cs s X
    | .inr _ => KR * w
  let d : TIdx α → ℝ := fun t => match t with
    | .inl _ => KP * (Wt.φ X)⁻¹
    | .inr _ => KP
  have hcd : ∀ t ∈ goodS α β, |c t| * |d t| ≤ (KV + KR) * KP * w := by
    intro t _
    have hφi : 0 ≤ (Wt.φ X)⁻¹ := inv_nonneg.2 hφ.le
    rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
    · simp only [c, d]
      rw [abs_of_nonneg (mul_nonneg hKV0' hC.le), abs_of_nonneg (mul_nonneg hKP0' hφi), hw]
      nlinarith [mul_nonneg (mul_nonneg hKR0' hKP0') (mul_nonneg hC.le hφi)]
    · simp only [c, d]
      rw [abs_of_nonneg (mul_nonneg hKR0' hw0), abs_of_nonneg hKP0']
      nlinarith [mul_nonneg (mul_nonneg hKV0' hKP0') hw0]
  have hlen : ∀ t ∈ goodS α β, (lT α t).length ≤ n := fun t ht =>
    (Finset.mem_filter.1 ht).2
  have hc : ∀ t ∈ goodS α β, ∀ a : MI, a.abs ≤ (lT α t).length → ∀ W,
      |B'.Dab Wt s a 0 (GT B' s α t) X W| ≤
        c t * (bracket (B'.Vring s X W) ^ (2 * n + 5) * √(B'.M1 s X W)) := by
    intro t ht a ha W
    have han : a.abs ≤ n := ha.trans (hlen t ht)
    have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
    have hM := Real.sqrt_nonneg (B'.M1 s X W)
    rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
    · refine (hKVb (i, k, a) B' hB' s hs X W).trans ?_
      simp only [c]
      have h1 : bracket (B'.Vring s X W) ^ (2 * a.abs + 3) ≤ bracket (B'.Vring s X W) ^ (2 * n +
          5) :=
        pow_le_pow_right₀ hJ1 (by omega)
      calc KVf (i, k, a) * B'.Cs s X * (bracket (B'.Vring s X W) ^ (2 * a.abs + 3) *
            √(B'.M1 s X W)) ≤ KV * B'.Cs s X * (bracket (B'.Vring s X W) ^ (2 * n + 5) *
            √(B'.M1 s X W)) := by
            gcongr
            exact hKV i k a han
        _ = _ := rfl
    · refine (hKRb (i, a) B' hB' s hs X W).trans ?_
      simp only [c]
      have h1 : bracket (B'.Vring s X W) ^ (2 * a.abs + 5) ≤ bracket (B'.Vring s X W) ^ (2 * n +
          5) :=
        pow_le_pow_right₀ hJ1 (by omega)
      calc KRf (i, a) * (B'.Cs s X * (Wt.φ X)⁻¹) * (bracket (B'.Vring s X W) ^ (2 * a.abs + 5) *
            √(B'.M1 s X W)) ≤ KR * w * (bracket (B'.Vring s X W) ^ (2 * n + 5) *
            √(B'.M1 s X W)) := by
            rw [hw]
            gcongr
            exact hKR i a han
        _ = _ := rfl
  have hψ : ∀ t ∈ goodS α β, ∀ W, |ψT Wt B' s α β X t W| ≤
      d t * (bracket (B'.Vring s X W) ^ (2 * (n + 2)) * √(B'.M1 s X W)) := by
    intro t _ W
    have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
    have hM := Real.sqrt_nonneg (B'.M1 s X W)
    rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
    · have hl := lstPart_abs α o
      have h1 := hKPb (i, (lstPart α o).2) B' hB' s hs X W
      have h2 : bracket (B'.Vring s X W) ^ (2 * ((lstPart α o).2.abs + β.abs + 2)) ≤
          bracket (B'.Vring s X W) ^ (2 * (n + 2)) := pow_le_pow_right₀ hJ1 (by omega)
      have h3 := hKP i (lstPart α o).2 (by omega)
      simp only [ψT, d]
      rw [abs_mul, abs_of_pos (inv_pos.2 hφ)]
      calc (Wt.φ X)⁻¹ * |B'.Dab Wt s (lstPart α o).2 β (B'.basis i s) X W|
          ≤ (Wt.φ X)⁻¹ * (KP * bracket (B'.Vring s X W) ^ (2 * (n + 2)) * √(B'.M1 s X W)) := by
            gcongr
            refine h1.trans ?_
            gcongr
        _ = _ := by ring
    · have hl := lstPart_abs α o
      have h1 := hKPb (i, (lstPart α o).2) B' hB' s hs X W
      have h2 : bracket (B'.Vring s X W) ^ (2 * ((lstPart α o).2.abs + β.abs + 2)) ≤
          bracket (B'.Vring s X W) ^ (2 * (n + 2)) := pow_le_pow_right₀ hJ1 (by omega)
      have h3 := hKP i (lstPart α o).2 (by omega)
      simp only [ψT, d]
      rw [abs_neg]
      refine h1.trans ?_
      calc KPf (i, (lstPart α o).2) * bracket (B'.Vring s X W) ^ (2 * ((lstPart α o).2.abs +
            β.abs + 2)) * √(B'.M1 s X W) ≤ KP * bracket (B'.Vring s X W) ^ (2 * (n + 2)) *
            √(B'.M1 s X W) := by gcongr
        _ = _ := by ring
  have hψc : ∀ t, Continuous (ψT Wt B' s α β X t) := by
    intro t
    rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
    · exact continuous_const.mul (cont_Dab_slice B' Wt s _ β (sm_basis B' i s) X)
    · exact (cont_Dab_slice B' Wt s _ β (sm_basis B' i s) X).neg
  have hGs : ∀ t, Sm (GT B' s α t) := by
    intro t; rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
    · exact sm_VPhi B' s i k
    · exact sm_freeTransport_ml (sm_basis B' i s)
  have hGb : ∀ t, LocPoly (GT B' s α t) := by
    intro t; rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
    · exact B.locPoly_VPhi Wt hB' hs i k
    · exact B.locPoly_FTPhi Wt hB' hs i
  have key := sq_terms_le Q Wt hθ B' s hg (goodS α β) (lT α) (GT B' s α) hGs hGb n
    (2 * n + 5) (2 * (n + 2)) hlen X c d ((KV + KR) * KP * w) hcd hc (ψT Wt B' s α β X) hψc hψ
    (B'.Dab Wt s α β g X) (cont_Dab_slice B' Wt s α β hg.1 X)
  refine key.trans ?_
  have hCθ : 0 < B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hC _
  have hlin : B'.Cs s X * (bracket X)⁻¹ ≤ |CL| * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := by
    have h := hCL B' hB' s hs X (B'.Ubar X)
    have hv : B'.Vring s X (B'.Ubar X) = 0 := by simp [Vring]
    rw [hv, show bracket (0 : Vel 3) = 1 by simp [bracket], mul_one, Real.rpow_neg_one,
      SpAux.Lam_rpow, hv, show bracket (0 : Vel 3) = 1 by simp [bracket], Real.one_rpow,
          mul_one] at h
    have hU := norm_nonneg (B'.Ubar X)
    calc B'.Cs s X * (bracket X)⁻¹ ≤ (bracket X)⁻¹ * (1 + ‖B'.Ubar X‖ + B'.Cs s X) := by
          rw [mul_comm]; gcongr; linarith
      _ ≤ CL * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2)) := h
      _ ≤ _ := by gcongr; exact le_abs_self _
  have hwle : w ≤ |CL| / cφ * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := by
    have hφl : cφ * bracket X ≤ Wt.φ X := (hφb X).1
    have : (Wt.φ X)⁻¹ ≤ cφ⁻¹ * (bracket X)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) hφl
    calc w = B'.Cs s X * (Wt.φ X)⁻¹ := hw
      _ ≤ B'.Cs s X * (cφ⁻¹ * (bracket X)⁻¹) := by gcongr
      _ = cφ⁻¹ * (B'.Cs s X * (bracket X)⁻¹) := by ring
      _ ≤ cφ⁻¹ * (|CL| * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  have hcard : ((goodS α β).card : ℝ) ≤ T := by
    rw [hT]; exact_mod_cast Finset.card_le_univ _
  have hreal : ((goodS α β).card : ℝ) ^ 2 * (2 + 2 * 4 ^ n) * ((KV + KR) * KP * w) ^ 2 /
      (B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ))) ^ 2 ≤
      T ^ 2 * (2 + 2 * 4 ^ n) * ((KV + KR) * KP * (|CL| / cφ)) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((KV + KR) * KP * w) ^ 2 ≤ ((KV + KR) * KP * (|CL| / cφ)) ^ 2 *
        (B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ))) ^ 2 := by
      rw [← mul_pow]
      have hk : 0 ≤ (KV + KR) * KP := mul_nonneg (add_nonneg hKV0' hKR0') hKP0'
      refine pow_le_pow_left₀ (mul_nonneg hk hw0) ?_ 2
      calc (KV + KR) * KP * w ≤ (KV + KR) * KP *
            (|CL| / cφ * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hwle hk
        _ = _ := by ring
    have h2 : ((goodS α β).card : ℝ) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    calc ((goodS α β).card : ℝ) ^ 2 * (2 + 2 * 4 ^ n) * ((KV + KR) * KP * w) ^ 2
        ≤ T ^ 2 * (2 + 2 * 4 ^ n) * (((KV + KR) * KP * (|CL| / cφ)) ^ 2 *
          (B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ))) ^ 2) := by gcongr
      _ = _ := by ring
  have eK : ENNReal.ofReal K = ENNReal.ofReal (T ^ 2 * (2 + 2 * 4 ^ n) *
      ((KV + KR) * KP * (|CL| / cφ)) ^ 2) * gaussMom (2 * n + 5) * gaussMom (2 * (n + 2)) := by
    rw [hKd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (gaussMom_lt_top _).ne, ENNReal.ofReal_toReal (gaussMom_lt_top _).ne]
  rw [eK]
  gcongr

/-! ### The micro condition on moments -/

/-- For micro `g`, all moments `⟨g, Φⱼ⟩_V` vanish. -/
theorem pairV_micro_zero (B' : Background) {s : ℝ} {g : PhaseFn} (hm : B'.projMicro s g = g)
    (X : Vel 3) (j : Fin 5) : pairV (g X) (B'.basis j s X) = 0 := by
  have h0 := B'.projMacro_eq_zero_of_micro hm
  have hP : (fun V => B'.projMacro s g X V * B'.basis j s X V) = fun _ => 0 := by
    funext V; rw [h0]; simp
  have e : ∫ V, B'.projMacro s g X V * B'.basis j s X V = pairV (g X) (B'.basis j s X) := by
    simp only [projMacro, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => (B'.integrable_basis_mul i j s X).const_mul _]
    simp_rw [integral_const_mul]
    have ho := fun i => B'.basis_orthonormal s X i j
    simp only [pairV] at ho ⊢
    simp_rw [ho]
    simp
  rw [← e, hP, integral_zero]

include Wt in
/-- If `0 ≤ s`, then `B'.basis i s` has locally uniform polynomial velocity bounds on its
derivatives. -/
theorem locPoly_basis (B' : Background) {s : ℝ} (hs : 0 ≤ s) (i : Fin 5) :
    LocPoly (B'.basis i s) := fun X₀ a => basis_bound_X B' Wt i hs X₀ a

/-- **The rest of the Leibniz expansion of a moment**:
`|∫ Σⱼ D_{aⱼ,0}g D_{bⱼ,0}G|² ≤ 4^{|l|} c² C̄_s^{−(γ+3)θ} Iμ_N Σ_{|q|<|l|} ∫Λ^θ|D_q g|²`. -/
theorem rest_sq_le {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (B' : Background) (s : ℝ) {g G : PhaseFn}
    (hg : Sm g) (hG : Sm G) (l : List (Fin 3)) (X : Vel 3) (N : ℕ) {c : ℝ}
    (hc : ∀ a : MI, a.abs ≤ l.length → ∀ W,
      |B'.Dab Wt s a 0 G X W| ≤ c * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W))) :
    ENNReal.ofReal ((∫ W, ∑ j : Fin (partsNR l).length,
        B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 g X W *
          B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W) ^ 2) ≤
      ((4 ^ l.length : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ)) *
        gaussMom N * ∑ q ∈ miPairs (l.length - 1),
          ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)) := by
  obtain ⟨S, hSdef⟩ : ∃ x, x = ∑ q ∈ miPairs (l.length - 1),
      ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = ENNReal.ofReal (c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ)) * gaussMom N :=
    ⟨_, rfl⟩
  rw [← hSdef, show ENNReal.ofReal (c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ)) * gaussMom N * S =
    S * E by rw [hE]; ring]
  have hA : ∀ a : MI, a.abs ≤ l.length - 1 →
      ∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ * B'.Dab Wt s a 0 g X W ^ 2) ≤ S := by
    intro a ha
    have hmem : (a, (0 : MI)) ∈ miPairs (l.length - 1) :=
      mem_miPairs.2 (show a.abs + MI.abs 0 ≤ l.length - 1 by rw [miabs_zero]; omega)
    have h := Finset.single_le_sum (f := fun q : MI × MI => ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)) (fun _ _ => zero_le) hmem
    rw [hSdef]; exact h
  have hψ : ∀ a : MI, a.abs ≤ l.length →
      ∫⁻ W, ENNReal.ofReal (B'.Dab Wt s a 0 G X W ^ 2 / B'.Lam Q s X W ^ θ) ≤ E :=
    fun a ha => hE ▸ B'.lintegral_sq_div_lam_le Q hθ s X N (hc a ha)
  have hN : (partsNR l).length * (partsNR l).length ≤ 4 ^ l.length := by
    have h := length_partsNR l
    rw [show 4 ^ l.length = 2 ^ l.length * 2 ^ l.length by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (B'.sq_integral_sum_le_lam Q Finset.univ θ s X
    (fun j => cont_Dab_slice B' Wt s _ 0 hg X)
    (fun j => cont_Dab_slice B' Wt s _ 0 hG X)).trans ?_
  calc ((Finset.univ : Finset (Fin (partsNR l).length)).card : ℝ≥0∞) *
        ∑ j : Fin (partsNR l).length, (∫⁻ W, ENNReal.ofReal (B'.Lam Q s X W ^ θ *
          B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 g X W ^ 2)) *
          ∫⁻ W, ENNReal.ofReal (B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 G X W ^ 2 /
            B'.Lam Q s X W ^ θ)
      ≤ ((partsNR l).length : ℝ≥0∞) * ∑ _j : Fin (partsNR l).length, S * E := by
        rw [Finset.card_univ, Fintype.card_fin]
        gcongr with j
        · have hc' := cnt_le_of_parts (List.getElem_mem j.2)
          obtain ⟨h3, -, -⟩ := partsNR_spec l _ (List.getElem_mem j.2)
          have : 1 ≤ ((partsNR l)[j.1]).2.length := List.length_pos_iff.2 h3
          rw [← miabs_cnt ((partsNR l)[j.1]).2] at this
          exact hA _ (by omega)
        · have hc' := cnt_le_of_parts (List.getElem_mem j.2)
          exact hψ _ (by omega)
    _ = (((partsNR l).length * (partsNR l).length : ℕ) : ℝ≥0∞) * (S * E) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := by gcongr

/-- **Micro `g`**: `⟨D_{l,0}g, Φᵢ⟩_V = −Σⱼ⟨D_{aⱼ,0}g, D_{bⱼ,0}Φᵢ⟩_V` (the rest of the Leibniz
expansion of `∂^l⟨g, Φᵢ⟩_V ≡ 0`). -/
theorem micro_moment_eq {B' : Background} {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (hm : B'.projMicro s g = g) (i : Fin 5) (l : List (Fin 3))
    (X : Vel 3) :
    (∫ W, B'.Dab Wt s (cnt l) 0 g X W * B'.basis i s X W) =
      -∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 g X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (B'.basis i s) X W := by
  have h := coef_split_G B' Wt s hg (sm_basis B' i s) (Background.locPoly_basis Wt B' hs i) l X
  have hz : (Iv fun Y W => g Y W * B'.basis i s Y W) = fun _ => 0 := by
    funext Y
    have h := B'.pairV_micro_zero hm Y i
    simp only [pairV] at h
    exact h
  rw [hz] at h
  have h0 : ∀ (l' : List (Fin 3)) (Y : Vel 3), dXL l' (fun _ : Vel 3 => (0 : ℝ)) Y = 0 := by
    intro l'
    induction l' with
    | nil => intro Y; rfl
    | cons k l' ih =>
      intro Y
      show fderiv ℝ (dXL l' fun _ : Vel 3 => (0 : ℝ)) Y _ = 0
      rw [show dXL l' (fun _ : Vel 3 => (0 : ℝ)) = fun _ => 0 from funext ih]
      simp
  rw [h0, mul_zero] at h
  linarith

/-- **The terms with at most `|α| + |β|` derivatives on `g`**, integrated:
`|∫⟨X⟩^η ∫ Σ_{good} coef ψ D_{α,β}g| ≲ N^{1/2} L^{1/2}`. -/
theorem good_terms_le (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      |∫ X, bracket X ^ η * ∫ V, ∑ t ∈ goodS α β, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V| ≤
        C * (∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 - 1 / 2 : ℝ) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hsq⟩ := B.good_terms_sq Q Wt hQ α β
  obtain ⟨Ci, hCi, hI⟩ := abs_integral_le_of_sq_pt Q Wt (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨Ci ^ (1 / 2 : ℝ) * √K * √((miPairs (α.abs + β.abs)).card : ℝ),
    fun B' hB' s hs g hg => ?_⟩
  refine (hI B' s η hs g hg _ (α, β) (mem_miPairs_iff_ml.2 le_rfl) K hK _
    (hsq B' hB' s hs η g hg)).trans (le_of_eq ?_)
  ring

/-- The top-order terms: `(i, k, none)` when `β = 0`, none otherwise. -/
def topS (α β : MI) : Finset (TIdx α) :=
  Finset.univ.filter fun t => ¬ (lT α t).length ≤ α.abs + β.abs

/-- A continuous function with Gaussian bound is bounded (for fixed `X`). -/
theorem abs_le_of_gauss_bound (B' : Background) (s : ℝ) (X : Vel 3) (M : ℕ) {d : ℝ}
    {ψ : Vel 3 → ℝ} (hψ : ∀ W, |ψ W| ≤ d * (bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W))) :
    ∃ C, ∀ W, |ψ W| ≤ C * bracket W ^ 0 := by
  obtain ⟨Cμ, hCμ⟩ := bracket_pow_sqrt_mu_le M
  have hC := B'.Cs_pos s X
  refine ⟨|d| * (√((B'.Cs s X)⁻¹ ^ 3) * Cμ), fun W => ?_⟩
  rw [pow_zero, mul_one]
  have hJM : bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W) ≤ √((B'.Cs s X)⁻¹ ^ 3) * Cμ := by
    rw [B'.M1_eq_mu, Real.sqrt_mul (pow_nonneg (inv_nonneg.2 hC.le) 3), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hCμ _) (Real.sqrt_nonneg _)
  refine (hψ W).trans ?_
  calc d * (bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W))
      ≤ |d| * (bracket (B'.Vring s X W) ^ M * √(B'.M1 s X W)) :=
        mul_le_mul_of_nonneg_right (le_abs_self d)
          (mul_nonneg (pow_nonneg (bracket_pos _).le _) (Real.sqrt_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hJM (abs_nonneg _)

/-- Assume `g` belongs to the phase regularity class of spatial weight exponent `η`, `ψ` is
continuous, and `∀ W, |ψ W| ≤ C * bracket W ^ 0`. Then `fun V => c * ψ V * B'.Dab Wt s α β g X V`
is integrable. -/
theorem integrable_mul_Dab_of_bdd {B' : Background} {s : ℝ} {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (α β : MI) (X : Vel 3) {ψ : Vel 3 → ℝ} (hc : Continuous ψ)
    {C : ℝ} (hC : ∀ W, |ψ W| ≤ C * bracket W ^ 0) (c : ℝ) :
    Integrable (fun V => c * ψ V * B'.Dab Wt s α β g X V) := by
  have h := (integrable_pdXV_mul hg X α β hc hC).const_mul
    (c * (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs))
  refine h.congr (Filter.Eventually.of_forall fun V => ?_)
  simp only [Dab]; ring

/-- Each term of the expansion is integrable in `V`. -/
theorem integrable_term {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (α β : MI) (X : Vel 3) (t : TIdx α) (c : ℝ) :
    Integrable (fun V => c * ψT Wt B' s α β X t V * B'.Dab Wt s α β g X V) := by
  have hφ := SymCalc.phi_pos Wt X
  rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
  · obtain ⟨K, -, hK⟩ := Dab_basis_le B Wt i (lstPart α o).2 β
    have hb : ∀ W, |ψT Wt B' s α β X (.inl (i, k, o)) W| ≤ ((Wt.φ X)⁻¹ * K) *
        (bracket (B'.Vring s X W) ^ (2 * ((lstPart α o).2.abs + β.abs + 2)) * √(B'.M1 s X W)) := by
      intro W
      simp only [ψT]
      rw [abs_mul, abs_of_pos (inv_pos.2 hφ), mul_assoc, ← mul_assoc K]
      exact mul_le_mul_of_nonneg_left (hK B' hB' s hs X W) (inv_nonneg.2 hφ.le)
    obtain ⟨C, hC⟩ := abs_le_of_gauss_bound B' s X _ hb
    exact integrable_mul_Dab_of_bdd Wt hg α β X
      (continuous_const.mul (cont_Dab_slice B' Wt s _ β (sm_basis B' i s) X)) hC c
  · obtain ⟨K, -, hK⟩ := Dab_basis_le B Wt i (lstPart α o).2 β
    have hb : ∀ W, |ψT Wt B' s α β X (.inr (i, o)) W| ≤ K *
        (bracket (B'.Vring s X W) ^ (2 * ((lstPart α o).2.abs + β.abs + 2)) * √(B'.M1 s X W)) := by
      intro W
      simp only [ψT]
      rw [abs_neg, ← mul_assoc]
      exact hK B' hB' s hs X W
    obtain ⟨C, hC⟩ := abs_le_of_gauss_bound B' s X _ hb
    exact integrable_mul_Dab_of_bdd Wt hg α β X
      (cont_Dab_slice B' Wt s _ β (sm_basis B' i s) X).neg hC c

/-- Integrability of `⟨X⟩^η F` from a pointwise bound `|F|² ≤ K S A` with `∫⟨X⟩^η S`,
`∫⟨X⟩^η A` finite. -/
theorem integrable_of_sq_bound (η : ℝ) {F : Vel 3 → ℝ} (hF : AEStronglyMeasurable F)
    {S A : Vel 3 → ℝ≥0∞} (hSm : Measurable S) {K : ℝ}
    (h : ∀ X, ENNReal.ofReal (F X ^ 2) ≤ ENNReal.ofReal K * S X * A X)
    (hS : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * S X < ⊤)
    (hA : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * A X < ⊤) :
    Integrable (fun X => bracket X ^ η * F X) := by
  have hJc : Continuous fun X : Vel 3 => bracket X ^ η :=
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  refine ⟨hJc.aestronglyMeasurable.mul hF, ?_⟩
  have hpt : ∀ X : Vel 3, ‖bracket X ^ η * F X‖ₑ ≤ ENNReal.ofReal K ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (bracket X ^ η) * S X + ENNReal.ofReal (bracket X ^ η) * A X) := by
    intro X
    have hJ : 0 ≤ bracket X ^ η := Real.rpow_nonneg (bracket_pos X).le _
    rw [enorm_mul, Real.enorm_eq_ofReal hJ, Real.enorm_eq_ofReal_abs]
    have h1 : ENNReal.ofReal |F X| = ENNReal.ofReal (F X ^ 2) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq_eq_abs]
    have h2 : (S X * A X) ^ (1 / 2 : ℝ) ≤ S X + A X := by
      calc (S X * A X) ^ (1 / 2 : ℝ) ≤ ((S X + A X) * (S X + A X)) ^ (1 / 2 : ℝ) := by
            gcongr <;> simp
        _ = S X + A X := by
            rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [h1]
    calc ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal (F X ^ 2) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal K * S X * A X) ^ (1 / 2 : ℝ) := by
          gcongr; exact h X
      _ = ENNReal.ofReal K ^ (1 / 2 : ℝ) * (ENNReal.ofReal (bracket X ^ η) *
            (S X * A X) ^ (1 / 2 : ℝ)) := by
          rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring
      _ ≤ _ := by gcongr; rw [← mul_add]; gcongr
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top)]
  have e : ∫⁻ X, (ENNReal.ofReal (bracket X ^ η) * S X + ENNReal.ofReal (bracket X ^ η) * A X) =
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η) * S X) + ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * A X :=
    lintegral_add_left' ((measurable_ofReal_bracket η).mul hSm).aemeasurable _
  rw [e]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.add_lt_top.2 ⟨hS, hA⟩)

/-- `fun p : Vel 3 × Vel 3 => ψT Wt B' s α β p.1 t p.2` is continuous. -/
theorem continuous_ψT (B' : Background) (s : ℝ) (α β : MI) (t : TIdx α) :
    Continuous fun p : Vel 3 × Vel 3 => ψT Wt B' s α β p.1 t p.2 := by
  rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
  · exact ((Wt.contDiff.continuous.comp continuous_fst).inv₀ fun p =>
      (SymCalc.phi_pos Wt p.1).ne').mul (SpAux.continuous_Dab B' Wt s _ β (sm_basis B' i s))
  · exact (SpAux.continuous_Dab B' Wt s _ β (sm_basis B' i s)).neg

/-- `GT B' s α t` is jointly smooth. -/
theorem sm_GT (B' : Background) (s : ℝ) (α : MI) (t : TIdx α) : Sm (GT B' s α t) := by
  rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
  · exact sm_VPhi B' s i k
  · exact sm_freeTransport_ml (sm_basis B' i s)

include Wt in
/-- If `0 ≤ s` and `B.Sibling B'`, then `GT B' s α t` has locally uniform polynomial velocity
bounds on its derivatives. -/
theorem locPoly_GT {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (α : MI)
    (t : TIdx α) : LocPoly (GT B' s α t) := by
  rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
  · exact B.locPoly_VPhi Wt hB' hs i k
  · exact B.locPoly_FTPhi Wt hB' hs i

end Background

end KineticTheory.Implosion
