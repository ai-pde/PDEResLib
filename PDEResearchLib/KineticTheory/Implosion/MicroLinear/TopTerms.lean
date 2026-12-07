import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ProjTransport

/-!
# §6.4: the top-order transport projection terms (BCGJVY (6.17))

For `β = 0` the expansion `Dab_projMacro_freeTransport_eq` of `D_{α,0}P_M[V·∇_X g]` contains the
terms `φ₁^{|α|+1}∂^α∂ₖ⟨g, VₖΦᵢ⟩_V · φ₁⁻¹Φᵢ` with `|α| + 1` derivatives on `g`. Writing
`f = ∂^α⟨g, VₖΦᵢ⟩_V` and `p = ⟨∂^α g, Φᵢ⟩_V`, the `X`-integrand is `∂ₖf · ⟨X⟩^η φ₁^{2|α|} p`
(`tt_term_eq`), and one integration by parts in `Xₖ` gives `−f ∂ₖ(⟨X⟩^η φ₁^{2|α|} p)`
(`tt_fderiv_eq`), in which

  `φ₁^{2|α|}∂ₖp = φ₁⁻¹(⟨D_{α+eₖ,0}g, Φᵢ⟩_V + ⟨D_{α,0}g, D_{eₖ,0}Φᵢ⟩_V)`

carries at most `|α|` derivatives on `g` since `g` is micro (`micro_moment_eq`). All factors are
then estimated with `θ = 1/2` as in `good_terms_sq` (`tt_main_sq`).

The integrations by parts need the integrability of `∂ₖf · ⟨X⟩^η φ₁^{2|α|}p` (from the bounds at
order `|α| + 1`) and of `f ⟨X⟩^η φ₁^{2|α|}p` (from the bounds with `θ = 0`: `C̄_s` is bounded).

## Main statements

* `top_single_le`: one top term;
* `top_terms_le_ml`: the statement of `top_terms_le` (`ProjTransport.lean`).
-/

open MeasureTheory Real Set Finset
open PDEResLib (bracket bracket_pos contDiff_bracket_rpow hasFDerivAt_bracket_rpow
  measurable_ofReal_bracket norm_le_bracket one_le_bracket)
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open PhaseCalc FMAux

/-! ### The top term as `∂ₖf · G` -/

/-- **The top term**: `∫ (φ₁^{|α|+1}∂^l∂ₖm) (φ₁⁻¹Φᵢ) D_{α,0}g dV = ∂ₖ(∂^l m) · φ₁^{2|α|}p` with
`p = ⟨∂^α g, Φᵢ⟩_V`, for `|l| = |α|`. -/
theorem tt_term_eq (B' : Background) (s : ℝ) {g : PhaseFn} (α : MI) (i : Fin 5) (k : Fin 3)
    (l : List (Fin 3)) (hl : l.length = α.abs) {m : Vel 3 → ℝ} (hm : ContDiff ℝ ∞ m)
    (X : Vel 3) :
    ∫ V, (Wt.φ X ^ (l ++ [k]).length * dXL (l ++ [k]) m X) *
        ((Wt.φ X)⁻¹ * B'.Dab Wt s 0 0 (B'.basis i s) X V) * B'.Dab Wt s α 0 g X V =
      fderiv ℝ (dXL l m) X (EuclideanSpace.single k 1) *
        (Wt.φ X ^ (2 * α.abs) * Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X) := by
  have hφ := SymCalc.phi_pos Wt X
  have e1 : dXL (l ++ [k]) m X = dXL (k :: l) m X := dXL_perm hm (List.perm_append_singleton k l) X
  have e2 : dXL (k :: l) m X = fderiv ℝ (dXL l m) X (EuclideanSpace.single k 1) := rfl
  rw [e1, e2, Dab_zero, Iv]
  set c := fderiv ℝ (dXL l m) X (EuclideanSpace.single k 1)
  calc ∫ V, (Wt.φ X ^ (l ++ [k]).length * c) * ((Wt.φ X)⁻¹ * B'.basis i s X V) *
        B'.Dab Wt s α 0 g X V
      = ∫ V, (c * Wt.φ X ^ (2 * α.abs)) * (pdXV α 0 g X V * B'.basis i s X V) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        simp only [Dab, miabs_zero, pow_zero, mul_one, List.length_append,
          List.length_singleton, hl]
        field_simp
        ring
    _ = _ := by rw [integral_const_mul]; ring

/-- If `x ≠ 0`, then `n • x ^ (n - 1)` equals `n * x ^ n / x`. -/
theorem tt_nsmul_pow_pred (n : ℕ) {x : ℝ} (hx : x ≠ 0) : n • x ^ (n - 1) = n * x ^ n / x := by
  rcases n with _ | n
  · simp
  · rw [nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp

/-- `pdXV (Pi.single k 1) 0 h` equals the spatial partial derivative of `h` in direction `k`. -/
theorem tt_pdXV_single (k : Fin 3) (h : PhaseFn) : pdXV (Pi.single k 1) 0 h = pdX k h := by
  fin_cases k <;> simp [pdXV]

/-- If `h` is jointly smooth, then the spatial partial derivative of `pdXV α 0 h` in direction `k`
equals `pdXV (α + Pi.single k 1) 0 h`. -/
theorem tt_pdX_pdXV {h : PhaseFn} (hh : Sm h) (α : MI) (k : Fin 3) :
    pdX k (pdXV α 0 h) = pdXV (α + Pi.single k 1) 0 h := by
  rw [← tt_pdXV_single, pdXV_pdXV hh, add_zero]

include Wt in
/-- `|∂^a Φᵢ(X, W)| ≲ ⟨W⟩^{2(|a|+2)}` at a fixed `X`, and `W ↦ ∂^a Φᵢ(X, W)` is continuous. -/
theorem tt_basis_slice (B' : Background) {s : ℝ} (hs : 0 ≤ s) (i : Fin 5) (a : MI) (X : Vel 3) :
    Continuous (pdXV a 0 (B'.basis i s) X) ∧
      ∃ C, ∀ W, |pdXV a 0 (B'.basis i s) X W| ≤ C * bracket W ^ (2 * (a.abs + 2)) := by
  have hΦ := sm_basis B' i s
  refine ⟨(contDiff_slice (by rw [pdXV_eq hΦ]; exact hΦ.ddLs _) X).continuous, ?_⟩
  obtain ⟨C, hC⟩ := basis_bound_X B' Wt i hs X a
  exact ⟨C, fun W => hC X (Metric.mem_ball_self one_pos) W⟩

/-- `∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W` equals `Wt.φ X ^ α.abs * Iv (fun Y W => pdXV α
0 g Y W * B'.basis i s Y W) X`. -/
theorem tt_n0_eq (B' : Background) (s : ℝ) (g : PhaseFn) (α : MI) (i : Fin 5) (X : Vel 3) :
    ∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W =
      Wt.φ X ^ α.abs * Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X := by
  rw [Iv, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [Dab, miabs_zero, pow_zero, mul_one]; ring

/-- **The derivative of `G = ⟨X⟩^η φ₁^{2|α|} p`**, `p = ⟨∂^α g, Φᵢ⟩_V`:
`∂ₖG = ⟨X⟩^η φ₁^{|α|}[(ηXₖ/⟨X⟩² + 2|α|∂ₖφ₁/φ₁)⟨D_{α,0}g, Φᵢ⟩ +
φ₁⁻¹(⟨D_{α+eₖ,0}g, Φᵢ⟩ + ⟨D_{α,0}g, D_{eₖ,0}Φᵢ⟩)]`. -/
theorem tt_fderiv_eq (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (α : MI) (i : Fin 5) (k : Fin 3) (X : Vel 3) :
    fderiv ℝ (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
      Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) X (EuclideanSpace.single k 1) =
    bracket X ^ η * Wt.φ X ^ α.abs * ((η * X k / bracket X ^ 2 +
        2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single k 1) / Wt.φ X)) *
        (∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W) +
      (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single k 1) 0 g X W * B'.basis i s X W) +
        ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single k 1) 0 (B'.basis i s) X W)) := by
  have hgα : IsPhaseRegular η (pdXV α 0 g) := regular_pdXV hg α 0
  have hΦ := sm_basis B' i s
  have hL : LDX (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) :=
    LDX_mul hgα hΦ (Background.locPoly_basis Wt B' hs i)
  have hp : ContDiff ℝ ∞ (Iv fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) := hL.contDiff
  have hpd : fderiv ℝ (Iv fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X
      (EuclideanSpace.single k 1) = ∫ W, (pdX k (pdXV α 0 g) X W * B'.basis i s X W +
        pdXV α 0 g X W * pdX k (B'.basis i s) X W) :=
    dXL_single_Iv hgα.1 hΦ hL k X
  have hφ := SymCalc.phi_pos Wt X
  have hJ := hasFDerivAt_bracket_rpow η X
  have hφd : HasFDerivAt Wt.φ (fderiv ℝ Wt.φ X) X :=
    (Wt.contDiff.differentiable (by simp) X).hasFDerivAt
  have hpD : HasFDerivAt (Iv fun Y W => pdXV α 0 g Y W * B'.basis i s Y W)
      (fderiv ℝ (Iv fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X) X :=
    (hp.differentiable (by simp) X).hasFDerivAt
  have hall : HasFDerivAt (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
      Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) _ X :=
    hJ.mul ((hφd.pow (2 * α.abs)).mul hpD)
  rw [hall.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial]
  rw [hpd, tt_pdX_pdXV hg.1, tt_nsmul_pow_pred _ hφ.ne']
  -- the three velocity moments
  obtain ⟨hc0, C0, hC0⟩ := tt_basis_slice Wt B' hs i 0 X
  obtain ⟨hc1, C1, hC1⟩ := tt_basis_slice Wt B' hs i (Pi.single k 1) X
  have hz : pdXV 0 0 (B'.basis i s) = B'.basis i s := by simp [pdXV]
  rw [hz] at hc0 hC0
  rw [tt_pdXV_single] at hc1 hC1
  have i1 := integrable_pdXV_mul hg X (α + Pi.single k 1) 0 hc0 hC0
  have i2 := integrable_pdXV_mul hg X α 0 hc1 hC1
  rw [integral_add i1 i2]
  have e0 : ∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W =
      Wt.φ X ^ α.abs * ∫ W, pdXV α 0 g X W * B'.basis i s X W := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only [Dab, miabs_zero, pow_zero, mul_one]; ring
  have e1 : ∫ W, B'.Dab Wt s (α + Pi.single k 1) 0 g X W * B'.basis i s X W =
      Wt.φ X ^ (α.abs + 1) * ∫ W, pdXV (α + Pi.single k 1) 0 g X W * B'.basis i s X W := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only [Dab, miabs_zero, pow_zero, mul_one, abs_add_single]; ring
  have e2 : ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single k 1) 0 (B'.basis i s) X W =
      Wt.φ X ^ (α.abs + 1) * ∫ W, pdXV α 0 g X W * pdX k (B'.basis i s) X W := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have h1 : MI.abs (Pi.single k 1) = 1 := by
      have := abs_add_single 0 k; rwa [zero_add, miabs_zero] at this
    simp only [Dab, miabs_zero, pow_zero, mul_one, h1, pow_one, tt_pdXV_single]; ring
  rw [e0, e1, e2, Iv]
  field_simp
  push_cast
  ring

/-! ### Pointwise bounds -/

/-- **A velocity moment of `D_{b,0}g`** against `|ψ| ≤ c⟨V̊⟩^N M₁^{1/2}`, `|b| ≤ n`:
`|∫ D_{b,0}g ψ|² ≤ c² C̄_s^{−(γ+3)θ} Iμ_N Σ_{|q|≤n} ∫Λ^θ|D_q g|²`. -/
theorem tt_moment_sq_le {θ : ℝ} (hθ : 0 ≤ Q.gain * θ) (B' : Background) (s : ℝ) {g : PhaseFn}
    (hg : Sm g) {n : ℕ} {b : MI} (hb : b.abs ≤ n) (X : Vel 3) (N : ℕ) {c : ℝ}
    {ψ : Vel 3 → ℝ} (hψc : Continuous ψ)
    (hψ : ∀ W, |ψ W| ≤ c * (bracket (B'.Vring s X W) ^ N * √(B'.M1 s X W))) :
    ENNReal.ofReal ((∫ W, B'.Dab Wt s b 0 g X W * ψ W) ^ 2) ≤
      ENNReal.ofReal (c ^ 2 / B'.Cs s X ^ ((Q.γ + 3) * θ)) * gaussMom N *
        ∑ q ∈ miPairs n, ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2) := by
  have hA := Finset.single_le_sum (f := fun q : MI × MI => ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ θ * B'.Dab Wt s q.1 q.2 g X W ^ 2)) (fun _ _ => zero_le)
      (mem_miPairs.2 (show (b, (0 : MI)).1.abs + (b, (0 : MI)).2.abs ≤ n by
        simp only; rw [miabs_zero]; omega))
  have hB := B'.lintegral_sq_div_lam_le Q hθ s X N hψ
  exact ((B'.sq_integral_le_lam Q θ s X (cont_Dab_slice B' Wt s b 0 hg X) hψc).trans
    (mul_le_mul' hA hB)).trans (le_of_eq (mul_comm _ _))

/-- From an `ℝ≥0∞` bound to a real one. -/
theorem tt_toReal_le {x A : ℝ} {G S : ℝ≥0∞} (hA : 0 ≤ A) (hG : G ≠ ⊤) (hS : S ≠ ⊤)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal A * G * S) : x ≤ A * G.toReal * S.toReal := by
  have hG0 : 0 ≤ G.toReal := ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  have e : ENNReal.ofReal A * G * S = ENNReal.ofReal (A * G.toReal * S.toReal) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hA hG0), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_toReal hG, ENNReal.ofReal_toReal hS]
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hG0) hS0)).1 h

/-- From a real bound `x ≤ K s²` to `ofReal x ≤ ofReal K S S`. -/
theorem tt_ofReal_le {x K : ℝ} (hK : 0 < K) {S : ℝ≥0∞}
    (h : S ≠ ⊤ → x ≤ K * S.toReal * S.toReal) :
    ENNReal.ofReal x ≤ ENNReal.ofReal K * S * S := by
  by_cases hS : S = ⊤
  · rw [hS, ENNReal.mul_top (by simpa using hK)]; simp
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  have e : ENNReal.ofReal K * S * S = ENNReal.ofReal (K * S.toReal * S.toReal) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hK.le hS0), ENNReal.ofReal_mul hK.le,
      ENNReal.ofReal_toReal hS]
  rw [e]
  exact ENNReal.ofReal_le_ofReal (h hS)

/-- **The constants**: Gaussian bounds for `D_{a,0}(VₖΦᵢ)` and `D_{a,0}Φᵢ` (`|a| ≤ |α| + 1`),
`C̄_s φ₁⁻¹ ≲ C̄_s^{(γ+3)/2}` (Lemma 6.1 (6.1b)) and `φ₁ ≲ ⟨X⟩`, `|∂ₖφ₁| ≲ 1`. -/
theorem tt_consts (hQ : TransportAdmissible Q B.r) (α : MI) (i : Fin 5) (k : Fin 3) :
    ∃ KV KP CW Cφ C1 : ℝ, 0 ≤ KV ∧ 0 ≤ KP ∧ 0 ≤ CW ∧ 0 ≤ Cφ ∧ 0 ≤ C1 ∧
      (∀ X, Wt.φ X ≤ Cφ * bracket X ∧ |fderiv ℝ Wt.φ X (EuclideanSpace.single k 1)| ≤ C1) ∧
      ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
      (∀ a : MI, a.abs ≤ α.abs + 1 → ∀ W,
        |B'.Dab Wt s a 0 (fun Y W => W k * B'.basis i s Y W) X W| ≤
          KV * B'.Cs s X * (bracket (B'.Vring s X W) ^ (2 * α.abs + 5) * √(B'.M1 s X W))) ∧
      (∀ a : MI, a.abs ≤ α.abs + 1 → ∀ W, |B'.Dab Wt s a 0 (B'.basis i s) X W| ≤
          KP * (bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) * √(B'.M1 s X W))) ∧
      B'.Cs s X * (Wt.φ X)⁻¹ ≤ CW * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := by
  set n := α.abs + 1
  choose KVf hKV0 hKVb using fun a : MI => B.VPhi_gauss Wt i k a
  choose KPf hKP0 hKPb using fun a : MI => Dab_basis_le B Wt i a 0
  obtain ⟨KV, hKVd⟩ : ∃ x, x = ∑ q ∈ miPairs n, KVf q.1 := ⟨_, rfl⟩
  obtain ⟨KP, hKPd⟩ : ∃ x, x = ∑ q ∈ miPairs n, KPf q.1 := ⟨_, rfl⟩
  have hKV : ∀ a : MI, a.abs ≤ n → KVf a ≤ KV := fun a ha => hKVd ▸
    le_sum_miPairs (f := KVf) hKV0 ha
  have hKP : ∀ a : MI, a.abs ≤ n → KPf a ≤ KP := fun a ha => hKPd ▸
    le_sum_miPairs (f := KPf) hKP0 ha
  have hKV0' : 0 ≤ KV := hKVd ▸ Finset.sum_nonneg fun _ _ => hKV0 _
  have hKP0' : 0 ≤ KP := hKPd ▸ Finset.sum_nonneg fun _ _ => hKP0 _
  obtain ⟨CL, hCL⟩ := B.lam_interp_linear Q hQ
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφb⟩ := SpAux.phi_bounds Wt
  have hCφ : 0 ≤ Cφ := by
    have h1 := (SymCalc.phi_pos Wt 0).trans_le (hφb 0).2.1
    have h2 := bracket_pos (0 : Vel 3)
    by_contra hn; push Not at hn; nlinarith
  refine ⟨KV, KP, |CL| / cφ, Cφ, C1, hKV0', hKP0', by positivity, hCφ, hC1, fun X => ?_,
    fun B' hB' s hs X => ⟨fun a ha W => ?_, fun a ha W => ?_, ?_⟩⟩
  · refine ⟨(hφb X).2.1, ?_⟩
    refine ((fderiv ℝ Wt.φ X).le_opNorm (EuclideanSpace.single k (1 : ℝ))).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact (hφb X).2.2
  · have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
    have hC := B'.Cs_pos s X
    refine (hKVb a B' hB' s hs X W).trans ?_
    have h1 : bracket (B'.Vring s X W) ^ (2 * a.abs + 3) ≤ bracket (B'.Vring s X W) ^ (2 * α.abs +
        5) :=
      pow_le_pow_right₀ hJ1 (by omega)
    gcongr
    exact hKV a ha
  · have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
    refine (hKPb a B' hB' s hs X W).trans ?_
    have h1 : bracket (B'.Vring s X W) ^ (2 * (a.abs + MI.abs 0 + 2)) ≤
        bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) := pow_le_pow_right₀ hJ1 (by
          rw [miabs_zero]; omega)
    calc KPf a * bracket (B'.Vring s X W) ^ (2 * (a.abs + MI.abs 0 + 2)) * √(B'.M1 s X W)
        ≤ KP * bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) * √(B'.M1 s X W) := by
          gcongr; exact hKP a ha
      _ = _ := by ring
  · have hC := B'.Cs_pos s X
    have hφ := SymCalc.phi_pos Wt X
    have hlin : B'.Cs s X * (bracket X)⁻¹ ≤ |CL| * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := by
      have h := hCL B' hB' s hs X (B'.Ubar X)
      have hv : B'.Vring s X (B'.Ubar X) = 0 := by simp [Vring]
      rw [hv, show bracket (0 : Vel 3) = 1 by simp [bracket], mul_one, Real.rpow_neg_one,
        SpAux.Lam_rpow, hv, show bracket (0 : Vel 3) = 1 by simp [bracket], Real.one_rpow,
        mul_one] at h
      have hU := norm_nonneg (B'.Ubar X)
      have hJ := bracket_pos X
      calc B'.Cs s X * (bracket X)⁻¹ ≤ (bracket X)⁻¹ * (1 + ‖B'.Ubar X‖ + B'.Cs s X) := by
            rw [mul_comm]; gcongr; linarith
        _ ≤ CL * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2)) := h
        _ ≤ _ := by gcongr; exact le_abs_self _
    have hφl : cφ * bracket X ≤ Wt.φ X := (hφb X).1
    have : (Wt.φ X)⁻¹ ≤ cφ⁻¹ * (bracket X)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by have := bracket_pos X; positivity) hφl
    calc B'.Cs s X * (Wt.φ X)⁻¹ ≤ B'.Cs s X * (cφ⁻¹ * (bracket X)⁻¹) := by gcongr
      _ = cφ⁻¹ * (B'.Cs s X * (bracket X)⁻¹) := by ring
      _ ≤ cφ⁻¹ * (|CL| * B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring

/-- `MI.abs (Pi.single k 1)` equals one. -/
theorem tt_abs_single (k : Fin 3) : MI.abs (Pi.single k 1) = 1 := by
  have := abs_add_single 0 k; rwa [zero_add, miabs_zero] at this

/-- The real arithmetic of `tt_main_sq`: `(a(cn + ι(M₁ + M₂)))² ≤ 3(C₀² + R + 1) A B ι² s²`. -/
theorem tt_arith {a cc n0 M1 M2 ip C₀ R A Bn s : ℝ}
    (ha : a ^ 2 ≤ A * s) (hcc : |cc| ≤ C₀ * ip) (hn : n0 ^ 2 ≤ Bn * s)
    (h1 : M1 ^ 2 ≤ R * (Bn * s)) (h2 : M2 ^ 2 ≤ Bn * s) :
    (a * (cc * n0 + ip * (M1 + M2))) ^ 2 ≤ 3 * (C₀ ^ 2 + R + 1) * A * Bn * ip ^ 2 * s ^ 2 := by
  have hAs : 0 ≤ A * s := (sq_nonneg a).trans ha
  have hBs : 0 ≤ Bn * s := (sq_nonneg n0).trans hn
  have hcc2 : cc ^ 2 ≤ C₀ ^ 2 * ip ^ 2 := by
    rw [← sq_abs cc, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcc 2
  have hy : (cc * n0 + ip * (M1 + M2)) ^ 2 ≤ 3 * (C₀ ^ 2 + R + 1) * ip ^ 2 * (Bn * s) := by
    have h3 : (cc * n0 + ip * (M1 + M2)) ^ 2 ≤
        3 * ((cc * n0) ^ 2 + (ip * M1) ^ 2 + (ip * M2) ^ 2) := by
      nlinarith [sq_nonneg (cc * n0 - ip * M1), sq_nonneg (cc * n0 - ip * M2),
        sq_nonneg (ip * M1 - ip * M2)]
    have hu : (cc * n0) ^ 2 ≤ C₀ ^ 2 * ip ^ 2 * (Bn * s) := by
      rw [mul_pow]; exact mul_le_mul hcc2 hn (sq_nonneg _) (by positivity)
    have hv : (ip * M1) ^ 2 ≤ ip ^ 2 * (R * (Bn * s)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hw : (ip * M2) ^ 2 ≤ ip ^ 2 * (Bn * s) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith
  rw [mul_pow]
  calc a ^ 2 * (cc * n0 + ip * (M1 + M2)) ^ 2
      ≤ (A * s) * (3 * (C₀ ^ 2 + R + 1) * ip ^ 2 * (Bn * s)) :=
        mul_le_mul ha hy (sq_nonneg _) hAs
    _ = _ := by ring

/-- Assume `0 ≤ P`, `0 ≤ A`, `0 ≤ gN`, `0 ≤ gM`, `0 ≤ Cs`, `0 < Cθ`, `0 ≤ ip`, `0 ≤ σ`, and `Cs *
ip ≤ CW * Cθ`. Then `P * (A * ((KV * Cs) ^ 2 / Cθ) * gN) * (KP ^ 2 / Cθ * gM) * ip ^ 2 * σ ^ 2` is
bounded above by `(P * (A * KV ^ 2 * gN) * (KP ^ 2 * gM) * CW ^ 2 + 1) * σ * σ`. -/
theorem tt_final {P A KV gN KP gM Cs Cθ ip CW σ : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) (hgN : 0 ≤ gN)
    (hgM : 0 ≤ gM) (hCs : 0 ≤ Cs) (hCθ : 0 < Cθ) (hip : 0 ≤ ip) (_hσ : 0 ≤ σ)
    (hW : Cs * ip ≤ CW * Cθ) :
    P * (A * ((KV * Cs) ^ 2 / Cθ) * gN) * (KP ^ 2 / Cθ * gM) * ip ^ 2 * σ ^ 2 ≤
      (P * (A * KV ^ 2 * gN) * (KP ^ 2 * gM) * CW ^ 2 + 1) * σ * σ := by
  have hq : (Cs * ip) ^ 2 / Cθ ^ 2 ≤ CW ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hCs hip) hW 2
  have e : P * (A * ((KV * Cs) ^ 2 / Cθ) * gN) * (KP ^ 2 / Cθ * gM) * ip ^ 2 * σ ^ 2 =
      (P * (A * KV ^ 2 * gN) * (KP ^ 2 * gM)) * ((Cs * ip) ^ 2 / Cθ ^ 2) * σ ^ 2 := by
    field_simp
  have h0 : 0 ≤ P * (A * KV ^ 2 * gN) * (KP ^ 2 * gM) := by positivity
  rw [e]
  calc _ ≤ (P * (A * KV ^ 2 * gN) * (KP ^ 2 * gM)) * CW ^ 2 * σ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg σ]

/-- **The integrand after the integration by parts, pointwise** (`θ = 1/2`):
`|f ∂ₖ(⟨X⟩^η φ₁^{2|α|}p)|² ≤ K ⟨X⟩^{2η} (Σ_{|q|≤|α|} ∫Λ^{1/2}|D_q g|²)²`. -/
theorem tt_main_sq (hQ : TransportAdmissible Q B.r) (α : MI) (i : Fin 5) (k : Fin 3)
    (l : List (Fin 3)) (hl : l.length = α.abs) (η : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g → ∀ X,
      ENNReal.ofReal (((Wt.φ X ^ α.abs *
          dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
        ((η * X k / bracket X ^ 2 +
            2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single k 1) / Wt.φ X)) *
            (∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W) +
          (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single k 1) 0 g X W * B'.basis i s X W) +
            ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single k 1) 0 (B'.basis i s) X W)))
          ^ 2) ≤
        ENNReal.ofReal K * (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) *
        (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) := by
  obtain ⟨KV, KP, CW, Cφ, C1, hKV, hKP, hCW, hCφ, hC1, hφX, hB⟩ := B.tt_consts Q Wt hQ α i k
  have hθ : 0 ≤ Q.gain * (1 / 2 : ℝ) := by have := hQ.three_lt_gain; positivity
  obtain ⟨n, hn⟩ : ∃ n, n = α.abs := ⟨_, rfl⟩
  obtain ⟨gN, hgN⟩ : ∃ x, x = (gaussMom (2 * n + 5)).toReal := ⟨_, rfl⟩
  obtain ⟨gM, hgM⟩ : ∃ x, x = (gaussMom (2 * (n + 3))).toReal := ⟨_, rfl⟩
  have hgN0 : 0 ≤ gN := hgN ▸ ENNReal.toReal_nonneg
  have hgM0 : 0 ≤ gM := hgM ▸ ENNReal.toReal_nonneg
  obtain ⟨C₀, hC₀⟩ : ∃ x, x = |η| * Cφ + 2 * n * C1 := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := hC₀ ▸ by positivity
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = 3 * (C₀ ^ 2 + 4 ^ (n + 1) + 1) * ((2 + 2 * 4 ^ n) *
    KV ^ 2 * gN) * (KP ^ 2 * gM) * CW ^ 2 := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ by positivity
  refine ⟨K₁ + 1, by linarith, fun B' hB' s hs g hg hm X => ?_⟩
  obtain ⟨hGb, hΦb, hW⟩ := hB B' hB' s hs X
  subst hn
  have hφ := SymCalc.phi_pos Wt X
  have hC := B'.Cs_pos s X
  have hJ := bracket_pos X
  obtain ⟨Cθ, hCθd⟩ : ∃ x, x = B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hCθ : 0 < Cθ := hCθd ▸ Real.rpow_pos_of_pos hC _
  rw [← hCθd] at hW
  -- the four `ℝ≥0∞` bounds
  have ha := coef_sq_le Q Wt hθ B' s hg (sm_VPhi B' s i k) (B.locPoly_VPhi Wt hB' hs i k) l X
    (2 * α.abs + 5) (c := KV * B'.Cs s X) (fun a ha W => hGb a (by omega) W)
  rw [hl, ← hCθd] at ha
  have hΦ0 : ∀ W, |B'.basis i s X W| ≤ KP * (bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) *
      √(B'.M1 s X W)) := fun W => by
    have := hΦb 0 (by rw [miabs_zero]; omega) W; rwa [Dab_zero] at this
  have hn0 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs) (b := α) le_rfl X
    (2 * (α.abs + 3)) (contDiff_slice (sm_basis B' i s) X).continuous hΦ0
  have hM2 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs) (b := α) le_rfl X
    (2 * (α.abs + 3)) (cont_Dab_slice B' Wt s _ 0 (sm_basis B' i s) X)
    (hΦb (Pi.single k 1) (by rw [tt_abs_single]; omega))
  rw [← hCθd] at hn0 hM2
  have hmic := micro_moment_eq Wt hs hg hm i (k :: lX α) X
  rw [cnt_cons, cnt_lX] at hmic
  have hr := rest_sq_le Q Wt hθ B' s hg.1 (sm_basis B' i s) (k :: lX α) X (2 * (α.abs + 3))
    (c := KP) (fun a ha W => hΦb a (by simp only [List.length_cons, length_lX] at ha; omega) W)
  simp only [List.length_cons, length_lX, Nat.add_sub_cancel] at hr
  rw [← neg_eq_iff_eq_neg.mpr hmic, ← hCθd, neg_sq,
    ← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hr
  -- to real numbers
  refine tt_ofReal_le (by linarith) fun hS => ?_
  have hgNt : gaussMom (2 * α.abs + 5) ≠ ⊤ := (gaussMom_lt_top _).ne
  have hgMt : gaussMom (2 * (α.abs + 3)) ≠ ⊤ := (gaussMom_lt_top _).ne
  have ha' := tt_toReal_le (by positivity) hgNt hS ha
  have hn0' := tt_toReal_le (by positivity) hgMt hS hn0
  have hM2' := tt_toReal_le (by positivity) hgMt hS hM2
  have hr' := tt_toReal_le (by positivity) hgMt hS hr
  rw [← hgN] at ha'
  rw [← hgM] at hn0' hM2' hr'
  obtain ⟨σ, hσ⟩ : ∃ x, x = (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)).toReal := ⟨_, rfl⟩
  rw [← hσ] at ha' hn0' hM2' hr' ⊢
  have hσ0 : 0 ≤ σ := hσ ▸ ENNReal.toReal_nonneg
  -- the coefficient `ηXₖ/⟨X⟩² + 2|α|∂ₖφ₁/φ₁`
  have hcc : |η * X k / bracket X ^ 2 +
      2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single k 1) / Wt.φ X)| ≤
      C₀ * (Wt.φ X)⁻¹ := by
    obtain ⟨hφC, hdφ⟩ := hφX X
    have hXk : |X k| ≤ bracket X := by
      refine le_trans ?_ (norm_le_bracket X)
      have := PiLp.norm_apply_le X k
      simpa [Real.norm_eq_abs] using this
    have h1 : |η * X k / bracket X ^ 2| ≤ |η| * Cφ * (Wt.φ X)⁻¹ := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < bracket X ^ 2)]
      rw [div_le_iff₀ (by positivity)]
      have h2 : bracket X ≤ Cφ * (Wt.φ X)⁻¹ * bracket X ^ 2 := by
        have e : Cφ * (Wt.φ X)⁻¹ * bracket X ^ 2 = bracket X * ((Cφ * bracket X) / Wt.φ X) := by
          field_simp
        rw [e]
        exact le_mul_of_one_le_right hJ.le ((one_le_div hφ).2 hφC)
      calc |η| * |X k| ≤ |η| * bracket X := by gcongr
        _ ≤ |η| * (Cφ * (Wt.φ X)⁻¹ * bracket X ^ 2) := by gcongr
        _ = _ := by ring
    have h3 : |2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single k 1) / Wt.φ X)| ≤
        2 * α.abs * C1 * (Wt.φ X)⁻¹ := by
      rw [abs_mul, abs_div, abs_of_pos hφ, abs_of_nonneg (by positivity), div_eq_mul_inv,
        mul_assoc (2 * (α.abs : ℝ)) C1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdφ (inv_nonneg.2 hφ.le))
        (by positivity)
    rw [hC₀]
    calc _ ≤ |η * X k / bracket X ^ 2| +
          |2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single k 1) / Wt.φ X)| :=
          abs_add_le _ _
      _ ≤ _ := by linarith
  have key := tt_arith (R := (4 : ℝ) ^ (α.abs + 1))
    (M1 := ∫ W, B'.Dab Wt s (α + Pi.single k 1) 0 g X W * B'.basis i s X W) ha' hcc hn0'
    (by push_cast at hr'; linarith) hM2'
  refine key.trans ?_
  rw [hK₁]
  exact tt_final (by positivity) (by positivity) hgN0 hgM0 hC.le hCθ (inv_nonneg.2 hφ.le) hσ0 hW

/-- If `a ^ 2 ≤ A * s` and `n0 ^ 2 ≤ Bn * s`, then `(a * (ip * n0)) ^ 2` is bounded above by `1 *
A * Bn * ip ^ 2 * s ^ 2`. -/
theorem tt_arith2 {a ip n0 A Bn s : ℝ} (ha : a ^ 2 ≤ A * s) (hn : n0 ^ 2 ≤ Bn * s) :
    (a * (ip * n0)) ^ 2 ≤ 1 * A * Bn * ip ^ 2 * s ^ 2 := by
  have hAs : 0 ≤ A * s := (sq_nonneg a).trans ha
  have h1 : (ip * n0) ^ 2 ≤ ip ^ 2 * (Bn * s) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  rw [mul_pow]
  calc a ^ 2 * (ip * n0) ^ 2 ≤ (A * s) * (ip ^ 2 * (Bn * s)) :=
        mul_le_mul ha h1 (sq_nonneg _) hAs
    _ = _ := by ring

/-- **The integrand before the integration by parts** (for its integrability), with the bounds
at order `|α| + 1`:
`|(φ₁^{|α|+1}∂ₖ∂^l m)(φ₁⁻¹⟨D_{α,0}g, Φᵢ⟩)|² ≤ K (Σ_{|q|≤|α|+1} ∫Λ^{1/2}|D_q g|²)²`. -/
theorem tt_aux_sq (hQ : TransportAdmissible Q B.r) (α : MI) (i : Fin 5) (k : Fin 3)
    (l : List (Fin 3)) (hl : l.length = α.abs) :
    ∃ K : ℝ, 0 < K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ η g, IsPhaseRegular η g → ∀ X,
      ENNReal.ofReal (((Wt.φ X ^ (k :: l).length *
          dXL (k :: l) (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
        ((Wt.φ X)⁻¹ * ∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W)) ^ 2) ≤
        ENNReal.ofReal K * (∑ q ∈ miPairs (α.abs + 1), ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) *
        (∑ q ∈ miPairs (α.abs + 1), ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) := by
  obtain ⟨KV, KP, CW, -, -, hKV, hKP, hCW, -, -, -, hB⟩ := B.tt_consts Q Wt hQ α i k
  have hθ : 0 ≤ Q.gain * (1 / 2 : ℝ) := by have := hQ.three_lt_gain; positivity
  obtain ⟨gN, hgN⟩ : ∃ x, x = (gaussMom (2 * α.abs + 5)).toReal := ⟨_, rfl⟩
  obtain ⟨gM, hgM⟩ : ∃ x, x = (gaussMom (2 * (α.abs + 3))).toReal := ⟨_, rfl⟩
  have hgN0 : 0 ≤ gN := hgN ▸ ENNReal.toReal_nonneg
  have hgM0 : 0 ≤ gM := hgM ▸ ENNReal.toReal_nonneg
  refine ⟨1 * ((2 + 2 * 4 ^ (α.abs + 1)) * KV ^ 2 * gN) * (KP ^ 2 * gM) * CW ^ 2 + 1,
    by positivity, fun B' hB' s hs η g hg X => ?_⟩
  obtain ⟨hGb, hΦb, hW⟩ := hB B' hB' s hs X
  have hφ := SymCalc.phi_pos Wt X
  have hC := B'.Cs_pos s X
  obtain ⟨Cθ, hCθd⟩ : ∃ x, x = B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hCθ : 0 < Cθ := hCθd ▸ Real.rpow_pos_of_pos hC _
  rw [← hCθd] at hW
  have ha := coef_sq_le Q Wt hθ B' s hg (sm_VPhi B' s i k) (B.locPoly_VPhi Wt hB' hs i k)
    (k :: l) X (2 * α.abs + 5) (c := KV * B'.Cs s X)
    (fun a ha W => hGb a (by simp only [List.length_cons] at ha; omega) W)
  simp only [List.length_cons, hl] at ha
  rw [← hCθd] at ha
  have hΦ0 : ∀ W, |B'.basis i s X W| ≤ KP * (bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) *
      √(B'.M1 s X W)) := fun W => by
    have := hΦb 0 (by rw [miabs_zero]; omega) W; rwa [Dab_zero] at this
  have hn0 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs + 1) (b := α) (by omega) X
    (2 * (α.abs + 3)) (contDiff_slice (sm_basis B' i s) X).continuous hΦ0
  rw [← hCθd] at hn0
  refine tt_ofReal_le (by positivity) fun hS => ?_
  have ha' := tt_toReal_le (by positivity) (gaussMom_lt_top _).ne hS ha
  have hn0' := tt_toReal_le (by positivity) (gaussMom_lt_top _).ne hS hn0
  rw [← hgN] at ha'
  rw [← hgM] at hn0'
  have hσ0 := (ENNReal.toReal_nonneg (a := ∑ q ∈ miPairs (α.abs + 1), ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)))
  simp only [List.length_cons, hl]
  refine (tt_arith2 (ip := (Wt.φ X)⁻¹) ha' hn0').trans ?_
  exact tt_final zero_le_one (by positivity) hgN0 hgM0 hC.le hCθ (inv_nonneg.2 hφ.le) hσ0 hW

/-- **The product `f G` without derivative** (for its integrability), with `θ = 0`
(`C̄_s` is bounded): `|(φ₁^{|α|}∂^l m)⟨D_{α,0}g, Φᵢ⟩|² ≤ K (Σ_{|q|≤|α|} ∫|D_q g|²)²`. -/
theorem tt_zero_sq (α : MI) (i : Fin 5) (k : Fin 3) (l : List (Fin 3)) (hl : l.length = α.abs) :
    ∃ K : ℝ, 0 < K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ η g, IsPhaseRegular η g → ∀ X,
      ENNReal.ofReal (((Wt.φ X ^ α.abs *
          dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
        (1 * ∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W)) ^ 2) ≤
        ENNReal.ofReal K * (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ (0 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) *
        (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
          (B'.Lam Q s X W ^ (0 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = α.abs + 1 := ⟨_, rfl⟩
  choose KVf hKV0 hKVb using fun a : MI => B.VPhi_gauss Wt i k a
  choose KPf hKP0 hKPb using fun a : MI => Dab_basis_le B Wt i a 0
  obtain ⟨KV, hKVd⟩ : ∃ x, x = ∑ q ∈ miPairs n, KVf q.1 := ⟨_, rfl⟩
  obtain ⟨KP, hKPd⟩ : ∃ x, x = ∑ q ∈ miPairs n, KPf q.1 := ⟨_, rfl⟩
  have hKV : ∀ a : MI, a.abs ≤ n → KVf a ≤ KV := fun a ha => hKVd ▸
    le_sum_miPairs (f := KVf) hKV0 ha
  have hKP : ∀ a : MI, a.abs ≤ n → KPf a ≤ KP := fun a ha => hKPd ▸
    le_sum_miPairs (f := KPf) hKP0 ha
  have hKV0' : 0 ≤ KV := hKVd ▸ Finset.sum_nonneg fun _ _ => hKV0 _
  have hKP0' : 0 ≤ KP := hKPd ▸ Finset.sum_nonneg fun _ _ => hKP0 _
  obtain ⟨c0, Kc, -, hKc, hCsb⟩ := SpAux.Cs_bounds B
  have hθ : 0 ≤ Q.gain * (0 : ℝ) := by simp
  obtain ⟨gN, hgN⟩ : ∃ x, x = (gaussMom (2 * α.abs + 5)).toReal := ⟨_, rfl⟩
  obtain ⟨gM, hgM⟩ : ∃ x, x = (gaussMom (2 * (α.abs + 3))).toReal := ⟨_, rfl⟩
  have hgN0 : 0 ≤ gN := hgN ▸ ENNReal.toReal_nonneg
  have hgM0 : 0 ≤ gM := hgM ▸ ENNReal.toReal_nonneg
  refine ⟨1 * ((2 + 2 * 4 ^ α.abs) * KV ^ 2 * gN) * (KP ^ 2 * gM) * Kc ^ 2 + 1,
    by positivity, fun B' hB' s hs η g hg X => ?_⟩
  have hC := B'.Cs_pos s X
  have hCs1 : B'.Cs s X ^ ((Q.γ + 3) * (0 : ℝ)) = 1 := by rw [mul_zero, Real.rpow_zero]
  have hGb : ∀ a : MI, a.abs ≤ α.abs → ∀ W,
      |B'.Dab Wt s a 0 (fun Y W => W k * B'.basis i s Y W) X W| ≤
        KV * B'.Cs s X * (bracket (B'.Vring s X W) ^ (2 * α.abs + 5) * √(B'.M1 s X W)) := by
    intro a ha W
    have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
    refine (hKVb a B' hB' s hs X W).trans ?_
    have h1 : bracket (B'.Vring s X W) ^ (2 * a.abs + 3) ≤ bracket (B'.Vring s X W) ^ (2 * α.abs +
        5) :=
      pow_le_pow_right₀ hJ1 (by omega)
    gcongr
    exact hKV a (by omega)
  have hΦ0 : ∀ W, |B'.basis i s X W| ≤ KP * (bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) *
      √(B'.M1 s X W)) := by
    intro W
    have hJ1 : 1 ≤ bracket (B'.Vring s X W) := one_le_bracket _
    have h := hKPb 0 B' hB' s hs X W
    rw [Dab_zero, miabs_zero] at h
    refine h.trans ?_
    have h1 : bracket (B'.Vring s X W) ^ (2 * (0 + 0 + 2)) ≤
        bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) := pow_le_pow_right₀ hJ1 (by omega)
    calc KPf 0 * bracket (B'.Vring s X W) ^ (2 * (0 + 0 + 2)) * √(B'.M1 s X W)
        ≤ KP * bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) * √(B'.M1 s X W) := by
          gcongr; exact hKP 0 (by rw [miabs_zero]; omega)
      _ = _ := by ring
  have ha := coef_sq_le Q Wt hθ B' s hg (sm_VPhi B' s i k) (B.locPoly_VPhi Wt hB' hs i k) l X
    (2 * α.abs + 5) (c := KV * B'.Cs s X) (fun a ha W => hGb a (by omega) W)
  rw [hl, hCs1] at ha
  have hn0 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs) (b := α) le_rfl X
    (2 * (α.abs + 3)) (contDiff_slice (sm_basis B' i s) X).continuous hΦ0
  rw [hCs1] at hn0
  refine tt_ofReal_le (by positivity) fun hS => ?_
  have ha' := tt_toReal_le (by positivity) (gaussMom_lt_top _).ne hS ha
  have hn0' := tt_toReal_le (by positivity) (gaussMom_lt_top _).ne hS hn0
  rw [← hgN] at ha'
  rw [← hgM] at hn0'
  have hσ0 := (ENNReal.toReal_nonneg (a := ∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ (0 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)))
  refine (tt_arith2 (ip := 1) ha' hn0').trans ?_
  exact tt_final zero_le_one (by positivity) hgN0 hgM0 hC.le one_pos zero_le_one hσ0
    (by rw [mul_one, mul_one]; exact (hCsb B' hB' s X).2 hs)

/-! ### Integration in `X` -/

/-- If `g` is jointly smooth, then the map `fun X => ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ *
B'.Dab Wt s q.1 q.2 g X V ^ 2)` is measurable. -/
theorem tt_meas1 (B' : Background) (s θ : ℝ) {g : PhaseFn} (hg : Sm g) (q : MI × MI) :
    Measurable fun X => ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) :=
  (ENNReal.measurable_ofReal.comp (((B'.continuous_Lam_ml Q s).rpow_const fun p =>
    Or.inl (B'.Lam_pos_pt Q s p.1 p.2).ne').mul ((SpAux.continuous_Dab B' Wt s q.1 q.2
      hg).pow 2)).measurable).lintegral_prod_right'

/-- If `g` is jointly smooth, then `∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q` belongs to
`miPairs n, ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) = ∑ q ∈
miPairs n, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ θ *
B'.Dab Wt s q.1 q.2 g X V ^ 2)`. -/
theorem tt_lintegral_sum (B' : Background) (s θ η : ℝ) {g : PhaseFn} (hg : Sm g) (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) =
    ∑ q ∈ miPairs n, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) := by
  simp_rw [Finset.mul_sum]
  exact lintegral_finsetSum' _ fun q _ =>
    ((measurable_ofReal_bracket η).mul (B'.tt_meas1 Q Wt s θ hg q)).aemeasurable

/-- `∫⟨X⟩^η Σ_{|q|≤n} ∫Λ^θ|D_q g|² < ∞` for `0 < θ < 1`. -/
theorem tt_fin_lam {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (B' : Background) {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 g X V ^ 2) < ⊤ := by
  obtain ⟨C, -, hint⟩ := sum_lintegral_lam_le Q Wt h0 h1
  rw [B'.tt_lintegral_sum Q Wt s θ η hg.1 n]
  exact (hint B' s η hs g hg _ _ le_rfl).trans_lt ENNReal.ofReal_lt_top

/-- `∫⟨X⟩^η Σ_{|q|≤n} ∫|D_q g|² < ∞`. -/
theorem tt_fin_zero (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ (0 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2) < ⊤ := by
  rw [B'.tt_lintegral_sum Q Wt s 0 η hg.1 n]
  refine ENNReal.sum_lt_top.2 fun q _ => ?_
  have h := YNormSq_lt_top_ml (B'.isPhaseRegular_Dab Wt hg hs q.1 q.2)
  simpa only [Real.rpow_zero, one_mul, YNormSq] using h

/-- **Integrating `|F|² ≤ K S²`** (`θ = 1/2`): `|∫⟨X⟩^η F| ≤ C √K N^{1/2} L^{1/2}`. -/
theorem tt_abs_integral_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B' : Background) (s η : ℝ), 0 ≤ s →
    ∀ g, IsPhaseRegular η g → ∀ K : ℝ, 0 ≤ K → ∀ F : Vel 3 → ℝ,
    (∀ X, ENNReal.ofReal (F X ^ 2) ≤ ENNReal.ofReal K *
      (∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
        (B'.Lam Q s X V ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2)) *
      (∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
        (B'.Lam Q s X V ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2))) →
    |∫ X, bracket X ^ η * F X| ≤ C * √K *
      ((∑ q ∈ miPairs n, (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) *
        (∑ q ∈ miPairs n, (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
          (1 / 2 : ℝ)) := by
  obtain ⟨Ci, hCi, hint⟩ := sum_lintegral_lam_le Q Wt (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨(miPairs n).card * Ci ^ (1 / 2 : ℝ), by positivity,
    fun B' s η hs g hg K hK F hF => ?_⟩
  have hSm := B'.tt_meas1 Q Wt s (1 / 2) hg.1
  have key := ofReal_abs_integral_le_of_sq η (Finset.measurable_sum _ fun q _ => hSm q)
    (Finset.measurable_sum _ fun q _ => hSm q) hF
  obtain ⟨Nr, hNr⟩ : ∃ x, x = ∑ q ∈ miPairs n, (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal :=
    ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x, x = ∑ q ∈ miPairs n,
      (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal := ⟨_, rfl⟩
  rw [← hNr, ← hLr]
  have hN0 : 0 ≤ Nr := hNr ▸ Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hL0 : 0 ≤ Lr := hLr ▸ Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (miPairs n).card * Ci ^ (1 / 2 : ℝ) *
      (Nr ^ (1 / 2 : ℝ) * Lr ^ (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ by positivity
  have hS : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2) ≤ ENNReal.ofReal P := by
    rw [B'.tt_lintegral_sum Q Wt s _ η hg.1 n]
    refine (hint B' s η hs g hg (miPairs n) (miPairs n) le_rfl).trans (le_of_eq ?_)
    rw [← hNr, ← hLr, hP]; norm_num; ring_nf
  have key2 : ENNReal.ofReal |∫ X, bracket X ^ η * F X| ≤ ENNReal.ofReal (√K * (√P * √P)) := by
    refine key.trans ?_
    rw [ofReal_rpow_half hK, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
    · rw [← ofReal_rpow_half hP0]; exact ENNReal.rpow_le_rpow hS (by norm_num)
    · rw [← ofReal_rpow_half hP0]; exact ENNReal.rpow_le_rpow hS (by norm_num)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), Real.mul_self_sqrt hP0] at key2
  refine key2.trans (le_of_eq ?_)
  rw [hP]; ring


/-- If `J ≠ 0` and `φ ≠ 0`, then `J⁻¹ * (d * (J * (φ ^ (2 * n) * p)))` equals `(φ ^ (n + 1) * d) *
(φ⁻¹ * (φ ^ n * p))`. -/
theorem tt_alg1 {J φ d p : ℝ} (n : ℕ) (hJ : J ≠ 0) (hφ : φ ≠ 0) :
    J⁻¹ * (d * (J * (φ ^ (2 * n) * p))) = (φ ^ (n + 1) * d) * (φ⁻¹ * (φ ^ n * p)) := by
  field_simp; ring

/-- If `J ≠ 0`, then `J⁻¹ * (f * (J * A * Y))` equals `(A * f) * Y`. -/
theorem tt_alg2 {J f A Y : ℝ} (hJ : J ≠ 0) : J⁻¹ * (f * (J * A * Y)) = (A * f) * Y := by
  field_simp

/-- If `J ≠ 0`, then `J⁻¹ * (f * (J * (φ ^ (2 * n) * p)))` equals `(φ ^ n * f) * (1 * (φ ^ n *
p))`. -/
theorem tt_alg3 {J φ f p : ℝ} (n : ℕ) (hJ : J ≠ 0) :
    J⁻¹ * (f * (J * (φ ^ (2 * n) * p))) = (φ ^ n * f) * (1 * (φ ^ n * p)) := by
  field_simp; ring

/-! ### One top term -/

/-- **One top term** (BCGJVY (6.17)): for `|l| = |α|` and micro `g`,
`|∫⟨X⟩^η ∫(φ₁^{|α|+1}∂^l∂ₖ⟨g, VₖΦᵢ⟩_V)(φ₁⁻¹Φᵢ)D_{α,0}g| ≲ N^{1/2}L^{1/2}`, with `N`, `L` the sums of
`‖D_q g‖²_{Y_η}`, `‖D_q g‖²_{Y_{Λ,η}}` over `|q| ≤ |α|`. -/
theorem top_single_le (hQ : TransportAdmissible Q B.r) (α : MI) (i : Fin 5) (k : Fin 3)
    (l : List (Fin 3)) (hl : l.length = α.abs) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      Integrable (fun X => bracket X ^ η * ∫ V, (Wt.φ X ^ (l ++ [k]).length *
          dXL (l ++ [k]) (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
          ((Wt.φ X)⁻¹ * B'.Dab Wt s 0 0 (B'.basis i s) X V) * B'.Dab Wt s α 0 g X V) ∧
      |∫ X, bracket X ^ η * ∫ V, (Wt.φ X ^ (l ++ [k]).length *
          dXL (l ++ [k]) (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
          ((Wt.φ X)⁻¹ * B'.Dab Wt s 0 0 (B'.basis i s) X V) * B'.Dab Wt s α 0 g X V| ≤
        C * ((∑ q ∈ miPairs α.abs, (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) *
          (∑ q ∈ miPairs α.abs, (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 / 2 : ℝ)) := by
  obtain ⟨K1, hK1, h1⟩ := B.tt_main_sq Q Wt hQ α i k l hl η
  obtain ⟨K2, hK2, h2⟩ := B.tt_aux_sq Q Wt hQ α i k l hl
  obtain ⟨K3, hK3, h3⟩ := B.tt_zero_sq Q Wt α i k l hl
  obtain ⟨Ca, hCa, hA⟩ := tt_abs_integral_le Q Wt α.abs
  refine ⟨Ca * √K1, fun B' hB' s hs g hg hm => ?_⟩
  have hmS : ContDiff ℝ ∞ (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) :=
    (LDX_mul hg (sm_VPhi B' s i k) (B.locPoly_VPhi Wt hB' hs i k)).contDiff
  have hf := contDiff_dXL hmS l
  have hp : ContDiff ℝ ∞ (Iv fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) :=
    (LDX_mul (regular_pdXV hg α 0) (sm_basis B' i s) (Background.locPoly_basis Wt B' hs i)).contDiff
  have hG : ContDiff ℝ ∞ (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
      Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) :=
    (contDiff_bracket_rpow η).mul ((Wt.contDiff.pow _).mul hp)
  have hJ : ∀ X : Vel 3, 0 < bracket X ^ η := fun X => Real.rpow_pos_of_pos (bracket_pos X) η
  -- the integrand as `∂ₖf · G`
  have eT : ∀ X : Vel 3, bracket X ^ η * ∫ V, (Wt.φ X ^ (l ++ [k]).length *
      dXL (l ++ [k]) (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
      ((Wt.φ X)⁻¹ * B'.Dab Wt s 0 0 (B'.basis i s) X V) * B'.Dab Wt s α 0 g X V =
      fderiv ℝ (dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W))) X
        (EuclideanSpace.single k 1) * (bracket X ^ η * (Wt.φ X ^ (2 * α.abs) *
          Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X)) := fun X => by
    rw [tt_term_eq Wt B' s α i k l hl hmS X]; ring
  have hcf : Continuous fun X => fderiv ℝ (dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)))
      X (EuclideanSpace.single k 1) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcG : Continuous fun X => fderiv ℝ (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
      Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) X (EuclideanSpace.single k 1) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcJ : Continuous fun X : Vel 3 => (bracket X ^ η)⁻¹ :=
    (contDiff_bracket_rpow η).continuous.inv₀ fun X => (hJ X).ne'
  -- integrability of the three products
  have I1 : Integrable fun X => fderiv ℝ (dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)))
      X (EuclideanSpace.single k 1) * (bracket X ^ η * (Wt.φ X ^ (2 * α.abs) *
        Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X)) := by
    have hfin := B'.tt_fin_lam Q Wt (θ := 1 / 2) (by norm_num) (by norm_num) hs hg (α.abs + 1)
    have h := integrable_of_sq_bound η (F := fun X => (bracket X ^ η)⁻¹ *
        (fderiv ℝ (dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W))) X
          (EuclideanSpace.single k 1) * (bracket X ^ η * (Wt.φ X ^ (2 * α.abs) *
            Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X))))
      (hcJ.mul (hcf.mul hG.continuous)).aestronglyMeasurable
      (Finset.measurable_sum _ fun q _ => B'.tt_meas1 Q Wt s (1 / 2) hg.1 q) (K := K2)
      (fun X => by
        beta_reduce
        rw [tt_alg1 α.abs (hJ X).ne' (SymCalc.phi_pos Wt X).ne', ← tt_n0_eq Wt B' s g α i X]
        have h := h2 B' hB' s hs η g hg X
        simp only [List.length_cons, hl] at h
        exact h) hfin hfin
    refine h.congr (Filter.Eventually.of_forall fun X => ?_)
    exact mul_inv_cancel_left₀ (hJ X).ne' _
  have I2 : Integrable fun X => dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X *
      fderiv ℝ (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
        Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) X (EuclideanSpace.single k 1) := by
    have hfin := B'.tt_fin_lam Q Wt (θ := 1 / 2) (by norm_num) (by norm_num) hs hg α.abs
    have h := integrable_of_sq_bound η (F := fun X => (bracket X ^ η)⁻¹ *
        (dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X *
          fderiv ℝ (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
            Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) X (EuclideanSpace.single k 1)))
      (hcJ.mul (hf.continuous.mul hcG)).aestronglyMeasurable
      (Finset.measurable_sum _ fun q _ => B'.tt_meas1 Q Wt s (1 / 2) hg.1 q) (K := K1)
      (fun X => by
        beta_reduce
        rw [tt_fderiv_eq Wt B' hs hg α i k X, tt_alg2 (hJ X).ne']
        exact h1 B' hB' s hs g hg hm X) hfin hfin
    refine h.congr (Filter.Eventually.of_forall fun X => ?_)
    exact mul_inv_cancel_left₀ (hJ X).ne' _
  have I3 : Integrable fun X => dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X *
      (bracket X ^ η * (Wt.φ X ^ (2 * α.abs) *
        Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X)) := by
    have hfin := B'.tt_fin_zero Q Wt hs hg α.abs
    have h := integrable_of_sq_bound η (F := fun X => (bracket X ^ η)⁻¹ *
        (dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X *
          (bracket X ^ η * (Wt.φ X ^ (2 * α.abs) *
            Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) X))))
      (hcJ.mul (hf.continuous.mul hG.continuous)).aestronglyMeasurable
      (Finset.measurable_sum _ fun q _ => B'.tt_meas1 Q Wt s 0 hg.1 q) (K := K3)
      (fun X => by
        beta_reduce
        rw [tt_alg3 α.abs (hJ X).ne', ← tt_n0_eq Wt B' s g α i X]
        exact h3 B' hB' s hs η g hg X) hfin hfin
    refine h.congr (Filter.Eventually.of_forall fun X => ?_)
    exact mul_inv_cancel_left₀ (hJ X).ne' _
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable I1 I2 I3
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hG.differentiable (by simp) x)
  refine ⟨I1.congr (Filter.Eventually.of_forall fun X => (eT X).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall eT), ← neg_neg (∫ X, _ * _), ← hIBP,
    abs_neg]
  have e2 : ∀ X, dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X *
      fderiv ℝ (fun Y => bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
        Iv (fun Y W => pdXV α 0 g Y W * B'.basis i s Y W) Y)) X (EuclideanSpace.single k 1) =
      bracket X ^ η * ((Wt.φ X ^ α.abs *
          dXL l (Iv fun Y W => g Y W * (W k * B'.basis i s Y W)) X) *
        ((η * X k / bracket X ^ 2 +
            2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single k 1) / Wt.φ X)) *
            (∫ W, B'.Dab Wt s α 0 g X W * B'.basis i s X W) +
          (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single k 1) 0 g X W * B'.basis i s X W) +
            ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single k 1) 0 (B'.basis i s) X W))) :=
    fun X => by rw [tt_fderiv_eq Wt B' hs hg α i k X]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e2)]
  refine (hA B' s η hs g hg K1 hK1.le _ (h1 B' hB' s hs g hg hm)).trans (le_of_eq ?_)
  ring

/-! ### The top-order terms -/

/-- **A top term is one of `top_single_le`**: `t ∈ topS α β` forces `β = 0` and
`t = (i, k, o)` with `|(lstPart α o).1| = |α|`, `(lstPart α o).2 = 0`. -/
theorem tt_topS_single (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) (t : TIdx α) :
    ∃ C : ℝ, t ∈ topS α β → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      Integrable (fun X => bracket X ^ η * ∫ V, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V) ∧
      |∫ X, bracket X ^ η * ∫ V, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V| ≤
        C * ((∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 - 1 / 2 : ℝ) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ)) := by
  rcases t with ⟨i, k, o⟩ | ⟨i, o⟩
  · by_cases ht : (Sum.inl (i, k, o) : TIdx α) ∈ topS α β
    · have h1 := (Finset.mem_filter.1 ht).2
      have h2 := lstPart_abs α o
      simp only [lT, List.length_append, List.length_singleton] at h1
      have hβ : β = 0 := FMAux.MI_eq_zero (by omega)
      have hb : (lstPart α o).2 = 0 := FMAux.MI_eq_zero (by omega)
      have hl : (lstPart α o).1.length = α.abs := by omega
      subst hβ
      obtain ⟨C, hC⟩ := B.top_single_le Q Wt hQ α i k (lstPart α o).1 hl η
      refine ⟨C, fun _ B' hB' s hs g hg hm => ?_⟩
      simp only [lT, GT, ψT, hb, miabs_zero, add_zero,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact hC B' hB' s hs g hg hm
    · exact ⟨0, fun h => absurd h ht⟩
  · refine ⟨0, fun h => ?_⟩
    have h1 := (Finset.mem_filter.1 h).2
    have h2 := lstPart_abs α o
    simp only [lT] at h1
    omega

/-- **The top-order terms (`β = 0`)**: the statement of `top_terms_le` (`ProjTransport.lean`),
proved from `top_single_le`. -/
theorem top_terms_le_ml (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      Integrable (fun X => bracket X ^ η * ∫ V, ∑ t ∈ topS α β, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V) ∧
      |∫ X, bracket X ^ η * ∫ V, ∑ t ∈ topS α β, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V| ≤
        C * (∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 - 1 / 2 : ℝ) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) := by
  choose C hC using B.tt_topS_single Q Wt hQ α β η
  refine ⟨∑ t ∈ topS α β, C t, fun B' hB' s hs g hg hm => ?_⟩
  have e : ∀ X : Vel 3, bracket X ^ η * ∫ V, ∑ t ∈ topS α β, (Wt.φ X ^ (lT α t).length *
      dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
      B'.Dab Wt s α β g X V = ∑ t ∈ topS α β, bracket X ^ η * ∫ V, (Wt.φ X ^ (lT α t).length *
      dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
      B'.Dab Wt s α β g X V := fun X => by
    rw [integral_finsetSum _ fun t _ => B.integrable_term Wt hB' hs hg α β X t _, Finset.mul_sum]
  have hi : ∀ t ∈ topS α β, Integrable (fun X => bracket X ^ η * ∫ V, (Wt.φ X ^ (lT α t).length *
      dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
      B'.Dab Wt s α β g X V) := fun t ht => (hC t ht B' hB' s hs g hg hm).1
  simp_rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [mul_assoc]
  exact (hC t ht B' hB' s hs g hg hm).2

/-- **The top-order terms (`β = 0`)**: `Σᵢₖ ∫⟨X⟩^η φ₁^{|α|}∂^α∂ₖ⟨g, VₖΦᵢ⟩ ⟨Φᵢ, D_{α,0}g⟩`
carries `|α| + 1` derivatives on `g`. BCGJVY (proof of Lemma 6.8, (6.17)): integrate by parts in
`Xₖ`; then `∂ₖ⟨Φᵢ, D_{α,0}g⟩_V` is of order `|α|` since `g` is micro
(`micro_moment_eq` with the list of `α + eₖ`, `rest_sq_le`), and all factors are estimated as in
`good_terms_sq`. Proved as `top_terms_le_ml` (W14-C22a; moved here from `ProjTransport.lean`
2026-11-17 because the proof uses that file's definitions). For `β ≠ 0`, `topS α β = ∅` and the
statement is trivial. -/
theorem top_terms_le (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      Integrable (fun X => bracket X ^ η * ∫ V, ∑ t ∈ topS α β, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V) ∧
      |∫ X, bracket X ^ η * ∫ V, ∑ t ∈ topS α β, (Wt.φ X ^ (lT α t).length *
          dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
          B'.Dab Wt s α β g X V| ≤
        C * (∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 - 1 / 2 : ℝ) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) :=
  B.top_terms_le_ml Q Wt hQ α β η

/-- **The `(α, β)` term of (6.18)** (= `projMacro_transport_term_le`), from the expansion
`Dab_projMacro_freeTransport_eq`, `good_terms_le` and `top_terms_le`. -/
theorem projMacro_transport_term_le_ml (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (B'.projMacro s (freeTransport g)) X V *
          B'.Dab Wt s α β g X V| ≤
        C * (∑ q ∈ miPairs (α.abs + β.abs), (YNormSq η (B'.Dab Wt s q.1 q.2 g)).toReal) ^
            (1 / 2 : ℝ) *
          (∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cg, hCg⟩ := B.good_terms_le Q Wt hQ α β η
  obtain ⟨Kg, hKg0, hKg⟩ := B.good_terms_sq Q Wt hQ α β
  obtain ⟨Ct, hCt⟩ := B.top_terms_le Q Wt hQ α β η
  obtain ⟨Ch, hCh, hint⟩ := sum_lintegral_lam_le Q Wt (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨Cg + Ct, fun B' hB' s hs g hg hm => ?_⟩
  set n := α.abs + β.abs
  have hgS : Sm g := hg.1
  -- the good and top parts
  set Gd : Vel 3 → ℝ := fun X => ∫ V, ∑ t ∈ goodS α β, (Wt.φ X ^ (lT α t).length *
    dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
    B'.Dab Wt s α β g X V with hGd
  set Tp : Vel 3 → ℝ := fun X => ∫ V, ∑ t ∈ topS α β, (Wt.φ X ^ (lT α t).length *
    dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) X) * ψT Wt B' s α β X t V *
    B'.Dab Wt s α β g X V with hTp
  have hsplit : ∀ X, ∫ V, B'.Dab Wt s α β (B'.projMacro s (freeTransport g)) X V *
      B'.Dab Wt s α β g X V = Gd X + Tp X := by
    intro X
    simp only [hGd, hTp]
    rw [← integral_add (integrable_finsetSum _ fun t _ => B.integrable_term Wt hB' hs hg α β X t _)
      (integrable_finsetSum _ fun t _ => B.integrable_term Wt hB' hs hg α β X t _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only
    rw [B.Dab_projMacro_freeTransport_eq Wt hB' hs hg α β X V, Finset.sum_mul, goodS, topS,
      Finset.sum_filter_add_sum_filter_not]
  simp_rw [hsplit]
  -- integrability of the good part
  set A : MI × MI → Vel 3 → ℝ≥0∞ := fun q X => ∫⁻ V, ENNReal.ofReal
    (B'.Lam Q s X V ^ (1 / 2 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2) with hAdef
  have hAm : ∀ q, Measurable (A q) := fun q =>
    (ENNReal.measurable_ofReal.comp (((B'.continuous_Lam_ml Q s).rpow_const fun p =>
      Or.inl (B'.Lam_pos_pt Q s p.1 p.2).ne').mul ((SpAux.continuous_Dab B' Wt s q.1 q.2
        hgS).pow 2)).measurable).lintegral_prod_right'
  have hfin : ∀ T : Finset (MI × MI), T ⊆ miPairs n →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ T, A q X < ⊤ := by
    intro T hT
    simp_rw [Finset.mul_sum]
    have e := lintegral_finsetSum' (μ := volume) T
      (f := fun q X => ENNReal.ofReal (bracket X ^ η) * A q X)
      (fun q _ => ((measurable_ofReal_bracket η).mul (hAm q)).aemeasurable)
    rw [e]
    exact (hint B' s η hs g hg T (miPairs n) hT).trans_lt ENNReal.ofReal_lt_top
  have hcont : Continuous fun p : Vel 3 × Vel 3 => ∑ t ∈ goodS α β, (Wt.φ p.1 ^ (lT α t).length *
      dXL (lT α t) (Iv fun Y W => g Y W * GT B' s α t Y W) p.1) * ψT Wt B' s α β p.1 t p.2 *
      B'.Dab Wt s α β g p.1 p.2 :=
    continuous_finsetSum _ fun t _ => ((((Wt.contDiff.continuous.comp continuous_fst).pow _).mul
      ((contDiff_dXL (LDX_mul hg (sm_GT B' s α t) (B.locPoly_GT Wt hB' hs α t)).contDiff
        _).continuous.comp continuous_fst)).mul (continuous_ψT Wt B' s α β t)).mul
      (SpAux.continuous_Dab B' Wt s α β hgS)
  have hGdm : AEStronglyMeasurable Gd := by
    have h := (hcont.aestronglyMeasurable (μ := volume.prod volume)).integral_prod_right'
    exact h
  have hGi : Integrable (fun X => bracket X ^ η * Gd X) := by
    have h1 : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * A (α, β) X < ⊤ := by
      simpa only [Finset.sum_singleton] using
        hfin {(α, β)} (Finset.singleton_subset_iff.2 (mem_miPairs_iff_ml.2 le_rfl))
    exact integrable_of_sq_bound η hGdm (Finset.measurable_sum _ fun q _ => hAm q)
      (hKg B' hB' s hs η g hg) (hfin _ le_rfl) h1
  obtain ⟨hTi, hTb⟩ := hCt B' hB' s hs g hg hm
  have e : ∫ X, bracket X ^ η * (Gd X + Tp X) = (∫ X, bracket X ^ η * Gd X) + ∫ X, bracket X ^ η *
      Tp X := by
    rw [← integral_add hGi hTi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only; ring)
  rw [e]
  have h1 := hCg B' hB' s hs g hg
  have hx : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hx] at h1 hTb
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ _ := add_le_add h1 hTb
    _ = _ := by ring

end Background

end KineticTheory.Implosion
