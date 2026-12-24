import PDEResLib.KineticTheory.Implosion.MicroLinear.EnergyAux
import PDEResLib.KineticTheory.Implosion.MicroLinear.Leibniz
import PDEResLib.KineticTheory.Implosion.MicroLinear.ProjTerms

/-!
# §6.3: the `(α, β)` terms of the transport estimate (Corollary 6.7)

`transport_term_ge` (the `(α, β)` term of Corollary 6.7) and `transport_estimate_k`
(Corollary 6.7), moved here from `Transport.lean` (statements unchanged) since the proof needs the
energy identity (`EnergyAux.lean`) and the Leibniz bound for `d_M` (`Leibniz.lean`).

Proof of `transport_term_ge`: with `u = D_{α,β}g(s)` and `F = ∂_s g + T g + (d_M − (3/2)c̄_v) g`,
pointwise `D_{α,β}F = ∂_s u + (T − (3/2)c̄_v)u + D_{α,β}(d_M g) − H`, where the commutator
`H = [∂_s + T, D_{α,β}]g` is bounded by (C.9)–(C.10) and Lemma 6.1 (6.1b) by
`K Λ^{1/2} Σ_{|q|≤n} |D_q g|` (`abs_comm_transport_le`), and `|D_{α,β}(d_M g)| ≤
K Λ^θ Σ_{|q|≤n} |D_q g|` (Leibniz bound `abs_Dab_mul_le_of_sym` with (C.16), (6.1a)). The four
pieces are integrable; the first gives `½ d/ds‖u‖²` (`hasDerivAt_YNormSq_Dab_full`), the second
Lemma 6.6 (`transport_estimate`), and the last two are bounded by interpolation
(`sum_lintegral_lam_le`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

open PDEResLib (bracket bracket_pos continuous_bracket measurable_ofReal_bracket norm_le_bracket
  one_le_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open PhaseCalc in
/-- If `f` is jointly smooth, then `freeTransport f` is jointly smooth. -/
theorem sm_freeTransport_ml {f : PhaseFn} (hf : Sm f) : Sm (freeTransport f) := by
  have e : jt (freeTransport f) = fun p => fderiv ℝ (jt f) p (p.2, 0) := by
    funext p
    show fderiv ℝ (fun Y => f Y p.2) p.1 p.2 = _
    rw [show p = (p.1, p.2) from rfl, fderiv_jt_apply hf, map_zero, add_zero]
  unfold Sm; rw [e]
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_snd.prodMk contDiff_const)

open PhaseCalc in
/-- If `f` is jointly smooth, then `B'.transport f` is jointly smooth. -/
theorem sm_transport_ml (B' : Background) {f : PhaseFn} (hf : Sm f) : Sm (B'.transport f) := by
  have e : B'.transport f = fun X V => freeTransport f X V + sc B'.cx B'.cv f X V := by
    funext X V; rw [← SpAux.transport_sub_free B' hf]; ring
  rw [e]
  exact (sm_freeTransport_ml hf).add (hf.sc _ _)

/-- `⟨X⟩^η (T g − c g) g` is integrable on phase space for phase-regular `g` (the integrability
part of `transport_ibp`). -/
theorem integrable_transport_mul_ml {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (c : ℝ) :
    Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η *
      ((B.transport g p.1 p.2 - c * g p.1 p.2) * g p.1 p.2)) (volume.prod volume) := by
  set G : Vel 3 × Vel 3 → ℝ := fun p => g p.1 p.2 with hG_def
  have hGs : ContDiff ℝ ∞ G := hg.1
  set DG : Vel 3 × Vel 3 → (Vel 3 × Vel 3 →L[ℝ] ℝ) := fderiv ℝ G with hDG_def
  have hDGc : Continuous DG := hGs.continuous_fderiv (by simp)
  have hGd : ∀ p, HasFDerivAt G (DG p) p := fun p => (hGs.differentiable (by simp) p).hasFDerivAt
  have hdX : ∀ X V, HasFDerivAt (fun Y => g Y V)
      ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3))) X := by
    intro X V
    have hin : HasFDerivAt (fun Z : Vel 3 => (Z, V))
        (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) X :=
      (hasFDerivAt_id X).prodMk (hasFDerivAt_const V X)
    exact (hGd (X, V)).comp X hin
  have hdV : ∀ X V, HasFDerivAt (g X)
      ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3))) V := by
    intro X V
    have hin : HasFDerivAt (fun Z : Vel 3 => (X, Z))
        (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)) V :=
      (hasFDerivAt_const X V).prodMk (hasFDerivAt_id V)
    exact (hGd (X, V)).comp V hin
  have hJc : Continuous fun X : Vel 3 => bracket X ^ η :=
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have hgc : Continuous fun p : Vel 3 × Vel 3 => g p.1 p.2 := hg.1.continuous
  -- the pieces
  set P1 : PhaseFn := fun X V => bracket X ^ η * (g X V * DG (X, V) (V, 0)) with hP1
  set P2 : PhaseFn := fun X V => bracket X ^ η * (g X V * DG (X, V) (X, 0)) with hP2
  set P3 : PhaseFn := fun X V => bracket X ^ η * (g X V * DG (X, V) (0, V)) with hP3
  set P4 : PhaseFn := fun X V => bracket X ^ η * g X V ^ 2 with hP4
  -- the finite weighted norms
  set A : PhaseFn := fun X V => bracket X ^ η * bracket V ^ 2 * g X V ^ 2 with hA
  set BX : Fin 3 → PhaseFn := fun i X V =>
    bracket X ^ (η + 2) * DG (X, V) (EuclideanSpace.single i 1, 0) ^ 2 with hBX
  set BV : Fin 3 → PhaseFn := fun i X V =>
    bracket X ^ η * DG (X, V) (0, EuclideanSpace.single i 1) ^ 2 with hBV
  have hAf : ∫⁻ X, ∫⁻ V, ENNReal.ofReal (A X V) < ⊤ := by
    have h := hg.2 0 0 2
    simpa [FMAux.miabs_zero, pdXV_zero_ml] using h
  have hpdX : ∀ i X V, pdXV (Pi.single i 1) 0 g X V = DG (X, V) (EuclideanSpace.single i 1, 0) := by
    intro i X V
    have h1 : pdXV (Pi.single i 1) 0 g = pdX i g := by fin_cases i <;> simp [pdXV]
    rw [h1]
    show fderiv ℝ (fun Y => g Y V) X (EuclideanSpace.single i 1) = _
    rw [(hdX X V).fderiv]; rfl
  have hpdV : ∀ i X V, pdXV 0 (Pi.single i 1) g X V = DG (X, V) (0, EuclideanSpace.single i 1) := by
    intro i X V
    rw [pdXV_single_ml]
    show fderiv ℝ (g X) V (EuclideanSpace.single i 1) = _
    rw [(hdV X V).fderiv]; rfl
  have habs1 : ∀ i : Fin 3, MI.abs (Pi.single i 1) = 1 := by
    intro i; fin_cases i <;> simp [MI.abs]
  have hBXf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (BX i X V) < ⊤ := by
    intro i
    have h := hg.2 (Pi.single i 1) 0 0
    simp only [hpdX, habs1, pow_zero, mul_one, Nat.cast_one] at h
    exact h
  have hBVf : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (BV i X V) < ⊤ := by
    intro i
    have h := hg.2 0 (Pi.single i 1) 0
    simp only [hpdV, FMAux.miabs_zero, pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero] at h
    exact h
  -- continuity
  have hDGc' : Continuous fun p : Vel 3 × Vel 3 => DG (p.1, p.2) := hDGc
  have hAc : Continuous fun p : Vel 3 × Vel 3 => A p.1 p.2 :=
    ((hJc.comp continuous_fst).mul ((continuous_bracket.comp continuous_snd).pow 2)).mul
      (hgc.pow 2)
  have hBXc : ∀ i, Continuous fun p : Vel 3 × Vel 3 => BX i p.1 p.2 := fun i =>
    (((continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne').comp
      continuous_fst).mul ((hDGc'.clm_apply continuous_const).pow 2))
  have hBVc : ∀ i, Continuous fun p : Vel 3 × Vel 3 => BV i p.1 p.2 := fun i =>
    ((hJc.comp continuous_fst).mul ((hDGc'.clm_apply continuous_const).pow 2))
  have hA0 : ∀ X V, 0 ≤ A X V := fun X V => mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (bracket_pos X).le _) (pow_nonneg (bracket_pos V).le _)) (sq_nonneg _)
  have hBX0 : ∀ i X V, 0 ≤ BX i X V := fun i X V =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (sq_nonneg _)
  have hBV0 : ∀ i X V, 0 ≤ BV i X V := fun i X V =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (sq_nonneg _)
  have hJJ : ∀ X : Vel 3, bracket X ^ η ≤ bracket X ^ (η + 2) := fun X =>
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)
  have hJ2 : ∀ X : Vel 3, bracket X ^ η * bracket X ^ 2 = bracket X ^ (η + 2) := fun X => by
    rw [Real.rpow_add (bracket_pos X), Real.rpow_two]
  have hLX : ∀ X V u, DG (X, V) (u, 0) =
      ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3))) u := fun _ _ _ => rfl
  have hLV : ∀ X V u, DG (X, V) (0, u) =
      ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3))) u := fun _ _ _ => rfl
  have hVJ : ∀ V : Vel 3, 1 ≤ bracket V ^ 2 := fun V => one_le_pow₀ (one_le_bracket V)
  -- integrability on phase space
  have hint : ∀ F : PhaseFn, Continuous (fun p : Vel 3 × Vel 3 => F p.1 p.2) →
      (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BX i X V) ∨
        (∀ X V, |F X V| ≤ 1 / 2 * A X V + 3 / 2 * ∑ i, BV i X V) ∨ (∀ X V, |F X V| ≤ A X V) →
      Integrable (fun p : Vel 3 × Vel 3 => F p.1 p.2) (volume.prod volume) := by
    intro F hFc hF
    refine integrable_uncurry_of_lintegral hFc ?_
    rcases hF with hF | hF | hF
    · exact lintegral_abs_lt_top_of_le_ml F A BX (by norm_num) (by norm_num) hAc hBXc hA0 hBX0
        hAf hBXf hF
    · exact lintegral_abs_lt_top_of_le_ml F A BV (by norm_num) (by norm_num) hAc hBVc hA0 hBV0
        hAf hBVf hF
    · exact lintegral_abs_lt_top_of_le_ml F A BX (a := 1) (b := 0) zero_le_one le_rfl hAc hBXc
        hA0 hBX0 hAf hBXf (fun X V => by rw [zero_mul, add_zero, one_mul]; exact hF X V)
  have hJ0 : ∀ X : Vel 3, 0 ≤ bracket X ^ η := fun X => Real.rpow_nonneg (bracket_pos X).le _
  have hI1 : Integrable (fun p : Vel 3 × Vel 3 => P1 p.1 p.2) (volume.prod volume) := by
    refine hint P1 ((hJc.comp continuous_fst).mul (hgc.mul (hDGc'.clm_apply
      (continuous_snd.prodMk continuous_const)))) (Or.inl fun X V => ?_)
    have h := abs_mul_clm_le_ml ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)))
      (g X V) (norm_le_bracket V)
    rw [← hLX] at h
    simp only [← hLX] at h
    simp only [hP1, hA, hBX]
    rw [abs_mul, abs_of_nonneg (hJ0 X)]
    refine (mul_le_mul_of_nonneg_left h (hJ0 X)).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun i _ => ?_)
    nlinarith [hJJ X, sq_nonneg (DG (X, V) (EuclideanSpace.single i 1, 0))]
  have hgA : ∀ (X : Vel 3) V, bracket X ^ η * g X V ^ 2 ≤ A X V := fun X V => by
    simp only [hA]
    have := mul_le_mul_of_nonneg_left (hVJ V) (mul_nonneg (hJ0 X) (sq_nonneg (g X V)))
    nlinarith
  have hI2 : Integrable (fun p : Vel 3 × Vel 3 => P2 p.1 p.2) (volume.prod volume) := by
    refine hint P2 ((hJc.comp continuous_fst).mul (hgc.mul (hDGc'.clm_apply
      (continuous_fst.prodMk continuous_const)))) (Or.inl fun X V => ?_)
    have h := abs_mul_clm_le_ml' ((DG (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)))
      (g X V) (norm_le_bracket X)
    simp only [← hLX] at h
    simp only [hP2, hA, hBX]
    rw [abs_mul, abs_of_nonneg (hJ0 X)]
    refine (mul_le_mul_of_nonneg_left h (hJ0 X)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · have := hgA X V
      simp only [hA] at this
      nlinarith
    · simp_rw [← hJ2 X]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hI3 : Integrable (fun p : Vel 3 × Vel 3 => P3 p.1 p.2) (volume.prod volume) := by
    refine hint P3 ((hJc.comp continuous_fst).mul (hgc.mul (hDGc'.clm_apply
      (continuous_const.prodMk continuous_snd)))) (Or.inr (Or.inl fun X V => ?_))
    have h := abs_mul_clm_le_ml ((DG (X, V)).comp (ContinuousLinearMap.inr ℝ (Vel 3) (Vel 3)))
      (g X V) (norm_le_bracket V)
    simp only [← hLV] at h
    simp only [hP3, hA, hBV]
    rw [abs_mul, abs_of_nonneg (hJ0 X)]
    refine (mul_le_mul_of_nonneg_left h (hJ0 X)).trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hI4 : Integrable (fun p : Vel 3 × Vel 3 => P4 p.1 p.2) (volume.prod volume) := by
    refine hint P4 ((hJc.comp continuous_fst).mul (hgc.pow 2)) (Or.inr (Or.inr fun X V => ?_))
    rw [abs_of_nonneg (mul_nonneg (hJ0 X) (sq_nonneg _))]
    exact hgA X V
  have hT : ∀ X V, B.transport g X V =
      DG (X, V) (V, 0) + B.cx * DG (X, V) (X, 0) + B.cv * DG (X, V) (0, V) := by
    intro X V
    simp only [transport]
    rw [(hdX X V).fderiv, (hdV X V).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    have h1 : ((V + B.cx • X, (0 : Vel 3)) : Vel 3 × Vel 3) = (V, 0) + B.cx • (X, 0) := by
      ext <;> simp
    have h2 : (((0 : Vel 3), B.cv • V) : Vel 3 × Vel 3) = B.cv • (0, V) := by ext <;> simp
    rw [h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine (((hI1.add (hI2.const_mul B.cx)).add (hI3.const_mul B.cv)).sub
    (hI4.const_mul c)).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, hP1, hP2, hP3, hP4, hT]
  ring

/-- If `f` is jointly smooth and `h` is jointly smooth, then `B'.Dab Wt s α β (fun Y W => f Y W +
h Y W) X V` equals `B'.Dab Wt s α β f X V + B'.Dab Wt s α β h X V`. -/
theorem Dab_add_ml (B' : Background) (s : ℝ) {f h : PhaseFn} (hf : PhaseCalc.Sm f)
    (hh : PhaseCalc.Sm h) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (fun Y W => f Y W + h Y W) X V =
      B'.Dab Wt s α β f X V + B'.Dab Wt s α β h X V := by
  have e : (fun Y W => f Y W + h Y W) = f + h := rfl
  simp only [Dab, e, PhaseCalc.pdXV_add hf hh, Pi.add_apply]; ring

/-- If `f` is jointly smooth, then `B'.Dab Wt s α β (fun Y W => c * f Y W) X V` equals `c * B'.Dab
Wt s α β f X V`. -/
theorem Dab_const_mul_ml (B' : Background) (s : ℝ) {f : PhaseFn} (hf : PhaseCalc.Sm f) (c : ℝ)
    (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (fun Y W => c * f Y W) X V = c * B'.Dab Wt s α β f X V := by
  have e : (fun Y W => c * f Y W) = c • f := rfl
  simp only [Dab, e, PhaseCalc.pdXV_smul hf c, Pi.smul_apply, smul_eq_mul]; ring

/-- `(∑ p ∈ miPairs n, if p.1.abs + p.2.abs = n then |F p| else 0)` is bounded above by `∑ q ∈
miPairs n, |F q|`. -/
theorem sum_if_le_sum (n : ℕ) (F : MI × MI → ℝ) :
    (∑ p ∈ miPairs n, if p.1.abs + p.2.abs = n then |F p| else 0) ≤
      ∑ q ∈ miPairs n, |F q| :=
  Finset.sum_le_sum fun p _ => by split_ifs <;> simp

open PhaseCalc in
/-- **The commutator `[∂_s + T, D_{α,β}]`** ((C.9), (C.10) and Lemma 6.1, (6.1b)):
`|∂_s D_{α,β}g + T D_{α,β}g − D_{α,β}(∂_s g + T g)| ≤ K Λ^{1/2} Σ_{|q|≤|α|+|β|} |D_q g|`. -/
theorem abs_comm_transport_le (hQ : TransportAdmissible Q B.r) (α β : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ g : ℝ → PhaseFn, SmT g → ∀ s, 0 < s → ∀ X V,
      |deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s + B'.transport (B'.Dab Wt s α β (g s)) X V -
        B'.Dab Wt s α β (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V| ≤
      K * B'.Lam Q s X V ^ (1 / 2 : ℝ) *
        ∑ q ∈ miPairs (α.abs + β.abs), |B'.Dab Wt s q.1 q.2 (g s) X V| := by
  obtain ⟨C10, hC10⟩ := B.commutator_selfSimilar Wt α β
  obtain ⟨C9, hC9⟩ := B.commutator_freeTransport Wt α β
  obtain ⟨CL, hCL⟩ := B.lam_interp_linear Q hQ
  refine ⟨(|C10| + |C9|) * |CL|, by positivity, fun B' hB' g hg s hs X V => ?_⟩
  set n := α.abs + β.abs
  set S := ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 (g s) X V|
  have hgs : Sm (g s) := hg.slice s
  have hdt : Sm (dt g s) := (hg.dts s).slice s
  have hT : Sm (B'.transport (g s)) := sm_transport_ml B' hgs
  have hFT : Sm (freeTransport (g s)) := sm_freeTransport_ml hgs
  have hF1 : Sm (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W -
      freeTransport (g s) Y W) := by
    have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => dt g s p.1 p.2 +
        B'.transport (g s) p.1 p.2 - freeTransport (g s) p.1 p.2) :=
      (ContDiff.add hdt hT).sub hFT
    exact h
  have hsplit : B'.Dab Wt s α β (fun Y W => deriv (fun τ => g τ Y W) s +
      B'.transport (g s) Y W) X V =
      B'.Dab Wt s α β (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W -
        freeTransport (g s) Y W) X V + B'.Dab Wt s α β (freeTransport (g s)) X V := by
    rw [← B'.Dab_add_ml Wt s hF1 hFT]
    congr 1; funext Y W; ring
  have h1 := hC10 B' hB' s hs g hg X V
  have h2 := hC9 B' hB' s hs.le (g s) hgs X V
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hu : |B'.Dab Wt s α β (g s) X V| ≤ S := by
    have hmem : (α, β) ∈ miPairs n := mem_miPairs_iff_ml.2 le_rfl
    have h := Finset.single_le_sum (f := fun q : MI × MI => |B'.Dab Wt s q.1 q.2 (g s) X V|)
      (fun _ _ => abs_nonneg _) hmem
    exact h
  have hsum := sum_if_le_sum n (fun q => B'.Dab Wt s q.1 q.2 (g s) X V)
  have hL := hCL B' hB' s hs.le X V
  have hJ : 0 ≤ bracket X ^ (-1 : ℝ) := Real.rpow_nonneg (bracket_pos X).le _
  have hC := B'.Cs_pos s X
  have hJV : 1 ≤ bracket (B'.Vring s X V) := one_le_bracket _
  have hw1 : B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) + bracket X ^ (-1 : ℝ) ≤
      |CL| * B'.Lam Q s X V ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ (hL.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (B'.Lam_nonneg_ml Q s X V) _)))
    nlinarith [norm_nonneg V, mul_nonneg hJ (norm_nonneg V)]
  have hw2 : B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) ≤
      |CL| * B'.Lam Q s X V ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ hw1; linarith
  have hw0 : 0 ≤ B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) := by positivity
  rw [hsplit]
  set L2 := B'.Lam Q s X V ^ (1 / 2 : ℝ)
  have hL2 : 0 ≤ L2 := Real.rpow_nonneg (B'.Lam_nonneg_ml Q s X V) _
  set A1 := (deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
    B'.transport (B'.Dab Wt s α β (g s)) X V - freeTransport (B'.Dab Wt s α β (g s)) X V) -
    B'.Dab Wt s α β (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W -
      freeTransport (g s) Y W) X V with hA1
  set A2 := freeTransport (B'.Dab Wt s α β (g s)) X V -
    B'.Dab Wt s α β (freeTransport (g s)) X V with hA2
  have e : deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
      B'.transport (B'.Dab Wt s α β (g s)) X V -
      (B'.Dab Wt s α β (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W -
        freeTransport (g s) Y W) X V + B'.Dab Wt s α β (freeTransport (g s)) X V) = A1 + A2 := by
    rw [hA1, hA2]; ring
  have hb1 : |A1| ≤ |C10| * (|CL| * L2) * S := by
    refine h1.trans ?_
    have k1 : C10 * (B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) +
        bracket X ^ (-1 : ℝ)) ≤
        |C10| * (|CL| * L2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hw0 hJ)).trans
        (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _))
    exact mul_le_mul k1 hu (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hL2))
  have hif : 0 ≤ ∑ p ∈ miPairs n, if p.1.abs + p.2.abs = n then
      |B'.Dab Wt s p.1 p.2 (g s) X V| else 0 :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> simp
  have hb2 : |A2| ≤ |C9| * (|CL| * L2) * S := by
    refine h2.trans ?_
    have k1 : C9 * B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) =
        C9 * (B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V)) := by ring
    rw [k1]
    have k2 : C9 * (B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V)) ≤
        |C9| * (|CL| * L2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hw0).trans
        (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
    exact mul_le_mul k2 hsum hif (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hL2))
  rw [e]
  calc |A1 + A2| ≤ |A1| + |A2| := abs_add_le _ _
    _ ≤ |C10| * (|CL| * L2) * S + |C9| * (|CL| * L2) * S := add_le_add hb1 hb2
    _ = _ := by ring

/-- **Pairing a dominated function against `u`** (generic weights `w(X)`, `L(X, V)`): if
`|E| ≤ K L Σ_{q ∈ T} |G_q|`, then `∫∫ w |E u| ≤ K Σ_{q ∈ T} (∫ w ∫ L G_q² + ∫ w ∫ L u²)`. -/
theorem lintegral_pair_le_gen {w : Vel 3 → ℝ} {L : PhaseFn} (hw : ∀ X, 0 ≤ w X)
    (hL : ∀ X V, 0 ≤ L X V) (hwm : Measurable fun X => ENNReal.ofReal (w X))
    (hLc : Continuous fun p : Vel 3 × Vel 3 => L p.1 p.2) {K : ℝ} (hK : 0 ≤ K) {E u : PhaseFn}
    (T : Finset (MI × MI)) (G : MI × MI → PhaseFn)
    (hGc : ∀ q, Continuous fun p : Vel 3 × Vel 3 => G q p.1 p.2)
    (huc : Continuous fun p : Vel 3 × Vel 3 => u p.1 p.2)
    (hE : ∀ X V, |E X V| ≤ K * L X V * ∑ q ∈ T, |G q X V|) :
    ∫⁻ X, ∫⁻ V, ENNReal.ofReal |w X * (E X V * u X V)| ≤
      ENNReal.ofReal K * ∑ q ∈ T, ((∫⁻ X, ENNReal.ofReal (w X) *
        ∫⁻ V, ENNReal.ofReal (L X V * G q X V ^ 2)) +
        ∫⁻ X, ENNReal.ofReal (w X) * ∫⁻ V, ENNReal.ofReal (L X V * u X V ^ 2)) := by
  have mG : ∀ q, Measurable fun p : Vel 3 × Vel 3 => ENNReal.ofReal (L p.1 p.2 * G q p.1 p.2 ^ 2) :=
    fun q => ENNReal.measurable_ofReal.comp (hLc.mul ((hGc q).pow 2)).measurable
  have mu : Measurable fun p : Vel 3 × Vel 3 => ENNReal.ofReal (L p.1 p.2 * u p.1 p.2 ^ 2) :=
    ENNReal.measurable_ofReal.comp (hLc.mul (huc.pow 2)).measurable
  have hpt : ∀ X V, ENNReal.ofReal |w X * (E X V * u X V)| ≤
      ∑ q ∈ T, ENNReal.ofReal K * (ENNReal.ofReal (w X) * ENNReal.ofReal (L X V * G q X V ^ 2) +
        ENNReal.ofReal (w X) * ENNReal.ofReal (L X V * u X V ^ 2)) := by
    intro X V
    simp_rw [← ENNReal.ofReal_mul (hw X), ← ENNReal.ofReal_add
      (mul_nonneg (hw X) (mul_nonneg (hL X V) (sq_nonneg _)))
      (mul_nonneg (hw X) (mul_nonneg (hL X V) (sq_nonneg _))), ← ENNReal.ofReal_mul hK]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg hK (add_nonneg
      (mul_nonneg (hw X) (mul_nonneg (hL X V) (sq_nonneg _)))
      (mul_nonneg (hw X) (mul_nonneg (hL X V) (sq_nonneg _))))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg (hw X), abs_mul]
    have h1 : |E X V| * |u X V| ≤ K * L X V * ∑ q ∈ T, |G q X V| * |u X V| := by
      calc |E X V| * |u X V| ≤ (K * L X V * ∑ q ∈ T, |G q X V|) * |u X V| :=
            mul_le_mul_of_nonneg_right (hE X V) (abs_nonneg _)
        _ = _ := by rw [mul_assoc, Finset.sum_mul]
    have h2 : ∀ q ∈ T, K * L X V * (|G q X V| * |u X V|) ≤
        K * (L X V * G q X V ^ 2 + L X V * u X V ^ 2) := by
      intro q _
      have : |G q X V| * |u X V| ≤ G q X V ^ 2 + u X V ^ 2 := by
        nlinarith [sq_abs (G q X V), sq_abs (u X V), sq_nonneg (|G q X V| - |u X V|),
          abs_nonneg (G q X V), abs_nonneg (u X V)]
      have hKL : 0 ≤ K * L X V := mul_nonneg hK (hL X V)
      calc K * L X V * (|G q X V| * |u X V|) ≤ K * L X V * (G q X V ^ 2 + u X V ^ 2) :=
            mul_le_mul_of_nonneg_left this hKL
        _ = _ := by ring
    calc w X * (|E X V| * |u X V|) ≤ w X * ∑ q ∈ T, K * (L X V * G q X V ^ 2 +
          L X V * u X V ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (hw X)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum h2
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal |w X * (E X V * u X V)|
      ≤ ∫⁻ X, ∫⁻ V, ∑ q ∈ T, ENNReal.ofReal K * (ENNReal.ofReal (w X) *
          ENNReal.ofReal (L X V * G q X V ^ 2) +
          ENNReal.ofReal (w X) * ENNReal.ofReal (L X V * u X V ^ 2)) :=
        lintegral_mono fun X => lintegral_mono fun V => hpt X V
    _ = ∫⁻ X, ENNReal.ofReal K * ∑ q ∈ T, ((ENNReal.ofReal (w X) *
          ∫⁻ V, ENNReal.ofReal (L X V * G q X V ^ 2)) + (ENNReal.ofReal (w X) *
          ∫⁻ V, ENNReal.ofReal (L X V * u X V ^ 2))) := by
        refine lintegral_congr fun X => ?_
        have hm1 : ∀ q, Measurable fun V => ENNReal.ofReal (L X V * G q X V ^ 2) :=
          fun q => (mG q).comp measurable_prodMk_left
        have hm2 : Measurable fun V => ENNReal.ofReal (L X V * u X V ^ 2) :=
          mu.comp measurable_prodMk_left
        have hm3 : ∀ q, Measurable fun V => ENNReal.ofReal K * (ENNReal.ofReal (w X) *
            ENNReal.ofReal (L X V * G q X V ^ 2) + ENNReal.ofReal (w X) *
            ENNReal.ofReal (L X V * u X V ^ 2)) := fun q =>
          (((hm1 q).const_mul _).add (hm2.const_mul _)).const_mul _
        rw [lintegral_finsetSum' _ fun q _ => (hm3 q).aemeasurable, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' ((hm1 q).const_mul _).aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        have hA : ∀ q, Measurable fun X => ENNReal.ofReal (w X) *
            ∫⁻ V, ENNReal.ofReal (L X V * G q X V ^ 2) :=
          fun q => hwm.mul (mG q).lintegral_prod_right'
        have hB : Measurable fun X => ENNReal.ofReal (w X) *
            ∫⁻ V, ENNReal.ofReal (L X V * u X V ^ 2) := hwm.mul mu.lintegral_prod_right'
        have hAB : ∀ q, Measurable fun X => (ENNReal.ofReal (w X) *
            ∫⁻ V, ENNReal.ofReal (L X V * G q X V ^ 2)) + (ENNReal.ofReal (w X) *
            ∫⁻ V, ENNReal.ofReal (L X V * u X V ^ 2)) := fun q => (hA q).add hB
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun q _ => (hAB q).aemeasurable]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [lintegral_add_left' (hA q).aemeasurable]

/-- `lintegral_pair_le_gen` with `w = ⟨X⟩^η`, `L = Λ^θ`. -/
theorem lintegral_pair_le (s η θ : ℝ) {K : ℝ} (hK : 0 ≤ K) {E u : PhaseFn}
    (T : Finset (MI × MI)) (G : MI × MI → PhaseFn)
    (hGc : ∀ q, Continuous fun p : Vel 3 × Vel 3 => G q p.1 p.2)
    (huc : Continuous fun p : Vel 3 × Vel 3 => u p.1 p.2)
    (hE : ∀ X V, |E X V| ≤ K * B.Lam Q s X V ^ θ * ∑ q ∈ T, |G q X V|) :
    ∫⁻ X, ∫⁻ V, ENNReal.ofReal |bracket X ^ η * (E X V * u X V)| ≤
      ENNReal.ofReal K * ∑ q ∈ T, ((∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B.Lam Q s X V ^ θ * G q X V ^ 2)) +
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal (B.Lam Q s X V ^ θ * u X V ^ 2)) :=
  lintegral_pair_le_gen (w := fun X => bracket X ^ η) (L := fun X V => B.Lam Q s X V ^ θ)
    (fun X => Real.rpow_nonneg (bracket_pos X).le _)
    (fun X V => Real.rpow_nonneg (B.Lam_nonneg_ml Q s X V) _) (measurable_ofReal_bracket η)
    ((B.continuous_Lam_ml Q s).rpow_const fun p => Or.inl (B.Lam_pos_pt Q s p.1 p.2).ne')
    hK T G hGc huc hE

/-- Splitting the weighted pairing into four integrable pieces. -/
theorem integral_split4 (η : ℝ) {F A1 A2 A3 A4 : PhaseFn}
    (h1 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A1 p.1 p.2) (volume.prod volume))
    (h2 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A2 p.1 p.2) (volume.prod volume))
    (h3 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A3 p.1 p.2) (volume.prod volume))
    (h4 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A4 p.1 p.2) (volume.prod volume))
    (hF : ∀ X V, F X V = A1 X V + A2 X V + A3 X V - A4 X V) :
    ∫ X, bracket X ^ η * ∫ V, F X V =
      (∫ X, ∫ V, bracket X ^ η * A1 X V) + (∫ X, ∫ V, bracket X ^ η * A2 X V) +
        (∫ X, ∫ V, bracket X ^ η * A3 X V) - ∫ X, ∫ V, bracket X ^ η * A4 X V := by
  have h12 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A1 p.1 p.2 +
      bracket p.1 ^ η * A2 p.1 p.2) (volume.prod volume) := h1.add h2
  have h123 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A1 p.1 p.2 +
      bracket p.1 ^ η * A2 p.1 p.2 + bracket p.1 ^ η * A3 p.1 p.2) (volume.prod volume) :=
          h12.add h3
  have hI : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * A1 p.1 p.2 +
      bracket p.1 ^ η * A2 p.1 p.2 + bracket p.1 ^ η * A3 p.1 p.2 - bracket p.1 ^ η * A4 p.1 p.2)
      (volume.prod volume) := h123.sub h4
  have e : ∫ X, bracket X ^ η * ∫ V, F X V = ∫ X, ∫ V, (bracket X ^ η * A1 X V +
      bracket X ^ η * A2 X V + bracket X ^ η * A3 X V - bracket X ^ η * A4 X V) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by
      show bracket X ^ η * F X V = _
      rw [hF]; ring)
  rw [e, ← integral_prod _ hI, integral_sub h123 h4, integral_add h12 h3,
    integral_add h1 h2, integral_prod _ h1, integral_prod _ h2, integral_prod _ h3,
    integral_prod _ h4]

/-- Integrability from a continuous integrand with finite iterated lower integral of `|·|`. -/
theorem integrable_of_lintegral_le {F : PhaseFn}
    (hF : Continuous fun p : Vel 3 × Vel 3 => F p.1 p.2) {M : ℝ≥0∞} (hM : M < ⊤)
    (hle : ∫⁻ X, ∫⁻ V, ENNReal.ofReal |F X V| ≤ M) :
    Integrable (fun p : Vel 3 × Vel 3 => F p.1 p.2) (volume.prod volume) :=
  integrable_uncurry_of_lintegral hF (hle.trans_lt hM)

/-- **The `(α, β)` term of Corollary 6.7** (BCGJVY, proof of Corollary 6.7): Lemma 6.6 applied
to `D_{α,β}g` together with the commutator `h₁ = [D_{α,β}, ∂_s + T + d_M]g`, bounded by
Lemma C.10 (2), (4) and (6.1a)–(6.1b) as `(Λ^{1/2} + Λ^θ)|D^{≤|α|+|β|}g|`; the time derivative
`⟨∂_s D_{α,β}g, D_{α,β}g⟩_{Y_η} = ½ d/ds ‖D_{α,β}g‖²_{Y_η}` (differentiation under the integral,
`IsRegularFamily`). -/
theorem transport_term_ge (hQ : TransportAdmissible Q B.r) (α β : MI) {η : ℝ}
    (hη : η ≤ etaBar B.r) : ∃ A : ℝ, 0 ≤ A ∧ ∀ B', B.Sibling B' → ∀ g : ℝ → PhaseFn,
      IsRegularFamily η g → ∀ s, 0 < s → ∃ d : ℝ,
      HasDerivAt (fun τ => (YNormSq η (B'.Dab Wt τ α β (g τ))).toReal) d s ∧
      ∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (fun X V => deriv (fun τ => g τ X V) s +
          B'.transport (g s) X V + (B'.dM s X V - 3 / 2 * B.cv) * g s X V) X V *
          B'.Dab Wt s α β (g s) X V ≥
        1 / 2 * d + B.cx / 2 * (etaBar B.r - η) * (YNormSq η (B'.Dab Wt s α β (g s))).toReal -
          A * (∑ q ∈ miPairs (α.abs + β.abs),
              (YNormSq η (B'.Dab Wt s q.1 q.2 (g s))).toReal) ^ (1 - Q.theta) *
            (∑ q ∈ miPairs (α.abs + β.abs),
              (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 (g s))).toReal) ^ Q.theta -
          A * (∑ q ∈ miPairs (α.abs + β.abs),
              (YNormSq η (B'.Dab Wt s q.1 q.2 (g s))).toReal) ^ (1 - 1 / 2 : ℝ) *
            (∑ q ∈ miPairs (α.abs + β.abs),
              (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 (g s))).toReal) ^ (1 / 2 : ℝ) := by
  clear hη
  have hg3 := hQ.three_lt_gain
  have hθ0 : 0 < Q.theta := div_pos (by norm_num) (by linarith)
  have hθ1 : Q.theta < 1 := by rw [CollisionOperator.theta, div_lt_one (by linarith)]; exact hg3
  obtain ⟨KH, hKH0, hKH⟩ := B.abs_comm_transport_le Q Wt hQ α β
  obtain ⟨KD, hKD0, hKD⟩ := B.abs_Dab_mul_le_of_sym Wt (B.sym_dM Wt) α β
  obtain ⟨C3, hC3⟩ := B.lam_interp_cubic Q hQ
  obtain ⟨CT, hCT⟩ := B.transport_estimate Q Wt hQ η
  obtain ⟨Ci, hCi, hint⟩ := sum_lintegral_lam_le Q Wt hθ0 hθ1
  obtain ⟨Ch, hCh, hinth⟩ := sum_lintegral_lam_le Q Wt (θ := 1 / 2) (by norm_num) (by norm_num)
  set n := α.abs + β.abs with hn
  set cn : ℝ := ((miPairs n).card : ℝ) with hcn
  have hcn0 : 0 ≤ cn := Nat.cast_nonneg _
  set K2 : ℝ := KD * (|C3| * |C3|) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  set A2 : ℝ := K2 * (2 * cn * Ci ^ Q.theta)
  set A3 : ℝ := KH * (2 * cn * Ch ^ (1 / 2 : ℝ))
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  refine ⟨A2 + A3 + |CT|, by positivity, fun B' hB' g hg s hs => ?_⟩
  obtain ⟨hdc, hdi, hd⟩ := B'.hasDerivAt_YNormSq_Dab_full Wt hg hs α β
  refine ⟨_, hd, ?_⟩
  have hgT : PhaseCalc.SmT g := hg.1
  have hgs : IsPhaseRegular η (g s) := hg.isPhaseRegular s
  have hgS : PhaseCalc.Sm (g s) := hgs.1
  have hu : IsPhaseRegular η (B'.Dab Wt s α β (g s)) := B'.isPhaseRegular_Dab Wt hgs hs.le α β
  have huS : PhaseCalc.Sm (B'.Dab Wt s α β (g s)) := hu.1
  have hdt : PhaseCalc.Sm (PhaseCalc.dt g s) := (hgT.dts s).slice s
  have hF12 : PhaseCalc.Sm (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) := by
    have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => PhaseCalc.dt g s p.1 p.2 +
        B'.transport (g s) p.1 p.2) := ContDiff.add hdt (sm_transport_ml B' hgS)
    exact h
  have hdMg : PhaseCalc.Sm (fun Y W => B'.dM s Y W * g s Y W) := (SpAux.sm_dM B' s).mul hgS
  -- the pointwise decomposition
  have hpt : ∀ X V, B'.Dab Wt s α β (fun X V => deriv (fun τ => g τ X V) s +
      B'.transport (g s) X V + (B'.dM s X V - 3 / 2 * B.cv) * g s X V) X V *
        B'.Dab Wt s α β (g s) X V =
      deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s * B'.Dab Wt s α β (g s) X V +
        (B'.transport (B'.Dab Wt s α β (g s)) X V - 3 / 2 * B.cv * B'.Dab Wt s α β (g s) X V) *
          B'.Dab Wt s α β (g s) X V +
        B'.Dab Wt s α β (fun Y W => B'.dM s Y W * g s Y W) X V * B'.Dab Wt s α β (g s) X V -
        (deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
          B'.transport (B'.Dab Wt s α β (g s)) X V - B'.Dab Wt s α β
            (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V) *
          B'.Dab Wt s α β (g s) X V := by
    intro X V
    have hcg : PhaseCalc.Sm (fun Y W => -(3 / 2 * B.cv) * g s Y W) := by
      have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => -(3 / 2 * B.cv) * g s p.1 p.2) :=
        contDiff_const.mul hgS
      exact h
    have hR : PhaseCalc.Sm (fun Y W => B'.dM s Y W * g s Y W + -(3 / 2 * B.cv) * g s Y W) := by
      have h : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.dM s p.1 p.2 * g s p.1 p.2 +
          -(3 / 2 * B.cv) * g s p.1 p.2) := ContDiff.add hdMg hcg
      exact h
    have e1 : (fun X V => deriv (fun τ => g τ X V) s + B'.transport (g s) X V +
        (B'.dM s X V - 3 / 2 * B.cv) * g s X V) = fun Y W =>
        (deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) +
          (B'.dM s Y W * g s Y W + -(3 / 2 * B.cv) * g s Y W) := by
      funext Y W; ring
    rw [e1, B'.Dab_add_ml Wt s hF12 hR, B'.Dab_add_ml Wt s hdMg hcg,
      B'.Dab_const_mul_ml Wt s hgS]
    ring
  -- pointwise bounds
  have hGc : ∀ q : MI × MI, Continuous fun p : Vel 3 × Vel 3 =>
      B'.Dab Wt s q.1 q.2 (g s) p.1 p.2 := fun q => SpAux.continuous_Dab B' Wt s q.1 q.2 hgS
  have huc : Continuous fun p : Vel 3 × Vel 3 => B'.Dab Wt s α β (g s) p.1 p.2 := hGc (α, β)
  have hE2 : ∀ X V, |B'.Dab Wt s α β (fun Y W => B'.dM s Y W * g s Y W) X V| ≤
      K2 * B'.Lam Q s X V ^ Q.theta * ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 (g s) X V| := by
    intro X V
    have h := hKD B' hB' s hs.le (g s) hgS X V
    simp only at h
    refine h.trans ?_
    obtain ⟨c1, c2⟩ := hC3 B' hB' s hs.le X V
    have hmid : 0 ≤ bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (B'.Cs_pos s X).le)
        (pow_nonneg (bracket_pos _).le _)
    have hLθ : 0 ≤ B'.Lam Q s X V ^ (3 / Q.gain) := Real.rpow_nonneg (B'.Lam_nonneg_ml Q s X V) _
    have hm : bracket X ^ (-B.r) * bracket (B'.Vring s X V) ^ 3 ≤
        |C3| * |C3| * B'.Lam Q s X V ^ Q.theta := by
      calc bracket X ^ (-B.r) * bracket (B'.Vring s X V) ^ 3
          ≤ |C3| * (bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3) :=
            c1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hmid)
        _ ≤ |C3| * (|C3| * B'.Lam Q s X V ^ (3 / Q.gain)) :=
            mul_le_mul_of_nonneg_left (c2.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              hLθ)) (abs_nonneg _)
        _ = _ := by rw [CollisionOperator.theta]; ring
    have hS : 0 ≤ ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 (g s) X V| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc KD * (bracket X ^ (-B.r) * bracket (B'.Vring s X V) ^ 3) *
          ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 (g s) X V|
        ≤ KD * (|C3| * |C3| * B'.Lam Q s X V ^ Q.theta) *
          ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 (g s) X V| := by gcongr
      _ = _ := by rw [hK2]; ring
  have hH : ∀ X V, |deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
      B'.transport (B'.Dab Wt s α β (g s)) X V - B'.Dab Wt s α β
        (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V| ≤
      KH * B'.Lam Q s X V ^ (1 / 2 : ℝ) * ∑ q ∈ miPairs n, |B'.Dab Wt s q.1 q.2 (g s) X V| :=
    fun X V => hKH B' hB' g hgT s hs X V
  -- the interpolation bounds
  set N := ∑ q ∈ miPairs n, (YNormSq η (B'.Dab Wt s q.1 q.2 (g s))).toReal with hN
  set L := ∑ q ∈ miPairs n, (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 (g s))).toReal with hL
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hmem : (α, β) ∈ miPairs n := mem_miPairs_iff_ml.2 le_rfl
  have hsing : ∀ {θ : ℝ} {C : ℝ}, 0 ≤ C → (∀ T T' : Finset (MI × MI), T ⊆ T' →
      ∑ q ∈ T, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
        (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 (g s) X V ^ 2) ≤
      ENNReal.ofReal (T.card * C ^ θ *
        (∑ q ∈ T', (YNormSq η (B'.Dab Wt s q.1 q.2 (g s))).toReal) ^ (1 - θ) *
        (∑ q ∈ T', (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 (g s))).toReal) ^ θ)) →
      ∑ q ∈ miPairs n, ((∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
        (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 (g s) X V ^ 2)) +
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
          (B'.Lam Q s X V ^ θ * B'.Dab Wt s α β (g s) X V ^ 2)) ≤
      ENNReal.ofReal (2 * cn * C ^ θ * N ^ (1 - θ) * L ^ θ) := by
    intro θ C hC hI
    have hP : 0 ≤ C ^ θ * N ^ (1 - θ) * L ^ θ := mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hC _) (Real.rpow_nonneg hN0 _)) (Real.rpow_nonneg hL0 _)
    have h1 : ∀ q ∈ miPairs n, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
        (B'.Lam Q s X V ^ θ * B'.Dab Wt s q.1 q.2 (g s) X V ^ 2) ≤
        ENNReal.ofReal (C ^ θ * N ^ (1 - θ) * L ^ θ) := by
      intro q hq
      have h := hI {q} (miPairs n) (Finset.singleton_subset_iff.2 hq)
      rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at h
      exact h
    calc _ ≤ ∑ _q ∈ miPairs n, (ENNReal.ofReal (C ^ θ * N ^ (1 - θ) * L ^ θ) +
          ENNReal.ofReal (C ^ θ * N ^ (1 - θ) * L ^ θ)) :=
          Finset.sum_le_sum fun q hq => add_le_add (h1 q hq) (h1 (α, β) hmem)
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add hP hP,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; rw [hcn]; ring
  -- the two lower-order pairings
  set X1 : ℝ := N ^ (1 - Q.theta) * L ^ Q.theta
  set X2 : ℝ := N ^ (1 - 1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)
  have hX1 : 0 ≤ X1 := mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hL0 _)
  have hX2 : 0 ≤ X2 := mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hL0 _)
  have hX2e : X2 = √N * √L := by
    simp only [X2]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; norm_num
  have eA1 : (A2 + A3 + |CT|) * N ^ (1 - Q.theta) * L ^ Q.theta =
      A2 * X1 + A3 * X1 + |CT| * X1 := by simp only [X1]; ring
  have eA2 : (A2 + A3 + |CT|) * N ^ (1 - 1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) =
      A2 * X2 + A3 * X2 + |CT| * X2 := by simp only [X2]; ring
  have hA2X1 : A2 * X1 = K2 * (2 * cn * Ci ^ Q.theta * N ^ (1 - Q.theta) * L ^ Q.theta) := by
    simp only [X1, A2]; ring
  have hA3X2 : A3 * X2 = KH * (2 * cn * Ch ^ (1 / 2 : ℝ) * N ^ (1 - 1 / 2 : ℝ) *
      L ^ (1 / 2 : ℝ)) := by simp only [X2, A3]; ring
  clear_value X1 X2
  have hB3 := B'.lintegral_pair_le Q s η Q.theta hK20 (miPairs n)
    (fun q => B'.Dab Wt s q.1 q.2 (g s)) hGc (u := B'.Dab Wt s α β (g s)) huc hE2
  have hB3' : ∫⁻ X, ∫⁻ V, ENNReal.ofReal |bracket X ^ η *
      (B'.Dab Wt s α β (fun Y W => B'.dM s Y W * g s Y W) X V * B'.Dab Wt s α β (g s) X V)| ≤
      ENNReal.ofReal (A2 * X1) := by
    refine hB3.trans ?_
    rw [hA2X1, ENNReal.ofReal_mul hK20]
    exact mul_le_mul_right (hsing hCi.le (hint B' s η hs.le (g s) hgs)) _
  have hB4 := B'.lintegral_pair_le Q s η (1 / 2) hKH0 (miPairs n)
    (fun q => B'.Dab Wt s q.1 q.2 (g s)) hGc (u := B'.Dab Wt s α β (g s))
    (E := fun X V => deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
      B'.transport (B'.Dab Wt s α β (g s)) X V - B'.Dab Wt s α β
        (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V) huc hH
  have hB4' : ∫⁻ X, ∫⁻ V, ENNReal.ofReal |bracket X ^ η *
      ((deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
        B'.transport (B'.Dab Wt s α β (g s)) X V - B'.Dab Wt s α β
          (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V) *
        B'.Dab Wt s α β (g s) X V)| ≤ ENNReal.ofReal (A3 * X2) := by
    refine hB4.trans ?_
    rw [hA3X2, ENNReal.ofReal_mul hKH0]
    exact mul_le_mul_right (hsing hCh.le (hinth B' s η hs.le (g s) hgs)) _
  -- integrability of the four pieces
  have hJc : Continuous fun p : Vel 3 × Vel 3 => bracket p.1 ^ η :=
    (continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne').comp continuous_fst
  have h1 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η *
      (deriv (fun τ => B'.Dab Wt τ α β (g τ) p.1 p.2) s * B'.Dab Wt s α β (g s) p.1 p.2))
      (volume.prod volume) :=
    (hdi.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun p => by ring)
  have h2 := integrable_transport_mul_ml B' hu (3 / 2 * B.cv)
  have h3 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η *
      (B'.Dab Wt s α β (fun Y W => B'.dM s Y W * g s Y W) p.1 p.2 *
        B'.Dab Wt s α β (g s) p.1 p.2)) (volume.prod volume) :=
    integrable_of_lintegral_le (hJc.mul ((SpAux.continuous_Dab B' Wt s α β hdMg).mul huc))
      ENNReal.ofReal_lt_top hB3'
  have hTc : Continuous fun p : Vel 3 × Vel 3 => B'.transport (B'.Dab Wt s α β (g s)) p.1 p.2 :=
    (sm_transport_ml B' huS).continuous
  have h4 : Integrable (fun p : Vel 3 × Vel 3 => bracket p.1 ^ η *
      ((deriv (fun τ => B'.Dab Wt τ α β (g τ) p.1 p.2) s +
        B'.transport (B'.Dab Wt s α β (g s)) p.1 p.2 - B'.Dab Wt s α β
          (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) p.1 p.2) *
        B'.Dab Wt s α β (g s) p.1 p.2)) (volume.prod volume) :=
    integrable_of_lintegral_le (hJc.mul (((hdc.add hTc).sub
      (SpAux.continuous_Dab B' Wt s α β hF12)).mul huc)) ENNReal.ofReal_lt_top hB4'
  have key := integral_split4 η
    (F := fun X V => B'.Dab Wt s α β (fun X V => deriv (fun τ => g τ X V) s +
      B'.transport (g s) X V + (B'.dM s X V - 3 / 2 * B.cv) * g s X V) X V *
        B'.Dab Wt s α β (g s) X V)
    (A1 := fun X V => deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s * B'.Dab Wt s α β (g s) X V)
    (A2 := fun X V => (B'.transport (B'.Dab Wt s α β (g s)) X V -
      3 / 2 * B.cv * B'.Dab Wt s α β (g s) X V) * B'.Dab Wt s α β (g s) X V)
    (A3 := fun X V => B'.Dab Wt s α β (fun Y W => B'.dM s Y W * g s Y W) X V *
      B'.Dab Wt s α β (g s) X V)
    (A4 := fun X V => (deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
      B'.transport (B'.Dab Wt s α β (g s)) X V - B'.Dab Wt s α β
        (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V) *
      B'.Dab Wt s α β (g s) X V) h1 h2 h3 h4 hpt
  rw [key]
  -- the four integrals
  have e1 : ∫ X, ∫ V, bracket X ^ η *
      (deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s * B'.Dab Wt s α β (g s) X V) =
      1 / 2 * ∫ X, ∫ V, bracket X ^ η * (2 * B'.Dab Wt s α β (g s) X V *
        deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
  have e2 : ∫ X, ∫ V, bracket X ^ η * ((B'.transport (B'.Dab Wt s α β (g s)) X V -
      3 / 2 * B.cv * B'.Dab Wt s α β (g s) X V) * B'.Dab Wt s α β (g s) X V) =
      B'.YkInner Wt s 1 0 η (fun X V => B'.transport (B'.Dab Wt s α β (g s)) X V -
        3 / 2 * B.cv * B'.Dab Wt s α β (g s) X V) (B'.Dab Wt s α β (g s)) := by
    rw [YkInner_zero_ml]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only
    rw [integral_const_mul]
  have b3 := (ofReal_abs_integral_integral_le' (fun X V => bracket X ^ η *
      (B'.Dab Wt s α β (fun Y W => B'.dM s Y W * g s Y W) X V *
        B'.Dab Wt s α β (g s) X V))).trans hB3'
  have b4 := (ofReal_abs_integral_integral_le' (fun X V => bracket X ^ η *
      ((deriv (fun τ => B'.Dab Wt τ α β (g τ) X V) s +
        B'.transport (B'.Dab Wt s α β (g s)) X V - B'.Dab Wt s α β
          (fun Y W => deriv (fun τ => g τ Y W) s + B'.transport (g s) Y W) X V) *
        B'.Dab Wt s α β (g s) X V))).trans hB4'
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA2 hX1)] at b3
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA3 hX2)] at b4
  -- Lemma 6.6 for `u`
  have hT := hCT B' hB' s hs.le _ hu
  rw [← e2] at hT
  have hYu : (YNormSq η (B'.Dab Wt s α β (g s))).toReal ≤ N := by
    have h := Finset.single_le_sum
      (f := fun q : MI × MI => (YNormSq η (B'.Dab Wt s q.1 q.2 (g s))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hmem
    rw [hN]; exact h
  have hLu : (B'.YLamNormSq Q s η (B'.Dab Wt s α β (g s))).toReal ≤ L := by
    have h := Finset.single_le_sum
      (f := fun q : MI × MI => (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 (g s))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hmem
    rw [hL]; exact h
  have hN2 : B'.YkNorm Wt s 1 0 η (B'.Dab Wt s α β (g s)) ^ 2 =
      (YNormSq η (B'.Dab Wt s α β (g s))).toReal := by
    rw [YkNorm, YkNormSq_zero_ml, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hNle : B'.YkNorm Wt s 1 0 η (B'.Dab Wt s α β (g s)) ≤ √N := by
    rw [YkNorm, YkNormSq_zero_ml]; exact Real.sqrt_le_sqrt hYu
  have hLle : B'.YkLamNorm Q Wt s 1 0 η (B'.Dab Wt s α β (g s)) ≤ √L := by
    rw [YkLamNorm, YkLamNormSq_zero_ml]; exact Real.sqrt_le_sqrt hLu
  have hprod : CT * B'.YkNorm Wt s 1 0 η (B'.Dab Wt s α β (g s)) *
      B'.YkLamNorm Q Wt s 1 0 η (B'.Dab Wt s α β (g s)) ≤ |CT| * X2 := by
    have ha := B'.YkNorm_nonneg_ml Wt s 1 0 η (B'.Dab Wt s α β (g s))
    have hb := B'.YkLamNorm_nonneg_ml Q Wt s 1 0 η (B'.Dab Wt s α β (g s))
    calc CT * B'.YkNorm Wt s 1 0 η (B'.Dab Wt s α β (g s)) *
          B'.YkLamNorm Q Wt s 1 0 η (B'.Dab Wt s α β (g s))
        ≤ |CT| * (B'.YkNorm Wt s 1 0 η (B'.Dab Wt s α β (g s)) *
          B'.YkLamNorm Q Wt s 1 0 η (B'.Dab Wt s α β (g s))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg ha hb)
      _ ≤ |CT| * (√N * √L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hNle hLle hb (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = |CT| * X2 := congrArg _ hX2e.symm
  rw [hN2] at hT
  rw [e1, ge_iff_le]
  have eη : B.cx / 2 * (η - etaBar B.r) * (YNormSq η (B'.Dab Wt s α β (g s))).toReal =
      -(B.cx / 2 * (etaBar B.r - η) * (YNormSq η (B'.Dab Wt s α β (g s))).toReal) := by ring
  rw [eA1, eA2]
  rw [eη] at hT
  have k1 := mul_nonneg hA3 hX1
  have k2 := mul_nonneg (abs_nonneg CT) hX1
  have k3 := mul_nonneg hA2 hX2
  have a3 := (abs_le.1 b3).1
  have a4 := (abs_le.1 b4).2
  linarith [hT, hprod, a3, a4, k1, k2, k3]

/-- **BCGJVY Corollary 6.7**: the `Y^k_η` version, for a time-dependent family:
`⟨(∂_s + T + d_M − (3/2)c̄_v) g, g⟩_{Y^k_η} ≥ ½ d/ds ‖g‖²_{Y^k_η} + (c̄_x/2)(η̄ − η)‖g‖²_{Y^k_η}
− C ‖g‖^{2(1−θ)} ‖g‖^{2θ}_Λ − C ‖g‖ ‖g‖_Λ`. -/
theorem transport_estimate_k (hQ : TransportAdmissible Q B.r) (k : ℕ) {η : ℝ}
    (hη : η ≤ etaBar B.r) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ g : ℝ → PhaseFn, IsRegularFamily η g → ∀ s, 0 < s →
      B'.YkInner Wt s ν k η (fun X V => deriv (fun τ => g τ X V) s + B'.transport (g s) X V +
          (B'.dM s X V - 3 / 2 * B.cv) * g s X V) (g s) ≥
        1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
          B.cx / 2 * (etaBar B.r - η) * B'.YkNorm Wt s ν k η (g s) ^ 2 -
          C * B'.YkNorm Wt s ν k η (g s) ^ (2 * (1 - Q.theta)) *
            B'.YkLamNorm Q Wt s ν k η (g s) ^ (2 * Q.theta) -
          C * B'.YkNorm Wt s ν k η (g s) * B'.YkLamNorm Q Wt s ν k η (g s) := by
  have hg3 := hQ.three_lt_gain
  have hθ0 : 0 ≤ Q.theta := (div_pos (by norm_num) (by linarith)).le
  have hθ1 : Q.theta ≤ 1 := by
    rw [CollisionOperator.theta, div_le_one (by linarith)]; linarith
  have hterm := fun p : MI × MI => B.transport_term_ge Q Wt hQ p.1 p.2 hη
  choose A hA0 hA using hterm
  set At := ∑ p ∈ miPairs k, A p
  have hAt : 0 ≤ At := Finset.sum_nonneg fun p _ => hA0 p
  refine ⟨(miPairs k).card * At * k.factorial, fun B' hB g hg s hs => ?_⟩
  have h := fun p : MI × MI => hA p B' hB g hg s hs
  choose d hd hI using h
  set c : MI × MI → ℝ := fun p : MI × MI => yCoeff ν k p.1 p.2
  set n : MI × MI → ℝ := fun q : MI × MI => (YNormSq η (B'.Dab Wt s q.1 q.2 (g s))).toReal
  set l : MI × MI → ℝ := fun q : MI × MI =>
    (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 (g s))).toReal
  have hc : ∀ p : MI × MI, 0 ≤ c p := fun p => yCoeff_nonneg_ml hν k p.1 p.2
  have hn : ∀ p : MI × MI, 0 ≤ n p := fun _ => ENNReal.toReal_nonneg
  have hl : ∀ p : MI × MI, 0 ≤ l p := fun _ => ENNReal.toReal_nonneg
  set X1 : MI × MI → ℝ := fun p : MI × MI => (∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) ^
    (1 - Q.theta) * (∑ q ∈ miPairs (p.1.abs + p.2.abs), l q) ^ Q.theta
  set X2 : MI × MI → ℝ := fun p : MI × MI => (∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) ^
    (1 - 1 / 2 : ℝ) * (∑ q ∈ miPairs (p.1.abs + p.2.abs), l q) ^ (1 / 2 : ℝ)
  have hX1 : ∀ p, 0 ≤ X1 p := fun p => mul_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hn q) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hl q) _)
  have hX2 : ∀ p, 0 ≤ X2 p := fun p => mul_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hn q) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hl q) _)
  obtain ⟨hN, hL⟩ := B'.YkNorm_sq_eq Q Wt (hg.isPhaseRegular s) hs.le hν k
  set N := B'.YkNorm Wt s ν k η (g s)
  set L := B'.YkLamNorm Q Wt s ν k η (g s)
  have hN0 : 0 ≤ N := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  -- the lower-order terms
  have hsum : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∑ p ∈ miPairs k, c p *
      ((∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) ^ (1 - θ) *
        (∑ q ∈ miPairs (p.1.abs + p.2.abs), l q) ^ θ) ≤
      (miPairs k).card * k.factorial * (N ^ (2 * (1 - θ)) * L ^ (2 * θ)) := by
    intro θ h0 h1
    have key := sum_terms_le (miPairs k) (fun p => miPairs (p.1.abs + p.2.abs)) c n l
      (fun p => (∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) ^ (1 - θ) *
        (∑ q ∈ miPairs (p.1.abs + p.2.abs), l q) ^ θ) h0 h1 zero_le_one
      (Nat.cast_nonneg k.factorial) hc hn hl
      (fun p hp q hq => mem_miPairs_iff_ml.2
      ((mem_miPairs_iff_ml.1 hq).trans (mem_miPairs_iff_ml.1 hp)))
      (fun p hp q hq => yCoeff_le_of_le hν hν1 hp (mem_miPairs_iff_ml.1 hq))
      (fun p _ => by
        rw [one_mul, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hn q) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hl q) _))])
    rw [← hN, ← hL, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0,
      ← Real.rpow_mul hL0] at key
    push_cast at key
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (key.trans (le_of_eq ?_))
    · rw [abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hn q) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun q _ => hl q) _))]
    · ring
  have hs1 := hsum Q.theta hθ0 hθ1
  have hs2 := hsum (1 / 2) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one] at hs2
  -- the time derivative
  have hderiv : deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s =
      ∑ p ∈ miPairs k, c p * d p := by
    have hD : HasDerivAt (fun τ => ∑ p ∈ miPairs k,
        c p * (YNormSq η (B'.Dab Wt τ p.1 p.2 (g τ))).toReal) (∑ p ∈ miPairs k, c p * d p) s :=
      HasDerivAt.fun_sum fun p _ => (hd p).const_mul (c p)
    refine (hD.congr_of_eventuallyEq ?_).deriv
    filter_upwards [lt_mem_nhds hs] with τ hτ
    rw [← (B'.YkNorm_sq_eq Q Wt (hg.isPhaseRegular τ) hτ.le hν k).1, YkNorm,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  -- summation of the `(α, β)` terms
  have hlow : ∀ p ∈ miPairs k, c p * (∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2
      (fun X V => deriv (fun τ => g τ X V) s + B'.transport (g s) X V +
        (B'.dM s X V - 3 / 2 * B.cv) * g s X V) X V * B'.Dab Wt s p.1 p.2 (g s) X V) ≥
      1 / 2 * (c p * d p) + B.cx / 2 * (etaBar B.r - η) * (c p * n p) -
        At * (c p * X1 p) - At * (c p * X2 p) := by
    intro p hp
    have h1 : c p * (1 / 2 * d p + B.cx / 2 * (etaBar B.r - η) * n p - A p * X1 p -
        A p * X2 p) ≤ c p * (∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2
          (fun X V => deriv (fun τ => g τ X V) s + B'.transport (g s) X V +
            (B'.dM s X V - 3 / 2 * B.cv) * g s X V) X V * B'.Dab Wt s p.1 p.2 (g s) X V) := by
      have := mul_le_mul_of_nonneg_left (hI p) (hc p)
      simp only [X1, X2, n, l, ← mul_assoc] at this ⊢
      exact this
    have hAp : A p ≤ At := Finset.single_le_sum (fun q _ => hA0 q) hp
    have e1 : c p * (A p * X1 p) ≤ At * (c p * X1 p) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right hAp (mul_nonneg (hc p) (hX1 p))
    have e2 : c p * (A p * X2 p) ≤ At * (c p * X2 p) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right hAp (mul_nonneg (hc p) (hX2 p))
    have e3 : c p * (1 / 2 * d p + B.cx / 2 * (etaBar B.r - η) * n p - A p * X1 p -
        A p * X2 p) = 1 / 2 * (c p * d p) + B.cx / 2 * (etaBar B.r - η) * (c p * n p) -
        c p * (A p * X1 p) - c p * (A p * X2 p) := by ring
    linarith
  have hY : B'.YkInner Wt s ν k η (fun X V => deriv (fun τ => g τ X V) s +
      B'.transport (g s) X V + (B'.dM s X V - 3 / 2 * B.cv) * g s X V) (g s) =
      ∑ p ∈ miPairs k, c p * (∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2
        (fun X V => deriv (fun τ => g τ X V) s + B'.transport (g s) X V +
          (B'.dM s X V - 3 / 2 * B.cv) * g s X V) X V * B'.Dab Wt s p.1 p.2 (g s) X V) := rfl
  have hNc : ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * (YNormSq η (B'.Dab Wt s p.1 p.2 (g s))).toReal
      = ∑ p ∈ miPairs k, c p * n p := rfl
  rw [hY, hderiv, hN, hNc, ge_iff_le]
  have hsumlow := Finset.sum_le_sum hlow
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumlow
  have e1 : At * ∑ p ∈ miPairs k, c p * X1 p ≤
      At * ((miPairs k).card * k.factorial * (N ^ (2 * (1 - Q.theta)) * L ^ (2 * Q.theta))) :=
    mul_le_mul_of_nonneg_left hs1 hAt
  have e2 : At * ∑ p ∈ miPairs k, c p * X2 p ≤
      At * ((miPairs k).card * k.factorial * (N * L)) :=
    mul_le_mul_of_nonneg_left hs2 hAt
  simp only [X1, X2] at e1 e2 hsumlow
  linarith [e1, e2, hsumlow]

end Background

end KineticTheory.Implosion
