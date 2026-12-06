import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.TransportFM

/-!
# The self-similar derivative of the basis stays in the macroscopic span (BCGJVY Lemma 6.2)

With `A' = ∂_s + c̄_x X·∇_X + c̄_v V·∇_V` (the transport operator without the free transport),
`A'Φᵢ − (d_M + d̃_M + (3/2)c̄_v)Φᵢ ∈ span{Φⱼ}` at every fixed `(s, X)`
(`Background.basis_ss_span_bt`). This is the macroscopic part of the computation in the proof
of Lemma 6.2.

Proof: along the line `t ↦ (s + t, X + t c̄_x X, V + t c̄_v V)` the derivative is `A'`
(`hasDerivAt_line3_bt`); there `d/dt log M₁ = 2(d_M + d̃_M − (3/2)c̄_v)` and
`d/dt V̊ = λV̊ + μ` with `λ, μ` independent of `V`, so the left side is a quadratic polynomial in
`V̊` times `M₁^{1/2}`, which lies in the span of the `pᵢ(V̊)M₁^{1/2}` (`quad_span_bt`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Implosion

/-- **Derivative along a line in `(s, X, V)`**: `d/dt f(s + t, X + tξ, V + tζ)|₀ =
∂_s f + ∇_X f·ξ + ∇_V f·ζ`. -/
theorem hasDerivAt_line3_bt {f : ℝ → Vel 3 → Vel 3 → ℝ} {s : ℝ} {X V : Vel 3} (ξ ζ : Vel 3)
    (hf : DifferentiableAt ℝ (unc3 f) (s, X, V)) :
    HasDerivAt (fun t => f (s + t) (X + t • ξ) (V + t • ζ))
      (deriv (fun τ => f τ X V) s + fderiv ℝ (fun Y => f s Y V) X ξ +
        fderiv ℝ (f s X) V ζ) 0 := by
  set L := fderiv ℝ (unc3 f) (s, X, V)
  have hL : HasFDerivAt (unc3 f) L (s, X, V) := hf.hasFDerivAt
  have h1 : deriv (fun τ => f τ X V) s = L (1, 0, 0) := by
    have := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (X, V)))
    exact this.deriv
  have h2 : fderiv ℝ (fun Y => f s Y V) X ξ = L (0, ξ, 0) := by
    have hin : HasFDerivAt (fun Y : Vel 3 => (s, Y, V))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Vel 3)).prod 0)) X :=
      (hasFDerivAt_const s X).prodMk ((hasFDerivAt_id X).prodMk (hasFDerivAt_const V X))
    have h := (hL.comp X hin).fderiv
    have e : (fun Y => f s Y V) = unc3 f ∘ (fun Y => (s, Y, V)) := rfl
    rw [e, h]; simp
  have h3 : fderiv ℝ (f s X) V ζ = L (0, 0, ζ) := by
    have hin : HasFDerivAt (fun W : Vel 3 => (s, X, W))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((0 : Vel 3 →L[ℝ] Vel 3).prod (ContinuousLinearMap.id ℝ _))) V :=
      (hasFDerivAt_const s V).prodMk ((hasFDerivAt_const X V).prodMk (hasFDerivAt_id V))
    have h := (hL.comp V hin).fderiv
    have e : f s X = unc3 f ∘ (fun W => (s, X, W)) := rfl
    rw [e, h]; simp
  have hγ : HasDerivAt (fun t : ℝ => (s + t, X + t • ξ, V + t • ζ)) ((1 : ℝ), ξ, ζ) 0 :=
    (hasDerivAt_shift s).prodMk ((hasDerivAt_line X ξ).prodMk (hasDerivAt_line V ζ))
  refine (hL.comp_hasDerivAt_of_eq 0 hγ (by simp)).congr_deriv ?_
  rw [h1, h2, h3, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- Every `a + ⟪b, v⟫ + c|v|²` is a combination of the basis polynomials `pⱼ`
(`1 = p₀`, `vₖ = pₖ/√κ`, `|v|² = (√6 p₄ + 3)/κ`). -/
theorem quad_span_bt (a : ℝ) (b : Vel 3) (c : ℝ) :
    ∃ d : Fin 5 → ℝ, ∀ v, a + ⟪b, v⟫ + c * ‖v‖ ^ 2 = ∑ j, d j * refPoly j v := by
  have hk : kappa ≠ 0 := by unfold kappa; norm_num
  have hsk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : √6 ≠ 0 := by positivity
  refine ⟨![a + 3 * c / kappa, b 0 / √kappa, b 1 / √kappa, b 2 / √kappa, c * √6 / kappa],
    fun v => ?_⟩
  have hb : ⟪b, v⟫ = b 0 * v 0 + b 1 * v 1 + b 2 * v 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  simp only [Fin.sum_univ_five, refPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, hb]
  field_simp
  ring

namespace Background

variable (B : Background)

/-- `log M₁` along the line `(s + t, X + t c̄_x X, V + t c̄_v V)`: its derivative is
`2(d_M + d̃_M − (3/2)c̄_v)`. -/
theorem hasDerivAt_logM1_A_bt (s : ℝ) (X V : Vel 3) :
    HasDerivAt (fun t : ℝ => Real.log (B.M1 (s + t) (X + t • (B.cx • X))
      (V + t • (B.cv • V)))) (2 * (B.dM s X V + B.dMtilde s X V - 3 / 2 * B.cv)) 0 := by
  have hdiff : DifferentiableAt ℝ (unc3 fun τ Y W => Real.log (B.M1 τ Y W)) (s, X, V) := by
    have h : ContDiff ℝ ∞ (unc3 fun τ Y W => Real.log (B.M1 τ Y W)) :=
      B.contDiff_M1.log fun p => (B.M1_pos p.1 p.2.1 p.2.2).ne'
    exact h.differentiable (by simp) _
  refine (hasDerivAt_line3_bt (B.cx • X) (B.cv • V) hdiff).congr_deriv ?_
  simp only [dM, dMtilde, transport, freeTransport, map_add]
  ring

/-- `M₁^{1/2}` along the line `(s + t, X + t c̄_x X, V + t c̄_v V)`. -/
theorem hasDerivAt_sqrtM1_A_bt (s : ℝ) (X V : Vel 3) :
    HasDerivAt (fun t : ℝ => √(B.M1 (s + t) (X + t • (B.cx • X)) (V + t • (B.cv • V))))
      (√(B.M1 s X V) * (B.dM s X V + B.dMtilde s X V - 3 / 2 * B.cv)) 0 := by
  have e : ∀ x : ℝ, 0 < x → √x = Real.exp (Real.log x * (1 / 2)) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  have hf : (fun t : ℝ => √(B.M1 (s + t) (X + t • (B.cx • X)) (V + t • (B.cv • V)))) =
      fun t => Real.exp (Real.log (B.M1 (s + t) (X + t • (B.cx • X))
        (V + t • (B.cv • V))) * (1 / 2)) := funext fun t => e _ (B.M1_pos _ _ _)
  rw [hf]
  refine ((B.hasDerivAt_logM1_A_bt s X V).mul_const (1 / 2)).exp.congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [← e _ (B.M1_pos s X V)]
  ring

/-- `Φᵢ` is jointly smooth in `(s, X, V)`. -/
theorem contDiff_basis_bt (i : Fin 5) :
    ContDiff ℝ ∞ (unc3 fun τ Y W => B.basis i τ Y W) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Vring p.1 p.2.1 p.2.2) := by
    unfold Vring
    exact (B.contDiff_Cs3.inv fun p => (B.Cs_pos _ _).ne').smul
      (contDiff_snd.snd.sub (B.contDiff_Ubar.comp contDiff_snd.fst))
  exact ((FMAux.contDiff_refPoly i).comp hV).mul B.contDiff_sqrtM1

/-- `d/dt V̊` along the line is `λV̊ + μ` with `λ = c̄_v − Ċ/C̄`, `μ = C̄⁻¹(c̄_v Ū − DŪ(c̄_x X))`
independent of `V`. -/
theorem vringDot_eq_bt (s : ℝ) (X V : Vel 3) :
    (-(fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X) / B.Cs s X ^ 2)) •
        (V - B.Ubar X) + (B.Cs s X)⁻¹ • (B.cv • V - fderiv ℝ B.Ubar X (B.cx • X)) =
      (B.cv - fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X) / B.Cs s X) •
          B.Vring s X V +
        (B.Cs s X)⁻¹ • (B.cv • B.Ubar X - fderiv ℝ B.Ubar X (B.cx • X)) := by
  have hC := (B.Cs_pos s X).ne'
  set Ċ := fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X)
  set C := B.Cs s X
  set U := B.Ubar X
  set A := fderiv ℝ B.Ubar X (B.cx • X)
  rw [Vring]
  have key : B.cv • V = B.cv • (V - U) + B.cv • U := by rw [← smul_add, sub_add_cancel]
  rw [key]
  have e1 : -(Ċ / C ^ 2) = (B.cv - Ċ / C) * C⁻¹ - B.cv * C⁻¹ := by field_simp; ring
  rw [e1]
  module

/-- **`A'Φᵢ − (d_M + d̃_M + (3/2)c̄_v)Φᵢ ∈ span{Φⱼ}`** at fixed `(s, X)`, where
`A' = ∂_s + c̄_x X·∇_X + c̄_v V·∇_V` (the macroscopic part of Lemma 6.2). -/
theorem basis_ss_span_bt (i : Fin 5) (s : ℝ) (X : Vel 3) :
    ∃ d : Fin 5 → ℝ, ∀ V,
      deriv (fun τ => B.basis i τ X V) s + B.cx * fderiv ℝ (fun Y => B.basis i s Y V) X X +
        B.cv * fderiv ℝ (B.basis i s X) V V -
        (B.dM s X V + B.dMtilde s X V + 3 / 2 * B.cv) * B.basis i s X V =
      ∑ j, d j * B.basis j s X V := by
  obtain ⟨a, b, c, hp⟩ := refPoly_quad_bs i
  set Ċ := fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X) with hĊ
  set lam := B.cv - Ċ / B.Cs s X with hlam
  set mu' : Vel 3 := (B.Cs s X)⁻¹ • (B.cv • B.Ubar X - fderiv ℝ B.Ubar X (B.cx • X)) with hmu
  obtain ⟨d, hd⟩ := quad_span_bt (⟪b, mu'⟫ - 3 * B.cv * a)
    (lam • b + (2 * c) • mu' - (3 * B.cv) • b) (2 * c * lam - 3 * B.cv * c)
  refine ⟨d, fun V => ?_⟩
  -- the derivative along the line, computed in two ways
  have hgen := hasDerivAt_line3_bt (B.cx • X) (B.cv • V)
    ((B.contDiff_basis_bt i).differentiable (by simp) (s, X, V))
  have hv := B.hasDerivAt_Vring_line_bs s X V (B.cx • X) (B.cv • V)
  rw [B.vringDot_eq_bt s X V] at hv
  set v := fun t : ℝ => B.Vring (s + t) (X + t • (B.cx • X)) (V + t • (B.cv • V))
  have hpol := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_const (0 : ℝ) b).inner ℝ hv)).add
    (hv.norm_sq.const_mul c)
  have hpol' := hpol.congr_of_eventuallyEq (f₁ := fun t => refPoly i (v t))
    (Filter.Eventually.of_forall fun t => by simp only [hp, Pi.add_apply])
  have hb := hpol'.mul (B.hasDerivAt_sqrtM1_A_bt s X V)
  have hb' : HasDerivAt (fun t => B.basis i (s + t) (X + t • (B.cx • X)) (V + t • (B.cv • V)))
      _ 0 := hb
  have hu := hgen.unique hb'
  simp only [map_smul, smul_eq_mul, zero_smul, add_zero] at hu
  have hv0 : v 0 = B.Vring s X V := by simp [v]
  simp only [hv0, inner_zero_left, zero_add] at hu
  set W := B.Vring s X V
  set M := √(B.M1 s X V)
  have hLHS : deriv (fun τ => B.basis i τ X V) s +
      B.cx * fderiv ℝ (fun Y => B.basis i s Y V) X X + B.cv * fderiv ℝ (B.basis i s X) V V -
      (B.dM s X V + B.dMtilde s X V + 3 / 2 * B.cv) * B.basis i s X V =
      ((⟪b, mu'⟫ - 3 * B.cv * a) + ⟪lam • b + (2 * c) • mu' - (3 * B.cv) • b, W⟫ +
        (2 * c * lam - 3 * B.cv * c) * ‖W‖ ^ 2) * M := by
    have hB : B.basis i s X V = refPoly i W * M := rfl
    rw [hu, hB, hp]
    simp only [hlam, hmu, hĊ]
    simp only [inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
      inner_smul_right, inner_smul_left, map_smul, real_inner_self_eq_norm_sq,
      real_inner_comm W b, real_inner_comm W (B.Ubar X),
      real_inner_comm W (fderiv ℝ B.Ubar X X), RCLike.conj_to_real]
    ring
  rw [hLHS, hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [basis, W, M]; ring

end Background

end KineticTheory.Implosion
