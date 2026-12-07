import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.MomentIdentity.MacroBase

/-!
# The moment identity (3.11): Gaussian moments of the macroscopic part

BCGJVY Appendix A.2 (Lemma A.2). For a macro field `W = (u, p, b)` and the macroscopic
perturbation `M₁^{1/2}F_M(W) = M₁ (ρ + κ u·V̊ + (2p − 3b)(κ|V̊|² − 3)/6)` (`ρ = p + b`,
`κ = 5/3`), at a point `Y` with `C = C̄_s(Y)`, `U = Ū(Y)`, `V = U + C V̊`:

* `∫ M₁^{1/2}F_M V̊ᵢV̊ⱼ = p δᵢⱼ`, `∫ M₁^{1/2}F_M |V̊|² V̊ = 3u` (Lemma A.2), hence
  `gauss_one`, `gauss_vec`, `gauss_P` (the fluxes `∫ M₁^{1/2}F_M Vₖ ψ(V̊)`);
* `gauss_dvec`, `gauss_dP`: the moments against `∂_V V̊ = dVr V` (the spatial derivative of
  `V̊` in the direction `V`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3)

namespace GaussAux

variable {u : Vel 3} {θ : ℝ}

/-- `∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * (⟪b, v - u⟫ * ⟪c, v - u⟫))` vanishes. -/
theorem mm_odd3 (a b c : Vel 3) :
    ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * (⟪b, v - u⟫ * ⟪c, v - u⟫)) = 0 := by
  have h := integral_maxwellian_mul_odd (ρ := 1) (θ := θ) (u := u)
    (fun w => ⟪a, w⟫ * (⟪b, w⟫ * ⟪c, w⟫)) (fun w => by simp only [inner_neg_right]; ring)
  simpa using h

/-- `∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * ‖v - u‖ ^ 4)` vanishes. -/
theorem mm_odd5 (a : Vel 3) :
    ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * ‖v - u‖ ^ 4) = 0 := by
  have h := integral_maxwellian_mul_odd (ρ := 1) (θ := θ) (u := u)
    (fun w => ⟪a, w⟫ * ‖w‖ ^ 4) (fun w => by simp only [inner_neg_right, norm_neg]; ring)
  simpa using h

/-- `∑ₖ ⟪eₖ, E eₖ⟫`. -/
def trc (E : Vel 3 →L[ℝ] Vel 3) : ℝ :=
  ∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), E (EuclideanSpace.single k 1)⟫

/-- If `0 < θ`, then `∫ v, maxwellian 1 u θ v * ⟪v - u, E (v - u)⟫` equals `θ * trc E`. -/
theorem mmQ (hθ : 0 < θ) (E : Vel 3 →L[ℝ] Vel 3) :
    ∫ v, maxwellian 1 u θ v * ⟪v - u, E (v - u)⟫ = θ * trc E := by
  simp_rw [Background.inner_clm_self E, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => by maxwellian_integrable]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub hθ, trc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]; ring

/-- If `0 < θ`, then `∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * ⟪v - u, E (v - u)⟫)` vanishes. -/
theorem mmQ1 (hθ : 0 < θ) (E : Vel 3 →L[ℝ] Vel 3) (a : Vel 3) :
    ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * ⟪v - u, E (v - u)⟫) = 0 := by
  simp_rw [Background.inner_clm_self E, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => by maxwellian_integrable]
  exact Finset.sum_eq_zero fun k _ => mm_odd3 _ _ _

/-- If `0 < θ`, then `∫ v, maxwellian 1 u θ v * (‖v - u‖ ^ 2 * ⟪v - u, E (v - u)⟫)` equals `5 * θ
^ 2 * trc E`. -/
theorem mmQN (hθ : 0 < θ) (E : Vel 3 →L[ℝ] Vel 3) :
    ∫ v, maxwellian 1 u θ v * (‖v - u‖ ^ 2 * ⟪v - u, E (v - u)⟫) = 5 * θ ^ 2 * trc E := by
  have e : ∀ v, maxwellian 1 u θ v * (‖v - u‖ ^ 2 * ⟪v - u, E (v - u)⟫) =
      ∑ k : Fin 3, maxwellian 1 u θ v * (⟪EuclideanSpace.single k (1 : ℝ), v - u⟫ *
        (⟪E (EuclideanSpace.single k 1), v - u⟫ * ‖v - u‖ ^ 2)) := by
    intro v; rw [Background.inner_clm_self E, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => by maxwellian_integrable]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ, trc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by push_cast; ring


/-- `fun v : Vel 3 => ⟪v - u, E (v - u)⟫` is continuous and grows at most polynomially in
velocity. -/
theorem pg_quad (E : Vel 3 →L[ℝ] Vel 3) : PolyGrowth fun v : Vel 3 => ⟪v - u, E (v - u)⟫ := by
  refine ⟨by fun_prop, ‖E‖ * (1 + ‖u‖) ^ 2, 2, fun v => ?_⟩
  have h1 : ‖v - u‖ ≤ (1 + ‖u‖) * (1 + ‖v‖) := by
    have := norm_sub_le v u; nlinarith [norm_nonneg u, norm_nonneg v]
  rw [Real.norm_eq_abs]
  calc |⟪v - u, E (v - u)⟫| ≤ ‖v - u‖ * ‖E (v - u)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v - u‖ * (‖E‖ * ‖v - u‖) := by gcongr; exact E.le_opNorm _
    _ = ‖E‖ * ‖v - u‖ ^ 2 := by ring
    _ ≤ ‖E‖ * ((1 + ‖u‖) * (1 + ‖v‖)) ^ 2 := by gcongr
    _ = _ := by ring

/-- The Maxwellian integral distributes over the six integrable velocity contributions. -/
theorem int6 (hθ : 0 < θ) {T0 T1 T2 T3 T4 T5 : Vel 3 → ℝ} (h0 : PolyGrowth T0)
    (h1 : PolyGrowth T1) (h2 : PolyGrowth T2) (h3 : PolyGrowth T3) (h4 : PolyGrowth T4)
    (h5 : PolyGrowth T5) :
    ∫ v, maxwellian 1 u θ v * (T0 v + T1 v + T2 v + T3 v + T4 v + T5 v) =
      (∫ v, maxwellian 1 u θ v * T0 v) + (∫ v, maxwellian 1 u θ v * T1 v) +
      (∫ v, maxwellian 1 u θ v * T2 v) + (∫ v, maxwellian 1 u θ v * T3 v) +
      (∫ v, maxwellian 1 u θ v * T4 v) + (∫ v, maxwellian 1 u θ v * T5 v) := by
  have i0 := h0.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i1 := h1.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i2 := h2.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i3 := h3.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i4 := h4.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i5 := h5.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  set M := maxwellian 1 u θ
  have j1 : Integrable (fun v => M v * T0 v + M v * T1 v) := i0.add i1
  have j2 : Integrable (fun v => M v * T0 v + M v * T1 v + M v * T2 v) := j1.add i2
  have j3 : Integrable (fun v => M v * T0 v + M v * T1 v + M v * T2 v + M v * T3 v) :=
    j2.add i3
  have j4 : Integrable (fun v => M v * T0 v + M v * T1 v + M v * T2 v + M v * T3 v +
    M v * T4 v) := j3.add i4
  simp only [mul_add]
  rw [integral_add j4 i5, integral_add j3 i4, integral_add j2 i3, integral_add j1 i2,
    integral_add i0 i1]

/-- The test polynomial `e₀ + ⟪e₁, w⟫ + e₂|w|² + ⟪f₁, w⟫⟪f₂, w⟫ + ⟪w, E w⟫ + ⟪e₃, w⟫|w|²`. -/
def phiP (e0 : ℝ) (e1 : Vel 3) (e2 : ℝ) (f1 f2 : Vel 3) (E : Vel 3 →L[ℝ] Vel 3) (e3 w : Vel 3) :
    ℝ :=
  e0 + ⟪e1, w⟫ + e2 * ‖w‖ ^ 2 + ⟪f1, w⟫ * ⟪f2, w⟫ + ⟪w, E w⟫ + ⟪e3, w⟫ * ‖w‖ ^ 2

variable (e0 : ℝ) (e1 : Vel 3) (e2 : ℝ) (f1 f2 : Vel 3) (E : Vel 3 →L[ℝ] Vel 3) (e3 : Vel 3)

/-- If `0 < θ`, then `∫ v, maxwellian 1 u θ v * phiP e0 e1 e2 f1 f2 E e3 (v - u)` equals `e0 + 3 *
θ * e2 + θ * ⟪f1, f2⟫ + θ * trc E`. -/
theorem mmA (hθ : 0 < θ) :
    ∫ v, maxwellian 1 u θ v * phiP e0 e1 e2 f1 f2 E e3 (v - u) =
      e0 + 3 * θ * e2 + θ * ⟪f1, f2⟫ + θ * trc E := by
  rw [show (fun v => maxwellian 1 u θ v * phiP e0 e1 e2 f1 f2 E e3 (v - u)) = fun v =>
      maxwellian 1 u θ v * ((fun _ => e0) v + (fun v => ⟪e1, v - u⟫) v +
        (fun v => e2 * ‖v - u‖ ^ 2) v + (fun v => ⟪f1, v - u⟫ * ⟪f2, v - u⟫) v +
        (fun v => ⟪v - u, E (v - u)⟫) v + (fun v => ⟪e3, v - u⟫ * ‖v - u‖ ^ 2) v) from rfl,
    int6 hθ (by poly_growth) (by poly_growth) (by poly_growth) (by poly_growth) (pg_quad E)
      (by poly_growth)]
  have h1 : ∫ v, maxwellian 1 u θ v * (e2 * ‖v - u‖ ^ 2) = 3 * θ * e2 := by
    simp_rw [mul_left_comm _ e2]
    rw [integral_const_mul, integral_maxwellian_mul_norm_sub_sq hθ]; push_cast; ring
  have h2 : ∫ v, maxwellian 1 u θ v * (⟪e3, v - u⟫ * ‖v - u‖ ^ 2) = 0 :=
    integral_maxwellian_mul_inner_sub_mul_norm_sub_sq hθ e3
  rw [integral_mul_const, integral_maxwellian hθ, integral_maxwellian_mul_inner_sub hθ, h1,
    integral_maxwellian_mul_inner_sub_mul_inner_sub hθ, mmQ hθ, h2]
  ring

/-- If `0 < θ`, then `∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * phiP e0 e1 e2 f1 f2 E e3 (v - u))`
equals `θ * ⟪a, e1⟫ + 5 * θ ^ 2 * ⟪a, e3⟫`. -/
theorem mma (hθ : 0 < θ) (a : Vel 3) :
    ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * phiP e0 e1 e2 f1 f2 E e3 (v - u)) =
      θ * ⟪a, e1⟫ + 5 * θ ^ 2 * ⟪a, e3⟫ := by
  have key := int6 hθ (u := u) (T0 := fun v => ⟪a, v - u⟫ * e0)
    (T1 := fun v => ⟪a, v - u⟫ * ⟪e1, v - u⟫) (T2 := fun v => ⟪a, v - u⟫ * (e2 * ‖v - u‖ ^ 2))
    (T3 := fun v => ⟪a, v - u⟫ * (⟪f1, v - u⟫ * ⟪f2, v - u⟫))
    (T4 := fun v => ⟪a, v - u⟫ * ⟪v - u, E (v - u)⟫)
    (T5 := fun v => ⟪a, v - u⟫ * (⟪e3, v - u⟫ * ‖v - u‖ ^ 2)) (by poly_growth)
    (by poly_growth) (by poly_growth) (by poly_growth)
    ((by poly_growth : PolyGrowth fun v : Vel 3 => ⟪a, v - u⟫).mul (pg_quad E))
    (by poly_growth)
  refine (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)).trans (key.trans ?_)
  · simp only [phiP]; ring
  have h0 : ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * e0) = 0 := by
    simp_rw [← mul_assoc]; rw [integral_mul_const, integral_maxwellian_mul_inner_sub hθ,
      zero_mul]
  have h2 : ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * (e2 * ‖v - u‖ ^ 2)) = 0 := by
    simp_rw [mul_left_comm _ e2]
    rw [integral_const_mul, integral_maxwellian_mul_inner_sub_mul_norm_sub_sq hθ, mul_zero]
  have h5 : ∫ v, maxwellian 1 u θ v * (⟪a, v - u⟫ * (⟪e3, v - u⟫ * ‖v - u‖ ^ 2)) =
      5 * θ ^ 2 * ⟪a, e3⟫ := by
    rw [integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ]; push_cast; ring
  rw [h0, integral_maxwellian_mul_inner_sub_mul_inner_sub hθ, h2, mm_odd3, mmQ1 hθ, h5]
  ring

/-- If `0 < θ`, then `∫ v, maxwellian 1 u θ v * (‖v - u‖ ^ 2 * phiP e0 e1 e2 f1 f2 E e3 (v - u))`
equals `3 * θ * e0 + 15 * θ ^ 2 * e2 + 5 * θ ^ 2 * ⟪f1, f2⟫ + 5 * θ ^ 2 * trc E`. -/
theorem mmc (hθ : 0 < θ) :
    ∫ v, maxwellian 1 u θ v * (‖v - u‖ ^ 2 * phiP e0 e1 e2 f1 f2 E e3 (v - u)) =
      3 * θ * e0 + 15 * θ ^ 2 * e2 + 5 * θ ^ 2 * ⟪f1, f2⟫ + 5 * θ ^ 2 * trc E := by
  have key := int6 hθ (u := u) (T0 := fun v => e0 * ‖v - u‖ ^ 2)
    (T1 := fun v => ⟪e1, v - u⟫ * ‖v - u‖ ^ 2) (T2 := fun v => e2 * ‖v - u‖ ^ 4)
    (T3 := fun v => ⟪f1, v - u⟫ * (⟪f2, v - u⟫ * ‖v - u‖ ^ 2))
    (T4 := fun v => ‖v - u‖ ^ 2 * ⟪v - u, E (v - u)⟫)
    (T5 := fun v => ⟪e3, v - u⟫ * ‖v - u‖ ^ 4) (by poly_growth)
    (by poly_growth) (by poly_growth) (by poly_growth)
    ((by poly_growth : PolyGrowth fun v : Vel 3 => ‖v - u‖ ^ 2).mul (pg_quad E))
    (by poly_growth)
  refine (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)).trans (key.trans ?_)
  · simp only [phiP]; ring
  simp_rw [mul_left_comm _ e0, mul_left_comm _ e2]
  rw [integral_const_mul, integral_const_mul, integral_maxwellian_mul_norm_sub_sq hθ,
    integral_maxwellian_mul_inner_sub_mul_norm_sub_sq hθ,
    integral_maxwellian_mul_norm_sub_pow_four hθ,
    integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ, mmQN hθ, mm_odd5]
  push_cast; ring

/-- **Master moment**: `∫ M (A + ⟪a, w⟫ + c|w|²) φ(w)`, `w = v − u`. -/
theorem mm_master (hθ : 0 < θ) (A : ℝ) (a : Vel 3) (c : ℝ) :
    ∫ v, maxwellian 1 u θ v * ((A + ⟪a, v - u⟫ + c * ‖v - u‖ ^ 2) *
        phiP e0 e1 e2 f1 f2 E e3 (v - u)) =
      A * (e0 + 3 * θ * e2 + θ * ⟪f1, f2⟫ + θ * trc E) +
        (θ * ⟪a, e1⟫ + 5 * θ ^ 2 * ⟪a, e3⟫) +
        c * (3 * θ * e0 + 15 * θ ^ 2 * e2 + 5 * θ ^ 2 * ⟪f1, f2⟫ + 5 * θ ^ 2 * trc E) := by
  have hp : PolyGrowth (fun v : Vel 3 => phiP e0 e1 e2 f1 f2 E e3 (v - u)) := by
    have h := ((((((by poly_growth : PolyGrowth fun v : Vel 3 => e0 + ⟪e1, v - u⟫ +
      e2 * ‖v - u‖ ^ 2 + ⟪f1, v - u⟫ * ⟪f2, v - u⟫)).add (pg_quad E (u := u))).add
      (by poly_growth : PolyGrowth fun v : Vel 3 => ⟪e3, v - u⟫ * ‖v - u‖ ^ 2))))
    exact h
  have i1 := hp.integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i2 := ((by poly_growth : PolyGrowth fun v : Vel 3 => ⟪a, v - u⟫).mul
    hp).integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have i3 := ((by poly_growth : PolyGrowth fun v : Vel 3 => ‖v - u‖ ^ 2).mul
    hp).integrable_maxwellian_mul (ρ := 1) (u := u) hθ
  have e : ∀ v, maxwellian 1 u θ v * ((A + ⟪a, v - u⟫ + c * ‖v - u‖ ^ 2) *
      phiP e0 e1 e2 f1 f2 E e3 (v - u)) =
      A * (maxwellian 1 u θ v * phiP e0 e1 e2 f1 f2 E e3 (v - u)) +
      maxwellian 1 u θ v * (⟪a, v - u⟫ * phiP e0 e1 e2 f1 f2 E e3 (v - u)) +
      c * (maxwellian 1 u θ v * (‖v - u‖ ^ 2 * phiP e0 e1 e2 f1 f2 E e3 (v - u))) :=
    fun v => by ring
  have j1 : Integrable (fun v => A * (maxwellian 1 u θ v * phiP e0 e1 e2 f1 f2 E e3 (v - u)) +
      maxwellian 1 u θ v * (⟪a, v - u⟫ * phiP e0 e1 e2 f1 f2 E e3 (v - u))) :=
    (i1.const_mul A).add i2
  simp_rw [e]
  rw [integral_add j1 (i3.const_mul c), integral_add (i1.const_mul A) i2,
    integral_const_mul, integral_const_mul, mmA _ _ _ _ _ _ _ hθ, mma _ _ _ _ _ _ _ hθ,
    mmc _ _ _ _ _ _ _ hθ]


/-- `⟪x, y⟫` equals `x 0 * y 0 + x 1 * y 1 + x 2 * y 2`. -/
theorem inner3 (x y : Vel 3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

end GaussAux

variable (B : KineticTheory.Implosion.Background) (s : ℝ) (W : MacroField) (Y : Vel 3)

/-- `M₁^{1/2}F_M(W) = M (A + ⟪a, w⟫ + c|w|²)`, `w = V − Ū`. -/
theorem sqrtM1_FM (V : Vel 3) :
    √(B.M1 s Y V) * B.FM s W Y V = maxwellian 1 (B.Ubar Y) (B.thetaS s Y) V *
      (((W Y).2.1 + (W Y).2.2 - (2 * (W Y).2.1 - 3 * (W Y).2.2) / 2) +
        ⟪(kappa / B.Cs s Y) • (W Y).1, V - B.Ubar Y⟫ +
        (2 * (W Y).2.1 - 3 * (W Y).2.2) * kappa / (6 * B.Cs s Y ^ 2) * ‖V - B.Ubar Y‖ ^ 2) := by
  have hC := (B.Cs_pos s Y).ne'
  have hM : √(B.M1 s Y V) * √(B.M1 s Y V) = maxwellian 1 (B.Ubar Y) (B.thetaS s Y) V :=
    Real.mul_self_sqrt (le_of_lt (B.M1_pos s Y V))
  have hk : √kappa * √kappa = kappa := Real.mul_self_sqrt (by unfold kappa; norm_num)
  have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h6' : √6 ≠ 0 := by positivity
  have e : √(B.M1 s Y V) * B.FM s W Y V = (√(B.M1 s Y V) * √(B.M1 s Y V)) *
      (((W Y).2.1 + (W Y).2.2) + √kappa * √kappa * ((W Y).1 0 * B.Vring s Y V 0 +
        (W Y).1 1 * B.Vring s Y V 1 + (W Y).1 2 * B.Vring s Y V 2) +
        (2 * (W Y).2.1 - 3 * (W Y).2.2) * (kappa * ‖B.Vring s Y V‖ ^ 2 - 3) / (√6 * √6)) := by
    simp only [Background.FM, Background.basis, refPoly]; field_simp
  rw [e, hM, hk, h6]
  congr 1
  simp only [Background.Vring, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, GaussAux.inner3, RCLike.conj_to_real]
  field_simp
  ring

/-- `M₁^{1/2}F_M(W) φ` is integrable for `φ` of polynomial growth. -/
theorem integrable_FM_mul {φ : Vel 3 → ℝ} (hφ : PolyGrowth φ) :
    Integrable (fun V => √(B.M1 s Y V) * B.FM s W Y V * φ V) := by
  have hq : PolyGrowth fun V : Vel 3 =>
      (((W Y).2.1 + (W Y).2.2 - (2 * (W Y).2.1 - 3 * (W Y).2.2) / 2) +
        ⟪(kappa / B.Cs s Y) • (W Y).1, V - B.Ubar Y⟫ +
        (2 * (W Y).2.1 - 3 * (W Y).2.2) * kappa / (6 * B.Cs s Y ^ 2) * ‖V - B.Ubar Y‖ ^ 2) := by
    poly_growth
  refine ((hq.mul hφ).integrable_maxwellian_mul (ρ := 1) (u := B.Ubar Y)
    (B.thetaS_pos s Y)).congr (Filter.Eventually.of_forall fun V => ?_)
  simp only
  rw [sqrtM1_FM]; ring

open GaussAux in
/-- Reduction of a moment of `M₁^{1/2}F_M(W)` to the master moment. -/
theorem gauss_reduce {φ : Vel 3 → ℝ} (e0 : ℝ) (e1 : Vel 3) (e2 : ℝ) (f1 f2 : Vel 3)
    (E : Vel 3 →L[ℝ] Vel 3) (e3 : Vel 3)
    (hφ : ∀ V, φ V = phiP e0 e1 e2 f1 f2 E e3 (V - B.Ubar Y)) :
    ∫ V, √(B.M1 s Y V) * B.FM s W Y V * φ V =
      ((W Y).2.1 + (W Y).2.2 - (2 * (W Y).2.1 - 3 * (W Y).2.2) / 2) *
          (e0 + 3 * B.thetaS s Y * e2 + B.thetaS s Y * ⟪f1, f2⟫ + B.thetaS s Y * trc E) +
        (B.thetaS s Y * ⟪(kappa / B.Cs s Y) • (W Y).1, e1⟫ +
          5 * B.thetaS s Y ^ 2 * ⟪(kappa / B.Cs s Y) • (W Y).1, e3⟫) +
        (2 * (W Y).2.1 - 3 * (W Y).2.2) * kappa / (6 * B.Cs s Y ^ 2) *
          (3 * B.thetaS s Y * e0 + 15 * B.thetaS s Y ^ 2 * e2 +
            5 * B.thetaS s Y ^ 2 * ⟪f1, f2⟫ + 5 * B.thetaS s Y ^ 2 * trc E) := by
  rw [← mm_master e0 e1 e2 f1 f2 E e3 (B.thetaS_pos s Y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only
  rw [sqrtM1_FM, hφ]; ring

/-- `∫ V, √(B.M1 s Y V) * B.FM s W Y V * V k` equals `B.Ubar Y k * ((W Y).2.1 + (W Y).2.2) + B.Cs
s Y * (W Y).1 k`. -/
theorem gauss_one (k : Fin 3) :
    ∫ V, √(B.M1 s Y V) * B.FM s W Y V * V k =
      B.Ubar Y k * ((W Y).2.1 + (W Y).2.2) + B.Cs s Y * (W Y).1 k := by
  rw [gauss_reduce B s W Y (B.Ubar Y k) (EuclideanSpace.single k 1) 0 0 0 0 0 (fun V => by
    simp [GaussAux.phiP, EuclideanSpace.inner_single_left])]
  have hC := (B.Cs_pos s Y).ne'
  simp [GaussAux.trc, Background.thetaS, inner_smul_left, kappa,
    EuclideanSpace.inner_single_right]
  field_simp
  ring

/-- `∫ V, √(B.M1 s Y V) * B.FM s W Y V * (V k * B.Vring s Y V j)` equals `B.Ubar Y k * (W Y).1 j +
if k = j then B.Cs s Y * (W Y).2.1 else 0`. -/
theorem gauss_vec (k j : Fin 3) :
    ∫ V, √(B.M1 s Y V) * B.FM s W Y V * (V k * B.Vring s Y V j) =
      B.Ubar Y k * (W Y).1 j + if k = j then B.Cs s Y * (W Y).2.1 else 0 := by
  have hC := (B.Cs_pos s Y).ne'
  rw [gauss_reduce B s W Y 0 ((B.Ubar Y k * (B.Cs s Y)⁻¹) • EuclideanSpace.single j 1) 0
    ((B.Cs s Y)⁻¹ • EuclideanSpace.single k 1) (EuclideanSpace.single j 1) 0 0 (fun V => by
    simp [GaussAux.phiP, EuclideanSpace.inner_single_left, inner_smul_left, Background.Vring]
    ring)]
  simp [GaussAux.trc, Background.thetaS, inner_smul_left, inner_smul_right, kappa,
    EuclideanSpace.inner_single_right, PiLp.single_apply]
  by_cases h : k = j
  · subst h; simp; field_simp; ring
  · simp [h, Ne.symm h]; field_simp

/-- `∫ V, √(B.M1 s Y V) * B.FM s W Y V * (V k * (‖B.Vring s Y V‖ ^ 2 / 3))` equals `B.Ubar Y k *
(W Y).2.1 + B.Cs s Y * (W Y).1 k`. -/
theorem gauss_P (k : Fin 3) :
    ∫ V, √(B.M1 s Y V) * B.FM s W Y V * (V k * (‖B.Vring s Y V‖ ^ 2 / 3)) =
      B.Ubar Y k * (W Y).2.1 + B.Cs s Y * (W Y).1 k := by
  have hC := (B.Cs_pos s Y).ne'
  rw [gauss_reduce B s W Y 0 0 (B.Ubar Y k * (B.Cs s Y)⁻¹ ^ 2 / 3) 0 0 0
    (((B.Cs s Y)⁻¹ ^ 2 / 3) • EuclideanSpace.single k 1) (fun V => by
    simp [GaussAux.phiP, EuclideanSpace.inner_single_left, inner_smul_left, Background.Vring,
      norm_smul, mul_pow]
    ring)]
  simp [GaussAux.trc, Background.thetaS, inner_smul_left, inner_smul_right, kappa,
    EuclideanSpace.inner_single_right]
  field_simp
  ring

/-- `∫ V, √(B.M1 s Y V) * B.FM s W Y V * dVr B s Y V V j` equals `-(⟪gradient (B.Cs s) Y, B.Ubar
Y⟫ / B.Cs s Y * (W Y).1 j + (W Y).2.1 * gradient (B.Cs s) Y j + (B.Cs s Y)⁻¹ * ((W Y).2.1 + (W
Y).2.2) * fderiv ℝ B.Ubar Y (B.Ubar Y) j + fderiv ℝ B.Ubar Y (W Y).1 j)`. -/
theorem gauss_dvec (j : Fin 3) :
    ∫ V, √(B.M1 s Y V) * B.FM s W Y V * dVr B s Y V V j =
      -(⟪gradient (B.Cs s) Y, B.Ubar Y⟫ / B.Cs s Y * (W Y).1 j +
        (W Y).2.1 * gradient (B.Cs s) Y j +
        (B.Cs s Y)⁻¹ * ((W Y).2.1 + (W Y).2.2) * fderiv ℝ B.Ubar Y (B.Ubar Y) j +
        fderiv ℝ B.Ubar Y (W Y).1 j) := by
  have hC := (B.Cs_pos s Y).ne'
  rw [gauss_reduce B s W Y (-((B.Cs s Y)⁻¹ * fderiv ℝ B.Ubar Y (B.Ubar Y) j))
    (-(((B.Cs s Y)⁻¹ ^ 2 * ⟪gradient (B.Cs s) Y, B.Ubar Y⟫) • EuclideanSpace.single j 1) -
      (B.Cs s Y)⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ B.Ubar Y)
        (EuclideanSpace.single j 1)) 0
    (-((B.Cs s Y)⁻¹ ^ 2 • gradient (B.Cs s) Y)) (EuclideanSpace.single j 1) 0 0
    (fun V => ?_)]
  · simp only [GaussAux.trc, Background.thetaS, inner_smul_left, inner_smul_right, kappa,
      EuclideanSpace.inner_single_right, inner_sub_right, inner_neg_left, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right, RCLike.conj_to_real, map_smul,
      zero_apply, inner_zero_right]
    field_simp
    ring
  · obtain ⟨w, rfl⟩ : ∃ w, V = B.Ubar Y + w := ⟨V - B.Ubar Y, by abel⟩
    simp only [GaussAux.phiP, dVr, Background.Vring, add_sub_cancel_left, map_add,
      inner_add_right, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      inner_smul_left, inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      EuclideanSpace.inner_single_left, map_one, RCLike.conj_to_real,
      zero_apply, inner_zero_right, inner_zero_left]
    field_simp
    ring

/-- `∫ V, √(B.M1 s Y V) * B.FM s W Y V * (2 / 3 * ⟪B.Vring s Y V, dVr B s Y V V⟫)` equals `-(2 /
3) * (3 * (⟪gradient (B.Cs s) Y, B.Ubar Y⟫ / B.Cs s Y) * (W Y).2.1 + 3 * ⟪gradient (B.Cs s) Y, (W
Y).1⟫ + (B.Cs s Y)⁻¹ * ⟪(W Y).1, fderiv ℝ B.Ubar Y (B.Ubar Y)⟫ + (W Y).2.1 * div3 B.Ubar Y)`. -/
theorem gauss_dP :
    ∫ V, √(B.M1 s Y V) * B.FM s W Y V * (2 / 3 * ⟪B.Vring s Y V, dVr B s Y V V⟫) =
      -(2 / 3) * (3 * (⟪gradient (B.Cs s) Y, B.Ubar Y⟫ / B.Cs s Y) * (W Y).2.1 +
        3 * ⟪gradient (B.Cs s) Y, (W Y).1⟫ +
        (B.Cs s Y)⁻¹ * ⟪(W Y).1, fderiv ℝ B.Ubar Y (B.Ubar Y)⟫ +
        (W Y).2.1 * div3 B.Ubar Y) := by
  have hC := (B.Cs_pos s Y).ne'
  rw [gauss_reduce B s W Y 0 (-(2 / 3 * (B.Cs s Y)⁻¹ ^ 2) • fderiv ℝ B.Ubar Y (B.Ubar Y))
    (-(2 / 3) * (B.Cs s Y)⁻¹ ^ 3 * ⟪gradient (B.Cs s) Y, B.Ubar Y⟫) 0 0
    (-(2 / 3 * (B.Cs s Y)⁻¹ ^ 2) • fderiv ℝ B.Ubar Y)
    (-(2 / 3 * (B.Cs s Y)⁻¹ ^ 3) • gradient (B.Cs s) Y) (fun V => ?_)]
  · have hdiv : div3 B.Ubar Y = GaussAux.trc (fderiv ℝ B.Ubar Y) := by
      simp only [div3, GaussAux.trc, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp only [GaussAux.trc, Background.thetaS, inner_smul_left, inner_smul_right, kappa,
      FunLike.coe_smul, Pi.smul_apply, inner_zero_right,
      RCLike.conj_to_real] at hdiv ⊢
    rw [hdiv, ← Finset.mul_sum, real_inner_comm (W Y).1 (gradient (B.Cs s) Y)]
    field_simp
    ring
  · obtain ⟨w, rfl⟩ : ∃ w, V = B.Ubar Y + w := ⟨V - B.Ubar Y, by abel⟩
    simp only [GaussAux.phiP, dVr, Background.Vring, add_sub_cancel_left, map_add,
      inner_add_right, inner_smul_left, inner_smul_right, inner_sub_right, FunLike.coe_smul,
      Pi.smul_apply, RCLike.conj_to_real,
      inner_zero_right, real_inner_self_eq_norm_sq, real_inner_comm w]
    field_simp
    ring

end KineticTheory.Landau.Implosion.MacroId
