import PDEResearchLib.KineticTheory.Implosion.Decomposition

/-!
# The linearized collision operator vanishes on the macroscopic subspace

BCGJVY (arXiv 2602.05981), proof of Lemma 6.2: `L_M Φᵢ = 0`.

* `CollisionOperator.refLin_refBasis_lb`: `L_µ(pᵢ µ^{1/2}) = 0` at the reference Gaussian, from
  the interface alone: with `q = Q(µ, pᵢµ) + Q(pᵢµ, µ)` and `f = µ^{1/2} q`, coercivity
  (`⟨L_µ g, g⟩ ≤ 0`) along `g = pᵢµ^{1/2} + t f` and conservation (`pᵢ` is a collision invariant)
  give `t ∫ q² + t² K ≤ 0` for all `t`, hence `q = 0`;
* `Background.linColl_basis_lb`: `L_M Φᵢ = 0`, by the scaling `scaledLin_eq`;
* `Background.linColl_sub_macro_lb`: `L_M` ignores macroscopic parts of a slice.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Implosion

/-! ### Schwartz helpers -/

/-- Schwartz functions are closed under addition. -/
theorem IsSchwartzFn.add_lb {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) :
    IsSchwartzFn (f + g) := by
  obtain ⟨φ, rfl⟩ := hf; obtain ⟨ψ, rfl⟩ := hg
  exact ⟨φ + ψ, rfl⟩

/-- Schwartz functions are closed under scalar multiplication. -/
theorem IsSchwartzFn.smul_lb {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (c : ℝ) :
    IsSchwartzFn (c • f) := by
  obtain ⟨φ, rfl⟩ := hf
  exact ⟨c • φ, rfl⟩

/-- Schwartz functions are continuous. -/
theorem IsSchwartzFn.continuous_lb {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) : Continuous f := by
  obtain ⟨φ, rfl⟩ := hf
  exact φ.continuous

/-- Schwartz functions are integrable. -/
theorem IsSchwartzFn.integrable_lb {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) : Integrable f := by
  obtain ⟨φ, rfl⟩ := hf
  exact φ.integrable

/-- Schwartz functions are bounded. -/
theorem IsSchwartzFn.bounded_lb {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨C, hC⟩ := φ.decay 0 0
  exact ⟨C, fun v => by simpa using hC.2 v⟩

/-- Products of Schwartz functions are integrable. -/
theorem IsSchwartzFn.integrable_mul_lb {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) : Integrable (fun v => f v * g v) := by
  obtain ⟨C, hC⟩ := hf.bounded_lb
  exact hg.integrable_lb.bdd_mul hf.continuous_lb.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

/-- The polynomials `pᵢ` are collision invariants. -/
theorem isCollisionInvariant_refPoly_lb (i : Fin 5) : IsCollisionInvariant (refPoly i) := by
  fin_cases i
  · exact ⟨1, 0, 0, fun v => by simp [refPoly]⟩
  · exact ⟨0, √kappa • EuclideanSpace.single 0 (1 : ℝ), 0, fun v => by
      simp [refPoly, inner_smul_left, EuclideanSpace.inner_single_left]⟩
  · exact ⟨0, √kappa • EuclideanSpace.single 1 (1 : ℝ), 0, fun v => by
      simp [refPoly, inner_smul_left, EuclideanSpace.inner_single_left]⟩
  · exact ⟨0, √kappa • EuclideanSpace.single 2 (1 : ℝ), 0, fun v => by
      simp [refPoly, inner_smul_left, EuclideanSpace.inner_single_left]⟩
  · exact ⟨-3 / √6, 0, kappa / √6, fun v => by simp [refPoly]; ring⟩

/-- A Schwartz function times a collision invariant is integrable. -/
theorem integrable_schwartz_mul_inv_lb {q ψ : Vel 3 → ℝ} (hq : IsSchwartzFn q)
    (hψ : IsCollisionInvariant ψ) : Integrable (fun V => q V * ψ V) := by
  obtain ⟨φ, rfl⟩ := hq
  obtain ⟨a, b, c, hψ⟩ := hψ
  simp_rw [hψ, mul_add]
  have i0 : Integrable (fun V => φ V) := φ.integrable
  have i1 := SchwartzMap.integrable_pow_mul (volume : Measure (Vel 3)) φ 1
  have i2 := SchwartzMap.integrable_pow_mul (volume : Measure (Vel 3)) φ 2
  refine ((i0.mul_const a).add ?_).add ?_
  · refine (i1.const_mul ‖b‖).mono' (φ.continuous.mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => ?_)
    rw [norm_mul, pow_one]
    calc ‖φ V‖ * ‖⟪b, V⟫‖ ≤ ‖φ V‖ * (‖b‖ * ‖V‖) :=
          mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
            (norm_nonneg _)
      _ = ‖b‖ * (‖V‖ * ‖φ V‖) := by ring
  · refine (i2.const_mul |c|).mono' (φ.continuous.mul
      (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs c, norm_pow, norm_norm]
    exact le_of_eq (by ring)

/-- The polynomials `pᵢ` have temperate growth. -/
theorem hasTemperateGrowth_refPoly_lb (i : Fin 5) : (refPoly i).HasTemperateGrowth := by
  have hc : ∀ j : Fin 3, (fun v : Vel 3 => v j).HasTemperateGrowth := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth
  fin_cases i
  · exact Function.HasTemperateGrowth.const 1
  · exact (Function.HasTemperateGrowth.const _).mul (hc 0)
  · exact (Function.HasTemperateGrowth.const _).mul (hc 1)
  · exact (Function.HasTemperateGrowth.const _).mul (hc 2)
  · show (fun v : Vel 3 => (kappa * ‖v‖ ^ 2 - 3) / √6).HasTemperateGrowth
    simp_rw [div_eq_mul_inv]
    exact (((Function.HasTemperateGrowth.const kappa).mul
      (Function.hasTemperateGrowth_norm_sq (Vel 3))).sub
      (Function.HasTemperateGrowth.const 3)).mul (Function.HasTemperateGrowth.const _)

/-- `Φᵢ^µ = pᵢ µ^{1/2}` is a Schwartz function. -/
theorem isSchwartzFn_refBasis_lb (i : Fin 5) : IsSchwartzFn (refBasis i) := by
  obtain ⟨φ, hφ⟩ := isSchwartzFn_const_mul (isSchwartzFn_gauss (c := 5 / 12) (by norm_num))
    (√((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)))
  refine ⟨SchwartzMap.smulLeftCLM ℝ (refPoly i) φ, ?_⟩
  funext w
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_refPoly_lb i), hφ, smul_eq_mul,
    refBasis, show √(mu w) = (fun w => √(mu w)) w from rfl, sqrt_mu_eq_gauss]

/-- `mu v` is positive. -/
theorem mu_pos_lb (v : Vel 3) : 0 < mu v := maxwellian_pos one_pos (by norm_num) v

/-! ### `L_µ Φᵢ = 0` -/

namespace CollisionOperator

variable (Q : CollisionOperator)

/-- `⟨L_µ g, g⟩ ≤ 0` for Schwartz `g` (coercivity). -/
theorem refLin_pair_nonpos_lb {g : Vel 3 → ℝ} (hg : IsSchwartzFn g) :
    ∫ v, Q.refLin g v * g v ≤ 0 := by
  obtain ⟨C, hC, h⟩ := Q.refLin_coercive
  exact (h g hg).trans (by nlinarith [ENNReal.toReal_nonneg (a := Q.dissNormSq (refProjMicro g))])

/-- **`L_µ(pᵢ µ^{1/2}) = 0`.** -/
theorem refLin_refBasis_lb (i : Fin 5) (v : Vel 3) : Q.refLin (refBasis i) v = 0 := by
  set φ := refBasis i with hφdef
  have hφ : IsSchwartzFn φ := isSchwartzFn_refBasis_lb i
  have hμ : IsSchwartzFn mu := isSchwartzFn_mu
  set u₀ : Vel 3 → ℝ := fun w => √(mu w) * φ w with hu₀
  have hu₀S : IsSchwartzFn u₀ := isSchwartzFn_sqrt_mu_mul hφ
  set q : Vel 3 → ℝ := fun w => Q.Q mu u₀ w + Q.Q u₀ mu w with hqdef
  have hqS : IsSchwartzFn q := (Q.schwartz hμ hu₀S).add_lb (Q.schwartz hu₀S hμ)
  set f : Vel 3 → ℝ := fun w => √(mu w) * q w with hfdef
  have hfS : IsSchwartzFn f := isSchwartzFn_sqrt_mu_mul hqS
  set u₁ : Vel 3 → ℝ := fun w => √(mu w) * f w with hu₁
  have hu₁S : IsSchwartzFn u₁ := isSchwartzFn_sqrt_mu_mul hfS
  set r : Vel 3 → ℝ := fun w => Q.Q mu u₁ w + Q.Q u₁ mu w with hrdef
  have hrS : IsSchwartzFn r := (Q.schwartz hμ hu₁S).add_lb (Q.schwartz hu₁S hμ)
  have hp := isCollisionInvariant_refPoly_lb i
  have hsq : ∀ w, √(mu w) ≠ 0 := fun w => (Real.sqrt_pos.2 (mu_pos_lb w)).ne'
  -- the quadratic form along `φ + t f`
  have hquad : ∀ t : ℝ, t * (∫ w, q w * q w) + t ^ 2 * ∫ w, r w * q w ≤ 0 := by
    intro t
    set g : Vel 3 → ℝ := fun w => φ w + t * f w with hgdef
    have hgS : IsSchwartzFn g := hφ.add_lb (hfS.smul_lb t)
    have hug : (fun w => √(mu w) * g w) = u₀ + t • u₁ := by
      funext w; simp only [hgdef, hu₀, hu₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htu : IsSchwartzFn (t • u₁) := hu₁S.smul_lb t
    have hL : ∀ w, Q.refLin g w * g w =
        q w * refPoly i w + t * (r w * refPoly i w) + t * (q w * q w) + t ^ 2 * (r w * q w) := by
      intro w
      simp only [refLin]
      rw [hug, Q.add_right hμ hu₀S htu, Q.add_left hu₀S htu hμ, Q.smul_right t hμ hu₁S,
        Q.smul_left t hu₁S hμ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgdef, hφdef, refBasis, hfdef,
        hqdef, hrdef]
      field_simp [hsq w]
      ring
    have i1 := integrable_schwartz_mul_inv_lb hqS hp
    have i2 := integrable_schwartz_mul_inv_lb hrS hp
    have i3 := hqS.integrable_mul_lb hqS
    have i4 := hrS.integrable_mul_lb hqS
    have h0 := Q.refLin_pair_nonpos_lb hgS
    simp_rw [hL] at h0
    rw [integral_add ?_ (i4.const_mul _), integral_add ?_ (i3.const_mul t),
      integral_add i1 (i2.const_mul t), integral_const_mul, integral_const_mul,
      integral_const_mul] at h0
    rotate_left
    · exact i1.add (i2.const_mul t)
    · exact (i1.add (i2.const_mul t)).add (i3.const_mul t)
    have c1 : ∫ w, q w * refPoly i w = 0 := Q.conservation hμ hu₀S _ hp
    have c2 : ∫ w, r w * refPoly i w = 0 := Q.conservation hμ hu₁S _ hp
    rw [c1, c2] at h0
    linarith
  -- hence `∫ q² = 0`
  set A := ∫ w, q w * q w with hA
  set K := ∫ w, r w * q w
  have hA0 : 0 ≤ A := integral_nonneg fun w => mul_self_nonneg _
  have hAle : A ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have ht : 0 < A / (|K| + 1) := by positivity
    have h := hquad (A / (|K| + 1))
    have hK : -|K| ≤ K := neg_abs_le K
    have e : A / (|K| + 1) * A + (A / (|K| + 1)) ^ 2 * K ≥
        A / (|K| + 1) * A - (A / (|K| + 1)) ^ 2 * |K| := by nlinarith [sq_nonneg (A / (|K| + 1))]
    have e2 : A / (|K| + 1) * A - (A / (|K| + 1)) ^ 2 * |K| = A / (|K| + 1) * (A / (|K| + 1)) := by
      field_simp; ring
    linarith [mul_pos ht ht]
  have hA00 : A = 0 := le_antisymm hAle hA0
  have hcq : Continuous q := hqS.continuous_lb
  have hae := (integral_eq_zero_iff_of_nonneg (fun w => mul_self_nonneg (q w))
    (hqS.integrable_mul_lb hqS)).1 hA00
  have hzero : (fun w => q w * q w) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume (hcq.mul hcq) continuous_const).1 hae
  have hqv : q v = 0 := mul_self_eq_zero.1 (congrFun hzero v)
  simp only [refLin]
  rw [show Q.Q mu (fun w => √(mu w) * φ w) v + Q.Q (fun w => √(mu w) * φ w) mu v = q v from rfl,
    hqv, mul_zero]

end CollisionOperator

/-! ### `L_M Φᵢ = 0` -/

namespace Background

variable (B : Background)

/-- `Φᵢ(s, X, ·)` is a Schwartz function. -/
theorem isSchwartzFn_basis_lb (i : Fin 5) (s : ℝ) (X : Vel 3) :
    IsSchwartzFn (B.basis i s X) := by
  have hC := B.Cs_pos s X
  have h1 := isSchwartzFn_comp_add (isSchwartzFn_refBasis_lb i) (-((B.Cs s X)⁻¹ • B.Ubar X))
  have h2 := isSchwartzFn_const_mul (isSchwartzFn_comp_smul h1 (inv_ne_zero hC.ne'))
    (√((B.Cs s X)⁻¹ ^ 3))
  convert h2 using 1
  funext V
  have hV : (B.Cs s X)⁻¹ • V + -((B.Cs s X)⁻¹ • B.Ubar X) = B.Vring s X V := by
    rw [Vring, smul_sub, sub_eq_add_neg]
  simp only [hV, basis, refBasis, M1_eq_mu, Real.sqrt_mul (pow_nonneg (inv_pos.2 hC).le 3)]
  ring

/-- The rescaled slice of `Φᵢ` is a multiple of the reference basis function. -/
theorem basis_resc_lb (i : Fin 5) (s : ℝ) (X W : Vel 3) :
    B.basis i s X (B.Ubar X + B.Cs s X • W) = √((B.Cs s X)⁻¹ ^ 3) * refBasis i W := by
  have hC := B.Cs_pos s X
  have hV : B.Vring s X (B.Ubar X + B.Cs s X • W) = W := by
    rw [Vring, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  rw [basis, M1_eq_mu, hV, Real.sqrt_mul (pow_nonneg (inv_pos.2 hC).le 3), refBasis]
  ring

/-- **`L_M Φᵢ = 0`.** -/
theorem linColl_basis_lb (Q : CollisionOperator) (i : Fin 5) (s : ℝ) (X V : Vel 3) :
    B.linColl Q s (B.basis i s) X V = 0 := by
  rw [B.scaledLin_eq Q s (fun Y => B.isSchwartzFn_basis_lb i s Y) X V]
  simp_rw [B.basis_resc_lb i s X]
  set c := √((B.Cs s X)⁻¹ ^ 3)
  have hφ := isSchwartzFn_refBasis_lb i
  have hu : IsSchwartzFn (fun w => √(mu w) * refBasis i w) := isSchwartzFn_sqrt_mu_mul hφ
  have e : (fun w => √(mu w) * (c * refBasis i w)) = c • fun w => √(mu w) * refBasis i w := by
    funext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h0 := Q.refLin_refBasis_lb i (B.Vring s X V)
  simp only [CollisionOperator.refLin] at h0 ⊢
  have hq : (√(mu (B.Vring s X V)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (mu_pos_lb _)).ne'
  have hS := (mul_eq_zero.1 h0).resolve_left hq
  rw [e, Q.smul_right c isSchwartzFn_mu hu, Q.smul_left c hu isSchwartzFn_mu]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_add, hS]
  simp

/-- Symmetrized `Q(M, ·) + Q(·, M)` ignores finite combinations of its kernel elements. -/
theorem symQ_add_sum_lb (Q : CollisionOperator) {M u : Vel 3 → ℝ} (hM : IsSchwartzFn M)
    (hu : IsSchwartzFn u) {v : Fin 5 → Vel 3 → ℝ} (hv : ∀ i, IsSchwartzFn (v i))
    (hker : ∀ i, Q.Q M (v i) + Q.Q (v i) M = 0) (a : Fin 5 → ℝ) (S : Finset (Fin 5)) :
    Q.Q M (u + ∑ i ∈ S, a i • v i) + Q.Q (u + ∑ i ∈ S, a i • v i) M = Q.Q M u + Q.Q u M := by
  classical
  have hS : ∀ S : Finset (Fin 5), IsSchwartzFn (u + ∑ i ∈ S, a i • v i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hu
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, show u + (a j • v j + ∑ i ∈ S, a i • v i) =
        (u + ∑ i ∈ S, a i • v i) + a j • v j by abel]
      exact ih.add_lb ((hv j).smul_lb _)
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, show u + (a j • v j + ∑ i ∈ S, a i • v i) =
      (u + ∑ i ∈ S, a i • v i) + a j • v j by abel]
    have hj' := (hv j).smul_lb (a j)
    rw [Q.add_right hM (hS S) hj', Q.add_left (hS S) hj' hM, Q.smul_right _ hM (hv j),
      Q.smul_left _ (hv j) hM, ← ih]
    have hk := hker j
    calc Q.Q M (u + ∑ i ∈ S, a i • v i) + a j • Q.Q M (v j) +
          (Q.Q (u + ∑ i ∈ S, a i • v i) M + a j • Q.Q (v j) M)
        = Q.Q M (u + ∑ i ∈ S, a i • v i) + Q.Q (u + ∑ i ∈ S, a i • v i) M +
          a j • (Q.Q M (v j) + Q.Q (v j) M) := by rw [smul_add]; abel
      _ = _ := by rw [hk, smul_zero, add_zero]

/-- **`L_M` ignores macroscopic parts of the slice.** -/
theorem linColl_sub_macro_lb (Q : CollisionOperator) (s : ℝ) {f g : PhaseFn} {X : Vel 3}
    (hf : IsSchwartzFn (f X)) (a : Fin 5 → ℝ)
    (hg : ∀ W, g X W = f X W - ∑ i, a i * B.basis i s X W) (V : Vel 3) :
    B.linColl Q s g X V = B.linColl Q s f X V := by
  set v : Fin 5 → Vel 3 → ℝ := fun i W => √(B.M1 s X W) * B.basis i s X W with hvdef
  have hv : ∀ i, IsSchwartzFn (v i) := fun i =>
    B.isSchwartzFn_sqrtM1_mul s X (B.isSchwartzFn_basis_lb i s X)
  have hu := B.isSchwartzFn_sqrtM1_mul s X hf
  have hM := B.isSchwartzFn_M s X
  have hker : ∀ i, Q.Q (B.M s X) (v i) + Q.Q (v i) (B.M s X) = 0 := by
    intro i; funext W
    have h := B.linColl_basis_lb Q i s X W
    have hq : (√(B.M1 s X W))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (B.M1_pos s X W)).ne'
    simp only [linColl] at h
    simpa using (mul_eq_zero.1 h).resolve_left hq
  have e : (fun W => √(B.M1 s X W) * g X W) =
      (fun W => √(B.M1 s X W) * f X W) + ∑ i, (-a i) • v i := by
    funext W
    simp only [hg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvdef, mul_sub,
      Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    congr 1; congr 1; funext i; ring
  have h := congrFun (symQ_add_sum_lb Q hM hu hv hker (fun i => -a i) Finset.univ) V
  simp only [linColl]
  rw [e]
  simp only [Pi.add_apply] at h ⊢
  rw [h]

end Background

end KineticTheory.Implosion
