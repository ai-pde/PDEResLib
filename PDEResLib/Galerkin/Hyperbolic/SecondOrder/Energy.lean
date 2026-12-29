import PDEResLib.Galerkin.Hyperbolic.SecondOrder.GalerkinSystem

/-!
# Second-order hyperbolic problems: the energy estimate

`galerkin_secondOrder_energy`: the Galerkin approximations satisfy `‖uₘ(t)‖²_V + ‖ιuₘ'(t)‖²_H ≤ C`
uniformly in `m` and `t ∈ [0, T]`. Differentiate `E = ‖ιuₘ'‖² + a₀(t; uₘ, uₘ) + (γ + 1)‖ιuₘ‖²`
(symmetry of `a₀` and its Lipschitz bound in `t`), bound `E' ≤ C₁ E + ‖f‖²`, Grönwall, and the
Gårding inequality; the initial energy is controlled by `‖projV m u₀‖_V ≤ ‖u₀‖_V`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {G : GelfandTriple V H} (B : Basis G) {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ}

/-- Evaluating a bilinear form on two Galerkin sums gives the double sum of its matrix entries
against their coefficients. -/
private theorem form_approx (L : V →L[ℝ] V →L[ℝ] ℝ) {m : ℕ} (d e : Fin m → ℝ) :
    L (B.approx d) (B.approx e) = ∑ j, ∑ k, d j * e k * L (B.w j) (B.w k) := by
  simp only [Basis.approx, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A continuous linear functional evaluates a Galerkin sum by pairing the coefficients with its
values on the basis. -/
private theorem clm_approx (φ : V →L[ℝ] ℝ) {m : ℕ} (e : Fin m → ℝ) :
    φ (B.approx e) = ∑ k, e k * φ (B.w k) := by
  simp [Basis.approx, map_sum, map_smul]

/-- **Energy bound**, uniform in `m`. -/
theorem galerkin_secondOrder_energy (ha : SecondOrderForm G a₀ a₁ M K θ γ) {T : ℝ} (hT : 0 < T)
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : V) (u₁ : H) :
    ∃ C : ℝ, ∀ (m : ℕ) (y z : ℝ → Fin m → ℝ), Continuous y → Continuous z →
      y 0 = B.coeffV m u₀ → z 0 = B.coeffH m u₁ →
      (∀ k, AbsolutelyContinuousOnInterval (fun t ↦ y t k) 0 T) →
      (∀ k, AbsolutelyContinuousOnInterval (fun t ↦ z t k) 0 T) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k, HasDerivAt (fun s ↦ y s k) (z t k) t) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s ↦ z s k)
          (⟪f t, G.ι (B.w k)⟫ - (a₀ t (B.approx (y t)) (B.w k) + a₁ t (B.approx (y t)) (B.w k)))
          t) →
      ∀ t ∈ Icc 0 T, ‖B.approx (y t)‖ ^ 2 + ‖G.ι (B.approx (z t))‖ ^ 2 ≤ C := by
  have hθ := ha.θ_pos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = |γ| + 1 + |M| + 1 + (|M| + |K|) / θ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖u₁‖ ^ 2 + (|M| + (|γ| + 1) * ‖G.ι‖ ^ 2) * ‖u₀‖ ^ 2 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨(1 + 1 / θ) * (Real.exp (C₁ * T) * (δ + ∫ s in (0:ℝ)..T, ‖f s‖ ^ 2)), ?_⟩
  intro m y z hyc hzc hy0 hz0 hyac hzac hyd hzd t ht
  have hlip : ∀ s r (u v : V), |a₀ r u v - a₀ s u v| ≤ |K| * ‖u‖ * ‖v‖ * |r - s| := fun s r u v ↦
    (ha.lipschitz₀ s r u v).trans (by
      calc _ ≤ |K| * |r - s| * ‖u‖ * ‖v‖ := by gcongr; exact le_abs_self K
        _ = _ := by ring)
  have ha_ac : ∀ j k : Fin m, AbsolutelyContinuousOnInterval (fun s ↦ a₀ s (B.w j) (B.w k)) 0 T :=
    fun j k ↦ (LipschitzWith.of_dist_le_mul (f := fun s ↦ a₀ s (B.w j) (B.w k))
      (K := Real.toNNReal (|K| * ‖B.w j‖ * ‖B.w k‖)) fun s r ↦ by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact hlip r s _ _).lipschitzOnWith.absolutelyContinuousOnInterval
  -- the energy, in coordinates
  set E : ℝ → ℝ := fun s ↦ ∑ k, z s k * z s k
    + ∑ j, ∑ k, y s j * y s k * a₀ s (B.w j) (B.w k) + (|γ| + 1) * ∑ k, y s k * y s k
  have hEac : AbsolutelyContinuousOnInterval E 0 T :=
    ((AbsolutelyContinuousOnInterval.sum _ fun k _ ↦ (hzac k).fun_mul (hzac k)).fun_add
      (AbsolutelyContinuousOnInterval.sum _ fun j _ ↦ AbsolutelyContinuousOnInterval.sum _
        fun k _ ↦ ((hyac j).fun_mul (hyac k)).fun_mul (ha_ac j k))).fun_add
      ((AbsolutelyContinuousOnInterval.sum _ fun k _ ↦ (hyac k).fun_mul (hyac k)).const_mul _)
  have hE : ∀ s, E s = ‖G.ι (B.approx (z s))‖ ^ 2 + a₀ s (B.approx (y s)) (B.approx (y s))
      + (|γ| + 1) * ‖G.ι (B.approx (y s))‖ ^ 2 := fun s ↦ by
    simp only [E, ← real_inner_self_eq_norm_sq, B.inner_approx, form_approx]
  -- Gårding: `E ≥ ‖ιuₘ'‖² + θ‖uₘ‖² + ‖ιuₘ‖²`
  have hlow : ∀ s, ‖G.ι (B.approx (z s))‖ ^ 2 + θ * ‖B.approx (y s)‖ ^ 2
      + ‖G.ι (B.approx (y s))‖ ^ 2 ≤ E s := fun s ↦ by
    rw [hE]
    linarith [ha.garding s (B.approx (y s)),
      mul_le_mul_of_nonneg_right (le_abs_self γ) (sq_nonneg ‖G.ι (B.approx (y s))‖)]
  have hineq : ∀ᵐ s ∂(volume.restrict (Icc (0:ℝ) T)), deriv E s ≤ C₁ * E s + ‖f s‖ ^ 2 := by
    have ha_diff : ∀ᵐ s ∂(volume.restrict (Icc (0:ℝ) T)),
        ∀ j k : Fin m, DifferentiableAt ℝ (fun s ↦ a₀ s (B.w j) (B.w k)) s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ (ha_ac j k).ae_differentiableAt]
        with s hs hsI j k
      exact hs j k (by rwa [uIcc_of_le hT.le])
    filter_upwards [ha_diff, hyd, hzd] with s hda hy hz
    set u := B.approx (y s)
    set v := B.approx (z s)
    set Q := ∑ j, ∑ k, y s j * y s k * deriv (fun s ↦ a₀ s (B.w j) (B.w k)) s
    have hder : HasDerivAt E _ s :=
      ((HasDerivAt.fun_sum fun k _ ↦ (hz k).fun_mul (hz k)).add
        (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
          ((hy j).fun_mul (hy k)).fun_mul (hda j k).hasDerivAt)).add
        ((HasDerivAt.fun_sum fun k _ ↦ (hy k).fun_mul (hy k)).const_mul (|γ| + 1))
    have h1 := clm_approx B ((innerSL ℝ (f s)).comp G.ι - (a₀ s u + a₁ s u)) (z s)
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1
    have e1 : ∑ k : Fin m, ((⟪f s, G.ι (B.w k)⟫ - (a₀ s u (B.w k) + a₁ s u (B.w k))) * z s k
        + z s k * (⟪f s, G.ι (B.w k)⟫ - (a₀ s u (B.w k) + a₁ s u (B.w k))))
        = 2 * (⟪f s, G.ι v⟫ - (a₀ s u v + a₁ s u v)) := by
      rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have e2 : ∑ j, ∑ k, ((z s j * y s k + y s j * z s k) * a₀ s (B.w j) (B.w k)
        + y s j * y s k * deriv (fun s ↦ a₀ s (B.w j) (B.w k)) s) = a₀ s v u + a₀ s u v + Q := by
      rw [form_approx, form_approx]; simp only [add_mul, Finset.sum_add_distrib]; rfl
    have e3 : ∑ k : Fin m, (z s k * y s k + y s k * z s k) = 2 * ⟪G.ι u, G.ι v⟫ := by
      rw [B.inner_approx, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hder.deriv, e1, e2, e3, ha.symm₀ s v u]
    -- the frozen-coefficient derivative `Q` is bounded by the Lipschitz constant
    have hQ : |Q| ≤ |K| * ‖u‖ * ‖u‖ := by
      have hfr : HasDerivAt (fun r ↦ a₀ r u u) Q s := by
        simp only [u, form_approx]
        exact HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
          (hda j k).hasDerivAt.const_mul _
      simpa only [Real.norm_eq_abs] using hfr.le_of_lip' (by positivity)
        (Eventually.of_forall fun r ↦ by simpa only [Real.norm_eq_abs] using hlip s r u u)
    have hb1 := real_inner_le_norm (f s) (G.ι v)
    have hb2 := (neg_abs_le (a₁ s u v)).trans' (neg_le_neg ((ha.bound₁ s u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))
        (norm_nonneg _))))
    have hb3 := real_inner_le_norm (G.ι u) (G.ι v)
    have key : C₁ * (‖G.ι v‖ ^ 2 + θ * ‖u‖ ^ 2 + ‖G.ι u‖ ^ 2) = (|γ| + 1 + |M| + 1)
        * (‖G.ι v‖ ^ 2 + θ * ‖u‖ ^ 2 + ‖G.ι u‖ ^ 2) + (|M| + |K|) * ‖u‖ ^ 2
        + (|M| + |K|) / θ * (‖G.ι v‖ ^ 2 + ‖G.ι u‖ ^ 2) := by
      rw [hC₁]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left (hlow s) hC₁0, le_abs_self Q, abs_nonneg M,
      mul_nonneg (div_nonneg (add_nonneg (abs_nonneg M) (abs_nonneg K)) hθ.le)
        (add_nonneg (sq_nonneg ‖G.ι v‖) (sq_nonneg ‖G.ι u‖)),
      mul_nonneg (abs_nonneg γ) (sq_nonneg ‖G.ι u‖), mul_nonneg (abs_nonneg M) (sq_nonneg ‖G.ι u‖),
      mul_nonneg (add_nonneg (abs_nonneg γ) (abs_nonneg M)) (mul_nonneg hθ.le (sq_nonneg ‖u‖)),
      mul_nonneg hθ.le (sq_nonneg ‖u‖), two_mul_le_add_sq ‖f s‖ ‖G.ι v‖,
      two_mul_le_add_sq ‖G.ι u‖ ‖G.ι v‖, two_mul_le_add_sq ‖u‖ ‖G.ι v‖,
      mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖u‖ ‖G.ι v‖) (abs_nonneg M),
      mul_le_mul_of_nonneg_left hb3 (by positivity : (0:ℝ) ≤ |γ| + 1),
      mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖G.ι u‖ ‖G.ι v‖)
        (by positivity : (0:ℝ) ≤ |γ| + 1)]
  -- the initial energy
  have hE0 : E 0 ≤ δ := by
    have hu0 : ‖B.approx (y 0)‖ ≤ ‖u₀‖ := by rw [hy0, B.approx_coeffV]; exact B.norm_projV_le m u₀
    have hv0 : ‖G.ι (B.approx (z 0))‖ ≤ ‖u₁‖ := by rw [hz0]; exact B.norm_projH_le m u₁
    have hι0 : ‖G.ι (B.approx (y 0))‖ ≤ ‖G.ι‖ * ‖u₀‖ := (G.ι.le_opNorm _).trans (by gcongr)
    have hA0 := (le_abs_self _).trans (ha.bound₀ 0 (B.approx (y 0)) (B.approx (y 0)))
    rw [hE 0, hδ]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu0 2, pow_le_pow_left₀ (norm_nonneg _) hv0 2,
      pow_le_pow_left₀ (norm_nonneg _) hι0 2, abs_nonneg M, abs_nonneg γ,
      mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg ‖B.approx (y 0)‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu0 2) (abs_nonneg M),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hι0 2)
        (by positivity : (0:ℝ) ≤ |γ| + 1)]
  have hδ0 : 0 ≤ δ := by
    linarith [hlow 0, mul_nonneg hθ.le (sq_nonneg ‖B.approx (y 0)‖),
      sq_nonneg ‖G.ι (B.approx (z 0))‖, sq_nonneg ‖G.ι (B.approx (y 0))‖]
  have hgr := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral hT.le hC₁0 hEac
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf.norm.integrable_sq) hineq
    (fun _ _ ↦ sq_nonneg _) hE0 hδ0 t ht
  have hl := hlow t
  have hu : ‖B.approx (y t)‖ ^ 2 ≤ E t / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith [sq_nonneg ‖G.ι (B.approx (z t))‖, sq_nonneg ‖G.ι (B.approx (y t))‖]
  calc _ ≤ E t + E t / θ := by
        linarith [mul_nonneg hθ.le (sq_nonneg ‖B.approx (y t)‖), sq_nonneg ‖G.ι (B.approx (y t))‖]
    _ = (1 + 1 / θ) * E t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgr (by positivity)

end AbstractGalerkin
