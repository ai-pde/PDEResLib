import PDEResLib.Galerkin.Hyperbolic.SecondOrder.Existence

/-!
# Second-order hyperbolic problems: existence with an energy bound on subintervals

`exists_weakSolution_secondOrder_bound`: the Galerkin limit satisfies, for every `τ ∈ [0, T]`,
`∫₀^τ ‖u‖²_V ≤ C₀ ∫₀^τ (‖u₀‖²_V + ‖u₁‖²_H + ∫₀ᵗ ‖f‖²_H) dt`, with `C₀` depending only on the form
and `T` (not on the data). This is the a-priori estimate used in the uniqueness proof, where the
lower-order part of the operator is treated as a forcing term.

Proof: the Galerkin energy bound `‖uₘ(t)‖²_V ≤ C₀ (‖u₀‖² + ‖u₁‖² + ∫₀ᵗ ‖f‖²)` (Grönwall on `[0, t]`,
as in `galerkin_secondOrder_energy`), integrated over `[0, τ]`, passes to the weak limit by weak
lower semicontinuity of the norm of `L²(0,τ; V)`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Evaluating the form on two Galerkin sums expands both arguments in the Galerkin basis. -/
private theorem form_approx' {G : GelfandTriple V H} (B : Basis G) (L : V →L[ℝ] V →L[ℝ] ℝ) {m : ℕ}
    (d e : Fin m → ℝ) :
    L (B.approx d) (B.approx e) = ∑ j, ∑ k, d j * e k * L (B.w j) (B.w k) := by
  simp only [Basis.approx, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The energy bound of `galerkin_secondOrder_energy` with an explicit dependence on the data,
on every `[0, t]` (Grönwall with horizon `t`). -/
private theorem energy_explicit {G : GelfandTriple V H} (B : Basis G)
    {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} (ha : SecondOrderForm G a₀ a₁ M K θ γ)
    {T : ℝ} (hT : 0 < T) :
    ∃ C₀ : ℝ, ∀ f : ℝ → H, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T)) → ∀ (u₀ : V) (u₁ : H)
      (m : ℕ) (y z : ℝ → Fin m → ℝ), y 0 = B.coeffV m u₀ → z 0 = B.coeffH m u₁ →
      (∀ k, AbsolutelyContinuousOnInterval (fun t ↦ y t k) 0 T) →
      (∀ k, AbsolutelyContinuousOnInterval (fun t ↦ z t k) 0 T) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k, HasDerivAt (fun s ↦ y s k) (z t k) t) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s ↦ z s k)
          (⟪f t, G.ι (B.w k)⟫ - (a₀ t (B.approx (y t)) (B.w k) + a₁ t (B.approx (y t)) (B.w k)))
          t) →
      ∀ t ∈ Icc 0 T, ‖B.approx (y t)‖ ^ 2 + ‖G.ι (B.approx (z t))‖ ^ 2
        ≤ C₀ * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2) := by
  have hθ := ha.θ_pos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = |γ| + 1 + |M| + 1 + (|M| + |K|) / θ := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set D := 1 + |M| + (|γ| + 1) * ‖G.ι‖ ^ 2
  refine ⟨(1 + 1 / θ) * Real.exp (C₁ * T) * D,
    fun f hf u₀ u₁ m y z hy0 hz0 hyac hzac hyd hzd t ht ↦ ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖u₁‖ ^ 2 + (|M| + (|γ| + 1) * ‖G.ι‖ ^ 2) * ‖u₀‖ ^ 2 := ⟨_, rfl⟩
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
    simp only [E, ← real_inner_self_eq_norm_sq, B.inner_approx, form_approx' B]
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
    have h1 := B.clm_approx ((innerSL ℝ (f s)).comp G.ι - (a₀ s u + a₁ s u)) (z s)
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1
    have e1 : ∑ k : Fin m, ((⟪f s, G.ι (B.w k)⟫ - (a₀ s u (B.w k) + a₁ s u (B.w k))) * z s k
        + z s k * (⟪f s, G.ι (B.w k)⟫ - (a₀ s u (B.w k) + a₁ s u (B.w k))))
        = 2 * (⟪f s, G.ι v⟫ - (a₀ s u v + a₁ s u v)) := by
      rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have e2 : ∑ j, ∑ k, ((z s j * y s k + y s j * z s k) * a₀ s (B.w j) (B.w k)
        + y s j * y s k * deriv (fun s ↦ a₀ s (B.w j) (B.w k)) s) = a₀ s v u + a₀ s u v + Q := by
      rw [form_approx' B, form_approx' B]; simp only [add_mul, Finset.sum_add_distrib]; rfl
    have e3 : ∑ k : Fin m, (z s k * y s k + y s k * z s k) = 2 * ⟪G.ι u, G.ι v⟫ := by
      rw [B.inner_approx, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hder.deriv, e1, e2, e3, ha.symm₀ s v u]
    -- the frozen-coefficient derivative `Q` is bounded by the Lipschitz constant
    have hQ : |Q| ≤ |K| * ‖u‖ * ‖u‖ := by
      have hfr : HasDerivAt (fun r ↦ a₀ r u u) Q s := by
        simp only [u, form_approx' B]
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
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
  have hgr := AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral ht.1 hC₁0 (hEac.mono hsub)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf.norm.integrable_sq).mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hineq)
    (fun _ _ ↦ sq_nonneg _) hE0 hδ0 t ⟨ht.1, le_rfl⟩
  have hI : 0 ≤ ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hexp : Real.exp (C₁ * t) ≤ Real.exp (C₁ * T) := Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hδD : δ + ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2
      ≤ D * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2) := by
    have hD : 0 ≤ |M| + (|γ| + 1) * ‖G.ι‖ ^ 2 := by positivity
    rw [hδ]; nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]
  have hl := hlow t
  have hu : ‖B.approx (y t)‖ ^ 2 ≤ E t / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith [sq_nonneg ‖G.ι (B.approx (z t))‖, sq_nonneg ‖G.ι (B.approx (y t))‖]
  calc _ ≤ E t + E t / θ := by
        linarith [mul_nonneg hθ.le (sq_nonneg ‖B.approx (y t)‖), sq_nonneg ‖G.ι (B.approx (y t))‖]
    _ = (1 + 1 / θ) * E t := by ring
    _ ≤ (1 + 1 / θ) *
        (Real.exp (C₁ * T) * (D * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2))) := by
        gcongr
        exact hgr.trans (mul_le_mul hexp hδD (by linarith) (Real.exp_pos _).le)
    _ = _ := by ring

/-- A uniform norm bound on the closed time interval gives an `L²` bound with the square root of
the measure of the interval. -/
private lemma norm_toLp_le {E : Type*} [NormedAddCommGroup E] {z : ℝ → E} (hz : Continuous z)
    {T R : ℝ} (hR : 0 ≤ R) (h : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ R) :
    ‖(memLp_of_continuous_Ioc hz T).toLp z‖ ≤
      measureUnivNNReal (volume.restrict (Ioc (0:ℝ) T)) ^ (2 : ENNReal).toReal⁻¹ * R :=
  Lp.norm_le_of_ae_bound hR (by
    filter_upwards [(memLp_of_continuous_Ioc hz T).coeFn_toLp, ae_restrict_mem measurableSet_Ioc]
      with t h1 h2
    rw [h1]; exact h t (Ioc_subset_Icc_self h2))

/-- The weak limit `b` is the weak time derivative of the weak limit `a` (step in the proof of
`exists_weakSolution_secondOrder_bound`). -/
private theorem exists_weakSolution_secondOrder_bound_step (V : Type u_1) (H : Type u_2)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : GelfandTriple V H) (B : Basis G) (T : ℝ)
    (hT : 0 < T)
    :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T);
    ∀ y : (m : ℕ) → ℝ → Fin m → ℝ, ∀ z : (m : ℕ) → ℝ → Fin m → ℝ,
    (∀ (m : ℕ) (k : Fin m), AbsolutelyContinuousOnInterval (fun t ↦ y m t k) 0 T) →
    (∀ (m : ℕ), ∀ᵐ (t : ℝ) ∂volume.restrict (Icc 0 T), ∀ (k : Fin m), HasDerivAt (fun s ↦ y m
    s k) (z m t k) t) → ∀ huc : ∀ m, Continuous fun t ↦ B.approx (y m t),
    ∀ hwc : ∀ m, Continuous fun t ↦ G.ι (B.approx (z m t)),
    let U : ℕ → Lp V 2 μ := fun m ↦ (memLp_of_continuous_Ioc (huc m) T).toLp _;
    let W : ℕ → Lp H 2 μ := fun m ↦ (memLp_of_continuous_Ioc (hwc m) T).toLp _;
    (∀ m, (U m : ℝ → V) =ᵐ[μ] fun t ↦ B.approx (y m t)) →
    (∀ m, (W m : ℝ → H) =ᵐ[μ] fun t ↦ G.ι (B.approx (z m t))) → ∀ s₁ : ℕ → ℕ,
    ∀ a : ↥(Lp V 2 (volume.restrict (Ioc 0 T))), ∀ s₂ : ℕ → ℕ,
    ∀ b : ↥(Lp H 2 (volume.restrict (Ioc 0 T))),
    (∀ (y : ↥(Lp H 2 (volume.restrict (Ioc 0 T)))), Tendsto (fun k ↦ ⟪MemLp.toLp (fun t ↦
    (G.ι : V → H) (B.approx (z (s₁ (s₂ k)) t))) (memLp_of_continuous_Ioc (hwc (s₁ (s₂ k))) T), y⟫)
    atTop (𝓝 ⟪b, y⟫)) →
    (∀ ℓ : Lp V 2 μ →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (U (s₁ (s₂ j)))) atTop (𝓝 (ℓ a))) →
    PDEResLib.HasWeakLineDeriv volume { carrier := Ioo 0 T, is_open' := isOpen_Ioo } (fun t ↦ (G.ι :
    V → H) ((↑(↑a : ℝ →ₘ[volume.restrict (Ioc 0 T)] V) : ℝ → V) t)) 1 (↑(↑b : ℝ →ₘ[volume.restrict
    (Ioc 0 T)] H) : ℝ → H) := by
  intro μ y z hyac hyd huc hwc U W hU hW s₁ a s₂ b hconv₂ hconvU
  refine (PDEResLib.hasWeakLineDeriv_ι_iff_C1 G ((Lp.memLp a).integrable one_le_two)
    ((Lp.memLp b).integrable one_le_two)).2 fun v φ hφ hφc hφs ↦ ?_
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_clm_integral (X := V) _ (memLp_cont_smul (E := StrongDual ℝ V)
    (hφ.continuous_deriv le_rfl) aestronglyMeasurable_const
    (c := ‖(innerSL ℝ (G.ι v)).comp G.ι‖) fun _ ↦ le_rfl)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_clm_integral (X := H) _ (memLp_cont_smul (E := StrongDual ℝ H)
    hφ.continuous aestronglyMeasurable_const
    (c := ‖InnerProductSpace.toDual ℝ H (G.ι v)‖) fun _ ↦ le_rfl)
  have e₁ : ∀ (g : Lp V 2 μ) (u : ℝ → V), (g : ℝ → V) =ᵐ[μ] u →
      ℓ₁ g = ∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (u t), G.ι v⟫ := fun g u hg ↦ by
    rw [hℓ₁, intervalIntegral.integral_of_le hT.le]
    refine integral_congr_ae ?_
    filter_upwards [hg] with t ht
    simp [ht, real_inner_comm]
  have e₂ : ∀ (g : Lp H 2 μ) (w : ℝ → H), (g : ℝ → H) =ᵐ[μ] w →
      ℓ₂ g = ∫ t in (0:ℝ)..T, φ t * ⟪w t, G.ι v⟫ := fun g w hg ↦ by
    rw [hℓ₂, intervalIntegral.integral_of_le hT.le]
    refine integral_congr_ae ?_
    filter_upwards [hg] with t ht
    simp [ht, real_inner_comm]
  rw [← e₁ a a EventuallyEq.rfl, ← e₂ b b EventuallyEq.rfl]
  refine tendsto_nhds_unique (hconvU ℓ₁) (((tendsto_clm_of_weak hconv₂ ℓ₂).neg).congr fun j ↦ ?_)
  rw [e₁ _ _ (hU _), e₂ _ _ (hW _)]
  exact (galerkin_secondOrder_velocity B hT.le (hyac _) (hyd _) v φ hφ hφs).symm

/-- The weak limit satisfies the weak equation tested against each basis vector `B.w k` (step in the
proof of `exists_weakSolution_secondOrder_bound`). -/
private theorem exists_weakSolution_secondOrder_bound_hbasis (V : Type u_1) (H : Type u_2)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : GelfandTriple V H) (B : Basis G)
    (a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (T : ℝ) (hT : 0 < T) (f : ℝ → H) (u₀ : V) (u₁ : H)
    :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T);
    (MemLp f 2 μ) → ∀ Mc : ℝ, (∀ t v, ‖(a₀ t + a₁ t).flip v‖ ≤ Mc * ‖v‖) →
    (∀ v, StronglyMeasurable fun t ↦ (a₀ t + a₁ t).flip v) → ∀ y : (m : ℕ) → ℝ → Fin m → ℝ,
    ∀ z : (m : ℕ) → ℝ → Fin m → ℝ, (∀ (m : ℕ), y m 0 = B.coeffV m u₀) →
    (∀ (m : ℕ), z m 0 = B.coeffH m u₁) →
    (∀ (m : ℕ) (k : Fin m), AbsolutelyContinuousOnInterval (fun t ↦ y m t k) 0 T) →
    (∀ (m : ℕ) (k : Fin m), AbsolutelyContinuousOnInterval (fun t ↦ z m t k) 0 T) →
    (∀ (m : ℕ), ∀ᵐ (t : ℝ) ∂volume.restrict (Icc 0 T), ∀ (k : Fin m), HasDerivAt (fun s ↦ y m
    s k) (z m t k) t) →
    (∀ (m : ℕ), ∀ᵐ (t : ℝ) ∂volume.restrict (Icc 0 T), ∀ (k : Fin m), HasDerivAt (fun s ↦ z m
    s k) (⟪f t, (G.ι : V → H) (B.w (↑k : ℕ))⟫ - (((a₀ t : V → V →L[ℝ] ℝ) (B.approx (y m t)) : V → ℝ)
    (B.w (↑k : ℕ)) + ((a₁ t : V → V →L[ℝ] ℝ) (B.approx (y m t)) : V → ℝ) (B.w (↑k : ℕ)))) t) →
    ∀ huc : ∀ m, Continuous fun t ↦ B.approx (y m t),
    let U : ℕ → Lp V 2 μ := fun m ↦ (memLp_of_continuous_Ioc (huc m) T).toLp _;
    (∀ m, (U m : ℝ → V) =ᵐ[μ] fun t ↦ B.approx (y m t)) → ∀ s₁ : ℕ → ℕ,
    ∀ a : ↥(Lp V 2 (volume.restrict (Ioc 0 T))), ∀ s₂ : ℕ → ℕ, (StrictMono (s₁ ∘ s₂)) →
    (∀ ℓ : Lp V 2 μ →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (U (s₁ (s₂ j)))) atTop (𝓝 (ℓ a))) →
    ∀ φ : ℝ → ℝ, (IsTimeTest₂ T φ) → (Continuous φ) → (Continuous (deriv (deriv φ))) →
    ∀ k : ℕ, (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (a t), G.ι (B.w k)⟫) + ∫ t in (0:ℝ)..T, φ t
    * (a₀ t (a t) (B.w k) + a₁ t (a t) (B.w k)) = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0
    * ⟪u₁, G.ι (B.w k)⟫ - deriv φ 0 * ⟪G.ι u₀, G.ι (B.w k)⟫ := by
  intro μ hf Mc hflip hAm y z hy0 hz0 hyac hzac hyd hzd huc U hU s₁ a s₂ hs hconvU φ hφ hφ0 hφ2
    k
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_clm_integral (X := V) _ (memLp_cont_smul (E := StrongDual ℝ V)
    hφ2 aestronglyMeasurable_const
    (c := ‖(innerSL ℝ (G.ι (B.w k))).comp G.ι‖) fun _ ↦ le_rfl)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_clm_integral (X := V) _ (memLp_cont_smul (E := StrongDual ℝ V)
    hφ0 (hAm (B.w k)).aestronglyMeasurable fun t ↦ hflip t (B.w k))
  have e : ∀ (g : Lp V 2 μ) (u : ℝ → V), (g : ℝ → V) =ᵐ[μ] u → ℓ₁ g + ℓ₂ g
      = (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (u t), G.ι (B.w k)⟫)
        + ∫ t in (0:ℝ)..T, φ t * (a₀ t (u t) (B.w k) + a₁ t (u t) (B.w k)) := fun g u hg ↦ by
    rw [hℓ₁, hℓ₂, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    congr 1 <;> refine integral_congr_ae ?_ <;> filter_upwards [hg] with t ht <;>
      simp [ht, real_inner_comm, mul_add]
  have hlim := (hconvU ℓ₁).add (hconvU ℓ₂)
  rw [e a a EventuallyEq.rfl] at hlim
  have hR : Tendsto (fun j ↦ (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫)
      + φ 0 * ⟪u₁, G.ι (B.w k)⟫ - deriv φ 0 * ⟪G.ι (B.projV (s₁ (s₂ j)) u₀), G.ι (B.w k)⟫)
      atTop (𝓝 ((∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₁, G.ι (B.w k)⟫
        - deriv φ 0 * ⟪G.ι u₀, G.ι (B.w k)⟫)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (((G.ι.continuous.tendsto u₀).comp ((B.tendsto_projV u₀).comp hs.tendsto_atTop)).inner
        tendsto_const_nhds))
  refine tendsto_nhds_unique hlim (hR.congr' ?_)
  filter_upwards [eventually_ge_atTop (k + 1)] with j hj
  rw [e _ _ (hU _)]
  exact (galerkin_secondOrder_tested B hT.le hf u₀ u₁ (hy0 _) (hz0 _) (hyac _)
    (hzac _) (hyd _) (hzd _) hφ (lt_of_lt_of_le (Nat.lt_of_succ_le hj) hs.le_apply)).symm

/-- **Existence with an energy bound on every subinterval `[0, τ]`.** -/
theorem exists_weakSolution_secondOrder_bound (G : GelfandTriple V H) (B : Basis G)
    {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} (ha : SecondOrderForm G a₀ a₁ M K θ γ)
    {T : ℝ} (hT : 0 < T) :
    ∃ C₀ : ℝ, ∀ f : ℝ → H, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T)) → ∀ (u₀ : V) (u₁ : H),
      ∃ (u : ℝ → V) (w : ℝ → H), MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
        MemLp w 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
        PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ G.ι (u t)) 1 w ∧
        IsWeakSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u ∧
        ∀ τ ∈ Icc 0 T, ∫ t in (0 : ℝ)..τ, ‖u t‖ ^ 2
          ≤ C₀ * ∫ t in (0 : ℝ)..τ, (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) := by
  classical
  obtain ⟨C₀, hC₀⟩ := energy_explicit B ha hT
  refine ⟨C₀, fun f hf u₀ u₁ ↦ ?_⟩
  have := B.separableSpace
  have : TopologicalSpace.SeparableSpace H := G.denseRange.separableSpace G.ι.continuous
  have : Nontrivial H := ⟨⟨G.ι (B.w 0), 0, fun h ↦ by simpa [h] using B.orthonormal.1 0⟩⟩
  have : Nontrivial V := ⟨⟨B.w 0, 0, fun h ↦ by simpa [h] using B.orthonormal.1 0⟩⟩
  set μ := volume.restrict (Ioc (0 : ℝ) T) with hμ
  -- The form `a₀ + a₁`: bounded, and `t ↦ (a₀ t + a₁ t).flip v` strongly measurable.
  obtain ⟨Mc, hMc, hA⟩ : ∃ Mc, 0 ≤ Mc ∧ ∀ t u v, |(a₀ t + a₁ t) u v| ≤ Mc * ‖u‖ * ‖v‖ :=
    ⟨|M| + |M| * ‖G.ι‖, by positivity, fun t u v ↦ by
      rw [add_apply, add_apply]
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ |M| * ‖u‖ * ‖v‖ + |M| * ‖u‖ * (‖G.ι‖ * ‖v‖) := add_le_add
            ((ha.bound₀ t u v).trans (by gcongr; exact le_abs_self M))
            ((ha.bound₁ t u v).trans (by gcongr; exacts [le_abs_self M, G.ι.le_opNorm v]))
        _ = _ := by ring⟩
  have hflip : ∀ t v, ‖(a₀ t + a₁ t).flip v‖ ≤ Mc * ‖v‖ := fun t v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
      rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
      exact (hA t u v).trans_eq (by ring)
  have ha₀m : ∀ x v, Measurable fun t ↦ a₀ t x v := fun x v ↦
    (LipschitzWith.of_dist_le' (K := |K| * ‖x‖ * ‖v‖) fun t s ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact (ha.lipschitz₀ s t x v).trans ((by gcongr; exact le_abs_self K :
        K * |t - s| * ‖x‖ * ‖v‖ ≤ |K| * |t - s| * ‖x‖ * ‖v‖).trans_eq
        (by ring))).continuous.measurable
  have hAm : ∀ v, StronglyMeasurable fun t ↦ (a₀ t + a₁ t).flip v := fun v ↦ by
    have hh := B.stronglyMeasurable_of_inner
      (h := fun t ↦ (InnerProductSpace.toDual ℝ V).symm ((a₀ t + a₁ t).flip v)) fun x ↦ by
        convert (ha₀m x v).add (ha.meas₁ x v) using 1
        funext t; simp [InnerProductSpace.toDual_symm_apply, inner_add_left]
    simpa using (InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable hh
  -- Step 1: Galerkin approximations `uₘ = Σ yₖ wₖ ∈ V`, `uₘ' = ι (Σ zₖ wₖ) ∈ H`.
  choose y z hyc hzc hy0 hz0 hyac hzac hyd hzd using
    fun m ↦ exists_galerkin_secondOrder B ha hT hf u₀ u₁ m
  have huc : ∀ m, Continuous fun t ↦ B.approx (y m t) := fun m ↦ B.continuous_approx (hyc m)
  have hwc : ∀ m, Continuous fun t ↦ G.ι (B.approx (z m t)) := fun m ↦
    G.ι.continuous.comp (B.continuous_approx (hzc m))
  -- Step 2: the uniform energy bound.
  obtain ⟨C, hC⟩ := galerkin_secondOrder_energy B ha hT.le hf u₀ u₁
  have hE := fun m ↦ hC m (y m) (z m) (hyc m) (hzc m) (hy0 m) (hz0 m) (hyac m) (hzac m) (hyd m)
    (hzd m)
  set U : ℕ → Lp V 2 μ := fun m ↦ (memLp_of_continuous_Ioc (huc m) T).toLp _
  set W : ℕ → Lp H 2 μ := fun m ↦ (memLp_of_continuous_Ioc (hwc m) T).toLp _
  have hU : ∀ m, (U m : ℝ → V) =ᵐ[μ] fun t ↦ B.approx (y m t) := fun m ↦ MemLp.coeFn_toLp _
  have hW : ∀ m, (W m : ℝ → H) =ᵐ[μ] fun t ↦ G.ι (B.approx (z m t)) := fun m ↦
    MemLp.coeFn_toLp _
  have hU_bd := fun m ↦ norm_toLp_le (huc m) (Real.sqrt_nonneg C) fun t ht ↦
    Real.le_sqrt_of_sq_le (by linarith [hE m t ht, sq_nonneg ‖G.ι (B.approx (z m t))‖])
  have hW_bd := fun m ↦ norm_toLp_le (hwc m) (Real.sqrt_nonneg C) fun t ht ↦
    Real.le_sqrt_of_sq_le (by linarith [hE m t ht, sq_nonneg ‖B.approx (y m t)‖])
  -- Step 3: weakly convergent subsequences in `L²(0,T; V)` and `L²(0,T; H)`.
  obtain ⟨s₁, a, hs₁, hconv₁⟩ := exists_weak_subseq_L2 hT hU_bd
  obtain ⟨s₂, b, hs₂, hconv₂⟩ := exists_weak_subseq_L2 hT fun m ↦ hW_bd (s₁ m)
  have hs : StrictMono (s₁ ∘ s₂) := hs₁.comp hs₂
  have hconvU : ∀ ℓ : Lp V 2 μ →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (U (s₁ (s₂ j)))) atTop (𝓝 (ℓ a)) :=
    fun ℓ ↦ (tendsto_clm_of_weak hconv₁ ℓ).comp hs₂.tendsto_atTop
  -- Step 3': the energy bound on `[0, τ]` passes to the weak limit.
  have hbound : ∀ τ ∈ Icc 0 T, ∫ t in (0 : ℝ)..τ, ‖(a : ℝ → V) t‖ ^ 2
      ≤ C₀ * ∫ t in (0 : ℝ)..τ, (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) := by
    intro τ hτ
    have hsub : Ioc (0:ℝ) τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
    have hP : ContinuousOn (fun t ↦ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2) (Icc 0 T) :=
      by
        change ContinuousOn ((fun _ ↦ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) +
          (fun t ↦ ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2)) (Icc 0 T)
        have hi : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (uIcc 0 T) volume := by
          rw [uIcc_of_le hT.le]
          exact (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 hf.norm.integrable_sq
        have hi' := intervalIntegral.continuousOn_primitive_interval hi
        rw [uIcc_of_le hT.le] at hi'
        exact continuousOn_const.add hi'
    let k (t : ℝ) : V →L[ℝ] ℝ := innerSL ℝ ((a : ℝ → V) t)
    have hgm : AEStronglyMeasurable k μ :=
      (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable a)
    have hgl : MemLp k 2 μ :=
      (Lp.memLp a).of_le hgm (ae_of_all _ fun t ↦ by simp [k])
    have hg : MemLp ((Ioc 0 τ).indicator k) 2 μ :=
      hgl.indicator measurableSet_Ioc.nullMeasurableSet
    obtain ⟨ℓ, hℓ⟩ := exists_clm_integral _ hg
    have e : ∀ (g : Lp V 2 μ) (v : ℝ → V), (g : ℝ → V) =ᵐ[μ] v →
        ℓ g = ∫ t in Ioc 0 τ, ⟪(a : ℝ → V) t, v t⟫ := fun g v hgv ↦ by
      rw [hℓ]
      trans ∫ t in Ioc 0 T, (Ioc 0 τ).indicator (fun t ↦ ⟪(a : ℝ → V) t, v t⟫) t
      · refine integral_congr_ae ?_
        filter_upwards [hgv] with t ht
        by_cases h : t ∈ Ioc 0 τ <;> simp [h, ht, k]
      · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub]
    have haI : IntegrableOn (fun t ↦ ‖(a : ℝ → V) t‖ ^ 2) (Ioc 0 τ) :=
      IntegrableOn.mono_set (Lp.memLp a).norm.integrable_sq hsub
    -- `ℓ uₘ = ∫₀^τ ⟪u, uₘ⟫ ≤ ½ ∫₀^τ ‖u‖² + ½ ∫₀^τ ‖uₘ‖²`, and the Galerkin bound on `‖uₘ‖²`
    have hle : ∀ m, ℓ (U m) ≤ (∫ t in Ioc 0 τ, ‖(a : ℝ → V) t‖ ^ 2) / 2
        + (∫ t in Ioc 0 τ, C₀ * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2)) / 2 :=
        fun m ↦ by
      set v := fun t ↦ B.approx (y m t)
      have huI : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Ioc 0 τ) :=
        (((huc m).norm.pow 2).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
      have hsI : IntegrableOn (fun t ↦ ‖(a : ℝ → V) t‖ ^ 2 + ‖v t‖ ^ 2) (Ioc 0 τ) := haI.add huI
      have hp : ∀ t, |⟪(a : ℝ → V) t, v t⟫| ≤ (‖(a : ℝ → V) t‖ ^ 2 + ‖v t‖ ^ 2) / 2 := fun t ↦ by
        nlinarith [abs_real_inner_le_norm ((a : ℝ → V) t) (v t),
          two_mul_le_add_sq ‖(a : ℝ → V) t‖ ‖v t‖]
      have hin : IntegrableOn (fun t ↦ ⟪(a : ℝ → V) t, v t⟫) (Ioc 0 τ) :=
        (hsI.div_const 2).mono' (((Lp.aestronglyMeasurable a).mono_set hsub).inner
          (huc m).aestronglyMeasurable) (ae_of_all _ hp)
      have hRI := (((hP.mono (Icc_subset_Icc_right hτ.2)).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self).const_mul C₀
      have hum := setIntegral_mono_on huI hRI measurableSet_Ioc fun t ht ↦ by
        linarith [hC₀ f hf u₀ u₁ m (y m) (z m) (hy0 m) (hz0 m) (hyac m) (hzac m) (hyd m) (hzd m) t
          ⟨ht.1.le, ht.2.trans hτ.2⟩, sq_nonneg ‖G.ι (B.approx (z m t))‖]
      rw [e _ _ (hU _)]
      calc _ ≤ ∫ t in Ioc 0 τ, (‖(a : ℝ → V) t‖ ^ 2 + ‖v t‖ ^ 2) / 2 :=
            setIntegral_mono_on hin (hsI.div_const 2) measurableSet_Ioc fun t _ ↦
              (le_abs_self _).trans (hp t)
        _ ≤ _ := by rw [integral_div, integral_add haI huI]; linarith
    have hlim := le_of_tendsto' (hconvU ℓ) fun j ↦ hle _
    rw [e a a EventuallyEq.rfl] at hlim
    simp only [real_inner_self_eq_norm_sq, integral_const_mul] at hlim
    rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1]
    linarith
  refine ⟨a, b, Lp.memLp a, Lp.memLp b, ?_, ?_, hbound⟩
  -- Step 4a: the velocity relation passes to the limit.
  · exact exists_weakSolution_secondOrder_bound_step V H G B T hT y z hyac hyd huc hwc hU hW s₁ a s₂
      b hconv₂ hconvU
  -- Step 4b: the limit equation tested against the basis vectors `wₖ`.
  intro v φ hφ
  have hφ0 : Continuous φ := hφ.1.continuous
  have hφ1 : Continuous (deriv φ) := hφ.1.continuous_deriv one_le_two
  have hφ2 : Continuous (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hφ.1).2.2.continuous_deriv le_rfl
  have hbasis : ∀ k : ℕ, (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (a t), G.ι (B.w k)⟫) + ∫ t in
      (0:ℝ)..T, φ t * (a₀ t (a t) (B.w k) + a₁ t (a t) (B.w k)) = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι
      (B.w k)⟫) + φ 0 * ⟪u₁, G.ι (B.w k)⟫ - deriv φ 0 * ⟪G.ι u₀, G.ι (B.w k)⟫ :=
      exists_weakSolution_secondOrder_bound_hbasis V H G B a₀ a₁ T hT f u₀ u₁ hf Mc hflip hAm y z
      hy0 hz0 hyac hzac hyd hzd huc hU s₁ a s₂ hs hconvU φ hφ hφ0 hφ2
  -- Step 5: extension to all `v ∈ V` by density of `span (wₖ)`.
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_Icc hφ0 T
  obtain ⟨Λ₁, hΛ₁⟩ := exists_clm_inner (G := G) hφ2 (G.ι.comp_memLp' (Lp.memLp a))
  obtain ⟨Λ₂, hΛ₂⟩ := exists_clm_of_integral' (μ := μ) (fun t ↦ φ t • (a₀ t + a₁ t) (a t))
    (fun x ↦ by
      have hfl : AEStronglyMeasurable (fun t ↦ (a₀ t + a₁ t).flip x (a t)) μ :=
        Continuous.comp_aestronglyMeasurable₂ (g := fun (L : StrongDual ℝ V) (w : V) ↦ L w)
          isBoundedBilinearMap_apply.continuous (hAm x).aestronglyMeasurable
          (Lp.aestronglyMeasurable a)
      exact (hφ0.aestronglyMeasurable.mul hfl).congr (ae_of_all _ fun t ↦ by simp [mul_add]))
    (fun t ↦ Cφ * Mc * ‖a t‖) (((Lp.memLp a).integrable one_le_two).norm.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      calc _ ≤ Cφ * (Mc * ‖a t‖ * ‖x‖) :=
            mul_le_mul (hCφ t (Ioc_subset_Icc_self ht)) (hA t _ _) (abs_nonneg _) hCφ0
        _ = _ := by ring)
  obtain ⟨Λ₃, hΛ₃⟩ := exists_clm_inner (G := G) hφ0 hf
  set Λ : V →L[ℝ] ℝ := Λ₁ + Λ₂ - Λ₃ - φ 0 • (innerSL ℝ u₁).comp G.ι
    + deriv φ 0 • (innerSL ℝ (G.ι u₀)).comp G.ι with hΛdef
  have hΛ : ∀ w, Λ w = (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (a t), G.ι w⟫)
      + (∫ t in (0:ℝ)..T, φ t * (a₀ t (a t) w + a₁ t (a t) w))
      - ((∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι w⟫) + φ 0 * ⟪u₁, G.ι w⟫
        - deriv φ 0 * ⟪G.ι u₀, G.ι w⟫) := by
    intro w
    simp only [Λ, sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, hΛ₁, hΛ₂, hΛ₃,
      intervalIntegral.integral_of_le hT.le, Function.comp_apply]
    ring
  have hker : Submodule.span ℝ (Set.range B.w) ≤ LinearMap.ker (Λ : V →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΛ]
    linarith [hbasis k]
  have htop := Submodule.topologicalClosure_minimal _ hker (ContinuousLinearMap.isClosed_ker Λ)
  rw [B.dense] at htop
  have hv : Λ v = 0 := htop Submodule.mem_top
  rw [hΛ] at hv
  linarith


end AbstractGalerkin
