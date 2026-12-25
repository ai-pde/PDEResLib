import PDE.FunctionSpaces.SobolevSpace.GelfandTriple
import PDE.Methods.Galerkin.Basis.RellichKondrachov

/-!
# Riesz representatives for the Gelfand inclusion and compactness of `L² ↪ H⁻¹`

For `f ∈ L²(U)` the functional `L2ToHinvCLM f ∈ H⁻¹(U)` has a Riesz representative
`u_f ∈ H¹₀(U)` (`rieszRepL2`), satisfying
`‖f‖²_{H⁻¹} = ‖u_f‖²_{H¹₀} = (f, u_f)_{L²}` (`riesz_rep_L2ToHinv`).

Combining this with Rellich–Kondrachov (`rellich_kondrachov`: `H¹₀(U) ⋐ L²(U)` for
bounded `U`) yields that the Gelfand inclusion `L²(U) ↪ H⁻¹(U)` is a compact operator
(`isCompactOperator_L2ToHinvCLM`): for a bounded sequence `(fₙ)` in `L²`, the Riesz
representatives `u_n` are bounded in `H¹₀`, so a subsequence of `(u_n)` converges in
`L²`; then `‖f_j − f_k‖²_{H⁻¹} = (f_j − f_k, u_j − u_k)_{L²} ≤ 2M‖u_j − u_k‖_{L²} → 0`
shows the corresponding `(f_j)` is `H⁻¹`-Cauchy, hence convergent by completeness of
the dual.
-/

open MeasureTheory ENNReal Filter Topology Metric

/-! ## Part (a): the Riesz representative of an `L²` function in `H¹₀` -/

/-- The Riesz representative in `H¹₀(U)` of the `H⁻¹` functional `L2ToHinvCLM f`
attached to `f ∈ L²(U)`: the unique `u_f ∈ H¹₀` with
`(f, v)_{L²} = ⟪u_f, v⟫_{H¹₀}` for all `v ∈ H¹₀`. -/
noncomputable def rieszRepL2 {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) : H1U0 d U hU :=
  HkU0_riesz.symm (L2ToHinvCLM f)

/-- Defining property of the Riesz representative: the `H⁻¹`-pairing of `f` against a
test element `v ∈ H¹₀` is the `H¹₀` inner product with `rieszRepL2 f`. -/
lemma rieszRepL2_spec {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    L2ToHinvCLM f v = inner ℝ (rieszRepL2 f) v :=
  (InnerProductSpace.toDual_symm_apply).symm

/-- Uniqueness of the Riesz representative. -/
lemma rieszRepL2_unique {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {f : Lp ℝ 2 (μU d U)} {u : H1U0 d U hU}
    (h : ∀ v : H1U0 d U hU, L2ToHinvCLM f v = inner ℝ u v) :
    u = rieszRepL2 f :=
  ext_inner_right ℝ fun v => by rw [← h v, rieszRepL2_spec f v]

/-- The Riesz isometry: `‖u_f‖_{H¹₀} = ‖f‖_{H⁻¹}` (the operator norm of the functional). -/
lemma norm_rieszRepL2 {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) :
    ‖rieszRepL2 (hU := hU) f‖ = ‖L2ToHinvCLM (hU := hU) f‖ :=
  HkU0_riesz.symm.norm_map (L2ToHinvCLM f)

/-- The pairing identity `‖u_f‖²_{H¹₀} = (f, u_f)_{L²}`: test the defining property of
the Riesz representative against `u_f` itself. -/
lemma rieszRepL2_norm_sq {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) :
    ‖rieszRepL2 (hU := hU) f‖ ^ 2 = inner ℝ f (WkpU.toLp (rieszRepL2 (hU := hU) f).val) := by
  rw [← real_inner_self_eq_norm_sq, ← rieszRepL2_spec f (rieszRepL2 f), L2ToHinvCLM_apply]

/-- The Riesz representative is additive in `f` (as a difference). -/
lemma rieszRepL2_sub {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : Lp ℝ 2 (μU d U)) :
    rieszRepL2 (hU := hU) (f - g) = rieszRepL2 f - rieszRepL2 g := by
  unfold rieszRepL2
  rw [map_sub, map_sub]

/-- **Riesz representation for the Gelfand inclusion (part (a) at library level).**
For `f ∈ L²(U)` there is `u_f ∈ H¹₀(U)` with `(f, v)_{L²} = ⟪u_f, v⟫_{H¹₀}` for all
`v`, and `‖f‖²_{H⁻¹} = ‖u_f‖²_{H¹₀} = (f, u_f)_{L²}`. -/
theorem riesz_rep_L2ToHinv {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) :
    ∃ u_f : H1U0 d U hU,
      (∀ v : H1U0 d U hU, L2ToHinvCLM f v = inner ℝ u_f v) ∧
      ‖L2ToHinvCLM (hU := hU) f‖ ^ 2 = ‖u_f‖ ^ 2 ∧
      ‖u_f‖ ^ 2 = inner ℝ f (WkpU.toLp u_f.val) :=
  ⟨rieszRepL2 f, rieszRepL2_spec f,
    by rw [norm_rieszRepL2 f], rieszRepL2_norm_sq f⟩

/-! ## Part (b): compactness of the inclusion `L²(U) ↪ H⁻¹(U)` -/

/-- The Gelfand inclusion `L² → H⁻¹` is norm-nonincreasing (the continuity estimate
`‖f‖_{H⁻¹} ≤ ‖f‖_{L²}`, from Cauchy–Schwarz and `‖·‖_{L²} ≤ ‖·‖_{H¹}` on `H¹₀`). -/
lemma norm_L2ToHinvCLM_apply_le {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) :
    ‖L2ToHinvCLM (hU := hU) f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v => ?_
  rw [L2ToHinvCLM_apply]
  calc ‖inner ℝ f (WkpU.toLp v.val)‖
      ≤ ‖f‖ * ‖WkpU.toLp v.val‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖v‖ := by gcongr; exact H1U0.l2_norm_le_norm v

/-- The key estimate of the informal proof (its equation (19), one-term form):
`‖f‖²_{H⁻¹} = (f, u_f)_{L²} ≤ ‖f‖_{L²} · ‖u_f‖_{L²}`, with `u_f` the Riesz
representative. Applied to differences `f_j − f_k` it converts `L²`-convergence of the
representatives into an `H⁻¹`-Cauchy estimate. -/
lemma norm_L2ToHinvCLM_sq_le {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) :
    ‖L2ToHinvCLM (hU := hU) f‖ ^ 2
      ≤ ‖f‖ * ‖WkpU.toLp (rieszRepL2 (hU := hU) f).val‖ := by
  rw [show ‖L2ToHinvCLM (hU := hU) f‖ ^ 2 = ‖rieszRepL2 (hU := hU) f‖ ^ 2 from by
        rw [norm_rieszRepL2 f],
      rieszRepL2_norm_sq f]
  exact real_inner_le_norm _ _

/-- **Sequential compactness of the Gelfand inclusion**: for bounded open `U`, every
bounded sequence in `L²(U)` has a subsequence whose images under the inclusion
`L² ↪ H⁻¹` converge in `H⁻¹(U)`. The informal argument: the Riesz representatives
`u_n = rieszRepL2 (f n)` are bounded in `H¹₀` (by `‖u_n‖ = ‖f_n‖_{H⁻¹} ≤ ‖f_n‖_{L²}`),
Rellich–Kondrachov extracts an `L²`-convergent subsequence of the `u_n`, and
`‖f_j − f_k‖²_{H⁻¹} ≤ 2M · ‖u_j − u_k‖_{L²}` makes the corresponding `f`-subsequence
`H⁻¹`-Cauchy, hence convergent by completeness of the dual. -/
theorem exists_subseq_tendsto_L2ToHinvCLM {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hUbdd : Bornology.IsBounded U)
    (f : ℕ → Lp ℝ 2 (μU d U)) {M : ℝ} (hbdd : ∀ n, ‖f n‖ ≤ M) :
    ∃ (m : ℕ → ℕ) (F : H1U0_dual d U hU), StrictMono m ∧
      Tendsto (fun j => L2ToHinvCLM (hU := hU) (f (m j))) atTop (𝓝 F) := by
  -- the Riesz representatives are bounded in `H¹₀`
  set u : ℕ → H1U0 d U hU := fun n => rieszRepL2 (f n) with hu_def
  have hu_bdd : ∀ n, ‖u n‖ ≤ M := fun n =>
    le_trans (le_of_eq (norm_rieszRepL2 (f n)))
      (le_trans (norm_L2ToHinvCLM_apply_le (f n)) (hbdd n))
  -- Rellich–Kondrachov: an `L²`-convergent subsequence of the representatives
  obtain ⟨m, a, hm, hconv⟩ := rellich_kondrachov hUbdd u hu_bdd
  -- the key square estimate along the subsequence
  have key : ∀ p q : ℕ,
      ‖L2ToHinvCLM (hU := hU) (f (m p)) - L2ToHinvCLM (hU := hU) (f (m q))‖ ^ 2
        ≤ 2 * M * dist (WkpU.toLp (u (m p)).val) (WkpU.toLp (u (m q)).val) := by
    intro p q
    rw [← map_sub]
    refine (norm_L2ToHinvCLM_sq_le (f (m p) - f (m q))).trans ?_
    rw [rieszRepL2_sub]
    have hval : WkpU.toLp ((u (m p) - u (m q)) : H1U0 d U hU).val
        = WkpU.toLp (u (m p)).val - WkpU.toLp (u (m q)).val := by
      rw [Submodule.coe_sub, WkpU.toLp_sub]
    rw [show rieszRepL2 (hU := hU) (f (m p)) - rieszRepL2 (hU := hU) (f (m q))
          = u (m p) - u (m q) from rfl,
        hval, dist_eq_norm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖f (m p) - f (m q)‖ ≤ ‖f (m p)‖ + ‖f (m q)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbdd _) (hbdd _)
      _ = 2 * M := by ring
  -- the image subsequence is `H⁻¹`-Cauchy
  have hcauchy : CauchySeq (fun j => L2ToHinvCLM (hU := hU) (f (m j))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbdd 0)
    have hconv_cauchy := hconv.cauchySeq
    rw [Metric.cauchySeq_iff] at hconv_cauchy
    obtain ⟨N, hN⟩ := hconv_cauchy (ε ^ 2 / (2 * M + 1)) (by positivity)
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖L2ToHinvCLM (hU := hU) (f (m p)) - L2ToHinvCLM (hU := hU) (f (m q))‖ ^ 2
        < ε ^ 2 := by
      refine lt_of_le_of_lt (key p q) ?_
      calc 2 * M * dist (WkpU.toLp (u (m p)).val) (WkpU.toLp (u (m q)).val)
          ≤ (2 * M + 1) * dist (WkpU.toLp (u (m p)).val) (WkpU.toLp (u (m q)).val) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (2 * M + 1) * (ε ^ 2 / (2 * M + 1)) :=
            mul_lt_mul_of_pos_left (hN p hp q hq) (by positivity)
        _ = ε ^ 2 := by
            rw [mul_comm]
            exact div_mul_cancel₀ _ (by positivity)
    have habs := abs_lt_of_sq_lt_sq hsq hε.le
    rwa [abs_norm] at habs
  -- completeness of the dual finishes
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨m, F, hm, hF⟩

/-- **The Gelfand inclusion `L²(U) ↪ H⁻¹(U)` is a compact operator** for bounded open
`U` — part (b) at library level. Sequential compactness of the closure of the image of
the unit ball, via `exists_subseq_tendsto_L2ToHinvCLM` and a `1/n`-approximation
argument. -/
theorem isCompactOperator_L2ToHinvCLM {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hUbdd : Bornology.IsBounded U) :
    IsCompactOperator (L2ToHinvCLM (d := d) (U := U) (hU := hU)) := by
  refine ⟨closure (⇑(L2ToHinvCLM (d := d) (U := U) (hU := hU)) '' Metric.closedBall 0 1),
    ?_, ?_⟩
  · refine IsSeqCompact.isCompact ?_
    intro x hx
    have happrox : ∀ n : ℕ, ∃ f : Lp ℝ 2 (μU d U), ‖f‖ ≤ 1 ∧
        dist (x n) (L2ToHinvCLM f) < 1/(n+1 : ℝ) := by
      intro n
      have hxn := hx n
      rw [Metric.mem_closure_iff] at hxn
      obtain ⟨y, hy_mem, hy_dist⟩ := hxn (1/(n+1 : ℝ)) (by positivity)
      obtain ⟨f, hf_ball, hf_eq⟩ := hy_mem
      exact ⟨f, mem_closedBall_zero_iff.mp hf_ball, by rwa [hf_eq]⟩
    choose f hf_norm hf_dist using happrox
    obtain ⟨m, F, hm, hconv⟩ := exists_subseq_tendsto_L2ToHinvCLM hUbdd f hf_norm
    refine ⟨F, ?_, m, hm, ?_⟩
    · refine mem_closure_of_tendsto hconv (Filter.Eventually.of_forall fun j => ?_)
      exact ⟨f (m j), mem_closedBall_zero_iff.mpr (hf_norm (m j)), rfl⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      have hg : Tendsto (fun j : ℕ => 1/(j+1 : ℝ)
          + dist (L2ToHinvCLM (hU := hU) (f (m j))) F) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ => 1/(j+1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun j => dist (L2ToHinvCLM (hU := hU) (f (m j))) F)
            atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hconv
        have h3 := h1.add h2
        rwa [add_zero] at h3
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hg
      have htri : dist ((x ∘ m) j) F
          ≤ dist (x (m j)) (L2ToHinvCLM (f (m j)))
            + dist (L2ToHinvCLM (hU := hU) (f (m j))) F := dist_triangle _ _ _
      refine htri.trans (add_le_add ?_ le_rfl)
      refine (hf_dist (m j)).le.trans ?_
      have hmj : (j : ℝ) + 1 ≤ (m j : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hm.le_apply
      exact one_div_le_one_div_of_le (by positivity) hmj
  · refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_
    intro z hz
    exact subset_closure ⟨z, hz, rfl⟩
