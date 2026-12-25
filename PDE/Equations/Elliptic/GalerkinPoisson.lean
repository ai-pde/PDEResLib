import PDE.Equations.Elliptic.PoissonWeakSolution
import PDE.Background.FunctionalAnalysis.HilbertWeakCompactness
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Galerkin's method for Poisson's equation

Let `U ⊆ ℝᵈ` be bounded and open, `f ∈ L²(U)`, and let `w₀, w₁, …` be a family in `H¹₀(U)` whose
span is dense in `H¹₀(U)`. The **Galerkin approximation of level `m`** is
`uₘ = Σ_{k<m} dₘᵏ wₖ` solving the Galerkin equations

  `∫_U Duₘ · Dwₖ dx = ∫_U f wₖ dx`,  `k < m`

(`Elliptic.IsGalerkinApprox`). We prove

* the **energy identity** `∫|Duₘ|² = ∫ f uₘ` (`IsGalerkinApprox.dirichletEnergy_eq`) and the
  **uniform bound** `‖uₘ‖²_{H¹} ≤ (1 + C_P) C_P ‖f‖²` from the Poincaré inequality
  (`IsGalerkinApprox.norm_sq_le`, `exists_uniform_bound`);
* **weak sequential compactness** of bounded sequences in `H¹₀(U)` when `H¹₀(U)` is separable
  (`exists_weak_subseq_of_bounded`; a dense countable family makes `H¹₀(U)` separable,
  `separableSpace_of_dense_span`);
* **the Galerkin limit theorem** (`galerkin_weak_convergence`): a subsequence of `(uₘ)` converges
  weakly in `H¹₀(U)` to a weak solution `u` of `−Δu = f`, `u = 0` on `∂U` — necessarily *the*
  weak solution (`existsUnique_weakSolutionPoisson`), so every weakly convergent subsequence has
  the same limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Galerkin approximations -/

/-- **Galerkin approximation of level `m`**: `uₘ = Σ_{k<m} dₘᵏ wₖ` and
`∫ Duₘ · Dwₖ = ∫ f wₖ` for `k < m`. -/
structure IsGalerkinApprox (f : Lp ℝ 2 (μU d U)) (w : ℕ → H1U0 d U hU) (m : ℕ)
    (um : H1U0 d U hU) : Prop where
  mem_span : ∃ dcoef : Fin m → ℝ, um = ∑ k : Fin m, dcoef k • w k
  galerkin_eq : ∀ k : Fin m, dirichletForm um.val (w k).val = ⟪f, WkpU.toLp (w k).val⟫_ℝ

/-- `a(u, Σ cₖ vₖ) = Σ cₖ a(u, vₖ)`. -/
theorem dirichletForm_sum_smul_right (u : H1U0 d U hU) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → H1U0 d U hU) :
    dirichletForm u.val (∑ k ∈ s, c k • v k).val = ∑ k ∈ s, c k * dirichletForm u.val (v k).val := by
  have h : ∀ x : H1U0 d U hU, dirichletForm u.val x.val = dirichletFormCLM (hU := hU) u x :=
    fun x => rfl
  simp only [h, map_sum, map_smul, smul_eq_mul]

/-- `⟪f, ι(Σ cₖ vₖ)⟫ = Σ cₖ ⟪f, ι vₖ⟫`. -/
theorem inner_toLp_sum_smul (f : Lp ℝ 2 (μU d U)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → H1U0 d U hU) :
    ⟪f, WkpU.toLp (∑ k ∈ s, c k • v k).val⟫_ℝ = ∑ k ∈ s, c k * ⟪f, WkpU.toLp (v k).val⟫_ℝ := by
  have h : ∀ x : H1U0 d U hU, ⟪f, WkpU.toLp x.val⟫_ℝ = L2ToHinvCLM f x := fun x => rfl
  simp only [h, map_sum, map_smul, smul_eq_mul]

/-- **Energy identity**: testing the Galerkin equations with `uₘ` itself, `∫|Duₘ|² = ∫ f uₘ`. -/
theorem IsGalerkinApprox.dirichletEnergy_eq {f : Lp ℝ 2 (μU d U)} {w : ℕ → H1U0 d U hU} {m : ℕ}
    {um : H1U0 d U hU} (h : IsGalerkinApprox f w m um) :
    dirichletEnergy um.val = ⟪f, WkpU.toLp um.val⟫_ℝ := by
  obtain ⟨c, hc⟩ := h.mem_span
  calc dirichletEnergy um.val = dirichletForm um.val um.val := (dirichletForm_self _).symm
    _ = dirichletForm um.val (∑ k : Fin m, c k • w k).val := by rw [← hc]
    _ = ∑ k : Fin m, c k * dirichletForm um.val (w k).val :=
        dirichletForm_sum_smul_right um Finset.univ c (fun k => w k)
    _ = ∑ k : Fin m, c k * ⟪f, WkpU.toLp (w k).val⟫_ℝ :=
        Finset.sum_congr rfl fun k _ => by rw [h.galerkin_eq k]
    _ = ⟪f, WkpU.toLp (∑ k : Fin m, c k • w k).val⟫_ℝ :=
        (inner_toLp_sum_smul f Finset.univ c (fun k => w k)).symm
    _ = ⟪f, WkpU.toLp um.val⟫_ℝ := by rw [← hc]

/-- **Uniform energy bound**: under the Poincaré inequality with constant `C_P`,
`‖uₘ‖²_{H¹} ≤ (1 + C_P) C_P ‖f‖²`. -/
theorem IsGalerkinApprox.norm_sq_le {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    {f : Lp ℝ 2 (μU d U)} {w : ℕ → H1U0 d U hU} {m : ℕ} {um : H1U0 d U hU}
    (h : IsGalerkinApprox f w m um) :
    ‖um‖ ^ 2 ≤ (1 + Cp) * Cp * ‖f‖ ^ 2 := by
  set E := dirichletEnergy um.val with hE
  have hEnn : 0 ≤ E := dirichletEnergy_nonneg _
  have hP : ‖WkpU.toLp um.val‖ ^ 2 ≤ Cp * E := by
    have := hPoincare um
    rwa [← dirichletEnergy_eq_sum_multiIndex] at this
  have hH1 : ‖um‖ ^ 2 ≤ (1 + Cp) * E := norm_sq_le_dirichletEnergy_of_poincare um (hPoincare um)
  -- `E = ⟪f, uₘ⟫ ≤ ‖f‖ ‖uₘ‖_{L²}`, so `E² ≤ ‖f‖² C_P E`, hence `E ≤ C_P ‖f‖²`
  have hCS : E ≤ ‖f‖ * ‖WkpU.toLp um.val‖ := by
    rw [hE, h.dirichletEnergy_eq]; exact real_inner_le_norm _ _
  have hEsq : E ^ 2 ≤ ‖f‖ ^ 2 * (Cp * E) := by
    calc E ^ 2 ≤ (‖f‖ * ‖WkpU.toLp um.val‖) ^ 2 := pow_le_pow_left₀ hEnn hCS 2
      _ = ‖f‖ ^ 2 * ‖WkpU.toLp um.val‖ ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 * (Cp * E) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
  have hEle : E ≤ Cp * ‖f‖ ^ 2 := by
    rcases hEnn.lt_or_eq with hpos | hzero
    · have : E * E ≤ (Cp * ‖f‖ ^ 2) * E := by nlinarith [hEsq]
      exact le_of_mul_le_mul_right this hpos
    · rw [← hzero]; positivity
  calc ‖um‖ ^ 2 ≤ (1 + Cp) * E := hH1
    _ ≤ (1 + Cp) * (Cp * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hEle (by linarith)
    _ = (1 + Cp) * Cp * ‖f‖ ^ 2 := by ring

/-- **Uniform bound for a sequence of Galerkin approximations** on a bounded domain:
`‖uₘ‖_{H¹} ≤ C ‖f‖` for all `m`, with `C` depending only on `U`. -/
theorem exists_uniform_bound (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U))
    (w : ℕ → H1U0 d U hU) (um : ℕ → H1U0 d U hU) (hum : ∀ m, IsGalerkinApprox f w m (um m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖um m‖ ≤ C * ‖f‖ := by
  obtain ⟨Cp, hCp, hP⟩ := Sobolev.exists_poincare_const_sq (hU := hU) hb
  refine ⟨Real.sqrt ((1 + Cp) * Cp), Real.sqrt_nonneg _, fun m => ?_⟩
  have h := (hum m).norm_sq_le hCp hP
  have hsq : ‖um m‖ ^ 2 ≤ (Real.sqrt ((1 + Cp) * Cp) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### Weak sequential compactness in `H¹₀(U)` -/

/-- A countable family with dense span makes `H¹₀(U)` separable. -/
theorem separableSpace_of_dense_span (w : ℕ → H1U0 d U hU)
    (hdense : (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace (H1U0 d U hU) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure ((Submodule.span ℝ (Set.range w) : Submodule ℝ (H1U0 d U hU)) :
      Set (H1U0 d U hU)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, hdense, Submodule.top_coe]
  rw [← hcl]
  exact ((Set.countable_range w).isSeparable.span).closure

/-- **Weak sequential compactness**: a bounded sequence in a separable real Hilbert space has a
weakly convergent subsequence. -/
theorem exists_weak_subseq_of_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {x : ℕ → H} {C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : H), StrictMono φ ∧
      ∀ v : H, Tendsto (fun j => ⟪x (φ j), v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ) := by
  by_cases hfd : FiniteDimensional ℝ H
  · -- finite-dimensional: Bolzano–Weierstrass, and strong convergence implies weak convergence
    haveI := hfd
    haveI : ProperSpace H := FiniteDimensional.proper ℝ H
    obtain ⟨a, -, φ, hφ, hconv⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : H)) (r := C))
      (fun n => mem_closedBall_zero_iff.mpr (hx n))
    refine ⟨φ, a, hφ, fun v => ?_⟩
    have hc : Continuous fun y : H => ⟪y, v⟫_ℝ := continuous_id.inner continuous_const
    exact (hc.tendsto a).comp hconv
  · exact bounded_seq_weak_subseq_in_hilbert hfd hx

/-- Weak convergence implies convergence of every bounded linear functional. -/
theorem tendsto_clm_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {x : ℕ → H} {a : H}
    (hweak : ∀ v : H, Tendsto (fun j => ⟪x j, v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ)) (ℓ : H →L[ℝ] ℝ) :
    Tendsto (fun j => ℓ (x j)) atTop (𝓝 (ℓ a)) := by
  set z := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hz : ∀ y, ℓ y = ⟪y, z⟫_ℝ := fun y => by
    rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply).symm
  simp only [hz]; exact hweak z

/-! ### The Galerkin limit theorem -/

/-- **Galerkin's method for Poisson's equation**: if `(uₘ)` are Galerkin approximations for
`−Δu = f`, `u = 0` on `∂U` with respect to a family `(wₖ)` whose span is dense in `H¹₀(U)`, then
a subsequence converges weakly in `H¹₀(U)` to a weak solution `u` of the Dirichlet problem. -/
theorem galerkin_weak_convergence (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U))
    (w : ℕ → H1U0 d U hU) (hdense : (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤)
    (um : ℕ → H1U0 d U hU) (hum : ∀ m, IsGalerkinApprox f w m (um m)) :
    ∃ (φ : ℕ → ℕ) (u : H1U0 d U hU), StrictMono φ ∧
      (∀ v : H1U0 d U hU, Tendsto (fun j => ⟪um (φ j), v⟫_ℝ) atTop (𝓝 ⟪u, v⟫_ℝ)) ∧
      IsWeakSolutionPoisson f u := by
  haveI := separableSpace_of_dense_span w hdense
  obtain ⟨C, -, hC⟩ := exists_uniform_bound hb f w um hum
  obtain ⟨φ, u, hφ, hweak⟩ := exists_weak_subseq_of_bounded (x := um) (C := C * ‖f‖) hC
  refine ⟨φ, u, hφ, hweak, ?_⟩
  -- the limit satisfies the weak formulation against every `wₖ`
  set ℓ : H1U0 d U hU →L[ℝ] ℝ := dirichletFormCLM (hU := hU) u - L2ToHinvCLM f with hℓ
  have hℓ_apply : ∀ v, ℓ v = dirichletForm u.val v.val - ⟪f, WkpU.toLp v.val⟫_ℝ := fun v => rfl
  have hker : ∀ k, ℓ (w k) = 0 := by
    intro k
    -- along the subsequence, `a(u_{φ j}, wₖ) = ⟪f, wₖ⟫` as soon as `φ j > k`
    have hconv := tendsto_clm_of_weak hweak ((dirichletFormCLM (hU := hU)).flip (w k))
    have hconst : ∀ᶠ j in atTop, (dirichletFormCLM (hU := hU)).flip (w k) (um (φ j))
        = ⟪f, WkpU.toLp (w k).val⟫_ℝ := by
      have hge : ∀ᶠ j in atTop, k < φ j :=
        (hφ.tendsto_atTop.eventually_gt_atTop k)
      filter_upwards [hge] with j hj
      exact (hum (φ j)).galerkin_eq ⟨k, hj⟩
    have hlim : Tendsto (fun j => (dirichletFormCLM (hU := hU)).flip (w k) (um (φ j))) atTop
        (𝓝 ⟪f, WkpU.toLp (w k).val⟫_ℝ) :=
      tendsto_const_nhds.congr' (hconst.mono fun j hj => hj.symm)
    have heq := tendsto_nhds_unique hconv hlim
    rw [hℓ_apply]
    have : dirichletForm u.val (w k).val = (dirichletFormCLM (hU := hU)).flip (w k) u := rfl
    rw [this, heq, sub_self]
  -- the kernel of `ℓ` is a closed subspace containing the dense span, hence everything
  have hker_le : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker (ℓ : H1U0 d U hU →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hker k
  have hsub : (Submodule.span ℝ (Set.range w) : Set (H1U0 d U hU)) ⊆
      (LinearMap.ker (ℓ : H1U0 d U hU →ₗ[ℝ] ℝ) : Set (H1U0 d U hU)) := hker_le
  have hall : ∀ v : H1U0 d U hU, ℓ v = 0 := by
    intro v
    have hcl : closure ((Submodule.span ℝ (Set.range w) : Submodule ℝ (H1U0 d U hU)) :
        Set (H1U0 d U hU)) = Set.univ := by
      rw [← Submodule.topologicalClosure_coe, hdense, Submodule.top_coe]
    have hv : v ∈ closure ((Submodule.span ℝ (Set.range w) : Submodule ℝ (H1U0 d U hU)) :
        Set (H1U0 d U hU)) := by rw [hcl]; trivial
    exact closure_minimal hsub (ContinuousLinearMap.isClosed_ker ℓ) hv
  intro v
  have := hall v
  rw [hℓ_apply] at this
  linarith

end Elliptic
