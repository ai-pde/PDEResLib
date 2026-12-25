import PDE.Basics.Wave.WaveFinitePropagationND
import PDE.Basics.Laplace.LaplaceMaximumPrincipleGeneral
import PDE.Basics.Wave.AnisotropicWaveReduction
import PDE.Basics.Wave.WaveEnergyConservationND
import PDE.Basics.LaplacianBridge
import PDE.Basics.Heat.HeatMaximumPrincipleND

/-!
# Finite propagation speed, domain of dependence and uniqueness on `EuclideanSpace ℝ (Fin n)`

`WaveFinitePropagationND` proves finite propagation speed, the domain-of-dependence theorem and
uniqueness for `u_tt = Δu` on the divergence-theorem model space
`EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` (Euclidean `ℝ^{m+1}`, `0 < m`).  All wave
problem files work on `EuclideanSpace ℝ (Fin n)`; this module is the bridge.

* `euclidToEN : EuclideanSpace ℝ (Fin (m+1)) ≃ₗᵢ[ℝ] EN m` — a linear isometry equivalence
  (any orthonormal basis of `EN m` reindexed by `Fin (m+1)`).
* `laplacian_comp_linearIsometryEquiv` — Mathlib's Laplacian is transported by linear isometry
  equivalences between finite-dimensional real inner product spaces:
  `Δ (fun y => f (A y)) x = Δ f (A x)`; consequently `waveEq_comp`, `contDiff_uncurry_comp`
  transport solutions of `u_tt = Δu` and `isLocalWaveSolution_comp_symm` produces an
  `IsLocalWaveSolution` on `EN m` from a `C²` solution on `EuclideanSpace ℝ (Fin (m+1))`.
* For `u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ`, `2 ≤ n`, jointly `C²` with `u_tt = Δu` for `t > 0`
  (Mathlib `Δ`, the shape of `Wave.IsWaveSolutionND`):
  - `eq_zero_of_norm_ge` (**finite propagation speed**): data vanishing for `R ≤ ‖x‖` give
    `u(x,t) = 0` for `t ≥ 0`, `R + t ≤ ‖x‖`;
  - `eq_on_cone_of_same_data`, `eq_at_apex_of_same_data` (**domain of dependence**): two
    solutions with the same data on `B(x₀, t₀)` agree on the closed backward cone, in particular
    at the apex `(x₀, t₀)`;
  - `eq_of_same_data` (**uniqueness**) — same Cauchy data ⇒ equal for `t ≥ 0`;
  - `finiteSpeedND : FiniteSpeedND n` — the "given material" statement of
    `AnisotropicWaveReduction` (compactly supported data give compactly supported slices);
  - `isSmoothWaveSolutionND_of_data_vanish`, `isSmoothWaveSolutionND_of_hasCompactSupport` —
    constructors for the energy-conservation class `Wave.IsSmoothWaveSolutionND 1 u` of
    `WaveEnergyConservationND` from smoothness, the wave equation and compactly supported data
    (the `finiteSpeed` field being derived, not assumed).
* One space dimension: `laplacian_E1` identifies Mathlib's `Δ` on `EuclideanSpace ℝ (Fin 1)` with
  the second derivative in the coordinate (`coord1 : ℝ → EuclideanSpace ℝ (Fin 1)`), and
  `eq_zero_of_norm_ge_1D` is finite propagation speed for `n = 1` (from d'Alembert's formula,
  `WaveFinitePropagationND.eq_zero_on_cone_1D`).
* `finiteSpeedND_zero`, `finiteSpeedND_one`, `finiteSpeedND_all : ∀ n, FiniteSpeedND n` — the
  "given material" statement holds in every dimension.
-/

namespace Wave

namespace FiniteSpeedND

open GeneralizedDivergenceStandalone Set InnerProductSpace
open scoped Laplacian

/-! ### The model isometry `ℝ^{m+1} ≃ EN m` -/

/-- `EN m = WithLp 2 (ℝ^m × ℝ)` has dimension `m + 1`. -/
theorem finrank_EN (m : ℕ) : Module.finrank ℝ (EN m) = m + 1 := by
  show Module.finrank ℝ (WithLp 2 (EM m × ℝ)) = m + 1
  rw [(WithLp.linearEquiv 2 ℝ (EM m × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

/-- A linear isometry equivalence `EuclideanSpace ℝ (Fin (m+1)) ≃ₗᵢ[ℝ] EN m` (coordinates in an
orthonormal basis of `EN m` indexed by `Fin (m+1)`). -/
noncomputable def euclidToEN (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EN m :=
  ((stdOrthonormalBasis ℝ (EN m)).reindex (finCongr (finrank_EN m))).repr.symm

/-! ### Transport of the Laplacian and of solutions along linear isometries -/

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Isometric invariance of Mathlib's Laplacian**: `Δ (f ∘ A) x = (Δ f) (A x)` for a linear
isometry equivalence `A : E ≃ₗᵢ[ℝ] F` (no regularity assumption; `Δ` is the trace of the second
derivative in an orthonormal basis). -/
theorem laplacian_comp_linearIsometryEquiv (f : F → ℝ) (A : E ≃ₗᵢ[ℝ] F) (x : E) :
    Δ (fun y => f (A y)) x = Δ f (A x) :=
  Laplace.laplacian_comp_linearIsometryEquiv' f A x

/-- The wave equation `u_tt = Δu` (for `t > 0`) is preserved by `x ↦ A x`. -/
theorem waveEq_comp {u : F → ℝ → ℝ}
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x) (A : E ≃ₗᵢ[ℝ] F) :
    ∀ x t, 0 < t → deriv (deriv (fun s => u (A x) s)) t = Δ (fun y => u (A y) t) x := by
  intro x t ht
  rw [laplacian_comp_linearIsometryEquiv (fun y => u y t) A x]
  exact hw (A x) t ht

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Joint regularity is preserved by `x ↦ A x`. -/
theorem contDiff_uncurry_comp {u : F → ℝ → ℝ} {k : WithTop ℕ∞}
    (hu : ContDiff ℝ k (Function.uncurry u)) (A : E ≃ₗᵢ[ℝ] F) :
    ContDiff ℝ k (Function.uncurry fun x t => u (A x) t) :=
  hu.comp (A.contDiff.prodMap contDiff_id)

end Transport

/-- A jointly `C²` solution of `u_tt = Δu` on `EuclideanSpace ℝ (Fin (m+1)) × (0,∞)`, pulled back
to the model space `EN m`, is an `IsLocalWaveSolution` on all of space-time. -/
theorem isLocalWaveSolution_comp_symm {m : ℕ} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x) :
    IsLocalWaveSolution (fun y t => u ((euclidToEN m).symm y) t) univ :=
  IsLocalWaveSolution.of_contDiff (contDiff_uncurry_comp hu _) (waveEq_comp hw _)

/-! ### The theorems on `EuclideanSpace ℝ (Fin n)`, `2 ≤ n` -/

variable {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

/-- **Finite propagation speed on `ℝⁿ`, `n ≥ 2`.**  If `u` is jointly `C²`, solves `u_tt = Δu`
for `t > 0`, and its data `u(·,0)`, `u_t(·,0)` vanish for `‖x‖ ≥ R`, then `u(x,t) = 0` whenever
`t ≥ 0` and `‖x‖ ≥ R + t`. -/
theorem eq_zero_of_norm_ge (hn : 2 ≤ n) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x)
    {R : ℝ} (h0 : ∀ x, R ≤ ‖x‖ → u x 0 = 0) (h1 : ∀ x, R ≤ ‖x‖ → deriv (u x) 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) (hx : R + t ≤ ‖x‖) : u x t = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hU := isLocalWaveSolution_comp_symm hu hw
  have := hU.eq_zero_of_norm_ge (fun p _ => mem_univ p) hm (R := R)
    (fun y hy => h0 _ (by rwa [(euclidToEN m).symm.norm_map]))
    (fun y hy => h1 _ (by rwa [(euclidToEN m).symm.norm_map]))
    (x := euclidToEN m x) ht (by rwa [(euclidToEN m).norm_map])
  simpa only [(euclidToEN m).symm_apply_apply] using this

/-- **Domain of dependence on `ℝⁿ`, `n ≥ 2`.**  Two jointly `C²` solutions of `u_tt = Δu`
(`t > 0`) with the same data on the open ball `B(x₀, t₀)`, `t₀ > 0`, agree on the closed backward
cone `{(x,t) : 0 ≤ t ≤ t₀, ‖x − x₀‖ ≤ t₀ − t}`. -/
theorem eq_on_cone_of_same_data (hn : 2 ≤ n)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwu : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x)
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hwv : ∀ x t, 0 < t → deriv (deriv (v x)) t = Δ (fun y => v y t) x)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h0 : ∀ x ∈ Metric.ball x₀ t₀, u x 0 = v x 0)
    (h1 : ∀ x ∈ Metric.ball x₀ t₀, deriv (u x) 0 = deriv (v x) 0)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₀)
    (hx : ‖x - x₀‖ ≤ t₀ - t) : u x t = v x t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hU := isLocalWaveSolution_comp_symm hu hwu
  have hV := isLocalWaveSolution_comp_symm hv hwv
  have hball : ∀ y : EN m, ‖y - euclidToEN m x₀‖ < t₀ →
      (euclidToEN m).symm y ∈ Metric.ball x₀ t₀ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm, ← (euclidToEN m).symm_apply_apply x₀,
      ← (euclidToEN m).symm.map_sub, (euclidToEN m).symm.norm_map]
    exact hy
  have := hU.eq_on_cone_of_same_data hV (x₀ := euclidToEN m x₀) (t₀ := t₀)
    (fun p _ => mem_univ p) hm ht₀ (fun y hy => h0 _ (hball y hy)) (fun y hy => h1 _ (hball y hy))
    (x := euclidToEN m x) (t := t)
    ⟨ht0, ht1, by rw [← (euclidToEN m).map_sub, (euclidToEN m).norm_map]; exact hx⟩
  simpa only [(euclidToEN m).symm_apply_apply] using this

/-- **Domain of dependence at the apex**: `u(x₀,t₀)` is determined by the data on `B(x₀,t₀)`. -/
theorem eq_at_apex_of_same_data (hn : 2 ≤ n)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwu : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x)
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hwv : ∀ x t, 0 < t → deriv (deriv (v x)) t = Δ (fun y => v y t) x)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h0 : ∀ x ∈ Metric.ball x₀ t₀, u x 0 = v x 0)
    (h1 : ∀ x ∈ Metric.ball x₀ t₀, deriv (u x) 0 = deriv (v x) 0) : u x₀ t₀ = v x₀ t₀ :=
  eq_on_cone_of_same_data hn hu hwu hv hwv ht₀ h0 h1 ht₀.le le_rfl
    (by rw [sub_self, norm_zero, sub_self])

/-- **Uniqueness for the Cauchy problem on `ℝⁿ`, `n ≥ 2` (no growth conditions).**  Two jointly
`C²` solutions of `u_tt = Δu` with the same initial displacement and velocity agree for `t ≥ 0`. -/
theorem eq_of_same_data (hn : 2 ≤ n)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwu : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x)
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hwv : ∀ x t, 0 < t → deriv (deriv (v x)) t = Δ (fun y => v y t) x)
    (h0 : ∀ x, u x 0 = v x 0) (h1 : ∀ x, deriv (u x) 0 = deriv (v x) 0)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) : u x t = v x t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hU := isLocalWaveSolution_comp_symm hu hwu
  have hV := isLocalWaveSolution_comp_symm hv hwv
  have := hU.eq_of_same_data hV (fun p _ => mem_univ p) hm (fun y => h0 _) (fun y => h1 _)
    (x := euclidToEN m x) ht
  simpa only [(euclidToEN m).symm_apply_apply] using this

/-- `FiniteSpeedND n` follows from the pointwise finite-speed statement: data vanishing for
`R ≤ ‖x‖` force `u(x,t) = 0` for `R + t ≤ ‖x‖`. -/
theorem finiteSpeedND_of_eq_zero_of_norm_ge
    (H : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry u) →
      (∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x) →
      ∀ R : ℝ, (∀ x, R ≤ ‖x‖ → u x 0 = 0) → (∀ x, R ≤ ‖x‖ → deriv (u x) 0 = 0) →
        ∀ x t, 0 ≤ t → R + t ≤ ‖x‖ → u x t = 0) : FiniteSpeedND n := by
  intro φ ψ v hv hφ hψ t ht
  obtain ⟨R₁, -, hR₁⟩ := hφ.exists_pos_le_norm
  obtain ⟨R₂, -, hR₂⟩ := hψ.exists_pos_le_norm
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R₁ R₂ + t)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine not_lt.mp fun hlt => hx (H v hv.contDiff hv.waveEq (max R₁ R₂)
    (fun y hy => by rw [hv.initPos]; exact hR₁ y (le_trans (le_max_left _ _) hy))
    (fun y hy => by rw [hv.initVel]; exact hR₂ y (le_trans (le_max_right _ _) hy)) x t ht hlt.le)

/-- **`FiniteSpeedND n` for `n ≥ 2`**: compactly supported data give compactly supported time
slices (the statement assumed as "given material" in `AnisotropicWaveReduction`). -/
theorem finiteSpeedND (hn : 2 ≤ n) : FiniteSpeedND n :=
  finiteSpeedND_of_eq_zero_of_norm_ge fun _ hu hw _ h0 h1 _ _ ht hx =>
    eq_zero_of_norm_ge hn hu hw h0 h1 ht hx

/-- **`FiniteSpeedND 0`** (trivial: `ℝ⁰` is a point). -/
theorem finiteSpeedND_zero : FiniteSpeedND 0 := fun _ _ _ _ _ _ _ _ =>
  HasCompactSupport.of_support_subset_isCompact isCompact_univ (subset_univ _)

/-! ### One space dimension -/

section OneDimensional

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The coordinate embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def coord1 (ξ : ℝ) : E1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => ξ)

@[simp] lemma coord1_apply (ξ : ℝ) (i : Fin 1) : coord1 ξ i = ξ := rfl

lemma coord1_coord (x : E1) : coord1 (x 0) = x := by
  ext i
  rw [coord1_apply, Fin.fin_one_eq_zero i]

lemma norm_E1 (x : E1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

lemma norm_coord1 (ξ : ℝ) : ‖coord1 ξ‖ = |ξ| := by rw [norm_E1, coord1_apply]

lemma contDiff_coord1 {k : WithTop ℕ∞} : ContDiff ℝ k coord1 := by
  rw [contDiff_euclidean]
  intro i
  exact contDiff_id

/-- Mathlib's Laplacian on `EuclideanSpace ℝ (Fin 1)` is the second derivative in the
coordinate: `Δ f x = (f ∘ coord1)'' (x 0)` for `f` of class `C²`. -/
lemma laplacian_E1 {f : E1 → ℝ} (hf : ContDiff ℝ 2 f) (x : E1) :
    Δ f x = deriv (deriv (fun ξ => f (coord1 ξ))) (x 0) := by
  have hfun : f = fun x' : Heat.E 1 => (fun ξ => f (coord1 ξ)) (x' 0) := by
    funext y; simp only [coord1_coord]
  conv_lhs => rw [hfun]
  rw [← Basics.laplacian_eq_mathlib]
  exact Heat.laplacian_comp_coord (hf.comp contDiff_coord1).contDiffAt

/-- **Finite propagation speed in one space dimension** (via d'Alembert's formula): the analogue
of `eq_zero_of_norm_ge` for `u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ`. -/
theorem eq_zero_of_norm_ge_1D {u : E1 → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x)
    {R : ℝ} (h0 : ∀ x, R ≤ ‖x‖ → u x 0 = 0) (h1 : ∀ x, R ≤ ‖x‖ → deriv (u x) 0 = 0)
    {x : E1} {t : ℝ} (ht : 0 ≤ t) (hx : R + t ≤ ‖x‖) : u x t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact h0 x (by linarith)
  have hu' : ContDiff ℝ 2 (Function.uncurry fun ξ s => u (coord1 ξ) s) :=
    hu.comp ((contDiff_coord1.comp contDiff_fst).prodMk contDiff_snd)
  have hw' : ∀ ξ s, 0 < s → deriv (deriv (fun s' => u (coord1 ξ) s')) s =
      deriv (deriv (fun ξ' => u (coord1 ξ') s)) ξ := by
    intro ξ s hs
    have hslice : ContDiff ℝ 2 (fun y => u y s) :=
      hu.comp (contDiff_id.prodMk contDiff_const)
    rw [hw (coord1 ξ) s hs, laplacian_E1 hslice, coord1_apply]
  have hdata : ∀ ξ, |ξ - x 0| < t → R ≤ ‖coord1 ξ‖ := by
    intro ξ hξ
    rw [norm_coord1]
    rw [norm_E1] at hx
    have := abs_sub_abs_le_abs_sub (x 0) ξ
    rw [abs_sub_comm] at hξ
    linarith
  have := eq_zero_on_cone_1D hu' hw' (x₀ := x 0) (t₀ := t) htpos
    (fun ξ hξ => h0 _ (hdata ξ hξ)) (fun ξ hξ => h1 _ (hdata ξ hξ)) (x := x 0) (t := t) ht
    (by rw [sub_self, abs_zero, sub_self])
  rwa [coord1_coord] at this

/-- **`FiniteSpeedND 1`.** -/
theorem finiteSpeedND_one : FiniteSpeedND 1 :=
  finiteSpeedND_of_eq_zero_of_norm_ge fun _ hu hw _ h0 h1 _ _ ht hx =>
    eq_zero_of_norm_ge_1D hu hw h0 h1 ht hx

end OneDimensional

/-- **`FiniteSpeedND n` holds for every `n`.** -/
theorem finiteSpeedND_all (n : ℕ) : FiniteSpeedND n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact finiteSpeedND_zero
    · exact finiteSpeedND_one
  · exact finiteSpeedND hn

/-! ### The energy-conservation class `IsSmoothWaveSolutionND` from compactly supported data -/

/-- A jointly smooth solution of `u_tt = Δu` (`t > 0`) on `ℝⁿ`, `n ≥ 2`, whose data vanish for
`‖x‖ ≥ R` belongs to the class `IsSmoothWaveSolutionND 1 u` of `WaveEnergyConservationND`: the
finite-speed field is *derived* from `eq_zero_of_norm_ge`. -/
theorem isSmoothWaveSolutionND_of_data_vanish (hn : 2 ≤ n)
    (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    (hw : ∀ x t, 0 < t → deriv (deriv (u x)) t = Δ (fun y => u y t) x)
    {R : ℝ} (h0 : ∀ x, R ≤ ‖x‖ → u x 0 = 0) (h1 : ∀ x, R ≤ ‖x‖ → deriv (u x) 0 = 0) :
    IsSmoothWaveSolutionND 1 u where
  smooth := hu.of_le le_top
  waveEq := by
    intro x t ht
    have hux : ContDiff ℝ 2 (u x) :=
      (hu.of_le le_top).comp (contDiff_const.prodMk contDiff_id)
    have hd : ContDiff ℝ 1 (deriv (u x)) := hux.iterate_deriv' 1 1
    have hder : HasDerivAt (deriv (u x)) (deriv (deriv (u x)) t) t :=
      (hd.differentiable one_ne_zero t).hasDerivAt
    rw [hw x t ht] at hder
    rw [one_pow, one_mul]
    exact hder
  finiteSpeed := fun T => ⟨R + T, fun t ht x hx =>
    eq_zero_of_norm_ge hn (hu.of_le le_top) hw h0 h1 ht.1 (by linarith [ht.2])⟩

/-- `IsSmoothWaveSolutionND 1 u` from a smooth solution of the Cauchy problem
(`IsWaveSolutionND φ ψ u`) with compactly supported data, `n ≥ 2`. -/
theorem isSmoothWaveSolutionND_of_hasCompactSupport (hn : 2 ≤ n)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsWaveSolutionND φ ψ u)
    (hs : ContDiff ℝ ⊤ (Function.uncurry u)) (hφ : HasCompactSupport φ)
    (hψ : HasCompactSupport ψ) : IsSmoothWaveSolutionND 1 u := by
  obtain ⟨R₁, -, hR₁⟩ := hφ.exists_pos_le_norm
  obtain ⟨R₂, -, hR₂⟩ := hψ.exists_pos_le_norm
  exact isSmoothWaveSolutionND_of_data_vanish hn hs hu.waveEq (R := max R₁ R₂)
    (fun y hy => by rw [hu.initPos]; exact hR₁ y (le_trans (le_max_left _ _) hy))
    (fun y hy => by rw [hu.initVel]; exact hR₂ y (le_trans (le_max_right _ _) hy))

end FiniteSpeedND

end Wave
