import PDE.Basics.Laplace.HarmonicSequencesND
import PDE.Basics.Laplace.LaplaceMaximumPrincipleGeneral
import PDE.Basics.Wave.WaveFinitePropagationEuclidean
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Harnack's inequality on relatively compact connected subsets; Liouville for nonnegative
harmonic functions

On the model space `EN m = ℝᵐ × ℝ` (`n = m + 1 ≥ 2`) we complete the Harnack theory of
`HarmonicEstimatesND`/`HarmonicSequencesND`:

* `HarnackND.harnack_ball` — the classical local form: if `u ≥ 0` is harmonic on `B(x, 3r)`,
  then `2^{-n} u(x) ≤ u(y) ≤ 2^{n} u(x)` for `y ∈ B(x, r)`;
* `HarnackND.harnack_compact_rev`, `HarnackND.harnack_compact_two_sided` — the chain argument on a
  compact subset `K` of a connected open set `Ω`: `u(x) ≤ C u(y)` for all `x, y ∈ K`, with `C`
  depending only on `K` and `Ω`;
* `HarnackND.isPreconnected_thickening` — the `δ`-thickening of a connected set is connected;
* `HarnackND.harnack_of_compact_closure` — **Harnack's inequality**: for a connected `V ⊂⊂ U`
  (i.e. `closure V` compact and contained in `U`) there is `C = C(V, U)` with
  `sup_V u ≤ C inf_V u` (in the pointwise form `u(x) ≤ C u(y)`, `x, y ∈ V`) for every nonnegative
  harmonic `u` on `U`;
* `HarnackND.liouville_nonneg` — a nonnegative `C²` harmonic function on all of `EN m` is
  constant (gradient estimate + Harnack on half balls), and `HarnackND.liouville_nonneg_euclidean`
  transports this to `EuclideanSpace ℝ (Fin n)` with Mathlib's `Δ`, for every `n` (the
  one-dimensional case `HarnackND.liouville_nonneg_dim_one` is elementary: `u'' = 0`).
-/

namespace GeneralizedDivergenceStandalone

namespace HarnackND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The local (ball) form -/

/-- **Local Harnack inequality**: if `u ≥ 0` is `C²` and harmonic on `B(x, 3r)`, then for every
`y ∈ B(x, r)`, `u(y) ≤ 2^{m+1} u(x)` and `u(x) ≤ 2^{m+1} u(y)` (so `C₁ = 2^{-(m+1)}`,
`C₂ = 2^{m+1}` depend only on the dimension `n = m + 1`). -/
theorem harnack_ball (hm : 0 < m) {x : EN m} {r : ℝ} (hr : 0 < r) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball x (3 * r)))
    (hharm : ∀ z ∈ Metric.ball x (3 * r), laplacian u z = 0)
    (hu0 : ∀ z ∈ Metric.ball x (3 * r), 0 ≤ u z) {y : EN m} (hy : y ∈ Metric.ball x r) :
    u y ≤ 2 ^ (m + 1) * u x ∧ u x ≤ 2 ^ (m + 1) * u y := by
  have hO : IsOpen (Metric.ball x (3 * r)) := Metric.isOpen_ball
  have hyd : dist y x < r := Metric.mem_ball.mp hy
  constructor
  · have hB : Metric.closedBall x (2 * r) ⊆ Metric.ball x (3 * r) :=
      Metric.closedBall_subset_ball (by linarith)
    have hy' : y ∈ Metric.ball x (2 * r / 2) := by
      rw [Metric.mem_ball]
      linarith
    exact HarmonicND.harnack_half_ball_of_harmonic hm hO (by positivity) hB hu hharm hu0 hy'
  · have hB : Metric.closedBall y (2 * r) ⊆ Metric.ball x (3 * r) :=
      Metric.closedBall_subset_ball' (by linarith)
    have hx' : x ∈ Metric.ball y (2 * r / 2) := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact HarmonicND.harnack_half_ball_of_harmonic hm hO (by positivity) hB hu hharm hu0 hx'

/-! ### The chain argument on compact subsets -/

/-- **Reverse one-sided Harnack inequality on compact subsets**: if `Ω` is a connected open set,
`x₀ ∈ Ω` and `K ⊆ Ω` is compact, there is `C ≥ 0` such that every nonnegative harmonic `u` on `Ω`
satisfies `u(x₀) ≤ C u(x)` for all `x ∈ K` (companion of `HarmonicSeqND.harnack_compact`). -/
theorem harnack_compact_rev (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {x₀ : EN m} (hx₀ : x₀ ∈ Ω) {K : Set (EN m)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EN m → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, laplacian u x = 0) →
      (∀ x ∈ Ω, 0 ≤ u x) → ∀ x ∈ K, u x₀ ≤ C * u x := by
  -- `P y C`: `u(x₀) ≤ C u(y)` for every nonnegative harmonic `u`
  set P : EN m → ℝ → Prop := fun y C => ∀ u : EN m → ℝ, ContDiffOn ℝ 2 u Ω →
    (∀ x ∈ Ω, laplacian u x = 0) → (∀ x ∈ Ω, 0 ≤ u x) → u x₀ ≤ C * u y with hP_def
  set U : Set (EN m) := {y | ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.ball y ρ ⊆ Ω ∧
    ∀ z ∈ Metric.ball y ρ, P z C} with hU_def
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro y ⟨ρ, hρ, C, hC, hρΩ, hP⟩
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have hd : dist z y < ρ := Metric.mem_ball.mp hz
    refine ⟨ρ - dist z y, by linarith, C, hC, ?_, fun w hw => hP w ?_⟩
    · exact (Metric.ball_subset_ball' (by linarith)).trans hρΩ
    · exact Metric.ball_subset_ball' (by linarith) hw
  have hx₀U : x₀ ∈ U := by
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    refine ⟨R / 4, by positivity, 2 ^ (m + 1), by positivity,
      (Metric.ball_subset_ball (by linarith)).trans hRΩ, fun z hz u hu hharm hu0 => ?_⟩
    have hzd : dist z x₀ < R / 4 := Metric.mem_ball.mp hz
    have hzB : Metric.closedBall z (R / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball' (by linarith)).trans hRΩ
    have hx' : x₀ ∈ Metric.ball z (R / 2 / 2) := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact HarmonicND.harnack_half_ball_of_harmonic hm hΩ (by positivity : 0 < R / 2) hzB hu hharm
      hu0 hx'
  have hclos : closure U ∩ Ω ⊆ U := by
    rintro y ⟨hyU, hyΩ⟩
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ y hyΩ
    obtain ⟨z, hzU, hzy⟩ := Metric.mem_closure_iff.mp hyU (R / 8) (by positivity)
    obtain ⟨ρ, hρ, C, hC, hρΩ, hP⟩ := hzU
    refine ⟨R / 8, by positivity, 2 ^ (m + 1) * C, by positivity,
      (Metric.ball_subset_ball (by linarith)).trans hRΩ, fun w hw u hu hharm hu0 => ?_⟩
    have hwd : dist w y < R / 8 := Metric.mem_ball.mp hw
    have hwB : Metric.closedBall w (R / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball' (by linarith)).trans hRΩ
    have hz' : z ∈ Metric.ball w (R / 2 / 2) := by
      rw [Metric.mem_ball]
      calc dist z w ≤ dist z y + dist y w := dist_triangle _ _ _
        _ < R / 2 / 2 := by rw [dist_comm z y, dist_comm y w]; linarith
    have h1 : u z ≤ 2 ^ (m + 1) * u w :=
      HarmonicND.harnack_half_ball_of_harmonic hm hΩ (by positivity : 0 < R / 2) hwB hu hharm
        hu0 hz'
    have h2 : u x₀ ≤ C * u z := hP z (Metric.mem_ball_self hρ) u hu hharm hu0
    calc u x₀ ≤ C * u z := h2
      _ ≤ C * (2 ^ (m + 1) * u w) := mul_le_mul_of_nonneg_left h1 hC
      _ = 2 ^ (m + 1) * C * u w := by ring
  have hΩU : Ω ⊆ U := hconn.subset_of_closure_inter_subset hUopen ⟨x₀, hx₀, hx₀U⟩ hclos
  choose! ρ hρ C hC hρΩ hP using fun y (hy : y ∈ K) => hΩU (hKΩ hy)
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y => Metric.ball y (ρ y))
    fun y hy => Metric.ball_mem_nhds y (hρ y hy)
  refine ⟨∑ y ∈ t, C y, Finset.sum_nonneg fun y hy => hC y (htK y hy),
    fun u hu hharm hu0 x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have h1 : u x₀ ≤ C y * u x := hP y (htK y hyt) x hxy u hu hharm hu0
  have h2 : C y ≤ ∑ y ∈ t, C y := Finset.single_le_sum (fun i hi => hC i (htK i hi)) hyt
  calc u x₀ ≤ C y * u x := h1
    _ ≤ (∑ y ∈ t, C y) * u x := mul_le_mul_of_nonneg_right h2 (hu0 x (hKΩ hx))

/-- **Two-sided Harnack inequality on compact subsets**: for `Ω` connected open and `K ⊆ Ω`
compact there is `C ≥ 0` with `u(x) ≤ C u(y)` for all `x, y ∈ K` and all nonnegative harmonic
`u` on `Ω`. -/
theorem harnack_compact_two_sided (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {K : Set (EN m)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EN m → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, laplacian u x = 0) →
      (∀ x ∈ Ω, 0 ≤ u x) → ∀ x ∈ K, ∀ y ∈ K, u x ≤ C * u y := by
  rcases K.eq_empty_or_nonempty with hKe | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, fun u _ _ _ x hx => by rw [hKe] at hx; exact hx.elim⟩
  obtain ⟨C₁, hC₁, h₁⟩ := HarmonicSeqND.harnack_compact hm hΩ hconn (hKΩ hx₀) hK hKΩ
  obtain ⟨C₂, hC₂, h₂⟩ := harnack_compact_rev hm hΩ hconn (hKΩ hx₀) hK hKΩ
  refine ⟨C₁ * C₂, by positivity, fun u hu hharm hu0 x hx y hy => ?_⟩
  calc u x ≤ C₁ * u x₀ := h₁ u hu hharm hu0 x hx
    _ ≤ C₁ * (C₂ * u y) := mul_le_mul_of_nonneg_left (h₂ u hu hharm hu0 y hy) hC₁
    _ = C₁ * C₂ * u y := by ring

/-! ### Thickenings of connected sets -/

/-- The `δ`-thickening (`δ > 0`) of a preconnected set is preconnected. -/
theorem isPreconnected_thickening {V : Set (EN m)} (hV : IsPreconnected V) {δ : ℝ}
    (hδ : 0 < δ) : IsPreconnected (Metric.thickening δ V) := by
  rcases V.eq_empty_or_nonempty with hVe | ⟨v₀, hv₀⟩
  · rw [hVe, Metric.thickening_empty]
    exact isPreconnected_empty
  have hsub : ∀ z ∈ V, IsPreconnected (V ∪ Metric.ball z δ) := fun z hz =>
    hV.union z hz (Metric.mem_ball_self hδ) Metric.isPreconnected_ball
  have h : Metric.thickening δ V = ⋃ z ∈ V, (V ∪ Metric.ball z δ) := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
      exact mem_iUnion₂.mpr ⟨z, hz, Or.inr (Metric.mem_ball.mpr hyz)⟩
    · intro y hy
      obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp hy
      rcases hy with hy | hy
      · exact Metric.self_subset_thickening hδ V hy
      · exact Metric.ball_subset_thickening hz δ hy
  rw [h, ← sUnion_image]
  refine isPreconnected_sUnion v₀ _ ?_ ?_
  · rintro s ⟨z, hz, rfl⟩
    exact Or.inl hv₀
  · rintro s ⟨z, hz, rfl⟩
    exact hsub z hz

/-! ### Harnack's inequality for `V ⊂⊂ U` -/

/-- **Harnack's inequality**: let `U` be open and `V ⊂⊂ U` connected (`V` preconnected,
`closure V` compact and contained in `U`). There is a constant `C ≥ 0`, depending only on `V`
and `U`, such that `u(x) ≤ C u(y)` for all `x, y ∈ V` and every nonnegative harmonic function
`u ∈ C²(U)`; equivalently `sup_V u ≤ C inf_V u`. -/
theorem harnack_of_compact_closure (hm : 0 < m) {U V : Set (EN m)} (hU : IsOpen U)
    (hV : IsPreconnected V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EN m → ℝ, ContDiffOn ℝ 2 u U → (∀ x ∈ U, laplacian u x = 0) →
      (∀ x ∈ U, 0 ≤ u x) → ∀ x ∈ V, ∀ y ∈ V, u x ≤ C * u y := by
  obtain ⟨δ, hδ, hδU⟩ := hVc.exists_thickening_subset_open hU hVU
  rw [Metric.thickening_closure] at hδU
  have hΩ : IsOpen (Metric.thickening δ V) := Metric.isOpen_thickening
  have hconn := isPreconnected_thickening hV hδ
  have hKΩ : closure V ⊆ Metric.thickening δ V := Metric.closure_subset_thickening hδ V
  obtain ⟨C, hC, h⟩ := harnack_compact_two_sided hm hΩ hconn hVc hKΩ
  refine ⟨C, hC, fun u hu hharm hu0 x hx y hy => ?_⟩
  exact h u (hu.mono hδU) (fun z hz => hharm z (hδU hz)) (fun z hz => hu0 z (hδU hz)) x
    (subset_closure hx) y (subset_closure hy)

/-! ### Liouville's theorem for nonnegative harmonic functions -/

/-- The derivative of a nonnegative `C²` harmonic function on `EN m` vanishes: by Harnack on
half balls `|u| ≤ 2^{m+1} u(x)` on `B̄(x, r/4)`, and the interior gradient estimate gives
`‖Du(x)‖ ≤ 4(m+1) 2^{m+1} u(x) / r → 0`. -/
theorem fderiv_eq_zero_of_nonneg (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) (hu0 : ∀ x, 0 ≤ u x) (x : EN m) : fderiv ℝ u x = 0 := by
  have hnorm : ‖fderiv ℝ u x‖ = 0 := by
    refine HarmonicND.eq_zero_of_le_div (norm_nonneg _)
      (K := 4 * ((m : ℝ) + 1) * (2 ^ (m + 1) * u x)) fun r hr => ?_
    have hr0 : 0 < r := by linarith
    have hM : ∀ y ∈ Metric.closedBall x (r / 4), |u y| ≤ 2 ^ (m + 1) * u x := by
      intro y hy
      rw [abs_of_nonneg (hu0 y)]
      have hy' : y ∈ Metric.ball x (r / 2) := Metric.closedBall_subset_ball (by linarith) hy
      exact HarmonicND.harnack_half_ball_of_harmonic hm isOpen_univ hr0 (subset_univ _)
        hu.contDiffOn (fun z _ => hharm z) (fun z _ => hu0 z) hy'
    have h := HarmonicND.norm_gradient_le_sup hm isOpen_univ (by positivity : 0 < r / 4)
      (subset_univ _) hu.contDiffOn (fun z _ => hharm z) hM
    rw [HarmonicND.norm_gradient_eq_norm_fderiv] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  exact norm_eq_zero.mp hnorm

/-- **Liouville's theorem for nonnegative harmonic functions**: a `C²` function `u ≥ 0` with
`Δu = 0` on all of `EN m` is constant. -/
theorem liouville_nonneg (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) (hu0 : ∀ x, 0 ≤ u x) : ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_nonneg hm hu hharm hu0)

section Euclidean

open InnerProductSpace
open scoped Laplacian

/-- **Liouville for nonnegative harmonic functions on `ℝ¹`**: `Δu = u''`, so `u` is affine, and an
affine function bounded below is constant. -/
theorem liouville_nonneg_dim_one {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hu0 : ∀ x, 0 ≤ u x) : ∀ x y, u x = u y := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e with hL
  have hL_apply : ∀ t, L t = t • e := fun t => by simp [hL]
  set g : ℝ → ℝ := u ∘ L with hg
  have hgC : ContDiff ℝ 2 g := hu.comp L.contDiff
  have hgdiff : Differentiable ℝ g := hgC.differentiable (by norm_num)
  -- `g'' = Δu ∘ L = 0`
  have hg2 : ∀ t, deriv (deriv g) t = 0 := by
    intro t
    have h1 : deriv (deriv g) t = iteratedDeriv 2 g t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h1, iteratedDeriv_eq_iteratedFDeriv, hg, L.iteratedFDeriv_comp_right hu t le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h2 := hharm (L t)
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 1) ℝ)) (L t), Fin.sum_univ_one,
      EuclideanSpace.basisFun_apply] at h2
    convert h2 using 2
    funext i
    fin_cases i <;> simp [hL_apply, he]
  -- hence `g'` is constant and `g` is affine
  have hdiff : Differentiable ℝ (deriv g) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp hgC
    exact h.2.2.differentiable (by norm_num)
  set c := deriv g 0 with hc_def
  have hc : ∀ t, deriv g t = c := fun t => is_const_of_deriv_eq_zero hdiff hg2 t 0
  have haff : ∀ t, g t = g 0 + c * t := by
    intro t
    have hφ : ∀ s, HasDerivAt (fun s => g s - c * s) 0 s := by
      intro s
      have h1 : HasDerivAt g c s := by
        rw [← hc s]
        exact (hgdiff s).hasDerivAt
      have h2 : HasDerivAt (fun s => c * s) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      have h3 := h1.sub h2
      rw [sub_self] at h3
      exact h3
    have h := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
      (fun s => (hφ s).deriv) t 0
    simp only [mul_zero, sub_zero] at h
    linarith
  -- an affine function bounded below is constant
  have hc0 : c = 0 := by
    by_contra hc0
    have h := hu0 (L (-(g 0 + 1) / c))
    have h' : u (L (-(g 0 + 1) / c)) = g 0 + c * (-(g 0 + 1) / c) := haff _
    have hmul : c * (-(g 0 + 1) / c) = -(g 0 + 1) := by field_simp
    rw [h', hmul] at h
    linarith
  have hval : ∀ z, u z = g 0 := by
    intro z
    have hz : z = L (z 0) := by
      ext i
      fin_cases i
      simp [hL_apply, he]
    rw [hz]
    show g (z 0) = g 0
    rw [haff, hc0, zero_mul, add_zero]
  intro x y
  rw [hval x, hval y]

/-- **Liouville for nonnegative harmonic functions on `ℝⁿ = EuclideanSpace ℝ (Fin n)`**, for
every `n`, with Mathlib's Laplacian `Δ`: for `n ≥ 2` transported from `EN (n-1)` along the linear
isometry `Wave.FiniteSpeedND.euclidToEN`; `n = 1` is `liouville_nonneg_dim_one`; `n = 0` is
trivial. -/
theorem liouville_nonneg_euclidean {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0) (hu0 : ∀ x, 0 ≤ u x) :
    ∀ x y, u x = u y := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · intro x y
      rw [Subsingleton.elim x y]
    · exact liouville_nonneg_dim_one hu hharm hu0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  set A := Wave.FiniteSpeedND.euclidToEN m with hA
  set v : EN m → ℝ := u ∘ A.symm with hv
  have hvC : ContDiff ℝ 2 v := hu.comp A.symm.contDiff
  have hvharm : ∀ y, laplacian v y = 0 := by
    intro y
    rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib, hv,
      Laplace.laplacian_comp_linearIsometryEquiv' u A.symm y]
    exact hharm _
  have hv0 : ∀ y, 0 ≤ v y := fun y => hu0 _
  have hconst := liouville_nonneg hm hvC hvharm hv0
  intro x y
  have h := hconst (A x) (A y)
  simpa [hv] using h

end Euclidean

end HarnackND

end GeneralizedDivergenceStandalone
