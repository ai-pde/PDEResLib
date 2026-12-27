import PDEResLib.ConvexIntegration.Schauder.Interpolation
import PDEResLib.ConvexIntegration.Schauder.WholeSpace

/-!
# Auxiliary lemmas for the periodic Schauder estimate, I

Real-valued handling of Hölder seminorms (`eHolderNorm`) on metric spaces, the product estimate
for bounded Hölder functions, Hölder bounds for bounded Lipschitz functions, zeros of zero-mean
periodic functions, and the passage from local to global Hölder bounds for periodic functions
vanishing somewhere.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

namespace PeriodicAux

section holder

variable {X : Type*} [MetricSpace X] {r : ℝ≥0}

/-- A real Hölder bound gives a bound on `eHolderNorm`. -/
theorem eHolderNorm_le_ofReal {f : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ)) :
    eHolderNorm r f ≤ ENNReal.ofReal K := by
  have : HolderWith (Real.toNNReal K) r f := by
    intro x y
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
      show ((Real.toNNReal K : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal K from rfl,
      ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h x y)
  exact this.eHolderNorm_le

/-- A pointwise Hölder difference bound gives membership in the Hölder class. -/
theorem memHolder_of_dist_le {f : X → ℝ} {K : ℝ}
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ)) : MemHolder r f := by
  have hK : ∀ x y, dist (f x) (f y) ≤ max K 0 * dist x y ^ (r : ℝ) := fun x y =>
    (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [← eHolderNorm_lt_top]
  exact (eHolderNorm_le_ofReal (le_max_right _ _) hK).trans_lt ENNReal.ofReal_lt_top

/-- If `0 ≤ K` and `∀ x y, dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ)`, then `(eHolderNorm r
f).toReal` is bounded above by `K`. -/
theorem toReal_eHolderNorm_le {f : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ)) :
    (eHolderNorm r f).toReal ≤ K :=
  ENNReal.toReal_le_of_le_ofReal hK (eHolderNorm_le_ofReal hK h)

/-- If `MemHolder r f`, then `dist (f x) (f y)` is bounded above by `(eHolderNorm r f).toReal *
dist x y ^ (r : ℝ)`. -/
theorem dist_le_of_memHolder {f : X → ℝ} (hf : MemHolder r f) (x y : X) :
    dist (f x) (f y) ≤ (eHolderNorm r f).toReal * dist x y ^ (r : ℝ) :=
  hf.holderWith.dist_le x y

/-- If `MemHolder r f`, then `eHolderNorm r f` equals `ENNReal.ofReal (eHolderNorm r f).toReal`.
-/
theorem eHolderNorm_eq_ofReal {f : X → ℝ} (hf : MemHolder r f) :
    eHolderNorm r f = ENNReal.ofReal (eHolderNorm r f).toReal :=
  (ENNReal.ofReal_toReal hf.eHolderNorm_ne_top).symm

/-- Product estimate for bounded Hölder functions. -/
theorem dist_mul_le {f g : X → ℝ} (hf : MemHolder r f) (hg : MemHolder r g) {A B : ℝ}
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |g x| ≤ B) (x y : X) :
    dist (f x * g x) (f y * g y)
      ≤ (A * (eHolderNorm r g).toReal + (eHolderNorm r f).toReal * B) * dist x y ^ (r : ℝ) := by
  have h1 := dist_le_of_memHolder hf x y
  have h2 := dist_le_of_memHolder hg x y
  rw [Real.dist_eq] at h1 h2 ⊢
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * ((eHolderNorm r g).toReal * dist x y ^ (r : ℝ))
        + ((eHolderNorm r f).toReal * dist x y ^ (r : ℝ)) * B := by
        gcongr
        · exact hA x
        · exact hB y
    _ = _ := by ring

/-- The product of bounded Hölder functions satisfies a Hölder bound at the same exponent. -/
theorem memHolder_mul {f g : X → ℝ} (hf : MemHolder r f) (hg : MemHolder r g) {A B : ℝ}
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |g x| ≤ B) : MemHolder r (fun x => f x * g x) :=
  memHolder_of_dist_le (dist_mul_le hf hg hA hB)

/-- Assume `MemHolder r f`, `MemHolder r g`, `∀ x, |f x| ≤ A`, and `∀ x, |g x| ≤ B`. Then
`(eHolderNorm r (fun x => f x * g x)).toReal` is bounded above by `A * (eHolderNorm r g).toReal +
(eHolderNorm r f).toReal * B`. -/
theorem toReal_eHolderNorm_mul_le {f g : X → ℝ} (hf : MemHolder r f) (hg : MemHolder r g)
    {A B : ℝ} (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |g x| ≤ B) [Nonempty X] :
    (eHolderNorm r (fun x => f x * g x)).toReal
      ≤ A * (eHolderNorm r g).toReal + (eHolderNorm r f).toReal * B := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  exact toReal_eHolderNorm_le (by positivity) (dist_mul_le hf hg hA hB)

/-- Bounded Lipschitz functions are `r`-Hölder for `r ≤ 1`. -/
theorem dist_le_of_bdd_lip {f : X → ℝ} {M L : ℝ} (hM : ∀ x, |f x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (hr : r ≤ 1) (x y : X) :
    dist (f x) (f y) ≤ (2 * M + L) * dist x y ^ (r : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  rcases le_total (dist x y) 1 with h | h
  · have : dist x y ≤ dist x y ^ (r : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h r.coe_nonneg hr'
    calc dist (f x) (f y) ≤ L * dist x y := hL x y
      _ ≤ L * dist x y ^ (r : ℝ) := by gcongr
      _ ≤ (2 * M + L) * dist x y ^ (r : ℝ) := by
          gcongr; linarith
  · have h1 : 1 ≤ dist x y ^ (r : ℝ) := Real.one_le_rpow h r.coe_nonneg
    have : dist (f x) (f y) ≤ 2 * M := by
      rw [Real.dist_eq]
      have := hM x; have := hM y
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    nlinarith

/-- A bounded Lipschitz function is Hölder continuous at the indicated exponent. -/
theorem memHolder_of_bdd_lip {f : X → ℝ} {M L : ℝ} (hM : ∀ x, |f x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (hr : r ≤ 1) : MemHolder r f :=
  memHolder_of_dist_le (dist_le_of_bdd_lip hM hL0 hL hr)

end holder

section periodic

variable {d : ℕ}

/-- A continuous periodic function with zero mean vanishes somewhere. -/
theorem exists_eq_zero_of_integral_eq_zero {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hc : Continuous f) (h0 : ∫ x, f x ∂(vol (Fin (n + 1))) = 0) :
    ∃ x, f x = 0 := by
  have hint : Integrable f (vol (Fin (n + 1))) := integrable_vol_of_continuous hc
  by_cases hpos : ∃ a, 0 < f a
  · by_cases hneg : ∃ b, f b < 0
    · obtain ⟨a, ha⟩ := hpos
      obtain ⟨b, hb⟩ := hneg
      have := intermediate_value_univ b a hc ⟨hb.le, ha.le⟩
      obtain ⟨x, hx⟩ := this
      exact ⟨x, hx⟩
    · push Not at hneg
      by_contra hz
      push Not at hz
      have hsupp : Function.support f = univ := by
        ext x; simp [hz x]
      have := (integral_pos_iff_support_of_nonneg hneg hint).2 (by
        rw [hsupp]; simp)
      linarith
  · push Not at hpos
    by_contra hz
    push Not at hz
    have hsupp : Function.support (-f) = univ := by
      ext x; simp [hz x]
    have := (integral_pos_iff_support_of_nonneg (fun x => by simpa using hpos x) hint.neg).2 (by
      rw [hsupp]; simp)
    simp only [Pi.neg_apply, integral_neg] at this
    linarith

/-- Every point is within sup-distance `1` of a lattice translate of a given point. -/
theorem exists_latticePt_dist_le (x x₀ : Fin d → ℝ) :
    ∃ m : Fin d → ℤ, dist x (x₀ + latticePt m) ≤ 1 := by
  refine ⟨floor (x - x₀), ?_⟩
  have hx : x - (x₀ + latticePt (floor (x - x₀))) = fract (x - x₀) := by
    rw [← sub_fract (x - x₀)]; abel
  rw [dist_eq_norm, hx]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [fract_apply, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

/-- A periodic function vanishing somewhere and satisfying a local Hölder-type bound is bounded. -/
theorem abs_le_of_local {g : (Fin d → ℝ) → ℝ} (hg : IsPeriodic g) {x₀ : Fin d → ℝ}
    (h0 : g x₀ = 0) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (h : ∀ x y, dist x y ≤ 1 → dist (g x) (g y) ≤ K * dist x y ^ s) (x : Fin d → ℝ) :
    |g x| ≤ K := by
  obtain ⟨m, hm⟩ := exists_latticePt_dist_le x x₀
  have hz : g (x₀ + latticePt m) = 0 := by rw [add_comm, hg.latticePt_add, h0]
  have := h x _ hm
  rw [hz, Real.dist_eq, sub_zero] at this
  refine this.trans ?_
  calc K * dist x (x₀ + latticePt m) ^ s ≤ K * 1 := by
        gcongr; exact Real.rpow_le_one dist_nonneg hm hs
    _ = K := mul_one K

/-- Local-to-global Hölder bound for periodic functions vanishing somewhere. -/
theorem dist_le_of_local {g : (Fin d → ℝ) → ℝ} (hg : IsPeriodic g) {x₀ : Fin d → ℝ}
    (h0 : g x₀ = 0) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (h : ∀ x y, dist x y ≤ 1 → dist (g x) (g y) ≤ K * dist x y ^ s) (x y : Fin d → ℝ) :
    dist (g x) (g y) ≤ 2 * K * dist x y ^ s := by
  rcases le_total (dist x y) 1 with hxy | hxy
  · have := h x y hxy
    have : 0 ≤ K * dist x y ^ s := by positivity
    linarith
  · have h1 : 1 ≤ dist x y ^ s := Real.one_le_rpow hxy hs
    have hx := abs_le_of_local hg h0 hK hs h x
    have hy := abs_le_of_local hg h0 hK hs h y
    rw [Real.dist_eq]
    calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ 2 * K * 1 := by linarith
      _ ≤ 2 * K * dist x y ^ s := by gcongr

/-- `‖L‖ ≤ Σⱼ |L eⱼ|` for linear forms on `Fin d → ℝ` with the sup norm. -/
theorem norm_le_sum_single (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ j, |L (Pi.single j 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin d → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  gcongr
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm v j

/-- Lipschitz bound through bounds on the partial derivatives. -/
theorem dist_le_of_pd_le {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) {B : Fin d → ℝ}
    (hB : ∀ j x, |pd j g x| ≤ B j) (x y : Fin d → ℝ) :
    dist (g x) (g y) ≤ (∑ j, B j) * dist x y := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := univ) (x := y) (y := x)
    (C := ∑ j, B j) (fun z _ => hg z)
    (fun z _ => (norm_le_sum_single _).trans (Finset.sum_le_sum fun j _ => hB j z))
    (mem_univ _) (mem_univ _)
  rwa [dist_eq_norm, dist_eq_norm]

/-- A Lipschitz periodic function with large value at `x` has large `L²` norm. -/
theorem sq_mul_le_integral_sq {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} (hg : IsPeriodic g)
    (hc : Continuous g) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ y z, dist (g y) (g z) ≤ L * dist y z) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (x : Fin (n + 1) → ℝ) (hx : r * L ≤ |g x|) :
    (|g x| - r * L) ^ 2 * (2 * r) ^ (n + 1) ≤ ∫ y, g y ^ 2 ∂(vol (Fin (n + 1))) := by
  set a := |g x| - r * L with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  set c : Fin (n + 1) → ℝ := x - fun _ => r with hc_def
  set p : Fin (n + 1) → ℝ := fun _ => r with hp
  have hg2 : IsPeriodic fun y => g y ^ 2 := hg.comp' (· ^ 2)
  have hcont : Continuous fun y => g (c + y) ^ 2 := (hc.comp (continuous_const.add continuous_id)).pow 2
  have hball : Metric.ball p r ⊆ cube (Fin (n + 1)) := by
    intro y hy
    rw [mem_cube_iff]
    intro i
    have := (Metric.mem_ball.1 hy)
    have hi : dist (y i) (p i) < r := (dist_le_pi_dist y p i).trans_lt this
    rw [Real.dist_eq, abs_lt] at hi
    simp only [hp] at hi
    constructor <;> linarith
  have h1 : ∫ y, g y ^ 2 ∂(vol (Fin (n + 1))) = ∫ y in cube (Fin (n + 1)), g (c + y) ^ 2 :=
    (setIntegral_cube_add_left hg2 c).symm
  have h2 : ∫ y in Metric.ball p r, g (c + y) ^ 2 ≤ ∫ y in cube (Fin (n + 1)), g (c + y) ^ 2 :=
    setIntegral_mono_set (integrableOn_cube_of_continuous hcont)
      (Eventually.of_forall fun y => sq_nonneg _) (Filter.Eventually.of_forall hball)
  have h3 : ∫ y in Metric.ball p r, a ^ 2 ≤ ∫ y in Metric.ball p r, g (c + y) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      ((integrableOn_cube_of_continuous hcont).mono_set hball) Metric.isOpen_ball.measurableSet
      fun y hy => ?_
    have hd : dist (c + y) x < r := by
      have : c + y - x = y - p := by
        simp only [hc_def, hp]; abel
      rw [dist_eq_norm, this, ← dist_eq_norm]; exact Metric.mem_ball.1 hy
    have hgy : a ≤ |g (c + y)| := by
      have := hL (c + y) x
      rw [Real.dist_eq] at this
      have h4 : |g x| ≤ |g (c + y)| + |g (c + y) - g x| := by
        calc |g x| = |g (c + y) - (g (c + y) - g x)| := by ring_nf
          _ ≤ |g (c + y)| + |g (c + y) - g x| := abs_sub _ _
      have h5 : L * dist (c + y) x ≤ L * r := mul_le_mul_of_nonneg_left hd.le hL0
      rw [ha]; nlinarith
    calc a ^ 2 ≤ |g (c + y)| ^ 2 := pow_le_pow_left₀ ha0 hgy 2
      _ = g (c + y) ^ 2 := sq_abs _
  have h4 : ∫ y in Metric.ball p r, a ^ 2 = a ^ 2 * (2 * r) ^ (n + 1) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_pi_ball p hr0,
      ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  linarith

/-- If `f` is smooth, then `f` is continuously differentiable. -/
theorem contDiff_one_of_smooth {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)

/-- If `f` is smooth, then `f` is twice continuously differentiable. -/
theorem contDiff_two_of_smooth {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 le_top)

/-- `∫ (∂ᵢu)² ≤ ‖u‖₀ ‖Δu‖₀` for smooth periodic `u` (integration by parts). -/
theorem integral_pd_sq_le {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) (i : Fin (n + 1)) :
    ∫ x, pd i u x ^ 2 ∂(vol (Fin (n + 1))) ≤ supNorm u * supNorm (lap u) := by
  have hparts : ∫ x, u x * lap u x ∂(vol (Fin (n + 1)))
      = - ∫ x, ∑ j, pd j u x * pd j u x ∂(vol (Fin (n + 1))) :=
    Torus.integral_mul_lap (contDiff_two_of_smooth hu) (contDiff_one_of_smooth hu) hp hp
  have hlapc : Continuous (lap u) := (Schauder.contDiff_lap hu).continuous
  have hlapp : IsPeriodic (lap u) := Schauder.IsPeriodic.lap hp
  have hpdc : ∀ j, Continuous (pd j u) := fun j => (contDiff_pd_smooth hu j).continuous
  have hbound : |∫ x, u x * lap u x ∂(vol (Fin (n + 1)))| ≤ supNorm u * supNorm (lap u) := by
    have := norm_integral_le_of_norm_le_const (μ := vol (Fin (n + 1)))
      (f := fun x => u x * lap u x) (C := supNorm u * supNorm (lap u))
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (hp.norm_le_supNorm hu.continuous x) (hlapp.norm_le_supNorm hlapc x)
          (norm_nonneg _) (supNorm_nonneg _))
    simpa using this
  have hmono : ∫ x, pd i u x ^ 2 ∂(vol (Fin (n + 1)))
      ≤ ∫ x, ∑ j, pd j u x * pd j u x ∂(vol (Fin (n + 1))) := by
    refine integral_mono (integrable_vol_of_continuous ((hpdc i).pow 2))
      (integrable_vol_of_continuous (continuous_finsetSum _ fun j _ => (hpdc j).mul (hpdc j)))
      fun x => ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => pd j u x * pd j u x)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have := neg_abs_le (∫ x, u x * lap u x ∂(vol (Fin (n + 1))))
  linarith

/-- **Lower-order bound**: for zero-mean smooth periodic `u` and `r ∈ (0, 1/2]`,
`‖u‖₀ ≤ 2(n+1) r Σᵢⱼ ‖∂ⱼ∂ᵢu‖₀ + (n+1)² (2r)^{-(n+1)} ‖Δu‖₀`. -/
theorem supNorm_le_of_zero_mean {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) (h0 : ∫ x, u x ∂(vol (Fin (n + 1))) = 0) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 2) :
    supNorm u ≤ 2 * (n + 1) * r * (∑ i, ∑ j, supNorm (pd j (pd i u)))
      + (n + 1) ^ 2 * ((2 * r) ^ (n + 1))⁻¹ * supNorm (lap u) := by
  set d' : ℝ := n + 1 with hd'
  have hd0 : 0 < d' := by positivity
  set a := supNorm u with ha
  set b := supNorm (lap u) with hb
  set L := ∑ i, ∑ j, supNorm (pd j (pd i u)) with hL
  set P : ℝ := (2 * r) ^ (n + 1) with hP
  have hP0 : 0 < P := by positivity
  set q := P⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hP0
  have ha0 : 0 ≤ a := supNorm_nonneg _
  have hb0 : 0 ≤ b := supNorm_nonneg _
  have hpdp : ∀ i, IsPeriodic (pd i u) := fun i => hp.pd i
  have hpdc : ∀ i, Continuous (pd i u) := fun i => (contDiff_pd_smooth hu i).continuous
  have hLi : ∀ i, ∀ y z, dist (pd i u y) (pd i u z)
      ≤ (∑ j, supNorm (pd j (pd i u))) * dist y z := fun i =>
    dist_le_of_pd_le ((contDiff_pd_smooth hu i).differentiable (by simp)) fun j x => by
      rw [← Real.norm_eq_abs]
      exact ((hpdp i).pd j).norm_le_supNorm (contDiff_pd_smooth (contDiff_pd_smooth hu i) j).continuous x
  have hLiL : ∀ i, (∑ j, supNorm (pd j (pd i u))) ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, supNorm (pd j (pd i u)))
      (fun i _ => Finset.sum_nonneg fun j _ => supNorm_nonneg _) (Finset.mem_univ i)
  have hLi0 : ∀ i, 0 ≤ ∑ j, supNorm (pd j (pd i u)) := fun i =>
    Finset.sum_nonneg fun j _ => supNorm_nonneg _
  set T := a / (2 * d') + d' * q * b / 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hTsq : T ^ 2 = (a / (2 * d') - d' * q * b / 2) ^ 2 + q * a * b := by
    rw [hT]; field_simp; ring
  have hpt : ∀ i x, |pd i u x| ≤ r * L + T := by
    intro i x
    by_cases hx : r * (∑ j, supNorm (pd j (pd i u))) ≤ |pd i u x|
    · have h1 := sq_mul_le_integral_sq (hpdp i) (hpdc i) (hLi0 i) (hLi i) hr0 hr1 x hx
      have h2 := integral_pd_sq_le hu hp i
      set y := |pd i u x| - r * (∑ j, supNorm (pd j (pd i u)))
      have hy0 : 0 ≤ y := by linarith
      have h3 : y ^ 2 ≤ q * a * b := by
        have : y ^ 2 * P ≤ a * b := h1.trans h2
        rw [hq, ← le_div_iff₀ hP0] at *
        calc y ^ 2 ≤ a * b / P := this
          _ = P⁻¹ * a * b := by ring
      have h4 : y ≤ T := by
        have : y ^ 2 ≤ T ^ 2 := by rw [hTsq]; nlinarith [sq_nonneg (a / (2 * d') - d' * q * b / 2)]
        exact (pow_le_pow_iff_left₀ hy0 hT0 two_ne_zero).1 this
      have := hLiL i
      have : r * (∑ j, supNorm (pd j (pd i u))) ≤ r * L := mul_le_mul_of_nonneg_left this hr0.le
      linarith
    · push Not at hx
      have := hLiL i
      have : r * (∑ j, supNorm (pd j (pd i u))) ≤ r * L := mul_le_mul_of_nonneg_left this hr0.le
      linarith
  have hsup : ∀ i, supNorm (pd i u) ≤ r * L + T := fun i =>
    supNorm_le (by have := hpt i 0; linarith [abs_nonneg (pd i u 0)]) fun x => by
      rw [Real.norm_eq_abs]; exact hpt i x
  obtain ⟨x₀, hx₀⟩ := exists_eq_zero_of_integral_eq_zero hu.continuous h0
  have hlipu : ∀ y z, dist y z ≤ 1 → dist (u y) (u z) ≤ (∑ i, supNorm (pd i u)) * dist y z ^ (1 : ℝ) :=
    fun y z _ => by
      rw [Real.rpow_one]
      exact dist_le_of_pd_le (hu.differentiable (by simp)) (fun j x => by
        rw [← Real.norm_eq_abs]; exact (hpdp j).norm_le_supNorm (hpdc j) x) y z
  have hau : a ≤ ∑ i, supNorm (pd i u) :=
    supNorm_le (Finset.sum_nonneg fun i _ => supNorm_nonneg _) fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le_of_local hp hx₀ (Finset.sum_nonneg fun i _ => supNorm_nonneg _) zero_le_one
        hlipu x
  have hsum : ∑ i : Fin (n + 1), supNorm (pd i u) ≤ d' * (r * L + T) := by
    calc ∑ i : Fin (n + 1), supNorm (pd i u) ≤ ∑ _i : Fin (n + 1), (r * L + T) :=
          Finset.sum_le_sum fun i _ => hsup i
      _ = d' * (r * L + T) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd']; push_cast
          ring
  have hkey : d' * (r * L + T) = d' * r * L + a / 2 + d' ^ 2 * q * b / 2 := by
    rw [hT]; field_simp; ring
  linarith

end periodic

end PeriodicAux

end Schauder
