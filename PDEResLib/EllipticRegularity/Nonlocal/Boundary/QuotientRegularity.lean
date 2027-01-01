import PDEResLib.EllipticRegularity.Nonlocal.Boundary.QuotientDecay

/-!
# Hölder continuity of `u/dist^s` up to the boundary
 For the Dirichlet problem `L u = f` in `Ω`, `u = 0` outside `Ω`, with an operator of order `2 s`
with a homogeneous kernel and a bounded right-hand side, the quotient `u/dist(·, Ωᶜ)^s` is Hölder
continuous in `Ω` with a uniform constant, and so extends to a Hölder continuous function on the
closure. This replaces the regularity of the normal derivative for equations of second order. The
domain is assumed to have interior and exterior balls of a fixed radius, as `C^{1,1}` domains have.

## Main results

* `exists_holder_quotient_of_growth`: the estimate for solutions with `|u| ≤ D dist^s` and the
  Hölder constant `D` of order `s`.
* `exists_holder_quotient_dirichlet`: the estimate for the Dirichlet problem.

## References

* X. Ros-Oton, J. Serra, *The Dirichlet problem for the fractional Laplacian: regularity up to the
  boundary*, J. Math. Pures Appl. 101 (2014).
* X. Ros-Oton, J. Serra, *Regularity theory for general stable operators*, J. Differential Equations
  260 (2016).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s lam Lam : ℝ}

/-- Differences of quotients at nearby points in terms of the distance to the boundary. -/
private theorem abs_div_sub_div_le {D a b p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : |a - b| ≤ D * t) (hb : |b| ≤ D * q) (hpq : |p - q| ≤ t) (hD : 0 ≤ D) :
    |a / p - b / q| ≤ 2 * D * (t / p) := by
  have e : a / p - b / q = (a - b) / p + b / q * ((q - p) / p) := by
    field_simp
    ring
  have h1 : |(a - b) / p| ≤ D * t / p := by
    rw [abs_div, abs_of_pos hp]
    gcongr
  have h2 : |b / q| ≤ D := by rwa [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have h3 : |(q - p) / p| ≤ t / p := by
    rw [abs_div, abs_of_pos hp, abs_sub_comm]
    gcongr
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h4 := mul_le_mul h2 h3 (abs_nonneg _) hD
  calc _ ≤ D * t / p + D * (t / p) := add_le_add h1 h4
    _ = _ := by ring

/-- **Hölder continuity of the quotient `u/dist^s`** for solutions of `L u = f` in `Ω` with
`|f| ≤ D`, `|u| ≤ D dist(·, Ωᶜ)^s` and `|u(x) − u(y)| ≤ D |x − y|^s`. The set `Ω` may be unbounded.
-/
theorem exists_holder_quotient_of_growth (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {r : ℝ} (hr : 0 < r) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (k : E → ℝ) (Ω : Set E) (f u : E → ℝ) (D : ℝ),
      IsStableKernel (2 * s) lam Lam k → IsOpen Ω → (Ωᶜ : Set E).Nonempty →
      HasUniformInteriorBalls r Ω → HasUniformExteriorBalls r Ω → 0 < D → Continuous u →
      ContinuousOn f Ω → IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω u →
      (∀ x ∈ Ω, |f x| ≤ D) → (∀ z, |u z| ≤ D * infDist z Ωᶜ ^ s) →
      (∀ x y, |u x - u y| ≤ D * ‖x - y‖ ^ s) → ∀ x ∈ Ω, ∀ y ∈ Ω,
        |u x / infDist x Ωᶜ ^ s - u y / infDist y Ωᶜ ^ s| ≤ C * D * ‖x - y‖ ^ α := by
  obtain ⟨γ, hγ, hγs, hdecay⟩ := exists_quotient_decay (d := d) hd hs hs1 hl hlL
  obtain ⟨R₀, hR₀, hdec⟩ := hdecay r hr
  have hR₀γ : 0 < (4 / R₀) ^ γ := by positivity
  set K := 4 * (4 / R₀) ^ γ + 2 * (1 / R₀) ^ γ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨γ / 2, 3 * K + 2, by positivity, by linarith, by positivity,
    fun k Ω f u D hk hΩ hne hint hext hD hu hfc hsol hfD huD huH x hx y hy ↦ ?_⟩
  have hδpos : ∀ z ∈ Ω, 0 < infDist z Ωᶜ := fun z hz ↦
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h ↦ h hz
  have hWD : ∀ z ∈ Ω, |u z / infDist z Ωᶜ ^ s| ≤ D := fun z hz ↦ by
    have h1 : 0 < infDist z Ωᶜ ^ s := Real.rpow_pos_of_pos (hδpos z hz) s
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    exact huD z
  -- the oscillation in balls centred at the boundary
  have hball : ∀ b ∈ frontier Ω, ∀ T : ℝ, 0 < T → ∀ x ∈ Ω, ∀ y ∈ Ω, dist x b < T → dist y b < T →
      |u x / infDist x Ωᶜ ^ s - u y / infDist y Ωᶜ ^ s| ≤ K * D * T ^ γ :=
    fun b hb T hT x hx y hy hxT hyT ↦ by
    have hsplit : K * D * T ^ γ = 4 * D * (4 * T / R₀) ^ γ + 2 * D * (T / R₀) ^ γ := by
      rw [show 4 * T / R₀ = 4 / R₀ * T by ring, show T / R₀ = 1 / R₀ * T by ring,
        Real.mul_rpow (by positivity) hT.le, Real.mul_rpow (by positivity) hT.le, hK]
      ring
    rcases lt_or_ge T R₀ with h | h
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hT hR₀)
        ((div_le_one hR₀).2 h.le) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      obtain ⟨a, ha⟩ := hdec k Ω f u b D hk hΩ hint hext hb hD hu hfc hsol hfD huD n
      have hTn : T ≤ R₀ * (1 / 4) ^ n := by rwa [div_le_iff₀' hR₀] at hn2
      have hpt : ∀ z ∈ Ω, dist z b < T →
          |u z / infDist z Ωᶜ ^ s - a| ≤ 2 * D * ((1 / 4 : ℝ) ^ n) ^ γ := fun z hz hzT ↦ by
        have h1 : 0 < infDist z Ωᶜ ^ s := Real.rpow_pos_of_pos (hδpos z hz) s
        rw [div_sub' h1.ne', abs_div, abs_of_pos h1, div_le_iff₀ h1, mul_comm _ a]
        exact ha z (mem_ball.2 (hzT.trans_le hTn))
      have h2 : ((1 / 4 : ℝ) ^ n) ^ γ ≤ (4 * T / R₀) ^ γ := by
        refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
        rw [pow_succ] at hn1
        rw [mul_div_assoc]
        linarith
      have h3 := abs_sub_le (u x / infDist x Ωᶜ ^ s) a (u y / infDist y Ωᶜ ^ s)
      rw [abs_sub_comm a] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * D)
      have h5 : 0 ≤ 2 * D * (T / R₀) ^ γ := by positivity
      rw [hsplit]
      linarith [hpt x hx hxT, hpt y hy hyT]
    · have h1 : 1 ≤ (T / R₀) ^ γ := Real.one_le_rpow ((one_le_div hR₀).2 h) hγ.le
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * D)
      have h3 : 0 ≤ 4 * D * (4 * T / R₀) ^ γ := by positivity
      rw [hsplit]
      linarith [abs_sub (u x / infDist x Ωᶜ ^ s) (u y / infDist y Ωᶜ ^ s), hWD x hx, hWD y hy]
  set t := ‖x - y‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  rcases ht0.eq_or_lt with h0 | htpos
  · rw [sub_eq_zero.1 (norm_eq_zero.1 h0.symm), sub_self, abs_zero]
    positivity
  have hKD : 0 < K * D := by positivity
  have htγ : 0 < t ^ (γ / 2) := by positivity
  rcases le_or_gt 1 t with h1 | h1
  · -- large distances
    have h2 : 1 ≤ t ^ (γ / 2) := Real.one_le_rpow h1 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * D)
    have h4 : 0 ≤ 3 * K * D * t ^ (γ / 2) := by positivity
    linarith [abs_sub (u x / infDist x Ωᶜ ^ s) (u y / infDist y Ωᶜ ^ s), hWD x hx, hWD y hy]
  have hsq : (t ^ (1 / 2 : ℝ)) ^ γ = t ^ (γ / 2) := by
    rw [← Real.rpow_mul ht0]
    congr 1
    ring
  have ht2 : t ≤ t ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge htpos h1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  set ρ := infDist x Ωᶜ with hρ
  have hρ0 : 0 < ρ := hδpos x hx
  rcases le_or_gt ρ (t ^ (1 / 2 : ℝ)) with h2 | h2
  · -- points close to the boundary
    obtain ⟨b, hb, hxb⟩ := exists_mem_frontier_infDist_compl_eq hΩ hx hne
    have h3 : dist y b ≤ t + ρ := by
      have := dist_triangle y x b
      rwa [dist_comm y x, dist_eq_norm x y, ← hxb] at this
    have h4 := hball b hb (3 * t ^ (1 / 2 : ℝ)) (by positivity) x hx y hy (by rw [← hxb]; linarith)
      (by linarith)
    have h5 : (3 * t ^ (1 / 2 : ℝ)) ^ γ ≤ 3 * t ^ (γ / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), hsq]
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : γ ≤ 1)
      rw [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this htγ.le
    have h6 := mul_le_mul_of_nonneg_left h5 hKD.le
    have h7 : 0 ≤ 2 * D * t ^ (γ / 2) := by positivity
    linarith
  · -- points away from the boundary, compared with their distance
    have hp : 0 < ρ ^ s := by positivity
    have hq : 0 < infDist y Ωᶜ ^ s := Real.rpow_pos_of_pos (hδpos y hy) s
    have hpq : |ρ ^ s - infDist y Ωᶜ ^ s| ≤ t ^ s := by
      have h3 : |ρ - infDist y Ωᶜ| ≤ t := by
        have := (lipschitz_infDist_pt (Ωᶜ : Set E)).dist_le_mul x y
        rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
      have h4 := abs_le.1 h3
      have hd0 : 0 ≤ infDist y Ωᶜ := infDist_nonneg
      have h5 : ρ ^ s ≤ infDist y Ωᶜ ^ s + t ^ s :=
        (Real.rpow_le_rpow hρ0.le (by linarith) hs.le).trans
          (Real.rpow_add_le_add_rpow hd0 ht0 hs.le hs1.le)
      have h6 : infDist y Ωᶜ ^ s ≤ ρ ^ s + t ^ s :=
        (Real.rpow_le_rpow hd0 (by linarith) hs.le).trans
          (Real.rpow_add_le_add_rpow hρ0.le ht0 hs.le hs1.le)
      rw [abs_le]
      constructor <;> linarith
    have h3 := abs_div_sub_div_le hp hq (huH x y) (huD y) hpq hD.le
    refine h3.trans ?_
    have h4 : t ^ s / ρ ^ s ≤ t ^ (γ / 2) := by
      have a1 : (t ^ (1 / 2 : ℝ)) ^ s ≤ ρ ^ s := Real.rpow_le_rpow (by positivity) h2.le hs.le
      rw [← Real.rpow_mul ht0] at a1
      rw [div_le_iff₀ hp]
      calc t ^ s = t ^ (s / 2) * t ^ (1 / 2 * s) := by
            rw [← Real.rpow_add htpos]
            congr 1
            ring
        _ ≤ t ^ (γ / 2) * ρ ^ s := mul_le_mul
            (Real.rpow_le_rpow_of_exponent_ge htpos h1.le (by linarith)) a1 (by positivity) htγ.le
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * D)
    have h6 : 0 ≤ 3 * K * D * t ^ (γ / 2) := by positivity
    linarith

/-- **Boundary regularity for the Dirichlet problem.** Let `Ω ⊆ B_R(a)` be open with interior and
exterior balls of radius `r`, and let `u` be a continuous viscosity solution of `L u = f` in `Ω`,
`u = 0` outside `Ω`, where `|f| ≤ F` and `L` has a homogeneous kernel of order `2 s`. Then
`u/dist(·, Ωᶜ)^s` is Hölder continuous in `Ω`: its Hölder constant is at most `C F`, with `C` and
the exponent depending only on `d`, `s`, `λ`, `Λ`, `r`, `R`. -/
theorem exists_holder_quotient_dirichlet (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (a : E) (Ω : Set E) (k f u : E → ℝ) (F : ℝ), 0 ≤ F →
      IsOpen Ω → Ω ⊆ ball a R → HasUniformInteriorBalls r Ω → HasUniformExteriorBalls r Ω →
      IsStableKernel (2 * s) lam Lam k → Continuous u → ContinuousOn f Ω →
      IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω u →
      (∀ x ∈ Ω, |f x| ≤ F) → (∀ x ∉ Ω, u x = 0) → ∀ x ∈ Ω, ∀ y ∈ Ω,
        |u x / infDist x Ωᶜ ^ s - u y / infDist y Ωᶜ ^ s| ≤ C * F * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hglob⟩ := exists_holder_dirichlet (d := d) hd hs hs1 hl hlL hr hR
  obtain ⟨α, C, hα, hα1, hC, hquot⟩ :=
    exists_holder_quotient_of_growth (d := d) hd hs hs1 hl hlL hr
  refine ⟨α, C * (C₀ + 1), hα, hα1, by positivity,
    fun a Ω k f u F hF hΩ hΩR hint hext hk hu hfc hsol hfF hout x hx y hy ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hglob a Ω k f u F hF hΩ hΩR hext hk hu hfc hsol hfF hout
  rcases hF.eq_or_lt with rfl | hF0
  · have hz : ∀ z, u z = 0 := fun z ↦ abs_nonpos_iff.1 (by simpa using h1 z)
    simp [hz]
  have hne : (Ωᶜ : Set E).Nonempty := by
    have := nontrivial_euclidean hd
    by_contra! h
    exact NormedSpace.unbounded_univ ℝ E
      (isBounded_ball.subset ((compl_empty_iff.1 h).symm.subset.trans hΩR))
  have hDF : C₀ * F ≤ (C₀ + 1) * F := by linarith
  have h3 := hquot k Ω f u ((C₀ + 1) * F) hk hΩ hne hint hext (by positivity) hu hfc hsol
    (fun x hx ↦ (hfF x hx).trans (by linarith [mul_pos hC₀ hF0]))
    (fun z ↦ (h1 z).trans (mul_le_mul_of_nonneg_right hDF (Real.rpow_nonneg infDist_nonneg s)))
    (fun x y ↦ (h2 x y).trans (mul_le_mul_of_nonneg_right hDF (by positivity))) x hx y hy
  rwa [← mul_assoc] at h3

end EllipticRegularity
