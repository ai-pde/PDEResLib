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

/-- The bound of `u − a φ` by a multiple of `φ` as a bound of the quotient. -/
private theorem abs_div_sub_le {a u φ M : ℝ} (hφ : 0 < φ) (h : |u - a * φ| ≤ M * φ) :
    |u / φ - a| ≤ M := by
  rwa [div_sub' hφ.ne', abs_div, abs_of_pos hφ, div_le_iff₀ hφ, mul_comm φ]

/-- Differences of quotients at nearby points in terms of the distance to the boundary. -/
private theorem abs_div_sub_div_le {D a b p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : |a - b| ≤ D * t) (hb : |b| ≤ D * q) (hpq : |p - q| ≤ t) (hD : 0 ≤ D) :
    |a / p - b / q| ≤ 2 * D * (t / p) := by
  have e : a / p - b / q = (a - b) / p + b / q * ((q - p) / p) := by
    field_simp
    ring
  have h2 : |b / q| ≤ D := by rwa [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_div _ p, abs_of_pos hp, abs_sub_comm q]
  calc _ ≤ D * t / p + D * (t / p) := by gcongr
    _ = _ := by ring

/-- **The oscillation of the quotient** in balls around a boundary point, from the decay at
geometric scales. -/
private theorem abs_div_sub_div_le_of_decay {u φ : E → ℝ} {Ω : Set E} {b : E} {D R₀ γ : ℝ}
    (hD : 0 < D) (hR₀ : 0 < R₀) (hγ : 0 ≤ γ) (hφ : ∀ z ∈ Ω, 0 < φ z) (hu : ∀ z, |u z| ≤ D * φ z)
    (hdec : ∀ n : ℕ, ∃ a : ℝ, ∀ z ∈ ball b (R₀ * (1 / 4) ^ n),
      |u z - a * φ z| ≤ 2 * D * ((1 / 4 : ℝ) ^ n) ^ γ * φ z) {T : ℝ} (hT : 0 < T) {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hxT : dist x b < T) (hyT : dist y b < T) :
    |u x / φ x - u y / φ y| ≤ (4 * (4 / R₀) ^ γ + 2 * (1 / R₀) ^ γ) * D * T ^ γ := by
  have hsplit : (4 * (4 / R₀) ^ γ + 2 * (1 / R₀) ^ γ) * D * T ^ γ =
      4 * D * (4 * T / R₀) ^ γ + 2 * D * (T / R₀) ^ γ := by
    rw [show 4 * T / R₀ = 4 / R₀ * T by ring, show T / R₀ = 1 / R₀ * T by ring,
      Real.mul_rpow (by positivity) hT.le, Real.mul_rpow (by positivity) hT.le]
    ring
  rw [hsplit]
  rcases lt_or_ge T R₀ with h | h
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hT hR₀)
      ((div_le_one hR₀).2 h.le) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    obtain ⟨a, ha⟩ := hdec n
    have hpt (z : E) (hz : z ∈ Ω) (hzT : dist z b < T) :
        |u z / φ z - a| ≤ 2 * D * ((1 / 4 : ℝ) ^ n) ^ γ :=
      abs_div_sub_le (hφ z hz) (ha z (mem_ball.2 (hzT.trans_le ((div_le_iff₀' hR₀).1 hn2))))
    have h2 : ((1 / 4 : ℝ) ^ n) ^ γ ≤ (4 * T / R₀) ^ γ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hγ
      rw [pow_succ] at hn1
      rw [mul_div_assoc]
      linarith
    have h3 := abs_sub_le (u x / φ x) a (u y / φ y)
    rw [abs_sub_comm a] at h3
    linarith [hpt x hx hxT, hpt y hy hyT, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * D),
      (by positivity : 0 ≤ 2 * D * (T / R₀) ^ γ)]
  · have hW (z : E) (hz : z ∈ Ω) : |u z / φ z| ≤ D := by
      simpa using abs_div_sub_le (a := 0) (hφ z hz) (by simpa using hu z)
    linarith [abs_sub (u x / φ x) (u y / φ y), hW x hx, hW y hy,
      mul_le_mul_of_nonneg_left (Real.one_le_rpow ((one_le_div hR₀).2 h) hγ)
        (by positivity : 0 ≤ 2 * D), (by positivity : 0 ≤ 4 * D * (4 * T / R₀) ^ γ)]

/-- Powers with exponent at most one are Hölder continuous. -/
private theorem abs_rpow_sub_rpow_le_rpow {p q t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (h : |p - q| ≤ t) : |p ^ s - q ^ s| ≤ t ^ s := by
  have key {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ≤ q + t) (ht : 0 ≤ t) :
      p ^ s - q ^ s ≤ t ^ s :=
    sub_le_iff_le_add'.2
      ((Real.rpow_le_rpow hp h hs).trans (Real.rpow_add_le_add_rpow hq ht hs hs1))
  have ht := (abs_nonneg _).trans h
  have h1 := abs_le.1 h
  exact abs_sub_le_iff.2 ⟨key hp hq (by linarith) ht, key hq hp (by linarith) ht⟩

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
  set K := 4 * (4 / R₀) ^ γ + 2 * (1 / R₀) ^ γ
  have hK0 : 0 < K := by positivity
  refine ⟨γ / 2, 3 * K + 2, by positivity, by linarith, by positivity,
    fun k Ω f u D hk hΩ hne hint hext hD hu hfc hsol hfD huD huH x hx y hy ↦ ?_⟩
  have hδpos (z : E) (hz : z ∈ Ω) : 0 < infDist z Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h ↦ h hz
  have hφ (z : E) (hz : z ∈ Ω) : 0 < infDist z Ωᶜ ^ s := Real.rpow_pos_of_pos (hδpos z hz) s
  set t := ‖x - y‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  rcases ht0.eq_or_lt with h0 | htpos
  · rw [sub_eq_zero.1 (norm_eq_zero.1 h0.symm), sub_self, abs_zero]
    positivity
  rw [show (3 * K + 2) * D * t ^ (γ / 2) = K * D * (3 * t ^ (γ / 2)) + 2 * D * t ^ (γ / 2) by ring]
  have h2D : 0 ≤ 2 * D * t ^ (γ / 2) := by positivity
  have hKD : 0 ≤ K * D * (3 * t ^ (γ / 2)) := by positivity
  rcases le_or_gt 1 t with h1 | h1
  · -- large distances
    have hW (z : E) (hz : z ∈ Ω) : |u z / infDist z Ωᶜ ^ s| ≤ D := by
      simpa using abs_div_sub_le (a := 0) (hφ z hz) (by simpa using huD z)
    linarith [abs_sub (u x / infDist x Ωᶜ ^ s) (u y / infDist y Ωᶜ ^ s), hW x hx, hW y hy,
      mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 (by positivity) : 1 ≤ t ^ (γ / 2))
        (by positivity : 0 ≤ 2 * D)]
  have ht2 : t ≤ t ^ (1 / 2 : ℝ) := Real.self_le_rpow_of_le_one htpos.le h1.le (by norm_num)
  rcases le_or_gt (infDist x Ωᶜ) (t ^ (1 / 2 : ℝ)) with h2 | h2
  · -- points close to the boundary
    obtain ⟨b, hb, hxb⟩ := exists_mem_frontier_infDist_compl_eq hΩ hx hne
    have h3 := dist_triangle y x b
    rw [dist_comm y x, dist_eq_norm x y, ← hxb, ← ht] at h3
    refine (abs_div_sub_div_le_of_decay hD hR₀ hγ.le hφ huD (hdec k Ω f u b D hk hΩ hint hext hb hD
      hu hfc hsol hfD huD) (by positivity : 0 < 3 * t ^ (1 / 2 : ℝ)) hx hy
      (by rw [← hxb]; linarith) (by linarith)).trans ((mul_le_mul_of_nonneg_left ?_
        (by positivity)).trans (le_add_of_nonneg_right h2D))
    refine (mul_rpow_le_mul_rpow (by norm_num) (by positivity) (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul ht0, one_div_mul_eq_div]
  · -- points away from the boundary, compared with their distance
    have hpq : |infDist x Ωᶜ ^ s - infDist y Ωᶜ ^ s| ≤ t ^ s := by
      refine abs_rpow_sub_rpow_le_rpow hs.le hs1.le infDist_nonneg infDist_nonneg ?_
      simpa [Real.dist_eq, dist_eq_norm] using
        (lipschitz_infDist_pt (Ωᶜ : Set E)).dist_le_mul x y
    refine ((abs_div_sub_div_le (hφ x hx) (hφ y hy) (huH x y) (huD y) hpq hD.le).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans (le_add_of_nonneg_left hKD)
    have a1 := Real.rpow_le_rpow (by positivity) h2.le hs.le
    rw [← Real.rpow_mul ht0] at a1
    rw [div_le_iff₀ (hφ x hx)]
    calc t ^ s = t ^ (s / 2) * t ^ (1 / 2 * s) := by
          rw [← Real.rpow_add htpos]
          ring_nf
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge htpos h1.le (by linarith)) a1
          (by positivity) (by positivity)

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
  · have hz (z : E) : u z = 0 := abs_nonpos_iff.1 (by simpa using h1 z)
    simp [hz]
  obtain ⟨p, hp, -⟩ := exists_notMem_dist_eq hd hR.le hΩR
  have hDF : C₀ * F ≤ (C₀ + 1) * F := by linarith
  have h3 := hquot k Ω f u ((C₀ + 1) * F) hk hΩ ⟨p, hp⟩ hint hext (by positivity) hu hfc hsol
    (fun x hx ↦ (hfF x hx).trans (by linarith [mul_pos hC₀ hF0]))
    (fun z ↦ (h1 z).trans (mul_le_mul_of_nonneg_right hDF (Real.rpow_nonneg infDist_nonneg s)))
    (fun x y ↦ (h2 x y).trans (mul_le_mul_of_nonneg_right hDF (by positivity))) x hx y hy
  rwa [← mul_assoc] at h3

end EllipticRegularity
