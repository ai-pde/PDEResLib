import PDEResLib.EllipticRegularity.Nonlocal.Energy.LocalBound

/-!
# Fractional De Giorgi classes (`p = 2`)

Cozzi, *Regularity results and Harnack inequalities for minimizers and solutions of nonlocal
problems: a unified approach via fractional De Giorgi classes* (J. Funct. Anal. 2017), with the
Caccioppoli inequality of Di Castro–Kuusi–Palatucci (2014, 2016), for `p = 2` and order `2s`,
`0 < s < 1`, in `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`, the geometry of the tail engine).

For `w = (u − k)₊` and balls `B_ρ(x₀) ⊂ B_r(x₀) ⊆ Ω`:

  `[w]²_{H^s(B_ρ)} + ∫_{B_ρ} w(x) ∫_{ℝᵈ} (k − u)₊(y) |x − y|^{−d−2s} dy dx
     ≤ H ( r^{2(1−s)}/(r−ρ)² ∫_{B_r} w² + (r/(r−ρ))^{d+2s} r^{−2s} ∫_{B_r} w · Tail(w; x₀, r) )`

(`MemFDGPlus`; `MemFDGMinus` is the same for `−u`). Weak solutions of `L_K u = 0` with symmetric
measurable kernels comparable to `|x − y|^{−d−2s}` lie in these classes (Di Castro–Kuusi–Palatucci,
Thm 1.4) — that verification belongs to the papers.

* `ae_le_of_memFDGPlus` — **local boundedness with tail** (DKP 2016, Thm 1.1):
  `u ≤ δ Tail(u₊; x₀, r/2) + C δ^{−β} (⨍_{B_r} u₊²)^{1/2}` a.e. in `B_{r/2}`, `0 < δ ≤ 1`;
* `isScaleInvariantClass_fdgClass`, `measureToPointwiseTail_fdgClass` — the inputs of the tail
  engine (`Foundations/Tail/Tail.lean`);
* `exists_holder_fdgClass` — **Hölder continuity** (DKP 2016, Thm 1.2; Cozzi, Thm 6.4).

## Proofs

* Scale invariance: under `x = z + r y` the Gagliardo energy, the good term and both terms of the
  right-hand side scale by `r^{d−2s}` (`MemFDGPlus.comp_affine`); for `a > 0`,
  `(a u + b − k)₊ = a (u − (k − b)/a)₊` and both sides scale by `a²` (`MemFDGPlus.affine`).
* Local boundedness: rescale to `B_1(0)` and run the De Giorgi iteration of
  `Nonlocal/Energy/LocalBound.lean`, whose gain of integrability is the local fractional
  Faber–Krahn inequality (`Nonlocal/Energy/FaberKrahn.lean`); `β = d/(4s)`.
* Measure-to-pointwise: on `B_ρ` with `|B_1 ∖ B_ρ| ≤ μ₀|B_1|/2`, the good term at level `1 − η`
  bounds `|{u > 1 − η/2} ∩ B_ρ| ≲ η` (`volume_superlevel_le`); local boundedness of
  `(u − 1 + η/2)₊` on `B_{1/4}(x₀)`, `x₀ ∈ B_{1/2}`, with its tail controlled by the dyadic
  decomposition and recentring (`tail_pos_shift_le`), gives `u ≤ 1 − η/4` on `B_{1/8}(x₀)`;
  countably many such balls cover `B_{1/2}` (`ae_restrict_ball_of_forall`).

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016).
* M. Cozzi, *Regularity results and Harnack inequalities for minimizers and solutions of nonlocal
  problems: a unified approach via fractional De Giorgi classes*, J. Funct. Anal. 272 (2017).
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Gagliardo energy `∫_{B_ρ} ∫_{B_ρ} |w(x) − w(y)|² |x − y|^{−d−2s} dy dx` on a ball. -/
def gagliardoBall (s : ℝ) (w : E → ℝ) (x₀ : E) (ρ : ℝ) : ENNReal :=
  ∫⁻ x in ball x₀ ρ, ∫⁻ y in ball x₀ ρ,
    ENNReal.ofReal ((w x - w y) ^ 2 * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)))

/-- The "good" nonlocal term `∫_{B_ρ} (u − k)₊(x) ∫_{ℝᵈ} (k − u)₊(y) |x − y|^{−d−2s} dy dx`. -/
def fdgGoodTerm (s : ℝ) (u : E → ℝ) (k : ℝ) (x₀ : E) (ρ : ℝ) : ENNReal :=
  ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u x - k) 0) *
    ∫⁻ y, ENNReal.ofReal (max (k - u y) 0 * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)))

/-- `u ∈ DG⁺_{s}(Ω, H)`: the fractional Caccioppoli inequalities with tail for all upper
truncations, on all balls in `Ω`. -/
def MemFDGPlus (s H : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ r, ball x₀ r ⊆ Ω → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    gagliardoBall s (fun x ↦ max (u x - k) 0) x₀ ρ + fdgGoodTerm s u k x₀ ρ ≤
      ENNReal.ofReal H *
        (ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) *
            (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
          ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
            (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
              fractionalTail d s (fun y ↦ max (u y - k) 0) x₀ r)

/-- `u ∈ DG⁻_{s}(Ω, H)`: `−u ∈ DG⁺_{s}(Ω, H)`. -/
def MemFDGMinus (s H : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  MemFDGPlus s H Ω (fun x ↦ -u x)

/-- The **fractional De Giorgi class** on `B_r(z)`: measurable, locally square integrable, in
`DG⁺ ∩ DG⁻` on the ball. -/
def fdgClass (s H : ℝ) (z : E) (r : ℝ) : Set (E → ℝ) :=
  {u | Measurable u ∧ ∫⁻ x in ball z r, ENNReal.ofReal (u x ^ 2) < ⊤ ∧
    MemFDGPlus s H (ball z r) u ∧ MemFDGMinus s H (ball z r) u}

/-! ### Scaling, affine maps and restriction -/

/-- `rᵈ rᵈ r^{−d−2s} = r^{d−2s}`. -/
theorem scale_factor_eq {s r : ℝ} (hr : 0 < r) :
    r ^ d * r ^ d * r ^ (-((d : ℝ) + 2 * s)) = r ^ ((d : ℝ) - 2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf

/-- The Gagliardo energy under `x = z + r y`: `[w]²_{B_{rρ}(z + r c)} = r^{d−2s} [w(z + r
·)]²_{B_ρ(c)}`. -/
theorem gagliardoBall_comp_affine (s : ℝ) (w : E → ℝ) (z c : E) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    gagliardoBall s w (z + r • c) (r * ρ) =
      ENNReal.ofReal (r ^ ((d : ℝ) - 2 * s)) * gagliardoBall s (fun y ↦ w (z + r • y)) c ρ := by
  rw [gagliardoBall, gagliardo_comp_affine w z c hr, scale_factor_eq hr, gagliardoBall]

/-- The good term under `x = z + r y` scales by `r^{d−2s}`. -/
theorem fdgGoodTerm_comp_affine (s : ℝ) (u : E → ℝ) (k : ℝ) (z c : E) {r : ℝ} (hr : 0 < r)
    (ρ : ℝ) :
    fdgGoodTerm s u k (z + r • c) (r * ρ) =
      ENNReal.ofReal (r ^ ((d : ℝ) - 2 * s)) * fdgGoodTerm s (fun y ↦ u (z + r • y)) k c ρ := by
  rw [fdgGoodTerm, goodTerm_comp_affine (fun x ↦ max (u x - k) 0) (fun y ↦ max (k - u y) 0) z c
    hr, scale_factor_eq hr, fdgGoodTerm]

/-- `T(B_ρ(c)) ⊆ B_r(z)` for `B_ρ(c) ⊆ B_1(0)`, `T y = z + r y`. -/
theorem ball_affine_subset {z c : E} {r ρ : ℝ} (hr : 0 < r) (h : ball c ρ ⊆ ball (0 : E) 1) :
    ball (z + r • c) (r * ρ) ⊆ ball z r := by
  intro x hx
  have e : x = z + r • (r⁻¹ • (x - z)) := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hy : r⁻¹ • (x - z) ∈ ball c ρ := by
    rw [← preimage_affine_ball z c hr ρ, Set.mem_preimage, ← e]
    exact hx
  have h1 := h hy
  rw [← preimage_affine_ball z 0 hr 1, Set.mem_preimage, ← e, smul_zero, add_zero,
    mul_one] at h1
  exact h1

/-- The coefficient of the local term: `(rR)^{2(1−s)}/(rR − rρ)² · rᵈ = r^{d−2s} R^{2(1−s)}/(R −
ρ)²`. -/
theorem coeff_local_comp {s r R ρ : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (r * R) ^ (2 * (1 - s)) / (r * R - r * ρ) ^ 2 * r ^ d =
      r ^ ((d : ℝ) - 2 * s) * (R ^ (2 * (1 - s)) / (R - ρ) ^ 2) := by
  have key : r ^ (2 * (1 - s)) * r ^ d = r ^ ((d : ℝ) - 2 * s) * r ^ 2 := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_natCast r 2, ← Real.rpow_add hr,
      ← Real.rpow_add hr]
    congr 1; push_cast; ring
  rw [Real.mul_rpow hr.le hR.le, ← mul_sub, mul_pow]
  rcases eq_or_ne (R - ρ) 0 with h | h
  · simp [h]
  field_simp
  rw [key]; ring

/-- The coefficient of the tail term:
`(rR/(rR − rρ))^{d+2s} (rR)^{−2s} rᵈ = r^{d−2s} (R/(R − ρ))^{d+2s} R^{−2s}`. -/
theorem coeff_tail_comp {s r R ρ : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    (r * R / (r * R - r * ρ)) ^ ((d : ℝ) + 2 * s) * (r * R) ^ (-(2 * s)) * r ^ d =
      r ^ ((d : ℝ) - 2 * s) * ((R / (R - ρ)) ^ ((d : ℝ) + 2 * s) * R ^ (-(2 * s))) := by
  have key : r ^ (-(2 * s)) * r ^ d = r ^ ((d : ℝ) - 2 * s) := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]; ring_nf
  rw [← mul_sub, mul_div_mul_left _ _ hr.ne', Real.mul_rpow hr.le hR, ← key]
  ring

/-- The terms of lower order in the fractional Caccioppoli inequality for `(u − k)₊` on the balls
`B_ρ(x₀) ⊂ B_r(x₀)`. -/
def fdgLowerTerms (s : ℝ) (u : E → ℝ) (k : ℝ) (x₀ : E) (ρ r : ℝ) : ENNReal :=
  ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) *
      (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
    ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
      (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - k) 0)) *
        fractionalTail d s (fun y ↦ max (u y - k) 0) x₀ r

/-- The terms of lower order scale by `r^{d−2s}`. -/
theorem fdgLowerTerms_comp_affine (s : ℝ) (u : E → ℝ) (k : ℝ) (z x₀ : E) {r ρ R : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (hρR : ρ < R) :
    fdgLowerTerms s u k (z + r • x₀) (r * ρ) (r * R) =
      ENNReal.ofReal (r ^ ((d : ℝ) - 2 * s)) *
        fdgLowerTerms s (fun y ↦ u (z + r • y)) k x₀ ρ R := by
  have hR0 : 0 < R := hρ.trans hρR
  have hRρ : 0 < R - ρ := by linarith
  have hc₂ : 0 ≤ (r * R / (r * R - r * ρ)) ^ ((d : ℝ) + 2 * s) * (r * R) ^ (-(2 * s)) := by
    rw [← mul_sub]; positivity
  rw [fdgLowerTerms, setLIntegral_ball_eq_comp_affine _ z x₀ hr,
    setLIntegral_ball_eq_comp_affine _ z x₀ hr, ← fractionalTail_comp_affine _ z x₀ hr hR0.le,
    ← mul_assoc (ENNReal.ofReal (_ / _)), ← ENNReal.ofReal_mul (by positivity),
    coeff_local_comp hr hR0, ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal (_ * _)), ← ENNReal.ofReal_mul hc₂, coeff_tail_comp hr hR0.le,
    ENNReal.ofReal_mul (by positivity), fdgLowerTerms]
  ring

/-- **Rescaling** `DG⁺_s`: `u ∈ DG⁺_s(B_r(z))` gives `u(z + r ·) ∈ DG⁺_s(B_1(0))`. -/
theorem MemFDGPlus.comp_affine {s H : ℝ} {z : E} {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (h : MemFDGPlus s H (ball z r) u) : MemFDGPlus s H (ball 0 1) (fun y ↦ u (z + r • y)) := by
  intro x₀ R hR ρ hρ hρR k
  have hmain : _ ≤ ENNReal.ofReal H * fdgLowerTerms s u k (z + r • x₀) (r * ρ) (r * R) :=
    h (z + r • x₀) (r * R) (ball_affine_subset hr hR) (r * ρ) (mul_pos hr hρ)
      (mul_lt_mul_of_pos_left hρR hr) k
  rw [gagliardoBall_comp_affine s _ z x₀ hr, fdgGoodTerm_comp_affine s u k z x₀ hr,
    fdgLowerTerms_comp_affine s u k z x₀ hr hρ hρR, ← mul_add] at hmain
  have hκ0 : ENNReal.ofReal (r ^ ((d : ℝ) - 2 * s)) ≠ 0 := by simp [Real.rpow_pos_of_pos hr]
  refine (ENNReal.mul_le_mul_iff_right hκ0 ENNReal.ofReal_ne_top).mp (hmain.trans (le_of_eq ?_))
  rw [mul_left_comm]
  rfl

/-- `DG⁺_s` is monotone in the domain. -/
theorem MemFDGPlus.mono {s H : ℝ} {Ω Ω' : Set E} {u : E → ℝ} (h : MemFDGPlus s H Ω u)
    (hΩ : Ω' ⊆ Ω) : MemFDGPlus s H Ω' u :=
  fun x₀ r hr ↦ h x₀ r (hr.trans hΩ)

/-- `max (a t + b − k) 0 = a max (t − (k − b)/a) 0` for `a > 0`. -/
theorem max_affine_sub {a : ℝ} (ha : 0 < a) (t b k : ℝ) :
    max (a * t + b - k) 0 = a * max (t - (k - b) / a) 0 := by
  rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, mul_div_cancel₀ _ ha.ne']
  ring_nf

/-- `max (k − (a t + b)) 0 = a max ((k − b)/a − t) 0` for `a > 0`. -/
theorem max_sub_affine {a : ℝ} (ha : 0 < a) (t b k : ℝ) :
    max (k - (a * t + b)) 0 = a * max ((k - b) / a - t) 0 := by
  rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, mul_div_cancel₀ _ ha.ne']
  ring_nf

/-- `∫ ofReal (c f) = c ∫ ofReal f` for `c ≥ 0`. -/
theorem lintegral_ofReal_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ}
    (hc : 0 ≤ c) (f : X → ℝ) :
    ∫⁻ x, ENNReal.ofReal (c * f x) ∂μ = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The Gagliardo energy of truncations of `a u + b`. -/
theorem gagliardoBall_max_affine_sub (s : ℝ) (u : E → ℝ) {a : ℝ} (ha : 0 < a) (b k : ℝ) (x₀ : E)
    (ρ : ℝ) :
    gagliardoBall s (fun x ↦ max (a * u x + b - k) 0) x₀ ρ =
      ENNReal.ofReal (a ^ 2) * gagliardoBall s (fun x ↦ max (u x - (k - b) / a) 0) x₀ ρ := by
  simp only [gagliardoBall, max_affine_sub ha]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_ofReal_const_mul (sq_nonneg a)]
  congr 1; funext y; ring_nf

/-- The good term of `a u + b`. -/
theorem fdgGoodTerm_affine (s : ℝ) (u : E → ℝ) {a : ℝ} (ha : 0 < a) (b k : ℝ) (x₀ : E) (ρ : ℝ) :
    fdgGoodTerm s (fun y ↦ a * u y + b) k x₀ ρ =
      ENNReal.ofReal (a ^ 2) * fdgGoodTerm s u ((k - b) / a) x₀ ρ := by
  simp only [fdgGoodTerm, max_affine_sub ha, max_sub_affine ha]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [mul_assoc a, lintegral_ofReal_const_mul ha.le,
    ENNReal.ofReal_mul ha.le, sq, ENNReal.ofReal_mul ha.le]
  ring

/-- The square integrals of truncations of `a u + b`. -/
theorem setLIntegral_sq_max_affine_sub (u : E → ℝ) {a : ℝ} (ha : 0 < a) (b k : ℝ) (S : Set E) :
    ∫⁻ x in S, ENNReal.ofReal (max (a * u x + b - k) 0 ^ 2) =
      ENNReal.ofReal (a ^ 2) * ∫⁻ x in S, ENNReal.ofReal (max (u x - (k - b) / a) 0 ^ 2) := by
  simp_rw [max_affine_sub ha, mul_pow]
  exact lintegral_ofReal_const_mul (sq_nonneg a) _

/-- The terms of lower order of `a u + b`. -/
theorem fdgLowerTerms_affine (s : ℝ) (u : E → ℝ) {a : ℝ} (ha : 0 < a) (b k : ℝ) (x₀ : E)
    (ρ r : ℝ) :
    fdgLowerTerms s (fun y ↦ a * u y + b) k x₀ ρ r =
      ENNReal.ofReal (a ^ 2) * fdgLowerTerms s u ((k - b) / a) x₀ ρ r := by
  have hI1 : ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (a * u x + b - k) 0) =
      ENNReal.ofReal a * ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - (k - b) / a) 0) := by
    simp_rw [max_affine_sub ha]
    exact lintegral_ofReal_const_mul ha.le _
  have hT : fractionalTail d s (fun y ↦ max (a * u y + b - k) 0) x₀ r =
      ENNReal.ofReal a * fractionalTail d s (fun y ↦ max (u y - (k - b) / a) 0) x₀ r := by
    simp_rw [max_affine_sub ha]
    rw [fractionalTail_smul, Real.eNorm_eq_ofReal ha.le]
  rw [fdgLowerTerms, setLIntegral_sq_max_affine_sub u ha, hI1, hT, fdgLowerTerms,
    show ENNReal.ofReal (a ^ 2) = ENNReal.ofReal a * ENNReal.ofReal a by
      rw [sq, ENNReal.ofReal_mul ha.le]]
  ring

/-- **Monotone affine maps** preserve `DG⁺_s`: both sides scale by `a²`. -/
theorem MemFDGPlus.affine {s H : ℝ} {Ω : Set E} {u : E → ℝ} (h : MemFDGPlus s H Ω u) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) : MemFDGPlus s H Ω (fun y ↦ a * u y + b) := by
  intro x₀ r hr ρ hρ hρr k
  rcases ha.eq_or_lt with rfl | ha
  · have h1 : gagliardoBall s (fun x ↦ max (0 * u x + b - k) 0) x₀ ρ = 0 := by
      simp [gagliardoBall]
    have h2 : fdgGoodTerm s (fun y ↦ 0 * u y + b) k x₀ ρ = 0 := by
      rcases le_or_gt b k with hb | hb
      · simp [fdgGoodTerm, hb]
      · simp [fdgGoodTerm, hb.le]
    rw [h1, h2, add_zero]
    exact bot_le
  change _ ≤ ENNReal.ofReal H * fdgLowerTerms s (fun y ↦ a * u y + b) k x₀ ρ r
  rw [gagliardoBall_max_affine_sub s u ha, fdgGoodTerm_affine s u ha, ← mul_add,
    fdgLowerTerms_affine s u ha, mul_left_comm]
  exact mul_le_mul' le_rfl (h x₀ r hr ρ hρ hρr ((k - b) / a))

/-- `DG⁻_s` is `DG⁺_s` of `−u`, so negation swaps the two. -/
theorem memFDGPlus_neg_neg {s H : ℝ} {Ω : Set E} {u : E → ℝ} :
    MemFDGMinus s H Ω (fun y ↦ -u y) ↔ MemFDGPlus s H Ω u := by
  simp only [MemFDGMinus, neg_neg]

variable (d) in
/-- **Local boundedness with tail** for `DG⁺_s`. -/
theorem ae_le_of_memFDGPlus (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ u : E → ℝ, Measurable u →
      ∫⁻ x in ball x₀ r, ENNReal.ofReal (u x ^ 2) < ⊤ → MemFDGPlus s H (ball x₀ r) u →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ y ∂(volume.restrict (ball x₀ (r / 2))),
        ENNReal.ofReal (u y) ≤ ENNReal.ofReal δ *
        fractionalTail d s (fun y ↦ max (u y) 0) x₀ (r / 2) +
          ENNReal.ofReal (C * δ ^ (-β)) *
            (⨍⁻ x in ball x₀ r, ENNReal.ofReal (max (u x) 0 ^ 2) ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, β, hC, hβ, hunit⟩ := exists_unit_localBound hd hs hs1 hH
  set V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := volume_real_ball_pos d
  refine ⟨C * V ^ (1 / 2 : ℝ), β, by positivity, hβ, ?_⟩
  intro x₀ r hr u hu hu2 hmem δ hδ hδ1
  set û : E → ℝ := fun y ↦ u (x₀ + r • y)
  have hmem' := hmem.comp_affine hr
  have hcacc : ConcentricCacc s H û := fun ρ R k hρ hρR hR1 _ ↦ by
    refine le_trans ?_ (hmem' 0 R (ball_subset_ball hR1) ρ hρ hρR k)
    exact le_self_add
  -- the energy of `û₊` on `B_1` is `|B_1|` times the average of `u₊²` on `B_r(x₀)`
  have hint : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (û x) 0 ^ 2) =
      ENNReal.ofReal V * ⨍⁻ x in ball x₀ r, ENNReal.ofReal (max (u x) 0 ^ 2) ∂volume := by
    have hpre : (fun y ↦ x₀ + r • y) ⁻¹' ball x₀ r = ball 0 1 := by
      simpa only [smul_zero, add_zero, mul_one] using preimage_affine_ball x₀ 0 hr 1
    rw [← setLAverage_comp_affine volume x₀ hr (ball x₀ r), hpre, setLAverage_eq,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ENNReal.mul_div_cancel (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne]
  have hfin : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (û x) 0 ^ 2) ≠ ⊤ := by
    have h := setLIntegral_ball_eq_comp_affine (fun x ↦ ENNReal.ofReal (u x ^ 2)) x₀ 0 hr 1
    rw [smul_zero, add_zero, mul_one] at h
    have hne : ENNReal.ofReal (r ^ d) ≠ 0 := by simp [hr]
    rw [h] at hu2
    refine ne_top_of_le_ne_top (ENNReal.lt_top_of_mul_ne_top_right hu2.ne hne).ne
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
    rcases le_total (û x) 0 with h0 | h0
    · rw [max_eq_right h0, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h0]
  have hb := hunit û (hu.comp (measurableEmbedding_affine x₀ hr.ne').measurable) hfin hcacc δ hδ hδ1
  have htail : fractionalTail d s (fun y ↦ max (û y) 0) 0 (1 / 2) =
      fractionalTail d s (fun y ↦ max (u y) 0) x₀ (r / 2) := by
    have h := fractionalTail_comp_affine (s := s) (fun y ↦ max (u y) 0) x₀ 0 hr
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [smul_zero, add_zero, ← div_eq_mul_one_div] at h
    exact h
  have hrhs : ENNReal.ofReal (C * δ ^ (-β)) *
      (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (û x) 0 ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (C * V ^ (1 / 2 : ℝ) * δ ^ (-β)) *
        (⨍⁻ x in ball x₀ r, ENNReal.ofReal (max (u x) 0 ^ 2) ∂volume) ^ (1 / 2 : ℝ) := by
    rw [hint, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hV.le (by norm_num), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [htail, hrhs] at hb
  rw [show r / 2 = r * (1 / 2) by ring] at hb ⊢
  exact (ae_restrict_cyl_iff (G := euclidean d) hr one_half_pos).mpr hb

/-- Affine images of square integrable functions on a ball are square integrable. -/
theorem lintegral_sq_affine_lt_top {u : E → ℝ} {z : E} {r : ℝ}
    (hu : ∫⁻ x in ball z r, ENNReal.ofReal (u x ^ 2) < ⊤) (a b : ℝ) :
    ∫⁻ x in ball z r, ENNReal.ofReal ((a * u x + b) ^ 2) < ⊤ := by
  calc ∫⁻ x in ball z r, ENNReal.ofReal ((a * u x + b) ^ 2)
      ≤ ∫⁻ x in ball z r, (ENNReal.ofReal (2 * a ^ 2) * ENNReal.ofReal (u x ^ 2) +
          ENNReal.ofReal (2 * b ^ 2)) := lintegral_mono fun x ↦ by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a * u x - b)])
    _ = ENNReal.ofReal (2 * a ^ 2) * (∫⁻ x in ball z r, ENNReal.ofReal (u x ^ 2)) +
          ENNReal.ofReal (2 * b ^ 2) * volume (ball z r) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩

variable (d) in
/-- Fractional De Giorgi classes are scale invariant. -/
theorem isScaleInvariantClass_fdgClass {s H : ℝ} :
    IsScaleInvariantClass (euclidean d) (fdgClass (d := d) s H) where
  restrict z r z' r' _ hsub u hu :=
    ⟨hu.1, (lintegral_mono_set hsub).trans_lt hu.2.1, hu.2.2.1.mono hsub, hu.2.2.2.mono hsub⟩
  rescale z r hr u hu := by
    refine ⟨hu.1.comp (measurableEmbedding_affine z hr.ne').measurable, ?_,
      hu.2.2.1.comp_affine hr, hu.2.2.2.comp_affine hr⟩
    have h := setLIntegral_ball_eq_comp_affine (fun x ↦ ENNReal.ofReal (u x ^ 2)) z 0 hr 1
    rw [smul_zero, add_zero, mul_one] at h
    have hne : ENNReal.ofReal (r ^ d) ≠ 0 := by simp [hr]
    have h2 := hu.2.1
    rw [h] at h2
    exact ENNReal.lt_top_of_mul_ne_top_right h2.ne hne
  affine z r u hu a b ha := by
    refine ⟨(hu.1.const_mul a).add_const b, lintegral_sq_affine_lt_top hu.2.1 a b,
      hu.2.2.1.affine ha b, ?_⟩
    have := hu.2.2.2.affine ha (-b)
    simp only [MemFDGMinus] at this ⊢
    convert this using 2; ring
  neg z r u hu := ⟨hu.1.neg, by simpa using hu.2.1, hu.2.2.2, memFDGPlus_neg_neg.mpr hu.2.2.1⟩

/-! ### Ingredients of the measure-to-pointwise estimate -/

/-- **Lower bound of the good term**: if `u ≤ 0` on `S ⊆ B_ρ(0)`, `ρ ≤ 1`, `ℓ > 0`, then
`ℓ 2^{−d−2s} |S| ∫_{B_ρ} (u − ℓ)₊ ≤ ∫_{B_ρ} (u − ℓ)₊(x) ∫ (ℓ − u)₊(y) |x − y|^{−d−2s} dy dx`. -/
theorem fdgGoodTerm_ge {s : ℝ} (hs : 0 ≤ s) {u : E → ℝ} {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : ρ ≤ 1)
    {S : Set E} (hS : MeasurableSet S) (hSu : ∀ y ∈ S, u y ≤ 0) (hSρ : S ⊆ ball 0 ρ) :
    ENNReal.ofReal (ℓ * 2 ^ (-((d : ℝ) + 2 * s))) * volume S *
        ∫⁻ x in ball (0 : E) ρ, ENNReal.ofReal (max (u x - ℓ) 0) ≤ fdgGoodTerm s u ℓ 0 ρ := by
  have hc : ENNReal.ofReal (ℓ * 2 ^ (-((d : ℝ) + 2 * s))) * volume S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono hSρ).trans_lt measure_ball_lt_top).ne
  rw [mul_comm, fdgGoodTerm, ← lintegral_mul_const' _ _ hc]
  refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
  rcases le_or_gt (u x) ℓ with h | h
  · rw [max_eq_right (by linarith)]; simp
  refine mul_le_mul' le_rfl ?_
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' hS fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hy0 := hSu y hy
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e ↦ by rw [e] at h; linarith)
  have hx1 := mem_ball_zero_iff.mp hx
  have hy1 := mem_ball_zero_iff.mp (hSρ hy)
  have h2 : ‖x - y‖ ≤ 2 := by linarith [norm_sub_le x y]
  exact mul_le_mul (le_max_of_le_left (by linarith))
    (Real.rpow_le_rpow_of_nonpos hxy h2 (by linarith [d.cast_nonneg (α := ℝ)])) (by positivity)
    (le_max_right _ _)

/-- **Countable covering**: an a.e. property on all balls `B_r(x₀)`, `x₀ ∈ B_R(0)`, holds a.e. on
`B_R(0)` (centres in a countable dense set suffice). -/
theorem ae_restrict_ball_of_forall {P : E → Prop} {R r : ℝ} (hr : 0 < r)
    (h : ∀ x₀ ∈ ball (0 : E) R, ∀ᵐ y ∂volume.restrict (ball x₀ r), P y) :
    ∀ᵐ y ∂volume.restrict (ball (0 : E) R), P y := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hsub : ball (0 : E) R ⊆ ⋃ x ∈ D ∩ ball 0 R, ball x r := fun y hy ↦ by
    obtain ⟨x, ⟨hxR, hxy⟩, hxD⟩ := hDd.inter_open_nonempty _ (isOpen_ball.inter isOpen_ball)
      ⟨y, hy, mem_ball_self hr⟩
    exact Set.mem_biUnion ⟨hxD, hxR⟩ (mem_ball_comm.mp hxy)
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_biUnion_iff _ (hDc.mono Set.inter_subset_left) _).mpr fun x hx ↦ h x hx.2)

/-- **Measure information on a smaller ball**: if `u ≤ 0` on a fraction `μ₀` of `B_1` and
`ρ ≥ 1 − μ₀/(2d)`, then `u ≤ 0` on a set of measure `≥ μ₀ |B_1| / 2` inside `B_ρ`. -/
theorem volume_nonpos_inter_ball_ge (hd : 0 < d) {u : E → ℝ} {μ₀ ρ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : 1 - μ₀ / (2 * d) ≤ ρ)
    (h : ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤
      volume {y | y ∈ ball (0 : E) 1 ∧ u y ≤ 0}) :
    ENNReal.ofReal (μ₀ / 2 * (volume (ball (0 : E) 1)).toReal) ≤
      volume ({y | u y ≤ 0} ∩ ball (0 : E) ρ) := by
  set V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := volume_real_ball_pos d
  have hV1 : volume (ball (0 : E) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hbern : 1 - μ₀ / 2 ≤ ρ ^ d := by
    have := one_add_mul_le_pow (a := ρ - 1) (by linarith) d
    have h2 : -(μ₀ / 2) ≤ d * (ρ - 1) := by
      have : -(μ₀ / (2 * d)) ≤ ρ - 1 := by linarith
      calc -(μ₀ / 2) = d * -(μ₀ / (2 * d)) := by field_simp
        _ ≤ d * (ρ - 1) := by gcongr
    simp only [add_sub_cancel] at this
    linarith
  have hann : volume (ball (0 : E) 1 \ ball 0 ρ) ≤ ENNReal.ofReal (μ₀ / 2 * V) := by
    rw [measure_sdiff (ball_subset_ball hρ1) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, volume_ball_eq 0 hρ0, measureReal_def, hV1,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hcov : volume {y | y ∈ ball (0 : E) 1 ∧ u y ≤ 0} ≤
      volume ({y | u y ≤ 0} ∩ ball (0 : E) ρ) + volume (ball (0 : E) 1 \ ball 0 ρ) :=
    (measure_mono fun y hy ↦ by
      by_cases hyρ : y ∈ ball (0 : E) ρ
      exacts [Or.inl ⟨hy.2, hyρ⟩, Or.inr ⟨hy.1, hyρ⟩]).trans (measure_union_le _ _)
  have key := (h.trans hcov).trans (add_le_add le_rfl hann)
  rw [hV1, ← ENNReal.ofReal_mul hμ₀, show μ₀ * V = μ₀ / 2 * V + μ₀ / 2 * V by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)] at key
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key

/-- **The good-term measure estimate** (Cozzi): for `u ∈ DG⁺_s(B_1)` with `u ≤ 1` in `B_1`,
`Tail((u − 1)₊; 0, 1) ≤ η`, and `u ≤ 0` on a set of measure `≥ m` in `B_ρ`, the good term at level
`1 − η` on `B_ρ ⊂ B_{r₁}` forces `|{u > 1 − η/2} ∩ B_ρ| ≤ K η`. -/
theorem volume_superlevel_le {s H : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H) {T : TailFunctional (euclidean d)}
    (hT : T.tail = fractionalTail d s) {u : E → ℝ} (hu : Measurable u)
    (hP : MemFDGPlus s H (ball 0 1) u) (h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1)
    {η ρ r₁ m : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hρ : 0 < ρ) (hρr : ρ < r₁) (hr₁ : r₁ ≤ 1)
    (hm : 0 < m) (htail : fractionalTail d s (fun y ↦ max (u y - 1) 0) 0 1 ≤ ENNReal.ofReal η)
    (hS : ENNReal.ofReal m ≤ volume ({y | u y ≤ 0} ∩ ball (0 : E) ρ)) :
    volume ({y | 1 - η / 2 < u y} ∩ ball (0 : E) ρ) ≤ ENNReal.ofReal
      (8 * H * (r₁ ^ (2 * (1 - s)) / (r₁ - ρ) ^ 2 +
          (r₁ / (r₁ - ρ)) ^ ((d : ℝ) + 2 * s) * r₁ ^ (-(2 * s)) * (1 + T.C)) *
        (volume (ball (0 : E) 1)).toReal / (2 ^ (-((d : ℝ) + 2 * s)) * m) * η) := by
  set V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := volume_real_ball_pos d
  set ℓ := 1 - η
  have hℓ : 1 / 2 ≤ ℓ := by simp only [ℓ]; linarith
  set c₁ := r₁ ^ (2 * (1 - s)) / (r₁ - ρ) ^ 2
  set c₂ := (r₁ / (r₁ - ρ)) ^ ((d : ℝ) + 2 * s) * r₁ ^ (-(2 * s))
  set q : ℝ := 2 ^ (-((d : ℝ) + 2 * s))
  have hr₁0 : 0 < r₁ := hρ.trans hρr
  have hrρ : 0 < r₁ - ρ := by linarith
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hq : 0 < q := by positivity
  have hC := T.C_pos
  set A := {y | 1 - η / 2 < u y} ∩ ball (0 : E) ρ
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hu).inter measurableSet_ball
  have hAt : volume A ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- the truncation is at most `η` in `B_{r₁}`
  have hw : ∀ᵐ x ∂volume.restrict (ball (0 : E) r₁), max (u x - ℓ) 0 ≤ η := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₁) h1] with x hx
    exact max_le (by simp only [ℓ]; linarith) hη.le
  have hvol : volume (ball (0 : E) r₁) ≤ ENNReal.ofReal V := by
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]; exact measure_mono (ball_subset_ball hr₁)
  have hI2 : ∫⁻ x in ball (0 : E) r₁, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) ≤
      ENNReal.ofReal (η ^ 2 * V) := by
    calc _ ≤ ∫⁻ _ in ball (0 : E) r₁, ENNReal.ofReal (η ^ 2) := lintegral_mono_ae (by
          filter_upwards [hw] with x hx
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) hx 2))
      _ ≤ _ := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity)]; gcongr
  have hI1 : ∫⁻ x in ball (0 : E) r₁, ENNReal.ofReal (max (u x - ℓ) 0) ≤
      ENNReal.ofReal (η * V) := by
    calc _ ≤ ∫⁻ _ in ball (0 : E) r₁, ENNReal.ofReal η := lintegral_mono_ae (by
          filter_upwards [hw] with x hx
          exact ENNReal.ofReal_le_ofReal hx)
      _ ≤ _ := by rw [setLIntegral_const, ENNReal.ofReal_mul hη.le]; gcongr
  -- the tail of the truncation
  have hTl : fractionalTail d s (fun y ↦ max (u y - ℓ) 0) 0 r₁ ≤
      ENNReal.ofReal (η * (1 + T.C)) := by
    have h := T.tail_le_of_abs_le zero_le_one hη.le (f := fun y ↦ max (u y - ℓ) 0)
      (u := fun y ↦ max (u y - 1) 0) (fun y ↦ by
        rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _), one_mul]
        exact max_le (by simp only [ℓ]; linarith [le_max_left (u y - 1) 0])
          (by linarith [le_max_right (u y - 1) 0])) 0 hr₁0
    rw [hT] at h
    have hz : fractionalTail d s (fun y ↦ max (u y - 1) 0) 0 r₁ ≤ ENNReal.ofReal η :=
      (fractionalTail_le_of_ae_eq_zero hs hr₁0.le hr₁ (by
        filter_upwards [h1] with y hy; exact max_eq_right (by linarith))).trans htail
    refine h.trans ?_
    rw [ENNReal.ofReal_one, one_mul, mul_add, mul_one, ENNReal.ofReal_add hη.le (by positivity)]
    gcongr
  -- Chebyshev
  have hcheb : ENNReal.ofReal (η / 2) * volume A ≤
      ∫⁻ x in ball (0 : E) ρ, ENNReal.ofReal (max (u x - ℓ) 0) := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' hA fun x hx ↦ ENNReal.ofReal_le_ofReal
      (le_max_of_le_left (by simp only [ℓ]; linarith [hx.1.out]))).trans
      (lintegral_mono_set Set.inter_subset_right)
  have hlow := fdgGoodTerm_ge (u := u) (ℓ := ℓ) hs (by linarith) (hρr.le.trans hr₁)
    ((measurableSet_le hu measurable_const).inter measurableSet_ball) (fun y hy ↦ hy.1)
    Set.inter_subset_right
  have hcacc := hP 0 r₁ (ball_subset_ball hr₁) ρ hρ hρr ℓ
  have key : ENNReal.ofReal (ℓ * q) * ENNReal.ofReal m * (ENNReal.ofReal (η / 2) * volume A) ≤
      ENNReal.ofReal H * (ENNReal.ofReal c₁ * ENNReal.ofReal (η ^ 2 * V) +
        ENNReal.ofReal c₂ * ENNReal.ofReal (η * V) * ENNReal.ofReal (η * (1 + T.C))) := by
    calc _ ≤ _ := by gcongr
      _ ≤ _ := hlow
      _ ≤ _ := le_add_self
      _ ≤ _ := hcacc
      _ ≤ _ := by gcongr
  set a := (volume A).toReal
  rw [← ENNReal.ofReal_toReal hAt] at key ⊢
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at key
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have key' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  set K := c₁ + c₂ * (1 + T.C)
  have h3 : q * m * a * η / 4 ≤ H * K * η ^ 2 * V := by
    have : q * m * a * η / 4 ≤ ℓ * q * m * (η / 2 * a) := by
      have : 0 ≤ q * m * a * η := by positivity
      nlinarith
    nlinarith
  have h4 : q * m * a ≤ 4 * H * K * η * V := by
    have : (q * m * a) * η ≤ (4 * H * K * η * V) * η := by nlinarith
    exact le_of_mul_le_mul_right this hη
  nlinarith [mul_nonneg (mul_nonneg hH (by positivity : (0 : ℝ) ≤ K)) (mul_nonneg hη.le hV.le)]

/-- **Tail of the shifted truncation**: if `u ≤ 1` on `B_1`, `Tail((u − 1)₊; 0, 1) ≤ ε` and
`|x₀| < 1/2`, then `Tail((u − 1 + κ)₊; x₀, 1/8) ≤ C² ε + C κ` (dyadic decomposition and recentring
of the tail functional). -/
theorem tail_pos_shift_le {s : ℝ} {T : TailFunctional (euclidean d)}
    (hT : T.tail = fractionalTail d s) {u : E → ℝ}
    (h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1) {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (htail : fractionalTail d s (fun y ↦ max (u y - 1) 0) 0 1 ≤ ENNReal.ofReal ε) {x₀ : E}
    (hx₀ : x₀ ∈ ball (0 : E) (1 / 2)) :
    fractionalTail d s (fun y ↦ max (1 * u y + -(1 - κ)) 0) x₀ (1 / 8) ≤
      ENNReal.ofReal (T.C ^ 2 * ε + T.C * κ) := by
  have hC := T.C_pos
  have hx₀' : ‖x₀‖ < 1 / 2 := mem_ball_zero_iff.mp hx₀
  have hu1 : ∀ z R, ball z R ⊆ ball (0 : E) 1 →
      ∀ᵐ y ∂volume.restrict (ball z R), |max (u y - 1) 0| ≤ 0 := fun z R hz ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hz h1] with y hy
    rw [max_eq_right (by linarith), abs_zero]
  have hT1 : fractionalTail d s (fun y ↦ max (u y - 1) 0) x₀ (1 / 8) ≤
      ENNReal.ofReal (T.C ^ 2 * ε) := by
    have hdec := T.decomp (fun y ↦ max (u y - 1) 0) x₀ (1 / 8) 2 (fun _ ↦ 0) (by norm_num)
      fun j hj ↦ hu1 x₀ _ (ball_subset_ball' (by
        rw [dist_zero_right]; interval_cases j <;> norm_num <;> linarith))
    have hrec := T.recenter (fun y ↦ max (u y - 1) 0) x₀ hx₀ 0 (hu1 0 1 subset_rfl)
    rw [hT] at hdec hrec
    simp only [mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero, zero_add] at hdec hrec
    rw [show (2 : ℝ) ^ 2 * (1 / 8) = 1 / 2 by norm_num] at hdec
    refine hdec.trans ?_
    calc _ ≤ ENNReal.ofReal T.C * (ENNReal.ofReal T.C * ENNReal.ofReal ε) := by
          gcongr
          · exact mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (by have := T.σ_pos; nlinarith))
          · exact hrec.trans (mul_le_mul' le_rfl htail)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hC.le]; ring_nf
  have h := T.tail_le_of_abs_le zero_le_one hκ (f := fun y ↦ max (1 * u y + -(1 - κ)) 0)
    (u := fun y ↦ max (u y - 1) 0) (fun y ↦ by
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _), one_mul]
      exact max_le (by linarith [le_max_left (u y - 1) 0])
        (by linarith [le_max_right (u y - 1) 0])) x₀ (by norm_num : (0 : ℝ) < 1 / 8)
  rw [hT, ENNReal.ofReal_one, one_mul] at h
  refine h.trans ((add_le_add hT1 le_rfl).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm κ]

/-- **Average of the shifted truncation**: if `u ≤ 1` on `B_1` and `|{u > 1 − κ} ∩ B_ρ| ≤ a`, then
on `B_{1/4}(x₀) ⊆ B_1 ∩ B_ρ`, `⨍ (u − 1 + κ)₊² ≤ κ² 4ᵈ a / |B_1|`. -/
theorem setLAverage_pos_shift_le {u : E → ℝ} (hu : Measurable u)
    (h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1) {κ a ρ : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    {x₀ : E}
    (hsub : ball x₀ (1 / 4) ⊆ ball (0 : E) 1) (hsubρ : ball x₀ (1 / 4) ⊆ ball (0 : E) ρ)
    (hA : volume ({y | 1 - κ < u y} ∩ ball (0 : E) ρ) ≤ ENNReal.ofReal a) :
    ⨍⁻ x in ball x₀ (1 / 4), ENNReal.ofReal (max (1 * u x + -(1 - κ)) 0 ^ 2) ∂volume ≤
      ENNReal.ofReal (κ ^ 2 * (4 ^ d * a / (volume (ball (0 : E) 1)).toReal)) := by
  set V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := volume_real_ball_pos d
  set A := {y | 1 - κ < u y} ∩ ball (0 : E) ρ
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hu).inter measurableSet_ball
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  rw [volume_ball_eq x₀ (by norm_num), measureReal_def, ← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ∫⁻ x in ball x₀ (1 / 4), A.indicator (fun _ ↦ ENNReal.ofReal (κ ^ 2)) x := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1,
          ae_restrict_mem measurableSet_ball] with x hx hxb
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
            (max_le (by linarith) hκ) 2)
        · have : u x ≤ 1 - κ := by
            by_contra hc
            exact hxA ⟨lt_of_not_ge hc, hsubρ hxb⟩
          rw [Set.indicator_of_notMem hxA, max_eq_right (by linarith)]
          simp
    _ = ENNReal.ofReal (κ ^ 2) * volume (A ∩ ball x₀ (1 / 4)) := by
        rw [lintegral_indicator_const hAm, Measure.restrict_apply hAm]
    _ ≤ ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal a :=
        mul_le_mul' le_rfl ((measure_mono Set.inter_subset_left).trans hA)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h4 : (4 : ℝ) ^ d * (1 / 4) ^ d = 1 := by rw [← mul_pow]; norm_num
        rw [show κ ^ 2 * (4 ^ d * a / V) * ((1 / 4) ^ d * V) =
          κ ^ 2 * a * (4 ^ d * (1 / 4) ^ d) * (V / V) by ring, h4, div_self hV.ne']
        ring

variable (d) in
/-- **The nonlocal measure-to-pointwise estimate** for the upper fractional De Giorgi class: a
function `u ≤ 1` on `B_1` with small tail of `(u − 1)₊`, which is nonpositive on a fraction `μ₀` of
`B_1`, is at most `1 − θ` on `B_{1/2}`. -/
theorem exists_ae_le_one_sub_of_memFDGPlus (hd : 0 < d) {s H μ₀ : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hH : 0 ≤ H) (hμ₀ : 0 < μ₀) :
    ∃ θ ε₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧ ∀ u : E → ℝ, Measurable u →
      ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (u x ^ 2) < ⊤ → MemFDGPlus s H (ball 0 1) u →
      (∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1) →
      fractionalTail d s (fun y ↦ max (u y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀ →
      ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤ volume {y | y ∈ ball (0 : E) 1 ∧ u y ≤ 0} →
      ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u y ≤ 1 - θ := by
  obtain ⟨T, -, hT⟩ := exists_fractionalTail d hs
  obtain ⟨C₁, β, hC₁, hβ, hbd⟩ := ae_le_of_memFDGPlus d hd hs hs1 hH
  set V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := volume_real_ball_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hC := T.C_pos
  -- radii: `|B_1 ∖ B_ρ| ≤ μ₀ |B_1| / 2`, room for the Caccioppoli inequality in `B_{r₁}`
  set ρ := max (7 / 8) (1 - μ₀ / (2 * d))
  have hρ78 : 7 / 8 ≤ ρ := le_max_left _ _
  have hρ1 : ρ < 1 := by
    have : 0 < μ₀ / (2 * d) := by positivity
    exact max_lt (by norm_num) (by linarith)
  set r₁ := (1 + ρ) / 2
  set m := μ₀ / 2 * V
  set K := 8 * H * (r₁ ^ (2 * (1 - s)) / (r₁ - ρ) ^ 2 +
      (r₁ / (r₁ - ρ)) ^ ((d : ℝ) + 2 * s) * r₁ ^ (-(2 * s)) * (1 + T.C)) * V /
    (2 ^ (-((d : ℝ) + 2 * s)) * m)
  have hK : 0 ≤ K := by
    have : 0 < r₁ - ρ := by simp only [r₁]; linarith
    positivity
  -- constants: `δ` for the tail, then `η` for the measure of the superlevel set
  set δ := min 1 (1 / (4 * (T.C ^ 2 + T.C)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : δ * (T.C ^ 2 + T.C) ≤ 1 / 4 := by
    have := min_le_right 1 (1 / (4 * (T.C ^ 2 + T.C)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set Q := 16 * (C₁ * δ ^ (-β)) ^ 2 * 4 ^ d * K / V
  have hQ : 0 ≤ Q := by positivity
  set η := min (1 / 2) (1 / (Q + 1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hQη : Q * η ≤ 1 := by
    have := min_le_right (1 / 2 : ℝ) (1 / (Q + 1))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  refine ⟨η / 4, η / 2, by positivity, by positivity, fun u hum hu2 huP h1 htail hmeas ↦ ?_⟩
  -- the good-term estimate: `|{u > 1 − η/2} ∩ B_ρ| ≤ K η`
  have hS0 := volume_nonpos_inter_ball_ge hd hμ₀.le (by linarith) hρ1.le (le_max_right _ _) hmeas
  have hA := volume_superlevel_le (η := η) (ρ := ρ) (r₁ := r₁) (m := m) hs.le hH hT hum huP
    h1 hη hη2 (by linarith)
    (by simp only [r₁]; linarith) (by simp only [r₁]; linarith) (by positivity)
    (htail.trans (ENNReal.ofReal_le_ofReal (by linarith))) hS0
  set A := {y | 1 - η / 2 < u y} ∩ ball (0 : E) ρ
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hum).inter measurableSet_ball
  -- local boundedness of `v = u − (1 − η/2)` on the balls `B_{1/8}(x₀)`, `x₀ ∈ B_{1/2}`
  refine ae_restrict_ball_of_forall (r := 1 / 8) (by norm_num) fun x₀ hx₀ ↦ ?_
  have hx₀' : ‖x₀‖ < 1 / 2 := mem_ball_zero_iff.mp hx₀
  set v : E → ℝ := fun y ↦ 1 * u y + -(1 - η / 2)
  have hsub : ball x₀ (1 / 4) ⊆ ball (0 : E) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hsubρ : ball x₀ (1 / 4) ⊆ ball (0 : E) ρ :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hb := hbd x₀ (1 / 4) (by norm_num) v ((hum.const_mul 1).add_const _)
    ((lintegral_mono_set hsub).trans_lt (lintegral_sq_affine_lt_top hu2 1 _))
    ((huP.affine zero_le_one _).mono hsub) δ hδ hδ1
  rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at hb
  have hTv := tail_pos_shift_le hT h1 (by positivity : (0 : ℝ) ≤ η / 2)
    (by positivity : (0 : ℝ) ≤ η / 2) htail hx₀
  set m' := (η / 2) ^ 2 * (4 ^ d * (K * η) / V)
  have hav : ⨍⁻ x in ball x₀ (1 / 4), ENNReal.ofReal (max (v x) 0 ^ 2) ∂volume ≤
      ENNReal.ofReal m' :=
    setLAverage_pos_shift_le hum h1 (by positivity) (by positivity) hsub hsubρ hA
  -- the choice of constants
  have hx : (C₁ * δ ^ (-β)) ^ 2 * (4 ^ d * (K * η) / V) ≤ 1 / 16 := by
    calc (C₁ * δ ^ (-β)) ^ 2 * (4 ^ d * (K * η) / V) = Q * η / 16 := by
          simp only [Q]; field_simp
      _ ≤ 1 / 16 := by linarith
  have hsq : C₁ * δ ^ (-β) * Real.sqrt (4 ^ d * (K * η) / V) ≤ 1 / 4 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C₁ * δ ^ (-β)), ← Real.sqrt_mul (sq_nonneg _)]
    calc _ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hx
      _ = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm' : Real.sqrt m' = η / 2 * Real.sqrt (4 ^ d * (K * η) / V) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hRHS : ENNReal.ofReal δ * fractionalTail d s (fun y ↦ max (v y) 0) x₀ (1 / 8) +
      ENNReal.ofReal (C₁ * δ ^ (-β)) *
        (⨍⁻ x in ball x₀ (1 / 4), ENNReal.ofReal (max (v x) 0 ^ 2) ∂volume) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (η / 4) := by
    calc _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (T.C ^ 2 * (η / 2) + T.C * (η / 2)) +
          ENNReal.ofReal (C₁ * δ ^ (-β)) * ENNReal.ofReal m' ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ENNReal.ofReal (δ * (T.C ^ 2 * (η / 2) + T.C * (η / 2)) +
            C₁ * δ ^ (-β) * Real.sqrt m') := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hm']
          have e1 := mul_le_mul_of_nonneg_right hδC (by positivity : (0 : ℝ) ≤ η / 2)
          have e2 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ η / 2)
          calc _ = δ * (T.C ^ 2 + T.C) * (η / 2) +
                η / 2 * (C₁ * δ ^ (-β) * Real.sqrt (4 ^ d * (K * η) / V)) := by ring
            _ ≤ 1 / 4 * (η / 2) + η / 2 * (1 / 4) := add_le_add e1 e2
            _ = η / 4 := by ring
  filter_upwards [hb] with y hy
  have := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hη.le (by norm_num))).mp (hy.trans hRHS)
  simp only [v] at this
  linarith

variable (d) in
/-- **The nonlocal measure-to-pointwise estimate** for fractional De Giorgi classes. -/
theorem measureToPointwiseTail_fdgClass (hd : 0 < d) {s H μ₀ : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hH : 0 ≤ H) (hμ₀ : 0 < μ₀) :
    ∃ (T : TailFunctional (euclidean d)) (θ ε₀ : ℝ), T.tail = fractionalTail d s ∧ 0 < θ ∧ 0 < ε₀ ∧
      MeasureToPointwiseTail T (fdgClass (d := d) s H) μ₀ θ ε₀ := by
  obtain ⟨T, -, hT⟩ := exists_fractionalTail d hs
  obtain ⟨θ, ε₀, hθ, hε₀, h⟩ := exists_ae_le_one_sub_of_memFDGPlus d hd hs hs1 hH hμ₀
  refine ⟨T, θ, ε₀, hT, hθ, hε₀, fun u hu h1 htail hmeas ↦ ?_⟩
  rw [hT] at htail
  exact h u hu.1 hu.2.1 hu.2.2.1 h1 htail hmeas

variable (d) in
/-- **Hölder continuity** for fractional De Giorgi classes. -/
theorem exists_holder_fdgClass (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u ∈ fdgClass (d := d) s H 0 1, ∀ M : ℝ,
      (∀ᵐ y ∂(volume.restrict (ball (0 : E) 1)), |u y| ≤ M) →
      fractionalTail d s u 0 1 ≤ ENNReal.ofReal M →
      ∀ z ∈ ball (0 : E) (1 / 2), ∀ r, 0 < r → r ≤ 1 / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂(volume.restrict (ball z r)), |u y - c| ≤ C * r ^ α * M := by
  obtain ⟨T, θ, ε₀, hT, hθ, hε₀, hMP⟩ :=
    measureToPointwiseTail_fdgClass d hd hs hs1 hH (μ₀ := 1 / 2) (by norm_num)
  obtain ⟨α, C, hα, hC, h⟩ :=
    exists_holder_tail (isScaleInvariantClass_fdgClass d) T le_rfl hθ hε₀ hMP
  exact ⟨α, C, hα, hC, fun u hu M hM hTu z hz r hr hr2 ↦
    h u hu M hM (by rw [hT]; exact hTu) z hz r hr hr2⟩

end EllipticRegularity
