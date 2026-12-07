import Mathlib.Algebra.Order.Star.Real
import PDEResearchLib.KineticTheory.Boltzmann.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Carleman density and model plane weights

For dimension three the polar density for the kinetic factor
`r^a ⟨r⟩^β` is comparable to
`t^(-1-2s) ‖y‖^(a+1+2s) ⟨y⟩^β` wherever the angular power bounds
hold. In AMUXY JFA (2012), Proposition 2.10, the cases are
`(a, β) = (γ, 0)` and `(a, β) = (0, γ)`.
-/

open Filter Set PDEResLib
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

/-- Assume `0 < x`, `x ≤ y`, and `y ≤ 2 * x`. Then `x ^ p` is bounded above by `2 ^ |p| * y ^ p`
and `y ^ p` is bounded above by `2 ^ |p| * x ^ p`. -/
private theorem rpow_pair_compare {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyx : y ≤ 2 * x)
    (p : ℝ) : x ^ p ≤ 2 ^ |p| * y ^ p ∧ y ^ p ≤ 2 ^ |p| * x ^ p := by
  have hy := hx.trans_le hxy
  have htwo : 1 ≤ (2 : ℝ) ^ |p| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  rcases le_or_gt 0 p with hp | hp
  · refine ⟨(Real.rpow_le_rpow hx.le hxy hp).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) htwo), ?_⟩
    have hh := Real.rpow_le_rpow hy.le hyx hp
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le] at hh
    simpa only [abs_of_nonneg hp] using hh
  · refine ⟨?_, (Real.rpow_le_rpow_of_nonpos hx hxy hp.le).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) htwo)⟩
    have hh := Real.rpow_le_rpow_of_nonpos hy hyx hp.le
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le] at hh
    calc
      x ^ p = 2 ^ |p| * (2 ^ p * x ^ p) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          abs_of_neg hp, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)

/-- Geometry of the forward Carleman variables. The scalar `a` is the
transverse length and `t` the positive collision length. -/
theorem carlemanAngle_mem_and_sin_half {t a : ℝ} (ht : 0 < t) (ha : t ≤ a) :
    let R := Real.sqrt (t ^ 2 + a ^ 2)
    let θ := Real.arccos ((a ^ 2 - t ^ 2) / R ^ 2)
    θ ∈ Ioc 0 (Real.pi / 2) ∧ Real.sin (θ / 2) = t / R ∧ a ≤ R ∧ R ≤ 2 * a := by
  let R := Real.sqrt (t ^ 2 + a ^ 2)
  let c := (a ^ 2 - t ^ 2) / R ^ 2
  let θ := Real.arccos c
  have ha₀ := ht.trans_le ha
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRsq : R ^ 2 = t ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hta : t ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ht.le ha 2
  have hc₀ : 0 ≤ c := div_nonneg (sub_nonneg.mpr hta) (sq_nonneg _)
  have hc₁ : c < 1 := by
    dsimp only [c]
    rw [div_lt_iff₀ (sq_pos_of_pos hR), one_mul, hRsq]
    nlinarith [sq_pos_of_pos ht]
  have hθ₀ : 0 < θ := Real.arccos_pos.mpr hc₁
  have hθ₁ : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hc₀
  refine ⟨⟨hθ₀, hθ₁⟩, ?_, ?_, ?_⟩
  · rw [Real.sin_half_eq_sqrt hθ₀.le (by linarith [Real.pi_pos]),
      Real.cos_arccos (by linarith : -1 ≤ c) hc₁.le]
    have hh : (1 - c) / 2 = (t / R) ^ 2 := by
      dsimp only [c]
      rw [div_pow]
      field_simp
      nlinarith [hRsq]
    rw [hh, Real.sqrt_sq (div_nonneg ht.le hR.le)]
  · rw [← sq_le_sq₀ ha₀.le hR.le, hRsq]
    nlinarith
  · rw [← sq_le_sq₀ hR.le (by positivity), hRsq]
    nlinarith

/-- The polar Carleman density in dimension three is comparable to the
plane weight on angles where the two angular bounds hold. The angular
hypotheses are local at the angle in question. Constants are explicit. -/
theorem carlemanDensity_power_bracket_comparable (K : CollisionKernel 3)
    {s α β t a c C : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (ha : t ≤ a)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hlo : let R := Real.sqrt (t ^ 2 + a ^ 2)
      let θ := Real.arccos ((a ^ 2 - t ^ 2) / R ^ 2)
      c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ))
    (hhi : let R := Real.sqrt (t ^ 2 + a ^ 2)
      let θ := Real.arccos ((a ^ 2 - t ^ 2) / R ^ 2)
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    let R := Real.sqrt (t ^ 2 + a ^ 2)
    let p := α + 1 + 2 * s
    let W := t ^ (-1 - 2 * s) * a ^ p * bracket a ^ β
    let D := 4 * (t / R) * (R ^ α * bracket R ^ β) *
      K.ang ((a ^ 2 - t ^ 2) / R ^ 2)
    (4 * c * Real.pi ^ (-2 - 2 * s) / (2 ^ |p| * 2 ^ |β|)) * W ≤ D ∧
      D ≤ (4 * C * (2 ^ |p| * 2 ^ |β|)) * W := by
  let R := Real.sqrt (t ^ 2 + a ^ 2)
  let x := t / R
  let z := (a ^ 2 - t ^ 2) / R ^ 2
  let θ := Real.arccos z
  let m := -2 - 2 * s
  let p := α + 1 + 2 * s
  let A := (2 : ℝ) ^ |p| * 2 ^ |β|
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have ha₀ : 0 < a := ht.trans_le ha
  have hx : 0 < x := div_pos ht hR
  obtain ⟨hθ, hsin, hRA, hAR⟩ := carlemanAngle_mem_and_sin_half ht ha
  change θ ∈ Ioc 0 (Real.pi / 2) at hθ
  change Real.sin (θ / 2) = x at hsin
  have hxθ : x ≤ θ := by
    rw [← hsin]
    have h := Real.sin_lt (show 0 < θ / 2 from half_pos hθ.1)
    linarith [hθ.1]
  have hθx : θ ≤ Real.pi * x := by
    have h := Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    rw [hsin] at h
    have hh : θ / Real.pi ≤ x := by
      convert h using 1
      field_simp
    exact (div_le_iff₀ Real.pi_pos).mp hh |>.trans_eq (mul_comm _ _)
  have hcos : Real.cos θ = z := by
    apply Real.cos_arccos
    · apply (le_of_lt (show -1 < (0 : ℝ) by norm_num)).trans
      exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.le ha 2)) (sq_nonneg _)
    · have hsq : R ^ 2 = t ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [z]
      rw [div_le_iff₀ (sq_pos_of_pos hR), one_mul, hsq]
      nlinarith
  change c * θ ^ m ≤ K.ang (Real.cos θ) at hlo
  change K.ang (Real.cos θ) ≤ C * θ ^ m at hhi
  rw [hcos] at hlo hhi
  have hm : m ≤ 0 := by dsimp [m]; linarith
  have hl := Real.rpow_le_rpow_of_nonpos hθ.1 hθx hm
  rw [Real.mul_rpow Real.pi_pos.le hx.le] at hl
  have hlow : c * (Real.pi ^ m * x ^ m) ≤ K.ang z :=
    (mul_le_mul_of_nonneg_left hl hc).trans hlo
  have hu : K.ang z ≤ C * x ^ m :=
    hhi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxθ hm) hC)
  have hrad : x * (R ^ α * bracket R ^ β) * x ^ m =
      t ^ (-1 - 2 * s) * R ^ p * bracket R ^ β := by
    have hh : x * x ^ m = t ^ (-1 - 2 * s) * R ^ (1 + 2 * s) := by
      calc
        _ = x ^ (1 + m) := by rw [Real.rpow_add hx, Real.rpow_one]
        _ = _ := by
          rw [show 1 + m = -1 - 2 * s by dsimp [m]; ring]
          dsimp only [x]
          rw [Real.div_rpow ht.le hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le,
            show -(-1 - 2 * s) = 1 + 2 * s by ring]
    calc
      _ = (x * x ^ m) * (R ^ α * bracket R ^ β) := by ring
      _ = t ^ (-1 - 2 * s) * (R ^ α * R ^ (1 + 2 * s)) * bracket R ^ β := by rw [hh]; ring
      _ = _ := by rw [← Real.rpow_add hR, show α + (1 + 2 * s) = p by dsimp [p]; ring]
  have hbra : bracket a ≤ bracket R := by
    rw [← sq_le_sq₀ (bracket_pos _).le (bracket_pos _).le, bracket_sq, bracket_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    have h := pow_le_pow_left₀ ha₀.le hRA 2
    linarith
  have hbrR : bracket R ≤ 2 * bracket a := by
    rw [← sq_le_sq₀ (bracket_pos _).le (mul_nonneg (by norm_num) (bracket_pos _).le),
      mul_pow, bracket_sq, bracket_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    have h := pow_le_pow_left₀ hR.le hAR 2
    nlinarith
  obtain ⟨hpa, hpr⟩ := rpow_pair_compare ha₀ hRA hAR p
  obtain ⟨hba, hbr⟩ := rpow_pair_compare (bracket_pos a) hbra hbrR β
  have hP : a ^ p * bracket a ^ β ≤ A * (R ^ p * bracket R ^ β) := by
    exact (mul_le_mul hpa hba (bracket_rpow_nonneg _ _) (by positivity)).trans_eq
      (by dsimp only [A]; ring)
  have hQ : R ^ p * bracket R ^ β ≤ A * (a ^ p * bracket a ^ β) := by
    exact (mul_le_mul hpr hbr (bracket_rpow_nonneg _ _) (by positivity)).trans_eq
      (by dsimp only [A]; ring)
  let w := t ^ (-1 - 2 * s) * (a ^ p * bracket a ^ β)
  let wR := t ^ (-1 - 2 * s) * (R ^ p * bracket R ^ β)
  have hWₗ : w / A ≤ wR := by
    rw [div_le_iff₀ hA]
    exact (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg ht.le _)).trans_eq (by
      dsimp only [wR]
      ring)
  have hWᵤ : wR ≤ A * w :=
    (mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg ht.le _)).trans_eq (by
      dsimp only [w]
      ring)
  let D := 4 * x * (R ^ α * bracket R ^ β) * K.ang z
  have hcoeff : 0 ≤ 4 * x * (R ^ α * bracket R ^ β) :=
    mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hR.le _) (bracket_rpow_nonneg _ _))
  have hL : 4 * c * Real.pi ^ m * wR ≤ D := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow hcoeff)
    dsimp only [wR]
    rw [← mul_assoc (t ^ (-1 - 2 * s)), ← hrad]
    ring
  have hU : D ≤ 4 * C * wR := by
    refine (mul_le_mul_of_nonneg_left hu hcoeff).trans_eq ?_
    dsimp only [wR]
    rw [← mul_assoc (t ^ (-1 - 2 * s)), ← hrad]
    ring
  change (4 * c * Real.pi ^ m / A) * (t ^ (-1 - 2 * s) * a ^ p * bracket a ^ β) ≤
    D ∧ D ≤ (4 * C * A) * (t ^ (-1 - 2 * s) * a ^ p * bracket a ^ β)
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hWₗ (by positivity)).trans hL)
    dsimp only [w]
    ring
  · refine hU.trans ((mul_le_mul_of_nonneg_left hWᵤ (by positivity)).trans_eq ?_)
    dsimp only [w]
    ring

/-- A positive angular cutoff at most `π/2` is equivalent to a cone in
the Carleman variables. Its complement is a plane ball of radius
proportional to the collision length. -/
theorem carlemanAngle_le_iff_mul_le {t a θ₀ : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ ≤ Real.pi / 2) :
    let R := Real.sqrt (t ^ 2 + a ^ 2)
    let L := Real.sqrt ((1 + Real.cos θ₀) / (1 - Real.cos θ₀))
    1 ≤ L ∧
      (Real.arccos ((a ^ 2 - t ^ 2) / R ^ 2) ≤ θ₀ ↔ L * t ≤ a) := by
  let z := Real.cos θ₀
  let R := Real.sqrt (t ^ 2 + a ^ 2)
  let x := (a ^ 2 - t ^ 2) / R ^ 2
  let θ := Real.arccos x
  let L := Real.sqrt ((1 + z) / (1 - z))
  have hθπ : θ₀ ≤ Real.pi := by linarith [Real.pi_pos]
  have hz₁ : z < 1 := by
    have h := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show θ₀ ∈ Icc 0 Real.pi from ⟨hθ₀.le, hθπ⟩) hθ₀
    simpa only [z, Real.cos_zero] using h
  have hz₀ : 0 ≤ z := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) hθ₁
  have hz : 0 < 1 - z := sub_pos.mpr hz₁
  have hL₀ : 0 ≤ L := Real.sqrt_nonneg _
  have hL : L ^ 2 = (1 + z) / (1 - z) :=
    Real.sq_sqrt (div_nonneg (by linarith) hz.le)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR' : R ^ 2 = t ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [x]
    constructor
    · rw [le_div_iff₀ (sq_pos_of_pos hR), hR']
      nlinarith [sq_nonneg a]
    · rw [div_le_iff₀ (sq_pos_of_pos hR), hR']
      nlinarith [sq_nonneg t]
  change 1 ≤ L ∧ (θ ≤ θ₀ ↔ L * t ≤ a)
  refine ⟨?_, ?_⟩
  · rw [← sq_le_sq₀ zero_le_one hL₀, one_pow, hL, le_div_iff₀ hz]
    linarith
  · have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have haeq : θ ≤ θ₀ ↔ z ≤ x := by
      have h := Real.strictAntiOn_cos.le_iff_ge
        (show θ₀ ∈ Icc 0 Real.pi from ⟨hθ₀.le, hθπ⟩)
        (show θ ∈ Icc 0 Real.pi from ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
      simpa only [hcos, z] using h.symm
    rw [haeq, ← sq_le_sq₀ (mul_nonneg hL₀ ht.le) ha, mul_pow, hL]
    dsimp only [x]
    rw [le_div_iff₀ (sq_pos_of_pos hR), hR', div_mul_eq_mul_div, div_le_iff₀ hz]
    constructor <;> intro h <;> linarith

/-- The angular asymptotic in AMUXY (1.2) supplies two-sided power
bounds on a positive interval contained in the forward hemisphere. -/
theorem exists_angular_power_bounds_of_tendsto (K : CollisionKernel 3) (s b₀ : ℝ)
    (hb₀ : 0 < b₀)
    (h : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ θ₀ ∈ Ioc (0 : ℝ) (Real.pi / 2), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
        K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
  have hl := h.eventually (eventually_gt_nhds (show b₀ / 2 < b₀ by linarith))
  have hu := h.eventually (eventually_lt_nhds (show b₀ < 2 * b₀ by linarith))
  have hmem : {θ : ℝ | b₀ / 2 < θ ^ (2 + 2 * s) * K.ang (Real.cos θ) ∧
       θ ^ (2 + 2 * s) * K.ang (Real.cos θ) < 2 * b₀} ∈ 𝓝[>] 0 := hl.and hu
  obtain ⟨δ, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hmem
  let θ₀ := min δ (Real.pi / 2)
  refine ⟨θ₀, ⟨lt_min hd (by positivity), min_le_right _ _⟩, b₀ / 2, 2 * b₀,
    by positivity, by positivity, fun θ hθ => ?_⟩
  have hp := Real.rpow_pos_of_pos hθ.1 (2 + 2 * s)
  have hθ' := hsub (show θ ∈ Ioc 0 δ from ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩)
  change b₀ / 2 < θ ^ (2 + 2 * s) * K.ang (Real.cos θ) ∧
    θ ^ (2 + 2 * s) * K.ang (Real.cos θ) < 2 * b₀ at hθ'
  rw [show -2 - 2 * s = -(2 + 2 * s) by ring, Real.rpow_neg hθ.1.le,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hp, le_div_iff₀ hp]
  simpa only [mul_comm] using And.intro hθ'.1.le hθ'.2.le

/-- In Carleman coordinates the relative speed is the hypotenuse of the
longitudinal and transverse lengths. -/
theorem norm_smul_add_eq_sqrt_of_mem_orthogonal {d : ℕ} {e y : Vel d}
    (he : ‖e‖ = 1) (hy : y ∈ (ℝ ∙ e)ᗮ) (t : ℝ) :
    ‖t • e + y‖ = Real.sqrt (t ^ 2 + ‖y‖ ^ 2) := by
  have hi : ⟪t • e, y⟫ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, mul_zero]
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    norm_add_sq_real, hi, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- On the cone associated with the angular cutoff, the density in the
polar Carleman formula is bounded above and below by the model plane
weight. The constants are independent of the collision coordinates. -/
theorem exists_carlemanDensity_comparable_on_cone (K : CollisionKernel 3)
    {s α β θ₀ c C : ℝ} (hs : 0 ≤ s) (hθ₀ : θ₀ ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β)
    (hang : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    let L := Real.sqrt ((1 + Real.cos θ₀) / (1 - Real.cos θ₀))
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (e y : Vel 3) (t : ℝ),
      ‖e‖ = 1 → y ∈ (ℝ ∙ e)ᗮ → 0 < t → L * t ≤ ‖y‖ →
      let r := ‖t • e + y‖
      let W := t ^ (-1 - 2 * s) * ‖y‖ ^ (α + 1 + 2 * s) * bracket y ^ β
      let D := 4 * (t / r) * K.kin r * K.ang ((‖y‖ ^ 2 - ‖t • e‖ ^ 2) / r ^ 2)
      A * W ≤ D ∧ D ≤ B * W := by
  let M := (2 : ℝ) ^ |α + 1 + 2 * s| * 2 ^ |β|
  refine ⟨4 * c * Real.pi ^ (-2 - 2 * s) / M, 4 * C * M, ?_, ?_,
    fun e y t he hy ht hy' => ?_⟩
  · unfold M
    positivity
  · unfold M
    positivity
  let R := Real.sqrt (t ^ 2 + ‖y‖ ^ 2)
  let θ := Real.arccos ((‖y‖ ^ 2 - t ^ 2) / R ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hcone := carlemanAngle_le_iff_mul_le ht (norm_nonneg y) hθ₀.1 hθ₀.2
  have hθ : θ ≤ θ₀ := hcone.2.mpr hy'
  have hty : t ≤ ‖y‖ :=
    (le_mul_of_one_le_left ht.le hcone.1).trans hy'
  have hθpos : 0 < θ := (carlemanAngle_mem_and_sin_half ht hty).1.1
  have hangular := hang θ ⟨hθpos, hθ⟩
  have hbr : bracket ‖y‖ = bracket y := by
    simp [bracket]
  have htsq : ‖t • e‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  simp only [norm_smul_add_eq_sqrt_of_mem_orthogonal he hy, htsq]
  change _ * (t ^ (-1 - 2 * s) * ‖y‖ ^ (α + 1 + 2 * s) * bracket y ^ β) ≤
      4 * (t / R) * K.kin R * K.ang ((‖y‖ ^ 2 - t ^ 2) / R ^ 2) ∧ _
  rw [hkin _ hR, ← hbr]
  exact carlemanDensity_power_bracket_comparable K hs ht hty hc.le hC.le hangular.1 hangular.2

/-- Radial factors with power and bracket weights respect a factor-two
change of the positive relative speed. -/
theorem radial_power_bracket_le_of_le_of_le_two_mul {r R : ℝ}
    (hr : 0 < r) (h : r ≤ R) (h₂ : R ≤ 2 * r) (α β : ℝ) :
    R ^ α * bracket R ^ β ≤ (2 ^ |α| * 2 ^ |β|) * (r ^ α * bracket r ^ β) := by
  have hR := hr.trans_le h
  have hbr : bracket r ≤ bracket R := by
    rw [← sq_le_sq₀ (bracket_pos _).le (bracket_pos _).le, bracket_sq, bracket_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [pow_le_pow_left₀ hr.le h 2]
  have hbr₂ : bracket R ≤ 2 * bracket r := by
    rw [← sq_le_sq₀ (bracket_pos _).le (mul_nonneg (by norm_num) (bracket_pos _).le),
      mul_pow, bracket_sq, bracket_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [pow_le_pow_left₀ hR.le h₂ 2]
  exact (mul_le_mul (rpow_pair_compare hr h h₂ α).2
    (rpow_pair_compare (bracket_pos _) hbr hbr₂ β).2
    (bracket_rpow_nonneg _ _) (by positivity)).trans_eq (by ring)

end KineticTheory.Boltzmann
