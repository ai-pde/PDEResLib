import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.Interface

/-!
# The parameters of the Landau implosion

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981. This file collects the
parameter choices of the paper and proves the arithmetic constraints they satisfy.

| Parameter | Value / constraint | Paper |
|---|---|---|
| `γ` | `√3 < γ ≤ 2` | Theorem 1.1 |
| `r` | `(γ+3)/(γ+2) < r < r* = 3 − √3` (paper: `r ∈ (r* − 0.01, r*)`) | Thm. 1.1, Rem. 2.5 |
| `ω` | `γ + 2 − (γ+3)/r ∈ (0, 0.06)` | (2.11a), Remark 2.5 |
| `η̄` | `−3 + 6(r − 1)` | (2.31) |
| `η_` | `4ωr < η̄ − η_ < (1 + ω)r/2` | (2.42a)–(2.42b), (8.1), (9.6) |
| `λ_η, λ₁, λ_s, λ_u` | `ω < λ₁ < λ_{η_}`, `(2/3 − ℓ)ω < λ_s < λ_u < (2/3)ω` | (2.42c), (9.9) |
| `ℓ` | `10⁻⁴ < min(2/3 − 1/2, 1/10)` | (2.33a), (9.46) |
| `ℓ_r` | `c̄_x/ω = 1/(rω) > 2`, `rℓ_r = 1/ω > 2` | (2.43a), (2.44) |
| `ε₀, R₀` | `ε₀ = δ`, `R₀ = δ^{−ℓ_r} ≥ 1` | (2.43a) |
| `k_L` | `2d + 16 = 22` | (4.36a), Theorem 8.1 |
| `l` | `3(r − 1) < l ≤ 100` | (9.15a), Proposition 10.2 |

The key fact `(γ + 3)/(γ + 2) < 3 − √3 ⟺ γ > √3` (`typeII_window_iff`) is why BCGJVY need
`γ > √3`: the profiles of Shao–Wang–Wei–Zhang only exist for `r < r*` (BCGJVY, after Remark 2.5:
"The limitation `r < r* = 3 − √3` is the only cause for the limitation `γ > √3`").

All statements of this file are proved.
-/

open Real

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

/-- `r* = 3 − √3`, the supremum of the blowup speeds of the Shao–Wang–Wei–Zhang profiles. -/
def rStar : ℝ := 3 - √3

/-- `k_L = 2d + 16` with `d = 3` (BCGJVY (4.36a), Theorem 8.1). -/
def kL : ℕ := 2 * 3 + 16

/-- `kL` equals `22`. -/
theorem kL_eq : kL = 22 := rfl

/-- `k_L ≥ d` (used in Lemma 10.5) and `k_L − 3 ≥ 2d` (Sobolev in the proof of Theorem 8.1). -/
theorem kL_ge : 3 ≤ kL ∧ 2 * 3 ≤ kL - 3 := by decide

/-- The exponent `l` of the spatial decay `⟨X⟩^{−l}` of the initial micro-perturbation
(BCGJVY (9.15a)): `l = 3(r − 1) + 1`. -/
def lInit (r : ℝ) : ℝ := 3 * (r - 1) + 1

/-- `3 * (r - 1)` is strictly less than `lInit r`. -/
theorem lInit_gt (r : ℝ) : 3 * (r - 1) < lInit r := by unfold lInit; linarith

/-! ### `√3` -/

/-- `(1732 : ℝ) / 1000` is strictly less than `√3`. -/
theorem sqrt_three_gt : (1732 : ℝ) / 1000 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- `√3` is strictly less than `(17321 : ℝ) / 10000`. -/
theorem sqrt_three_lt : √3 < (17321 : ℝ) / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `√3 ^ 2` equals `3`. -/
theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `(1267 : ℝ) / 1000` is strictly less than `rStar` and `rStar` is strictly less than `(1268 :
ℝ) / 1000`. -/
theorem rStar_bounds : (1267 : ℝ) / 1000 < rStar ∧ rStar < (1268 : ℝ) / 1000 := by
  unfold rStar; constructor <;> linarith [sqrt_three_gt, sqrt_three_lt]

/-- `rStar` is strictly less than `4 / 3`. -/
theorem rStar_lt_four_thirds : rStar < 4 / 3 := by linarith [rStar_bounds.2]

/-- **Why `γ > √3`**: `(γ + 3)/(γ + 2) < 3 − √3 ⟺ γ > √3` (for `γ > −2`), because
`(3 − √3)(γ + 2) − (γ + 3) = (2 − √3)(γ − √3)`. -/
theorem typeII_window_iff {γ : ℝ} (hγ : -2 < γ) : (γ + 3) / (γ + 2) < rStar ↔ √3 < γ := by
  have h2 : 0 < γ + 2 := by linarith
  have hs : 0 < 2 - √3 := by linarith [sqrt_three_lt]
  have key : rStar * (γ + 2) - (γ + 3) = (2 - √3) * (γ - √3) := by
    unfold rStar; nlinarith [sqrt_three_sq]
  rw [div_lt_iff₀ h2]
  constructor
  · intro h
    have : 0 < (2 - √3) * (γ - √3) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 hs
    linarith
  · intro h
    have : 0 < (2 - √3) * (γ - √3) := mul_pos hs (by linarith)
    linarith

/-! ### The admissible range of `(γ, r)` -/

/-- The range of `(γ, r)` covered by BCGJVY Theorem 1.1: `√3 < γ ≤ 2` and
`(γ + 3)/(γ + 2) < r < 3 − √3` (`ω > 0` and `r` below the supremum of the profile speeds). -/
structure Admissible (γ r : ℝ) : Prop where
  /-- `√3` is strictly less than `γ`. -/
  sqrt3_lt : √3 < γ
  /-- `γ` is bounded above by `2`. -/
  le_two : γ ≤ 2
  /-- `(γ + 3) / (γ + 2)` is strictly less than `r`. -/
  typeII : (γ + 3) / (γ + 2) < r
  /-- `r` is strictly less than `rStar`. -/
  lt_rStar : r < rStar

namespace Admissible

variable {γ r : ℝ} (h : Admissible γ r)
include h

/-- `1` is strictly less than `γ`. -/
theorem one_lt_γ : 1 < γ := by linarith [h.sqrt3_lt, sqrt_three_gt]

/-- `γ` is positive. -/
theorem γ_pos : 0 < γ := by linarith [h.one_lt_γ]

/-- `1` is strictly less than `r`. -/
theorem one_lt_r : 1 < r := by
  have h2 : 0 < γ + 2 := by linarith [h.γ_pos]
  have : 1 < (γ + 3) / (γ + 2) := by rw [one_lt_div h2]; linarith
  linarith [h.typeII]

/-- `r` is positive. -/
theorem r_pos : 0 < r := by linarith [h.one_lt_r]

/-- `r` is strictly less than `4 / 3`. -/
theorem r_lt_four_thirds : r < 4 / 3 := lt_trans h.lt_rStar rStar_lt_four_thirds

/-- `r` is strictly less than `3 / 2`. -/
theorem r_lt_three_halves : r < 3 / 2 := by linarith [h.r_lt_four_thirds]

/-- `r` is strictly less than `2`. -/
theorem r_lt_two : r < 2 := by linarith [h.r_lt_four_thirds]

/-- `ω > 0` (Type II scaling, (2.11a)). -/
theorem omega_pos : 0 < omega γ r :=
  (omega_pos_iff (by linarith [h.γ_pos]) h.r_pos).2 h.typeII

/-- `ω < 1/7`: the window (9.6) for `η_` is non-empty. -/
theorem omega_lt_one_seventh : omega γ r < 1 / 7 :=
  KineticTheory.Implosion.omega_lt_one_seventh h.le_two h.one_lt_r h.lt_rStar

/-- `ω ≤ 4 − 5/r` (`ω` is increasing in `γ` and `γ ≤ 2`). -/
theorem omega_le : omega γ r ≤ 4 - 5 / r := by
  have hr0 := h.r_pos
  have h1 : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one hr0]; exact h.one_lt_r
  have h2 : γ * (1 - 1 / r) ≤ 2 * (1 - 1 / r) := mul_le_mul_of_nonneg_right h.le_two h1.le
  have he : omega γ r = γ * (1 - 1 / r) + 2 - 3 / r := by unfold omega; field_simp; ring
  have he2 : 4 - 5 / r = 2 * (1 - 1 / r) + 2 - 3 / r := by ring
  rw [he, he2]; linarith

/-- **BCGJVY Remark 2.5** (`ω < 0.06`), for every admissible `(γ, r)`. -/
theorem omega_lt : omega γ r < 3 / 50 := by
  have hr0 := h.r_pos
  have h5 : 5 / r > 197 / 50 := by
    rw [gt_iff_lt, lt_div_iff₀ hr0]; linarith [h.lt_rStar, rStar_bounds.2]
  linarith [h.omega_le]

/-- `r(1 + ω) = (γ + 3)(r − 1)`. -/
theorem r_mul_one_add_omega : r * (1 + omega γ r) = (γ + 3) * (r - 1) := by
  have := h.r_pos.ne'
  unfold omega; field_simp; ring

/-- `ℓ_r = 1/(rω) > 2` ((2.44); in fact `ℓ_r > 12`). -/
theorem two_lt_ellR : 2 < ellR γ r := by
  have hω := h.omega_pos
  have hr0 := h.r_pos
  have hrω : r * omega γ r < 1 / 2 := by
    have : r * omega γ r < 2 * (3 / 50) :=
      mul_lt_mul'' h.r_lt_two h.omega_lt hr0.le hω.le
    linarith
  unfold ellR
  rw [div_div, lt_div_iff₀ (mul_pos hr0 hω)]
  linarith

/-- `ellR γ r` is positive. -/
theorem ellR_pos : 0 < ellR γ r := by linarith [h.two_lt_ellR]

end Admissible

/-! ### Consequences used in the bootstrap -/

/-- `R₀ = δ^{−ℓ_r} ≥ 1` for `0 < δ ≤ 1` (2.43a). -/
theorem one_le_R0 {γ r δ : ℝ} (hℓ : 0 ≤ ellR γ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ δ ^ (-ellR γ r) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)

/-- `ℓ = 10⁻⁴ < min(2/3 − 1/2, 1/10)` (9.46). -/
theorem ell_lt : ell < 2 / 3 - 1 / 2 ∧ ell < 1 / 10 := by
  unfold ell; constructor <;> norm_num

/-- `ell` is positive. -/
theorem ell_pos : 0 < ell := by unfold ell; norm_num

/-- (2.42a): `η̄ − η > 4ωr` gives `λ_η = (c̄_x/4)(η̄ − η) > ω`. -/
theorem omega_lt_lamEta (B : Background) {w η : ℝ} (h : 4 * w * B.r < etaBar B.r - η) :
    w < B.lamEta η := by
  have hr : 0 < B.r := by linarith [B.P.one_lt_r]
  unfold Background.lamEta
  rw [show B.cx / 4 * (etaBar B.r - η) = (etaBar B.r - η) / (4 * B.r) by
    simp only [Background.cx]; field_simp]
  rw [lt_div_iff₀ (by positivity)]; linarith

/-- **The parameters of the stability argument** (BCGJVY §2.5.1, (9.6), (9.9)), for given `k` and
`ν ∈ (0, 1]`: `η_` the midpoint of the window (9.6), `λ₁` the midpoint of `(ω, λ_{η_})`,
`λ_s = (2/3 − ℓ/2)ω`, `λ_u = (2/3 − ℓ/4)ω`. -/
def mkParameters (B : Background) (Q : CollisionOperator) (hω : 0 < omega Q.γ B.r)
    (hω7 : omega Q.γ B.r < 1 / 7) (k : ℕ) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    Parameters B Q :=
  have hr : 0 < B.r := by linarith [B.P.one_lt_r]
  have hwin : 4 * omega Q.γ B.r * B.r <
      etaBar B.r - (etaBar B.r - (4 * omega Q.γ B.r * B.r + (1 + omega Q.γ B.r) * B.r / 2) / 2) ∧
      etaBar B.r - (etaBar B.r - (4 * omega Q.γ B.r * B.r + (1 + omega Q.γ B.r) * B.r / 2) / 2)
        < (1 + omega Q.γ B.r) * B.r / 2 := by
    constructor <;> nlinarith
  have hlam := omega_lt_lamEta B hwin.1
  { k := k
    ν := ν
    ν_pos := hν
    ν_le_one := hν1
    omega_pos := hω
    etaLow := etaBar B.r - (4 * omega Q.γ B.r * B.r + (1 + omega Q.γ B.r) * B.r / 2) / 2
    etaLow_gt := hwin.1
    etaLow_lt := hwin.2
    lam1 := (omega Q.γ B.r + B.lamEta
      (etaBar B.r - (4 * omega Q.γ B.r * B.r + (1 + omega Q.γ B.r) * B.r / 2) / 2)) / 2
    lamS := (2 / 3 - ell / 2) * omega Q.γ B.r
    lamU := (2 / 3 - ell / 4) * omega Q.γ B.r
    lam1_gt := by linarith
    lam1_lt := by linarith
    lamS_gt := by have := ell_pos; nlinarith
    lamS_lt := by have := ell_pos; nlinarith
    lamU_lt := by have := ell_pos; nlinarith }

/-- The window (8.1) for `η_` follows from the `Parameters` (used to build
`CollisionYEstimates`). -/
theorem parameters_etaLow_window {B : Background} {Q : CollisionOperator} (P : Parameters B Q) :
    P.etaLow < etaBar B.r ∧ etaBar B.r - P.etaLow ≤ (1 + omega Q.γ B.r) * B.r / 2 := by
  have hr : 0 < B.r := by linarith [B.P.one_lt_r]
  have h1 := P.etaLow_gt
  have h2 : 0 < 4 * omega Q.γ B.r * B.r := by have := P.omega_pos; positivity
  exact ⟨by linarith, P.etaLow_lt.le⟩

end KineticTheory.Landau.Implosion

end
