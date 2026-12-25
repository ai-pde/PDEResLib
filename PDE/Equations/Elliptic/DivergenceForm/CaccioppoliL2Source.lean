import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Caccioppoli inequalities for bounded measurable (non-symmetric) coefficients

For a weak solution `u` (weak gradient `p`) of the divergence-form equation
`−Σᵢⱼ ∂ᵢ(aᵢⱼ ∂ⱼu) = f` on a measurable set `U ⊆ ℝᵈ`, with **bounded measurable coefficients**
`|aᵢⱼ| ≤ Λ` (no symmetry assumed) and ellipticity `λ|ξ|² ≤ Σ aᵢⱼ ξᵢ ξⱼ`, tested against `η² u`
for a cutoff `η`, `η ≡ 1` on `W ⊆ U`, `|Dη| ≤ C₀` (**tested identity**)

  `∫_U Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη u + η² pⱼ) = ∫_U f η² u`,

Young's inequality gives (`caccioppoli_general`)

  `∫_W |Du|² ≤ (2/λ) [ (2 d² Λ² C₀²/λ) ∫_U u² + ∫_U f η² u ]`.

Corollaries:
* `caccioppoli_homogeneous` (`f = 0`): `∫_W |Du|² ≤ (4 d² Λ² C₀²/λ²) ∫_U u²`, which on
  `W = B(y,r) ⊆ U = B(y,2r)` with `|Dη| ≤ C₀/r` is the scale-invariant estimate
  `∫_{B_r} |Du|² ≤ C r⁻² ∫_{B_{2r}} u²` (`caccioppoli_ball_nonsymm`);
* `caccioppoli_L2_source` (`0 ≤ η ≤ 1`): `∫_W |Du|² ≤ (2/λ)[(2d²Λ²C₀²/λ + 1/2) ∫_U u² + ½ ∫_U f²]`;
* `caccioppoli_L2_source_self` (`f = u`, the equation `Lu − u = 0`):
  `∫_W |Du|² ≤ (2/λ)(2d²Λ²C₀²/λ + 1) ∫_U u²`.

As in `CaccioppoliInequality.lean` and `CaccioppoliBall.lean`, the weak solution enters through its
weak gradient `p` and the weak formulation already tested against `η² u` (product rule applied);
the admissibility of `η² u ∈ H¹₀(U)` and the product rule are the standard inputs recorded as gaps
there. The formalized content is the quantitative chain, here **without** the symmetry of `A`:
the cross term is controlled by the entrywise bound and `(Σᵢ|pᵢ|)² ≤ d Σᵢ pᵢ²`.
-/

open MeasureTheory

namespace Elliptic

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `(Σᵢ |vᵢ|)² ≤ d Σᵢ vᵢ²`. -/
theorem sq_sum_abs_le_card_mul_sum_sq (v : Fin d → ℝ) :
    (∑ i, |v i|) ^ 2 ≤ d * ∑ i, v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith [h]

/-- **Entrywise Cauchy–Schwarz for the coefficient form**: if `|aᵢⱼ| ≤ Λ` and `|ζ|² ≤ C₀²`,

  `(Σᵢⱼ aᵢⱼ ξᵢ ζⱼ)² ≤ d² Λ² |ξ|² C₀²`. -/
theorem sq_sum_coeff_bilin_le {a : Fin d → Fin d → ℝ} {Lam : ℝ}
    (hbound : ∀ i j, |a i j| ≤ Lam) (ξ ζ : Fin d → ℝ) {C₀ : ℝ} (hζ : ∑ j, ζ j ^ 2 ≤ C₀ ^ 2) :
    (∑ i, ∑ j, a i j * ξ i * ζ j) ^ 2 ≤ (d : ℝ) ^ 2 * Lam ^ 2 * (∑ i, ξ i ^ 2) * C₀ ^ 2 := by
  set c := ∑ i, ∑ j, a i j * ξ i * ζ j with hc
  set A := ∑ i, |ξ i| with hA
  set B := ∑ j, |ζ j| with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  have habs : |c| ≤ Lam * (A * B) := by
    calc |c| ≤ ∑ i, |∑ j, a i j * ξ i * ζ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |a i j * ξ i * ζ j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, Lam * |ξ i| * |ζ j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hbound i j) (abs_nonneg _)) (abs_nonneg _)
      _ = Lam * (A * B) := by
          rw [hA, hB, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hA2 : A ^ 2 ≤ d * ∑ i, ξ i ^ 2 := sq_sum_abs_le_card_mul_sum_sq ξ
  have hB2 : B ^ 2 ≤ d * C₀ ^ 2 :=
    (sq_sum_abs_le_card_mul_sum_sq ζ).trans (mul_le_mul_of_nonneg_left hζ (Nat.cast_nonneg _))
  have hξ0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  calc c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    _ ≤ (Lam * (A * B)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = Lam ^ 2 * (A ^ 2 * B ^ 2) := by ring
    _ ≤ Lam ^ 2 * ((d * ∑ i, ξ i ^ 2) * (d * C₀ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul hA2 hB2 (sq_nonneg _) (by positivity)
    _ = (d : ℝ) ^ 2 * Lam ^ 2 * (∑ i, ξ i ^ 2) * C₀ ^ 2 := by ring

/-- **Pointwise Young bound for the cross term** (bounded measurable coefficients `|aᵢⱼ| ≤ Λ`,
ellipticity constant `λ`, `|Dη|² ≤ C₀²`):

  `0 ≤ Σᵢⱼ aᵢⱼ pᵢ (2 η ∂ⱼη u) + (λ/2) η² |p|² + (2 d² Λ² C₀²/λ) u²`. -/
theorem caccioppoli_cross_pointwise {a : Fin d → Fin d → ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ i j, |a i j| ≤ Lam)
    (p Dη : Fin d → ℝ) (η u C₀ : ℝ) (hDη : ∑ i, Dη i ^ 2 ≤ C₀ ^ 2) :
    0 ≤ (∑ i, ∑ j, a i j * p i * (2 * η * Dη j * u)) +
      (lam / 2 * (η ^ 2 * ∑ i, p i ^ 2) + 2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam * u ^ 2) := by
  set sp2 := ∑ i, p i ^ 2 with hsp2
  have hsp2_nn : 0 ≤ sp2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcross_sq : (∑ i, ∑ j, a i j * p i * Dη j) ^ 2 ≤ (d : ℝ) ^ 2 * Lam ^ 2 * sp2 * C₀ ^ 2 :=
    sq_sum_coeff_bilin_le hbound p Dη hDη
  have hcross_rw : ∑ i, ∑ j, a i j * p i * (2 * η * Dη j * u) =
      2 * η * u * ∑ i, ∑ j, a i j * p i * Dη j := by
    trans ∑ i, ∑ j, (2 * η * u * (a i j * p i * Dη j))
    · congr 1; ext i; congr 1; ext j; ring
    · simp only [← Finset.mul_sum]
  rw [hcross_rw]
  have hKform : 2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam =
      2 * ((d : ℝ) ^ 2 * Lam ^ 2) * C₀ ^ 2 / lam := by ring
  rw [hKform]
  set c := ∑ i, ∑ j, a i j * p i * Dη j with hc
  set K := (d : ℝ) ^ 2 * Lam ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  rcases eq_or_lt_of_le hsp2_nn with hsp2_zero | hsp2_pos
  · have hc0 : c = 0 := by
      have hle : c ^ 2 ≤ K * 0 * C₀ ^ 2 := hsp2_zero ▸ hcross_sq
      have : K * 0 * C₀ ^ 2 = 0 := by ring
      rw [this] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg c))
    rw [hc0, ← hsp2_zero]
    have : 0 ≤ 2 * K * C₀ ^ 2 / lam * u ^ 2 := by positivity
    nlinarith
  · suffices h : 0 ≤ (2 * η * u * c +
        (lam / 2 * (η ^ 2 * sp2) + 2 * K * C₀ ^ 2 / lam * u ^ 2)) * (2 * lam * sp2) from
      nonneg_of_mul_nonneg_left h (by positivity)
    have halg : (2 * η * u * c +
        (lam / 2 * (η ^ 2 * sp2) + 2 * K * C₀ ^ 2 / lam * u ^ 2)) * (2 * lam * sp2) =
      (lam * η * sp2 + 2 * u * c) ^ 2 + 4 * u ^ 2 * (K * C₀ ^ 2 * sp2 - c ^ 2) := by
      field_simp; ring
    rw [halg]
    have h1 := sq_nonneg (lam * η * sp2 + 2 * u * c)
    have h2 : 0 ≤ 4 * u ^ 2 * (K * C₀ ^ 2 * sp2 - c ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith

set_option maxHeartbeats 800000 in
/-- **General Caccioppoli estimate** (bounded measurable coefficients). If `u` (weak gradient `p`)
solves `−div(A Du) = f` weakly on `U`, tested against `η² u` for a cutoff `η` with `η ≡ 1` on
`W ⊆ U`, `|Dη| ≤ C₀`, and `λ|ξ|² ≤ Aξ·ξ`, `|aᵢⱼ| ≤ Λ` on `U`, then

  `∫_W |p|² ≤ (2/λ) [ (2 d² Λ² C₀²/λ) ∫_U u² + ∫_U f η² u ]`. -/
theorem caccioppoli_general {X : Type*} [MeasureSpace X] {U W : Set X}
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hWU : W ⊆ U)
    (a : X → Fin d → Fin d → ℝ) (lam Lam : ℝ) (hlam : 0 < lam)
    (hell_lower : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hbound : ∀ x ∈ U, ∀ i j, |a x i j| ≤ Lam)
    (u f : X → ℝ) (p : X → Fin d → ℝ)
    (hu2 : IntegrableOn (fun x => u x ^ 2) U)
    (η : X → ℝ) (Dη : X → Fin d → ℝ) (C₀ : ℝ) (hη1 : ∀ x ∈ W, η x = 1)
    (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ C₀ ^ 2)
    (hint_quad : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) U)
    (hint_cross : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) U)
    (hint_eta2p2 : IntegrableOn (fun x => η x ^ 2 * ∑ i, p x i ^ 2) U)
    -- the tested identity `∫ Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη u + η² pⱼ) = ∫ f η² u`
    (htested : ∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x + η x ^ 2 * p x j)
      = ∫ x in U, f x * (η x ^ 2 * u x)) :
    ∫ x in W, ∑ i, p x i ^ 2 ≤
      2 / lam * (2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam * (∫ x in U, u x ^ 2) +
        ∫ x in U, f x * (η x ^ 2 * u x)) := by
  set Ip := ∫ x in U, η x ^ 2 * ∑ i, p x i ^ 2 with hIp
  set Iu := ∫ x in U, u x ^ 2 with hIu
  have hIu_nn : 0 ≤ Iu := setIntegral_nonneg hU fun x _ => sq_nonneg _
  /- (1) split the tested identity -/
  have hsplit : (∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) +
      (∫ x in U, ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) =
      ∫ x in U, f x * (η x ^ 2 * u x) := by
    rw [← htested, ← integral_add hint_cross hint_quad]
    refine setIntegral_congr_fun hU fun x _ => ?_
    simp only [← Finset.sum_add_distrib, ← mul_add]
  /- (2) ellipticity: λ Ip ≤ ∫ η² a p p -/
  have hlower : lam * Ip ≤ ∫ x in U, ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j) := by
    rw [hIp, ← integral_const_mul]
    refine setIntegral_mono_on (hint_eta2p2.const_mul _) hint_quad hU fun x hx => ?_
    have hfact : ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j) =
        η x ^ 2 * ∑ i, ∑ j, a x i j * p x i * p x j := by
      trans ∑ i, ∑ j, (η x ^ 2 * (a x i j * p x i * p x j))
      · congr 1; ext i; congr 1; ext j; ring
      · simp only [← Finset.mul_sum]
    rw [hfact]
    calc lam * (η x ^ 2 * ∑ i, p x i ^ 2) = η x ^ 2 * (lam * ∑ i, p x i ^ 2) := by ring
      _ ≤ η x ^ 2 * ∑ i, ∑ j, a x i j * p x i * p x j :=
          mul_le_mul_of_nonneg_left (hell_lower x hx (p x)) (sq_nonneg _)
  set S := ∫ x in U, f x * (η x ^ 2 * u x) with hS
  set K := 2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam with hK
  /- (3) the cross term: −∫ cross ≤ (λ/2) Ip + K Iu -/
  have hcross : -(∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) ≤
      lam / 2 * Ip + K * Iu := by
    have hpw : ∀ x ∈ U, 0 ≤ (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) +
        (lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + K * u x ^ 2) :=
      fun x hx => caccioppoli_cross_pointwise hlam (hbound x hx) (p x) (Dη x) (η x) (u x) C₀
        (hDη_bd x)
    have hint_c1 : IntegrableOn (fun x => lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2)) U :=
      hint_eta2p2.const_mul _
    have hint_c2 : IntegrableOn (fun x => K * u x ^ 2) U := hu2.const_mul _
    have hint_c12 : IntegrableOn (fun x => lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + K * u x ^ 2) U :=
      hint_c1.add hint_c2
    have hnn : (0 : ℝ) ≤ ∫ x in U, ((∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) +
        (lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + K * u x ^ 2)) :=
      setIntegral_nonneg hU hpw
    have h1 : ∫ x in U, ((∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) +
        (lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + K * u x ^ 2)) =
        (∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) +
        ∫ x in U, (lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + K * u x ^ 2) :=
      integral_add hint_cross hint_c12
    have h2 : ∫ x in U, (lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + K * u x ^ 2) =
        (∫ x in U, lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2)) + ∫ x in U, K * u x ^ 2 :=
      integral_add hint_c1 hint_c2
    have h3 : ∫ x in U, lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) = lam / 2 * Ip :=
      integral_const_mul _ _
    have h4 : ∫ x in U, K * u x ^ 2 = K * Iu := integral_const_mul _ _
    rw [h1, h2, h3, h4] at hnn
    linarith
  /- (4) absorb -/
  have hIp_bd : Ip ≤ 2 / lam * (K * Iu + S) := by
    have hhalf : lam / 2 * Ip ≤ K * Iu + S := by linarith
    have h2lam : 0 < lam / 2 := by linarith
    rw [show 2 / lam * (K * Iu + S) = (K * Iu + S) / (lam / 2) by field_simp]
    rw [le_div_iff₀ h2lam]
    linarith
  /- (5) restrict to W -/
  have hW_le : ∫ x in W, ∑ i, p x i ^ 2 ≤ Ip := by
    have heq : ∀ x ∈ W, ∑ i, p x i ^ 2 = η x ^ 2 * ∑ i, p x i ^ 2 := by
      intro x hx; rw [hη1 x hx]; ring
    rw [setIntegral_congr_fun hW heq]
    exact setIntegral_mono_set hint_eta2p2
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      hWU.eventuallyLE
  exact hW_le.trans hIp_bd

/-- **Homogeneous Caccioppoli inequality** (`−div(A Du) = 0`, bounded measurable coefficients):

  `∫_W |p|² ≤ (4 d² Λ² C₀²/λ²) ∫_U u²`. -/
theorem caccioppoli_homogeneous {X : Type*} [MeasureSpace X] {U W : Set X}
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hWU : W ⊆ U)
    (a : X → Fin d → Fin d → ℝ) (lam Lam : ℝ) (hlam : 0 < lam)
    (hell_lower : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hbound : ∀ x ∈ U, ∀ i j, |a x i j| ≤ Lam)
    (u : X → ℝ) (p : X → Fin d → ℝ)
    (hu2 : IntegrableOn (fun x => u x ^ 2) U)
    (η : X → ℝ) (Dη : X → Fin d → ℝ) (C₀ : ℝ) (hη1 : ∀ x ∈ W, η x = 1)
    (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ C₀ ^ 2)
    (hint_quad : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) U)
    (hint_cross : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) U)
    (hint_eta2p2 : IntegrableOn (fun x => η x ^ 2 * ∑ i, p x i ^ 2) U)
    (htested : ∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x + η x ^ 2 * p x j)
      = 0) :
    ∫ x in W, ∑ i, p x i ^ 2 ≤ 4 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * ∫ x in U, u x ^ 2 := by
  have h := caccioppoli_general hU hW hWU a lam Lam hlam hell_lower hbound u (fun _ => 0) p
    hu2 η Dη C₀ hη1 hDη_bd hint_quad hint_cross hint_eta2p2 (by simpa using htested)
  simp only [zero_mul, integral_zero, add_zero] at h
  calc ∫ x in W, ∑ i, p x i ^ 2
      ≤ 2 / lam * (2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam * ∫ x in U, u x ^ 2) := h
    _ = 4 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * ∫ x in U, u x ^ 2 := by
        field_simp
        ring

/-- **Scale-invariant Caccioppoli inequality on balls** (bounded measurable coefficients): on
`B(y,r) ⊆ B(y,2r)` with a cutoff `η ≡ 1` on `B(y,r)`, `|Dη| ≤ C₀/r`,

  `∫_{B(y,r)} |Du|² ≤ (4 d² Λ² C₀²/λ²) r⁻² ∫_{B(y,2r)} u²`. -/
theorem caccioppoli_ball_nonsymm (y : E) {r : ℝ} (hr : 0 < r)
    (a : E → Fin d → Fin d → ℝ) (lam Lam : ℝ) (hlam : 0 < lam)
    (hell_lower : ∀ x ∈ Metric.ball y (2 * r), ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hbound : ∀ x ∈ Metric.ball y (2 * r), ∀ i j, |a x i j| ≤ Lam)
    (u : E → ℝ) (p : E → Fin d → ℝ)
    (hu2 : IntegrableOn (fun x => u x ^ 2) (Metric.ball y (2 * r)))
    (η : E → ℝ) (Dη : E → Fin d → ℝ) (C₀ : ℝ) (hη1 : ∀ x ∈ Metric.ball y r, η x = 1)
    (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ (C₀ / r) ^ 2)
    (hint_quad : IntegrableOn
      (fun x => ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) (Metric.ball y (2 * r)))
    (hint_cross : IntegrableOn
      (fun x => ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) (Metric.ball y (2 * r)))
    (hint_eta2p2 : IntegrableOn (fun x => η x ^ 2 * ∑ i, p x i ^ 2) (Metric.ball y (2 * r)))
    (htested : ∫ x in Metric.ball y (2 * r),
      ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x + η x ^ 2 * p x j) = 0) :
    ∫ x in Metric.ball y r, ∑ i, p x i ^ 2 ≤
      4 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * r⁻¹ ^ 2 *
        ∫ x in Metric.ball y (2 * r), u x ^ 2 := by
  have h := caccioppoli_homogeneous Metric.isOpen_ball.measurableSet
    Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (by linarith)) a lam Lam hlam
    hell_lower hbound u p hu2 η Dη (C₀ / r) hη1 hDη_bd hint_quad hint_cross hint_eta2p2 htested
  have hr0 : r ≠ 0 := hr.ne'
  have heq : 4 * (d : ℝ) ^ 2 * Lam ^ 2 * (C₀ / r) ^ 2 / lam ^ 2 =
      4 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * r⁻¹ ^ 2 := by
    field_simp
  rw [heq] at h
  exact h

/-- **Caccioppoli inequality with an `L²` source** (`0 ≤ η ≤ 1`):

  `∫_W |p|² ≤ (2/λ) [ (2 d² Λ² C₀²/λ + 1/2) ∫_U u² + (1/2) ∫_U f² ]`. -/
theorem caccioppoli_L2_source {X : Type*} [MeasureSpace X] {U W : Set X}
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hWU : W ⊆ U)
    (a : X → Fin d → Fin d → ℝ) (lam Lam : ℝ) (hlam : 0 < lam)
    (hell_lower : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hbound : ∀ x ∈ U, ∀ i j, |a x i j| ≤ Lam)
    (u f : X → ℝ) (p : X → Fin d → ℝ)
    (hu2 : IntegrableOn (fun x => u x ^ 2) U) (hf2 : IntegrableOn (fun x => f x ^ 2) U)
    (η : X → ℝ) (Dη : X → Fin d → ℝ) (C₀ : ℝ)
    (hη01 : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (hη1 : ∀ x ∈ W, η x = 1)
    (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ C₀ ^ 2)
    (hint_quad : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) U)
    (hint_cross : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) U)
    (hint_eta2p2 : IntegrableOn (fun x => η x ^ 2 * ∑ i, p x i ^ 2) U)
    (hint_fu : IntegrableOn (fun x => f x * (η x ^ 2 * u x)) U)
    (htested : ∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x + η x ^ 2 * p x j)
      = ∫ x in U, f x * (η x ^ 2 * u x)) :
    ∫ x in W, ∑ i, p x i ^ 2 ≤
      2 / lam * ((2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam + 1 / 2) * (∫ x in U, u x ^ 2) +
        1 / 2 * ∫ x in U, f x ^ 2) := by
  have h := caccioppoli_general hU hW hWU a lam Lam hlam hell_lower hbound u f p hu2 η Dη C₀
    hη1 hDη_bd hint_quad hint_cross hint_eta2p2 htested
  set Iu := ∫ x in U, u x ^ 2 with hIu
  set If := ∫ x in U, f x ^ 2 with hIf
  /- the source term: ∫ f η² u ≤ ½ If + ½ Iu -/
  have hsource : ∫ x in U, f x * (η x ^ 2 * u x) ≤ 1 / 2 * If + 1 / 2 * Iu := by
    have hpt : ∀ x ∈ U, f x * (η x ^ 2 * u x) ≤ 1 / 2 * f x ^ 2 + 1 / 2 * u x ^ 2 := by
      intro x _
      have hη := hη01 x
      have h1 : η x ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
      have h0 : 0 ≤ η x ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (f x + u x), sq_nonneg (f x - u x),
        mul_nonneg h0 (sq_nonneg (f x - u x)), mul_nonneg h0 (sq_nonneg (f x + u x))]
    have hI : IntegrableOn (fun x => 1 / 2 * f x ^ 2 + 1 / 2 * u x ^ 2) U :=
      (hf2.const_mul _).add (hu2.const_mul _)
    calc ∫ x in U, f x * (η x ^ 2 * u x) ≤ ∫ x in U, (1 / 2 * f x ^ 2 + 1 / 2 * u x ^ 2) :=
          setIntegral_mono_on hint_fu hI hU hpt
      _ = 1 / 2 * If + 1 / 2 * Iu := by
          rw [integral_add (hf2.const_mul _) (hu2.const_mul _), integral_const_mul,
            integral_const_mul]
  have h2lam : 0 ≤ 2 / lam := by positivity
  calc ∫ x in W, ∑ i, p x i ^ 2
      ≤ 2 / lam * (2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iu +
          ∫ x in U, f x * (η x ^ 2 * u x)) := h
    _ ≤ 2 / lam * (2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iu + (1 / 2 * If + 1 / 2 * Iu)) :=
        mul_le_mul_of_nonneg_left (by linarith) h2lam
    _ = 2 / lam * ((2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam + 1 / 2) * Iu + 1 / 2 * If) := by
        ring

/-- **Caccioppoli inequality for `Lu − u = 0`** (the source is `f = u`): with the weak formulation
`∫ A Du·Dφ − ∫ u φ = 0` tested against `φ = η² u`, and a measurable cutoff `0 ≤ η ≤ 1`,

  `∫_W |p|² ≤ (2/λ)(2 d² Λ² C₀²/λ + 1) ∫_U u²`. -/
theorem caccioppoli_L2_source_self {X : Type*} [MeasureSpace X] {U W : Set X}
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hWU : W ⊆ U)
    (a : X → Fin d → Fin d → ℝ) (lam Lam : ℝ) (hlam : 0 < lam)
    (hell_lower : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hbound : ∀ x ∈ U, ∀ i j, |a x i j| ≤ Lam)
    (u : X → ℝ) (p : X → Fin d → ℝ)
    (hu2 : IntegrableOn (fun x => u x ^ 2) U)
    (η : X → ℝ) (Dη : X → Fin d → ℝ) (C₀ : ℝ)
    (hηm : AEStronglyMeasurable η (volume.restrict U))
    (hη01 : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (hη1 : ∀ x ∈ W, η x = 1)
    (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ C₀ ^ 2)
    (hint_quad : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) U)
    (hint_cross : IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) U)
    (hint_eta2p2 : IntegrableOn (fun x => η x ^ 2 * ∑ i, p x i ^ 2) U)
    (htested : (∫ x in U, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x + η x ^ 2 * p x j))
      - (∫ x in U, u x * (η x ^ 2 * u x)) = 0) :
    ∫ x in W, ∑ i, p x i ^ 2 ≤
      2 / lam * (2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam + 1) * ∫ x in U, u x ^ 2 := by
  have hint_uu : IntegrableOn (fun x => u x * (η x ^ 2 * u x)) U := by
    have hbd : ∀ᵐ x ∂(volume.restrict U), ‖η x ^ 2‖ ≤ 1 := ae_of_all _ fun x => by
      have hη := hη01 x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hη.1, hη.2]
    have hη2meas : AEStronglyMeasurable (fun x => η x ^ 2) (volume.restrict U) := hηm.pow 2
    exact (Integrable.bdd_mul hu2 hη2meas hbd).congr (ae_of_all _ fun x => by dsimp only; ring)
  have h := caccioppoli_L2_source hU hW hWU a lam Lam hlam hell_lower hbound u u p hu2 hu2 η
    Dη C₀ hη01 hη1 hDη_bd hint_quad hint_cross hint_eta2p2 hint_uu (by linarith)
  calc ∫ x in W, ∑ i, p x i ^ 2
      ≤ 2 / lam * ((2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam + 1 / 2) * (∫ x in U, u x ^ 2) +
        1 / 2 * ∫ x in U, u x ^ 2) := h
    _ = 2 / lam * (2 * (d : ℝ) ^ 2 * Lam ^ 2 * C₀ ^ 2 / lam + 1) * ∫ x in U, u x ^ 2 := by ring

/-! ### Integrability of the tested pieces from `L²` / `L^∞` data -/

/-- **Integrability bookkeeping.** For `L^∞` coefficients `|aᵢⱼ| ≤ Λ` on `U`, `u, pᵢ ∈ L²(U)` and a
bounded measurable cutoff `0 ≤ η ≤ 1`, `|Dη|² ≤ C₀²`, the three integrands appearing in the tested
Caccioppoli identity are integrable on `U`:
`Σᵢⱼ aᵢⱼ pᵢ η² pⱼ`, `Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη u)` and `η² |p|²`. -/
theorem caccioppoli_integrability {X : Type*} [MeasureSpace X] {U : Set X} (hU : MeasurableSet U)
    (a : X → Fin d → Fin d → ℝ) {Lam : ℝ}
    (ha_meas : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volume.restrict U))
    (hbound : ∀ x ∈ U, ∀ i j, |a x i j| ≤ Lam)
    (u : X → ℝ) (p : X → Fin d → ℝ) (hu : MemLp u 2 (volume.restrict U))
    (hp : ∀ i, MemLp (fun x => p x i) 2 (volume.restrict U))
    (η : X → ℝ) (Dη : X → Fin d → ℝ) (C₀ : ℝ)
    (hηm : AEStronglyMeasurable η (volume.restrict U))
    (hDηm : ∀ j, AEStronglyMeasurable (fun x => Dη x j) (volume.restrict U))
    (hη01 : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ C₀ ^ 2) :
    IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) U ∧
    IntegrableOn (fun x => ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * u x)) U ∧
    IntegrableOn (fun x => η x ^ 2 * ∑ i, p x i ^ 2) U := by
  have hη2 : ∀ x, ‖η x ^ 2‖ ≤ 1 := fun x => by
    have hη := hη01 x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hη.1, hη.2]
  have hη2m : AEStronglyMeasurable (fun x => η x ^ 2) (volume.restrict U) := hηm.pow 2
  have hDη_abs : ∀ x j, |Dη x j| ≤ |C₀| := fun x j => by
    have h1 : Dη x j ^ 2 ≤ ∑ i, Dη x i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (Dη x i)) (Finset.mem_univ j)
    exact sq_le_sq.mp (h1.trans (hDη_bd x))
  have ha_ae : ∀ i j, ∀ᵐ x ∂(volume.restrict U), ‖a x i j‖ ≤ Lam := fun i j =>
    ae_restrict_of_forall_mem hU fun x hx => by rw [Real.norm_eq_abs]; exact hbound x hx i j
  refine ⟨?_, ?_, ?_⟩
  · -- `Σᵢⱼ (aᵢⱼ η²) (pᵢ pⱼ)`
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hpp : Integrable (fun x => p x i * p x j) (volume.restrict U) :=
      MemLp.integrable_mul (hp i) (hp j)
    have hbd : ∀ᵐ x ∂(volume.restrict U), ‖a x i j * η x ^ 2‖ ≤ Lam * 1 := by
      filter_upwards [ha_ae i j] with x hx
      rw [norm_mul]
      exact mul_le_mul hx (hη2 x) (norm_nonneg _) ((norm_nonneg _).trans hx)
    have hm : AEStronglyMeasurable (fun x => a x i j * η x ^ 2) (volume.restrict U) :=
      (ha_meas i j).mul hη2m
    exact (Integrable.bdd_mul hpp hm hbd).congr (ae_of_all _ fun x => by dsimp only; ring)
  · -- `Σᵢⱼ (aᵢⱼ 2 η ∂ⱼη) (pᵢ u)`
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hpu : Integrable (fun x => p x i * u x) (volume.restrict U) :=
      MemLp.integrable_mul (hp i) hu
    have hm : AEStronglyMeasurable (fun x => a x i j * (2 * η x * Dη x j)) (volume.restrict U) :=
      (ha_meas i j).mul ((aestronglyMeasurable_const.mul hηm).mul (hDηm j))
    have hbd : ∀ᵐ x ∂(volume.restrict U), ‖a x i j * (2 * η x * Dη x j)‖ ≤ Lam * (2 * |C₀|) := by
      filter_upwards [ha_ae i j] with x hx
      have hη := hη01 x
      have hLam0 : 0 ≤ Lam := (norm_nonneg _).trans hx
      rw [norm_mul]
      refine mul_le_mul hx ?_ (norm_nonneg _) hLam0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hη.1, abs_two]
      have h1 : 2 * η x ≤ 2 := by linarith [hη.2]
      have h2 := hDη_abs x j
      calc 2 * η x * |Dη x j| ≤ 2 * |Dη x j| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ 2 * |C₀| := by linarith
    exact (Integrable.bdd_mul hpu hm hbd).congr (ae_of_all _ fun x => by dsimp only; ring)
  · -- `η² Σᵢ pᵢ²`
    have hsum : Integrable (fun x => ∑ i, p x i ^ 2) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ => MemLp.integrable_sq (hp i)
    exact Integrable.bdd_mul hsum hη2m (ae_of_all _ hη2)

/-- **Integrability of the source pairing** `f η² u` for `f, u ∈ L²(U)` and a bounded measurable
cutoff `0 ≤ η ≤ 1`. -/
theorem integrableOn_source_pairing {X : Type*} [MeasureSpace X] {U : Set X}
    (u f : X → ℝ) (hu : MemLp u 2 (volume.restrict U)) (hf : MemLp f 2 (volume.restrict U))
    (η : X → ℝ) (hηm : AEStronglyMeasurable η (volume.restrict U))
    (hη01 : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun x => f x * (η x ^ 2 * u x)) U := by
  have hη2 : ∀ x, ‖η x ^ 2‖ ≤ 1 := fun x => by
    have hη := hη01 x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hη.1, hη.2]
  have hfu : Integrable (fun x => f x * u x) (volume.restrict U) := MemLp.integrable_mul hf hu
  have hη2m : AEStronglyMeasurable (fun x => η x ^ 2) (volume.restrict U) := hηm.pow 2
  exact (Integrable.bdd_mul hfu hη2m (ae_of_all _ hη2)).congr
    (ae_of_all _ fun x => by dsimp only; ring)

end Elliptic
