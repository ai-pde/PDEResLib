import PDE.Equations.Elliptic.DivergenceFormWeakSolution
import PDE.Equations.Elliptic.RobinLaxMilgram

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {lam Lam : ℝ}

noncomputable def weightForm (c : (Fin d → ℝ) → ℝ) (u v : HkU d 1 U hU) : ℝ :=
  ∫ x, c x * (WkpU.toLp u : (Fin d → ℝ) → ℝ) x * (WkpU.toLp v : (Fin d → ℝ) → ℝ) x ∂(μU d U)

noncomputable def mixedForm (A : EllipticCoeffs d lam Lam) (c : (Fin d → ℝ) → ℝ)
    (u v : HkU d 1 U hU) : ℝ :=
  coeffForm A u v + weightForm c u v

def IsMixedWeakSolution (A : EllipticCoeffs d lam Lam) (c : (Fin d → ℝ) → ℝ)
    (V : Submodule ℝ (HkU d 1 U hU)) (f : Lp ℝ 2 (μU d U)) (u : HkU d 1 U hU) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, mixedForm A c u v = ⟪f, WkpU.toLp v⟫_ℝ

private theorem weightForm_integrable_of_bdd {c : (Fin d → ℝ) → ℝ} (hcm : Measurable c)
    {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v : HkU d 1 U hU) :
    Integrable (fun x => c x * (WkpU.toLp u : (Fin d → ℝ) → ℝ) x *
      (WkpU.toLp v : (Fin d → ℝ) → ℝ) x) (μU d U) := by
  have hprod : Integrable (fun x => (WkpU.toLp u : _) x * (WkpU.toLp v : _) x) (μU d U) :=
    MemLp.integrable_mul (Lp.memLp (WkpU.toLp u)) (Lp.memLp (WkpU.toLp v))
  exact (hprod.bdd_mul hcm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hc x)).congr
    (ae_of_all _ fun x => by ring)

private theorem weightForm_add_right {c : (Fin d → ℝ) → ℝ} (hcm : Measurable c)
    {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v w : HkU d 1 U hU) :
    weightForm c u (v + w) = weightForm c u v + weightForm c u w := by
  simp only [weightForm, WkpU.toLp_add]
  have heq : ∀ᵐ x ∂(μU d U),
      c x * (WkpU.toLp u : _) x * (↑(WkpU.toLp v + WkpU.toLp w) : (Fin ↑d → ℝ) → ℝ) x =
      c x * (WkpU.toLp u : _) x * (WkpU.toLp v : _) x +
      c x * (WkpU.toLp u : _) x * (WkpU.toLp w : _) x := by
    filter_upwards [Lp.coeFn_add (WkpU.toLp v) (WkpU.toLp w)] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [integral_congr_ae heq]
  exact integral_add (weightForm_integrable_of_bdd hcm hc u v)
    (weightForm_integrable_of_bdd hcm hc u w)

private theorem weightForm_smul_right (c : (Fin d → ℝ) → ℝ) (r : ℝ)
    (u v : HkU d 1 U hU) :
    weightForm c u (r • v) = r * weightForm c u v := by
  simp only [weightForm, WkpU.toLp_smul]
  have heq : ∀ᵐ x ∂(μU d U),
      c x * (WkpU.toLp u : _) x * (↑(r • WkpU.toLp v) : (Fin ↑d → ℝ) → ℝ) x =
      r * (c x * (WkpU.toLp u : _) x * (WkpU.toLp v : _) x) := by
    filter_upwards [Lp.coeFn_smul r (WkpU.toLp v)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae heq]; exact integral_const_mul _ _

private theorem weightForm_add_left {c : (Fin d → ℝ) → ℝ} (hcm : Measurable c)
    {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u u' v : HkU d 1 U hU) :
    weightForm c (u + u') v = weightForm c u v + weightForm c u' v := by
  simp only [weightForm, WkpU.toLp_add]
  have heq : ∀ᵐ x ∂(μU d U),
      c x * (↑(WkpU.toLp u + WkpU.toLp u') : (Fin ↑d → ℝ) → ℝ) x * (WkpU.toLp v : _) x =
      c x * (WkpU.toLp u : _) x * (WkpU.toLp v : _) x +
      c x * (WkpU.toLp u' : _) x * (WkpU.toLp v : _) x := by
    filter_upwards [Lp.coeFn_add (WkpU.toLp u) (WkpU.toLp u')] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [integral_congr_ae heq]
  exact integral_add (weightForm_integrable_of_bdd hcm hc u v)
    (weightForm_integrable_of_bdd hcm hc u' v)

private theorem weightForm_smul_left (c : (Fin d → ℝ) → ℝ) (r : ℝ)
    (u v : HkU d 1 U hU) :
    weightForm c (r • u) v = r * weightForm c u v := by
  simp only [weightForm, WkpU.toLp_smul]
  have heq : ∀ᵐ x ∂(μU d U),
      c x * (↑(r • WkpU.toLp u) : (Fin ↑d → ℝ) → ℝ) x * (WkpU.toLp v : _) x =
      r * (c x * (WkpU.toLp u : _) x * (WkpU.toLp v : _) x) := by
    filter_upwards [Lp.coeFn_smul r (WkpU.toLp u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae heq]; exact integral_const_mul _ _

set_option maxHeartbeats 800000 in
theorem norm_sq_eq_toLp_add_dirichletEnergy (u : HkU d 1 U hU) :
    ‖u‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2 + dirichletEnergy u := by
  -- Use the isometric embedding into PiLp and the L² norm decomposition
  set x := WithLp.toLp 2 (WkpU.componentToLp u) with hx_def
  have hiso := WkpU.norm_toPiLp_eq u
  rw [← hiso, PiLp.norm_sq_eq_of_L2]
  -- Split sigma sum into n=0 and n=1 parts
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_two]
  -- Part 1: n=0 component = ‖WkpU.toLp u‖²
  have h0 : ∑ s : Fin (0 : Fin 2).val → Fin ↑d,
      ‖x ⟨(0 : Fin 2), s⟩‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2 := by
    haveI : IsEmpty (Fin (0 : Fin 2).val) := by show IsEmpty (Fin 0); exact Fin.isEmpty
    haveI : Unique (Fin (0 : Fin 2).val → Fin ↑d) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]; congr 1
  -- Part 2: n=1 component = dirichletEnergy u
  have h1 : ∑ s : Fin (1 : Fin 2).val → Fin ↑d,
      ‖x ⟨(1 : Fin 2), s⟩‖ ^ 2 = dirichletEnergy u := by
    unfold dirichletEnergy
    haveI : Unique (Fin (1 : Fin 2).val) := show Unique (Fin 1) from inferInstance
    exact Fintype.sum_equiv (Equiv.funUnique (Fin (1 : Fin 2).val) (Fin ↑d)) _ _ fun s => by
      show ‖WkpU.componentToLp u ⟨(1 : Fin 2), s⟩‖ ^ 2 =
        ‖gradComp u ((Equiv.funUnique (Fin (1 : Fin 2).val) (Fin ↑d)) s)‖ ^ 2
      congr 2
      simp only [WkpU.componentToLp, gradComp, Equiv.funUnique_apply]
      congr 1
      exact funext fun i => congr_arg s (Subsingleton.elim i default)
  linarith [h0, h1]

set_option maxHeartbeats 800000 in
private theorem abs_weightForm_le {c : (Fin d → ℝ) → ℝ} (hcm : Measurable c)
    {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v : HkU d 1 U hU) :
    |weightForm c u v| ≤ C₁ * ‖u‖ * ‖v‖ := by
  set φ := WkpU.toLp u
  set ψ := WkpU.toLp v
  have hC₁ : 0 ≤ C₁ := le_trans (abs_nonneg _) (hc default)
  -- Construct c * φ as a MemLp 2 element via Hölder (L∞ · L² → L²)
  have hc_top : MemLp c ⊤ (μU d U) :=
    memLp_top_of_bound hcm.aestronglyMeasurable C₁
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hc x)
  have hcφ : MemLp (fun x => c x * (φ : _) x) 2 (μU d U) :=
    MemLp.mul' (Lp.memLp φ) hc_top
  set cφ := hcφ.toLp _ with hcφ_def
  -- Express weightForm as L² inner product ⟪cφ, ψ⟫
  have h_eq : weightForm c u v = ⟪cφ, ψ⟫_ℝ := by
    rw [L2.inner_def]; unfold weightForm
    exact (integral_congr_ae (by
      filter_upwards [hcφ.coeFn_toLp] with x hx
      rw [Real.inner_apply, hx])).symm
  -- Bound ‖cφ‖² ≤ (C₁ * ‖φ‖)²  via integral comparison using inner product
  have hnorm_sq : ‖cφ‖ ^ 2 ≤ (C₁ * ‖φ‖) ^ 2 := by
    -- ‖cφ‖² = ⟪cφ, cφ⟫ = ∫ (cφ x)² and (C₁·‖φ‖)² = C₁²·⟪φ,φ⟫ = C₁²·∫ (φ x)²
    rw [show ‖cφ‖ ^ 2 = ⟪cφ, cφ⟫_ℝ from (real_inner_self_eq_norm_sq cφ).symm,
        show (C₁ * ‖φ‖) ^ 2 = C₁ ^ 2 * ‖φ‖ ^ 2 from by ring,
        show ‖φ‖ ^ 2 = ⟪φ, φ⟫_ℝ from (real_inner_self_eq_norm_sq φ).symm]
    -- Rewrite inner products as integrals of products
    rw [show ⟪cφ, cφ⟫_ℝ = ∫ x, (cφ : (Fin ↑d → ℝ) → ℝ) x *
        (cφ : (Fin ↑d → ℝ) → ℝ) x ∂(μU d U) from by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun x => Real.inner_apply _ _)]
    rw [show C₁ ^ 2 * ⟪φ, φ⟫_ℝ = C₁ ^ 2 * ∫ x, (φ : (Fin ↑d → ℝ) → ℝ) x *
        (φ : (Fin ↑d → ℝ) → ℝ) x ∂(μU d U) from by
      congr 1]
    rw [← integral_const_mul]
    apply integral_mono_ae
    · exact MemLp.integrable_mul (Lp.memLp cφ) (Lp.memLp cφ)
    · exact (MemLp.integrable_mul (Lp.memLp φ) (Lp.memLp φ)).const_mul _
    · filter_upwards [hcφ.coeFn_toLp] with x hx
      show (cφ : (Fin ↑d → ℝ) → ℝ) x * (cφ : (Fin ↑d → ℝ) → ℝ) x ≤
        C₁ ^ 2 * ((φ : (Fin ↑d → ℝ) → ℝ) x * (φ : (Fin ↑d → ℝ) → ℝ) x)
      rw [hx]
      -- goal: c x * (φ : _) x * (c x * (φ : _) x) ≤ C₁^2 * ((φ : _) x * (φ : _) x)
      have ⟨h_lo, h_hi⟩ := abs_le.mp (hc x)
      have hcsq : c x ^ 2 ≤ C₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((φ : (Fin ↑d → ℝ) → ℝ) x)]
  -- Derive ‖cφ‖ ≤ C₁ * ‖φ‖
  have hnorm_cφ : ‖cφ‖ ≤ C₁ * ‖φ‖ :=
    calc ‖cφ‖ = Real.sqrt (‖cφ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((C₁ * ‖φ‖) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = C₁ * ‖φ‖ := Real.sqrt_sq (mul_nonneg hC₁ (norm_nonneg _))
  -- Chain: |weightForm| = |⟪cφ,ψ⟫| ≤ ‖cφ‖·‖ψ‖ ≤ C₁·‖φ‖·‖ψ‖ ≤ C₁·‖u‖·‖v‖
  have h1 := WkpU.norm_toLp_le u  -- ‖φ‖ ≤ ‖u‖
  have h2 := WkpU.norm_toLp_le v  -- ‖ψ‖ ≤ ‖v‖
  calc |weightForm c u v| = |⟪cφ, ψ⟫_ℝ| := by rw [h_eq]
    _ ≤ ‖cφ‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
    _ ≤ (C₁ * ‖φ‖) * ‖ψ‖ := by
        exact mul_le_mul_of_nonneg_right hnorm_cφ (norm_nonneg _)
    _ ≤ (C₁ * ‖u‖) * ‖ψ‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₁) (norm_nonneg _)
    _ ≤ C₁ * ‖u‖ * ‖v‖ := by
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁ (norm_nonneg _))

private lemma sqrt_dirichletEnergy_le (u : HkU d 1 U hU) :
    Real.sqrt (dirichletEnergy u) ≤ ‖u‖ :=
  calc Real.sqrt (dirichletEnergy u)
      ≤ Real.sqrt (‖u‖ ^ 2) := Real.sqrt_le_sqrt (by
        linarith [norm_sq_eq_toLp_add_dirichletEnergy u, sq_nonneg (‖WkpU.toLp u‖)])
    _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u)

theorem abs_mixedForm_le (A : EllipticCoeffs d lam Lam) (hlam : 0 ≤ lam) {c : (Fin d → ℝ) → ℝ}
    (hcm : Measurable c) {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v : HkU d 1 U hU) :
    |mixedForm A c u v| ≤ (Lam + C₁) * ‖u‖ * ‖v‖ := by
  unfold mixedForm
  have hLam_nn : 0 ≤ Lam := by
    set ξ : Fin ↑d → ℝ := fun _ => 1
    have h1 := A.upper 0 ξ
    have h2 := A.lower 0 ξ
    have hS : (0 : ℝ) < ∑ i : Fin ↑d, ξ i ^ 2 := by
      simp only [ξ, one_pow]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (PNat.pos d)
    nlinarith
  calc |coeffForm A u v + weightForm c u v|
      ≤ |coeffForm A u v| + |weightForm c u v| := abs_add_le _ _
    _ ≤ Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) +
        C₁ * ‖u‖ * ‖v‖ :=
        add_le_add (abs_coeffForm_le A hlam u v) (abs_weightForm_le hcm hc u v)
    _ ≤ Lam * ‖u‖ * ‖v‖ + C₁ * ‖u‖ * ‖v‖ := by
        have : Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v)
            ≤ Lam * ‖u‖ * ‖v‖ :=
          calc Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v)
              ≤ Lam * ‖u‖ * Real.sqrt (dirichletEnergy v) := by
                gcongr; exact sqrt_dirichletEnergy_le u
            _ ≤ Lam * ‖u‖ * ‖v‖ := by gcongr; exact sqrt_dirichletEnergy_le v
        linarith
    _ = (Lam + C₁) * ‖u‖ * ‖v‖ := by ring

set_option maxHeartbeats 400000 in
theorem mixedForm_self_ge (A : EllipticCoeffs d lam Lam) (hlam : 0 < lam) {c : (Fin d → ℝ) → ℝ}
    (hcm : Measurable c) {c₀ C₁ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ x, c₀ ≤ c x ∧ c x ≤ C₁)
    (u : HkU d 1 U hU) : min lam c₀ * ‖u‖ ^ 2 ≤ mixedForm A c u u := by
  unfold mixedForm
  have hcoeff := le_coeffForm_self A hlam.le u
  set φ := WkpU.toLp u
  have hC₁ : ∀ x, |c x| ≤ C₁ :=
    fun x => abs_le.mpr ⟨by linarith [(hc x).1, (hc x).2, hc₀], (hc x).2⟩
  have hnorm_sq : ‖φ‖ ^ 2 = ∫ x, (φ : (Fin ↑d → ℝ) → ℝ) x *
      (φ : (Fin ↑d → ℝ) → ℝ) x ∂μU d U := by
    rw [show ‖φ‖ ^ 2 = ⟪φ, φ⟫_ℝ from (real_inner_self_eq_norm_sq φ).symm, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => Real.inner_apply _ _)
  have hweight : c₀ * ‖φ‖ ^ 2 ≤ weightForm c u u := by
    rw [hnorm_sq, ← integral_const_mul]
    unfold weightForm
    apply integral_mono_ae
    · exact (MemLp.integrable_mul (Lp.memLp φ) (Lp.memLp φ)).const_mul _
    · exact weightForm_integrable_of_bdd hcm hC₁ u u
    · exact ae_of_all _ fun x => by
        nlinarith [(hc x).1, mul_self_nonneg ((φ : (Fin ↑d → ℝ) → ℝ) x)]
  rw [norm_sq_eq_toLp_add_dirichletEnergy u]
  calc min lam c₀ * (‖φ‖ ^ 2 + dirichletEnergy u)
      = min lam c₀ * ‖φ‖ ^ 2 + min lam c₀ * dirichletEnergy u := by ring
    _ ≤ c₀ * ‖φ‖ ^ 2 + lam * dirichletEnergy u :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (dirichletEnergy_nonneg u))
    _ ≤ weightForm c u u + coeffForm A u u := add_le_add hweight hcoeff
    _ = coeffForm A u u + weightForm c u u := add_comm _ _

private theorem mixedForm_add_left (A : EllipticCoeffs d lam Lam) {c : (Fin d → ℝ) → ℝ}
    (hcm : Measurable c) {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u u' v : HkU d 1 U hU) :
    mixedForm A c (u + u') v = mixedForm A c u v + mixedForm A c u' v := by
  simp only [mixedForm, coeffForm_comm A (u + u') v, coeffForm_add_right,
    coeffForm_comm A v u, coeffForm_comm A v u', weightForm_add_left hcm hc]; ring

private theorem mixedForm_smul_left (A : EllipticCoeffs d lam Lam) (c : (Fin d → ℝ) → ℝ)
    (r : ℝ) (u v : HkU d 1 U hU) :
    mixedForm A c (r • u) v = r * mixedForm A c u v := by
  simp only [mixedForm, coeffForm_comm A (r • u) v, coeffForm_smul_right,
    coeffForm_comm A v u, weightForm_smul_left]; ring

private theorem mixedForm_add_right (A : EllipticCoeffs d lam Lam) {c : (Fin d → ℝ) → ℝ}
    (hcm : Measurable c) {C₁ : ℝ} (hc : ∀ x, |c x| ≤ C₁) (u v w : HkU d 1 U hU) :
    mixedForm A c u (v + w) = mixedForm A c u v + mixedForm A c u w := by
  simp only [mixedForm, coeffForm_add_right, weightForm_add_right hcm hc]; ring

private theorem mixedForm_smul_right (A : EllipticCoeffs d lam Lam) (c : (Fin d → ℝ) → ℝ)
    (r : ℝ) (u v : HkU d 1 U hU) :
    mixedForm A c u (r • v) = r * mixedForm A c u v := by
  simp only [mixedForm, coeffForm_smul_right, weightForm_smul_right]; ring

set_option maxHeartbeats 800000 in
theorem existsUnique_mixedWeakSolution (A : EllipticCoeffs d lam Lam) (hlam : 0 < lam)
    {c : (Fin d → ℝ) → ℝ} (hcm : Measurable c) {c₀ C₁ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ x, c₀ ≤ c x ∧ c x ≤ C₁) (V : Submodule ℝ (HkU d 1 U hU))
    (hV : IsClosed (V : Set (HkU d 1 U hU))) (f : Lp ℝ 2 (μU d U)) :
    ∃! u : HkU d 1 U hU, IsMixedWeakSolution A c V f u := by
  have hcabs : ∀ x, |c x| ≤ C₁ :=
    fun x => abs_le.mpr ⟨by linarith [(hc x).1, (hc x).2, hc₀], (hc x).2⟩
  haveI : CompleteSpace ↥V := hV.completeSpace_coe
  set ι := V.subtypeL
  have hι_norm : ∀ w : ↥V, ‖ι w‖ = ‖w‖ := fun w => rfl
  set B_V : ↥V →L[ℝ] ↥V →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u =>
          { toFun := fun v => mixedForm A c (ι u) (ι v)
            map_add' := fun v w => by simp only [map_add]; exact mixedForm_add_right A hcm hcabs _ _ _
            map_smul' := fun r v => by simp only [map_smul]; simp [mixedForm_smul_right] }
        map_add' := fun u u' => LinearMap.ext fun v => by
          simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          exact mixedForm_add_left A hcm hcabs _ _ _
        map_smul' := fun r u => LinearMap.ext fun v => by
          simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
          exact mixedForm_smul_left A c r _ _ }
      (Lam + C₁)
      (fun u v => by
        show ‖mixedForm A c (ι u) (ι v)‖ ≤ (Lam + C₁) * ‖u‖ * ‖v‖
        rw [Real.norm_eq_abs]
        calc |mixedForm A c (ι u) (ι v)| ≤ (Lam + C₁) * ‖ι u‖ * ‖ι v‖ :=
              abs_mixedForm_le A hlam.le hcm hcabs _ _
          _ = (Lam + C₁) * ‖u‖ * ‖v‖ := by rw [hι_norm, hι_norm])
  have hBV_eq : ∀ (u v : ↥V), B_V u v = mixedForm A c (ι u) (ι v) := fun _ _ => rfl
  have hco : IsCoercive B_V := by
    refine ⟨min lam c₀, lt_min hlam hc₀, fun v => ?_⟩
    show min lam c₀ * ‖v‖ * ‖v‖ ≤ B_V v v
    rw [hBV_eq, show min lam c₀ * ‖v‖ * ‖v‖ = min lam c₀ * ‖ι v‖ ^ 2 from by
      rw [hι_norm]; ring]
    exact mixedForm_self_ge A hlam hcm hc₀ hc (ι v)
  set ℓ_V : ↥V →L[ℝ] ℝ := ((innerSL ℝ f).comp toL2CLM).comp ι
  set g := (toDual ℝ ↥V).symm ℓ_V
  have hgw : ∀ w : ↥V, ⟪g, w⟫_ℝ = ℓ_V w := fun w => toDual_symm_apply
  set u₀ := hco.continuousLinearEquivOfBilin.symm g
  refine ⟨ι u₀, ?_, ?_⟩
  · constructor
    · exact u₀.property
    · intro v hv
      set v₀ : ↥V := ⟨v, hv⟩
      show mixedForm A c (ι u₀) v = ⟪f, WkpU.toLp v⟫_ℝ
      have hv_eq : v = ι v₀ := rfl
      rw [hv_eq]
      have hLM := hco.continuousLinearEquivOfBilin_apply u₀ v₀
      -- hLM : ⟪hco.continuousLinearEquivOfBilin u₀, v₀⟫_ℝ = B_V u₀ v₀
      have hu₀_eq : hco.continuousLinearEquivOfBilin u₀ = g :=
        ContinuousLinearEquiv.apply_symm_apply _ g
      rw [hu₀_eq, hBV_eq] at hLM
      -- hLM : ⟪g, v₀⟫_ℝ = mixedForm A c (ι u₀) (ι v₀)
      rw [← hLM, hgw]
      simp [ℓ_V, toL2CLM]
  · intro u' ⟨hu'_mem, hu'_eq⟩
    set u'₀ : ↥V := ⟨u', hu'_mem⟩
    show u' = ι u₀
    have h : ∀ w : ↥V, ⟪g, w⟫_ℝ = B_V u'₀ w := by
      intro w; rw [hgw, hBV_eq]
      show ℓ_V w = mixedForm A c (ι u'₀) (ι w)
      simp only [ℓ_V, ContinuousLinearMap.comp_apply, toL2CLM]
      rw [show ι u'₀ = u' from rfl, show ι w = (w : HkU d 1 U hU) from rfl]
      exact (hu'_eq _ w.property).symm
    have huniq := hco.unique_continuousLinearEquivOfBilin h
    -- huniq : g = hco.continuousLinearEquivOfBilin u'₀
    have : u'₀ = u₀ := by
      calc u'₀ = hco.continuousLinearEquivOfBilin.symm (hco.continuousLinearEquivOfBilin u'₀) :=
            (ContinuousLinearEquiv.symm_apply_apply _ u'₀).symm
        _ = hco.continuousLinearEquivOfBilin.symm g := by rw [← huniq]
        _ = u₀ := rfl
    calc u' = ι u'₀ := rfl
      _ = ι u₀ := by rw [this]

end Elliptic
