import PDE.FunctionSpaces.SobolevSpace.WkpUAffineInvariance
import PDE.FunctionSpaces.SobolevSpace.PoincareCompactEmbedding
import PDE.FunctionSpaces.SobolevSpace.RadialCompactEmbedding

/-!
# Rellich–Kondrachov and Poincaré–Wirtinger on arbitrary balls and boxes

The library proves compactness of `H¹(B) ↪ L²(B)` and the Poincaré–Wirtinger inequality on the
model ball `B = Metric.ball 0 1 = (-1,1)ᵈ` (`RellichKondrachovBall.lean`). Using the affine
invariance of `W^{k,p}` (`WkpUAffineInvariance.lean`) we transport these results:

* every ball `Metric.ball x₀ R` (sup-norm ball, `R > 0`) and every box `∏ᵢ (aᵢ, bᵢ)` is the image
  of `B` under a diagonal affine map (`Sobolev.preimage_ball_affMap_const`,
  `Sobolev.preimage_box_affMap`);
* `Sobolev.compactEmbeddingH1L2_of_affine`: the compact embedding `H¹ ↪ L²` transports along
  affine maps; hence `Sobolev.compactEmbeddingH1L2_ball_general`,
  `Sobolev.compactEmbeddingH1L2_box`, `Sobolev.rellich_kondrachov_ball_general`;
* `Sobolev.poincare_wirtinger_ball_general`: `‖u − ⨍_{B(x₀,R)} u‖_{L²} ≤ C R ‖ |∇u| ‖_{L²}` with
  `C = C(d)` independent of `x₀, R` (scaling `∇(u ∘ A) = R (∇u) ∘ A`, `‖g ∘ A‖₂ = R^{-d/2} ‖g‖₂`);
* `Sobolev.rellich_kondrachov_ball_Lq_general`, `Sobolev.rellich_kondrachov_ball_Lq_tendsto_general`:
  Rellich–Kondrachov into `L^q`, `2 ≤ q < 2*`, on arbitrary balls (`d ≥ 3`);
* `Sobolev.exists_bound_eLpNorm_sobolevConjugate_ball`,
  `Sobolev.exists_uniform_bound_eLpNorm_sobolevConjugate_translated_cube`: the local Sobolev
  inequality `‖v‖_{L^{2*}(Q)} ≤ C ‖v‖_{H¹(Q)}` on the unit cube and, with the same constant, on all
  its translates `Q = y + (-1,1)ᵈ` (translation invariance).
-/

open MeasureTheory ENNReal Filter Topology Set
open Sobolev.Affine

namespace Sobolev

variable {d : ℕ+}

/-! ## Balls and boxes as affine images of the unit ball -/

theorem preimage_ball_affMap_const (x₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R) :
    affMap x₀ (fun _ => R) ⁻¹' Metric.ball x₀ R = Metric.ball (0 : Fin d → ℝ) 1 := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, affMap_const, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hR, sub_zero]
  exact mul_lt_iff_lt_one_right hR

theorem preimage_box_affMap {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    affMap (fun i => (a i + b i) / 2) (fun i => (b i - a i) / 2) ⁻¹'
        Set.pi univ (fun i => Ioo (a i) (b i))
      = Metric.ball (0 : Fin d → ℝ) 1 := by
  ext x
  rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff one_pos, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [affMap_apply, mem_Ioo, Real.norm_eq_abs, abs_lt]
  have hr : 0 < (b i - a i) / 2 := by linarith [hab i]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h
      push Not at h
      nlinarith
    · by_contra h
      push Not at h
      nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem isOpen_box (a b : Fin d → ℝ) : IsOpen (Set.pi univ (fun i => Ioo (a i) (b i))) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem pos_of_box {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∀ i, 0 < (fun i => (b i - a i) / 2) i := fun i => by
  have := hab i
  show 0 < (b i - a i) / 2
  linarith

/-! ## Transport of the compact embedding `H¹ ↪ L²` -/

/-- The compact embedding `H¹(V) ↪ L²(V)` transports to `H¹(U) ↪ L²(U)` when `V = A⁻¹(U)`. -/
theorem compactEmbeddingH1L2_of_affine {x₀ r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {U V : Set (Fin d → ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hVeq : affMap x₀ r ⁻¹' U = V)
    (h : CompactEmbeddingH1L2 V hV) : CompactEmbeddingH1L2 U hU := by
  intro v hv
  obtain ⟨M, hM⟩ := hv
  have hprod : 0 < ∏ i, r i := prod_pos_of_pos hr
  have hK0 : 0 ≤ (max 1 ‖r‖) ^ 1 * (∏ i, r i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal := by positivity
  obtain ⟨g, φ, hφ, hg⟩ := h (fun j => pullback hr hU hV hVeq (v j))
    ⟨(max 1 ‖r‖) ^ 1 * (∏ i, r i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * M, fun j =>
      (norm_pullback_le hr hU hV hVeq (v j)).trans (mul_le_mul_of_nonneg_left (hM j) hK0)⟩
  have hκpos : 0 < (∏ i, r i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal :=
    Real.rpow_pos_of_pos (inv_pos.mpr hprod) _
  have hcauchy : CauchySeq (fun j => WkpU.toLp (v (φ j))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq
      ((∏ i, r i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * ε) (mul_pos hκpos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have := hN i hi j hj
    rw [dist_toLp_pullback hr hU hV hVeq] at this
    exact lt_of_mul_lt_mul_left this hκpos.le
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨g', φ, hφ, hg'⟩

/-- **Compact embedding `H¹(B(x₀,R)) ↪ L²(B(x₀,R))`** for every (sup-norm) ball. -/
theorem compactEmbeddingH1L2_ball_general (x₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R) :
    CompactEmbeddingH1L2 (Metric.ball x₀ R) Metric.isOpen_ball :=
  compactEmbeddingH1L2_of_affine (fun _ => hR) Metric.isOpen_ball Metric.isOpen_ball
    (preimage_ball_affMap_const x₀ hR) compactEmbeddingH1L2_ball

/-- **Compact embedding `H¹(Q) ↪ L²(Q)`** for every box `Q = ∏ᵢ (aᵢ, bᵢ)`. -/
theorem compactEmbeddingH1L2_box {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    CompactEmbeddingH1L2 (Set.pi univ (fun i => Ioo (a i) (b i))) (isOpen_box a b) :=
  compactEmbeddingH1L2_of_affine (pos_of_box hab) (isOpen_box a b) Metric.isOpen_ball
    (preimage_box_affMap hab) compactEmbeddingH1L2_ball

/-- **Rellich–Kondrachov on `B(x₀, R)`**: every bounded sequence in `H¹(B(x₀,R))` has a
subsequence whose `L²`-projections converge in `L²(B(x₀,R))`. -/
theorem rellich_kondrachov_ball_general (x₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (u : ℕ → HkU d 1 (Metric.ball x₀ R) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (m : ℕ → ℕ) (a : Lp ℝ 2 (μU d (Metric.ball x₀ R))), StrictMono m ∧
      Tendsto (fun j => WkpU.toLp (u (m j))) atTop (𝓝 a) := by
  obtain ⟨a, m, hm, ha⟩ := compactEmbeddingH1L2_ball_general x₀ hR u ⟨C, hbdd⟩
  exact ⟨m, a, hm, ha⟩

/-! ## Poincaré–Wirtinger on arbitrary balls -/

theorem aestronglyMeasurable_grad {U : Set (Fin d → ℝ)} {hU : IsOpen U} (u : HkU d 1 U hU) :
    AEStronglyMeasurable (fun x => Real.sqrt (∑ i : Fin d,
      ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2)) (μU d U) := by
  refine aestronglyMeasurable_iff_aemeasurable.mpr ?_
  refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
  exact Finset.aemeasurable_fun_sum _ fun i _ =>
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).aestronglyMeasurable.aemeasurable.pow_const 2

/-- **Poincaré–Wirtinger on every ball `B(x₀, R)`, with the scaling `C · R`**: there is
`C = C(d) > 0` such that for all `x₀`, `R > 0` and `u ∈ H¹(B(x₀,R))`,
`‖u − ⨍_{B(x₀,R)} u‖_{L²(B(x₀,R))} ≤ C R ‖ |∇u| ‖_{L²(B(x₀,R))}`. -/
theorem poincare_wirtinger_ball_general :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Fin d → ℝ) (R : ℝ), 0 < R →
      ∀ u : HkU d 1 (Metric.ball x₀ R) Metric.isOpen_ball,
      (eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball x₀ R))) 2
          (μU d (Metric.ball x₀ R))).toReal
        ≤ C * R * (eLpNorm (fun x => Real.sqrt (∑ i : Fin d,
            ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2))
            2 (μU d (Metric.ball x₀ R))).toReal := by
  obtain ⟨C, hC0, hC⟩ := poincare_wirtinger_ball_grad (d := d)
  refine ⟨C, hC0, fun x₀ R hR u => ?_⟩
  have hr : ∀ i : Fin d, 0 < (fun _ => R) i := fun _ => hR
  have hVeq := preimage_ball_affMap_const x₀ hR
  have hUm : MeasurableSet (Metric.ball x₀ R) := Metric.isOpen_ball.measurableSet
  have h := hC (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u)
  set κ : ℝ≥0∞ := ENNReal.ofReal (∏ i : Fin d, (fun _ => R) i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal
    with hκ
  have hκ0 : κ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (ofReal_prod_inv_ne_zero hr)) ENNReal.ofReal_ne_top).ne'
  have hκt : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  -- the averages agree
  have havg : ⨍ y, (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u : (Fin d → ℝ) → ℝ) y
        ∂(μU d (Metric.ball 0 1))
      = ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball x₀ R)) := by
    rw [average_congr (pullback_coe hr _ _ hVeq u)]
    exact average_comp_affMap hr hUm hVeq (WkpU.aestronglyMeasurable u)
  -- the left side scales by `κ`
  have hL : eLpNorm (fun x =>
        (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u : (Fin d → ℝ) → ℝ) y
            ∂(μU d (Metric.ball 0 1))) 2 (μU d (Metric.ball 0 1))
      = κ * eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball x₀ R))) 2
          (μU d (Metric.ball x₀ R)) := by
    rw [havg]
    have hae : (fun x =>
        (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball x₀ R)))
        =ᵐ[μU d (Metric.ball 0 1)] (fun x => (u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball x₀ R))) ∘ affMap x₀ (fun _ => R) := by
      filter_upwards [pullback_coe hr Metric.isOpen_ball Metric.isOpen_ball hVeq u] with x hx
      simp only [Function.comp_apply, hx]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_comp_affMap hr hUm hVeq
      ((WkpU.aestronglyMeasurable u).sub aestronglyMeasurable_const) 2
  -- the gradient scales by `R κ`
  have hG : eLpNorm (fun x => Real.sqrt (∑ i : Fin d,
        ((WkpU.weakDeriv (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u) 1 le_rfl
          (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2)) 2 (μU d (Metric.ball 0 1))
      = ENNReal.ofReal R * (κ * eLpNorm (fun x => Real.sqrt (∑ i : Fin d,
          ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2)) 2
          (μU d (Metric.ball x₀ R))) := by
    have hall : ∀ᵐ x ∂(μU d (Metric.ball (0 : Fin d → ℝ) 1)), ∀ i : Fin d,
        (WkpU.weakDeriv (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u) 1 le_rfl
          (fun _ => i) : (Fin d → ℝ) → ℝ) x
        = (∏ j : Fin 1, (fun _ : Fin d => R) ((fun _ => i) j)) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) (affMap x₀ (fun _ => R) x) := by
      rw [ae_all_iff]
      intro i
      exact weakDeriv_pullback_ae' hr _ _ hVeq u 1 le_rfl (fun _ => i)
    have hae : (fun x => Real.sqrt (∑ i : Fin d,
        ((WkpU.weakDeriv (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq u) 1 le_rfl
          (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2))
        =ᵐ[μU d (Metric.ball 0 1)] R • ((fun x => Real.sqrt (∑ i : Fin d,
          ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2))
            ∘ affMap x₀ (fun _ => R)) := by
      filter_upwards [hall] with x hx
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      have hsum : ∑ i : Fin d, ((WkpU.weakDeriv (pullback hr Metric.isOpen_ball
            Metric.isOpen_ball hVeq u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2
          = R ^ 2 * ∑ i : Fin d, ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
              (affMap x₀ (fun _ => R) x)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx i, Fin.prod_univ_one]
        ring
      rw [hsum, Real.sqrt_mul' _ (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.sqrt_sq hR.le]
    rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, Real.enorm_eq_ofReal hR.le,
      eLpNorm_comp_affMap hr hUm hVeq (aestronglyMeasurable_grad u) 2]
  rw [hL, hG, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hR.le] at h
  have hκr : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκt
  have h' : κ.toReal * (eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball x₀ R))) 2
          (μU d (Metric.ball x₀ R))).toReal
      ≤ κ.toReal * (C * R * (eLpNorm (fun x => Real.sqrt (∑ i : Fin d,
            ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2))
            2 (μU d (Metric.ball x₀ R))).toReal) := by
    refine h.trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_left h' hκr

/-! ## Rellich–Kondrachov into `L^q` on arbitrary balls -/

theorem κ_ne_zero {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) (q : ℝ≥0∞) :
    ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / q).toReal ≠ 0 :=
  (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (ofReal_prod_inv_ne_zero hr)) ENNReal.ofReal_ne_top).ne'

theorem κ_ne_top {r : Fin d → ℝ} (q : ℝ≥0∞) :
    ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / q).toReal ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top

/-- **Rellich–Kondrachov in `L^q` on `B(x₀,R)`, Cauchy form** (`d ≥ 3`, `2 ≤ q < 2*`). -/
theorem rellich_kondrachov_ball_Lq_general (hd : (2 : ℝ) < d) {q : ℝ} (hq2 : 2 ≤ q)
    (hq : q < Inequalities.sobolevConjugate d 2) (x₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (u : ℕ → HkU d 1 (Metric.ball x₀ R) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      Tendsto (fun jk : ℕ × ℕ =>
        eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
          (ENNReal.ofReal q) (μU d (Metric.ball x₀ R))) atTop (𝓝 0) := by
  have hr : ∀ i : Fin d, 0 < (fun _ => R) i := fun _ => hR
  have hVeq := preimage_ball_affMap_const x₀ hR
  have hprod : 0 < ∏ i : Fin d, (fun _ => R) i := prod_pos_of_pos hr
  have hwb : ∀ n, ‖pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u n)‖
      ≤ (max 1 ‖fun _ : Fin d => R‖) ^ 1 *
        (∏ i : Fin d, (fun _ => R) i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * C := fun n =>
    (norm_pullback_le hr _ _ hVeq (u n)).trans (mul_le_mul_of_nonneg_left (hbdd n) (by positivity))
  obtain ⟨m, hm, hconv⟩ := rellich_kondrachov_ball_Lq hd hq2 hq
    (fun n => pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u n)) hwb
  refine ⟨m, hm, ?_⟩
  have heq : ∀ jk : ℕ × ℕ,
      eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
          (ENNReal.ofReal q) (μU d (Metric.ball x₀ R))
        = (ENNReal.ofReal (∏ i : Fin d, (fun _ => R) i)⁻¹ ^ (1 / ENNReal.ofReal q).toReal)⁻¹ *
          eLpNorm ((pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u (m jk.1)) :
              (Fin d → ℝ) → ℝ)
            - (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u (m jk.2)) :
              (Fin d → ℝ) → ℝ)) (ENNReal.ofReal q) (μU d (Metric.ball 0 1)) := by
    intro jk
    rw [eLpNorm_pullback_sub_fun hr _ _ hVeq, ← mul_assoc,
      ENNReal.inv_mul_cancel (κ_ne_zero hr _) (κ_ne_top _), one_mul]
  simp_rw [heq]
  have := ENNReal.Tendsto.const_mul hconv
    (Or.inr (ENNReal.inv_ne_top.mpr (κ_ne_zero hr (ENNReal.ofReal q))))
  rwa [mul_zero] at this

/-- **Rellich–Kondrachov in `L^q` on `B(x₀,R)`** (`d ≥ 3`, `2 ≤ q < 2*`): every bounded sequence
in `H¹(B(x₀,R))` has a subsequence converging strongly in `L^q(B(x₀,R))`. -/
theorem rellich_kondrachov_ball_Lq_tendsto_general (hd : (2 : ℝ) < d) {q : ℝ} (hq2 : 2 ≤ q)
    (hq : q < Inequalities.sobolevConjugate d 2) (x₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (u : ℕ → HkU d 1 (Metric.ball x₀ R) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ a : (Fin d → ℝ) → ℝ,
      MemLp a (ENNReal.ofReal q) (μU d (Metric.ball x₀ R)) ∧
      Tendsto (fun j => eLpNorm ((u (m j) : (Fin d → ℝ) → ℝ) - a) (ENNReal.ofReal q)
        (μU d (Metric.ball x₀ R))) atTop (𝓝 0) := by
  have hr : ∀ i : Fin d, 0 < (fun _ => R) i := fun _ => hR
  have hr' : ∀ i : Fin d, (fun _ : Fin d => R) i ≠ 0 := fun i => (hr i).ne'
  have hVeq := preimage_ball_affMap_const x₀ hR
  have hUm : MeasurableSet (Metric.ball x₀ R) := Metric.isOpen_ball.measurableSet
  have hBm : MeasurableSet (Metric.ball (0 : Fin d → ℝ) 1) := Metric.isOpen_ball.measurableSet
  have hprod : 0 < ∏ i : Fin d, (fun _ => R) i := prod_pos_of_pos hr
  have hwb : ∀ n, ‖pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u n)‖
      ≤ (max 1 ‖fun _ : Fin d => R‖) ^ 1 *
        (∏ i : Fin d, (fun _ => R) i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * C := fun n =>
    (norm_pullback_le hr _ _ hVeq (u n)).trans (mul_le_mul_of_nonneg_left (hbdd n) (by positivity))
  obtain ⟨m, hm, a, ha, hconv⟩ := rellich_kondrachov_ball_Lq_tendsto hd hq2 hq
    (fun n => pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u n)) hwb
  refine ⟨m, hm, a ∘ affInv x₀ (fun _ => R), memLp_comp_affInv hr hBm hVeq ha, ?_⟩
  have heq : ∀ j,
      eLpNorm ((u (m j) : (Fin d → ℝ) → ℝ) - a ∘ affInv x₀ (fun _ => R)) (ENNReal.ofReal q)
          (μU d (Metric.ball x₀ R))
        = (ENNReal.ofReal (∏ i : Fin d, (fun _ => R) i)⁻¹ ^ (1 / ENNReal.ofReal q).toReal)⁻¹ *
          eLpNorm ((pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u (m j)) :
              (Fin d → ℝ) → ℝ) - a) (ENNReal.ofReal q) (μU d (Metric.ball 0 1)) := by
    intro j
    have hae : ((pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u (m j)) :
          (Fin d → ℝ) → ℝ) - a)
        =ᵐ[μU d (Metric.ball 0 1)]
          ((u (m j) : (Fin d → ℝ) → ℝ) - a ∘ affInv x₀ (fun _ => R)) ∘ affMap x₀ (fun _ => R) := by
      filter_upwards [pullback_coe hr Metric.isOpen_ball Metric.isOpen_ball hVeq (u (m j))]
        with x hx
      simp only [Pi.sub_apply, Function.comp_apply, hx, affInv_affMap hr']
    rw [eLpNorm_congr_ae hae, eLpNorm_comp_affMap hr hUm hVeq
      ((WkpU.aestronglyMeasurable _).sub
        (aestronglyMeasurable_comp_affInv hr hBm hVeq ha.aestronglyMeasurable)),
      ← mul_assoc, ENNReal.inv_mul_cancel (κ_ne_zero hr _) (κ_ne_top _), one_mul]
  simp_rw [heq]
  have := ENNReal.Tendsto.const_mul hconv
    (Or.inr (ENNReal.inv_ne_top.mpr (κ_ne_zero hr (ENNReal.ofReal q))))
  rwa [mul_zero] at this

/-! ## The local Sobolev inequality on the unit cube and its translates -/

/-- **Sobolev inequality on the unit cube** `B = (-1,1)ᵈ` (`d ≥ 3`):
`‖u‖_{L^{2*}(B)} ≤ C ‖u‖_{H¹(B)}` (extension to `ℝᵈ` + Gagliardo–Nirenberg–Sobolev). -/
theorem exists_bound_eLpNorm_sobolevConjugate_ball (hd : (2 : ℝ) < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
      eLpNorm (u : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
        (μU d (Metric.ball 0 1)) ≤ C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨CE, hCE0, hE⟩ := exists_extension_ball (d := d) (p := 2)
  obtain ⟨C₁, hC₁, hgns⟩ := Inequalities.exists_bound_eLpNorm_sobolevConjugate_of_H1 (d := d) hd
  refine ⟨C₁ * ENNReal.ofReal CE, ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top, fun u => ?_⟩
  obtain ⟨v, hv_ae, -, hvn⟩ := hE u
  calc eLpNorm (u : (Fin d → ℝ) → ℝ) _ (μU d (Metric.ball 0 1))
      = eLpNorm (v : (Fin d → ℝ) → ℝ) _ (μU d (Metric.ball 0 1)) := eLpNorm_congr_ae hv_ae.symm
    _ ≤ eLpNorm (v : (Fin d → ℝ) → ℝ) _ (μU d univ) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl)
    _ ≤ C₁ * ENNReal.ofReal ‖v‖ := hgns v
    _ ≤ C₁ * ENNReal.ofReal (CE * ‖u‖) := by gcongr
    _ = C₁ * ENNReal.ofReal CE * ENNReal.ofReal ‖u‖ := by
        rw [ENNReal.ofReal_mul hCE0, mul_assoc]

/-- **Uniform local Sobolev inequality on translated unit cubes** (`d ≥ 3`): there is `C = C(d)`
with `‖v‖_{L^{2*}(Q_y)} ≤ C ‖v‖_{H¹(Q_y)}` for every `y ∈ ℝᵈ` and `v ∈ H¹(Q_y)`,
`Q_y = y + (-1,1)ᵈ = Metric.ball y 1` (translation invariance of `H¹`). -/
theorem exists_uniform_bound_eLpNorm_sobolevConjugate_translated_cube (hd : (2 : ℝ) < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (y : Fin d → ℝ) (v : HkU d 1 (Metric.ball y 1) Metric.isOpen_ball),
      eLpNorm (v : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
        (μU d (Metric.ball y 1)) ≤ C * ENNReal.ofReal ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_bound_eLpNorm_sobolevConjugate_ball hd
  refine ⟨C, hC, fun y v => ?_⟩
  have hr : ∀ i : Fin d, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hVeq := preimage_ball_affMap_const y one_pos
  have hUm : MeasurableSet (Metric.ball y 1) := Metric.isOpen_ball.measurableSet
  have hprod : ∏ i : Fin d, (fun _ => (1 : ℝ)) i = 1 := by simp
  have h1 := h (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v)
  have hn : eLpNorm (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v : (Fin d → ℝ) → ℝ)
        (ENNReal.ofReal (Inequalities.sobolevConjugate d 2)) (μU d (Metric.ball 0 1))
      = eLpNorm (v : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
        (μU d (Metric.ball y 1)) := by
    rw [eLpNorm_congr_ae (pullback_coe hr _ _ hVeq v),
      eLpNorm_comp_affMap hr hUm hVeq (WkpU.aestronglyMeasurable v), hprod, inv_one,
      ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
  have hnorm : ‖pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v‖ ≤ ‖v‖ := by
    have hb := norm_pullback_le hr Metric.isOpen_ball Metric.isOpen_ball hVeq v
    haveI : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    rwa [Finset.prod_const_one, inv_one, Real.one_rpow, mul_one, pi_norm_const, norm_one,
      max_self, one_pow, one_mul] at hb
  calc eLpNorm (v : (Fin d → ℝ) → ℝ) _ (μU d (Metric.ball y 1))
      = eLpNorm (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v : (Fin d → ℝ) → ℝ) _
          (μU d (Metric.ball 0 1)) := hn.symm
    _ ≤ C * ENNReal.ofReal ‖pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v‖ := h1
    _ ≤ C * ENNReal.ofReal ‖v‖ := by gcongr

/-- **Uniform local Sobolev inequality on all sup-norm balls of a fixed radius** (`d ≥ 3`): for
every `r > 0` there is `C = C(d, r) < ∞` with `‖v‖_{L^{2*}(Q)} ≤ C ‖v‖_{H¹(Q)}` for every cube
`Q = Metric.ball y r = y + (-r, r)ᵈ` and every `v ∈ H¹(Q)`; `C` does not depend on the position
`y` (affine invariance of `H¹`: translation and dilation of the unit-cube inequality). -/
theorem exists_uniform_bound_eLpNorm_sobolevConjugate_ball_general (hd : (2 : ℝ) < d) {r : ℝ}
    (hr0 : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (y : Fin d → ℝ) (v : HkU d 1 (Metric.ball y r) Metric.isOpen_ball),
      eLpNorm (v : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
        (μU d (Metric.ball y r)) ≤ C * ENNReal.ofReal ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_bound_eLpNorm_sobolevConjugate_ball hd
  have hr : ∀ i : Fin d, (0 : ℝ) < (fun _ => r) i := fun _ => hr0
  set q : ℝ≥0∞ := ENNReal.ofReal (Inequalities.sobolevConjugate d 2) with hq
  set κ : ℝ≥0∞ := ENNReal.ofReal (∏ i : Fin d, (fun _ => r) i)⁻¹ ^ (1 / q).toReal with hκ
  have hκ0 : κ ≠ 0 := κ_ne_zero hr q
  have hκt : κ ≠ ⊤ := κ_ne_top q
  set K : ℝ := (max 1 ‖(fun _ => r : Fin d → ℝ)‖) ^ 1 *
    (∏ i : Fin d, (fun _ => r) i)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal with hK
  have hK0 : 0 ≤ K := by
    have := prod_pos_of_pos hr
    positivity
  refine ⟨κ⁻¹ * C * ENNReal.ofReal K,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hκ0) hC) ENNReal.ofReal_ne_top,
    fun y v => ?_⟩
  have hVeq := preimage_ball_affMap_const y hr0
  have hUm : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
  have h1 := h (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v)
  have hn : eLpNorm (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v : (Fin d → ℝ) → ℝ)
        q (μU d (Metric.ball 0 1))
      = κ * eLpNorm (v : (Fin d → ℝ) → ℝ) q (μU d (Metric.ball y r)) := by
    rw [eLpNorm_congr_ae (pullback_coe hr _ _ hVeq v),
      eLpNorm_comp_affMap hr hUm hVeq (WkpU.aestronglyMeasurable v)]
  have hnorm : ‖pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v‖ ≤ K * ‖v‖ :=
    norm_pullback_le hr Metric.isOpen_ball Metric.isOpen_ball hVeq v
  calc eLpNorm (v : (Fin d → ℝ) → ℝ) q (μU d (Metric.ball y r))
      = κ⁻¹ * (κ * eLpNorm (v : (Fin d → ℝ) → ℝ) q (μU d (Metric.ball y r))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
    _ = κ⁻¹ * eLpNorm (pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v :
          (Fin d → ℝ) → ℝ) q (μU d (Metric.ball 0 1)) := by rw [hn]
    _ ≤ κ⁻¹ * (C * ENNReal.ofReal ‖pullback hr Metric.isOpen_ball Metric.isOpen_ball hVeq v‖) := by
        gcongr
    _ ≤ κ⁻¹ * (C * ENNReal.ofReal (K * ‖v‖)) := by gcongr
    _ = κ⁻¹ * C * ENNReal.ofReal K * ENNReal.ofReal ‖v‖ := by
        rw [ENNReal.ofReal_mul hK0]; ring

end Sobolev
