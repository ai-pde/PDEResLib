import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Generation
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.WeightedL2.Generation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Perturbation.Conjugation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.DissipativeCore

/-!
# Generation in weighted `Hᵏ_w` and finite-codimension stability

* `exists_c0Semigroup_hkw` — for a smooth weight `w` with `‖Dʲ w‖ ≤ Cⱼ w` (`j ≤ k`) and
  `‖A_l‖ ‖Dʲ log w‖ ≤ C` (`1 ≤ j ≤ k + 1`; e.g. `w = ⟨x⟩^η` with `A` of linear growth), the
  closure in `Hᵏ_w` of `L` on test functions generates a `C₀`-semigroup. Proof: `Φ u = √w u` is
  an isomorphism `Hᵏ_w ≅ Hᵏ` (Leibniz, `‖Dʲ √w‖ ≲ √w`) mapping test functions to test functions,
  and conjugates `L` to the symmetric system `√w L (√w)⁻¹` (same `A`, `B` changed by
  `½ Σ_k A_k ∂_k log w`, whose derivatives up to order `k` are bounded by the hypothesis); apply
  `exists_c0Semigroup_hk` and transport
  (`Toolkit/Semigroup/Perturbation/Conjugation.lean`: `LinearPMap.closure_conj`,
  `C0Semigroup.conj`).
* `exists_stable_splitting_hkw` — **dissipative modulo compact in `Hᵏ_w`**, for every continuous
  weight `w`: if for test functions
  `Re ⟨L U, U⟩_{Hᵏ_w} ≤ −λ ‖U‖²_{Hᵏ_w} + K ‖χ U‖²_{H^{k−1}_w}` with a cutoff `χ`, then the semigroup
  is stable on a finite-codimension invariant subspace at every rate `ω' > −λ`. The compact
  operator is `J = √K · (χ ·)` (`WeightedWkpSpace.exists_isCompactOperator_smul`), and
  `C0Semigroup.exists_stable_splitting_of_dissipative_core` applies.

## Implementation (namespace `HkWeighted`)

* `exists_norm_iteratedFDeriv_comp_div_le`: Faà di Bruno for `g (w / w x₀)` at `x₀`, giving
  `‖Dʲ √w‖ ≲ √w`, `‖Dʲ w^{-1/2}‖ ≲ w^{-1/2}` and `‖Dʲ log w‖ ≲ 1` (`j ≥ 1`);
* `exists_hkNormSq_smul_le`, `mulH`: multiplication by a smooth function `Hᵏ_{w₁} → Hᵏ_{w₂}`;
* `wIsoHk`: the isomorphism `Φ`; `exists_coeffBound_wSys_B`: the conjugated system
  `WeightedL2.wSys` has bounded coefficient derivatives; `preOpHk_eq_conj`: `L = Φ⁻¹ L̃ Φ`.
-/

open MeasureTheory Filter Topology TopologicalSpace Distributions PDEResLib
  PDEResLib.WeightedWkpSpace

open scoped Nat InnerProductSpace

noncomputable section

namespace HyperbolicEquations

/-- The tuple `(e_{i 0}, …, e_{i (r-1)})` of coordinate vectors. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single (i l) (1 : ℝ)

/-! ### Derivatives of `√w`, `1/√w` and `log w` -/

namespace HkWeighted

open scoped ContDiff

variable {n m : ℕ}

/-- **Scaled composition.** For `g` smooth on `(0, ∞)`, the derivatives of order `≤ k` of
`y ↦ g (w y / w x₀)` at `x₀` are bounded uniformly in `x₀` (Faà di Bruno with
`‖Dⁱ (w / w x₀)‖ (x₀) ≤ Cᵢ`, and the derivatives of `g` evaluated at the fixed point `1`). -/
theorem exists_norm_iteratedFDeriv_comp_div_le {w : Sp n → ℝ} (hg : WeightedL2.Good w) {k : ℕ}
    (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x) {g : ℝ → ℝ}
    (hgs : ∀ t, 0 < t → ContDiffAt ℝ ∞ g t) :
    ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ x₀,
      ‖iteratedFDeriv ℝ j (fun y => g (w y / w x₀)) x₀‖ ≤ C := by
  choose! CW hCW using hwd
  set D := 1 + ∑ i ∈ Finset.range (k + 1), |CW i| with hD
  set Cg := ∑ i ∈ Finset.range (k + 1),
    ‖iteratedFDerivWithin ℝ i g (Set.Ioi 0) 1‖ with hCg
  have hD1 : 1 ≤ D := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k + 1)) => abs_nonneg (CW i)
    linarith
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨k ! * Cg * D ^ k, by positivity, fun j hj x₀ => ?_⟩
  have hW0 := hg.1 x₀
  have hgo : ContDiffOn ℝ ∞ g (Set.Ioi 0) := fun t ht => (hgs t ht).contDiffWithinAt
  have hf : ContDiff ℝ ∞ (fun y => w y / w x₀) := hg.2.div_const _
  have key := norm_iteratedFDerivWithin_comp_le (g := g) (f := fun y => w y / w x₀)
    (s := Set.univ) (t := Set.Ioi 0) (n := j) (x := x₀) hgo hf.contDiffOn
    (mod_cast le_top) (isOpen_Ioi.uniqueDiffOn) uniqueDiffOn_univ
    (fun y _ => div_pos (hg.1 y) hW0) (Set.mem_univ _) (C := Cg) (D := D) ?_ ?_
  · rw [iteratedFDerivWithin_univ] at key
    refine key.trans ?_
    have h1 : (j ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hj
    have h2 : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hj
    gcongr
  · intro i hi
    rw [div_self hW0.ne']
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i g (Set.Ioi 0) 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  · intro i hi1 hi
    rw [iteratedFDerivWithin_univ]
    have he : (fun y => w y / w x₀) = fun y => (w x₀)⁻¹ • w y := by
      funext y; rw [smul_eq_mul, div_eq_inv_mul]
    rw [he, iteratedFDeriv_const_smul_apply'
      (hg.2.contDiffAt.of_le (mod_cast le_top)), norm_smul, norm_inv,
      Real.norm_of_nonneg hW0.le]
    calc (w x₀)⁻¹ * ‖iteratedFDeriv ℝ i w x₀‖
        ≤ (w x₀)⁻¹ * (CW i * w x₀) := by gcongr; exact hCW i (by omega) x₀
      _ = CW i := by field_simp
      _ ≤ |CW i| := le_abs_self _
      _ ≤ D := by
          have := Finset.single_le_sum (f := fun i => |CW i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (show i < k + 1 by omega))
          linarith
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)

/-- If `∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x` and `WeightedL2.Good w`, then there
exists `C` such that `C` is nonnegative and for every `j ≤ k`, for every `x`, the norm of
`iteratedFDeriv ℝ j (fun y => √(w y)) x` is bounded above by `C * √(w x)`. -/
theorem exists_norm_iteratedFDeriv_sqrt_le {w : Sp n → ℝ} (hg : WeightedL2.Good w) {k : ℕ}
    (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x) :
    ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => √(w y)) x‖ ≤ C * √(w x) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_comp_div_le hg hwd (g := Real.sqrt)
    (fun t ht => Real.contDiffAt_sqrt ht.ne')
  refine ⟨C, hC0, fun j hj x₀ => ?_⟩
  have hW0 := hg.1 x₀
  have hcd : ContDiff ℝ ∞ (fun y => √(w y / w x₀)) :=
    (hg.2.div_const _).sqrt fun y => (div_pos (hg.1 y) hW0).ne'
  have he : (fun y => √(w y)) = fun y => √(w x₀) • √(w y / w x₀) :=
    funext fun y => by rw [smul_eq_mul, ← Real.sqrt_mul hW0.le, mul_div_cancel₀ _ hW0.ne']
  rw [he, iteratedFDeriv_const_smul_apply' (hcd.contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm C]
  gcongr
  exact hC j hj x₀

/-- If `∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x` and `WeightedL2.Good w`, then there
exists `C` such that `C` is nonnegative and for every `j ≤ k`, for every `x`, the norm of
`iteratedFDeriv ℝ j (fun y => (√(w y))⁻¹) x` is bounded above by `C * (√(w x))⁻¹`. -/
theorem exists_norm_iteratedFDeriv_inv_sqrt_le {w : Sp n → ℝ} (hg : WeightedL2.Good w) {k : ℕ}
    (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x) :
    ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => (√(w y))⁻¹) x‖ ≤ C * (√(w x))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_comp_div_le hg hwd
    (g := fun t => (√t)⁻¹) (fun t ht => (Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne')
  refine ⟨C, hC0, fun j hj x₀ => ?_⟩
  have hW0 := hg.1 x₀
  have hcd : ContDiff ℝ ∞ (fun y => (√(w y / w x₀))⁻¹) :=
    ((hg.2.div_const _).sqrt fun y => (div_pos (hg.1 y) hW0).ne').inv
      fun y => (Real.sqrt_pos.2 (div_pos (hg.1 y) hW0)).ne'
  have he : (fun y => (√(w y))⁻¹) =
      fun y => (√(w x₀))⁻¹ • (√(w y / w x₀))⁻¹ :=
    funext fun y => by
      rw [smul_eq_mul, ← mul_inv, ← Real.sqrt_mul hW0.le, mul_div_cancel₀ _ hW0.ne']
  rw [he, iteratedFDeriv_const_smul_apply' (hcd.contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_comm C]
  gcongr
  exact hC j hj x₀

/-- If `WeightedL2.Good w`, then the map `fun y => Real.log (w y)` is smooth. -/
theorem contDiff_log_weight {w : Sp n → ℝ} (hg : WeightedL2.Good w) :
    ContDiff ℝ ∞ (fun y => Real.log (w y)) :=
  hg.2.log fun y => (hg.1 y).ne'

/-- If the derivatives of the good weight `w` through order `k` are bounded by multiples of `w`,
the derivatives of $\log w$ of orders one through `k` are uniformly bounded. -/
theorem exists_norm_iteratedFDeriv_log_le {w : Sp n → ℝ} (hg : WeightedL2.Good w) {k : ℕ}
    (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x) :
    ∃ C, 0 ≤ C ∧ ∀ j, 1 ≤ j → j ≤ k → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => Real.log (w y)) x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_comp_div_le hg hwd (g := Real.log)
    (fun t ht => Real.contDiffAt_log.2 ht.ne')
  refine ⟨C, hC0, fun j hj1 hj x₀ => ?_⟩
  have hW0 := hg.1 x₀
  have hcd : ContDiff ℝ ∞ (fun y => Real.log (w y / w x₀)) :=
    (hg.2.div_const _).log fun y => (div_pos (hg.1 y) hW0).ne'
  have he : (fun y => Real.log (w y)) =
      (fun _ => Real.log (w x₀)) + fun y => Real.log (w y / w x₀) :=
    funext fun y => by
      rw [Pi.add_apply, Real.log_div (hg.1 y).ne' hW0.ne']
      ring
  rw [he, iteratedFDeriv_add_apply contDiff_const.contDiffAt
    (hcd.contDiffAt.of_le (mod_cast le_top)), iteratedFDeriv_const_of_ne (by omega),
    Pi.zero_apply, zero_add]
  exact hC j hj x₀

/-- `∂ₗ w / (2 w) = ½ ∂ₗ log w`, so its derivatives are controlled by those of `log w`. -/
theorem norm_iteratedFDeriv_pdw_div_le {w : Sp n → ℝ} (hg : WeightedL2.Good w) (l : Fin n) (a : ℕ)
    (x : Sp n) :
    ‖iteratedFDeriv ℝ a (fun y => WeightedL2.pdw w l y / (2 * w y)) x‖ ≤
      1 / 2 * ‖iteratedFDeriv ℝ (a + 1) (fun y => Real.log (w y)) x‖ := by
  have hlog := contDiff_log_weight hg
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => Real.log (w z)) y
      (EuclideanSpace.single l 1)) :=
    (hlog.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have he : (fun y => WeightedL2.pdw w l y / (2 * w y)) =
      fun y => (1 / 2 : ℝ) • fderiv ℝ (fun z => Real.log (w z)) y
        (EuclideanSpace.single l 1) := by
    funext y
    rw [fderiv.log (hg.2.differentiable (by simp) y) (hg.1 y).ne']
    have := (hg.1 y).ne'
    simp only [WeightedL2.pdw, smul_eq_mul, _root_.smul_apply]
    field_simp
  rw [he, iteratedFDeriv_const_smul_apply' (hd.contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (by norm_num)]
  gcongr
  refine (norm_iteratedFDeriv_clm_apply_const
    ((hlog.fderiv_right (m := ∞) le_rfl).contDiffAt) (mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, PiLp.norm_single, norm_one, one_mul]

/-! ### Multiplication by a smooth function between weighted spaces -/

/-- The pointwise sum `Σ_{b ≤ k} Σᵢ ‖∂ᵢU(x)‖²`. -/
def pdSq (k : ℕ) (U : Sp n → St m) (x : Sp n) : ℝ :=
  ∑ b ∈ Finset.range (k + 1), ∑ i : Fin b → Fin n, ‖iteratedFDeriv ℝ b U x 𝐞[i]‖ ^ 2

/-- `pdSq k U x` is nonnegative. -/
theorem pdSq_nonneg (k : ℕ) (U : Sp n → St m) (x : Sp n) : 0 ≤ pdSq k U x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖DᵇU(x)‖² ≤ (n + 1)ᵏ Σ_{b' ≤ k} Σᵢ ‖∂ᵢU(x)‖²` for `b ≤ k`. -/
theorem norm_iteratedFDeriv_sq_le {b k : ℕ} (hb : b ≤ k) (U : Sp n → St m) (x : Sp n) :
    ‖iteratedFDeriv ℝ b U x‖ ^ 2 ≤ ((n : ℝ) + 1) ^ k * pdSq k U x := by
  refine (SymmetricSystem.norm_sq_le_sum_norm_apply_single_sq (iteratedFDeriv ℝ b U x)).trans ?_
  have h1 : (n : ℝ) ^ b ≤ ((n : ℝ) + 1) ^ k :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) b).trans
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hb)
  have h2 : ∑ s : Fin b → Fin n, ‖iteratedFDeriv ℝ b U x 𝐞[s]‖ ^ 2 ≤ pdSq k U x :=
    Finset.single_le_sum (f := fun b => ∑ s : Fin b → Fin n, ‖iteratedFDeriv ℝ b U x 𝐞[s]‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hb))
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- `fun x => w x * pdSq k (U : Sp n → St m) x` is integrable. -/
theorem integrable_weight_pdSq (k : ℕ) (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    Integrable (fun x => w x * pdSq k (U : Sp n → St m) x) := by
  simp only [pdSq, Finset.mul_sum]
  exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ =>
    SymmetricSystem.integrable_weight_mul_norm_iteratedFDeriv_sq w U i

/-- `∫ x, w x * pdSq k (U : Sp n → St m) x` equals `hkNormSq k w (U : Sp n → St m)`. -/
theorem integral_weight_pdSq (k : ℕ) (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, w x * pdSq k (U : Sp n → St m) x = hkNormSq k w (U : Sp n → St m) := by
  have hint := fun {b : ℕ} (i : Fin b → Fin n) =>
    SymmetricSystem.integrable_weight_mul_norm_iteratedFDeriv_sq w U i
  simp only [hkNormSq, pdSq, Finset.mul_sum]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun i _ => hint i

/-- **Leibniz estimate.** If `√w₂ ‖Dᵃ f‖ ≤ C_f √w₁` for `a ≤ k`, then
`‖f U‖²_{Hᵏ_{w₂}} ≤ C ‖U‖²_{Hᵏ_{w₁}}`. -/
theorem exists_hkNormSq_smul_le (k : ℕ) (w₁ w₂ : ContinuousWeight (⊤ : Opens (Sp n)))
    {f : Sp n → ℝ} (hf : ContDiff ℝ k f) {Cf : ℝ}
    (hCf : ∀ a ≤ k, ∀ x, √(w₂ x) * ‖iteratedFDeriv ℝ a f x‖ ≤ Cf * √(w₁ x)) :
    ∃ C, 0 ≤ C ∧ ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq k w₂ (fun x => f x • (U : Sp n → St m) x) ≤
        C * hkNormSq k w₁ (U : Sp n → St m) := by
  have hCf0 : 0 ≤ Cf := nonneg_of_mul_nonneg_left
    ((mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans (hCf 0 (Nat.zero_le _) 0))
    (Real.sqrt_pos.2 (w₁.pos_of_top 0))
  set K₀ := (((k : ℝ) + 1) * 2 ^ k * Cf) ^ 2 * ((n : ℝ) + 1) ^ k with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hpt : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m), ∀ j ≤ k, ∀ x, w₂ x *
      ‖iteratedFDeriv ℝ j (fun y => f y • (U : Sp n → St m) y) x‖ ^ 2 ≤
        K₀ * (w₁ x * pdSq k (U : Sp n → St m) x) := by
    intro U j hj x
    set Q := ((n : ℝ) + 1) ^ k * pdSq k (U : Sp n → St m) x with hQdef
    have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) (pdSq_nonneg k _ x)
    have hQ : ∀ b ≤ k, ‖iteratedFDeriv ℝ b (U : Sp n → St m) x‖ ≤ √Q := fun b hb =>
      Real.le_sqrt_of_sq_le (norm_iteratedFDeriv_sq_le hb _ x)
    have hL := norm_iteratedFDeriv_smul_le hf (contDiff_infty.1 U.contDiff k) x
      (n := j) (by exact_mod_cast hj)
    have h1 : √(w₂ x) * ‖iteratedFDeriv ℝ j (fun y => f y • (U : Sp n → St m) y) x‖ ≤
        ((k : ℝ) + 1) * 2 ^ k * Cf * (√(w₁ x) * √Q) := by
      calc _ ≤ √(w₂ x) * ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) *
              ‖iteratedFDeriv ℝ a f x‖ * ‖iteratedFDeriv ℝ (j - a) (U : Sp n → St m) x‖ :=
            mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg _)
        _ = ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) *
              (√(w₂ x) * ‖iteratedFDeriv ℝ a f x‖) *
                ‖iteratedFDeriv ℝ (j - a) (U : Sp n → St m) x‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ _a ∈ Finset.range (j + 1), (2 : ℝ) ^ k * (Cf * √(w₁ x)) * √Q := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
            have hc : (j.choose a : ℝ) ≤ 2 ^ k := by
              have := (Nat.choose_le_two_pow j a).trans (Nat.pow_le_pow_right two_pos hj)
              exact_mod_cast this
            exact mul_le_mul (mul_le_mul hc (hCf a (ha'.trans hj) x)
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity))
              (hQ _ ((Nat.sub_le j a).trans hj)) (norm_nonneg _) (by positivity)
        _ = ((j : ℝ) + 1) * (2 ^ k * (Cf * √(w₁ x)) * √Q) := by simp
        _ ≤ ((k : ℝ) + 1) * (2 ^ k * (Cf * √(w₁ x)) * √Q) := by
            gcongr
        _ = _ := by ring
    have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h1 2
    simp only [mul_pow, Real.sq_sqrt (w₂.pos_of_top x).le, Real.sq_sqrt (w₁.pos_of_top x).le,
      Real.sq_sqrt hQ0] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hK₀, hQdef]
    ring
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ _i : Fin j → Fin n, K₀,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hK₀0, fun U => ?_⟩
  have hF : ContDiff ℝ k (fun y => f y • (U : Sp n → St m) y) :=
    hf.smul (contDiff_infty.1 U.contDiff k)
  have hFc : HasCompactSupport (fun y => f y • (U : Sp n → St m) y) :=
    U.hasCompactSupport.smul_left (f := f)
  rw [hkNormSq, ← integral_weight_pdSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [← integral_const_mul]
  refine integral_mono (SymmetricSystem.integrable_weight_mul_norm_sq w₂
    (continuous_iteratedFDeriv_apply (hF.of_le (by exact_mod_cast hj')) _)
    (hasCompactSupport_iteratedFDeriv_apply hFc j _))
    ((integrable_weight_pdSq k w₁ U).const_mul K₀) fun x => ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_apply_single_le_norm _ i) 2) (w₂.pos_of_top x).le).trans (hpt U j hj' x)

/-- Multiplication by `f`, extended from test functions to `Hᵏ_{w₁} → Hᵏ_{w₂}`. -/
def mulH (k : ℕ) (w₁ w₂ : ContinuousWeight (⊤ : Opens (Sp n))) (f : Sp n → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    WeightedWkpSpace (volume : Measure (Sp n)) w₁ 2 k (St m) →L[ℂ]
      WeightedWkpSpace (volume : Measure (Sp n)) w₂ 2 k (St m) :=
  extendOfTestFunction ℂ
    ((testFunctionToWeightedWkpSpace ℂ volume w₂ 2 k (St m)).comp (smulTest f hf))

/-- Assume `f` is smooth and `∃ C, 0 ≤ C ∧ ∀ U : 𝓓((⊤ : Opens (Sp n)), St m), hkNormSq k w₂ (fun x
=> f x • (U : Sp n → St m) x) ≤ C * hkNormSq k w₁ (U : Sp n → St m)`. Then `mulH k w₁ w₂ f hf
(ofTestFunction U)` equals `ofTestFunction (smulTest f hf U)`. -/
theorem mulH_ofTest {k : ℕ} {w₁ w₂ : ContinuousWeight (⊤ : Opens (Sp n))} {f : Sp n → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hb : ∃ C, 0 ≤ C ∧ ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq k w₂ (fun x => f x • (U : Sp n → St m) x) ≤
        C * hkNormSq k w₁ (U : Sp n → St m))
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    mulH k w₁ w₂ f hf (ofTestFunction U) = ofTestFunction (smulTest f hf U) := by
  obtain ⟨C, hC0, hC⟩ := hb
  have hnorm : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      ‖(ofTestFunction (smulTest f hf U) :
        WeightedWkpSpace (volume : Measure (Sp n)) w₂ 2 k (St m))‖ ≤
      √C * ‖(ofTestFunction U : WeightedWkpSpace (volume : Measure (Sp n)) w₁ 2 k (St m))‖ := by
    intro U
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (ofTestFunction U :
      WeightedWkpSpace (volume : Measure (Sp n)) w₁ 2 k (St m))),
      norm_sq_ofTestFunction_eq_hkNormSq, norm_sq_ofTestFunction_eq_hkNormSq,
      ← Real.sqrt_mul hC0]
    exact Real.sqrt_le_sqrt (hC U)
  exact extendOfTestFunction_ofTestFunction ENNReal.ofNat_ne_top ⟨_, hnorm⟩ U

/-! ### The isomorphism `Φ u = √w u : Hᵏ_w ≅ Hᵏ` -/

/-- If `WeightedL2.Good w`, then the map `fun y => √(w y)` is smooth. -/
theorem contDiff_sqrtW {w : Sp n → ℝ} (hg : WeightedL2.Good w) :
    ContDiff ℝ ∞ (fun y => √(w y)) :=
  hg.2.sqrt fun y => (hg.1 y).ne'

/-- If `WeightedL2.Good w`, then the map `fun y => (√(w y))⁻¹` is smooth. -/
theorem contDiff_inv_sqrtW {w : Sp n → ℝ} (hg : WeightedL2.Good w) :
    ContDiff ℝ ∞ (fun y => (√(w y))⁻¹) :=
  (contDiff_sqrtW hg).inv fun y => (Real.sqrt_pos.2 (hg.1 y)).ne'

section Iso

variable {w : ContinuousWeight (⊤ : Opens (Sp n))} {k : ℕ} (hg : WeightedL2.Good w)
  (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x)

include hg

include hwd in
/-- There exists `C` such that `C` is nonnegative and for every `U : 𝓓((⊤ : Opens (Sp n)), St m)`,
`hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (fun x => √(w x) • (U : Sp n → St m) x)` is
bounded above by `C * hkNormSq k w (U : Sp n → St m)`. -/
theorem exists_hkNormSq_sqrt_smul_le :
    ∃ C, 0 ≤ C ∧ ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n)))
        (fun x => √(w x) • (U : Sp n → St m) x) ≤ C * hkNormSq k w (U : Sp n → St m) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_sqrt_le hg hwd
  refine exists_hkNormSq_smul_le k w (ContinuousWeight.one ⊤)
    (contDiff_infty.1 (contDiff_sqrtW hg) k) (Cf := C) fun a ha x => ?_
  rw [ContinuousWeight.one_apply, Real.sqrt_one, one_mul]
  exact hC a ha x

include hwd in
/-- There exists `C` such that `C` is nonnegative and for every `U : 𝓓((⊤ : Opens (Sp n)), St m)`,
`hkNormSq k w (fun x => (√(w x))⁻¹ • (U : Sp n → St m) x)` is bounded above by `C * hkNormSq k
(ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m)`. -/
theorem exists_hkNormSq_inv_sqrt_smul_le :
    ∃ C, 0 ≤ C ∧ ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq k w (fun x => (√(w x))⁻¹ • (U : Sp n → St m) x) ≤
        C * hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_inv_sqrt_le hg hwd
  refine exists_hkNormSq_smul_le k (ContinuousWeight.one ⊤) w
    (contDiff_infty.1 (contDiff_inv_sqrtW hg) k) (Cf := C) fun a ha x => ?_
  rw [ContinuousWeight.one_apply, Real.sqrt_one, mul_one]
  have hs := Real.sqrt_pos.2 (hg.1 x)
  calc √(w x) * ‖iteratedFDeriv ℝ a (fun y => (√(w y))⁻¹) x‖
      ≤ √(w x) * (C * (√(w x))⁻¹) := by gcongr; exact hC a ha x
    _ = C := by field_simp

/-- `smulTest _ (contDiff_inv_sqrtW hg) (smulTest _ (contDiff_sqrtW hg) U)` equals `U`. -/
theorem smulTest_inv_sqrt_smulTest_sqrt (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    smulTest _ (contDiff_inv_sqrtW hg) (smulTest _ (contDiff_sqrtW hg) U) = U := by
  refine TestFunction.ext fun x => ?_
  simp only [coe_smulTest]
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hg.1 x)).ne', one_smul]

/-- `smulTest _ (contDiff_sqrtW hg) (smulTest _ (contDiff_inv_sqrtW hg) U)` equals `U`. -/
theorem smulTest_sqrt_smulTest_inv_sqrt (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    smulTest _ (contDiff_sqrtW hg) (smulTest _ (contDiff_inv_sqrtW hg) U) = U := by
  refine TestFunction.ext fun x => ?_
  simp only [coe_smulTest]
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hg.1 x)).ne', one_smul]

variable (m k) in
/-- `u ↦ √w u`, `Hᵏ_w → Hᵏ`. -/
def sqrtH : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) →L[ℂ] Hk n m k :=
  mulH k w (ContinuousWeight.one ⊤) _ (contDiff_sqrtW hg)

variable (m k) in
/-- `v ↦ v / √w`, `Hᵏ → Hᵏ_w`. -/
def invSqrtH : Hk n m k →L[ℂ] WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) :=
  mulH k (ContinuousWeight.one ⊤) w _ (contDiff_inv_sqrtW hg)

include hwd in
/-- `sqrtH m k hg (ofTestFunction U)` equals `ofTestFunction (smulTest _ (contDiff_sqrtW hg) U)`.
-/
theorem sqrtH_ofTest (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    sqrtH m k hg (ofTestFunction U) = ofTestFunction (smulTest _ (contDiff_sqrtW hg) U) :=
  mulH_ofTest _ (exists_hkNormSq_sqrt_smul_le hg hwd) U

include hwd in
/-- `invSqrtH m k hg (ofTestFunction U)` equals `ofTestFunction (smulTest _ (contDiff_inv_sqrtW
hg) U)`. -/
theorem invSqrtH_ofTest (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    invSqrtH m k hg (ofTestFunction U) =
      ofTestFunction (smulTest _ (contDiff_inv_sqrtW hg) U) :=
  mulH_ofTest _ (exists_hkNormSq_inv_sqrt_smul_le hg hwd) U

include hwd in
/-- `invSqrtH m k hg` is a left inverse of `sqrtH m k hg`. -/
theorem invSqrtH_sqrtH : Function.LeftInverse (invSqrtH m k hg) (sqrtH m k hg) := fun x => by
  have h : (invSqrtH m k hg).comp (sqrtH m k hg) = ContinuousLinearMap.id ℂ _ :=
    ext_ofTestFunction ENNReal.ofNat_ne_top fun U => by
      rw [ContinuousLinearMap.comp_apply, sqrtH_ofTest hg hwd, invSqrtH_ofTest hg hwd,
        smulTest_inv_sqrt_smulTest_sqrt hg]
      rfl
  exact congrFun (congrArg DFunLike.coe h) x

include hwd in
/-- `invSqrtH m k hg` is a right inverse of `sqrtH m k hg`. -/
theorem sqrtH_invSqrtH : Function.RightInverse (invSqrtH m k hg) (sqrtH m k hg) := fun x => by
  have h : (sqrtH m k hg).comp (invSqrtH m k hg) = ContinuousLinearMap.id ℂ _ :=
    ext_ofTestFunction ENNReal.ofNat_ne_top fun U => by
      rw [ContinuousLinearMap.comp_apply, invSqrtH_ofTest hg hwd, sqrtH_ofTest hg hwd,
        smulTest_sqrt_smulTest_inv_sqrt hg]
      rfl
  exact congrFun (congrArg DFunLike.coe h) x

variable (m k) in
/-- **The isomorphism** `Φ u = √w u : Hᵏ_w ≃ Hᵏ`. -/
def wIsoHk : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) ≃L[ℂ] Hk n m k :=
  ContinuousLinearEquiv.equivOfInverse (sqrtH m k hg) (invSqrtH m k hg) (invSqrtH_sqrtH hg hwd)
    (sqrtH_invSqrtH hg hwd)

/-- `wIsoHk m k hg hwd (ofTestFunction U)` equals `ofTestFunction (smulTest _ (contDiff_sqrtW hg)
U)`. -/
theorem wIsoHk_ofTest (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    wIsoHk m k hg hwd (ofTestFunction U) = ofTestFunction (smulTest _ (contDiff_sqrtW hg) U) :=
  sqrtH_ofTest hg hwd U

/-- `(wIsoHk m k hg hwd).symm (ofTestFunction U)` equals `ofTestFunction (smulTest _
(contDiff_inv_sqrtW hg) U)`. -/
theorem wIsoHk_symm_ofTest (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    (wIsoHk m k hg hwd).symm (ofTestFunction U) =
      ofTestFunction (smulTest _ (contDiff_inv_sqrtW hg) U) :=
  invSqrtH_ofTest hg hwd U

end Iso

/-! ### The conjugated system `√w L (√w)⁻¹` -/

/-- A coefficient bound remains valid when its constant is increased. -/
theorem coeffBound_mono {a : Sp n → (St m →L[ℂ] St m)} {k : ℕ} {C C' : ℝ}
    (h : CoeffBound a k C) (hC : C ≤ C') : CoeffBound a k C' :=
  ⟨h.contDiff, fun j h1 h2 x => (h.deriv_le j h1 h2 x).trans hC⟩

/-- The coefficient regularity assumptions persist when the bounding constant is increased. -/
theorem regular_mono {S : SymmetricSystem n m} {C C' : ℝ} (h : S.Regular C) (hC : C ≤ C') :
    S.Regular C' :=
  ⟨h.nonneg.trans hC, fun k x => (h.fderiv_A_le k x).trans hC, fun x => (h.B_le x).trans hC⟩

/-- If `WeightedL2.Good w`, then the map `fun y => WeightedL2.pdw w l y / (2 * w y)` is smooth. -/
theorem contDiff_pdw_div {w : Sp n → ℝ} (hg : WeightedL2.Good w) (l : Fin n) :
    ContDiff ℝ ∞ (fun y => WeightedL2.pdw w l y / (2 * w y)) :=
  (WeightedL2.contDiff_pdw hg l).div (contDiff_const.mul hg.2) fun x => by
    have := hg.1 x; positivity

/-- The lower-order coefficient `B − ½ Σₗ (∂ₗ log w) Aₗ` of the conjugated system has bounded
derivatives of orders `1, …, k`. -/
theorem exists_coeffBound_wSys_B (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C) {w : Sp n → ℝ}
    (hg : WeightedL2.Good w) (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x)
    (hWA : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ l x,
      ‖S.A l x‖ * ‖iteratedFDeriv ℝ j (fun y => Real.log (w y)) x‖ ≤ C) :
    ∃ C', 0 ≤ C' ∧ CoeffBound (WeightedL2.wSys S hg).B k C' := by
  obtain ⟨Lg, hLg0, hLg⟩ := exists_norm_iteratedFDeriv_log_le hg hwd
  have hC0 := hS.nonneg
  set τ := (2 : ℝ) ^ k * (Lg * C + C) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨C + n * ((k + 1) * τ), by positivity,
    contDiff_infty.1 (WeightedL2.wSys S hg).contDiff_B k,
    fun j hj1 hj x => ?_⟩
  have hjk : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  set ph : Fin n → Sp n → ℝ := fun l y => WeightedL2.pdw w l y / (2 * w y)
  have hph : ∀ l, ContDiff ℝ ∞ (ph l) := contDiff_pdw_div hg
  have hterm : ∀ l, ‖iteratedFDeriv ℝ j (fun y => ph l y • S.A l y) x‖ ≤ (k + 1) * τ := by
    intro l
    refine (norm_iteratedFDeriv_smul_le (hph l) (S.contDiff_A l) x hjk).trans ?_
    calc _ ≤ ∑ _a ∈ Finset.range (j + 1), τ := Finset.sum_le_sum fun a ha => ?_
      _ = (j + 1) * τ := by simp
      _ ≤ (k + 1) * τ := by gcongr
    have ha : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hpha := norm_iteratedFDeriv_pdw_div_le hg l a x
    rcases ha.lt_or_eq with ha | rfl
    · have hc : (j.choose a : ℝ) ≤ 2 ^ k := by
        have := (Nat.choose_le_two_pow j a).trans (Nat.pow_le_pow_right two_pos hj)
        exact_mod_cast this
      have h1 : ‖iteratedFDeriv ℝ a (ph l) x‖ ≤ 1 / 2 * Lg :=
        hpha.trans (by gcongr; exact hLg (a + 1) (by omega) (by omega) x)
      have h2 : ‖iteratedFDeriv ℝ (j - a) (S.A l) x‖ ≤ C :=
        (hA l).deriv_le (j - a) (by omega) (by omega) x
      calc (j.choose a : ℝ) * ‖iteratedFDeriv ℝ a (ph l) x‖ *
            ‖iteratedFDeriv ℝ (j - a) (S.A l) x‖
          ≤ 2 ^ k * (1 / 2 * Lg) * C := by gcongr
        _ ≤ τ := by rw [hτ]; nlinarith [mul_nonneg hLg0 hC0]
    · rw [Nat.choose_self, Nat.sub_self, norm_iteratedFDeriv_zero, Nat.cast_one, one_mul]
      have h3 := hWA (a + 1) (by omega) (by omega) l x
      calc ‖iteratedFDeriv ℝ a (ph l) x‖ * ‖S.A l x‖
          ≤ 1 / 2 * ‖iteratedFDeriv ℝ (a + 1) (fun y => Real.log (w y)) x‖ *
              ‖S.A l x‖ := by gcongr
        _ ≤ 1 / 2 * C := by nlinarith [norm_nonneg (S.A l x)]
        _ ≤ τ := by rw [hτ]; nlinarith [mul_nonneg hLg0 hC0]
  change ‖iteratedFDeriv ℝ j (fun y => S.B y - ∑ l, ph l y • S.A l y) x‖ ≤ _
  have hsum : ContDiff ℝ ∞ (fun y => ∑ l, ph l y • S.A l y) :=
    ContDiff.sum fun l _ => (hph l).smul (S.contDiff_A l)
  rw [fun_iteratedFDeriv_sub_apply (S.contDiff_B.contDiffAt.of_le hjk)
    (hsum.contDiffAt.of_le hjk),
    iteratedFDeriv_fun_sum_apply (f := fun l y => ph l y • S.A l y)
      fun l _ => ((hph l).smul (S.contDiff_A l)).contDiffAt.of_le hjk]
  calc _ ≤ ‖iteratedFDeriv ℝ j S.B x‖ +
        ‖∑ l, iteratedFDeriv ℝ j (fun y => ph l y • S.A l y) x‖ := norm_sub_le _ _
    _ ≤ C + ∑ _l : Fin n, (k + 1) * τ :=
        add_le_add (hB.deriv_le j hj1 hj x)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l))
    _ = _ := by simp

/-- `L̃ (√w U) = √w L U` on test functions. -/
theorem opTest_wSys_smulTest (S : SymmetricSystem n m) {w : Sp n → ℝ} (hg : WeightedL2.Good w)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    (WeightedL2.wSys S hg).opTest (smulTest _ (contDiff_sqrtW hg) U) =
      smulTest _ (contDiff_sqrtW hg) (S.opTest U) :=
  TestFunction.ext fun x => congrFun (WeightedL2.wSys_op S hg (isTest_testFunction U)) x

/-- `L` on test functions in `Hᵏ_w` is `Φ⁻¹ L̃ Φ`. -/
theorem preOpHk_eq_conj (S : SymmetricSystem n m) (k : ℕ) {w : ContinuousWeight (⊤ : Opens (Sp n))}
    (hg : WeightedL2.Good w) (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x) :
    S.preOpHk k w = ((WeightedL2.wSys S hg).preOpHk k (ContinuousWeight.one ⊤)).conj
      (wIsoHk m k hg hwd).toLinearEquiv := by
  refine LinearPMap.ext ?_ fun x y hxy => ?_
  · ext x
    rw [LinearPMap.mem_domain_conj]
    constructor
    · rintro ⟨U, rfl⟩
      exact ⟨smulTest _ (contDiff_sqrtW hg) U, (wIsoHk_ofTest hg hwd U).symm⟩
    · rintro ⟨V, hV⟩
      refine ⟨smulTest _ (contDiff_inv_sqrtW hg) V, ?_⟩
      change ofTestFunction V = wIsoHk m k hg hwd x at hV
      change ofTestFunction (smulTest _ (contDiff_inv_sqrtW hg) V) = x
      rw [← wIsoHk_symm_ofTest hg hwd, hV, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨U, rfl⟩ := LinearMap.mem_range.1 y
  rw [LinearPMap.conj_apply]
  have hy : (⟨(wIsoHk m k hg hwd).toLinearEquiv
      (testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m) U), hxy⟩ :
      ((WeightedL2.wSys S hg).preOpHk k (ContinuousWeight.one ⊤)).domain) =
      ⟨ofTestFunction (smulTest _ (contDiff_sqrtW hg) U), ⟨_, rfl⟩⟩ :=
    Subtype.ext (wIsoHk_ofTest hg hwd U)
  rw [hy]
  change S.preOpHk k w ⟨ofTestFunction U, ⟨U, rfl⟩⟩ = (wIsoHk m k hg hwd).symm _
  rw [SymmetricSystem.preOpHk_apply, SymmetricSystem.preOpHk_apply, opTest_wSys_smulTest,
    wIsoHk_symm_ofTest, smulTest_inv_sqrt_smulTest_sqrt hg]

end HkWeighted

namespace SymmetricSystem

open HkWeighted

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- **Generation in `Hᵏ_w`.** -/
theorem exists_c0Semigroup_hkw {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hwd : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C * w x)
    (hW : ∀ j x, ‖S.A j x‖ * ‖fderiv ℝ w x‖ ≤ C * w x)
    (hWA : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ l x,
      ‖S.A l x‖ * ‖iteratedFDeriv ℝ j (fun y => Real.log (w y)) x‖ ≤ C) :
    ∃ (T : C0Semigroup ℂ (WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))) (M ω : ℝ),
      T.generator = (S.preOpHk k w).closure ∧ T.IsBound M ω := by
  have hg : WeightedL2.Good w := ⟨fun x => w.pos_of_top x, hw⟩
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_coeffBound_wSys_B S hS hA hB hg hwd hWA
  have hC := hS.nonneg
  have hn : (0 : ℝ) ≤ n * C / 2 := by positivity
  set S' := WeightedL2.wSys S hg
  set C' := C + n * C / 2 + C₃
  have hS' : S'.Regular C' :=
    regular_mono (WeightedL2.regular_wSys hS hg hW) (by simp only [C']; linarith)
  have hA' : ∀ j, CoeffBound (S'.A j) k C' := fun j =>
    coeffBound_mono (hA j) (by simp only [C']; linarith)
  obtain ⟨T', ω, hT', hb⟩ :=
    S'.exists_c0Semigroup_hk hS' hA' (coeffBound_mono hC₃ (by simp only [C']; linarith))
  refine ⟨T'.conj (wIsoHk m k hg hwd), _, ω, ?_, hb.conj _⟩
  have hcl : (S'.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).IsClosable := by
    by_contra hnc
    have h1 : (S'.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).IsClosed := by
      rw [← LinearPMap.closure_def' hnc, ← hT']
      exact T'.isClosed_generator
    exact hnc h1.isClosable
  rw [C0Semigroup.generator_conj, hT', preOpHk_eq_conj S k hg hwd, LinearPMap.closure_conj _ hcl]

/-- **Finite-codimension stability in `Hᵏ_w`** from an energy inequality with a localized
lower-order term. -/
theorem exists_stable_splitting_hkw {k : ℕ} (hk : 1 ≤ k) (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (T : C0Semigroup ℂ (WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)))
    (hT : T.generator = (S.preOpHk k w).closure)
    (χ : Sp n → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ)
    {lam K : ℝ} (hK : 0 ≤ K)
    (hdiss : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      RCLike.re (hkInner k w (S.op (U : Sp n → St m)) (U : Sp n → St m)) ≤
        -lam * hkNormSq k w (U : Sp n → St m) +
          K * hkNormSq (k - 1) w (smulTest χ hχ.1 U : Sp n → St m))
    {ω' : ℝ} (hω' : -lam < ω') :
    ∃ Q : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) →L[ℂ]
        WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m), Q * Q = Q ∧
      FiniteDimensional ℂ (LinearMap.range (Q :
        WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) →ₗ[ℂ]
          WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))) ∧
      (∀ t : ℝ, 0 ≤ t → Commute (T t) Q) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, Q x = 0 → ‖T t x‖ ≤ C * Real.exp (ω' * t) * ‖x‖) ∧
      (Spectral.spectrum T.generator ∩ {z : ℂ | ω' < z.re}).Finite := by
  obtain ⟨M, hMc, hM⟩ := exists_isCompactOperator_smul ℂ (μ := (volume : Measure (Sp n)))
    (w := w) (p := 2) (F := St m) (k := k) (k' := k - 1) ENNReal.ofNat_ne_top (by omega)
    (contDiff_infty.1 hχ.1 k) hχ.2 (by simp)
  have hMU : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      M (ofTestFunction U) = ofTestFunction (smulTest χ hχ.1 U) := fun U => by
    refine ext (Lp.ext ?_)
    filter_upwards [hM (ofTestFunction U), coeFn_ofTestFunction (μ := (volume : Measure (Sp n)))
      (w := w) (p := 2) (k := k) U, coeFn_ofTestFunction (μ := (volume : Measure (Sp n)))
      (w := w) (p := 2) (k := k - 1) (smulTest χ hχ.1 U)] with x h1 h2 h3
    rw [← coeFn_def, h1, ← coeFn_def, h3, h2, coe_smulTest]
  set J := ((√K : ℝ) : ℂ) • M
  have hJ : IsCompactOperator J := hMc.smul ((√K : ℝ) : ℂ)
  have hdiss' : ∀ x : (S.preOpHk k w).domain,
      RCLike.re ⟪S.preOpHk k w x,
        (x : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))⟫_ℂ ≤
        -lam * ‖(x : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))‖ ^ 2 +
          ‖J x‖ ^ 2 := by
    rintro ⟨x, hx⟩
    obtain ⟨U, rfl⟩ := LinearMap.mem_range.1 hx
    have hJU : ‖J (ofTestFunction U)‖ ^ 2 =
        K * hkNormSq (k - 1) w (smulTest χ hχ.1 U : Sp n → St m) := by
      rw [_root_.smul_apply, hMU, norm_smul, mul_pow, norm_sq_ofTestFunction_eq_hkNormSq,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK]
    change RCLike.re ⟪S.preOpHk k w ⟨ofTestFunction U, ⟨U, rfl⟩⟩,
      (ofTestFunction U : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))⟫_ℂ ≤
      -lam * ‖(ofTestFunction U : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))‖ ^ 2 +
        ‖J (ofTestFunction U)‖ ^ 2
    rw [preOpHk_apply, norm_sq_ofTestFunction_eq_hkNormSq, hJU, inner_ofTestFunction_eq_hkInner]
    exact hdiss U
  obtain ⟨Q, h1, h2, h3, -, h5, h6, -⟩ :=
    C0Semigroup.exists_stable_splitting_of_dissipative_core T hT J hJ hdiss' hω'
  exact ⟨Q, h1, h2, h3, h5, h6⟩

end SymmetricSystem

end HyperbolicEquations

end
