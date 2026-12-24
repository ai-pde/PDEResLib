import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Embeddings

/-!
# The Besov space `B^s_{p,q}` as a normed space, and completeness

For a dyadic cutoff `χ`, `s ∈ ℝ` and `1 ≤ p, q ≤ ∞`:

* `Cutoff.besovSubmodule χ s p q` — the tempered distributions with `‖u‖_{B^s_{p,q}} < ∞`;
* `Cutoff.BesovSpace χ s p q` — the same carrier as a type with its own norm
  `‖u‖ = ‖u‖_{B^s_{p,q}}`, a `NormedAddCommGroup` and `NormedSpace ℂ`. It is a type synonym (a
  `def`) so that it does not inherit the topology of `𝓢'`;
* `eLpNorm_count_le_of_le_add` — **Fatou's lemma in `ℓ^q`**: if `a ≤ b_n + c_n` pointwise,
  `c_n → 0` pointwise and `‖b_n‖_{ℓ^q} ≤ ε` for large `n`, then `‖a‖_{ℓ^q} ≤ ε`;
* `completeSpace_of_embedding` — if `B^s_{p,q} ↪ L^p` continuously, then `B^s_{p,q}` is complete:
  a Cauchy sequence converges in `L^p`, and the blocks of the limit are controlled by Fatou;
* `completeSpace_of_pos` — `B^s_{p,q}` is a Banach space for `s > 0`, since then
  `B^s_{p,q} ⊂ B^0_{p,1} ⊂ L^p` (`Embeddings`).
-/

open MeasureTheory Filter Topology SchwartzMap
open scoped ENNReal

noncomputable section

namespace Besov

/-! ### Fatou's lemma in `ℓ^q(ℕ)` -/

/-- **Fatou's lemma in `ℓ^q`**: if `a ≤ b_n + c_n` with `c_n → 0` pointwise and
`‖b_n‖_{ℓ^q} ≤ ε` for `n ≥ N`, then `‖a‖_{ℓ^q} ≤ ε`. -/
theorem eLpNorm_count_le_of_le_add {q : ℝ≥0∞} {a : ℕ → ℝ≥0∞} {b c : ℕ → ℕ → ℝ≥0∞} {ε : ℝ≥0∞}
    {N : ℕ} (habc : ∀ n j, a j ≤ b n j + c n j)
    (hc : ∀ j, Tendsto (fun n => c n j) atTop (𝓝 0))
    (hb : ∀ n ≥ N, eLpNorm (b n) q Measure.count ≤ ε) :
    eLpNorm a q Measure.count ≤ ε := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  -- `a j ≤ liminf_n b_n j`
  have hlim : ∀ j, a j ≤ liminf (fun n => b n j) atTop := by
    intro j
    have h1 : a j ≤ liminf ((fun n => b n j) + fun n => c n j) atTop :=
      le_liminf_of_le (h := Eventually.of_forall fun n => habc n j)
    rwa [ENNReal.liminf_add_of_right_tendsto_zero (hc j)] at h1
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top]
    refine iSup_le fun j => (hlim j).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : b n j ≤ eLpNorm (b n) ∞ Measure.count := by
      simpa using enorm_le_eLpNorm_count (b n) j ENNReal.top_ne_zero
    exact h.trans (hb n hn)
  set r := q.toReal
  have hr : 0 < r := ENNReal.toReal_pos hq0 hqt
  have hbr : ∀ n ≥ N, ∑' j, b n j ^ r ≤ ε ^ r := by
    intro n hn
    have h := hb n hn
    rw [eLpNorm_count_eq _ hq0 hqt] at h
    calc ∑' j, b n j ^ r = ((∑' j, b n j ^ r) ^ (1 / r)) ^ r := by
          rw [one_div, ENNReal.rpow_inv_rpow hr.ne']
      _ ≤ ε ^ r := ENNReal.rpow_le_rpow h hr.le
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ r := ENNReal.monotone_rpow_of_nonneg hr.le
  have hsum : ∑' j, a j ^ r ≤ ε ^ r := by
    calc ∑' j, a j ^ r ≤ ∑' j, liminf (fun n => b n j ^ r) atTop := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          calc a j ^ r ≤ (liminf (fun n => b n j) atTop) ^ r := hmono (hlim j)
            _ = liminf (fun n => b n j ^ r) atTop :=
              hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt
      _ = ∫⁻ j, liminf (fun n => b n j ^ r) atTop ∂Measure.count := (lintegral_count _).symm
      _ ≤ liminf (fun n => ∫⁻ j, b n j ^ r ∂Measure.count) atTop :=
          lintegral_liminf_le' fun n => (Measurable.of_discrete).aemeasurable
      _ ≤ ε ^ r := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop N] with n hn
          rw [lintegral_count]
          exact hbr n hn
  rw [eLpNorm_count_eq _ hq0 hqt]
  calc (∑' j, a j ^ r) ^ (1 / r) ≤ (ε ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = ε := by rw [one_div, ENNReal.rpow_rpow_inv hr.ne']

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-! ### The Besov space as a normed space -/

variable (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The tempered distributions of finite `B^s_{p,q}` norm. -/
def besovSubmodule : Submodule ℂ 𝓢'(V, ℂ) where
  carrier := {u | χ.besovNorm s p q u < ∞}
  add_mem' {u v} hu hv :=
    (χ.besovNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ q) u v).trans_lt (ENNReal.add_lt_top.mpr ⟨hu, hv⟩)
  zero_mem' := by simp
  smul_mem' c u hu := by
    change χ.besovNorm s p q (c • u) < ∞
    rw [besovNorm_smul]
    exact ENNReal.mul_lt_top enorm_lt_top hu

/-- The Besov space `B^s_{p,q}` (relative to the cutoff `χ`), with its own norm. -/
def BesovSpace : Type _ := ↥(χ.besovSubmodule s p q)

/-- The additive commutative group structure on `χ.BesovSpace s p q`. -/
instance : AddCommGroup (χ.BesovSpace s p q) :=
  inferInstanceAs (AddCommGroup ↥(χ.besovSubmodule s p q))

/-- The module structure over `ℂ` on `χ.BesovSpace s p q`. -/
instance : Module ℂ (χ.BesovSpace s p q) :=
  inferInstanceAs (Module ℂ ↥(χ.besovSubmodule s p q))

variable {χ s p q}

/-- The underlying tempered distribution. -/
def BesovSpace.toDist (u : χ.BesovSpace s p q) : 𝓢'(V, ℂ) :=
  Subtype.val (u : ↥(χ.besovSubmodule s p q))

/-- An element of `B^s_{p,q}` from a tempered distribution of finite Besov norm. -/
def BesovSpace.mk (u : 𝓢'(V, ℂ)) (hu : χ.besovNorm s p q u < ∞) : χ.BesovSpace s p q :=
  (⟨u, hu⟩ : ↥(χ.besovSubmodule s p q))

namespace BesovSpace

/-- If `χ.besovNorm s p q u < ∞`, then `(BesovSpace.mk u hu : χ.BesovSpace s p q).toDist` equals
`u`. -/
@[simp] theorem toDist_mk (u : 𝓢'(V, ℂ)) (hu : χ.besovNorm s p q u < ∞) :
    (BesovSpace.mk u hu : χ.BesovSpace s p q).toDist = u := rfl

/-- `χ.besovNorm s p q u.toDist` is finite. -/
theorem besovNorm_toDist_lt_top (u : χ.BesovSpace s p q) : χ.besovNorm s p q u.toDist < ∞ :=
  (u : ↥(χ.besovSubmodule s p q)).2

/-- `χ.besovNorm s p q u.toDist` is finite. -/
theorem besovNorm_toDist_ne_top (u : χ.BesovSpace s p q) : χ.besovNorm s p q u.toDist ≠ ∞ :=
  (besovNorm_toDist_lt_top u).ne

/-- `(toDist : χ.BesovSpace s p q → 𝓢'(V, ℂ))` is injective. -/
theorem toDist_injective : Function.Injective (toDist : χ.BesovSpace s p q → 𝓢'(V, ℂ)) :=
  Subtype.val_injective

/-- If `u.toDist = v.toDist`, then `u` equals `v`. -/
@[ext] theorem ext {u v : χ.BesovSpace s p q} (h : u.toDist = v.toDist) : u = v :=
  toDist_injective h

/-- `(0 : χ.BesovSpace s p q).toDist` vanishes. -/
@[simp] theorem toDist_zero : (0 : χ.BesovSpace s p q).toDist = 0 := rfl

/-- `(u + v).toDist` equals `u.toDist + v.toDist`. -/
@[simp] theorem toDist_add (u v : χ.BesovSpace s p q) : (u + v).toDist = u.toDist + v.toDist :=
  rfl

/-- `(-u).toDist` equals `-u.toDist`. -/
@[simp] theorem toDist_neg (u : χ.BesovSpace s p q) : (-u).toDist = -u.toDist := rfl

/-- `(u - v).toDist` equals `u.toDist - v.toDist`. -/
@[simp] theorem toDist_sub (u v : χ.BesovSpace s p q) : (u - v).toDist = u.toDist - v.toDist :=
  rfl

/-- `(c • u).toDist` equals `c • u.toDist`. -/
@[simp] theorem toDist_smul (c : ℂ) (u : χ.BesovSpace s p q) : (c • u).toDist = c • u.toDist :=
  rfl

/-- The toDist map as a linear map. -/
def toDistₗ : χ.BesovSpace s p q →ₗ[ℂ] 𝓢'(V, ℂ) where
  toFun := toDist
  map_add' := toDist_add
  map_smul' := toDist_smul

/-- The norm on `χ.BesovSpace s p q`. -/
instance : Norm (χ.BesovSpace s p q) := ⟨fun u => (χ.besovNorm s p q u.toDist).toReal⟩

/-- The norm of `u` equals `(χ.besovNorm s p q u.toDist).toReal`. -/
theorem norm_def (u : χ.BesovSpace s p q) : ‖u‖ = (χ.besovNorm s p q u.toDist).toReal := rfl

/-- The nonnegative extended-real value of `‖u‖` equals `χ.besovNorm s p q u.toDist`. -/
theorem ofReal_norm (u : χ.BesovSpace s p q) :
    ENNReal.ofReal ‖u‖ = χ.besovNorm s p q u.toDist :=
  ENNReal.ofReal_toReal (besovNorm_toDist_ne_top u)

/-- The Besov norm defines a complex normed-space core on the space of finite-norm distributions.
-/
theorem normedSpaceCore : NormedSpace.Core ℂ (χ.BesovSpace s p q) where
  norm_nonneg u := ENNReal.toReal_nonneg
  norm_smul c u := by
    rw [norm_def, norm_def, toDist_smul, besovNorm_smul, ENNReal.toReal_mul, toReal_enorm]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, toDist_add, ← ENNReal.toReal_add
      (besovNorm_toDist_ne_top u) (besovNorm_toDist_ne_top v)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨besovNorm_toDist_ne_top u,
      besovNorm_toDist_ne_top v⟩) (χ.besovNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ q) _ _)
  norm_eq_zero_iff u := by
    rw [norm_def, ENNReal.toReal_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact ext (by
          rw [toDist_zero]
          exact χ.eq_zero_of_besovNorm_eq_zero
            (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne' h)
      · exact absurd h (besovNorm_toDist_ne_top u)
    · rintro rfl
      left
      simp

/-- The normed additive group structure on `χ.BesovSpace s p q`. -/
instance : NormedAddCommGroup (χ.BesovSpace s p q) := NormedAddCommGroup.ofCore normedSpaceCore

/-- The normed vector space structure over `ℂ` on `χ.BesovSpace s p q`. -/
instance : NormedSpace ℂ (χ.BesovSpace s p q) := NormedSpace.ofCore normedSpaceCore

/-- The distance in `B^s_{p,q}` is the Besov norm of the difference. -/
theorem ofReal_dist (u v : χ.BesovSpace s p q) :
    ENNReal.ofReal (dist u v) = χ.besovNorm s p q (u.toDist - v.toDist) := by
  rw [dist_eq_norm, ofReal_norm, toDist_sub]

end BesovSpace

/-! ### Completeness -/


/-- **Completeness from an `L^p` embedding**: if `‖u‖_{L^p} ≤ C ‖u‖_{B^s_{p,q}}` for all `u`, then
`B^s_{p,q}` is a Banach space. -/
theorem completeSpace_of_embedding {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hemb : ∀ u : 𝓢'(V, ℂ), distLpNorm p u ≤ C * χ.besovNorm s p q u) :
    CompleteSpace (χ.BesovSpace s p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  set U : ℕ → 𝓢'(V, ℂ) := fun n => (u n).toDist with hU
  -- each `u n` is an `L^p` function
  have hfin : ∀ n, distLpNorm p (U n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (BesovSpace.besovNorm_toDist_ne_top (u n)))
      (hemb _)
  choose v hv hvn using fun n => exists_eq_of_distLpNorm_ne_top (hfin n)
  -- the `L^p` distance is controlled by the Besov distance
  have hvd : ∀ m n, ‖v m - v n‖ₑ ≤ C * ENNReal.ofReal (dist (u m) (u n)) := by
    intro m n
    rw [BesovSpace.ofReal_dist, ← distLpNorm_coe, coe_Lp_sub, hv, hv]
    exact hemb _
  have hvC : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (C.toReal + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hvd m n
    have h2 : dist (v m) (v n) ≤ C.toReal * dist (u m) (u n) := by
      rw [dist_eq_norm, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) h1).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg]
    calc dist (v m) (v n) ≤ C.toReal * dist (u m) (u n) := h2
      _ ≤ (C.toReal + 1) * dist (u m) (u n) := by
          gcongr; linarith
      _ < (C.toReal + 1) * (ε / (C.toReal + 1)) := by
          gcongr; exact hN m hm n hn
      _ = ε := by field_simp
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hvC
  have hfe : Tendsto (fun n => ‖f - v n‖ₑ) atTop (𝓝 0) := by
    have := (tendsto_iff_edist_tendsto_0.mp hf)
    simpa only [edist_eq_enorm_sub, enorm_sub_rev] using this
  set F : 𝓢'(V, ℂ) := (f : 𝓢'(V, ℂ)) with hF
  -- the key estimate: `‖F − U_m‖_B ≤ ε` once `‖U_n − U_m‖_B ≤ ε` for `n ≥ N`
  have hkey : ∀ (ε : ℝ) (N m : ℕ), (∀ n ≥ N, dist (u n) (u m) ≤ ε) →
      χ.besovNorm s p q (F - U m) ≤ ENNReal.ofReal ε := by
    intro ε N m hN
    refine eLpNorm_count_le_of_le_add (N := N)
      (b := fun n => χ.besovSeq s p (U n - U m))
      (c := fun n j => weight s j * (χ.blockConst * ‖f - v n‖ₑ)) (fun n j => ?_) (fun j => ?_)
      (fun n hn => ?_)
    · have hsplit : F - U m = (F - U n) + (U n - U m) := by abel
      simp only [besovSeq]
      rw [hsplit, map_add, add_comm (weight s j * _), ← mul_add]
      refine mul_le_mul_right ((distLpNorm_add_le _ _).trans (add_le_add ?_ le_rfl)) _
      calc distLpNorm p (χ.blockOp j (F - U n)) ≤ χ.blockConst * distLpNorm p (F - U n) :=
            χ.distLpNorm_blockOp_le j _
        _ = χ.blockConst * ‖f - v n‖ₑ := by
            rw [hF, ← hv n, ← coe_Lp_sub, distLpNorm_coe]
    · have h := ENNReal.Tendsto.const_mul hfe
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top χ.blockConst_ne_top) :
          (0 : ℝ≥0∞) ≠ 0 ∨ weight s j * χ.blockConst ≠ ∞)
      rw [mul_zero] at h
      simpa only [mul_assoc] using h
    · change χ.besovNorm s p q (U n - U m) ≤ ENNReal.ofReal ε
      rw [← BesovSpace.ofReal_dist]
      exact ENNReal.ofReal_le_ofReal (hN n hn)
  -- `F` lies in the Besov space
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have hF_mem : χ.besovNorm s p q F < ∞ := by
    have h1 := hkey 1 N₀ N₀ fun n hn => (hN₀ n hn N₀ le_rfl).le
    have hsplit : F = (F - U N₀) + U N₀ := by abel
    rw [hsplit]
    refine (χ.besovNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ q) _ _).trans_lt ?_
    exact ENNReal.add_lt_top.mpr ⟨h1.trans_lt ENNReal.ofReal_lt_top,
      BesovSpace.besovNorm_toDist_lt_top _⟩
  refine ⟨BesovSpace.mk F hF_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hkey (ε / 2) N m fun n hn => (hN n hn m hm).le
  have h2 : ENNReal.ofReal (dist (u m) (BesovSpace.mk F hF_mem)) ≤ ENNReal.ofReal (ε / 2) := by
    rw [BesovSpace.ofReal_dist, BesovSpace.toDist_mk, ← neg_sub, besovNorm_neg]
    exact h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-- **`B^s_{p,q}` is a Banach space for `s > 0`**, via `B^s_{p,q} ⊂ B^0_{p,1} ⊂ L^p`. -/
theorem completeSpace_of_pos (hs : 0 < s) : CompleteSpace (χ.BesovSpace s p q) := by
  refine completeSpace_of_embedding (geomConst_ne_top hs 1) fun u => ?_
  calc distLpNorm p u ≤ χ.besovNorm 0 p 1 u := χ.distLpNorm_le_besovNorm_zero_one u
    _ ≤ geomConst (s - 0) 1 * χ.besovNorm s p ∞ u := χ.besovNorm_le_of_lt 1 u
    _ ≤ geomConst s 1 * χ.besovNorm s p q u := by
        rw [sub_zero]
        exact mul_le_mul_right (χ.besovNorm_mono_right
          (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne' le_top u) _

end Cutoff

end Besov
