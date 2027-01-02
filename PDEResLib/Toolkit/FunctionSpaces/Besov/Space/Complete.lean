import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Embeddings
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.CompletenessCriterion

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
  a Cauchy sequence converges in `L^p`, and the Besov norm is lower semicontinuous under this
  convergence (`besovNorm_le_of_tendsto`, from Fatou);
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
    (hc : ∀ j, Tendsto (fun n ↦ c n j) atTop (𝓝 0))
    (hb : ∀ n ≥ N, eLpNorm (b n) q Measure.count ≤ ε) :
    eLpNorm a q Measure.count ≤ ε := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  -- `a j ≤ liminf_n b_n j`
  have hlim (j) : a j ≤ liminf (fun n ↦ b n j) atTop := by
    have h1 : a j ≤ liminf ((fun n ↦ b n j) + fun n ↦ c n j) atTop :=
      le_liminf_of_le (h := Eventually.of_forall fun n ↦ habc n j)
    rwa [ENNReal.liminf_add_of_right_tendsto_zero (hc j)] at h1
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top]
    refine iSup_le fun j ↦ (hlim j).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : b n j ≤ eLpNorm (b n) ∞ Measure.count := by
      simpa using eNorm_le_eLpNorm_count (b n) j ENNReal.top_ne_zero
    exact h.trans (hb n hn)
  set r := q.toReal with hq
  have hr : 0 < r := ENNReal.toReal_pos hq0 hqt
  have hmono : Monotone fun x : ℝ≥0∞ ↦ x ^ r := ENNReal.monotone_rpow_of_nonneg hr.le
  have hle (x : ℕ → ℝ≥0∞) : eLpNorm x q Measure.count ≤ ε ↔ ∑' j, x j ^ r ≤ ε ^ r := by
    rw [eLpNorm_count_eq _ hq0 hqt, one_div, ENNReal.rpow_inv_le_iff hr]
  rw [hle]
  calc ∑' j, a j ^ r ≤ ∑' j, liminf (fun n ↦ b n j ^ r) atTop :=
        tsum_le_tsum fun j ↦ (hmono (hlim j)).trans_eq
          (hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt)
    _ = ∫⁻ j, liminf (fun n ↦ b n j ^ r) atTop ∂Measure.count := (lintegral_count _).symm
    _ ≤ liminf (fun n ↦ ∫⁻ j, b n j ^ r ∂Measure.count) atTop :=
        lintegral_liminf_le' fun n ↦ (Measurable.of_discrete).aemeasurable
    _ ≤ ε ^ r := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [lintegral_count]
        exact (hle _).1 (hb n hn)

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
    exact ENNReal.mul_lt_top eNorm_lt_top hu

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
  (u : ↥(χ.besovSubmodule s p q)).property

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
instance : Norm (χ.BesovSpace s p q) := ⟨fun u ↦ (χ.besovNorm s p q u.toDist).toReal⟩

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
    rw [norm_def, norm_def, toDist_smul, besovNorm_smul, ENNReal.toReal_mul, toReal_eNorm]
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

omit [Fact (1 ≤ q)] in
/-- **Lower semicontinuity of the Besov norm** under convergence in `L^p`: if
`‖F − U_n‖_{L^p} → 0` and `‖U_n‖_{B^s_{p,q}} ≤ ε` for `n ≥ N`, then `‖F‖_{B^s_{p,q}} ≤ ε`. -/
theorem besovNorm_le_of_tendsto {F : 𝓢'(V, ℂ)} {U : ℕ → 𝓢'(V, ℂ)} {ε : ℝ≥0∞} {N : ℕ}
    (h : Tendsto (fun n ↦ distLpNorm p (F - U n)) atTop (𝓝 0))
    (hU : ∀ n ≥ N, χ.besovNorm s p q (U n) ≤ ε) : χ.besovNorm s p q F ≤ ε := by
  refine eLpNorm_count_le_of_le_add (N := N) (b := fun n ↦ χ.besovSeq s p (U n))
    (c := fun n j ↦ weight s j * (χ.blockConst * distLpNorm p (F - U n))) (fun n j ↦ ?_)
    (fun j ↦ ?_) hU
  · simp only [besovSeq]
    rw [← mul_add, add_comm]
    refine mul_le_mul_right (le_trans ?_ (add_le_add_left (χ.distLpNorm_blockOp_le j _) _)) _
    conv_lhs => rw [← sub_add_cancel F (U n), map_add]
    exact distLpNorm_add_le _ _
  · have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h
      (Or.inr χ.blockConst_ne_top)) (Or.inr (ENNReal.ofReal_ne_top : weight s j ≠ ∞))
    rwa [mul_zero, mul_zero] at h1

/-- **Completeness from an `L^p` embedding**: if `‖u‖_{L^p} ≤ C ‖u‖_{B^s_{p,q}}` for all `u`, then
`B^s_{p,q}` is a Banach space. -/
theorem completeSpace_of_embedding {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hemb : ∀ u : 𝓢'(V, ℂ), distLpNorm p u ≤ C * χ.besovNorm s p q u) :
    CompleteSpace (χ.BesovSpace s p q) := by
  have hedist (u v : χ.BesovSpace s p q) : edist u v = χ.besovNorm s p q (u.toDist - v.toDist) := by
    rw [edist_dist, BesovSpace.ofReal_dist]
  -- each element is an `L^p` function, and the `L^p` distance is bounded by the Besov distance
  choose g hg _ using fun w : χ.BesovSpace s p q ↦ exists_eq_of_distLpNorm_ne_top
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (BesovSpace.besovNorm_toDist_ne_top w)) (hemb _))
  have hgL : LipschitzWith C.toNNReal g := fun w w' ↦ by
    rw [ENNReal.coe_toNNReal hC, hedist, eDist_eq_eNorm_sub, ← distLpNorm_coe, coe_Lp_sub, hg, hg]
    exact hemb _
  refine EMetric.completeSpace_of_forall_edist_le fun u hu ↦ ?_
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hgL.uniformContinuous.comp_cauchySeq hu)
  have hkey (m : ℕ) (ε : ℝ≥0∞) (h : ∀ᶠ n in atTop, edist (u m) (u n) ≤ ε) :
      χ.besovNorm s p q ((u m).toDist - f) ≤ ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine besovNorm_le_of_tendsto (U := fun n ↦ (u m).toDist - (u n).toDist) (N := N)
      ((tendsto_iff_edist_tendsto_0.1 hf).congr fun n ↦ ?_)
      fun n hn ↦ (hedist _ _).symm.trans_le (hN n hn)
    rw [sub_sub_sub_cancel_left, eDist_eq_eNorm_sub, ← distLpNorm_coe, coe_Lp_sub,
      Function.comp_apply, hg]
  -- the limit lies in the Besov space
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hu 1 one_pos
  have hf_mem : χ.besovNorm s p q (f : 𝓢'(V, ℂ)) < ∞ := by
    rw [← sub_sub_cancel (u N).toDist (f : 𝓢'(V, ℂ))]
    refine (χ.besovNorm_sub_le (Fact.out : (1 : ℝ≥0∞) ≤ q) _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨(u N).besovNorm_toDist_lt_top, (hkey N 1 ?_).trans_lt ENNReal.one_lt_top⟩)
    exact eventually_atTop.2 ⟨N, fun n hn ↦ (edist_comm _ _).trans_le (hN n hn).le⟩
  exact ⟨BesovSpace.mk f hf_mem, fun m ε h ↦ (hedist _ _).trans_le (hkey m ε h)⟩

/-- **`B^s_{p,q}` is a Banach space for `s > 0`**, via `B^s_{p,q} ⊂ B^0_{p,1} ⊂ L^p`. -/
theorem completeSpace_of_pos (hs : 0 < s) : CompleteSpace (χ.BesovSpace s p q) := by
  refine completeSpace_of_embedding (geomConst_ne_top hs 1) fun u ↦ ?_
  calc distLpNorm p u ≤ χ.besovNorm 0 p 1 u := χ.distLpNorm_le_besovNorm_zero_one u
    _ ≤ geomConst (s - 0) 1 * χ.besovNorm s p ∞ u := χ.besovNorm_le_of_lt 1 u
    _ ≤ geomConst s 1 * χ.besovNorm s p q u := by
        rw [sub_zero]
        exact mul_le_mul_right (χ.besovNorm_mono_right
          (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne' le_top u) _

end Cutoff

end Besov
