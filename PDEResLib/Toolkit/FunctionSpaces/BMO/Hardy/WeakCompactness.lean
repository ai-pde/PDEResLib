import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PDEResLib.Toolkit.FunctionSpaces.BMO.Hardy.Duality
import PDEResLib.Toolkit.FunctionSpaces.BMO.Vanishing.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DiagonalSubsequence
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DunfordPettis

/-!
# Weak compactness of bounded sequences in the Hardy space

A bounded sequence in the atomic Hardy space `H¹(ℝⁿ)` has a subsequence which converges to an
element of `H¹` when tested against continuous functions of compact support (Coifman–Weiss).

The atoms are sorted by a countable family of cubes `Q`: the cube of each atom is contained in a
cube of the family of comparable size. An element of `H¹` is then a sum `∑_Q g_Q`, with `g_Q`
supported in `Q`, bounded by `μ_Q / |Q|` and of mean zero, and `∑_Q μ_Q` bounded by the norm. For
each `Q` a subsequence converges weakly in `L¹`; a diagonal sequence works for all `Q`. The
contribution of the cubes which are very small, very large or far away is uniformly small, because
the test function is uniformly continuous, bounded, and of compact support.

## Main definitions

* `BMO.gridCube j z`: the cube with centre `2ʲ z`, `z ∈ ℤⁿ`, and half-side `2ʲ⁺¹`;
* `BMO.restrictAtoms ξ S`: the part of an atomic sum over the atoms in the set `S`.

## Main results

* `BMO.exists_finset_abs_coeffs_le`: for a continuous function `v` of compact support, `∫ a v` is
  small for all atoms `a` except those which belong to finitely many cubes of the family;
* `BMO.H1.exists_subseq_tendsto`: weak compactness.
-/

open MeasureTheory Set Filter Topology PDEResLib
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ}

/-! ### The countable family of cubes -/

/-- The cube with centre `2ʲ z` and half-side `2ʲ⁺¹`. -/
def gridCube (j : ℤ) (z : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  cube (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * z i) (2 ^ (j + 1))

/-- Every cube of half-side `r` with `2ʲ⁻¹ < r ≤ 2ʲ` is contained in a cube `gridCube j z`. -/
theorem exists_subset_gridCube (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ (j : ℤ) (z : Fin n → ℤ), (2 : ℝ) ^ j < 2 * r ∧ r ≤ 2 ^ j ∧ cube c r ⊆ gridCube j z := by
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow hr (one_lt_two (α := ℝ))
  have h2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  refine ⟨k + 1, fun i ↦ round (c i / 2 ^ (k + 1)), ?_, hk2, fun x hx i ↦ ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have h3 := abs_sub_round (c i / (2 : ℝ) ^ (k + 1))
    have h4 : |c i - 2 ^ (k + 1) * (round (c i / (2 : ℝ) ^ (k + 1)) : ℝ)| ≤ 2 ^ (k + 1) / 2 := by
      have e : c i - 2 ^ (k + 1) * (round (c i / (2 : ℝ) ^ (k + 1)) : ℝ) =
          2 ^ (k + 1) * (c i / 2 ^ (k + 1) - round (c i / (2 : ℝ) ^ (k + 1))) := by
        rw [mul_sub, mul_div_cancel₀ _ h2.ne']
      rw [e, abs_mul, abs_of_pos h2]
      nlinarith
    show |x i - 2 ^ (k + 1) * (round (c i / (2 : ℝ) ^ (k + 1)) : ℝ)| < 2 ^ (k + 1 + 1)
    rw [zpow_add_one₀ two_ne_zero (k + 1)]
    calc _ ≤ |x i - c i| + |c i - 2 ^ (k + 1) * (round (c i / (2 : ℝ) ^ (k + 1)) : ℝ)| :=
          abs_sub_le _ _ _
      _ < r + 2 ^ (k + 1) / 2 := add_lt_add_of_lt_of_le (hx i) h4
      _ ≤ 2 ^ (k + 1) * 2 := by linarith

/-- An atom is supported in a cube of the family and bounded in terms of the size of the cube. -/
theorem Atom.exists_gridCube (a : Atom n) : ∃ Q : ℤ × (Fin n → ℤ),
    ∃ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      IsAtom φ c r ∧ (a.1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] φ ∧
        (2 : ℝ) ^ Q.1 < 2 * r ∧ r ≤ 2 ^ Q.1 ∧ cube c r ⊆ gridCube Q.1 Q.2 := by
  obtain ⟨φ, c, r, ha, hae⟩ := a.2
  obtain ⟨j, z, h1, h2, h3⟩ := exists_subset_gridCube c ha.pos
  exact ⟨(j, z), φ, c, r, ha, hae, h1, h2, h3⟩

/-- The index of a cube of the family which contains the cube of the atom. -/
def Atom.index (a : Atom n) : ℤ × (Fin n → ℤ) := a.exists_gridCube.choose

/-- The defining property of the index. -/
theorem Atom.index_spec (a : Atom n) :
    ∃ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      IsAtom φ c r ∧ (a.1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] φ ∧
        (2 : ℝ) ^ a.index.1 < 2 * r ∧ r ≤ 2 ^ a.index.1 ∧
          cube c r ⊆ gridCube a.index.1 a.index.2 := a.exists_gridCube.choose_spec

/-- Cubes of the family are measurable. -/
theorem measurableSet_gridCube (j : ℤ) (z : Fin n → ℤ) : MeasurableSet (gridCube j z) :=
  measurableSet_cube _ _

/-- Integrals of an atom over sets are bounded in terms of the cube of the family. -/
theorem Atom.abs_setIntegral_le (a : Atom n) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) : |∫ x in s, (a.1 : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤
      (((2 : ℝ) ^ a.index.1) ^ n)⁻¹ * volume.real (s ∩ gridCube a.index.1 a.index.2) := by
  obtain ⟨φ, c, r, ha, hae, h1, -, h3⟩ := a.index_spec
  set D := gridCube a.index.1 a.index.2
  have hD : MeasurableSet D := measurableSet_gridCube _ _
  have hfin : volume (s ∩ D) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (volume_cube_ne_top _ _).lt_top
  have hb : (volume.real (cube c r))⁻¹ ≤ (((2 : ℝ) ^ a.index.1) ^ n)⁻¹ := by
    rw [volume_real_cube c ha.pos.le]
    gcongr
  have e : ∫ x in s, (a.1 : EuclideanSpace ℝ (Fin n) → ℝ) x = ∫ x in s ∩ D, φ x := by
    rw [setIntegral_congr_ae hs (hae.mono fun x hx _ ↦ hx)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := φ) hs inter_subset_left
      fun x hx ↦ ?_
    refine Function.notMem_support.1 fun hx' ↦ hx.2 ⟨hx.1, h3 (ha.support_subset hx')⟩
  rw [e, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (f := φ) hfin fun x _ ↦ (ha.abs_le x).trans hb

/-! ### Restriction of atomic sums -/

/-- The part of `ξ ∈ ℓ¹(atoms)` which lives on the atoms in `S`. -/
def restrictAtoms (ξ : lp (fun _ : Atom n ↦ ℝ) 1) (S : Set (Atom n)) :
    lp (fun _ : Atom n ↦ ℝ) 1 :=
  ⟨S.indicator fun a ↦ ξ a, memℓp_gen (by
    have h := (lp.memℓp ξ).summable (by simp)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h ⊢
    refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ norm_indicator_le_norm_self _ _)⟩

/-- The coefficients of the restriction. -/
theorem restrictAtoms_apply (ξ : lp (fun _ : Atom n ↦ ℝ) 1) (S : Set (Atom n)) (a : Atom n) :
    restrictAtoms ξ S a = S.indicator (fun a ↦ ξ a) a := rfl

/-- The norm in `ℓ¹` as a sum. -/
theorem hasSum_norm_one (ξ : lp (fun _ : Atom n ↦ ℝ) 1) : HasSum (fun a ↦ |ξ a|) ‖ξ‖ := by
  simpa using lp.hasSum_norm (by simp) ξ

/-- Restriction does not increase the norm. -/
theorem norm_restrictAtoms_le (ξ : lp (fun _ : Atom n ↦ ℝ) 1) (S : Set (Atom n)) :
    ‖restrictAtoms ξ S‖ ≤ ‖ξ‖ := by
  refine hasSum_le (fun a ↦ ?_) (hasSum_norm_one _) (hasSum_norm_one ξ)
  rw [restrictAtoms_apply, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact norm_indicator_le_norm_self _ _

/-- The norms of the parts belonging to different cubes add up to at most the norm. -/
theorem sum_norm_restrictAtoms_le (ξ : lp (fun _ : Atom n ↦ ℝ) 1)
    (F : Finset (ℤ × (Fin n → ℤ))) :
    ∑ Q ∈ F, ‖restrictAtoms ξ {a | a.index = Q}‖ ≤ ‖ξ‖ := by
  classical
  refine hasSum_le (fun a ↦ ?_) (hasSum_sum fun Q _ ↦ hasSum_norm_one _) (hasSum_norm_one ξ)
  simp only [restrictAtoms_apply, indicator_apply, mem_ofPred_eq, apply_ite abs, abs_zero]
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- An atomic sum is the sum of its parts belonging to finitely many cubes and the rest. -/
theorem eq_sum_restrictAtoms_add (ξ : lp (fun _ : Atom n ↦ ℝ) 1)
    (F : Finset (ℤ × (Fin n → ℤ))) :
    ξ = ∑ Q ∈ F, restrictAtoms ξ {a | a.index = Q} + restrictAtoms ξ {a | a.index ∉ F} := by
  classical
  refine lp.ext (funext fun a ↦ ?_)
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [restrictAtoms_apply, indicator_apply, mem_ofPred_eq]
  rw [Finset.sum_ite_eq]
  by_cases h : a.index ∈ F <;> simp [h]

/-- A functional on `ℓ¹(atoms)` which is at most `C` on the atoms in `S` is at most `C ‖·‖` on sums
of atoms in `S`. -/
theorem abs_apply_restrictAtoms_le (Φ : StrongDual ℝ (lp (fun _ : Atom n ↦ ℝ) 1)) {C : ℝ}
    {S : Set (Atom n)} (h : ∀ a ∈ S, |Φ (lp.single 1 a 1)| ≤ C)
    (ξ : lp (fun _ : Atom n ↦ ℝ) 1) :
    |Φ (restrictAtoms ξ S)| ≤ C * ‖restrictAtoms ξ S‖ := by
  set η := restrictAtoms ξ S
  have h1 := (lp.hasSum_single ENNReal.one_ne_top η).map Φ Φ.continuous
  have h2 := (hasSum_norm_one η).mul_left C
  rw [← h1.tsum_eq, ← h2.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h2.summable.hasSum fun a ↦ ?_
  have hs : lp.single 1 a (η a) = η a • lp.single (E := fun _ : Atom n ↦ ℝ) 1 a 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [Function.comp_apply, hs, map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  by_cases ha : a ∈ S
  · gcongr
    exact h a ha
  · have h0 : η a = 0 := indicator_of_notMem ha _
    rw [h0, abs_zero, mul_zero, mul_zero]

/-! ### Functions bounded by a constant on a cube, in terms of integrals -/

/-- If the integrals of `g` over all sets `s` are at most `M |s ∩ D|`, then `|g| ≤ M` almost
everywhere on `D` and `g = 0` almost everywhere outside `D`. -/
theorem ae_abs_le_indicator_of_setIntegral {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : MeasurableSet D) (hDt : volume D ≠ ⊤) {M : ℝ}
    (h : ∀ s, MeasurableSet s → |∫ x in s, g x| ≤ M * volume.real (s ∩ D)) :
    ∀ᵐ x, |g x| ≤ D.indicator (fun _ ↦ M) x := by
  have hi : Integrable (D.indicator fun _ ↦ M) :=
    (integrable_indicator_iff hD).2 (integrableOn_const hDt)
  have e (s : Set (EuclideanSpace ℝ (Fin n))) :
      ∫ x in s, D.indicator (fun _ ↦ M) x = M * volume.real (s ∩ D) := by
    rw [setIntegral_indicator hD, setIntegral_const, smul_eq_mul, mul_comm]
  have h1 : g ≤ᵐ[volume] D.indicator fun _ ↦ M :=
    ae_le_of_forall_setIntegral_le hg hi fun s hs _ ↦ by
      rw [e]; exact (le_abs_self _).trans (h s hs)
  have h2 : (fun x ↦ -g x) ≤ᵐ[volume] D.indicator fun _ ↦ M :=
    ae_le_of_forall_setIntegral_le hg.neg hi fun s hs _ ↦ by
      rw [e, integral_neg]; exact (neg_le_abs _).trans (h s hs)
  filter_upwards [h1, h2] with x h3 h4
  exact abs_le.2 ⟨by linarith, h3⟩

/-- Sequences dominated by an integrable function are weakly compact in `L¹`. -/
theorem exists_subseq_tendstoWeakL1_of_dominated {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ k, AEStronglyMeasurable (g k)) {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : Integrable b)
    (h : ∀ k, ∀ᵐ x, |g k x| ≤ b x) :
    ∃ (φ : ℕ → ℕ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ), StrictMono φ ∧ Integrable f₀ volume ∧
      TendstoWeakL1 (fun k ↦ g (φ k)) f₀ volume := by
  have hbL : MemLp b 1 volume := memLp_one_iff_integrable.2 hb
  have hle (k : ℕ) : ∀ᵐ x, ‖g k x‖ ≤ ‖b x‖ := (h k).mono fun x hx ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  have hU := uniformIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top hbL
  have hT := unifTight_const (ι := ℕ) ENNReal.one_ne_top hbL
  refine exists_subseq_tendstoWeakL1 ⟨?_, ?_⟩ fun ε hε ↦ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU.unifIntegrable
      (fun _ ↦ zero_le) fun ε ↦ ?_
    exact iSup_mono fun k ↦ iSup_mono fun s ↦ iSup_mono fun _ ↦
      eLpNorm_mono_ae (hg k).restrict (ae_restrict_of_ae (hle k))
  · refine (iSup_le fun k ↦ eLpNorm_mono_ae (hg k) (hle k)).trans_lt hbL.eLpNorm_lt_top
  · obtain ⟨s, hs, hsε⟩ := hT ε hε
    refine ⟨toMeasurable volume s, by rwa [measure_toMeasurable], fun k ↦ ?_⟩
    have hm := (measurableSet_toMeasurable volume s).compl
    refine le_trans (eLpNorm_mono_ae ((hg k).indicator hm) ?_) (hsε k)
    filter_upwards [hle k] with x hx
    by_cases hxs : x ∈ (toMeasurable volume s)ᶜ
    · rw [indicator_of_mem hxs, indicator_of_mem (fun h' ↦ hxs (subset_toMeasurable _ _ h'))]
      exact hx
    · rw [indicator_of_notMem hxs, norm_zero]
      exact norm_nonneg _

/-! ### Test functions -/

/-- Integration against a bounded function, as a functional on `L¹`. -/
def boundedPairing (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : MemLp v ∞ volume) :
    StrongDual ℝ (Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 1 ∞).flip hv.toLp

/-- The value of the functional is the integral of the product. -/
theorem boundedPairing_apply {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLp v ∞ volume)
    (g : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    boundedPairing v hv g = ∫ x, g x * v x := by
  simp only [boundedPairing, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
  exact integral_congr_ae (hv.coeFn_toLp.mono fun y hy ↦ congrArg (g y * ·) hy)

/-- The part over all atoms is everything. -/
theorem restrictAtoms_univ (ξ : lp (fun _ : Atom n ↦ ℝ) 1) : restrictAtoms ξ univ = ξ :=
  lp.ext (funext fun a ↦ by rw [restrictAtoms_apply, indicator_univ])

/-- For `b ∈ BMO` with a bounded representative `v`, the pairing with an atomic sum is the integral
against `v`. -/
theorem functional_eq_integral {b : Space n ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemLp v ∞ volume) (hb : b.toFun =ᵐ[volume] v) (ξ : lp (fun _ : Atom n ↦ ℝ) 1) :
    functional b ξ = ∫ x, atomSum n ξ x * v x := by
  have h := abs_apply_restrictAtoms_le (C := 0) (S := univ)
    (functional b - (boundedPairing v hv).comp (atomSum n)) (fun a _ ↦ by
      have h1 : functional b (lp.single 1 a 1) = coeffs b a := by
        rw [← pairingSpace_mk, pairingSpace_mk_single]
      rw [sub_apply, h1, ContinuousLinearMap.comp_apply, atomSum_single,
        boundedPairing_apply, coeffs, integral_congr_ae (hb.mono fun x hx ↦
          congrArg ((a.1 : EuclideanSpace ℝ (Fin n) → ℝ) x * ·) hx), sub_self, abs_zero]) ξ
  rw [zero_mul, restrictAtoms_univ, abs_nonpos_iff, sub_apply, sub_eq_zero] at h
  rw [h, ContinuousLinearMap.comp_apply, boundedPairing_apply]

/-- **Only finitely many cubes matter**: for a continuous function `v` of compact support and `ε >
0`, `|∫ a v| ≤ ε` for all atoms `a` except those belonging to finitely many cubes of the family. -/
theorem exists_finset_abs_coeffs_le (hn : 0 < n) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : Continuous v) (hvc : HasCompactSupport v) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (ℤ × (Fin n → ℤ)), ∀ a : Atom n, a.index ∉ F →
      |∫ x, (a.1 : EuclideanSpace ℝ (Fin n) → ℝ) x * v x| ≤ ε := by
  have hvi : Integrable v := hv.integrable_of_hasCompactSupport hvc
  obtain ⟨d, hd, hdv⟩ := Metric.uniformContinuous_iff.1
    (hvc.uniformContinuous_of_continuous hv) ε hε
  obtain ⟨R, hR⟩ := hvc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < d / (√n + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((∫ x, |v x|) / ε) (one_lt_two (α := ℝ))
  set Z : ℤ := ⌈max R 0 * 2 ^ k + 2⌉
  refine ⟨Finset.Icc (-(k : ℤ)) m ×ˢ Fintype.piFinset fun _ ↦ Finset.Icc (-Z) Z, fun a haF ↦ ?_⟩
  obtain ⟨φ, c, r, ha, hae, h1, h2, h3⟩ := a.index_spec
  set j := a.index.1
  set z := a.index.2
  have hB := ha.bddMeanZero
  have hV := volume_real_cube_pos c ha.pos
  rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (· * v x) hx)]
  by_cases hj1 : j < -(k : ℤ)
  · -- very small cubes
    have hr : r ≤ (1 / 2 : ℝ) ^ k := by
      refine h2.trans ((zpow_le_zpow_right₀ one_le_two hj1.le).trans_eq ?_)
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hosc : ∀ x ∈ cube c r, |v x - v c| ≤ ε := fun x hx ↦ by
      rw [← Real.dist_eq]
      refine (hdv ((dist_le_of_mem_cube ha.pos.le hx).trans_lt ?_)).le
      have h4 := hr.trans_lt hk
      rw [lt_div_iff₀ (by positivity)] at h4
      nlinarith [ha.pos]
    refine (hB.abs_integral_mul_le hvi.integrableOn (v c)).trans ?_
    have h5 : ∫ x in cube c r, |v x - v c| ≤ ε * volume.real (cube c r) := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const (volume_cube_ne_top c r).lt_top fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact hosc x hx
    calc _ ≤ (volume.real (cube c r))⁻¹ * (ε * volume.real (cube c r)) := by gcongr
      _ = ε := by field_simp
  by_cases hj2 : (m : ℤ) < j
  · -- very large cubes
    have h4 : (2 : ℝ) ^ m ≤ 2 ^ j := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ one_le_two hj2.le
    have h5 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have h6 : (2 : ℝ) ^ m ≤ volume.real (cube c r) := by
      rw [volume_real_cube c ha.pos.le]
      calc (2 : ℝ) ^ m ≤ 2 * r := h4.trans h1.le
        _ ≤ (2 * r) ^ n := le_self_pow₀ ((h5.trans h4).trans h1.le) hn.ne'
    refine (hB.abs_integral_mul_le hvi.integrableOn 0).trans ?_
    simp only [sub_zero]
    rw [inv_mul_le_iff₀ hV]
    calc ∫ x in cube c r, |v x| ≤ ∫ x, |v x| :=
          setIntegral_le_integral hvi.abs (.of_forall fun x ↦ abs_nonneg _)
      _ ≤ 2 ^ m * ε := by rw [div_lt_iff₀ hε] at hm; exact hm.le
      _ ≤ volume.real (cube c r) * ε := by gcongr
  · -- cubes which do not meet the support
    rw [not_lt] at hj1 hj2
    have h0 : ∀ x, φ x * v x = 0 := by
      by_contra! hne
      obtain ⟨x, hx⟩ := hne
      have hxc : x ∈ gridCube j z := h3 (ha.support_subset (left_ne_zero_of_mul hx))
      have hxR : ‖x‖ ≤ R := by
        have := hR (subset_tsupport v (right_ne_zero_of_mul hx))
        rwa [mem_closedBall_zero_iff] at this
      refine haF (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hj1, hj2⟩, Fintype.mem_piFinset.2
        fun i ↦ Finset.mem_Icc.2 (abs_le.1 ?_)⟩)
      have h4 : |x i - 2 ^ j * z i| < 2 ^ (j + 1) := hxc i
      have h5 : |x i| ≤ max R 0 := (PiLp.norm_apply_le x i).trans (hxR.trans (le_max_left _ _))
      have hpos : (0 : ℝ) < 2 ^ j := by positivity
      have h6 : (2 : ℝ) ^ j * |(z i : ℝ)| ≤ max R 0 + 2 ^ j * 2 := by
        rw [zpow_add_one₀ two_ne_zero] at h4
        calc (2 : ℝ) ^ j * |(z i : ℝ)| = |x i - (x i - 2 ^ j * z i)| := by
              rw [sub_sub_cancel, abs_mul, abs_of_pos hpos]
          _ ≤ |x i| + |x i - 2 ^ j * z i| := abs_sub _ _
          _ ≤ _ := add_le_add h5 h4.le
      have h7 : (1 : ℝ) ≤ 2 ^ k * 2 ^ j := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        exact one_le_zpow₀ one_le_two (by linarith)
      have h8 : max R 0 ≤ 2 ^ j * (max R 0 * 2 ^ k) := by
        nlinarith [le_max_right R 0]
      have h9 : |(z i : ℝ)| ≤ max R 0 * 2 ^ k + 2 := by
        refine le_of_mul_le_mul_left ?_ hpos
        rw [mul_add]
        linarith
      have h10 : ((|z i| : ℤ) : ℝ) ≤ (Z : ℝ) := by
        rw [Int.cast_abs]
        exact h9.trans (Int.le_ceil _)
      exact Int.cast_le.1 h10
    simp only [h0, integral_zero, abs_zero]
    exact hε.le

/-! ### Weak compactness -/

/-- The part of an atomic sum which belongs to one cube of the family. -/
def cubePart (ξ : lp (fun _ : Atom n ↦ ℝ) 1) (Q : ℤ × (Fin n → ℤ)) :
    lp (fun _ : Atom n ↦ ℝ) 1 := restrictAtoms ξ {a | a.index = Q}

/-- Integrals over sets of the part belonging to the cube `Q`. -/
theorem abs_setIntegral_cubePart_le (ξ : lp (fun _ : Atom n ↦ ℝ) 1) (Q : ℤ × (Fin n → ℤ))
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    |∫ x in s, atomSum n (cubePart ξ Q) x| ≤
      ‖cubePart ξ Q‖ * (((2 : ℝ) ^ Q.1) ^ n)⁻¹ * volume.real (s ∩ gridCube Q.1 Q.2) := by
  have hv : MemLp (s.indicator fun _ ↦ (1 : ℝ)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    memLp_top_of_bound (aestronglyMeasurable_const.indicator hs) 1
      (.of_forall fun x ↦ by by_cases h : x ∈ s <;> simp [h])
  have e (g : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      boundedPairing _ hv g = ∫ x in s, g x := by
    rw [boundedPairing_apply, ← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases h : x ∈ s <;> simp [h]
  have h := abs_apply_restrictAtoms_le ((boundedPairing _ hv).comp (atomSum n))
    (S := {a | a.index = Q})
    (C := (((2 : ℝ) ^ Q.1) ^ n)⁻¹ * volume.real (s ∩ gridCube Q.1 Q.2)) (fun a ha ↦ by
      rw [ContinuousLinearMap.comp_apply, atomSum_single, e]
      obtain rfl : a.index = Q := ha
      exact a.abs_setIntegral_le hs) ξ
  rw [ContinuousLinearMap.comp_apply, e] at h
  exact h.trans_eq (by rw [cubePart]; ring)

/-- The part belonging to one cube has mean zero. -/
theorem integral_cubePart (ξ : lp (fun _ : Atom n ↦ ℝ) 1) (Q : ℤ × (Fin n → ℤ)) :
    ∫ x, atomSum n (cubePart ξ Q) x = 0 := by
  have hv : MemLp (fun _ ↦ (1 : ℝ)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun x ↦ by simp)
  have h := abs_apply_restrictAtoms_le ((boundedPairing _ hv).comp (atomSum n))
    (S := {a | a.index = Q}) (C := 0) (fun a _ ↦ by
      rw [ContinuousLinearMap.comp_apply, atomSum_single, boundedPairing_apply]
      obtain ⟨φ, c, r, ha, hae, -⟩ := a.index_spec
      simp only [mul_one]
      rw [integral_congr_ae hae, ha.integral_eq_zero, abs_zero]) ξ
  rw [ContinuousLinearMap.comp_apply, boundedPairing_apply, zero_mul, abs_nonpos_iff] at h
  rw [cubePart]
  simpa using h

/-- For each cube of the family, a subsequence of the parts belonging to the cube converges weakly
in `L¹`, together with the norms of the parts. -/
theorem exists_subseq_cubePart {ξ : ℕ → lp (fun _ : Atom n ↦ ℝ) 1} {R : ℝ} (hξ : ∀ k, ‖ξ k‖ ≤ R)
    (Q : ℤ × (Fin n → ℤ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (m : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      Tendsto (fun k ↦ ‖cubePart (ξ (φ k)) Q‖) atTop (𝓝 m) ∧ Integrable f₀ volume ∧
        TendstoWeakL1 (fun k ↦ (atomSum n (cubePart (ξ (φ k)) Q) :
          EuclideanSpace ℝ (Fin n) → ℝ)) f₀ volume := by
  have hle (k : ℕ) : ‖cubePart (ξ k) Q‖ ≤ R := (norm_restrictAtoms_le _ _).trans (hξ k)
  obtain ⟨m, -, φ, hφ, hm⟩ := isCompact_Icc.tendsto_subseq
    (x := fun k ↦ ‖cubePart (ξ k) Q‖) (s := Icc 0 R) fun k ↦ ⟨norm_nonneg _, hle k⟩
  have hDt : volume (gridCube Q.1 Q.2) ≠ ⊤ := volume_cube_ne_top _ _
  have hD := measurableSet_gridCube Q.1 Q.2
  obtain ⟨ψ, f₀, hψ, hf₀, hf⟩ := exists_subseq_tendstoWeakL1_of_dominated
    (g := fun k ↦ (atomSum n (cubePart (ξ (φ k)) Q) : EuclideanSpace ℝ (Fin n) → ℝ))
    (fun k ↦ Lp.aestronglyMeasurable _)
    (b := (gridCube Q.1 Q.2).indicator fun _ ↦ R * (((2 : ℝ) ^ Q.1) ^ n)⁻¹)
    ((integrable_indicator_iff hD).2 (integrableOn_const hDt)) fun k ↦
      ae_abs_le_indicator_of_setIntegral (L1.integrable_coeFn _) hD hDt fun s hs ↦
        (abs_setIntegral_cubePart_le _ Q hs).trans (by gcongr; exact hle _)
  exact ⟨φ ∘ ψ, hφ.comp hψ, m, f₀, hm.comp hψ.tendsto_atTop, hf₀, hf⟩

/-- **Weak compactness in the Hardy space** (Coifman–Weiss): a bounded sequence in `H¹(ℝⁿ)` has a
subsequence which converges, tested against continuous functions of compact support, to an element
of `H¹`. -/
theorem H1.exists_subseq_tendsto (hn : 0 < n) {x : ℕ → H1 n} {R : ℝ} (hx : ∀ k, ‖x k‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : H1 n, ‖y‖ ≤ 4 ^ n * (R + 1) ∧
      ∀ (b : Space n ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ), Continuous v → HasCompactSupport v →
        b.toFun =ᵐ[volume] v →
          Tendsto (fun k ↦ pairingSpace b (x (φ k))) atTop (𝓝 (pairingSpace b y)) := by
  -- atomic decompositions
  have hrep (k : ℕ) : ∃ ξ : lp (fun _ : Atom n ↦ ℝ) 1,
      (Submodule.Quotient.mk ξ : H1 n) = x k ∧ ‖ξ‖ ≤ R + 1 := by
    obtain ⟨ξ, h1, h2⟩ := Submodule.Quotient.norm_mk_lt (x k) one_pos
    exact ⟨ξ, h1, h2.le.trans (by linarith [hx k])⟩
  choose ξ hξx hξ using hrep
  -- a diagonal sequence
  obtain ⟨e, he⟩ := exists_surjective_nat (ℤ × (Fin n → ℤ))
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall (P := fun i φ ↦
      ∃ (m : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        Tendsto (fun k ↦ ‖cubePart (ξ (φ k)) (e i)‖) atTop (𝓝 m) ∧ Integrable f₀ volume ∧
          TendstoWeakL1 (fun k ↦ (atomSum n (cubePart (ξ (φ k)) (e i)) :
            EuclideanSpace ℝ (Fin n) → ℝ)) f₀ volume)
    (fun i φ _ ↦ exists_subseq_cubePart (fun k ↦ hξ (φ k)) (e i))
    (fun i φ ψ hψ ⟨m, f₀, h1, h2, h3⟩ ↦
      ⟨m, f₀, h1.comp hψ.tendsto_atTop, h2, h3.comp_strictMono hψ⟩)
    (fun i φ l ⟨m, f₀, h1, h2, h3⟩ ↦ ⟨m, f₀, (tendsto_add_atTop_iff_nat l).1 h1, h2,
      fun g hg hg1 ↦ (tendsto_add_atTop_iff_nat l).1 (h3 g hg hg1)⟩)
  have hP' (Q : ℤ × (Fin n → ℤ)) := (he Q).elim fun i hi ↦ hi ▸ hP i
  choose m f₀ hm hf₀ hw using hP'
  refine ⟨φ, hφ, ?_⟩
  have hm0 (Q : ℤ × (Fin n → ℤ)) : 0 ≤ m Q := ge_of_tendsto' (hm Q) fun k ↦ norm_nonneg _
  have hmsum (F : Finset (ℤ × (Fin n → ℤ))) : ∑ Q ∈ F, m Q ≤ R + 1 :=
    le_of_tendsto' (tendsto_finsetSum F fun Q _ ↦ hm Q) fun k ↦
      (sum_norm_restrictAtoms_le _ F).trans (hξ _)
  have hms : Summable m := summable_of_sum_le hm0 hmsum
  -- weak limits tested with bounded functions
  have hwt (Q : ℤ × (Fin n → ℤ)) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : StronglyMeasurable v)
      {C : ℝ} (hC : ∀ x, |v x| ≤ C) :
      Tendsto (fun k ↦ ∫ x, atomSum n (cubePart (ξ (φ k)) Q) x * v x) atTop
        (𝓝 (∫ x, f₀ Q x * v x)) := by
    have h := (hw Q).tendsto_integral hv (C := C) hC
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h
  -- the limits are multiples of atoms
  have hlim (Q : ℤ × (Fin n → ℤ)) : ∃ y : H1 n, ‖y‖ ≤ 4 ^ n * m Q ∧
      ∀ b : Space n ℝ, pairingSpace b y = ∫ x, f₀ Q x * b.toFun x := by
    set D := gridCube Q.1 Q.2
    have hD : MeasurableSet D := measurableSet_gridCube _ _
    have hDt : volume D ≠ ⊤ := volume_cube_ne_top _ _
    have h1 : ∀ᵐ x, |f₀ Q x| ≤ D.indicator (fun _ ↦ m Q * (((2 : ℝ) ^ Q.1) ^ n)⁻¹) x := by
      refine ae_abs_le_indicator_of_setIntegral (hf₀ Q) hD hDt fun s hs ↦ ?_
      have h2 := hwt Q (v := s.indicator fun _ ↦ 1) (stronglyMeasurable_const.indicator hs)
        (C := 1) fun x ↦ by by_cases h : x ∈ s <;> simp [h]
      have h3 (g : EuclideanSpace ℝ (Fin n) → ℝ) :
          ∫ x, g x * s.indicator (fun _ ↦ 1) x = ∫ x in s, g x := by
        rw [← integral_indicator hs]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases h : x ∈ s <;> simp [h]
      simp only [h3] at h2
      exact le_of_tendsto_of_tendsto' h2.abs (((hm Q).mul_const _).mul_const _) fun k ↦
        abs_setIntegral_cubePart_le _ Q hs
    have h0 : ∫ x, f₀ Q x = 0 := by
      have h2 := hwt Q (v := fun _ ↦ 1) stronglyMeasurable_const (C := 1) fun x ↦ by simp
      simp only [mul_one, integral_cubePart] at h2
      exact tendsto_nhds_unique h2 tendsto_const_nhds
    have hae : D.indicator (f₀ Q) =ᵐ[volume] f₀ Q := by
      filter_upwards [h1] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD]
      · rw [indicator_of_notMem hxD, abs_nonpos_iff] at hx
        rw [indicator_of_notMem hxD, hx]
    have hB : BddMeanZero (D.indicator (f₀ Q)) (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ Q.1 * Q.2 i)
        (2 ^ (Q.1 + 1)) (m Q * (((2 : ℝ) ^ Q.1) ^ n)⁻¹) := by
      refine ⟨by positivity, (hf₀ Q).aestronglyMeasurable.indicator hD, support_indicator_subset,
        ?_, by rw [integral_congr_ae hae, h0]⟩
      have hM : 0 ≤ m Q * (((2 : ℝ) ^ Q.1) ^ n)⁻¹ := mul_nonneg (hm0 Q) (by positivity)
      filter_upwards [h1, hae] with x hx hx'
      rw [hx']
      exact hx.trans (indicator_le_self' (fun _ _ ↦ hM) x)
    obtain ⟨y, -, hy, hyb⟩ := exists_H1_of_bddMeanZero hB
    refine ⟨y, hy.trans_eq ?_, fun b ↦ ?_⟩
    · have hpos : (0 : ℝ) < 2 ^ Q.1 := by positivity
      rw [volume_real_cube _ (by positivity), zpow_add_one₀ two_ne_zero,
        show 2 * ((2 : ℝ) ^ Q.1 * 2) = 4 * 2 ^ Q.1 by ring, mul_pow]
      field_simp
    · rw [hyb]
      exact integral_congr_ae (hae.mono fun x hx ↦ congrArg (· * b.toFun x) hx)
  choose y hy hyb using hlim
  have hys : Summable y := .of_norm_bounded (hms.mul_left (4 ^ n)) hy
  refine ⟨∑' Q, y Q, ?_, fun b v hv hvc hbv ↦ ?_⟩
  · refine (tsum_of_norm_bounded (hms.mul_left (4 ^ n)).hasSum hy).trans ?_
    rw [tsum_mul_left]
    gcongr
    exact hms.tsum_le_of_sum_le hmsum
  -- convergence
  obtain ⟨C, hC⟩ := hvc.exists_bound_of_continuous hv
  have hvL : MemLp v ∞ volume := memLp_top_of_bound hv.aestronglyMeasurable C (.of_forall hC)
  have hR : 0 ≤ R + 1 := (norm_nonneg _).trans (hξ 0)
  have hcoef (a : Atom n) : functional b (lp.single 1 a 1) =
      ∫ x, (a.1 : EuclideanSpace ℝ (Fin n) → ℝ) x * v x := by
    rw [functional_eq_integral hvL hbv, atomSum_single]
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  set η := ε / (2 * (R + 1) + 2)
  have hη : 0 < η := by positivity
  obtain ⟨F, hF⟩ := exists_finset_abs_coeffs_le hn hv hvc hη
  -- the finitely many cubes in `F`
  have hfin : Tendsto (fun k ↦ ∑ Q ∈ F, functional b (cubePart (ξ (φ k)) Q)) atTop
      (𝓝 (∑ Q ∈ F, pairingSpace b (y Q))) := by
    refine tendsto_finsetSum F fun Q _ ↦ ?_
    simp only [functional_eq_integral hvL hbv]
    rw [hyb, integral_congr_ae (hbv.mono fun x hx ↦ congrArg (f₀ Q x * ·) hx)]
    exact hwt Q hv.stronglyMeasurable hC
  -- the remaining cubes, for the sequence
  have htail (k : ℕ) : |pairingSpace b (x (φ k)) - ∑ Q ∈ F, functional b (cubePart (ξ (φ k)) Q)| ≤
      η * (R + 1) := by
    have h1 : pairingSpace b (x (φ k)) - ∑ Q ∈ F, functional b (cubePart (ξ (φ k)) Q) =
        functional b (restrictAtoms (ξ (φ k)) {a | a.index ∉ F}) := by
      rw [← hξx, pairingSpace_mk]
      nth_rewrite 1 [eq_sum_restrictAtoms_add (ξ (φ k)) F]
      rw [map_add, map_sum]
      exact add_sub_cancel_left _ _
    rw [h1]
    refine (abs_apply_restrictAtoms_le (functional b) (C := η) (fun a ha ↦ ?_) _).trans ?_
    · rw [hcoef]
      exact hF a ha
    · gcongr
      exact (norm_restrictAtoms_le _ _).trans (hξ _)
  -- the remaining cubes, for the limit
  have hytail (Q : ℤ × (Fin n → ℤ)) (hQ : Q ∉ F) : |pairingSpace b (y Q)| ≤ η * m Q := by
    rw [hyb, integral_congr_ae (hbv.mono fun x hx ↦ congrArg (f₀ Q x * ·) hx)]
    refine le_of_tendsto_of_tendsto' (hwt Q hv.stronglyMeasurable hC).abs ((hm Q).const_mul η)
      fun k ↦ ?_
    rw [← functional_eq_integral hvL hbv]
    refine abs_apply_restrictAtoms_le (functional b) (fun a ha ↦ ?_) _
    rw [hcoef]
    refine hF a ?_
    rwa [show a.index = Q from ha]
  have hlimtail : |pairingSpace b (∑' Q, y Q) - ∑ Q ∈ F, pairingSpace b (y Q)| ≤
      η * (R + 1) := by
    have h1 : HasSum (fun Q ↦ pairingSpace b (y Q)) (pairingSpace b (∑' Q, y Q)) :=
      hys.hasSum.map (pairingSpace b) (pairingSpace b).continuous
    have h2 : HasSum (fun Q ↦ if Q ∈ F then pairingSpace b (y Q) else 0)
        (∑ Q ∈ F, pairingSpace b (y Q)) := by
      have h3 := hasSum_sum_of_ne_finset_zero (s := F) (L := .unconditional _)
        (f := fun Q ↦ if Q ∈ F then pairingSpace b (y Q) else 0) fun Q hQ ↦ by simp [hQ]
      have h3' : ∑ Q ∈ F, (if Q ∈ F then pairingSpace b (y Q) else 0) =
          ∑ Q ∈ F, pairingSpace b (y Q) := Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
      rwa [h3'] at h3
    have h4 := h1.sub h2
    rw [← h4.tsum_eq, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hms.mul_left η).hasSum fun Q ↦ ?_).trans ?_
    · by_cases hQ : Q ∈ F
      · simp only [hQ, ite_true, sub_self, norm_zero]
        exact mul_nonneg hη.le (hm0 Q)
      · simp only [hQ, ite_false, sub_zero]
        exact hytail Q hQ
    · rw [tsum_mul_left]
      gcongr
      exact hms.tsum_le_of_sum_le hmsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop'.1 hfin η hη
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := htail k
  have h2 := hN k hk
  have hεη : η * (2 * (R + 1) + 2) = ε := div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq] at h2 ⊢
  rw [abs_le] at h1 hlimtail
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hlimtail.1, hlimtail.2]

end BMO
