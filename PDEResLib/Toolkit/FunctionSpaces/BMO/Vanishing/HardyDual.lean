import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension
import PDEResLib.Toolkit.FunctionSpaces.BMO.Hardy.WeakCompactness
import PDEResLib.Toolkit.FunctionSpaces.BMO.Vanishing.Basic

/-!
# The Hardy space as a dual space

The Hardy space `H¹(ℝⁿ)` is the dual of the closure in `BMO` of the continuous functions of compact
support (Coifman–Weiss). This closure is contained in `VMO`. It is smaller than `VMO`, which
is the closure of the uniformly continuous functions; the strictness is not proved here.

For the proof, let `ℓ` be a functional on the closure. By the Hahn–Banach theorem and Fefferman's
duality, finitely many values of `ℓ` are attained up to a small error by elements of `H¹` of norm at
most `2 ‖ℓ‖`. By weak compactness these elements converge along a subsequence to an element of `H¹`,
which represents `ℓ` on a countable dense set and hence everywhere.

## Main definitions

* `BMO.testFunctions n`: the elements of `BMO` with a continuous representative of compact support;
* `BMO.cmo n`: their closure in `BMO`.

## Main results

* `BMO.cmo_le_vmo`: `cmo n` is contained in `VMO`;
* `BMO.norm_le_mul_norm_hardyToDual`: `‖x‖ ≤ 3 · 4ⁿ ‖⟨x, ·⟩‖` for `x ∈ H¹`;
* `BMO.hardyEquivDual`: the pairing is an isomorphism of `H¹(ℝⁿ)` onto the dual of `cmo n`.
-/

open MeasureTheory Set Filter Topology PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace BMO

variable {n : ℕ}

/-- Continuous functions of compact support are in `BMO`. -/
theorem memBMO_of_hasCompactSupport {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v) : MemBMO v := by
  obtain ⟨C, hC⟩ := hvc.exists_bound_of_continuous hv
  exact memBMOOn_of_ae_norm_le hv.aestronglyMeasurable (.of_forall hC)

/-- Continuous functions of compact support as elements of `BMO`. -/
def ofTest (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : Continuous v) (hvc : HasCompactSupport v) :
    Space n ℝ := Space.mk v (memBMO_of_hasCompactSupport hv hvc) hv.aestronglyMeasurable

/-- The representative of `ofTest v`. -/
theorem toFun_ofTest {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v) : (ofTest v hv hvc).toFun =ᵐ[volume] v :=
  Space.toFun_mk _ _ _

variable (n) in
/-- The elements of `BMO` which have a continuous representative of compact support. -/
def testFunctions : Submodule ℝ (Space n ℝ) where
  carrier := {b | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ HasCompactSupport v ∧
    b.toFun =ᵐ[volume] v}
  add_mem' := by
    rintro b b' ⟨v, hv, hvc, hb⟩ ⟨v', hv', hvc', hb'⟩
    exact ⟨v + v', hv.add hv', hvc.add hvc', (Space.toFun_add b b').trans (hb.add hb')⟩
  zero_mem' := ⟨0, continuous_zero, .zero, Space.toFun_zero⟩
  smul_mem' := by
    rintro a b ⟨v, hv, hvc, hb⟩
    exact ⟨a • v, hv.const_smul a, hvc.smul_left (f := fun _ ↦ a),
      (Space.toFun_smul a b).trans (hb.const_smul a)⟩

variable (n) in
/-- The closure in `BMO` of the continuous functions of compact support. -/
def cmo : Submodule ℝ (Space n ℝ) := (testFunctions n).topologicalClosure

/-- `ofTest v` is a test function. -/
theorem ofTest_mem {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v) : ofTest v hv hvc ∈ testFunctions n :=
  ⟨v, hv, hvc, toFun_ofTest hv hvc⟩

/-- **The closure of the continuous functions of compact support is contained in `VMO`.** -/
theorem cmo_le_vmo : cmo n ≤ vmo n ℝ := by
  refine Submodule.topologicalClosure_minimal _ ?_ isClosed_vmo
  rintro b ⟨v, hv, hvc, hb⟩
  exact (memVMO_of_uniformContinuous (memBMO_of_hasCompactSupport hv hvc)
    (hvc.uniformContinuous_of_continuous hv)).congr hb.symm

/-- The distance in `BMO` of two continuous functions is at most twice their uniform distance. -/
theorem dist_ofTest_le {v w : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v) (hw : Continuous w) (hwc : HasCompactSupport w) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, |v x - w x| ≤ M) :
    dist (ofTest v hv hvc) (ofTest w hw hwc) ≤ 2 * M := by
  rw [Space.dist_eq, seminorm_congr_ae ((toFun_ofTest hv hvc).sub (toFun_ofTest hw hwc))]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (seminormOn_le_of_ae_norm_le (.of_forall h))

variable (n) in
/-- There is a sequence of test functions which is dense in `cmo n`. -/
theorem exists_denseRange_test : ∃ w : ℕ → Space n ℝ, (∀ i, w i ∈ testFunctions n) ∧
    ∀ b ∈ cmo n, ∀ ε : ℝ, 0 < ε → ∃ i, dist b (w i) < ε := by
  -- cutoff functions
  have hcut (R : ℕ) : ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ Metric.closedBall 0 (R : ℝ), χ x = 1) ∧ ∀ x, |χ x| ≤ 1 := by
    obtain ⟨χ, h1, h2, -, h4, h5⟩ := exists_smooth_cutoff
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ)) isOpen_univ (subset_univ _)
    exact ⟨χ, h1.continuous, h2, fun x hx ↦ h4 hx, fun x ↦ by
      rw [abs_of_nonneg (h5 x).1]; exact (h5 x).2⟩
  choose χ hχ hχc hχ1 hχb using hcut
  set D := TopologicalSpace.denseSeq C(EuclideanSpace ℝ (Fin n), ℝ)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  have hc (p : ℕ × ℕ) : Continuous fun x ↦ χ p.1 x * D p.2 x := (hχ p.1).mul (D p.2).continuous
  have hcc (p : ℕ × ℕ) : HasCompactSupport fun x ↦ χ p.1 x * D p.2 x := (hχc p.1).mul_right
  refine ⟨fun i ↦ ofTest _ (hc (e i)) (hcc (e i)), fun i ↦ ofTest_mem _ _, fun b hb ε hε ↦ ?_⟩
  obtain ⟨b', ⟨v, hv, hvc, hbv⟩, hbb'⟩ := Metric.mem_closure_iff.1 hb (ε / 2) (half_pos hε)
  -- approximate `v` uniformly on a compact set
  obtain ⟨R₀, hR₀⟩ := hvc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_ge R₀
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1
    ((TopologicalSpace.denseRange_denseSeq C(EuclideanSpace ℝ (Fin n), ℝ)) ⟨v, hv⟩)
  have h1 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hulim)
    (tsupport (χ R)) (hχc R)
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.1 h1) (ε / 8) (by positivity)).exists
  obtain ⟨j, hj⟩ := hu k
  obtain ⟨i, hi⟩ := he (R, j)
  refine ⟨i, ?_⟩
  have h2 (x : EuclideanSpace ℝ (Fin n)) : |v x - χ (e i).1 x * D (e i).2 x| ≤ ε / 8 := by
    rw [hi]
    have h3 : v x = χ R x * v x := by
      by_cases hx : x ∈ tsupport v
      · rw [hχ1 R x (Metric.closedBall_subset_closedBall hR (hR₀ hx)), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [h3, ← mul_sub, abs_mul]
    by_cases hx : x ∈ tsupport (χ R)
    · have h4 := hk x hx
      rw [← hj, Real.dist_eq] at h4
      calc |χ R x| * |v x - D j x| ≤ 1 * (ε / 8) := by
            gcongr
            · exact hχb R x
            · exact h4.le
        _ = ε / 8 := one_mul _
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]
      positivity
  have h5 : dist b' (ofTest v hv hvc) = 0 := by
    rw [Space.dist_eq, seminorm_congr_ae (hbv.sub (toFun_ofTest hv hvc)), sub_self, seminorm,
      Pi.zero_def, seminormOn_const, ENNReal.toReal_zero]
  calc dist b _ ≤ dist b b' + (dist b' (ofTest v hv hvc) + dist (ofTest v hv hvc) _) :=
        (dist_triangle _ b' _).trans (by gcongr; exact dist_triangle _ _ _)
    _ < ε / 2 + (0 + 2 * (ε / 8)) + ε / 4 := by
        have := dist_ofTest_le hv hvc (hc (e i)) (hcc (e i)) (by positivity) h2
        rw [h5]
        linarith
    _ = ε := by ring

variable (n) in
/-- The pairing of `H¹` with the closure of the test functions. -/
def hardyToDual : H1 n →L[ℝ] StrongDual ℝ (cmo n) :=
  ((pairingSpace (n := n)).comp (cmo n).subtypeL).flip

/-- The value of the pairing. -/
theorem hardyToDual_apply (x : H1 n) (b : cmo n) :
    hardyToDual n x b = pairingSpace (b : Space n ℝ) x := rfl

/-- An element of `H¹` is determined by its pairing with test functions. -/
theorem ker_hardyToDual : (hardyToDual n).ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ ξ => ?_
  have h0 : ∀ᵐ x, atomSum n ξ x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (L1.integrable_coeFn _).locallyIntegrable
      fun v hv hvc ↦ ?_
    obtain ⟨C, hC⟩ := hvc.exists_bound_of_continuous hv.continuous
    have h1 : hardyToDual n (Submodule.Quotient.mk ξ) ⟨ofTest v hv.continuous hvc,
        (testFunctions n).le_topologicalClosure (ofTest_mem _ _)⟩ = 0 := by
      rw [show hardyToDual n (Submodule.Quotient.mk ξ) = 0 from hx, zero_apply]
    rw [hardyToDual_apply, pairingSpace_mk, functional_eq_integral
      (memLp_top_of_bound hv.continuous.aestronglyMeasurable C (.of_forall hC))
      (toFun_ofTest _ _)] at h1
    simpa only [smul_eq_mul, mul_comm] using h1
  refine H1.toL1_injective ?_
  rw [map_zero, H1.toL1_mk]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 h0

/-- **Helly's step**: finitely many values of a functional `ℓ` on the closure of the test functions
are attained, up to a small error, by an element of `H¹` of norm at most `2 ‖ℓ‖`. -/
theorem exists_H1_approx (ℓ : StrongDual ℝ (cmo n)) (w : ℕ → cmo n) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H1 n, ‖x‖ ≤ 2 * ‖ℓ‖ ∧ ∀ i < N, |pairingSpace (w i : Space n ℝ) x - ℓ (w i)| < ε := by
  set M := 2 * ‖ℓ‖
  have hM : 0 ≤ M := by positivity
  set L : H1 n →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin N ↦ pairingSpace (w i : Space n ℝ)
  set p : Fin N → ℝ := fun i ↦ ℓ (w i)
  have hconv : Convex ℝ (closure (L '' Metric.closedBall 0 M)) :=
    ((convex_closedBall (0 : H1 n) M).is_linear_image L.toLinearMap.isLinear).closure
  by_cases hp : p ∈ closure (L '' Metric.closedBall 0 M)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hp ε hε
    refine ⟨x, mem_closedBall_zero_iff.1 hx, fun i hi ↦ ?_⟩
    have h1 := (dist_le_pi_dist p (L x) ⟨i, hi⟩).trans_lt hd
    rw [dist_comm, Real.dist_eq] at h1
    exact h1
  exfalso
  obtain ⟨f, u, hfu, hup⟩ := geometric_hahn_banach_closed_point hconv isClosed_closure hp
  set α : Fin N → ℝ := fun i ↦ f (Pi.single i 1)
  have hf (q : Fin N → ℝ) : f q = ∑ i, α i * q i := by
    conv_lhs => rw [← Finset.univ_sum_single q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : Pi.single i (q i) = q i • (Pi.single i 1 : Fin N → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  set b : cmo n := ∑ i, α i • w i
  have hfL (x : H1 n) : f (L x) = pairingSpace (b : Space n ℝ) x := by
    rw [hf, ← hardyToDual_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  have hfp : f p = ℓ b := by
    rw [hf, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  have hball (x : H1 n) (hx : ‖x‖ ≤ M) : pairingSpace (b : Space n ℝ) x < u := by
    rw [← hfL]
    exact hfu _ (subset_closure ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩)
  have hu0 : 0 < u := by simpa using hball 0 (by simpa using hM)
  have hbM : M * ‖pairingSpace (b : Space n ℝ)‖ ≤ u := by
    rcases hM.eq_or_lt with hM0 | hM0
    · rw [← hM0, zero_mul]
      exact hu0.le
    rw [mul_comm, ← le_div_iff₀ hM0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 (s : ℝ) (hs : |s| = 1) : s * pairingSpace (b : Space n ℝ) x ≤ u / M * ‖x‖ := by
      have h2 := hball ((s * (M / ‖x‖)) • x) (by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (by positivity),
          div_mul_cancel₀ _ hxn.ne'])
      rw [map_smul, smul_eq_mul] at h2
      have h3 : s * pairingSpace (b : Space n ℝ) x =
          s * (M / ‖x‖) * pairingSpace (b : Space n ℝ) x * (‖x‖ / M) := by field_simp
      rw [h3, div_mul_eq_mul_div, ← mul_div_assoc]
      gcongr
    rw [Real.norm_eq_abs]
    refine abs_le'.2 ⟨by simpa using h1 1 (by simp), by simpa using h1 (-1) (by simp)⟩
  have h1 : ℓ b ≤ ‖ℓ‖ * ‖(b : Space n ℝ)‖ := (le_abs_self _).trans (ℓ.le_opNorm b)
  have h2 := norm_le_two_mul_norm_pairingSpace (b : Space n ℝ)
  have h3 : ‖ℓ‖ * ‖(b : Space n ℝ)‖ ≤ M * ‖pairingSpace (b : Space n ℝ)‖ := by
    calc _ ≤ ‖ℓ‖ * (2 * ‖pairingSpace (b : Space n ℝ)‖) := by gcongr
      _ = _ := by ring
  rw [hfp] at hup
  linarith

/-- Every functional on the closure of the test functions is given by an element of `H¹`, with a
bound for the norm. -/
theorem exists_hardyToDual_eq (hn : 0 < n) (ℓ : StrongDual ℝ (cmo n)) :
    ∃ y : H1 n, ‖y‖ ≤ 4 ^ n * (2 * ‖ℓ‖ + 1) ∧ hardyToDual n y = ℓ := by
  obtain ⟨w, hw, hdense⟩ := exists_denseRange_test n
  set w' : ℕ → cmo n := fun i ↦ ⟨w i, (testFunctions n).le_topologicalClosure (hw i)⟩
  choose x hx hxw using fun N : ℕ ↦ exists_H1_approx ℓ w' N (ε := 1 / ((N : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, y, hyn, hy⟩ := H1.exists_subseq_tendsto hn hx
  refine ⟨y, hyn, ?_⟩
  have hd : DenseRange w' := Metric.dense_iff.2 fun b ε hε ↦ by
    obtain ⟨i, hi⟩ := hdense b b.2 ε hε
    exact ⟨w' i, by rw [Metric.mem_ball, dist_comm]; exact hi, i, rfl⟩
  have heq : ⇑(hardyToDual n y) = ⇑ℓ :=
    hd.equalizer (hardyToDual n y).continuous ℓ.continuous (funext fun i ↦ by
      obtain ⟨v, hv, hvc, hb⟩ := hw i
      have h1 := hy (w i) v hv hvc hb
      have h2 : Tendsto (fun k ↦ pairingSpace (w i) (x (φ k))) atTop (𝓝 (ℓ (w' i))) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
        filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop i] with k hk
        rw [Real.dist_eq]
        exact (hxw (φ k) i hk).le
      exact tendsto_nhds_unique h1 h2)
  exact ContinuousLinearMap.ext fun b ↦ congrFun heq b

/-- The norm of the dual space is homogeneous (instance search does not find this by itself for the
dual of a submodule). -/
instance : NormSMulClass ℝ (StrongDual ℝ (cmo n)) :=
  @NormedSpace.toNormSMulClass ℝ (StrongDual ℝ (cmo n)) _ _ inferInstance

/-- The norm of the functional is bounded by the norm in `H¹`. -/
theorem norm_hardyToDual_le (x : H1 n) : ‖hardyToDual n x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun b ↦ ?_
  rw [hardyToDual_apply, mul_comm]
  exact ((pairingSpace (b : Space n ℝ)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_pairingFun_le _) (norm_nonneg x))

/-- The norm in `H¹` is bounded by the norm of the functional. -/
theorem norm_le_mul_norm_hardyToDual (hn : 0 < n) (x : H1 n) :
    ‖x‖ ≤ 3 * 4 ^ n * ‖hardyToDual n x‖ := by
  have hinj {x y : H1 n} (h : hardyToDual n x = hardyToDual n y) : x = y :=
    LinearMap.ker_eq_bot.1 (ker_hardyToDual (n := n)) h
  set t := ‖hardyToDual n x‖
  rcases (norm_nonneg (hardyToDual n x)).eq_or_lt with h0 | ht
  · have h1 : hardyToDual n x = 0 := ContinuousLinearMap.ext fun b ↦ by
      have h2 := (hardyToDual n x).le_opNorm b
      rw [← h0, zero_mul] at h2
      exact norm_le_zero_iff.1 h2
    rw [hinj (h1.trans (map_zero _).symm), norm_zero]
    positivity
  · obtain ⟨y, hy, hyx⟩ := exists_hardyToDual_eq hn (hardyToDual n (t⁻¹ • x))
    rw [hinj hyx, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ ht.ne', inv_mul_le_iff₀ ht] at hy
    exact hy.trans_eq (by ring)

/-- The pairing of `H¹` with the closure of the test functions, as a linear isomorphism. -/
def hardyLinearEquivDual (hn : 0 < n) : H1 n ≃ₗ[ℝ] StrongDual ℝ (cmo n) :=
  LinearEquiv.ofBijective (hardyToDual n).toLinearMap
    ⟨LinearMap.ker_eq_bot.1 ker_hardyToDual, fun ℓ ↦
      (exists_hardyToDual_eq hn ℓ).imp fun _ h ↦ h.2⟩

/-- **The Hardy space `H¹(ℝⁿ)` is the dual of the closure in `BMO` of the continuous functions of
compact support** (Coifman–Weiss). -/
def hardyEquivDual (hn : 0 < n) : H1 n ≃L[ℝ] StrongDual ℝ (cmo n) :=
  @LinearEquiv.toContinuousLinearEquivOfBounds ℝ ℝ (H1 n) (StrongDual ℝ (cmo n)) _ _ _ _
    inferInstance inferInstance _ _ _ _ (hardyLinearEquivDual hn) 1 (3 * 4 ^ n)
    (fun x ↦ (norm_hardyToDual_le x).trans_eq (one_mul _).symm) fun ℓ ↦ by
      obtain ⟨x, rfl⟩ := (hardyLinearEquivDual hn).surjective ℓ
      rw [LinearEquiv.symm_apply_apply]
      exact norm_le_mul_norm_hardyToDual hn x

/-- The isomorphism is the pairing of `H¹` and `BMO`. -/
theorem hardyEquivDual_apply (hn : 0 < n) (x : H1 n) (b : cmo n) :
    hardyEquivDual hn x b = pairingSpace (b : Space n ℝ) x := rfl

end BMO
