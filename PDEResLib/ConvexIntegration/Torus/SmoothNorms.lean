import PDEResLib.ConvexIntegration.Torus.Calculus

/-!
# Sup norms and `C^k` norms of periodic functions

For a bounded function `f : ℝ^ι → E` the sup norm `supNorm f = ⨆ x, ‖f x‖`, and for a periodic `C^k`
function the `C^k` norm `cNorm k f = Σ_{j ≤ k} supNorm (D^j f)` (all derivatives are periodic and
continuous, hence bounded). These are the `‖·‖_{C^k}` norms of Modena–Székelyhidi.

* `norm_le_supNorm`, `supNorm_le`: the defining inequalities;
* `IsPeriodic.norm_iteratedFDeriv_le_cNorm`: `‖D^j f (x)‖ ≤ ‖f‖_{C^k}` for `j ≤ k`;
* `cNorm_mono`: `‖f‖_{C^k} ≤ ‖f‖_{C^{k'}}` for `k ≤ k'`;
* `eLpNorm_le_supNorm`: `‖f‖_{L^p(𝕋^ι)} ≤ sup |f|`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Torus

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sup norm `⨆ x, ‖f x‖` (a real number; `0` by convention if `f` is unbounded). -/
noncomputable def supNorm (f : (ι → ℝ) → E) : ℝ := ⨆ x, ‖f x‖

section supNorm

variable {f : (ι → ℝ) → E}

omit [Fintype ι] [NormedSpace ℝ E] in
/-- The supremum norm of `f` is nonnegative. -/
theorem supNorm_nonneg (f : (ι → ℝ) → E) : 0 ≤ supNorm f :=
  Real.iSup_nonneg fun x ↦ norm_nonneg (f x)

omit [Fintype ι] [NormedSpace ℝ E] in
/-- If `range fun x ↦ ‖f x‖` is bounded above, then the norm of `f x` is bounded above by the
supremum norm of `f`. -/
theorem norm_le_supNorm (hb : BddAbove (range fun x ↦ ‖f x‖)) (x : ι → ℝ) :
    ‖f x‖ ≤ supNorm f :=
  le_ciSup hb x

omit [Fintype ι] [NormedSpace ℝ E] in
/-- If `0 ≤ C` and `∀ x, ‖f x‖ ≤ C`, then the supremum norm of `f` is bounded above by `C`. -/
theorem supNorm_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : supNorm f ≤ C :=
  Real.iSup_le h hC

omit [NormedSpace ℝ E] in
omit [Fintype ι] in
/-- A continuous periodic function has bounded norm. -/
theorem IsPeriodic.bddAbove_norm [Finite ι] (hf : IsPeriodic f) (hc : Continuous f) :
    BddAbove (range fun x ↦ ‖f x‖) := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := hf.exists_bound hc
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

omit [Fintype ι] [NormedSpace ℝ E] in
/-- If `f` is periodic and `f` is continuous, then the norm of `f x` is bounded above by the
supremum norm of `f`. -/
theorem IsPeriodic.norm_le_supNorm [Finite ι] (hf : IsPeriodic f) (hc : Continuous f)
    (x : ι → ℝ) :
    ‖f x‖ ≤ supNorm f :=
  Torus.norm_le_supNorm (hf.bddAbove_norm hc) x

omit [NormedSpace ℝ E] in
/-- `‖f‖_{L^p(𝕋^ι)} ≤ sup |f|` for a bounded function. -/
theorem eLpNorm_le_supNorm (hfm : AEStronglyMeasurable f (vol ι))
    (hb : BddAbove (range fun x ↦ ‖f x‖)) (p : ENNReal) :
    eLpNorm f p (vol ι) ≤ ENNReal.ofReal (supNorm f) :=
  eLpNorm_le_of_forall_le hfm (.of_forall (Torus.norm_le_supNorm hb))

omit [NormedSpace ℝ E] in
/-- If `f` is periodic and `f` is continuous, then the $L^{p}$ seminorm of `f` for `vol ι` is
bounded above by the nonnegative extended-real value of `supNorm f`. -/
theorem IsPeriodic.eLpNorm_le_supNorm (hf : IsPeriodic f) (hc : Continuous f) (p : ENNReal) :
    eLpNorm f p (vol ι) ≤ ENNReal.ofReal (supNorm f) := by
  exact Torus.eLpNorm_le_supNorm hc.aestronglyMeasurable (hf.bddAbove_norm hc) p

omit [Fintype ι] in
/-- The supremum norm of `c • f` equals `|c| * supNorm f`. -/
theorem supNorm_const_smul (c : ℝ) (f : (ι → ℝ) → E) : supNorm (c • f) = |c| * supNorm f := by
  unfold supNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm

omit [Fintype ι] [NormedSpace ℝ E] in
/-- The supremum norm of `-f` equals the supremum norm of `f`. -/
theorem supNorm_neg (f : (ι → ℝ) → E) : supNorm (-f) = supNorm f := by
  unfold supNorm; simp

end supNorm

/-- The `C^k` norm `Σ_{j ≤ k} sup ‖D^j f‖`. -/
noncomputable def cNorm (k : ℕ) (f : (ι → ℝ) → E) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), supNorm (iteratedFDeriv ℝ j f)

section cNorm

variable {f : (ι → ℝ) → E}

/-- `cNorm k f` is nonnegative. -/
theorem cNorm_nonneg (k : ℕ) (f : (ι → ℝ) → E) : 0 ≤ cNorm k f :=
  Finset.sum_nonneg fun _ _ ↦ supNorm_nonneg _

/-- If `j ≤ k`, then the supremum norm of `iteratedFDeriv ℝ j f` is bounded above by `cNorm k f`.
-/
theorem supNorm_iteratedFDeriv_le_cNorm {j k : ℕ} (hj : j ≤ k) (f : (ι → ℝ) → E) :
    supNorm (iteratedFDeriv ℝ j f) ≤ cNorm k f :=
  Finset.single_le_sum (fun i _ ↦ supNorm_nonneg (iteratedFDeriv ℝ i f))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- If `k ≤ k'`, then `cNorm k f` is bounded above by `cNorm k' f`. -/
theorem cNorm_mono {k k' : ℕ} (h : k ≤ k') (f : (ι → ℝ) → E) : cNorm k f ≤ cNorm k' f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ ↦ supNorm_nonneg _

/-- `cNorm 0 f` equals the supremum norm of `iteratedFDeriv ℝ 0 f`. -/
theorem cNorm_zero_eq (f : (ι → ℝ) → E) : cNorm 0 f = supNorm (iteratedFDeriv ℝ 0 f) := by
  simp [cNorm]

/-- `‖D^j f (x)‖ ≤ ‖f‖_{C^k}` for periodic `f ∈ C^k` and `j ≤ k`. -/
theorem IsPeriodic.norm_iteratedFDeriv_le_cNorm (hf : IsPeriodic f) {k : ℕ} {n : WithTop ℕ∞}
    (hc : ContDiff ℝ n f) (hk : k ≤ n) {j : ℕ} (hj : j ≤ k) (x : ι → ℝ) :
    ‖_root_.iteratedFDeriv ℝ j f x‖ ≤ cNorm k f :=
  ((hf.iteratedFDeriv j).norm_le_supNorm (hc.continuous_iteratedFDeriv
    ((WithTop.coe_le_coe.2 (WithTop.coe_le_coe.2 hj)).trans hk)) x).trans
    (supNorm_iteratedFDeriv_le_cNorm hj f)

/-- `‖f x‖ ≤ ‖f‖_{C^k}` for periodic continuous `f`. -/
theorem IsPeriodic.norm_le_cNorm (hf : IsPeriodic f) (hc : Continuous f) (k : ℕ) (x : ι → ℝ) :
    ‖f x‖ ≤ cNorm k f := by
  have h0 : ‖_root_.iteratedFDeriv ℝ 0 f x‖ = ‖f x‖ := by simp
  have hcont : Continuous (_root_.iteratedFDeriv ℝ 0 f) := by
    rw [iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometryEquiv.continuous _).comp hc
  rw [← h0]
  exact ((hf.iteratedFDeriv 0).norm_le_supNorm hcont x).trans
    (supNorm_iteratedFDeriv_le_cNorm (Nat.zero_le k) f)

/-- `‖f‖_{L^p(𝕋^ι)} ≤ ‖f‖_{C^k}` for periodic continuous `f`. -/
theorem IsPeriodic.eLpNorm_le_cNorm (hf : IsPeriodic f) (hc : Continuous f) (k : ℕ)
    (p : ENNReal) : eLpNorm f p (vol ι) ≤ ENNReal.ofReal (cNorm k f) := by
  exact eLpNorm_le_of_forall_le hc.aestronglyMeasurable (.of_forall (hf.norm_le_cNorm hc k))

end cNorm

end Torus
