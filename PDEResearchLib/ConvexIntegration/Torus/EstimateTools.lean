import PDEResearchLib.ConvexIntegration.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Scheme.ParameterLimits
import PDEResearchLib.ConvexIntegration.BuildingBlocks.MikadoBlocks

/-!
# General-purpose lemmas needed only by the 2019 paper

Small generic facts that the proof of Proposition 4.1 uses but the 2018 formalization does not:
finite-sum triangle inequalities, the improved Hölder inequality at `p = 1` in real form, the vector
form of the bilinear antidivergence bound, `W^{1,p}` norms of sums and scalar multiples, uniform
bounds of the pipes and of derivatives of smooth families, and a choice of integers. They are kept
in this folder so that it measures exactly what the 2019 paper adds to the shared library.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

section lp

variable {ι : Type*} [Fintype ι]

/-- `‖Σₖ Fₖ‖_{L^p} ≤ Σₖ ‖Fₖ‖_{L^p}` for continuous periodic `Fₖ` (real form). -/
theorem toReal_eLpNorm_sum_le {E : Type*} [NormedAddCommGroup E] {δ : Type*} (s : Finset δ)
    {F : δ → (ι → ℝ) → E} (hF : ∀ k ∈ s, Continuous (F k)) (hper : ∀ k ∈ s, IsPeriodic (F k))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (fun x => ∑ k ∈ s, F k x) p (vol ι)).toReal
      ≤ ∑ k ∈ s, (eLpNorm (F k) p (vol ι)).toReal := by
  have h := eLpNorm_sum_le (f := F) (s := s) (μ := vol ι)
    (fun k hk => (hF k hk).aestronglyMeasurable) hp
  have e : (∑ k ∈ s, F k) = fun x => ∑ k ∈ s, F k x := by
    funext x; simp [Finset.sum_apply]
  rw [e] at h
  have hfin : ∀ k ∈ s, eLpNorm (F k) p (vol ι) ≠ ⊤ := fun k hk =>
    (hper k hk).eLpNorm_ne_top (hF k hk) p
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) h

/-- If `k ≠ 0`, then `((k : ℝ≥0∞))⁻¹` equals the nonnegative extended-real value of `(k : ℝ)⁻¹`.
-/
theorem inv_natCast_eq {k : ℕ} (hk : k ≠ 0) : ((k : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((k : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk), ENNReal.ofReal_natCast]

variable [DecidableEq ι]

/-- The improved Hölder inequality for `p = 1`, in real form:
`‖f g(l ·)‖_{L¹} ≤ ‖f‖_{L¹} ‖g‖_{L¹} + 2 ‖Df‖_∞ ‖g‖_{L¹} / l`. -/
theorem toReal_eLpNorm_mul_nsmul_le {f g : (ι → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hg : IsPeriodic g) (hgc : Continuous g) {l : ℕ} (hl : l ≠ 0) :
    (eLpNorm (fun x => f x * g ((l : ℝ) • x)) 1 (vol ι)).toReal
      ≤ (eLpNorm f 1 (vol ι)).toReal * (eLpNorm g 1 (vol ι)).toReal
        + 2 * supNorm (fderiv ℝ f) / l * (eLpNorm g 1 (vol ι)).toReal := by
  have h := eLpNorm_mul_nsmul_le hf hfc hg hgc (le_refl (1 : ℝ)) hl
  simp only [ENNReal.ofReal_one, sub_self, Real.rpow_zero, mul_one, one_mul, div_one,
    ENNReal.rpow_one] at h
  have hl' : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl
  have hD : 0 ≤ 2 * supNorm (fderiv ℝ f) / l := by
    have := supNorm_nonneg (fderiv ℝ f); positivity
  have hff : eLpNorm f 1 (vol ι) ≠ ⊤ := hf.eLpNorm_ne_top hfc.continuous 1
  have hgf : eLpNorm g 1 (vol ι) ≠ ⊤ := hg.eLpNorm_ne_top hgc 1
  have hfin : eLpNorm f 1 (vol ι) * eLpNorm g 1 (vol ι)
      + ENNReal.ofReal (2 * supNorm (fderiv ℝ f) / l) * eLpNorm g 1 (vol ι) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hff hgf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf⟩
  refine (ENNReal.toReal_mono hfin h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hff hgf)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hD]

end lp

section vec

variable {d : ℕ}

/-- The `L¹` bound of the bilinear antidivergence, for the vector field. -/
theorem eLpNorm_bilinearAntidiv_vec_le {n : ℕ} {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hg : IsPeriodic g) (hgc : Continuous g) {k : ℕ} (hk : k ≠ 0) :
    eLpNorm (bilinearAntidiv f fun y => g ((k : ℝ) • y)) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * c1Norm f) * (k : ℝ)⁻¹)
        * eLpNorm g 1 (vol (Fin (n + 1))) := by
  have hc : Continuous (bilinearAntidiv f fun y => g ((k : ℝ) • y)) :=
    continuous_bilinearAntidiv hfc (hgc.comp (continuous_const_smul _))
  have h0 := c1Norm_nonneg f
  refine (eLpNorm_le_sum_eLpNorm_apply hc le_rfl).trans ?_
  calc ∑ j, eLpNorm (fun x => bilinearAntidiv f (fun y => g ((k : ℝ) • y)) x j) 1
        (vol (Fin (n + 1)))
      ≤ ∑ _j : Fin (n + 1), ENNReal.ofReal (4 * c1Norm f)
          * ((k : ℝ≥0∞)⁻¹ * eLpNorm g 1 (vol (Fin (n + 1)))) :=
        Finset.sum_le_sum fun j _ =>
          eLpNorm_bilinearAntidiv_nsmul_le hf hfc hg hgc le_rfl ENNReal.one_ne_top hk j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_natCast_eq hk,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (4 * c1Norm f) by positivity),
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
        ring

/-- If `F` is smooth and periodic, then there exists `K` such that `K` is nonnegative and for
every `t ∈ Icc a b`, the supremum norm of `fderiv ℝ (F t)` is bounded above by `K`. -/
theorem exists_bound_supNorm_fderiv {F : ℝ → (Fin d → ℝ) → ℝ} (hF : IsSmoothPeriodic F)
    (a b : ℝ) : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, supNorm (fderiv ℝ (F t)) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := hF.exists_bound_fderiv a b
  exact ⟨K, hK0, fun t ht => supNorm_le hK0 fun x => hK t ht x⟩

/-- If `g` is periodic and `g` is continuously differentiable, then the supremum norm of `fderiv ℝ
fun y => g ((c : ℝ) • y)` is bounded above by `c * supNorm (fderiv ℝ g)`. -/
theorem supNorm_fderiv_nsmul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin d → ℝ) → E} (hg : IsPeriodic g) (hgc : ContDiff ℝ 1 g) (c : ℕ) :
    supNorm (fderiv ℝ fun y => g ((c : ℝ) • y)) ≤ c * supNorm (fderiv ℝ g) := by
  refine supNorm_le (mul_nonneg (Nat.cast_nonneg c) (supNorm_nonneg _)) fun y => ?_
  rw [fderiv_comp_smul (f := g) (x := y) (c : ℝ), norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg c)]
  exact mul_le_mul_of_nonneg_left
    (hg.fderiv.norm_le_supNorm (hgc.continuous_fderiv one_ne_zero) _) (Nat.cast_nonneg c)

/-- `‖c v‖_{W^{1,p}} = |c| ‖v‖_{W^{1,p}}`. -/
theorem w1pNorm_const_smul (p : ℝ≥0∞) {v : (Fin d → ℝ) → Fin d → ℝ} (hv : Differentiable ℝ v)
    (c : ℝ) : w1pNorm p (fun x => c • v x) = |c| * w1pNorm p v := by
  unfold w1pNorm
  have e : (fun x => c • v x) = c • v := rfl
  rw [e]
  simp_rw [pd_const_smul hv c, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c), ← Finset.mul_sum, mul_add]

/-- `‖Σₖ vₖ‖_{W^{1,p}} ≤ Σₖ ‖vₖ‖_{W^{1,p}}`. -/
theorem w1pNorm_sum_le {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : Type*} [DecidableEq δ] (s : Finset δ)
    {v : δ → (Fin d → ℝ) → Fin d → ℝ} (hv : ∀ k ∈ s, ContDiff ℝ 1 (v k))
    (hvp : ∀ k ∈ s, IsPeriodic (v k)) :
    w1pNorm p (fun x => ∑ k ∈ s, v k x) ≤ ∑ k ∈ s, w1pNorm p (v k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (w1pNorm_zero p).le
  | insert a s ha ih =>
    have hva : ContDiff ℝ 1 (v a) := hv a (Finset.mem_insert_self a s)
    have hvpa : IsPeriodic (v a) := hvp a (Finset.mem_insert_self a s)
    have hv' : ∀ k ∈ s, ContDiff ℝ 1 (v k) := fun k hk => hv k (Finset.mem_insert_of_mem hk)
    have hvp' : ∀ k ∈ s, IsPeriodic (v k) := fun k hk => hvp k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    refine (w1pNorm_add_le hp hva (ContDiff.sum fun k hk => hv' k hk) hvpa
      (IsPeriodic.sum s fun k hk => hvp' k hk)).trans ?_
    exact add_le_add le_rfl (ih hv' hvp')

end vec

/-- If `0 < ε`, then there exists `l : ℕ` such that `l` is nonzero and `(l : ℝ)⁻¹` is bounded
above by `ε` and `C / l` is bounded above by `ε`. -/
theorem exists_nat_inv_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ l : ℕ, l ≠ 0 ∧ (l : ℝ)⁻¹ ≤ ε ∧ C / l ≤ ε := by
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt ((|C| + 1) / ε)
  have hpos : (0 : ℝ) < (|C| + 1) / ε := by positivity
  have hl₀pos : (0 : ℝ) < l₀ := hpos.trans hl₀
  refine ⟨l₀, by exact_mod_cast hl₀pos.ne', ?_, ?_⟩
  · rw [inv_le_comm₀ hl₀pos hε]
    calc ε⁻¹ ≤ (|C| + 1) / ε := by
          rw [div_eq_mul_inv]; nlinarith [abs_nonneg C, inv_pos.2 hε]
      _ ≤ l₀ := hl₀.le
  · rw [div_le_iff₀ hl₀pos]
    have := (div_lt_iff₀ hε).1 hl₀
    nlinarith [le_abs_self C]

section pipes

variable (P : Profile) {d : ℕ}

/-- `‖φ‖_∞`. -/
noncomputable def phiMax : ℝ := ⨆ s, |P.φ s|

/-- The range of `fun s => |P.φ s|` is bounded above. -/
theorem bddAbove_abs_φ : BddAbove (Set.range fun s => |P.φ s|) :=
  (P.continuous.abs).bddAbove_range_of_hasCompactSupport P.hasCompactSupport.abs

/-- The absolute value of `P.φ s` is bounded above by `phiMax P`. -/
theorem abs_φ_le (s : ℝ) : |P.φ s| ≤ phiMax P := le_ciSup (bddAbove_abs_φ P) s

/-- The uniform bound of the pipes in dimension `d`, `max(1, ‖φ‖_∞)^d`. -/
noncomputable def pipeMax (d : ℕ) : ℝ := max 1 (phiMax P) ^ d

/-- `pipeMax P d` is nonnegative. -/
theorem pipeMax_nonneg (d : ℕ) : 0 ≤ pipeMax P d := pow_nonneg (le_max_of_le_left zero_le_one) _

/-- The absolute value of `pipe P μ j y` is bounded above by `pipeMax P d`. -/
theorem abs_pipe_le (μ : ℝ) (j : Fin d) (y : Fin d → ℝ) : |pipe P μ j y| ≤ pipeMax P d := by
  unfold pipe pipeMax
  rw [Finset.abs_prod]
  calc ∏ i, |pipeFactor P μ j i (y i)| ≤ ∏ _i : Fin d, max 1 (phiMax P) :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
          unfold pipeFactor
          split_ifs
          · simp
          · exact (abs_φ_le P _).trans (le_max_right _ _)
    _ = max 1 (phiMax P) ^ d := by simp

end pipes

end ConvexIntegration
